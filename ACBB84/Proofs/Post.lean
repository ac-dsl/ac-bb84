/-
# End-to-end BB84 QKD security (`post_secure_of` and `bb84_secure_from_assumptions`)

Assembles the full Constructive Cryptography security proof of prepare-and-measure BB84
(Tomamichel–Leverrier, arXiv:1506.08458, Thm. 2 + Thm. 3 with `δ = 0, r = 0`; Portmann–Renner,
Rev. Mod. Phys. 94, 2022, §IV):

1. **Quantum layer (`qlayer_secure`)**: `ACBB84.QLayer.qlayer_secure_holds` (`0` error).
2. **Post-processing (`post_secure`)**:
   * **Availability** (`PostAvail.post_available`): real and ideal benign worlds are within
     `honestAbort n m k`.
   * **Security** (`post_secure_of`):
     - `Real ↔ RUN .real` (`0` error, `PostRun.obs_real_eq_run`)
     - `RUN .real ≈[2^{-t}] RUN .mid` (`PostCorrect.dist_run_real_mid`)
     - `RUN .mid ↔ EPRRun .mid` (`0` error, `PostEPR.obs_run_eq_epr`)
     - `EPRRun .mid ≈[ε_pa + 2·ε_pe] EPRRun .ideal` (`PostSecrecy.dist_epr_mid_ideal`)
     - `EPRRun .ideal ↔ RUN .ideal` (`0` error, `PostEPR.obs_run_eq_epr`)
     - `RUN .ideal ↔ Ideal` (`0` error, `PostRunIdeal.obs_ideal_eq_run`)
3. **Composition (`bb84_secure_from_assumptions`)**: via `bb84_secure_of`.

The sole remaining hypothesis is the entropic uncertainty relation (`ACQuantum.UncertaintyRelation`);
the other six assumptions (`SamplingBound`, `SmoothingEvent`, `LeftoverHash`, `DataProcessing`,
`ChainRule`, `RestrictEvent`) are discharged unconditionally in `ACQuantum`. `#print axioms` checks
that ONLY the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.
-/
import ACBB84.Proofs.QLayer
import ACBB84.Proofs.PostRun
import ACBB84.Proofs.PostRunIdeal
import ACBB84.Proofs.PostCorrect
import ACBB84.Proofs.PostEPR
import ACBB84.Proofs.PostSecrecy
import ACBB84.Proofs.PostAvail
import ACQuantum.Sampling
import ACQuantum.SmoothToolkit

open ACBB84.PostRun ACBB84.PostRunIdeal ACBB84.PostCorrect ACBB84.PostEPR
  ACBB84.PostSecrecy ACBB84.PostAvail

namespace ACBB84

noncomputable section

/-- Total BB84 security error (TL17 Thm. 2 + Thm. 3, `δ = 0, r = 0`):
authentication collision `2^{-t}` + privacy amplification `epsPA` + parameter estimation `2·epsPE`. -/
def bb84Eps (m k ℓ t : ℕ) (ν : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(t : ℤ)) + epsPA m ℓ t ν + 2 * epsPE m k ν

/-- **Classical post-processing security (`post_secure`)**: constructs `KEY ℓ` from
`[QMEAS n, [AUTH, [AUTHR, AUTHR]]]` available within `honestAbort n m k` and secure within
`bb84Eps m k ℓ t ν`, from the sole remaining hypothesis `ACQuantum.UncertaintyRelation`. -/
theorem post_secure_of
    (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) :
    post_secure.statement n m k ℓ t (bb84Eps m k ℓ t ν) where
  availability := post_available n m k ℓ t
  security := by
    intro D _
    rw [AC.dist, obs_ideal_eq_run n m k ℓ t D, obs_real_eq_run n m k ℓ t D]
    have hcorr := dist_run_real_mid n m k ℓ t D
    have hsec := dist_epr_mid_ideal n m k ℓ t
      (ACQuantum.QIFacts.ofUncertainty hEUR) ACQuantum.samplingBound_holds hν0 hν1 D
    have heprM := obs_run_eq_epr .mid n m k ℓ t D
    have heprI := obs_run_eq_epr .ideal n m k ℓ t D
    dsimp only [EPRMode.toRunMode] at heprM heprI
    have htri :
        |(AC.attach D ((RUN .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs -
         (AC.attach D ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs| ≤
        |(AC.attach D ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs -
         (AC.attach D ((RUN .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs| +
        |(AC.attach D ((RUN .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs -
         (AC.attach D ((RUN .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs| := by
      rw [abs_sub_comm
        (AC.attach D ((RUN .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs]
      exact abs_sub_le _ _ _
    rw [heprM] at hcorr
    rw [heprM, heprI] at htri
    rw [heprI]
    change _ ≤ (2 : ℝ) ^ (-(t : ℤ)) + epsPA m ℓ t ν + 2 * epsPE m k ν
    linarith

/-- **Full BB84 QKD security (`bb84_secure`)**: composes `qlayer_secure_holds` and `post_secure_of`
via `bb84_secure_of`, constructing `KEY ℓ` from `[QCHAN n, [AUTH, [AUTHR, AUTHR]]]`,
assuming only `ACQuantum.UncertaintyRelation`. -/
theorem bb84_secure_from_assumptions
    (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) :
    bb84_secure.statement n m k ℓ t (bb84Eps m k ℓ t ν) :=
  bb84_secure_of n m k ℓ t (bb84Eps m k ℓ t ν)
    (ACBB84.QLayer.qlayer_secure_holds n)
    (post_secure_of n m k ℓ t hν0 hν1 hEUR)

end

/-- info: 'ACBB84.bb84_secure_from_assumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bb84_secure_from_assumptions

end ACBB84
