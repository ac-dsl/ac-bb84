/-
# Probe: typed skeleton of `post_secure`'s proof (stages S1 to S5), one `sorry` per stage

Nothing here is a library change. It checks that the intermediate statements type against the real definitions
(`post_secure.statement`, `RUN κ`, `κReal`, `κIdeal`, `RUNe`, `realHom`, `idealHom`, ...) and that S5 composes.

The notion of closeness the claim uses: `post_secure.statement` is `AC.Constructs R π F βR βF σ εa εs` with
`εa = fun _ => honestAbort n m k` and `εs = fun _ => ε`. Its two fields:
* `Secure`: `∀ D, dist D (F.comp (parR HF σ)) (R.comp (π.parL ER)) ≤ ε`, with `dist D W W' = |obs (W.comp D) - obs (W'.comp D)|`
  (the ideal world with the simulator first, the real world second), `D` any distinguisher on `(KEY.H ℓ).iface ⊕ᵢ ER`;
* `Available`: `∀ D, dist D ((R.comp (π.parL ER)).comp (parR HF βR)) (F.comp (parR HF βF)) ≤ honestAbort`.
Everything below is an equation or bound between `obs` values (reals), so S5 is the triangle inequality in `ℝ`.
-/
import ACBB84

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84.Probe

variable (n m k ℓ t : ℕ)

/-! ## The errors (plan, "Target theorem"; nats as in `Assumptions.lean`) -/

/-- `εpe ν = 2·exp(−m k² ν² / ((m+k)(k+1)))`: TL17's smoothing of the sampling event (`√` of `SamplingBound`'s `exp(-2…)`). -/
noncomputable def εpe (ν : ℝ) : ℝ :=
  2 * Real.exp (-(m * k ^ 2 * ν ^ 2) / ((m + k) * (k + 1)))

/-- `εpa ν = ½·√(2^ℓ · 2^t · e^{−m(log 2 − h(ν))})`, `h` the binary entropy in nats. -/
noncomputable def εpa (ν : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt (2 ^ ℓ * 2 ^ t * Real.exp (-(m * (Real.log 2 - Real.binEntropy ν))))

/-! ## The runs, seen on the worlds' ports -/

/-- `RUN`'s ports are Bob's, Alice's, Eve's (`IF`); the worlds' are `KEY.H ⊕ ER`. Exactly the chain of restrictions
`realHom` ends with. -/
noncomputable def vw (R : Resource (IF n m k ℓ t).iface) : Resource ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) :=
  (((R.restrict (μb n m k ℓ t)).restrict
      (Relabel.midSwapInv (KEY.A ℓ).iface (KEY.B ℓ).iface (ER n m k ℓ t))).restrict
    ((Relabel.mk (P := (KEY.A ℓ).iface ⊕ᵢ (KEY.B ℓ).iface) (Q := (KEY.H ℓ).iface) id
        (fun j => by cases j <;> rfl) (fun j => by cases j <;> rfl)).sum
      (Relabel.id (ER n m k ℓ t))))

/-- What `D` observes of a run `R`, on the worlds' ports. -/
noncomputable def obsV (D : Converter ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict)
    (R : WRes (IF n m k ℓ t)) : ℝ :=
  (attach D (vw n m k ℓ t R.res)).obs

/-- **Bob's key is Alice's whenever he accepts.** Reads Alice's fields (`x θ π pa`) and Bob's `θ'` from the run's fields. -/
noncomputable def κMid : KSrc n m k ℓ t
  | .inl .Get => fun _ v a =>
      match Vals.split (bobY n m k ℓ t).Ts _ v with
      | ((θ', _, _, _, ()), rest) =>
        match Vals.split (aliceY n m k ℓ t).Ts _ rest with
        | ((x, θ, π, pa, _, _, _, ()), _) => (a.1.bind fun _ => aliceKey x θ π pa θ', a.2)
  | _ => fun _ _ a => a

/-! ## S1: the worlds are runs (exact, error 0) -/

/-- **S1a.** The real world is `RUN κReal`, for every distinguisher.
**Proved here, no sorry**: `realHom` (`Fb` through `μb`, `midSwapInv`, sum, to the real world) and
`runRealHom : RUN κReal ⟶ Fb` (restricted three times), both `.under D` then `obs_eq`. -/
theorem s1a (D : Converter ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict) :
    (attach D ((RR n m k ℓ t).comp ((post n m k ℓ t).parL (ER n m k ℓ t))).toRes).obs =
      obsV n m k ℓ t D (RUN n m k ℓ t (κReal n m k ℓ t)) :=
  (((realHom n m k ℓ t).under D).obs_eq).symm.trans
    (((((runRealHom n m k ℓ t).restrict _).restrict _).restrict _).under D).obs_eq.symm

/-- **S1b, remaining part.** The eager run (`RUNe`, on `KEY.H ⊕ ER` through `μs`) against the real protocol's shape
with the ideal key source. Not proved: the per-port `HomOn` `RUNeW → RUN κIdeal` (`hRun`, `NRun`, `projRun` in
`PostRunHom` are its map and normaliser; the per-port comparison is open). -/
theorem s1b_rest (D : Converter ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict) :
    (attach D (((RUNe n m k ℓ t).restrict (μs n m k ℓ t)).restrict
        ((Relabel.id (KEY.H ℓ).iface).sum (eR n m k ℓ t)))).obs =
      obsV n m k ℓ t D (RUN n m k ℓ t (κIdeal n m k ℓ t)) := by
  sorry

/-- **S1b.** The ideal world (KEY with the simulator) is `RUN κIdeal`.
Proved: `ideal_eager_obs` (= `idealHom` then `eager_obs`, restricted). Remaining: `s1b_rest`. -/
theorem s1b (D : Converter ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict) :
    (attach D ((KEY ℓ).comp (Converter.parR (KEY.H ℓ).iface (σS n m k ℓ t))).toRes).obs =
      obsV n m k ℓ t D (RUN n m k ℓ t (κIdeal n m k ℓ t)) :=
  (ideal_eager_obs D).trans (s1b_rest n m k ℓ t D)

/-! ## S2: correctness, `RUN κReal ≈ RUN κMid` with error `2^{-t}` -/

/-- **S2.** From `hash_collisions` (`Pr[rA ≠ rB ∧ hash au rA = hash au rB] ≤ 2^{-t}`, `au` drawn independently of
Bob's raw key, which is fixed before `au` is sent). Remaining work (T4-style budget, `Budget.ofPhases`). -/
theorem s2 (D : Converter ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict) :
    |obsV n m k ℓ t D (RUN n m k ℓ t (κReal n m k ℓ t)) - obsV n m k ℓ t D (RUN n m k ℓ t (κMid n m k ℓ t))| ≤
      (1 / 2 : ℝ) ^ t := by
  sorry

/-! ## S3: secrecy, `RUN κMid ≈ RUN κIdeal` with error `εpe + εpa` -/

/-- PLACEHOLDER (cannot be typed in a probe): "`V` is `RUN κMid` with source replacement": Alice's `prepBB84 x θ`
replaced by EPR pairs, her halves measured in `θ` only when she needs `x`, Eve getting the other halves. Needs a new
DSL protocol and fused system, as `RUN`. -/
def IsEPRRun (V : WRes (IF n m k ℓ t)) : Prop := sorry

/-- **S3a.** Source replacement: an EPR-form run with the same observations as `RUN κMid`, for every distinguisher.
Remaining work (Gate P3a: one qubit, then n-fold; then a Hom whose map measures Alice's halves). -/
theorem s3a : ∃ V : WRes (IF n m k ℓ t), IsEPRRun n m k ℓ t V ∧
    ∀ D, obsV n m k ℓ t D (RUN n m k ℓ t (κMid n m k ℓ t)) = obsV n m k ℓ t D V := by
  sorry

/-- **S3b′.** The quantum gap, on the EPR-form run: TL17's chain from `QIFacts` and `SamplingBound`, then T4's
`start`/`core` technique (`LeftoverHash`). Remaining work; the mathematics (Gate P3b passed). -/
theorem s3b_gap (hQI : QIFacts) (hS : SamplingBound) {ν : ℝ} (hν : 0 < ν) (hν2 : ν ≤ 1 / 2)
    (V : WRes (IF n m k ℓ t)) (hV : IsEPRRun n m k ℓ t V)
    (D : Converter ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict) :
    |obsV n m k ℓ t D V - obsV n m k ℓ t D (RUN n m k ℓ t (κIdeal n m k ℓ t))| ≤
      εpe m k ν + εpa m ℓ t ν := by
  sorry

/-- **S3b.** `RUN κMid ≈ RUN κIdeal` within `εpe ν + εpa ν`: S3a, then the gap. -/
theorem s3b (hQI : QIFacts) (hS : SamplingBound) {ν : ℝ} (hν : 0 < ν) (hν2 : ν ≤ 1 / 2)
    (D : Converter ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict) :
    |obsV n m k ℓ t D (RUN n m k ℓ t (κMid n m k ℓ t)) - obsV n m k ℓ t D (RUN n m k ℓ t (κIdeal n m k ℓ t))| ≤
      εpe m k ν + εpa m ℓ t ν := by
  obtain ⟨V, hV, h⟩ := s3a n m k ℓ t
  rw [h D]
  exact s3b_gap n m k ℓ t hQI hS hν hν2 V hV D

/-! ## S4: availability within `honestAbort` -/

/-- **S4.** Exactly the claim's `Available` field (blockers `forwardM`/`deliver`/`deliverR` with the adapter `zeta`,
`release`). Remaining work (Hom/coupling, `honest_keys_agree`, `honest_abort_iff`). -/
theorem s4 :
    AC.Available Set.univ (RR n m k ℓ t) (post n m k ℓ t) (KEY ℓ)
      (((forwardM n).par ((deliver (AliceMsg n m k ℓ t)).par ((deliverR (BobMsg n)).par (deliverR Bool)))).comp
        (post_secure.zeta n m k ℓ t))
      (release ℓ) (fun _ => honestAbort n m k) := by
  sorry

/-! ## S5: assembly -/

/-- **`post_secure`, from S1 to S4, no `sorry` in this proof.** -/
theorem post_secure_of (hQI : QIFacts) (hS : SamplingBound) {ν ε : ℝ} (hν : 0 < ν) (hν2 : ν ≤ 1 / 2)
    (hε : εpe m k ν + εpa m ℓ t ν + (1 / 2 : ℝ) ^ t ≤ ε) : post_secure.statement n m k ℓ t ε := by
  refine ⟨s4 n m k ℓ t, ?_⟩
  intro D _
  have hI := s1b n m k ℓ t D
  have hR := s1a n m k ℓ t D
  have h2 := s2 n m k ℓ t D
  have h3 := s3b n m k ℓ t hQI hS hν hν2 D
  rw [AC.dist, AC.obs_comp, AC.obs_comp]
  have key : |obsV n m k ℓ t D (RUN n m k ℓ t (κIdeal n m k ℓ t)) -
      obsV n m k ℓ t D (RUN n m k ℓ t (κReal n m k ℓ t))| ≤ ε := by
    refine le_trans (abs_sub_le _ (obsV n m k ℓ t D (RUN n m k ℓ t (κMid n m k ℓ t))) _) ?_
    have := add_le_add h3 h2
    rw [abs_sub_comm (obsV n m k ℓ t D (RUN n m k ℓ t (κMid n m k ℓ t)))] at *
    linarith
  rw [← hI, ← hR] at key
  exact key

/-- **BB84 is secure from the named assumptions.** -/
theorem bb84_secure_from_assumptions (hQI : QIFacts) (hS : SamplingBound) {ν ε : ℝ} (hν : 0 < ν)
    (hν2 : ν ≤ 1 / 2) (hε : εpe m k ν + εpa m ℓ t ν + (1 / 2 : ℝ) ^ t ≤ ε) :
    bb84_secure.statement n m k ℓ t ε :=
  bb84_secure_of n m k ℓ t ε (QLayer.qlayer_secure_holds n) (post_secure_of n m k ℓ t hQI hS hν hν2 hε)

end ACBB84.Probe
