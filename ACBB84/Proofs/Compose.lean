/-
# End-to-end composition: BB84 QKD + One-Time Pad → Secure Channel (`SEC_ABORT`)

Composes two independently proved constructions from separate crates without copying a single line
of spec or proof:

1. **`ACBB84.bb84_secure_from_assumptions`** (`ac-bb84`): constructs `ACStd.KEY_ABORT (Bits ℓ)` from
   `[ QCHAN n, [ AUTH1 (AliceMsg), [ AUTH1_BA (BobMsg), AUTH1_BA Bool ] ] ]` in `QSys` with
   availability error `honestAbort n m k` and security error `bb84Eps m k ℓ t ν`.
2. **`ACOtp.Lang.otp_abort_secure_holds`** (`ac-otp`, model-generic over `[ClassicalKernels C]`):
   instantiated at `C := QSys` and `G := Bits ℓ` (with `ACQKD.bitsAddCommGroup ℓ`), constructs
   `ACStd.SEC_ABORT (Bits ℓ)` from `[ KEY_ABORT (Bits ℓ), AUTH1 (Bits ℓ) ]` at error `0`.

By `AC.ConstructsAgainst.frame`, `ACLang.ConstructsAgainst.retarget`, and `AC.ConstructsAgainst.seq`,
running BB84 and feeding its abortable key into `ACOtp.Lang.otp_abort` constructs an abortable
authenticated confidential channel `ACStd.SEC_ABORT (Bits ℓ)` against arbitrary quantum
distinguishers, with availability error `honestAbort n m k` and security error `bb84Eps m k ℓ t ν`.
-/
import ACBB84.Proofs.Post
import ACOtp.Lang

open AcSpec ACLang ACStd ACQKD ACQuantum ACQuantum.BB84 ACQuantum.QSys

namespace ACBB84

noncomputable section

/-- The assumed resources of BB84 QKD: one quantum channel and three one-shot authenticated channels. -/
abbrev bb84Assumed (n m k ℓ t : ℕ) :=
  (QCHAN n).pair
    ((AUTH1 (C := QSys) (AliceMsg n m k ℓ t)).pair
      ((AUTH1_BA (C := QSys) (BobMsg n)).pair (AUTH1_BA (C := QSys) Bool)))

/-- The full BB84 QKD protocol converter (`qlayer` framed beside the authenticated channels,
followed by `post`). -/
abbrev bb84Proto (n m k ℓ t : ℕ) :=
  ((qlayer n).par
    (AC.Converter.id
      ((AUTH1.H (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
        ((AUTH1_BA.H (C := QSys) (BobMsg n)).iface ⊕ᵢ
          (AUTH1_BA.H (C := QSys) Bool).iface)))).comp
    (post n m k ℓ t)

/-- **BB84 + One-Time Pad constructs `ACStd.SEC_ABORT (Bits ℓ)`** against arbitrary quantum
distinguishers, directly composing `bb84_secure_from_assumptions` (`ac-bb84`) with the model-generic
`ACOtp.Lang.otp_abort_secure_holds` (`ac-otp`, instantiated at `C := QSys`, `G := Bits ℓ`),
assuming only `ACQuantum.UncertaintyRelation`. -/
theorem bb84_otp_secure_from_assumptions
    (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hEUR : ACQuantum.UncertaintyRelation) :
    letI : AddCommGroup (Bits ℓ) := ACQKD.bitsAddCommGroup ℓ
    ∃ (βR : AC.Converter _ (deliverSecAbort.out (C := QSys) (Bits ℓ)).iface)
      (σ : AC.Converter (SEC_ABORT.E (C := QSys) (Bits ℓ)).iface _),
    AC.Constructs
      ((bb84Assumed n m k ℓ t).pair (AUTH1 (C := QSys) (Bits ℓ)))
      (((bb84Proto n m k ℓ t).par (AC.Converter.id (AUTH1.H (C := QSys) (Bits ℓ)).iface)).comp
        (ACOtp.Lang.otp_abort (C := QSys) (Bits ℓ)))
      (SEC_ABORT (C := QSys) (Bits ℓ))
      βR
      (deliverSecAbort (C := QSys) (Bits ℓ))
      σ
      (fun _ => honestAbort n m k)
      (fun _ => bb84Eps m k ℓ t ν) := by
  let : AddCommGroup (Bits ℓ) := ACQKD.bitsAddCommGroup ℓ
  have hbb84 := bb84_secure_from_assumptions n m k ℓ t hν0 hν1 hEUR
  have hotp := ACOtp.Lang.otp_abort_secure_holds (C := QSys) (Bits ℓ)
  have hframe := hbb84.frame (AUTH1 (C := QSys) (Bits ℓ)) (deliver1 (C := QSys) (Bits ℓ))
    (𝒟a := Set.univ) (𝒟s := Set.univ)
  have hret := ACLang.ConstructsAgainst.retarget hframe
    (ACOtp.Lang.otp_abort_secure.zeta (C := QSys) (Bits ℓ)) (𝒟a' := Set.univ)
  have hseq := hret.seq hotp (𝒟a := Set.univ) (𝒟s := Set.univ)
  exact ⟨_, _, hseq.mono Set.Subset.rfl Set.Subset.rfl
    (fun _ _ => by simp) (fun _ _ => by simp)⟩

end

/-- info: 'ACBB84.bb84_otp_secure_from_assumptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bb84_otp_secure_from_assumptions

end ACBB84
