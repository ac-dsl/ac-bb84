/-
# T3: BB84 against an intercept-and-resend Eve (one qubit)

Eve measures Alice's qubit in a basis `e`, and sends Bob a fresh qubit prepared from her outcome in `e`.
If she guessed Alice's basis `θ`, Bob receives the bit untouched; if not, her outcome and then Bob's are
fair coins, so Bob errs half the time. Guessing the basis with probability ½, the error rate on the
positions BB84 keeps is ¼.
-/
import ACQuantum

open ACQuantum ACQuantum.Qubit CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84.T3

/-- Eve's resend: read her outcome `c` (left in a register), prepare it in her basis `e`, and let Bob
measure it in `θ`. -/
def resend (e θ : Bool) : Qb ⟶ Qb :=
  AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys) ((ρ_ Qb).inv ≫ (λ_ _).inv)
    (fun c => (λ_ _).hom ≫ prep c e ≫ meas θ)

/-- A register holding a known value, then read: its branch. -/
theorem point_resend (c e θ : Bool) :
    (AC.Register.point c : 𝟙_ QSys ⟶ Qb) ≫ resend e θ = prep c e ≫ meas θ := by
  unfold resend
  rw [AC.Register.comp_case]
  have h : (AC.Register.point c : 𝟙_ QSys ⟶ Qb) ≫ (ρ_ Qb).inv ≫ (λ_ (Qb ⊗ 𝟙_ QSys)).inv =
      (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point c ▷ 𝟙_ QSys))) := by
    monoidal
  rw [h, ← AC.Register.comp_case, AC.Register.case_point]
  monoidal

/-- A fair coin, read and then used for nothing that depends on it, is a fair coin. -/
theorem unif_resend (e θ : Bool) (h : e ≠ θ) :
    (ACLang.Uniform.unif (C := QSys) (X := Bool)) ≫ resend e θ =
      (ACLang.Uniform.unif (C := QSys) (X := Bool)) := by
  have e1 : (ACLang.Uniform.unif (C := QSys) (X := Bool)) ≫ resend e θ =
      ACLang.sampleWith (ACLang.Uniform.unif (C := QSys) (X := Bool))
        (fun c => (prep c e ≫ meas θ : 𝟙_ QSys ⟶ Qb)) := by
    unfold resend ACLang.sampleWith
    rw [AC.Register.comp_case]
    refine congrArg₂ (fun f g => AC.Register.case f g) ?_ ?_
    · monoidal
    · funext c; simp
  rw [e1]
  have e2 : (fun c => (prep c e ≫ meas θ : 𝟙_ QSys ⟶ Qb)) =
      fun _ => (ACLang.Uniform.unif (C := QSys) (X := Bool)) :=
    funext fun c => prep_meas_diff c e θ h
  rw [e2]
  exact ACLang.Uniform.sample_const _

/-- **Eve guessed the basis**: Bob holds Alice's bit. -/
theorem guessed (x θ : Bool) :
    prep x θ ≫ meas θ ≫ resend θ θ = (AC.Register.point x : 𝟙_ QSys ⟶ Qb) := by
  rw [← Category.assoc, prep_meas_same, point_resend, prep_meas_same]

/-- **Eve guessed wrong**: Bob holds a fair coin. -/
theorem missed (x θ e : Bool) (h : e ≠ θ) :
    prep x θ ≫ meas e ≫ resend e θ = (ACLang.Uniform.unif (C := QSys) (X := Bool)) := by
  have hd : prep x θ ≫ meas e = (ACLang.Uniform.unif (C := QSys) (X := Bool)) :=
    prep_meas_diff x θ e (Ne.symm h)
  rw [← Category.assoc, hd, unif_resend e θ h]

end ACBB84.T3

end
