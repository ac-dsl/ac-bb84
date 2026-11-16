/-
# T4: privacy amplification, from the leftover hash lemma (`pa_close`)

The two worlds differ in one step, Alice's first `Get`. The budget (`ACQuantum.QSys.Budget.ofRelease`) is the gap a
`Get` would open if asked now. Eve's `Take` and `Look` act on fields `Get` does not touch (their footprints are
compatible, `actH_comm`), so they commute with both releases and spend nothing; `Get` spends at most the gap and
closes it (after the ideal release both releases agree). What is left is the start: the gap is at most `2ε` initially,
the leftover hash lemma's statement about `PA`'s initial state.
-/
import ACBB84.Toys.T4

open ACLang ACQuantum ACQuantum.QSys CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84.T4

variable (n ℓ : ℕ)

/-- The worlds' interface, state and steps. -/
abbrev Pc := (PA.H n ℓ).iface ⊕ᵢ (PA.E n ℓ).iface
abbrev Sc : QSys := (PA.res n ℓ).State
abbrev step₁ := (QIface.unsum (PA.res n ℓ)).step
abbrev step₂ : ∀ i, (Pc n ℓ).In i ⊗ Sc n ℓ ⟶ (Pc n ℓ).Out i ⊗ Sc n ℓ := (QIface.unsum (PAU.res n ℓ)).step
abbrev get : (Pc n ℓ).Port := Sum.inl PA.A.Tag.Get
abbrev take : (Pc n ℓ).Port := Sum.inr PA.E.Tag.Take
abbrev look : (Pc n ℓ).Port := Sum.inr PA.E.Tag.Look

/-! ## Eve's steps commute with Alice's `Get`, in both worlds -/


theorem take_get : Comm (step₁ n ℓ (take n ℓ)) (step₁ n ℓ (get n ℓ)) :=
  actH_comm _ _ _ _ _ _ rfl rfl _ _


theorem take_getU : Comm (step₁ n ℓ (take n ℓ)) (step₂ n ℓ (get n ℓ)) :=
  actH_comm _ _ _ _ _ _ rfl rfl _ _


theorem look_get : Comm (step₁ n ℓ (look n ℓ)) (step₁ n ℓ (get n ℓ)) :=
  actH_comm _ _ _ _ _ _ rfl rfl _ _


theorem look_getU : Comm (step₁ n ℓ (look n ℓ)) (step₂ n ℓ (get n ℓ)) :=
  actH_comm _ _ _ _ _ _ rfl rfl _ _

end ACBB84.T4

namespace ACBB84.T4
variable (n ℓ : ℕ)


/-- Eve's steps are the same in both worlds. -/
theorem step_take : step₁ n ℓ (take n ℓ) = step₂ n ℓ (take n ℓ) := by
  simp only [step₁, step₂, take, QIface.unsum, PA.res, HRes.res, HRes.step, PA.hres, PAU.hres]
  rw [PA.handle_E_Take_eq, PAU.handle_E_Take_eq]


theorem step_look : step₁ n ℓ (look n ℓ) = step₂ n ℓ (look n ℓ) := by
  simp only [step₁, step₂, look, QIface.unsum, PA.res, HRes.res, HRes.step, PA.hres, PAU.hres]
  rw [PA.handle_E_Look_eq, PAU.handle_E_Look_eq]

/-! ## The budget: the gap a `Get` would open now -/

/-- Alice's first `Get`, asked now: the honest release, and the ideal one. -/
abbrev rel₁ : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ := (λ_ _).inv ≫ step₁ n ℓ (get n ℓ)
@[inherit_doc rel₁]
abbrev rel₂ : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ := (λ_ _).inv ≫ step₂ n ℓ (get n ℓ)

/-- A step commuting with a release, the distinguisher's memory `W` beside. -/
theorem whisker_comm {W X X' S T : QSys} (F : X ⊗ S ⟶ X' ⊗ S) (F' : X ⊗ T ⟶ X' ⊗ T) (r : S ⟶ T)
    (h : F ≫ (X' ◁ r) = (X ◁ r) ≫ F') :
    ((α_ W X S).hom ≫ (W ◁ F) ≫ (α_ W X' S).inv) ≫ ((W ⊗ X') ◁ r) =
      ((W ⊗ X) ◁ r) ≫ ((α_ W X T).hom ≫ (W ◁ F') ≫ (α_ W X' T).inv) := by
  simp only [Category.assoc, ← associator_inv_naturality_right]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_right_assoc]

/-- **A step of Eve's spends nothing**: it is the same in both worlds and commutes with both releases. -/
theorem spend_eve (i : (Pc n ℓ).Port) (hi : step₁ n ℓ i = step₂ n ℓ i)
    (h₁ : Comm (step₁ n ℓ i) (step₁ n ℓ (get n ℓ))) (h₂ : Comm (step₁ n ℓ i) (step₂ n ℓ (get n ℓ)))
    (X : QSys) (σ : Matrix ((X ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ((X ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ℂ)
    (hσ : σ.IsHermitian) :
    (stepMM (step₁ n ℓ) i X σ - stepMM (step₂ n ℓ) i X σ).traceNorm +
        releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) i X σ) ≤
      releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ σ := by
  rw [stepMM, stepMM, ← hi, sub_self, Matrix.traceNorm_zero, zero_add]
  exact releaseGap_comm_le _ _ _ _ (whisker_comm _ _ _ h₁.release) (whisker_comm _ _ _ h₂.release) hσ

end ACBB84.T4
