/-
# T4: privacy amplification, from the leftover hash lemma (`pa_close`)

The two worlds differ in one step, Alice's first `Get`. The budget is the gap a `Get` would open if asked now, on the
states where the seed is classical (`ACQuantum.QSys.Budget.ofReleaseFix`, the pinch of the seed `pin`: no step writes
it, so the start has it classical and every step keeps it so). The honest `Get` reads the seed and the ideal one does
not, so over arbitrary states the two releases never agree; on these they do.
- Eve's `Take` and `Look` act on fields `Get` does not touch (their footprints are compatible, `actH_comm`), so they
  commute with both releases and spend nothing (`spend_eve`).
- `Get` spends at most the gap and closes it (`spend_get`): after the ideal release both releases agree (`rel_after`:
  the ideal step widened to read the seed, `widen`; the two steps composed into one, `actH_release`; both bodies read
  the key the first one wrote).

What is left is the start: the gap is at most `2ε` initially, the leftover hash lemma's statement about `PA`'s initial
state (`eps_le`'s hypothesis, Gate G2).
-/
import ACBB84.Toys.T4

open ACLang ACQuantum ACQuantum.QSys CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84.T4

variable (n ℓ : ℕ)

/-- The worlds' interface, state and steps. -/
abbrev Pc := (PA.H n ℓ).iface ⊕ᵢ (PA.E n ℓ).iface
abbrev Sc : QSys := (PA.res n ℓ).State
abbrev step₁ : ∀ i, (Pc n ℓ).In i ⊗ Sc n ℓ ⟶ (Pc n ℓ).Out i ⊗ Sc n ℓ := (QIface.unsum (PA.res n ℓ)).step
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
  simp only [step₁, step₂, take, HRes.step, PA.hres, PAU.hres]
  rw [PA.handle_E_Take_eq, PAU.handle_E_Take_eq]


theorem step_look : step₁ n ℓ (look n ℓ) = step₂ n ℓ (look n ℓ) := by
  simp only [step₁, step₂, look, HRes.step, PA.hres, PAU.hres]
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

namespace ACBB84.T4
variable (n ℓ : ℕ)

/-- The pinch of the seed, the field no step writes. -/
abbrev pin : Sc n ℓ ⟶ Sc n ℓ := pinS (PA.QFields n ℓ) [false, true, false, false] (PA.Fields n ℓ)

theorem init_pin : (PA.res n ℓ).init ≫ pin n ℓ = (PA.res n ℓ).init := by
  simp only [PA.res, PA.hres, HRes.res, PA.init_eq, eval_toProg_comp, AC.Prog.eval_ret, writeAll_pinS]

theorem pin_comm₂ (i : (Pc n ℓ).Port) :
    step₂ n ℓ i ≫ ((Pc n ℓ).Out i ◁ pin n ℓ) = ((Pc n ℓ).In i ◁ pin n ℓ) ≫ step₂ n ℓ i := by
  rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> exact actH_pinS _ _ _ _ _ _ rfl

/-- **The ideal `Get`, after the pinch, reads the seed**: its footprint widened to the honest one's. -/
@[reassoc]
theorem widen {X X' : QSys} (f) :
    (X ◁ pin n ℓ) ≫ actH [false] (PA.QFields n ℓ) [.own, .none, .none, .own] (PA.Fields n ℓ) (X := X) (X' := X') f =
      actH [false] (PA.QFields n ℓ) [.own, .read, .none, .own] (PA.Fields n ℓ) fun r o => f r.2 o := by
  rw [pin, pinS, actH, whiskerLeft_lookAt_nat]
  conv_rhs => rw [actH]
  congr 1; funext a
  rw [← Category.assoc, pinS_none_read]
  simp only [pinS, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- A step that reads the seed leaves it pinched. -/
theorem pin_after {X X' : QSys} (f) :
    actH [false] (PA.QFields n ℓ) [.own, .read, .none, .own] (PA.Fields n ℓ) (X := X) (X' := X') f ≫ (X' ◁ pin n ℓ) =
      actH [false] (PA.QFields n ℓ) [.own, .read, .none, .own] (PA.Fields n ℓ) f := by
  rw [actH_pinS _ _ _ _ _ _ rfl, pinS_absorb _ _ _ _ _ _ rfl]

/-- A release after a step that leaves the seed pinched: the ideal release reads the seed. -/
theorem release_pin {X X' : QSys} (F : X ⊗ Sc n ℓ ⟶ X' ⊗ Sc n ℓ) (hF : F ≫ (X' ◁ pin n ℓ) = F) {Y : QSys} (f) :
    F ≫ (X' ◁ ((λ_ _).inv ≫
      actH [false] (PA.QFields n ℓ) [.own, .none, .none, .own] (PA.Fields n ℓ) (X' := Y) f)) =
    F ≫ (X' ◁ ((λ_ _).inv ≫
      actH [false] (PA.QFields n ℓ) [.own, .read, .none, .own] (PA.Fields n ℓ) fun r o => f r.2 o)) := by
  conv_lhs => rw [← hF, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, leftUnitor_inv_naturality_assoc, widen]

/-- **After the ideal release, on states the pinch fixes, both releases agree**: the key is there, and both read it. -/
theorem rel_after : ((Pc n ℓ).In (get n ℓ) ◁ pin n ℓ) ≫ step₂ n ℓ (get n ℓ) ≫ ((Pc n ℓ).Out (get n ℓ) ◁ rel₁ n ℓ) =
    ((Pc n ℓ).In (get n ℓ) ◁ pin n ℓ) ≫ step₂ n ℓ (get n ℓ) ≫ ((Pc n ℓ).Out (get n ℓ) ◁ rel₂ n ℓ) := by
  simp only [step₂, step₁, rel₁, rel₂, get, HRes.step, PA.hres, PAU.hres]
  conv_lhs => rw [widen_assoc]
  conv_rhs => rw [widen_assoc]
  rw [release_pin n ℓ _ (pin_after n ℓ _)]
  rw [actH_release, actH_release]
  refine congrArg (· ≫ _) (congrArg (actH _ _ _ _) (funext fun r => funext fun o => ?_))
  obtain ⟨s, ⟨⟩⟩ := r
  obtain ⟨x, key, ⟨⟩⟩ := o
  cases key <;>
  · simp only [QCode.answerH, readAll, AC.eval_precomp, QCode.outF, Category.assoc, eval_toProg_comp,
      AC.Prog.eval_ret, QCode.finishF, writeSide_readSO_nil, PAU.handle_A_Get_eq]
    simp only [QCode.toProg, PA.handle_A_Get_eq]

/-- A release, the distinguisher's memory beside, is the step at a port asked no question. -/
theorem release_eq {X O S : QSys} (g : 𝟙_ QSys ⊗ S ⟶ O ⊗ S) :
    ((X ⊗ 𝟙_ QSys) ◁ ((λ_ S).inv ≫ g)) ≫ ((ρ_ X).hom ▷ _) ≫ (α_ X O S).inv =
      (α_ X _ S).hom ≫ (X ◁ g) ≫ (α_ X O S).inv := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, ← Category.assoc]
  congr 1
  monoidal

/-- **`Get` spends at most the gap, and closes it**, on states the pinch fixes. -/
theorem spend_get (i : (Pc n ℓ).Port) (hi : i = get n ℓ) (X : QSys)
    (σ : Matrix ((X ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ((X ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ℂ)
    (hσ : σ.IsHermitian) (hfix : mm ((X ⊗ (Pc n ℓ).In i) ◁ pin n ℓ) σ = σ) :
    (stepMM (step₁ n ℓ) i X σ - stepMM (step₂ n ℓ) i X σ).traceNorm +
        releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) i X σ) ≤
      releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ σ := by
  subst hi
  have key : ∀ r : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ,
      ((X ⊗ (Pc n ℓ).In (get n ℓ)) ◁ pin n ℓ) ≫ ((α_ X _ _).hom ≫ (X ◁ step₂ n ℓ (get n ℓ)) ≫ (α_ X _ _).inv) ≫
          ((X ⊗ (Pc n ℓ).Out (get n ℓ)) ◁ r) =
        (α_ X _ _).hom ≫ (X ◁ (((Pc n ℓ).In (get n ℓ) ◁ pin n ℓ) ≫ step₂ n ℓ (get n ℓ) ≫ ((Pc n ℓ).Out (get n ℓ) ◁ r))) ≫
          (α_ X _ _).inv := by
    intro r
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← associator_inv_naturality_right,
      associator_naturality_right_assoc]
  have e : ∀ r : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ,
      mm ((X ⊗ (Pc n ℓ).Out (get n ℓ)) ◁ r) (stepMM (step₂ n ℓ) (get n ℓ) X σ) =
        mm ((α_ X _ _).hom ≫ (X ◁ (((Pc n ℓ).In (get n ℓ) ◁ pin n ℓ) ≫ step₂ n ℓ (get n ℓ) ≫
          ((Pc n ℓ).Out (get n ℓ) ◁ r))) ≫ (α_ X _ _).inv) σ := by
    intro r
    conv_lhs => rw [stepMM, ← hfix, ← LinearMap.comp_apply, ← mm_comp, ← LinearMap.comp_apply, ← mm_comp, key]
  have h0 : releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) (get n ℓ) X σ) = 0 := by
    rw [releaseGap, e, e, rel_after, sub_self, Matrix.traceNorm_zero]
  have d : ∀ st : (Pc n ℓ).In (get n ℓ) ⊗ Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ,
      mm ((α_ X _ _).hom ≫ (X ◁ st) ≫ (α_ X _ _).inv) σ =
        mm (((ρ_ X).hom ▷ _) ≫ (α_ X _ _).inv) (mm ((X ⊗ (Pc n ℓ).In (get n ℓ)) ◁ ((λ_ _).inv ≫ st)) σ) := by
    intro st
    rw [← LinearMap.comp_apply, ← mm_comp, release_eq]
  rw [h0, add_zero, stepMM, stepMM, d, d, ← map_sub]
  exact traceNorm_mm_le _ ((isHermitian_mm _ hσ).sub (isHermitian_mm _ hσ))

/-- **Every step spends at most what it closes**, on states the pinch fixes. -/
theorem spend (i : (Pc n ℓ).Port) (X : QSys)
    (σ : Matrix ((X ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ((X ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ℂ)
    (hσ : σ.IsHermitian) (hfix : mm ((X ⊗ (Pc n ℓ).In i) ◁ pin n ℓ) σ = σ) :
    (stepMM (step₁ n ℓ) i X σ - stepMM (step₂ n ℓ) i X σ).traceNorm +
        releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) i X σ) ≤
      releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ σ := by
  obtain rfl | rfl | rfl : i = get n ℓ ∨ i = take n ℓ ∨ i = look n ℓ := by
    rcases i with i | i <;> cases i <;> simp
  · exact spend_get n ℓ _ rfl X σ hσ hfix
  · exact spend_eve n ℓ _ (step_take n ℓ) (take_get n ℓ) (take_getU n ℓ) X σ hσ
  · exact spend_eve n ℓ _ (step_look n ℓ) (look_get n ℓ) (look_getU n ℓ) X σ hσ

theorem init_eq' : (PA.res n ℓ).init = (PAU.res n ℓ).init := by
  simp only [PA.res, PA.hres, HRes.res, PA.init_eq, PAU.init_eq]

theorem toRes₂ : (PAU n ℓ).toRes = ⟨Sc n ℓ, (PA.res n ℓ).init, step₂ n ℓ⟩ := by
  show QIface.unsum (PAU.res n ℓ) = _
  rw [QIface.unsum, ← init_eq']

/-- **A distinguisher's advantage is at most `ε`**, if the gap a `Get` would open is at most `2ε` at the start
(the leftover hash lemma's statement about `PA`'s initial state, Gate G2). -/
theorem eps_le (ε : ℝ)
    (hstart : ∀ {A : QSys} (τ : 𝟙_ QSys ⟶ A),
      releaseGap (rel₁ n ℓ) (rel₂ n ℓ) A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m ≤ 2 * ε)
    (D : AC.Converter (Pc n ℓ) AC.Interface.verdict) : eps n ℓ D ≤ ε := by
  unfold eps
  refine (Budget.ofReleaseFix (P := Pc n ℓ) (init := (PA.res n ℓ).init) (step₁ := step₁ n ℓ) (step₂ := step₂ n ℓ)
    (rel₁ n ℓ) (rel₂ n ℓ) (pin n ℓ) (init_pin n ℓ) (pin_comm₂ n ℓ) hstart ?_).dist_le
    (W₁ := PA n ℓ) rfl (toRes₂ n ℓ) D
  exact spend n ℓ

end ACBB84.T4
