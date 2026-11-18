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

The start is the leftover hash lemma (Gate G2, `eps_le_of_lhl`): at the start both releases are one map after the
lemma's two states, the hashed key and a uniform one beside the seed and Eve's qubits, so the gap is at most their
distance. The hash is universal₂ (`hash_collisions`).
-/
import ACBB84.Toys.T4

open ACLang ACQuantum ACQuantum.QSys CategoryTheory MonoidalCategory
open scoped Kronecker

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

/-! ## The start: the leftover hash lemma (Gate G2)

At the start, both releases are one map `E` (read the key and the seed, write the answer and the fields) after the
leftover hash lemma's two states (`start₁`, `start₂`): the honest key `hash s x` and a uniform one, beside the seed
and Eve's qubits. Channels contract the trace norm, so the gap is at most their distance (`gap_start_le`), and their
matrices are the lemma's (`core₁_m`, `core₂_m`) with Alice's bits beside Eve's qubits as the source (`src`). -/

/-- `PA`'s initial state: Alice's bits and the seed drawn, Eve's qubits prepared, the fields written. -/
theorem init_comp {D : QSys} (f : Sc n ℓ ⟶ D) : (PA.res n ℓ).init ≫ f =
    ACLang.sample (BB84.Bits n) fun x => ACLang.sample (Seed n ℓ) fun s =>
      intro [] [] (prepAvg n x) ≫ writeAll [] (PA.QFields n ℓ) (PA.Fields n ℓ) (x, s, false, none, ()) ≫ f := by
  simp only [PA.res, PA.hres, HRes.res, PA.init_eq, eval_toProg_comp, AC.Prog.eval_ret]
  simp only [QCode.toProg, AC.eval_precomp, sampleAt, intro_caseAt_eval, AC.Prog.eval_ret]

abbrev mc₁ : List Use := [.own, .read, .none, .own]
/-- Both releases from the initial fields, once the key `k` is chosen: the answer and the fields written. -/
def W (k : BB84.Bits ℓ) (s : Seed n ℓ) : ctx ([] ++ᶜ PA.QFields n ℓ) ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ :=
  (λ_ _).inv ≫ act [false] (PA.QFields n ℓ)
      ((assocJoin (regs []) [] (regs [] ++ᶜ pick [false] (PA.QFields n ℓ))).hom ≫
        writeAll [] ([] ++ᶜ pick [false] (PA.QFields n ℓ)) [RegTy.of (BB84.Bits ℓ)] (k, ()) ≫
          (assocJoin (regs [RegTy.of (BB84.Bits ℓ)]) [] (pick [false] (PA.QFields n ℓ))).inv ≫
            (writeSide (ctx (regs [RegTy.of (BB84.Bits ℓ)] ++ᶜ [])) (ownT (mc₁) (PA.Fields n ℓ))
              (fun _ => false, some k, ()) ▷ ctx (pick [false] (PA.QFields n ℓ)))) ≫
    weave (PA.QFields n ℓ) mc₁ (PA.Fields n ℓ) (fun _ => false, s, false, none, ())

/-- The honest release from the initial fields: the key is the hash. -/
theorem rel₁_at (x : BB84.Bits n) (s : Seed n ℓ) :
    writeAll [] (PA.QFields n ℓ) (PA.Fields n ℓ) (x, s, false, none, ()) ≫ rel₁ n ℓ = W n ℓ (hash s x) s := by
  simp only [rel₁, step₁, HRes.step, PA.hres]
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whiskerLeft_writeAll_actH]
  simp only [readV, ownV, PA.handle_A_Get_eq, QCode.answerH, QCode.outF, readAll, AC.eval_precomp,
    AC.Prog.eval_ret, QCode.finishF, QCode.toProg]
  rfl

/-- The ideal release from the initial fields: the key is drawn. -/
theorem rel₂_at (x : BB84.Bits n) (s : Seed n ℓ) :
    writeAll [] (PA.QFields n ℓ) (PA.Fields n ℓ) (x, s, false, none, ()) ≫ rel₂ n ℓ =
      ACLang.sample (BB84.Bits ℓ) fun k => W n ℓ k s := by
  simp only [rel₂, step₂, HRes.step, PAU.hres]
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whiskerLeft_writeAll_actH]
  simp only [readV, ownV, PAU.handle_A_Get_eq, QCode.answerH, QCode.outF, readAll, AC.eval_precomp,
    QCode.finishF, QCode.toProg, sampleAt, intro_caseAt_eval, AC.Prog.eval_ret]
  simp only [act, comp_sample, sample_comp, whiskerLeft_sample, sample_whiskerRight, W]
  rfl

/-- The key and the seed read, then both releases' common end. -/
def E : AC.reg QSys (BB84.Bits ℓ) ⊗ (AC.reg QSys (Seed n ℓ) ⊗ BB84.Qubits n) ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ :=
  AC.Register.case (λ_ _).inv fun k => (λ_ _).hom ≫
    AC.Register.case (λ_ _).inv fun s => (λ_ _).hom ≫ (ρ_ _).inv ≫ W n ℓ k s

/-- `E` after the key and the seed prepared: both releases' end. -/
theorem ins_E (p : 𝟙_ QSys ⟶ BB84.Qubits n) (k : BB84.Bits ℓ) (s : Seed n ℓ) :
    p ≫ ins s _ ≫ ins k _ ≫ E n ℓ = intro [] [] p ≫ W n ℓ k s := by
  rw [E, ins_case, Iso.inv_hom_id_assoc, ins_case, Iso.inv_hom_id_assoc, intro_nil, Category.assoc,
    rightUnitor_inv_naturality_assoc, ← unitors_inv_equal]

/-- The leftover hash lemma's states, prepared: the honest key, and a uniform one, beside the seed and Eve's qubits. -/
def core₁ : 𝟙_ QSys ⟶ AC.reg QSys (BB84.Bits ℓ) ⊗ (AC.reg QSys (Seed n ℓ) ⊗ BB84.Qubits n) :=
  ACLang.sample (BB84.Bits n) fun x => ACLang.sample (Seed n ℓ) fun s => prepAvg n x ≫ ins s _ ≫ ins (hash s x) _
@[inherit_doc core₁]
def core₂ : 𝟙_ QSys ⟶ AC.reg QSys (BB84.Bits ℓ) ⊗ (AC.reg QSys (Seed n ℓ) ⊗ BB84.Qubits n) :=
  ACLang.sample (BB84.Bits n) fun x => ACLang.sample (Seed n ℓ) fun s => ACLang.sample (BB84.Bits ℓ) fun k =>
    prepAvg n x ≫ ins s _ ≫ ins k _

/-- **Both releases at the start are one map after the leftover hash lemma's two states.** -/
theorem start₁ : (PA.res n ℓ).init ≫ rel₁ n ℓ = core₁ n ℓ ≫ E n ℓ := by
  rw [init_comp, core₁, sample_comp]
  refine congrArg _ (funext fun x => ?_)
  rw [sample_comp]
  refine congrArg _ (funext fun s => ?_)
  rw [rel₁_at, ← ins_E]
  simp only [Category.assoc]

theorem start₂ : (PA.res n ℓ).init ≫ rel₂ n ℓ = core₂ n ℓ ≫ E n ℓ := by
  rw [init_comp, core₂, sample_comp]
  refine congrArg _ (funext fun x => ?_)
  rw [sample_comp]
  refine congrArg _ (funext fun s => ?_)
  rw [rel₂_at, comp_sample, sample_comp]
  refine congrArg _ (funext fun k => ?_)
  rw [← ins_E]
  simp only [Category.assoc]

/-- The distinguisher's memory beside a preparation, put on after it. -/
theorem tensor_after {A B : QSys} (τ : 𝟙_ QSys ⟶ A) (g : 𝟙_ QSys ⟶ B) :
    (λ_ _).inv ≫ (τ ⊗ₘ g) = g ≫ (λ_ B).inv ≫ (τ ▷ B) := by
  rw [tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

/-- **The gap at the start is at most the trace distance between the leftover hash lemma's two states.** -/
theorem gap_start_le {A : QSys} (τ : 𝟙_ QSys ⟶ A) :
    releaseGap (rel₁ n ℓ) (rel₂ n ℓ) A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m ≤
      ((stateOf (core₁ n ℓ)).m - (stateOf (core₂ n ℓ)).m).traceNorm := by
  have e : ∀ (r : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ) c, (PA.res n ℓ).init ≫ r = c ≫ E n ℓ →
      mm (A ◁ r) (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m =
        mm (E n ℓ ≫ (λ_ _).inv ≫ (τ ▷ _)) (stateOf c).m := by
    intro r c h
    rw [← stateOf_m_comp, ← stateOf_m_comp, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, h, tensor_after, Category.assoc]
  rw [releaseGap, e _ _ (start₁ n ℓ), e _ _ (start₂ n ℓ), ← map_sub]
  exact traceNorm_mm_le _ ((stateOf _).M.H.sub (stateOf _).M.H)

/-- Alice's bits beside Eve's qubits: the blocks of the state the leftover hash lemma hashes. -/
def src (x : AC.reg QSys (BB84.Bits n)) : HermitianMat (BB84.Qubits n) ℂ :=
  (Fintype.card (AC.reg QSys (BB84.Bits n)) : ℝ)⁻¹ • (stateOf (prepAvg n x)).M

/-- Sums of indicators, whatever the instances they are stated with. -/
theorem collapse {T : Type} {inst : Fintype T} (a : T) (f : T → ℂ) (i : ∀ c, Decidable (a = c)) :
    ∑ c ∈ @Finset.univ T inst, ((RCLike.ofReal (@ite ℝ (a = c) (i c) 1 0) : ℂ) * f c) = f a := by
  classical
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

/-- The honest key's state is the leftover hash lemma's hashed state. -/
theorem core₁_m : (stateOf (core₁ n ℓ)).m = (cq fun k : AC.reg QSys (BB84.Bits ℓ) => cq fun s : AC.reg QSys (Seed n ℓ) =>
    (Fintype.card (AC.reg QSys (Seed n ℓ)) : ℝ)⁻¹ •
      ∑ x ∈ Finset.univ.filter (fun x : AC.reg QSys (BB84.Bits n) =>
        (hash s x : AC.reg QSys (BB84.Bits ℓ)) = k), src n x).mat := by
  rw [stateOf_m_eq, core₁]
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, mm_comp,
    LinearMap.comp_apply, mm_point_whiskerRight, ← stateOf_m_eq]
  ext ⟨k, s, d⟩ ⟨k', s', d'⟩
  simp only [cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat, HermitianMat.mat_smul,
    HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply,
    Matrix.smul_apply, src, Finset.sum_filter, Finset.smul_sum]
  by_cases hk : k = k' <;> by_cases hs : s = s'
  · subst hk hs
    have e : ∀ (y : Seed n ℓ) (x : BB84.Bits n) (c : ℂ) (i₁ : Decidable (hash y x = k ∧ hash y x = k))
        (i₂ : Decidable (y = s ∧ y = s)),
        (@ite _ (hash y x = k ∧ hash y x = k) i₁ (1 : ℂ) 0) * ((@ite _ (y = s ∧ y = s) i₂ 1 0) * c) =
          if y = s then (if hash s x = k then c else 0) else 0 := by
      intro y x c _ _; by_cases hy : y = s <;> simp [hy]
    simp only [e, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, collapse]
    have cX : Fintype.card (AC.reg QSys (BB84.Bits n)).carrier = Fintype.card (BB84.Bits n) :=
      Fintype.card_congr (Equiv.refl _)
    have cS : Fintype.card (AC.reg QSys (Seed n ℓ)).carrier = Fintype.card (Seed n ℓ) :=
      Fintype.card_congr (Equiv.refl _)
    refine Finset.sum_congr (by convert rfl) fun x _ => ?_
    by_cases h : hash s x = k
    · simp only [h, ite_true, HermitianMat.mat_smul, Matrix.smul_apply, cX, cS, invCard, Complex.real_smul,
        smul_eq_mul]
      push_cast
      exact mul_left_comm _ _ _
    · simp [h]
  all_goals
    have h0 : ∀ y : Seed n ℓ, ∀ x : BB84.Bits n, ¬ ((hash y x = k ∧ hash y x = k') ∧ (y = s ∧ y = s')) :=
      fun y x h => by first | exact hs (h.2.1.symm.trans h.2.2) | exact hk (h.1.1.symm.trans h.1.2)
    simp only [hk, hs, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    have := h0 y x
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ this
    all_goals simp

@[inherit_doc collapse]
theorem collapse₂ {T U : Type} {iT : Fintype T} {iU : Fintype U} (a : T) (b : U) (g : ℂ)
    (i : ∀ y, Decidable (y = a)) (j : ∀ z, Decidable (z = b)) :
    ∑ y ∈ @Finset.univ T iT, ∑ z ∈ @Finset.univ U iU, @ite _ (y = a) (i y) (@ite _ (z = b) (j z) g 0) 0 = g := by
  classical
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
  rw [Finset.sum_eq_single b (fun z _ hz => by simp [hz]) (by simp)]
  simp

/-- The uniform key's state is the leftover hash lemma's ideal state. -/
theorem core₂_m : (stateOf (core₂ n ℓ)).m = (cq fun _ : AC.reg QSys (BB84.Bits ℓ) => cq fun _ : AC.reg QSys (Seed n ℓ) =>
    ((Fintype.card (AC.reg QSys (BB84.Bits ℓ)) : ℝ) * Fintype.card (AC.reg QSys (Seed n ℓ)))⁻¹ •
      ∑ x : AC.reg QSys (BB84.Bits n), src n x).mat := by
  rw [stateOf_m_eq, core₂]
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, mm_comp,
    LinearMap.comp_apply, mm_point_whiskerRight, ← stateOf_m_eq]
  ext ⟨k, s, d⟩ ⟨k', s', d'⟩
  simp only [cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat, HermitianMat.mat_smul,
    HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply,
    Matrix.smul_apply, src, Finset.smul_sum]
  by_cases hk : k = k' <;> by_cases hs : s = s'
  · subst hk hs
    have e : ∀ (y : Seed n ℓ) (z : BB84.Bits ℓ) (c : ℂ) (i₁ : Decidable (z = k ∧ z = k))
        (i₂ : Decidable (y = s ∧ y = s)),
        (@ite _ (z = k ∧ z = k) i₁ (1 : ℂ) 0) * ((@ite _ (y = s ∧ y = s) i₂ 1 0) * c) =
          if y = s then (if z = k then c else 0) else 0 := by
      intro y z c _ _; by_cases hy : y = s <;> simp [hy]
    simp only [e, smul_ite, smul_zero, collapse₂, ite_true, collapse]
    have cX : Fintype.card (AC.reg QSys (BB84.Bits n)).carrier = Fintype.card (BB84.Bits n) :=
      Fintype.card_congr (Equiv.refl _)
    have cK : Fintype.card (AC.reg QSys (BB84.Bits ℓ)).carrier = Fintype.card (BB84.Bits ℓ) :=
      Fintype.card_congr (Equiv.refl _)
    have cS : Fintype.card (AC.reg QSys (Seed n ℓ)).carrier = Fintype.card (Seed n ℓ) :=
      Fintype.card_congr (Equiv.refl _)
    refine Finset.sum_congr (by convert rfl) fun x _ => ?_
    simp only [cX, cS, cK, invCard, Complex.real_smul, smul_eq_mul]
    push_cast
    rw [mul_inv]
    change _ = _ * (_ * (stateOf (prepAvg n x)).m d d')
    ring
  all_goals
    have h0 : ∀ y : Seed n ℓ, ∀ z : BB84.Bits ℓ, ¬ ((z = k ∧ z = k') ∧ (y = s ∧ y = s')) :=
      fun y z h => by first | exact hs (h.2.1.symm.trans h.2.2) | exact hk (h.1.1.symm.trans h.1.2)
    simp only [hk, hs, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    have := h0 y z
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ this
    all_goals simp

/-- The hash, on the registers' own instances, is universal₂. -/
theorem hash_universal₂ :
    Universal₂ (S := AC.reg QSys (Seed n ℓ)) (X := AC.reg QSys (BB84.Bits n)) (K := AC.reg QSys (BB84.Bits ℓ)) hash := by
  intro x x' hx
  have h := hash_collisions (k := ℓ) hx
  have cK : Fintype.card (AC.reg QSys (BB84.Bits ℓ)) = 2 ^ ℓ := by
    rw [show Fintype.card (AC.reg QSys (BB84.Bits ℓ)) = Fintype.card (BB84.Bits ℓ) from
      Fintype.card_congr (Equiv.refl _)]; simp
  have cS : Fintype.card (AC.reg QSys (Seed n ℓ)) = Fintype.card (Seed n ℓ) := Fintype.card_congr (Equiv.refl _)
  rw [cK, cS, ← h]
  push_cast
  congr 3
  convert rfl

/-- The source state, Alice's bits beside Eve's qubits, is normalized. -/
theorem src_subNormalized : SubNormalized (cq (src n)) ∧ (cq (src n)).trace = 1 := by
  have ht : (cq (src n)).trace = 1 := by
    rw [trace_cq]
    simp only [src, HermitianMat.trace_smul, MState.tr, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (AC.reg QSys (BB84.Bits n)) : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨⟨cq_nonneg fun x => ?_, ht.le⟩, ht⟩
  exact smul_nonneg (by positivity) (stateOf (prepAvg n x)).nonneg

/-- The trace norm read through the model's spelling of a product. -/
theorem traceNorm_tensor_le {K S D : QSys} (P Q : HermitianMat (K × (S × D)) ℂ) {b : ℝ}
    (h : (P.mat - Q.mat).traceNorm ≤ b) : Matrix.traceNorm (n := (K ⊗ (S ⊗ D) : QSys)) (P.mat - Q.mat) ≤ b := h

/-- **The start bound, from the leftover hash lemma**: if `h` bounds the smooth min-entropy of Alice's bits given
Eve's qubits, the gap a `Get` would open at the start is at most twice the lemma's bound. -/
theorem gap_start (hLHL : LeftoverHash) {ε h : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hh : (h : EReal) ≤ HminSmooth ε (cq (src n))) {A : QSys} (τ : 𝟙_ QSys ⟶ A) :
    releaseGap (rel₁ n ℓ) (rel₂ n ℓ) A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m ≤
      2 * ((1 / 2 : ℝ) * √(Fintype.card (AC.reg QSys (BB84.Bits ℓ)) * Real.exp (-h)) + 2 * ε) := by
  obtain ⟨hsub, htr⟩ := src_subNormalized n
  have := hLHL (X := AC.reg QSys (BB84.Bits n)) (D := BB84.Qubits n) (K := AC.reg QSys (BB84.Bits ℓ))
    (S := AC.reg QSys (Seed n ℓ)) (src n) hash ε h hsub hε (by rw [htr, Real.sqrt_one]; exact hε1)
    (hash_universal₂ n ℓ) hh
  refine (gap_start_le n ℓ τ).trans ?_
  rw [core₁_m, core₂_m]
  have h2 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, HermitianMat.mat_sub] at h2
  refine traceNorm_tensor_le _ _ ?_
  convert h2 using 12

/-- **`pa_close`, from the leftover hash lemma**: no distinguisher tells `PA` from `PAU` by more than
`½·√(2^ℓ e^{-h}) + 2ε`, if `h` bounds the smooth min-entropy of Alice's bits given Eve's qubits. -/
theorem eps_le_of_lhl (hLHL : LeftoverHash) {ε h : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hh : (h : EReal) ≤ HminSmooth ε (cq (src n))) (D : AC.Converter (Pc n ℓ) AC.Interface.verdict) :
    eps n ℓ D ≤ (1 / 2 : ℝ) * √(2 ^ ℓ * Real.exp (-h)) + 2 * ε := by
  have cK : (Fintype.card (AC.reg QSys (BB84.Bits ℓ)) : ℝ) = 2 ^ ℓ := by
    rw [show Fintype.card (AC.reg QSys (BB84.Bits ℓ)) = Fintype.card (BB84.Bits ℓ) from
      Fintype.card_congr (Equiv.refl _)]; simp
  exact eps_le n ℓ _ (fun τ => cK ▸ gap_start n ℓ hLHL hε hε1 hh τ) D

end ACBB84.T4
