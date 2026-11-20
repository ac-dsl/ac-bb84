/-
# `post_secure`, S1: known steps of the fused systems

A step of a fused system, from its fields written, is the step of the system it simulates, mapped back
(`WRes.step_of_hom`): the map splits the fields, `gJoin` joins them again. So a step known on one resource, from its
fields written (`Known`: the answer and the fields after), is known on every system it is fused into: through a pair
(`Known.par_inl`, `Known.par_inr`), a relabelling (`Known.restrict`), two systems side by side (`Known.parW_inl`,
`Known.parW_inr`) and a converter beside (`Known.besideRW_inl`). Then the steps the catch-up asks of the copies, and
KEY's honest steps, each known once on its own resource.
-/
import ACBB84.Proofs.PostCatch

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u
namespace ACLang
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]

theorem Vals.append_split : (T₂ T₁ : List (RegTy C)) → (v : Vals (T₂ ++ T₁)) →
    Vals.append T₂ T₁ (Vals.split T₂ T₁ v).1 (Vals.split T₂ T₁ v).2 = v
  | [], _, _ => rfl
  | _ :: T₂, T₁, (x, v) => by simp [Vals.append, Vals.split, Vals.append_split T₂ T₁ v]

/-- **A fused system's step, from its fields written**, is the step of the system it simulates from the image of
those fields, then mapped back by a left inverse of the map on written fields. -/
theorem WRes.step_of_hom {I : QIface C} (R : WRes I) (pc : PortCode I R.Ts R.qf) (hR : R.StepIs pc)
    {S : Resource I.iface} (H : Resource.Hom R.res S) (k : Vals R.Ts → (ctx R.qf ⟶ S.State))
    (hh : H.h = readE R.qf R.Ts k) (g : S.State ⟶ R.res.State) (hg : ∀ u, k u ≫ g = writeAll [] R.qf R.Ts u)
    (i : I.Port) (u : Vals R.Ts) :
    (I.iface.In i ◁ writeAll [] R.qf R.Ts u) ≫ R.res.step i =
      (I.iface.In i ◁ k u) ≫ S.step i ≫ (I.iface.Out i ◁ g) := by
  have key : (I.iface.In i ◁ writeAll [] R.qf R.Ts u) ≫ R.res.step i ≫ (I.iface.Out i ◁ (H.h ≫ g)) =
      (I.iface.In i ◁ writeAll [] R.qf R.Ts u) ≫ R.res.step i := by
    rw [reassoc_of% (hR i u), hR i u, eval_toProg_comp]
    simp only [AC.Prog.eval_ret]
    congr 1
    refine eval_toProg_congr _ fun r => ?_
    rw [finishH_eq, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hh, writeAll_readE_assoc, hg]
  rw [← key, MonoidalCategory.whiskerLeft_comp, reassoc_of% (H.step i), hh, ← MonoidalCategory.whiskerLeft_comp_assoc,
    writeAll_readE]

/-- **The left inverse of a split map on written fields**: both halves read, then written together. -/
noncomputable def gJoin (Ts' : List (RegTy C)) (qf' : List C) (Ts : List (RegTy C)) (qf : List C) :
    ctx (regs Ts' ++ᶜ qf') ⊗ ctx (regs Ts ++ᶜ qf) ⟶ ctx (regs (Ts' ++ Ts) ++ᶜ (qf' ++ᶜ qf)) :=
  readEL qf Ts fun v₂ => (readE qf' Ts' (fun v₁ => writeAll [] qf' (Ts' ++ Ts) (Vals.append _ _ v₁ v₂)) ▷ ctx qf) ≫
    (assocJoin (regs (Ts' ++ Ts)) qf' qf).hom

theorem gJoin_written (Ts' : List (RegTy C)) (qf' : List C) (Ts : List (RegTy C)) (qf : List C) (u : Vals (Ts' ++ Ts)) :
    (𝟙 _ ≫ (join qf' qf).inv ≫ (writeAll [] qf' Ts' (Vals.split Ts' Ts u).1 ⊗ₘ
      writeAll [] qf Ts (Vals.split Ts' Ts u).2)) ≫ gJoin Ts' qf' Ts qf = writeAll [] (qf' ++ᶜ qf) (Ts' ++ Ts) u := by
  rw [Category.id_comp, Category.assoc, MonoidalCategory.tensorHom_def, Category.assoc, gJoin, writeAll_readEL,
    ← comp_whiskerRight_assoc, writeAll_readE, Vals.append_split, ← Category.assoc, ← writeAll_assocJoin_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

section known
variable {P P' : Interface C}

/-- **A known step**: from the state `w`, the question `qi`, the step is the state `w'` and the answer `ao`. -/
def Known (R : Resource P) {X₀ : C} (w : X₀ ⟶ R.State) (i : P.Port) (qi : 𝟙_ C ⟶ P.In i) (w' : X₀ ⟶ R.State)
    (ao : 𝟙_ C ⟶ P.Out i) : Prop :=
  (qi ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i = (λ_ X₀).hom ≫ w' ≫ (λ_ R.State).inv ≫ (ao ▷ R.State)

omit [Model C] [Classical C] in
theorem Known.par_inr (R : Resource P) (R' : Resource P') {X₁ X₂ : C} {w₁ w₁' : X₁ ⟶ R'.State} (w₂ : X₂ ⟶ R.State)
    {j : P'.Port} {qi : 𝟙_ C ⟶ P'.In j} {ao : 𝟙_ C ⟶ P'.Out j} (h : Known R' w₁ j qi w₁' ao) :
    Known (Resource.par R R') (w₁ ⊗ₘ w₂) (.inr j) qi (w₁' ⊗ₘ w₂) ao := by
  unfold Known at h ⊢
  have e : (qi ▷ (X₁ ⊗ X₂)) ≫ (P'.In j ◁ (w₁ ⊗ₘ w₂)) ≫ (α_ _ _ _).inv ≫ (R'.step j ▷ R.State) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (((qi ▷ X₁) ≫ (P'.In j ◁ w₁) ≫ R'.step j) ▷ X₂) ≫ (α_ _ _ _).hom ≫ (_ ◁ (_ ◁ w₂)) := by
    rw [MonoidalCategory.tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
    monoidal
  simp only [Resource.par]
  rw [e, h]
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc (R'.State ◁ w₂), whisker_exchange]
  monoidal


omit [Model C] [Classical C] in
/-- The first factor moved past the second, naturally. -/
theorem past_nat {A A' B B' D D' : C} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ A' B' D').inv ≫ ((β_ A' B').hom ▷ D') ≫ (α_ B' A' D').hom =
      (α_ A B D).inv ≫ ((β_ A B).hom ▷ D) ≫ (α_ B A D).hom ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  rw [associator_inv_naturality_assoc, ← associator_naturality]
  congr 1
  simp only [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality,
    Category.comp_id, Category.id_comp]

omit [Model C] [Classical C] in
/-- **A known step, a bystander's state braided past it**: the step's own known form, the bystander alongside. -/
theorem known_braided {In Out T S X₁ X₂ : C} (st : In ⊗ S ⟶ Out ⊗ S) (w₁ : X₁ ⟶ T) {w₂ w₂' : X₂ ⟶ S}
    {qi : 𝟙_ C ⟶ In} {ao : 𝟙_ C ⟶ Out}
    (h : (qi ▷ X₂) ≫ (In ◁ w₂) ≫ st = (λ_ X₂).hom ≫ w₂' ≫ (λ_ S).inv ≫ (ao ▷ S)) :
    (qi ▷ (X₁ ⊗ X₂)) ≫ (In ◁ (w₁ ⊗ₘ w₂)) ≫ (α_ In T S).inv ≫ ((β_ In T).hom ▷ S) ≫ (α_ T In S).hom ≫ (T ◁ st) ≫
      (α_ T Out S).inv ≫ ((β_ Out T).inv ▷ S) ≫ (α_ Out T S).hom =
      (λ_ _).hom ≫ (w₁ ⊗ₘ w₂') ≫ (λ_ _).inv ≫ (ao ▷ (T ⊗ S)) := by
  have e2 := past_nat (𝟙 In) w₁ w₂
  have e3 := past_nat qi (𝟙 X₁) (𝟙 X₂)
  have e5 := past_nat (𝟙 T) ao (𝟙 S)
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, id_tensorHom_id, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at e2 e3 e5
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, reassoc_of% e2, reassoc_of% e3]
  have e4 : (X₁ ◁ (qi ▷ X₂)) ≫ (w₁ ⊗ₘ (In ◁ w₂)) ≫ (T ◁ st) =
      w₁ ⊗ₘ ((qi ▷ X₂) ≫ (In ◁ w₂) ≫ st) := by
    simp only [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% e4, h, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e5]
  simp only [braiding_tensorUnit_left, braiding_tensorUnit_right,
    MonoidalCategory.tensorHom_def]
  monoidal


omit [Model C] [Classical C] in
theorem Known.par_inl (R : Resource P) (R' : Resource P') {X₁ X₂ : C} (w₁ : X₁ ⟶ R'.State) {w₂ w₂' : X₂ ⟶ R.State}
    {i : P.Port} {qi : 𝟙_ C ⟶ P.In i} {ao : 𝟙_ C ⟶ P.Out i} (h : Known R w₂ i qi w₂' ao) :
    Known (Resource.par R R') (w₁ ⊗ₘ w₂) (.inl i) qi (w₁ ⊗ₘ w₂') ao :=
  known_braided (R.step i) w₁ h

omit [Model C] [Classical C] in
theorem Known.restrict {Q : Interface C} (m : Relabel P Q) (R : Resource P) {X₀ : C} {w w' : X₀ ⟶ R.State} {j : Q.Port}
    {qi : 𝟙_ C ⟶ Q.In j} {ao : 𝟙_ C ⟶ Q.Out j}
    (h : Known R w (m.f j) (qi ≫ eqToHom (m.hIn j)) w' (ao ≫ eqToHom (m.hOut j))) :
    Known (R.restrict m) w j qi w' ao := by
  unfold Known at h ⊢
  simp only [Resource.restrict]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, reassoc_of% h]
  simp only [comp_whiskerRight, Category.assoc, ← comp_whiskerRight, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **A known step of the system a fused one simulates is a known step of the fused one.** -/
theorem Known.fused {I : QIface C} (R : WRes I) (pc : PortCode I R.Ts R.qf) (hR : R.StepIs pc)
    {S : Resource I.iface} (H : Resource.Hom R.res S) (k : Vals R.Ts → (ctx R.qf ⟶ S.State))
    (hh : H.h = readE R.qf R.Ts k) (g : S.State ⟶ R.res.State) (hg : ∀ u, k u ≫ g = writeAll [] R.qf R.Ts u)
    {i : I.Port} {qi : 𝟙_ C ⟶ I.iface.In i} {ao : 𝟙_ C ⟶ I.iface.Out i} {u u' : Vals R.Ts}
    (h : Known S (k u) i qi (k u') ao) :
    Known R.res (writeAll [] R.qf R.Ts u) i qi (writeAll [] R.qf R.Ts u') ao := by
  unfold Known at h ⊢
  rw [WRes.step_of_hom R pc hR H k hh g hg, reassoc_of% h, ← whisker_exchange, ← leftUnitor_inv_naturality_assoc,
    ← hg u']
  simp only [Category.assoc]

omit [Model C] [Classical C] in
theorem Known.precomp (R : Resource P) {X₀ X₀' : C} (e : X₀' ⟶ X₀) {w w' : X₀ ⟶ R.State} {i : P.Port}
    {qi : 𝟙_ C ⟶ P.In i} {ao : 𝟙_ C ⟶ P.Out i} (h : Known R w i qi w' ao) : Known R (e ≫ w) i qi (e ≫ w') ao := by
  unfold Known at h ⊢
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, h, leftUnitor_naturality_assoc]

omit [SymmetricCategory C] [Model C] [Classical C] in
theorem Known.congr (R : Resource P) {X₀ : C} {w w' : X₀ ⟶ R.State} {i : P.Port}
    {qi qi' : 𝟙_ C ⟶ P.In i} {ao ao' : 𝟙_ C ⟶ P.Out i} (hq : qi = qi') (ha : ao = ao') (h : Known R w i qi' w' ao') :
    Known R w i qi w' ao := by
  subst hq ha; exact h

/-- Removes the identity casts a relabelling leaves on a question or an answer. -/
macro "known_cast" : tactic => `(tactic| first
  | (erw [eqToHom_refl, Category.comp_id]; done) | (erw [eqToHom_refl, Category.comp_id]; rfl) | rfl)

/-- **A known step of the left system of two fused side by side.** -/
theorem Known.parW_inl {I J : QIface C} (X : WRes I) (pc : PortCode I X.Ts X.qf) (X' : WRes J)
    (pc' : PortCode J X'.Ts X'.qf) (init : 𝟙_ C ⟶ ctx (regs (X'.Ts ++ X.Ts) ++ᶜ (X'.qf ++ᶜ X.qf)))
    (H : Resource.Hom (parW X pc X' pc' init).res ((Resource.par X.res X'.res).restrict (QIface.unsumRelabel I J)))
    (hh : H.h = readE _ _ fun u => 𝟙 _ ≫ (join X'.qf X.qf).inv ≫
      (writeAll [] X'.qf X'.Ts (Vals.split X'.Ts X.Ts u).1 ⊗ₘ writeAll [] X.qf X.Ts (Vals.split X'.Ts X.Ts u).2))
    (w : Vals X'.Ts) {i : I.Port} {qi : 𝟙_ C ⟶ I.iface.In i} {ao : 𝟙_ C ⟶ I.iface.Out i} {v v' : Vals X.Ts}
    (h : Known X.res (writeAll [] X.qf X.Ts v) i qi (writeAll [] X.qf X.Ts v') ao) :
    Known (parW X pc X' pc' init).res (writeAll [] (X'.qf ++ᶜ X.qf) (X'.Ts ++ X.Ts) (Vals.append _ _ w v)) (.inl i) qi
      (writeAll [] (X'.qf ++ᶜ X.qf) (X'.Ts ++ X.Ts) (Vals.append _ _ w v')) ao := by
  refine Known.fused _ _ (WRes.ofCode_stepIs _ _ _ _) H _ hh (gJoin _ _ _ _) (gJoin_written _ _ _ _) ?_
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  dsimp only [QIface.unsumRelabel, id]
  have h' := Known.precomp _ (𝟙 _ ≫ (join X'.qf X.qf).inv) (Known.par_inl X.res X'.res (writeAll [] X'.qf X'.Ts w) h)
  simp only [Vals.split_append, Category.assoc] at h' ⊢
  exact h'

/-- **A known step of the right system of two fused side by side.** -/
theorem Known.parW_inr {I J : QIface C} (X : WRes I) (pc : PortCode I X.Ts X.qf) (X' : WRes J)
    (pc' : PortCode J X'.Ts X'.qf) (init : 𝟙_ C ⟶ ctx (regs (X'.Ts ++ X.Ts) ++ᶜ (X'.qf ++ᶜ X.qf)))
    (H : Resource.Hom (parW X pc X' pc' init).res ((Resource.par X.res X'.res).restrict (QIface.unsumRelabel I J)))
    (hh : H.h = readE _ _ fun u => 𝟙 _ ≫ (join X'.qf X.qf).inv ≫
      (writeAll [] X'.qf X'.Ts (Vals.split X'.Ts X.Ts u).1 ⊗ₘ writeAll [] X.qf X.Ts (Vals.split X'.Ts X.Ts u).2))
    (v : Vals X.Ts) {j : J.Port} {qi : 𝟙_ C ⟶ J.iface.In j} {ao : 𝟙_ C ⟶ J.iface.Out j} {w w' : Vals X'.Ts}
    (h : Known X'.res (writeAll [] X'.qf X'.Ts w) j qi (writeAll [] X'.qf X'.Ts w') ao) :
    Known (parW X pc X' pc' init).res (writeAll [] (X'.qf ++ᶜ X.qf) (X'.Ts ++ X.Ts) (Vals.append _ _ w v)) (.inr j) qi
      (writeAll [] (X'.qf ++ᶜ X.qf) (X'.Ts ++ X.Ts) (Vals.append _ _ w' v)) ao := by
  refine Known.fused _ _ (WRes.ofCode_stepIs _ _ _ _) H _ hh (gJoin _ _ _ _) (gJoin_written _ _ _ _) ?_
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  dsimp only [QIface.unsumRelabel, id]
  have h' := Known.precomp _ (𝟙 _ ≫ (join X'.qf X.qf).inv) (Known.par_inr X.res X'.res (writeAll [] X.qf X.Ts v) h)
  simp only [Vals.split_append, Category.assoc] at h' ⊢
  exact h'

/-- **A known step at a port a converter beside passes on**, the converter's fields carried. -/
theorem Known.besideRW_inl {A I J : QIface C} (X : WRes (A.sum I)) (pc : PortCode (A.sum I) X.Ts X.qf) (Y : HConv I J)
    (init : 𝟙_ C ⟶ ctx (regs (Y.Ts ++ X.Ts) ++ᶜ (Y.qf ++ᶜ X.qf)))
    (H : Resource.Hom (besideRW X pc Y init).res
      ((attach (Converter.parR A.iface Y.conv) (X.res.restrict (QIface.sumRelabel A I))).restrict (QIface.unsumRelabel A J)))
    (hh : H.h = readE _ _ fun u => 𝟙 _ ≫ (join Y.qf X.qf).inv ≫
      (writeAll [] Y.qf Y.Ts (Vals.split Y.Ts X.Ts u).1 ⊗ₘ writeAll [] X.qf X.Ts (Vals.split Y.Ts X.Ts u).2))
    (y : Vals Y.Ts) {a : A.Port} {qi : 𝟙_ C ⟶ A.iface.In a} {ao : 𝟙_ C ⟶ A.iface.Out a} {v v' : Vals X.Ts}
    (h : Known X.res (writeAll [] X.qf X.Ts v) (.inl a) qi (writeAll [] X.qf X.Ts v') ao) :
    Known (besideRW X pc Y init).res (writeAll [] (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (Vals.append _ _ y v)) (.inl a) qi
      (writeAll [] (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (Vals.append _ _ y v')) ao := by
  refine Known.fused _ _ (WRes.ofCode_stepIs _ _ _ _) H _ hh (gJoin _ _ _ _) (gJoin_written _ _ _ _) ?_
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  dsimp only [QIface.unsumRelabel, id]
  have hX : Known (X.res.restrict (QIface.sumRelabel A I)) (writeAll [] X.qf X.Ts v) (.inl a) qi
      (writeAll [] X.qf X.Ts v') ao := Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) h)
  have h' := Known.precomp _ (𝟙 _ ≫ (join Y.qf X.qf).inv) (show Known (attach (Converter.parR A.iface Y.conv)
      (X.res.restrict (QIface.sumRelabel A I))) (writeAll [] Y.qf Y.Ts y ⊗ₘ writeAll [] X.qf X.Ts v) (.inl a) qi
      (writeAll [] Y.qf Y.Ts y ⊗ₘ writeAll [] X.qf X.Ts v') ao by
    unfold Known at hX ⊢
    simp only [attach, Converter.parR, run_pass, Category.assoc]
    exact known_braided _ _ hX)
  simp only [Vals.split_append, Category.assoc] at h' ⊢
  exact h'

/-- **A question to a port whose step, from the state `w`, branches over code `c`**: in each branch the state is `G y`
and the answer `a y`. Running the question is running `c`, then the rest at that answer, from that state. -/
theorem run_askQ_branch (R : Resource P) {X₀ : C} (w : X₀ ⟶ R.State) (i : P.Port)
    (Xs Us : List (RegTy C)) (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ []))
    {Γ Γ' : List C} {Y : Type} (c : QCode (Interface.empty (C := C)) Γ Γ' Y) (Pre : 𝟙_ C ⊗ X₀ ⟶ ctx Γ)
    (G : Y → (ctx Γ' ⟶ R.State)) (a : Y → Vals Us)
    {Δ : List C} {α : Type} {B : C} (k : Vals Us → QCode P ([] ++ᶜ []) Δ α) (κ : α → Prog P (ctx Δ) B)
    (hstep : ((writeAll [] [] Xs q ≫ eIn.inv) ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i =
      Pre ≫ (c.toProg fun y => .ret (G y ≫ (λ_ R.State).inv ≫ ((writeAll [] [] Us (a y) ≫ eOut.inv) ▷ R.State))).eval) :
    (ctx ([] ++ᶜ []) ◁ w) ≫ run R ((QCode.askQ [] [] [] i Xs Us q eIn eOut k).toProg κ) =
      Pre ≫ (c.toProg fun y => .ret ((λ_ _).inv ≫ (ctx ([] ++ᶜ []) ◁ G y) ≫ run R ((k (a y)).toProg κ))).eval := by
  simp only [QCode.toProg]
  rw [whiskerLeft_run_precomp, whiskerLeft_run_callAt]
  have hin : (((appendIso [] []).hom ≫ (writeAll [] [] Xs q ▷ ctx []) ≫ (eIn.inv ▷ ctx [])) ▷ X₀) ≫
      ((β_ (P.In i) (ctx [])).hom ▷ X₀) ≫ (α_ (ctx []) (P.In i) X₀).hom ≫
        (ctx [] ◁ ((P.In i ◁ w) ≫ R.step i)) =
      (((writeAll [] [] Xs q ≫ eIn.inv) ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i) ≫ (λ_ _).inv := by
    simp only [appendIso, Iso.symm_hom, braiding_tensorUnit_right, comp_whiskerRight, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    dsimp only [ctx]
    monoidal
  rw [reassoc_of% hin, reassoc_of% hstep]
  simp only [run_precomp, Category.assoc, comp_whiskerRight]
  rw [eval_toProg_comp]
  congr 1
  refine eval_toProg_congr _ fun y => ?_
  simp only [AC.Prog.eval_ret, Category.assoc]
  have hout : (λ_ R.State).inv ≫ (writeAll [] [] Us (a y) ▷ R.State) ≫ (eOut.inv ▷ R.State) ≫
      (λ_ (P.Out i ⊗ R.State)).inv ≫ (α_ (ctx []) (P.Out i) R.State).inv ≫
      ((β_ (ctx []) (P.Out i)).hom ▷ R.State) ≫ ((eOut.hom ▷ ctx []) ▷ R.State) ≫
      ((assocJoin (regs Us) [] []).hom ▷ R.State) =
      (λ_ R.State).inv ≫ (writeAll [] ([] ++ᶜ []) Us (a y) ▷ R.State) := by
    rw [braiding_tensorUnit_left, assocJoin_nil_right_hom]
    dsimp only [ctx]
    simp only [comp_whiskerRight, Category.assoc]
    have c1 : (λ_ (P.Out i ⊗ R.State)).inv ≫ (α_ (𝟙_ C) (P.Out i) R.State).inv ≫ ((λ_ (P.Out i)).hom ▷ R.State) =
        𝟙 _ := by monoidal
    rw [reassoc_of% c1, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rightUnitor_inv_naturality]
    congr 1
    simp only [← comp_whiskerRight]
    congr 1
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (eOut.inv), Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    erw [eqToHom_refl, Category.comp_id]
  rw [reassoc_of% hout, run_writeAll_readAll]
  rw [leftUnitor_inv_naturality_assoc]


/-- `run_askQ_branch`, from a step whose question and answers are the code's, casts aside. -/
theorem run_askQ_branch' (R : Resource P) {X₀ : C} (w : X₀ ⟶ R.State) (i : P.Port)
    (Xs Us : List (RegTy C)) (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ []))
    {Γ Γ' : List C} {Y : Type} (c : QCode (Interface.empty (C := C)) Γ Γ' Y) (Pre : 𝟙_ C ⊗ X₀ ⟶ ctx Γ)
    (G : Y → (ctx Γ' ⟶ R.State)) (a : Y → Vals Us)
    {Δ : List C} {α : Type} {B : C} (k : Vals Us → QCode P ([] ++ᶜ []) Δ α) (κ : α → Prog P (ctx Δ) B)
    {qi : 𝟙_ C ⟶ P.In i} {ao : Y → (𝟙_ C ⟶ P.Out i)} (hq : writeAll [] [] Xs q ≫ eIn.inv = qi)
    (ha : ∀ y, writeAll [] [] Us (a y) ≫ eOut.inv = ao y)
    (hstep : (qi ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i =
      Pre ≫ (c.toProg fun y => .ret (G y ≫ (λ_ R.State).inv ≫ (ao y ▷ R.State))).eval) :
    (ctx ([] ++ᶜ []) ◁ w) ≫ run R ((QCode.askQ [] [] [] i Xs Us q eIn eOut k).toProg κ) =
      Pre ≫ (c.toProg fun y => .ret ((λ_ _).inv ≫ (ctx ([] ++ᶜ []) ◁ G y) ≫ run R ((k (a y)).toProg κ))).eval := by
  subst hq
  obtain rfl : ao = fun y => writeAll [] [] Us (a y) ≫ eOut.inv := funext fun y => (ha y).symm
  exact run_askQ_branch R w i Xs Us q eIn eOut c Pre G a k κ hstep

/-- `run_askQ_known`, from a known step whose question and answer are the code's, casts aside. -/
theorem run_askQ_of_known (R : Resource P) {X₀ : C} (w G : X₀ ⟶ R.State) (i : P.Port)
    (Xs Us : List (RegTy C)) (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ []))
    {Δ : List C} {α : Type} {B : C} (k : Vals Us → QCode P ([] ++ᶜ []) Δ α) (κ : α → Prog P (ctx Δ) B) (a : Vals Us)
    {qi : 𝟙_ C ⟶ P.In i} {ao : 𝟙_ C ⟶ P.Out i} (hq : writeAll [] [] Xs q ≫ eIn.inv = qi)
    (ha : writeAll [] [] Us a ≫ eOut.inv = ao) (h : Known R w i qi G ao) :
    (ctx ([] ++ᶜ []) ◁ w) ≫ run R ((QCode.askQ [] [] [] i Xs Us q eIn eOut k).toProg κ) =
      (ctx ([] ++ᶜ []) ◁ G) ≫ run R ((k a).toProg κ) := by
  subst hq ha
  exact run_askQ_known R w G i Xs Us q eIn eOut k κ a h

/-! ### A question with values behind it (`askQ [] Θ []`) -/

/-- A question asked with `Θ` behind: written in front, then braided past `Θ`, is the step beside `Θ`. -/
theorem askQ_inΘ (R : Resource P) (Θ : List C) {X₀ : C} (w : X₀ ⟶ R.State) (i : P.Port) (Xs : List (RegTy C))
    (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) :
    (((appendIso [] Θ).hom ≫ (writeAll [] [] Xs q ▷ ctx Θ) ≫ (eIn.inv ▷ ctx Θ)) ▷ X₀) ≫
      ((β_ (P.In i) (ctx Θ)).hom ▷ X₀) ≫ (α_ (ctx Θ) (P.In i) X₀).hom ≫
        (ctx Θ ◁ ((P.In i ◁ w) ≫ R.step i)) =
      ctx Θ ◁ ((λ_ X₀).inv ≫ ((writeAll [] [] Xs q ≫ eIn.inv) ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i) := by
  simp only [appendIso, Iso.symm_hom, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← comp_whiskerRight_assoc (eIn.inv ▷ ctx Θ), ← comp_whiskerRight_assoc (writeAll [] [] Xs q ▷ ctx Θ),
    BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_naturality_left_assoc,
    braiding_tensorUnit_left]
  dsimp only [ctx]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- An answer with `Θ` behind: written beside `Θ`, then braided back and read, is written in front of `Θ`. -/
theorem askQ_outΘ (R : Resource P) (Θ : List C) (i : P.Port) (Us : List (RegTy C))
    (eOut : P.Out i ≅ ctx (regs Us ++ᶜ [])) (a : Vals Us) :
    (ctx Θ ◁ ((λ_ R.State).inv ≫ ((writeAll [] [] Us a ≫ eOut.inv) ▷ R.State))) ≫
      (α_ (ctx Θ) (P.Out i) R.State).inv ≫ ((β_ (ctx Θ) (P.Out i)).hom ▷ R.State) ≫
        (((eOut.hom ▷ ctx Θ) ≫ (assocJoin (regs Us) [] Θ).hom) ▷ R.State) =
      writeAll [] ([] ++ᶜ Θ) Us a ▷ R.State := by
  have e1 : (writeAll [] [] Us a ▷ ctx Θ) ≫ (assocJoin (regs Us) [] Θ).hom =
      (join [] Θ).hom ≫ writeAll [] ([] ++ᶜ Θ) Us a := by
    rw [← cancel_mono (assocJoin (regs Us) [] Θ).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.assoc, writeAll_assocJoin_inv, Iso.hom_inv_id_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (eOut.inv ▷ ctx Θ) (eOut.hom ▷ ctx Θ), ← comp_whiskerRight eOut.inv eOut.hom,
    Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp,
    ← comp_whiskerRight (writeAll [] [] Us a ▷ ctx Θ), e1]
  simp only [join, appendIso, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight]
  dsimp only [ctx]
  monoidal

/-- **A question with `Θ` behind, to a port whose step is known**: the answer read back, the resource's state the
known one, `Θ` untouched. -/
theorem run_askQ_knownΘ (R : Resource P) (Θ : List C) {X₀ : C} (w G : X₀ ⟶ R.State) (i : P.Port)
    (Xs Us : List (RegTy C)) (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ []))
    {Δ : List C} {α : Type} {B : C} (k : Vals Us → QCode P ([] ++ᶜ Θ) Δ α) (κ : α → Prog P (ctx Δ) B) (a : Vals Us)
    (hstep : ((writeAll [] [] Xs q ≫ eIn.inv) ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i =
      (λ_ X₀).hom ≫ G ≫ (λ_ R.State).inv ≫ ((writeAll [] [] Us a ≫ eOut.inv) ▷ R.State)) :
    (ctx ([] ++ᶜ Θ) ◁ w) ≫ run R ((QCode.askQ [] Θ [] i Xs Us q eIn eOut k).toProg κ) =
      (ctx ([] ++ᶜ Θ) ◁ G) ≫ run R ((k a).toProg κ) := by
  simp only [QCode.toProg]
  rw [whiskerLeft_run_precomp, whiskerLeft_run_callAt, reassoc_of% askQ_inΘ, hstep, run_precomp]
  have hout := askQ_outΘ R Θ i Us eOut a
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc] at hout ⊢
  rw [reassoc_of% hout, run_writeAll_readAll]

/-- **A question with `Θ` behind, to a port whose step branches over code**: that code, run with `Θ` behind, then
in each branch the answer read back. -/
theorem run_askQ_branchΘ (R : Resource P) (Θ : List C) {X₀ : C} (w : X₀ ⟶ R.State) (i : P.Port)
    (Xs Us : List (RegTy C)) (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ []))
    {Γ Γ' : List C} {Y : Type} (c : QCode (Interface.empty (C := C)) Γ Γ' Y) (Pre : 𝟙_ C ⊗ X₀ ⟶ ctx Γ)
    (G : Y → (ctx Γ' ⟶ R.State)) (a : Y → Vals Us)
    {Δ : List C} {α : Type} {B : C} (k : Vals Us → QCode P ([] ++ᶜ Θ) Δ α) (κ : α → Prog P (ctx Δ) B)
    (hstep : ((writeAll [] [] Xs q ≫ eIn.inv) ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i =
      Pre ≫ (c.toProg fun y => .ret (G y ≫ (λ_ R.State).inv ≫ ((writeAll [] [] Us (a y) ≫ eOut.inv) ▷ R.State))).eval) :
    (ctx ([] ++ᶜ Θ) ◁ w) ≫ run R ((QCode.askQ [] Θ [] i Xs Us q eIn eOut k).toProg κ) =
      (β_ (ctx Θ) X₀).hom ≫ (((λ_ X₀).inv ≫ Pre) ▷ ctx Θ) ≫ (join Γ Θ).hom ≫
        ((c.extend Θ).toProg fun y => .ret ((join Γ' Θ).inv ≫ (G y ▷ ctx Θ) ≫ (β_ R.State (ctx Θ)).hom ≫
          run R ((k (a y)).toProg κ))).eval := by
  simp only [QCode.toProg]
  rw [whiskerLeft_run_precomp, whiskerLeft_run_callAt, reassoc_of% askQ_inΘ, hstep, run_precomp,
    ← Category.assoc, whiskerLeft_eq_braiding, comp_whiskerRight]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← eval_extend (C := C) Θ c, Category.assoc, eval_toProg_comp]
  congr 3
  refine congrArg ((join Γ Θ).hom ≫ ·) (eval_toProg_congr _ fun y => ?_)
  simp only [AC.Prog.eval_ret, Category.assoc]
  congr 1
  simp only [comp_whiskerRight, Category.assoc]
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
  congr 1
  have h := askQ_outΘ R Θ i Us eOut (a y)
  rw [← run_writeAll_readAll R [] ([] ++ᶜ Θ) Us (a y) (fun u => (k u).toProg κ), ← h]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc]

theorem run_askQ_of_knownΘ (R : Resource P) (Θ : List C) {X₀ : C} (w G : X₀ ⟶ R.State) (i : P.Port)
    (Xs Us : List (RegTy C)) (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ []))
    {Δ : List C} {α : Type} {B : C} (k : Vals Us → QCode P ([] ++ᶜ Θ) Δ α) (κ : α → Prog P (ctx Δ) B) (a : Vals Us)
    {qi : 𝟙_ C ⟶ P.In i} {ao : 𝟙_ C ⟶ P.Out i} (hq : writeAll [] [] Xs q ≫ eIn.inv = qi)
    (ha : writeAll [] [] Us a ≫ eOut.inv = ao) (h : Known R w i qi G ao) :
    (ctx ([] ++ᶜ Θ) ◁ w) ≫ run R ((QCode.askQ [] Θ [] i Xs Us q eIn eOut k).toProg κ) =
      (ctx ([] ++ᶜ Θ) ◁ G) ≫ run R ((k a).toProg κ) := by
  subst hq ha
  exact run_askQ_knownΘ R Θ w G i Xs Us q eIn eOut k κ a h

theorem run_askQ_branchΘ' (R : Resource P) (Θ : List C) {X₀ : C} (w : X₀ ⟶ R.State) (i : P.Port)
    (Xs Us : List (RegTy C)) (q : Vals Xs) (eIn : P.In i ≅ ctx (regs Xs ++ᶜ [])) (eOut : P.Out i ≅ ctx (regs Us ++ᶜ []))
    {Γ Γ' : List C} {Y : Type} (c : QCode (Interface.empty (C := C)) Γ Γ' Y) (Pre : 𝟙_ C ⊗ X₀ ⟶ ctx Γ)
    (G : Y → (ctx Γ' ⟶ R.State)) (a : Y → Vals Us)
    {Δ : List C} {α : Type} {B : C} (k : Vals Us → QCode P ([] ++ᶜ Θ) Δ α) (κ : α → Prog P (ctx Δ) B)
    {qi : 𝟙_ C ⟶ P.In i} {ao : Y → (𝟙_ C ⟶ P.Out i)} (hq : writeAll [] [] Xs q ≫ eIn.inv = qi)
    (ha : ∀ y, writeAll [] [] Us (a y) ≫ eOut.inv = ao y)
    (hstep : (qi ▷ X₀) ≫ (P.In i ◁ w) ≫ R.step i =
      Pre ≫ (c.toProg fun y => .ret (G y ≫ (λ_ R.State).inv ≫ (ao y ▷ R.State))).eval) :
    (ctx ([] ++ᶜ Θ) ◁ w) ≫ run R ((QCode.askQ [] Θ [] i Xs Us q eIn eOut k).toProg κ) =
      (β_ (ctx Θ) X₀).hom ≫ (((λ_ X₀).inv ≫ Pre) ▷ ctx Θ) ≫ (join Γ Θ).hom ≫
        ((c.extend Θ).toProg fun y => .ret ((join Γ' Θ).inv ≫ (G y ▷ ctx Θ) ≫ (β_ R.State (ctx Θ)).hom ≫
          run R ((k (a y)).toProg κ))).eval := by
  subst hq
  obtain rfl : ao = fun y => writeAll [] [] Us (a y) ≫ eOut.inv := funext fun y => (ha y).symm
  exact run_askQ_branchΘ R Θ w i Xs Us q eIn eOut c Pre G a k κ hstep

end known

end ACLang

namespace ACBB84

variable (n m k ℓ t : ℕ)

theorem writeAll_whiskerRight_assocJoin (qa qf : List QSys) (Us : List (RegTy QSys)) (u : Vals Us) :
    (writeAll [] qa Us u ▷ ctx qf) ≫ (assocJoin (regs Us) qa qf).hom = (join qa qf).hom ≫ writeAll [] (qa ++ᶜ qf) Us u := by
  rw [← cancel_mono (assocJoin (regs Us) qa qf).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, writeAll_assocJoin_inv, Iso.hom_inv_id_assoc]

theorem assocJoin_nil_left_inv (Γ₂ Γ₃ : List QSys) : (assocJoin [] Γ₂ Γ₃).inv = (join Γ₂ Γ₃).inv := by
  rw [← cancel_epi (assocJoin [] Γ₂ Γ₃).hom, Iso.hom_inv_id, assocJoin_nil_left_hom, Iso.hom_inv_id]

/-- A body's end, the answer and the fields written: the fields written, then the answer beside. -/
theorem finishH_known (qf : List QSys) (Ts As : List (RegTy QSys)) (a : Vals As) (v : Vals Ts) :
    (join [] qf).hom ≫ QCode.finishH [] qf Ts As a v =
      (λ_ _).hom ≫ writeAll [] qf Ts v ≫ (λ_ _).inv ≫ (writeAll [] [] As a ▷ _) := by
  rw [← assocJoin_nil_left_hom, finishH_eq, reassoc_of% writeAll_assocJoin_inv, assocJoin_nil_left_hom,
    Iso.hom_inv_id_assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

/-! ### Known steps, each on its own resource -/

/-- QMEAS's fields after Alice prepares `xθ`. -/
abbrev prepQ (xθ : BB84.Bits n × BB84.Bits n) (v : Vals (QMEAS.Fields n)) : Vals (QMEAS.Fields n) :=
  match v with
  | (pr, tk, rd, ms, ()) => (if pr.isNone then some xθ else pr, tk, rd, ms, ())

theorem prep_stepQ (v : Vals (QMEAS.Fields n)) (xθ : BB84.Bits n × BB84.Bits n) :
    Known (XQ n).res (writeAll [] (QMEAS.QFields n) (QMEAS.Fields n) v) (.inl (.inl .Prepare))
      (writeAll [] [] [RegTy.of (BB84.Bits n × BB84.Bits n)] (xθ, ()))
      (writeAll [] (QMEAS.QFields n) (QMEAS.Fields n) (prepQ n xθ v)) (writeAll [] [] [] PUnit.unit) := by
  have h := HRes.stepIs (QMEAS.hres n) (.inl (.inl .Prepare)) v
  unfold Known
  change _ ≫ (((QMEAS.O n).iface.In (.inl (.inl .Prepare))) ◁ writeAll [] (QMEAS.QFields n) (QMEAS.Fields n) v) ≫
    (XQ n).res.step (.inl (.inl .Prepare)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨pr, tk, rd, ms, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, QMEAS.hres, toProg_readC]
  rw [writeAll_eval_readAll, QMEAS.handle_A_Prepare_eq]
  cases hp : pr.isNone <;>
  simp [hp, QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, mergeV, finishH_eq,
    assocJoin_nil_left_inv, prepQ]

/-- A channel's fields after a send of `msg`: kept only if none was sent. -/
abbrev sendV {M : Type} [CanHold QSys (Option M)] [CanHold QSys M] (msg : M) (v : Vals (AUTH.Fields M)) : Vals (AUTH.Fields M) :=
  match v with
  | (st, dl, ()) => (if st.isNone then some msg else st, dl, ())

theorem sendA_step (M : Type) [CanHold QSys (Option M)] [CanHold QSys M] (v : Vals (AUTH.Fields M)) (msg : M) :
    Known (AUTH.hres M).toW.res (writeAll [] (AUTH.QFields M) (AUTH.Fields M) v) (.inl (.inl .Send))
      (writeAll [] [] ((AUTH.O M).Q (.inl (.inl .Send))) (msg, ()))
      (writeAll [] (AUTH.QFields M) (AUTH.Fields M) (sendV msg v)) (writeAll [] [] [] PUnit.unit) := by
  have h := HRes.stepIs (AUTH.hres M) (.inl (.inl .Send)) v
  unfold Known
  change _ ≫ (((AUTH.O M).iface.In (.inl (.inl .Send))) ◁ writeAll [] (AUTH.QFields M) (AUTH.Fields M) v) ≫
    (AUTH.hres M).toW.res.step (.inl (.inl .Send)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨st, dl, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, AUTH.hres, toProg_readC]
  rw [writeAll_eval_readAll, AUTH.handle_A_Send_eq]
  cases hp : st.isNone <;>
  simp [hp, QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, mergeV, finishH_eq,
    assocJoin_nil_left_inv, sendV]

theorem sendB_step (M : Type) [CanHold QSys (Option M)] [CanHold QSys M] (v : Vals (AUTHR.Fields M)) (msg : M) :
    Known (AUTHR.hres M).toW.res (writeAll [] (AUTHR.QFields M) (AUTHR.Fields M) v) (.inl (.inr .Send))
      (writeAll [] [] ((AUTHR.O M).Q (.inl (.inr .Send))) (msg, ()))
      (writeAll [] (AUTHR.QFields M) (AUTHR.Fields M) (sendV msg v)) (writeAll [] [] [] PUnit.unit) := by
  have h := HRes.stepIs (AUTHR.hres M) (.inl (.inr .Send)) v
  unfold Known
  change _ ≫ (((AUTHR.O M).iface.In (.inl (.inr .Send))) ◁ writeAll [] (AUTHR.QFields M) (AUTHR.Fields M) v) ≫
    (AUTHR.hres M).toW.res.step (.inl (.inr .Send)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨st, dl, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, AUTHR.hres, toProg_readC]
  rw [writeAll_eval_readAll, AUTHR.handle_B_Send_eq]
  cases hp : st.isNone <;>
  simp [hp, QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, mergeV, finishH_eq,
    assocJoin_nil_left_inv, sendV]

/-- **Bob measures with nothing to measure**: the answer `none`, nothing changed. -/
theorem measNone_step (v : Vals (QMEAS.Fields n)) (θ' : BB84.Bits n) (hv : (!v.2.2.1 || v.2.2.2.1) = true) :
    Known (XQ n).res (writeAll [] (QMEAS.QFields n) (QMEAS.Fields n) v) (.inl (.inr .Measure))
      (writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ()))
      (writeAll [] (QMEAS.QFields n) (QMEAS.Fields n) v)
      (writeAll [] [] [RegTy.of (Option (BB84.Bits n))] (none, ())) := by
  have h := HRes.stepIs (QMEAS.hres n) (.inl (.inr .Measure)) v
  unfold Known
  change _ ≫ (((QMEAS.O n).iface.In (.inl (.inr .Measure))) ◁ writeAll [] (QMEAS.QFields n) (QMEAS.Fields n) v) ≫
    (XQ n).res.step (.inl (.inr .Measure)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨pr, tk, rd, ms, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, QMEAS.hres, toProg_readC]
  rw [writeAll_eval_readAll, QMEAS.handle_B_Measure_eq]
  simp only at hv
  simp only [hv, QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV,
    ite_true, AC.Prog.eval_ret, Iso.hom_inv_id_assoc, Category.assoc, Iso.symm_hom]
  exact finishH_known (QMEAS.QFields n) _ _ _ _

/-- KEY's fields after Alice starts. -/
abbrev startA (v : Vals (KEY.Fields ℓ)) : Vals (KEY.Fields ℓ) :=
  match v with
  | (key, _, sB, fA, fB, _, nGA, nSB, nGB, ()) => (key, true, sB, fA, fB, true, nGA, nSB, nGB, ())

/-- KEY's fields after Bob starts. -/
abbrev startB (v : Vals (KEY.Fields ℓ)) : Vals (KEY.Fields ℓ) :=
  match v with
  | (key, sA, _, fA, fB, nSA, nGA, _, nGB, ()) => (key, sA, true, fA, fB, nSA, nGA, true, nGB, ())

/-- KEY's fields after Alice asks for the key. -/
abbrev getA (v : Vals (KEY.Fields ℓ)) : Vals (KEY.Fields ℓ) :=
  match v with
  | (key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ()) => (key, sA, sB, fA, fB, nSA, sA || nGA, nSB, nGB, ())

/-- KEY's fields after Bob asks for the key. -/
abbrev getB (v : Vals (KEY.Fields ℓ)) : Vals (KEY.Fields ℓ) :=
  match v with
  | (key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ()) => (key, sA, sB, fA, fB, nSA, nGA, nSB, sB || nGB, ())

/-- What a party asking for the key gets: the key, once started and Eve has let it through. -/
abbrev keyOut (key : BB84.Bits ℓ) (s : Bool) (f : Option Bool) : Option (BB84.Bits ℓ) :=
  if s then (if f = some true then some key else none) else none

theorem look_stepQK (v : Vals (KEY.Fields ℓ)) :
    Known (XK ℓ).res (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) (.inr .Look) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) (lookOut ℓ v).2)
      (writeAll [] [] [RegTy.of (Bool × Bool × Bool × Bool)] (lookOut ℓ v).1) := by
  have h := HRes.stepIs (KEY.hres ℓ) (.inr .Look) v
  unfold Known
  change _ ≫ (((KEY.O ℓ).iface.In (.inr .Look)) ◁ writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) ≫
    (XK ℓ).res.step (.inr .Look) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, KEY.hres, toProg_readC]
  rw [writeAll_eval_readAll, KEY.handle_E_Look_eq]
  simp only [QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV,
    AC.Prog.eval_ret, Iso.symm_hom, Iso.hom_inv_id_assoc]
  exact finishH_known _ _ _ _ _

theorem startA_step (v : Vals (KEY.Fields ℓ)) :
    Known (XK ℓ).res (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) (.inl (.inl .Start)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) (startA ℓ v)) (writeAll [] [] [] PUnit.unit) := by
  have h := HRes.stepIs (KEY.hres ℓ) (.inl (.inl .Start)) v
  unfold Known
  change _ ≫ (((KEY.O ℓ).iface.In (.inl (.inl .Start))) ◁ writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) ≫
    (XK ℓ).res.step (.inl (.inl .Start)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, KEY.hres, toProg_readC]
  rw [writeAll_eval_readAll, KEY.handle_A_Start_eq]
  simp [QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV, finishH_eq,
    assocJoin_nil_left_inv]

theorem startB_step (v : Vals (KEY.Fields ℓ)) :
    Known (XK ℓ).res (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) (.inl (.inr .Start)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) (startB ℓ v)) (writeAll [] [] [] PUnit.unit) := by
  have h := HRes.stepIs (KEY.hres ℓ) (.inl (.inr .Start)) v
  unfold Known
  change _ ≫ (((KEY.O ℓ).iface.In (.inl (.inr .Start))) ◁ writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) ≫
    (XK ℓ).res.step (.inl (.inr .Start)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, KEY.hres, toProg_readC]
  rw [writeAll_eval_readAll, KEY.handle_B_Start_eq]
  simp [QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV, finishH_eq,
    assocJoin_nil_left_inv]

theorem getA_step (v : Vals (KEY.Fields ℓ)) :
    Known (XK ℓ).res (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) (.inl (.inl .Get)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) (getA ℓ v))
      (writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ v.1 v.2.1 v.2.2.2.1, ())) := by
  have h := HRes.stepIs (KEY.hres ℓ) (.inl (.inl .Get)) v
  unfold Known
  change _ ≫ (((KEY.O ℓ).iface.In (.inl (.inl .Get))) ◁ writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) ≫
    (XK ℓ).res.step (.inl (.inl .Get)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, KEY.hres, toProg_readC]
  rw [writeAll_eval_readAll, KEY.handle_A_Get_eq]
  rcases sA with _ | _ <;> rcases fA with _ | (_ | _) <;>
  ·   simp only [QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV, keyOut,
        ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, AC.Prog.eval_ret, Iso.symm_hom,
        Iso.hom_inv_id_assoc, reduceCtorEq, Option.some.injEq, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or]
      exact finishH_known _ _ _ _ _

theorem getB_step (v : Vals (KEY.Fields ℓ)) :
    Known (XK ℓ).res (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) (.inl (.inr .Get)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) (getB ℓ v))
      (writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ v.1 v.2.2.1 v.2.2.2.2.1, ())) := by
  have h := HRes.stepIs (KEY.hres ℓ) (.inl (.inr .Get)) v
  unfold Known
  change _ ≫ (((KEY.O ℓ).iface.In (.inl (.inr .Get))) ◁ writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) v) ≫
    (XK ℓ).res.step (.inl (.inr .Get)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, KEY.hres, toProg_readC]
  rw [writeAll_eval_readAll, KEY.handle_B_Get_eq]
  rcases sB with _ | _ <;> rcases fB with _ | (_ | _) <;>
  ·   simp only [QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV, keyOut,
        ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, AC.Prog.eval_ret, Iso.symm_hom,
        Iso.hom_inv_id_assoc, reduceCtorEq, Option.some.injEq, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or]
      exact finishH_known _ _ _ _ _

/-! ### The same steps, on the fused systems -/

/-- QMEAS beside the other three, fused, simulates the pair. -/
noncomputable def HF1 := par_hom_written (XQ n) (pcQ n) (HRes.stepIs _) (F2 n m k ℓ t) (pc2 n m k ℓ t)
  (WRes.ofCode_stepIs _ _ _ _) (qQ n) _ (XQ_init n) (q2 n m k ℓ t) (v2 n m k ℓ t) rfl

/-- AUTH beside the two others, fused, simulates the pair. -/
noncomputable def HF2 := par_hom_written (XA n m k ℓ t) (pcA n m k ℓ t) (HRes.stepIs _) (F3 n) (pc3 n)
  (WRes.ofCode_stepIs _ _ _ _) (𝟙 _) (none, false, ()) (XA_init n m k ℓ t) (q3 n) (v3 n) rfl

/-- The copies' and KEY's fields, from each resource's. -/
noncomputable abbrev xsOf (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) (kf : Vals (KEY.Fields ℓ)) :
    Vals (Xs n m k ℓ t).Ts :=
  Vals.append (F1 n m k ℓ t).Ts (XK ℓ).Ts (Vals.append (F2 n m k ℓ t).Ts (XQ n).Ts
    (Vals.append (F3 n).Ts (XA n m k ℓ t).Ts (Vals.append XV.Ts (XB n).Ts vv vb) va) vq) kf

variable {n m k ℓ t}

theorem prep_stepX (vv vb va vq kf) (xθ : BB84.Bits n × BB84.Bits n) :
    Known (Xs n m k ℓ t).right.res (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf))
      (.inr (.inl (.inl (.inl .Prepare)))) (writeAll [] [] [RegTy.of (BB84.Bits n × BB84.Bits n)] (xθ, ()))
      (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va (prepQ n xθ vq) kf))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _ (.inr (.inr (.inl (.inl (.inl .Prepare))))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  exact prep_stepQ n vq xθ

theorem look_stepX (vv vb va vq kf) :
    Known (Xs n m k ℓ t).right.res (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf))
      (.inl .Look) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq (lookOut ℓ kf).2))
      (writeAll [] [] [RegTy.of (Bool × Bool × Bool × Bool)] (lookOut ℓ kf).1) := by
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _ (.inr (.inl .Look)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inl _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  exact look_stepQK ℓ kf

theorem measNone_stepX (vv vb va vq kf) (θ' : BB84.Bits n) (hv : (!vq.2.2.1 || vq.2.2.2.1) = true) :
    Known (Xs n m k ℓ t).right.res (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf))
      (.inr (.inl (.inl (.inr .Measure)))) (writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ()))
      (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf))
      (writeAll [] [] [RegTy.of (Option (BB84.Bits n))] (none, ())) := by
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _ (.inr (.inr (.inl (.inl (.inr .Measure))))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  exact measNone_step n vq θ' hv

theorem abSend_stepX (vv vb va vq kf) (msg : AliceMsg n m k ℓ t) :
    Known (Xs n m k ℓ t).right.res (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf))
      (.inr (.inl (.inr (.inl (.inl .Send))))) (writeAll [] [] ((AUTH.O (AliceMsg n m k ℓ t)).Q (.inl (.inl .Send))) (msg, ()))
      (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb (sendV msg va) vq kf))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _
    (.inr (.inr (.inl (.inr (.inl (.inl .Send)))))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  exact sendA_step _ va msg

theorem baSend_stepX (vv vb va vq kf) (msg : BobMsg n) :
    Known (Xs n m k ℓ t).right.res (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf))
      (.inr (.inl (.inr (.inr (.inl (.inr .Send)))))) (writeAll [] [] ((AUTHR.O (BobMsg n)).Q (.inl (.inr .Send))) (msg, ()))
      (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv (sendV msg vb) va vq kf))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _
    (.inr (.inr (.inl (.inr (.inr (.inl (.inr .Send))))))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (H3 n) rfl _ ?_
  exact sendB_step _ vb msg

theorem vbSend_stepX (vv vb va vq kf) (msg : Bool) :
    Known (Xs n m k ℓ t).right.res (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf))
      (.inr (.inl (.inr (.inr (.inr (.inr .Send)))))) (writeAll [] [] ((AUTHR.O Bool).Q (.inl (.inr .Send))) (msg, ()))
      (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t (sendV msg vv) vb va vq kf))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _
    (.inr (.inr (.inl (.inr (.inr (.inr (.inr .Send))))))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (H3 n) rfl _ ?_
  exact sendB_step _ vv msg

/-- **KEY's honest steps on the fused ideal system**: KEY's own, the rest carried. -/
theorem startA_stepF (v : Vals (post_secure.sim.Fields n m k ℓ t)) (vv vb va vq kf) :
    Known (Fs n m k ℓ t).res (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq kf))) (.inl (.inl .Start)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (startA ℓ kf))))
      (writeAll [] [] [] PUnit.unit) := by
  refine Known.besideRW_inl _ _ _ _ (Hs n m k ℓ t) rfl v ?_
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _ (.inl (.inl .Start)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inl _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  exact startA_step ℓ kf

variable (n m k ℓ t)

abbrev measP : (SIq n m k ℓ t).Port := .inr (.inl (.inl (.inr .Measure)))

theorem pcR_meas : pcR n m k ℓ t (measP n m k ℓ t) =
    extCode (XK ℓ).Ts (XK ℓ).qf (carryCode (F2 n m k ℓ t).Ts (F2 n m k ℓ t).qf ((QMEAS.hres n).pc (.inl (.inr .Measure)))) := rfl

/-- **Bob's measurement, on the fused system**: the question read and the inbox measured; nothing else is touched. -/
noncomputable def measC : QCode (Interface.empty (C := QSys))
    (regs ((SIq n m k ℓ t).Q (measP n m k ℓ t)) ++ᶜ ((SIq n m k ℓ t).QIn (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf))
    ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) (BB84.Bits n) :=
  (pcR n m k ℓ t (measP n m k ℓ t) (xsOf n m k ℓ t (none, false, ()) (none, false, ()) (none, false, ())
    (none, false, true, false, ()) ((fun _ => false), false, false, none, none, false, false, false, false, ()))).bind
      fun r => .done (r.1.1.getD fun _ => false)

variable {n m k ℓ t}

set_option maxHeartbeats 400000 in
theorem meas_code (vv vb va pr tk kf) :
    pcR n m k ℓ t (measP n m k ℓ t) (xsOf n m k ℓ t vv vb va (pr, tk, true, false, ()) kf) =
      (measC n m k ℓ t).bind fun y => .done ((some y, ()), xsOf n m k ℓ t vv vb va (pr, tk, true, true, ()) kf) := by
  simp only [measC, QCode.bind_assoc, pcR_meas, extCode, carryCode, Vals.split_append, HRes.pc, fullCode, wholeCode,
    QMEAS.hres]
  rw [QMEAS.handle_B_Measure_eq]
  simp only [readV, ownV, mergeV, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, QCode.bind,
    QCode.readC, QCode.place, QCode.extend, QCode.reindex, Option.getD_some]


variable (n m k ℓ t) in
/-- Bob's bases written as the question, in front of the copies' quantum fields. -/
noncomputable abbrev Pre (θ' : BB84.Bits n) : ctx ([] ++ᶜ post_secure.sim.QFields) ⊗ ctx (Xs n m k ℓ t).qf ⟶
    ctx (regs ((SIq n m k ℓ t).Q (measP n m k ℓ t)) ++ᶜ ((SIq n m k ℓ t).QIn (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf)) :=
  ((writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ())) ▷ ctx (Xs n m k ℓ t).qf) ≫
    (assocJoin (regs ((SIq n m k ℓ t).Q (measP n m k ℓ t))) ((SIq n m k ℓ t).QIn (measP n m k ℓ t))
      (Xs n m k ℓ t).qf).hom

variable (n m k ℓ t) in
/-- After Bob's measurement: the quantum fields back behind the simulator's context. -/
noncomputable abbrev Jm : ctx ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) ⟶
    ctx ([] ++ᶜ post_secure.sim.QFields) ⊗ ctx (Xs n m k ℓ t).qf :=
  (λ_ _).inv ≫ (ctx ([] ++ᶜ post_secure.sim.QFields) ◁ ((join [] (Xs n m k ℓ t).qf).inv ≫ (λ_ _).hom))

/-- **Bob measures on the fused system**, something being there to measure: the measuring code, then in each branch
the fields with `measured` set and the outcome answered. -/
theorem meas_stepX (vv vb va pr tk kf) (θ' : BB84.Bits n) :
    ((writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ())) ▷ ctx (Xs n m k ℓ t).qf) ≫
      ((SIq n m k ℓ t).iface.In (measP n m k ℓ t) ◁
        writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va (pr, tk, true, false, ()) kf)) ≫
      (Xs n m k ℓ t).right.res.step (measP n m k ℓ t) =
    Pre n m k ℓ t θ' ≫ ((measC n m k ℓ t).toProg fun y => .ret (((join [] (Xs n m k ℓ t).qf).inv ≫ (λ_ _).hom ≫
        writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va (pr, tk, true, true, ()) kf)) ≫
        (λ_ (Xs n m k ℓ t).right.res.State).inv ≫
        ((writeAll [] [] [RegTy.of (Option (BB84.Bits n))] (some y, ())) ▷ (Xs n m k ℓ t).right.res.State))).eval := by
  have h := WRes.stepIs_right _ _ (Xs_stepIs n m k ℓ t) (measP n m k ℓ t)
    (xsOf n m k ℓ t vv vb va (pr, tk, true, false, ()) kf)
  rw [h, show (pcXs n m k ℓ t).right (measP n m k ℓ t) (xsOf n m k ℓ t vv vb va (pr, tk, true, false, ()) kf) = _
    from meas_code vv vb va pr tk kf]
  rw [QCode.toProg_bind, Category.assoc]
  refine congrArg (fun z => _ ≫ _ ≫ z) (eval_toProg_congr _ fun y => ?_)
  simp only [Category.assoc]
  exact (Iso.eq_inv_comp _).mpr (finishH_known _ _ _ _ _)

theorem startB_stepF (v : Vals (post_secure.sim.Fields n m k ℓ t)) (vv vb va vq kf) :
    Known (Fs n m k ℓ t).res (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq kf))) (.inl (.inr .Start)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (startB ℓ kf))))
      (writeAll [] [] [] PUnit.unit) := by
  refine Known.besideRW_inl _ _ _ _ (Hs n m k ℓ t) rfl v ?_
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _ (.inl (.inr .Start)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inl _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  exact startB_step ℓ kf

theorem getA_stepF (v : Vals (post_secure.sim.Fields n m k ℓ t)) (vv vb va vq kf) :
    Known (Fs n m k ℓ t).res (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq kf))) (.inl (.inl .Get)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (getA ℓ kf))))
      (writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ kf.1 kf.2.1 kf.2.2.2.1, ())) := by
  refine Known.besideRW_inl _ _ _ _ (Hs n m k ℓ t) rfl v ?_
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _ (.inl (.inl .Get)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inl _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  exact getA_step ℓ kf

theorem getB_stepF (v : Vals (post_secure.sim.Fields n m k ℓ t)) (vv vb va vq kf) :
    Known (Fs n m k ℓ t).res (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq kf))) (.inl (.inr .Get)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (getB ℓ kf))))
      (writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ kf.1 kf.2.2.1 kf.2.2.2.2.1, ())) := by
  refine Known.besideRW_inl _ _ _ _ (Hs n m k ℓ t) rfl v ?_
  change Known ((PK n m k ℓ t).res.restrict (ρs n m k ℓ t).toRelabel) _ (.inl (.inr .Get)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inl _ _ _ _ _ (HK n m k ℓ t) rfl _ ?_
  exact getB_step ℓ kf

end ACBB84
