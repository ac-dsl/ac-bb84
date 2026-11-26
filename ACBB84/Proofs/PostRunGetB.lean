/-
# `post_secure`, S1: Bob's `Get`, from normal written fields, as one step of the run

The same obligation as `startB_step_eq` (`PostRunStepB`) at Bob's `Get`. Nothing runs against a bystander here: at `Get`
the catch-up only sends Bob's verdict (a known step of the copies), and Bob's handler is a known run of the copies
(`bobGet_run`), so both sides are fields written (`Known`), and what is left is that the fields and the answer agree on
normal fields (`getB_vals`).
-/
import ACBB84.Proofs.PostRunStepB

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]
variable {I J : QIface C}

theorem stack_ports_g (X : WRes I) (pc : PortCode I X.Ts X.qf) (Y : HConv I J) (j : J.Port) (q : Vals (J.Q j))
    (u : Vals (Y.Ts ++ X.Ts)) (g : Vals (J.A j) → Vals (J.A j)) :
    ((stackHandle X pc Y j q u).toProg fun r => .ret
        (backMap (J.QOut j) ((fun _ => 𝟙 _ : Vals (Y.Ts ++ X.Ts) → (ctx (Y.qf ++ᶜ X.qf) ⟶ ctx (Y.qf ++ᶜ X.qf))) r.2) ≫
          leafFinW (J.QOut j) (J.A j) Y X (g r.1) (Vals.split Y.Ts X.Ts r.2).1 (Vals.split Y.Ts X.Ts r.2).2)).eval =
      backMap (J.QIn j) (𝟙 _) ≫ eqToHom (congrArg ctx (capp_assoc (J.QIn j) Y.qf X.qf).symm) ≫
        (((Y.handle j q (Vals.split Y.Ts X.Ts u).1).interpW X.Ts X.qf pc (Vals.split Y.Ts X.Ts u).2).toProg fun r =>
          .ret (leafFinRW (J.QOut j) (J.A j) Y X (g r.1.1) r.1.2 r.2)).eval := by
  simp only [stackHandle, QCode.reindex, QCode.reindexOut, QCode.toProg, QCode.toProg_bind, eval_precomp,
    eqToIso.hom, backMap_id, Category.id_comp, Vals.split_append]
  refine congrArg (_ ≫ ·) (congrArg Prog.eval (congrArg _ (funext fun r => ?_)))
  rw [Prog.precomp, eqToHom_leafFinW]

/-- **A stacked port, from the fields written, with the answer's classical part changed**. -/
theorem eval_stackHandle_run_g (X : WRes I) (pc : PortCode I X.Ts X.qf) (hX : X.StepIs pc) (Y : HConv I J)
    (j : J.Port) (q : Vals (J.Q j)) (v : Vals Y.Ts) (w : Vals X.Ts) (g : Vals (J.A j) → Vals (J.A j)) :
    ((stackHandle X pc Y j q (Vals.append _ _ v w)).toProg fun r =>
        .ret (QCode.finishH (J.QOut j) (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (J.A j) (g r.1) r.2)).eval =
      eqToHom (congrArg ctx (capp_assoc (J.QIn j) Y.qf X.qf).symm) ≫ (join (J.QIn j ++ᶜ Y.qf) X.qf).inv ≫
        ((ctx (J.QIn j ++ᶜ Y.qf) ◁ writeAll [] X.qf X.Ts w) ≫
          run X.res ((Y.handle j q v).toProg fun r => .ret (QCode.finishH (J.QOut j) Y.qf Y.Ts (J.A j) (g r.1) r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin Y.Ts Y.qf X.Ts X.qf) := by
  refine (eval_toProg_congr _ fun (r : Vals (J.A j) × Vals (Y.Ts ++ X.Ts)) =>
    finishH_gJoin (J.QOut j) (J.A j) Y X (g r.1) r.2).trans ?_
  have h := eval_toProg_comp (stackHandle X pc Y j q (Vals.append _ _ v w))
    (fun r => .ret (backMap (J.QOut j) ((fun _ => 𝟙 _ : Vals (Y.Ts ++ X.Ts) → (ctx (Y.qf ++ᶜ X.qf) ⟶
      ctx (Y.qf ++ᶜ X.qf))) r.2) ≫ leafFinW (J.QOut j) (J.A j) Y X (g r.1) (Vals.split Y.Ts X.Ts r.2).1
        (Vals.split Y.Ts X.Ts r.2).2)) (ctx (regs (J.A j) ++ᶜ J.QOut j) ◁ gJoin Y.Ts Y.qf X.Ts X.qf)
  simp only [AC.Prog.eval_ret] at h
  rw [← h, stack_ports_g X pc Y j q (Vals.append _ _ v w) g]
  simp only [Vals.split_append, backMap_id, Category.id_comp, leafFinRW, Category.assoc]
  have h2 := eval_toProg_comp ((Y.handle j q v).interpW X.Ts X.qf pc w)
    (fun r => .ret ((join (J.QOut j ++ᶜ Y.qf) X.qf).inv ≫
      (QCode.finishH (J.QOut j) Y.qf Y.Ts (J.A j) (g r.1.1) r.1.2 ▷ ctx X.qf) ≫
        ((ctx (regs (J.A j) ++ᶜ J.QOut j) ⊗ ctx (regs Y.Ts ++ᶜ Y.qf)) ◁ writeAll [] X.qf X.Ts r.2)))
    (α_ (ctx (regs (J.A j) ++ᶜ J.QOut j)) (ctx (regs Y.Ts ++ᶜ Y.qf)) (ctx (regs X.Ts ++ᶜ X.qf))).hom
  simp only [AC.Prog.eval_ret, Category.assoc] at h2
  rw [← h2, reassoc_of% (run_toProg_interpW X pc hX (Y.handle j q v)
    (fun r => QCode.finishH (J.QOut j) Y.qf Y.Ts (J.A j) (g r.1) r.2) w), Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
/-- **A converter's end beside the system's fields**: the question's fields joined, the converter's end beside the
system's fields, then the fields joined, is one end over all the fields. (Generic in the converter, the system and
the answer; stated on abstract ones, the proof is structural, not a unfolding: 1.2k heartbeats, against 60k on the
concrete `bobY`, `Xb`.) -/
theorem finishH_joinY {As : List (RegTy C)} (Y : HConv I J) (X : WRes I) (a : Vals As) (y' : Vals Y.Ts) (xs' : Vals X.Ts) :
    (join ([] ++ᶜ Y.qf) X.qf).inv ≫ (QCode.finishH [] Y.qf Y.Ts As a y' ▷ ctx X.qf) ≫
      (_ ◁ writeAll [] X.qf X.Ts xs') ≫ (α_ _ _ _).hom ≫ (_ ◁ gJoin Y.Ts Y.qf X.Ts X.qf) =
      eqToHom (congrArg ctx (capp_assoc [] Y.qf X.qf)) ≫
        QCode.finishH [] (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) As a (Vals.append _ _ y' xs') := by
  rw [finishH_gJoin (X := X)]
  beta_reduce
  rw [backMap_id, Category.id_comp]
  conv_rhs => rw [← Category.assoc, eqToHom_leafFinW]
  simp only [Vals.split_append, leafFinRW, Category.assoc]
end ACLang

namespace ACBB84
variable {n m k ℓ t : ℕ}

theorem runeW_step_getB : (RUNeW n m k ℓ t).res.step (.inl .Get) =
    (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Get)) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)) := by
  change ((RUNe n m k ℓ t).restrict (rIF n m k ℓ t)).step (.inl .Get) = _
  rw [Resource.restrict_step]
  show (eqToHom (Eq.refl (𝟙_ QSys)) ▷ _) ≫ (RUNe n m k ℓ t).step (.inl (.inr .Get)) ≫
    (eqToHom (Eq.refl (ctx (regs [RegTy.of (Option (BB84.Bits ℓ))] ++ᶜ []))) ▷ _) = _
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

theorem CU_gonly (g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    CU n m k ℓ t false false false g v c = semGB n m k ℓ t g v c := by
  cu_unfold

theorem tail_aux {C : Type _} [Category C] [MonoidalCategory C] {X S D O : C} (W : X ⟶ S) (R : S ⟶ D) (P : X ⟶ D)
    (hw : W ≫ R = P) (ao : 𝟙_ C ⟶ O) :
    ((λ_ X).hom ≫ W ≫ (λ_ S).inv ≫ (ao ▷ S)) ≫ (O ◁ R) = (λ_ X).hom ≫ P ≫ (λ_ D).inv ≫ (ao ▷ D) := by
  subst hw
  simp only [Category.assoc]
  rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc]

set_option maxRecDepth 20000 in
theorem lhsGetB (v : SF n m k ℓ t) (vv vb va vq) (key : BB84.Bits ℓ) (sA sB : Bool) (fA fB : Option Bool)
    (v' : SF n m k ℓ t) (c' : Cop n m k ℓ t) (hs : semGB n m k ℓ t sB v (vv, vb, va, vq) = .det v' c') {D : QSys}
    (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    ((IF n m k ℓ t).iface.In (.inl .Get) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
      (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (key, sA, sB, fA, fB, false, false, false, false, ())))) ≫
      (RUNeW n m k ℓ t).res.step (.inl .Get) ≫
      ((IF n m k ℓ t).iface.Out (.inl .Get) ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk) =
    (λ_ _).hom ≫ kk (Vals.append _ _ v' (xsC n m k ℓ t c' (key, sA, sB, fA, fB, false, false, false, false, ()))) ≫
      (λ_ _).inv ≫ (writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ key sB fB, ()) ▷ D) := by
  have h := eager_written (n := n) (m := m) (k := k) (ℓ := ℓ) (t := t) (.inr .Get) (getB ℓ) (writeAll [] [] [] PUnit.unit)
    (fun K => writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ K.1 K.2.2.1 K.2.2.2.2.1, ()))
    (fun v c K => by
      obtain ⟨vv, vb, va, vq⟩ := c
      exact getB_stepF v vv vb va vq K) v ⟨vv, vb, va, vq⟩ (key, sA, sB, fA, fB, false, false, false, false, ())
  rw [writeAll_nil, id_whiskerRight, Category.id_comp] at h
  have hc : CUk (getB ℓ (key, sA, sB, fA, fB, false, false, false, false, ())) v ⟨vv, vb, va, vq⟩ = .det v' c' := by
    refine (CU_gonly _ _ _).trans ?_
    simpa using hs
  rw [hc] at h
  rw [runeW_step_getB]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  have hw : wF (lookOut ℓ (getB ℓ (key, sA, sB, fA, fB, false, false, false, false, ()))).2 v' c' ≫
      readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk =
      kk (Vals.append _ _ v' (xsC n m k ℓ t c' (key, sA, sB, fA, fB, false, false, false, false, ()))) :=
    writeAll_readE _ _ _ _
  exact tail_aux _ _ _ hw _

/-- **Equal values, equal fields written and equal answers**: the shape of both sides' result. -/
theorem tail_eq {C : Type _} [Category C] [MonoidalCategory C] {X S O : C} {α : Type _} {Ts : Type _} (Wf : Ts → (X ⟶ S))
    (Af : α → (𝟙_ C ⟶ O)) {P P' : Ts} {a a' : α} (hP : P = P') (ha : a = a') :
    (λ_ X).hom ≫ Wf P ≫ (λ_ S).inv ≫ (Af a ▷ S) = (λ_ X).hom ≫ Wf P' ≫ (λ_ S).inv ≫ (Af a' ▷ S) := by
  subst hP ha; rfl

/-- **A key written in front of the fields, at a body's end**: the fields written, then the key put in front. -/
theorem finishH_cons_ins (qf : List QSys) (T : RegTy QSys) (Ts As : List (RegTy QSys)) (a : Vals As) (x : T.X)
    (vs : Vals Ts) :
    QCode.finishH [] qf (T :: Ts) As a (x, vs) =
      QCode.finishH [] qf Ts As a vs ≫ (ctx (regs As ++ᶜ []) ◁ ins x _) := by
  rw [finishH_eq, finishH_eq]
  erw [writeAll_cons_ins qf T Ts x vs]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- **The answer map of the ideal key source at Bob's `Get`**: whoever gets a key gets the drawn one. -/
abbrev gGetB (K : BB84.Bits ℓ) (a : Vals ((KEY.B ℓ).A .Get)) : Vals ((KEY.B ℓ).A .Get) := (a.1.map fun _ => K, a.2)

set_option maxRecDepth 20000 in
/-- **The run's step at Bob's `Get`, from its fields written**: his handler run against the real world's copies
and Alice on his ports, the answer changed to the drawn key, the fields joined, the key put back in front. -/
theorem runR_getB (K : BB84.Bits ℓ) (b : Vals (bobY n m k ℓ t).Ts) (w : Vals (Xb n m k ℓ t).Ts) :
    ((IF n m k ℓ t).iface.In (.inl .Get) ◁ writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts)
        (K, Vals.append _ _ b w)) ≫ (RUN n m k ℓ t (κIdeal n m k ℓ t)).res.step (.inl .Get) =
      (assocJoin (regs []) [] (Fb n m k ℓ t).qf).hom ≫
        eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).symm) ≫
        (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
        ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts w) ≫
          run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Get ⟨⟩ b).toProg fun r =>
              .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Get) (gGetB K r.1) r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫
        (_ ◁ ins K _) := by
  refine (WRes.ofCode_stepIs _ _ _ _ _ _).trans ?_
  simp only [PortCode.withField, QCode.toProg_bind, QCode.toProg]
  refine congrArg (_ ≫ ·) ?_
  have hK : ∀ a : Vals ((KEY.B ℓ).A .Get) × Vals (Fb n m k ℓ t).Ts,
      QCode.finishH [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) ((KEY.B ℓ).A .Get)
        (κIdeal n m k ℓ t (.inl .Get) K a.2 a.1) (K, a.2) =
      (Prog.ret (P := Interface.empty (C := QSys)) (QCode.finishH [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts ((KEY.B ℓ).A .Get) (gGetB K a.1) a.2)).eval ≫
        (_ ◁ ins K _) := fun a => by
    rw [AC.Prog.eval_ret, finishH_eq, finishH_eq]
    erw [writeAll_cons_ins (Fb n m k ℓ t).qf (KT ℓ) (Fb n m k ℓ t).Ts K a.2]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rfl
  simp only [hK]
  rw [← eval_toProg_comp]
  change ((stackHandle (Xb n m k ℓ t).left (pcXb n m k ℓ t).left (bobY n m k ℓ t) .Get ⟨⟩
    (Vals.append _ _ b w)).toProg _).eval ≫ _ = _
  refine (congrArg (· ≫ _) (eval_stackHandle_run_g (Xb n m k ℓ t).left (pcXb n m k ℓ t).left
    (WRes.stepIs_left _ _ (Xb_stepIs n m k ℓ t)) (bobY n m k ℓ t) .Get ⟨⟩ b w (gGetB K))).trans ?_
  simp only [Category.assoc]

set_option maxRecDepth 20000 in
theorem bobGet_run_k {B : QSys} (κ : Vals ((KEY.B ℓ).A .Get) × Vals (bobY n m k ℓ t).Ts → (ctx ([] ++ᶜ (bobY n m k ℓ t).qf ) ⟶ B))
    (b : Vals (post.bob.Fields n)) (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) :
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq))) ≫
      run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Get ⟨⟩ b).toProg fun r => .ret (κ r)) =
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t (bGetVv b va vv) vb va vq))) ≫
      (κ ((bGetOut b va, ()), bGetB b va) ▷ _) := by
  obtain ⟨θ', yb, ms, jd, ⟨⟩⟩ := b
  show _ ≫ run _ ((QCode.rename _ (post.bob.handle_B_Get n m k ℓ t ⟨⟩ _)).toProg _) = _
  unfold post.bob.handle_B_Get
  cases ms
  · simp only [Bool.not_false, ite_true, QCode.rename, QCode.toProg, bGetVv, bGetB, bGetOut, bHeard,
      Bool.false_eq_true, ite_false, Option.isSome_none, Bool.or_false]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, QCode.rename]
    refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (abRecv_stepXb y vv vb va vq)).trans ?_
    obtain ⟨sa, da, ⟨⟩⟩ := va
    cases da
    · simp only [recvV, Bool.false_eq_true, ite_false, QCode.rename, QCode.toProg, bGetVv, bGetB, bGetOut,
        bHeard, ite_true, Option.isSome_none, Bool.or_false]
      rfl
    · cases sa with
      | none =>
        simp only [recvV, ite_true, QCode.rename, QCode.toProg, bGetVv, bGetB, bGetOut, bHeard,
          Option.isSome_none, Bool.or_false]
        rfl
      | some msg =>
        simp only [recvV, ite_true]
        cases jd
        · simp only [Bool.not_false, ite_true, QCode.rename]
          refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
            (vbSend_stepXb y vv vb _ vq (bobFinish (ℓ := ℓ) yb θ' msg).1)).trans ?_
          simp only [QCode.toProg, bGetVv, bGetB, bGetOut, bHeard, ite_true]
          rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, QCode.rename, QCode.toProg, bGetVv, bGetB,
            bGetOut, bHeard, ite_true]
          rfl

/-- **Bob's end on the top fused layer**: `finishH_joinY` for Bob's converter and the copies beneath. (Port-independent:
the answer `a` is any.) -/
theorem finishH_bobJoin {As : List (RegTy QSys)} (a : Vals As) (y' : Vals (bobY n m k ℓ t).Ts)
    (xs' : Vals (Xb n m k ℓ t).Ts) :
    (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
      (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts As a y' ▷ ctx (Xb n m k ℓ t).qf) ≫
      (_ ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs') ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) =
      eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).left.qf)) ≫
        QCode.finishH [] ((bobY n m k ℓ t).qf ++ᶜ (Xb n m k ℓ t).left.qf)
          ((bobY n m k ℓ t).Ts ++ (Xb n m k ℓ t).left.Ts) As a (Vals.append _ _ y' xs') :=
  finishH_joinY (bobY n m k ℓ t) (Xb n m k ℓ t).left a y' xs'

set_option maxRecDepth 20000 in
/-- **Bob's `Get` on the run with the ideal key source, from fields written.** -/
theorem getB_real (K : BB84.Bits ℓ) (b : Vals (post.bob.Fields n)) (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) :
    ((IF n m k ℓ t).iface.In (.inl .Get) ◁ writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts)
        (K, Vals.append _ _ b (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))) ≫
      (RUN n m k ℓ t (κIdeal n m k ℓ t)).res.step (.inl .Get) =
    (λ_ _).hom ≫ writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts)
        (K, Vals.append _ _ (bGetB b va) (Vals.append _ _ y (xsF n m k ℓ t (bGetVv b va vv) vb va vq))) ≫ (λ_ _).inv ≫
      (writeAll [] [] ((KEY.B ℓ).A .Get) (gGetB K (bGetOut b va, ())) ▷ _) := by
  refine (runR_getB K b (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq))).trans ?_
  rw [bobGet_run_k (fun r => QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts
    ((KEY.B ℓ).A .Get) (gGetB K r.1) r.2) b y vv vb va vq]
  have e1 := finishH_bobJoin (n := n) (m := m) (k := k) (ℓ := ℓ) (t := t) (gGetB K (bGetOut b va, ())) (bGetB b va)
    (Vals.append _ _ y (xsF n m k ℓ t (bGetVv b va vv) vb va vq))
  rw [whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% e1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    assocJoin_nil_left_hom]
  rw [← finishH_cons_ins ((bobY n m k ℓ t).qf ++ᶜ (Xb n m k ℓ t).left.qf) (KT ℓ)
    ((bobY n m k ℓ t).Ts ++ (Xb n m k ℓ t).left.Ts) ((KEY.B ℓ).A .Get) (gGetB K (bGetOut b va, ())) K]
  exact finishH_known _ _ _ _ _

/-- **`NRun_shape`, with the run order kept**: the flags are the normaliser's, each implying the one before. -/
theorem NRun_shape' (u : Vals (Fs n m k ℓ t).Ts) :
    ∃ (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
      (aS ms db an da jd dv : Bool) (vq : Vals (QMEAS.Fields n)) (key : BB84.Bits ℓ) (sB : Bool),
      (db = true → ms = true) ∧ (an = true → db = true) ∧ (da = true → an = true) ∧ (jd = true → da = true) ∧
      NRun n m k ℓ t u = Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts
        (x, θ, π, pa, au, θ', y, aS, ms, db, an, da, jd, dv, da, ())
        (xsOf n m k ℓ t (if jd then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none, dv, ())
          (if ms then some θ' else none, db, ())
          (if an then some (aliceMsg x θ π pa au θ') else none, da, ()) vq
          (key, aS, sB || ms, if dv then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none,
            if da then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none,
            false, false, false, false, ())) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts a b :=
    ⟨_, _, (Vals.append_split _ _ _).symm⟩
  obtain ⟨vv, vb, va, vq, kf, rfl⟩ : ∃ vv vb va vq kf, b = xsOf n m k ℓ t vv vb va vq kf :=
    ⟨_, _, _, _, _, (xsOf_split _).symm⟩
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := a
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := kf
  obtain ⟨sv, dv, ⟨⟩⟩ := vv
  obtain ⟨sb, db, ⟨⟩⟩ := vb
  obtain ⟨sa, da, ⟨⟩⟩ := va
  obtain ⟨pr, tk, rd, mq, ⟨⟩⟩ := vq
  unfold NRun
  refine ⟨x, θ, π, pa, au, θ', y, aS, ms, db && ms, an && (db && ms), da && (an && (db && ms)),
    jd && (da && (an && (db && ms))), dv && (jd && (da && (an && (db && ms)))),
    (if aS then some (x, θ) else none, tk, rd, ms, ()), key, sB, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp

theorem bobFinish_map {m k ℓ t : ℕ} (K : BB84.Bits ℓ) (y θ' : BB84.Bits n) (a : AliceMsg n m k ℓ t) :
    (bobFinish y θ' a).2.map (fun _ => K) = if (bobFinish y θ' a).1 = true then some K else none := by
  obtain ⟨θ, π, v, pa, au, tag⟩ := a
  unfold bobFinish
  rcases hs : sift m k θ θ' with _ | s
  · simp [hs]
  · by_cases hc : testBits y s π = v ∧ hash au (rawKey y s π) = tag <;> simp [hs, hc]

theorem semGB_eq (g : Bool) (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms db an da jd dv : Bool) (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) :
    semGB n m k ℓ t g (x, θ, π, pa, au, θ', y, aS, ms, db, an, da, jd, dv, da, ()) (vv, vb, va, vq) =
      .det (x, θ, π, pa, au, θ', y, aS, ms, db, an, da, (g && (da && !jd)) || jd, dv, da, ())
        ((if (g && (da && !jd)) = true then sendV (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 vv else vv),
          vb, va, vq) := by
  unfold semGB
  cases g <;> cases da <;> cases jd <;> simp

theorem getB_vals (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (ms db an da jd : Bool) (sB : Bool) (key : BB84.Bits ℓ) (vv : Vals (AUTHR.Fields Bool))
    (h1 : db = true → ms = true) (h2 : an = true → db = true) (h3 : da = true → an = true) (h4 : jd = true → da = true) :
    bGetB (n := n) (m := m) (k := k) (ℓ := ℓ) (t := t) (θ', y, ms, jd, ())
        (if an then some (aliceMsg x θ π pa au θ') else none, da, ()) =
      (θ', y, ms, ((sB || ms) && (da && !jd)) || jd, ()) ∧
    bGetVv (θ', y, ms, jd, ()) (if an then some (aliceMsg x θ π pa au θ') else none, da, ()) vv =
      (if ((sB || ms) && (da && !jd)) = true then sendV (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 vv else vv) ∧
    (keyOut ℓ key (sB || ms) (if da then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none), ()) =
      ((bGetOut (θ', y, ms, jd, ()) (if an then some (aliceMsg x θ π pa au θ') else none, da, ())).map (fun _ => key), ()) := by
  cases ms <;> cases da <;> cases an <;> cases db <;> cases jd <;> simp_all [bGetB, bGetVv, bGetOut, bHeard, recvV, keyOut, bobFinish_map]

/-- **The fields kept**, from fields in the normaliser's shape. -/
theorem projRun_getB (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms db an da jd dv : Bool) (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) (kf : Vals (KEY.Fields ℓ)) :
    projRun n m k ℓ t (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts
        (x, θ, π, pa, au, θ', y, aS, ms, db, an, da, jd, dv, da, ()) (xsOf n m k ℓ t vv vb va vq kf)) =
      (kf.1, Vals.append (bobY n m k ℓ t).Ts _ (θ', y, ms, jd, ())
        (Vals.append (aliceY n m k ℓ t).Ts _ (x, θ, π, pa, au, aS, an, ()) (xsF n m k ℓ t vv vb va vq))) := rfl

set_option maxRecDepth 20000 in
/-- **Bob's `Get`, from normal written fields**: the eager run's step, then the map of states, is the run's step (with
the ideal key source) from the image of the fields. This is the `hstep` of `homOn_of_written` at this port, for
`R₁ := RUNeW`, `S := (RUN κIdeal).res`, `N := NRun`, `k := fun u => writeAll … (projRun u)`. -/
theorem getB_step_eq (u : Vals (Fs n m k ℓ t).Ts) :
    ((IF n m k ℓ t).iface.In (.inl .Get) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NRun n m k ℓ t u)) ≫
      (RUNeW n m k ℓ t).res.step (.inl .Get) ≫
      ((IF n m k ℓ t).iface.Out (.inl .Get) ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        fun u => writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t u)) =
    ((IF n m k ℓ t).iface.In (.inl .Get) ◁
        writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t (NRun n m k ℓ t u))) ≫
      (RUN n m k ℓ t (κIdeal n m k ℓ t)).res.step (.inl .Get) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, db, an, da, jd, dv, vq, key, sB, h1, h2, h3, h4, h⟩ := NRun_shape' u
  rw [h]
  obtain ⟨e1, e2, e3⟩ := getB_vals x θ π pa au θ' y ms db an da jd sB key
    (if jd then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none, dv, ()) h1 h2 h3 h4
  have hI := lhsGetB (x, θ, π, pa, au, θ', y, aS, ms, db, an, da, jd, dv, da, ())
    (if jd then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none, dv, ())
    (if ms then some θ' else none, db, ()) (if an then some (aliceMsg x θ π pa au θ') else none, da, ()) vq key aS (sB || ms)
    (if dv then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none)
    (if da then some (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 else none) _ _
    (semGB_eq (sB || ms) x θ π pa au θ' y aS ms db an da jd dv _ _ _ _)
    (fun u => writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t u))
  rw [hI, projRun_getB, projRun_getB]
  dsimp only
  rw [getB_real key (θ', y, ms, jd, ()) (x, θ, π, pa, au, aS, an, ()), e1, e2, e3]
  dsimp only [gGetB]
  rfl
end ACBB84
