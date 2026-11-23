/-
# `post_secure`, S1: known steps of the real world, fused

Alice and Bob are converters beside the ports they pass on (`besideW`); a known step of the system beneath at a port
passed on is a known step of the fused one, the converter's fields carried (`Known.besideW_inr`).
-/
import ACBB84.Proofs.PostRunK

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]

/-- **A known step at a port a converter beside passes on**, the converter's fields carried. -/
theorem Known.besideW_inr {A I J : QIface C} (X : WRes (I.sum A)) (pc : PortCode (I.sum A) X.Ts X.qf) (Y : HConv I J)
    (init : 𝟙_ C ⟶ ctx (regs (Y.Ts ++ X.Ts) ++ᶜ (Y.qf ++ᶜ X.qf)))
    (H : Resource.Hom (besideW X pc Y init).res
      ((attach (Y.conv.parL A.iface) (X.res.restrict (QIface.sumRelabel I A))).restrict (QIface.unsumRelabel J A)))
    (hh : H.h = readE _ _ fun u => 𝟙 _ ≫ (join Y.qf X.qf).inv ≫
      (writeAll [] Y.qf Y.Ts (Vals.split Y.Ts X.Ts u).1 ⊗ₘ writeAll [] X.qf X.Ts (Vals.split Y.Ts X.Ts u).2))
    (y : Vals Y.Ts) {a : A.Port} {qi : 𝟙_ C ⟶ A.iface.In a} {ao : 𝟙_ C ⟶ A.iface.Out a} {v v' : Vals X.Ts}
    (h : Known X.res (writeAll [] X.qf X.Ts v) (.inr a) qi (writeAll [] X.qf X.Ts v') ao) :
    Known (besideW X pc Y init).res (writeAll [] (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (Vals.append _ _ y v)) (.inr a) qi
      (writeAll [] (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (Vals.append _ _ y v')) ao := by
  refine Known.fused _ _ (WRes.ofCode_stepIs _ _ _ _) H _ hh (gJoin _ _ _ _) (gJoin_written _ _ _ _) ?_
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  dsimp only [QIface.unsumRelabel, id]
  have hX : Known (X.res.restrict (QIface.sumRelabel I A)) (writeAll [] X.qf X.Ts v) (.inr a) qi
      (writeAll [] X.qf X.Ts v') ao := Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) h)
  have h' := Known.precomp _ (𝟙 _ ≫ (join Y.qf X.qf).inv) (show Known (attach (Y.conv.parL A.iface)
      (X.res.restrict (QIface.sumRelabel I A))) (writeAll [] Y.qf Y.Ts y ⊗ₘ writeAll [] X.qf X.Ts v) (.inr a) qi
      (writeAll [] Y.qf Y.Ts y ⊗ₘ writeAll [] X.qf X.Ts v') ao by
    unfold Known at hX ⊢
    simp only [attach, Converter.parL, run_pass, Category.assoc]
    exact known_braided _ _ hX)
  simp only [Vals.split_append, Category.assoc] at h' ⊢
  exact h'

end ACLang

namespace ACBB84

variable (n m k ℓ t : ℕ)

/-- The copies' fields, from each copy's. -/
noncomputable abbrev xsF (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) : Vals (F1 n m k ℓ t).Ts :=
  Vals.append (F2 n m k ℓ t).Ts (XQ n).Ts
    (Vals.append (F3 n).Ts (XA n m k ℓ t).Ts (Vals.append XV.Ts (XB n).Ts vv vb) va) vq

variable {n m k ℓ t}

/-- What a channel's receiver gets: the message, once delivered. -/
abbrev recvV {M : Type} [CanHold QSys (Option M)] [CanHold QSys M] (v : Vals (AUTH.Fields M)) : Option M :=
  match v with
  | (st, dl, ()) => if dl then st else none

theorem recvB_step (M : Type) [CanHold QSys (Option M)] [CanHold QSys M] (v : Vals (AUTH.Fields M)) :
    Known (AUTH.hres M).toW.res (writeAll [] (AUTH.QFields M) (AUTH.Fields M) v) (.inl (.inr .Receive))
      (writeAll [] [] [] PUnit.unit) (writeAll [] (AUTH.QFields M) (AUTH.Fields M) v)
      (writeAll [] [] [RegTy.of (Option M)] (recvV v, ())) := by
  have h := HRes.stepIs (AUTH.hres M) (.inl (.inr .Receive)) v
  unfold Known
  change _ ≫ (((AUTH.O M).iface.In (.inl (.inr .Receive))) ◁ writeAll [] (AUTH.QFields M) (AUTH.Fields M) v) ≫
    (AUTH.hres M).toW.res.step (.inl (.inr .Receive)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨st, dl, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, AUTH.hres, toProg_readC]
  rw [writeAll_eval_readAll, AUTH.handle_B_Receive_eq]
  rcases dl with _ | _ <;>
  ·   simp only [QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV, recvV,
        ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, AC.Prog.eval_ret, Iso.symm_hom,
        Iso.hom_inv_id_assoc, reduceCtorEq]
      exact finishH_known _ _ _ _ _

theorem recvA_step (M : Type) [CanHold QSys (Option M)] [CanHold QSys M] (v : Vals (AUTHR.Fields M)) :
    Known (AUTHR.hres M).toW.res (writeAll [] (AUTHR.QFields M) (AUTHR.Fields M) v) (.inl (.inl .Receive))
      (writeAll [] [] [] PUnit.unit) (writeAll [] (AUTHR.QFields M) (AUTHR.Fields M) v)
      (writeAll [] [] [RegTy.of (Option M)] (recvV v, ())) := by
  have h := HRes.stepIs (AUTHR.hres M) (.inl (.inl .Receive)) v
  unfold Known
  change _ ≫ (((AUTHR.O M).iface.In (.inl (.inl .Receive))) ◁ writeAll [] (AUTHR.QFields M) (AUTHR.Fields M) v) ≫
    (AUTHR.hres M).toW.res.step (.inl (.inl .Receive)) = _
  rw [h, reassoc_of% writeAll_whiskerRight_assocJoin]
  obtain ⟨st, dl, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, AUTHR.hres, toProg_readC]
  rw [writeAll_eval_readAll, AUTHR.handle_A_Receive_eq]
  rcases dl with _ | _ <;>
  ·   simp only [QCode.place, QCode.extend, QCode.bind, QCode.toProg, eval_precomp, ownV, readV, mergeV, recvV,
        ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, AC.Prog.eval_ret, Iso.symm_hom,
        Iso.hom_inv_id_assoc, reduceCtorEq]
      exact finishH_known _ _ _ _ _

/-! ### The copies' steps, as Alice asks them -/

theorem prep_stepXa (vv vb va vq) (xθ : BB84.Bits n × BB84.Bits n) :
    Known (Xa n m k ℓ t).left.res (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb va vq))
      (.inl .Prepare) (writeAll [] [] [RegTy.of (BB84.Bits n × BB84.Bits n)] (xθ, ()))
      (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb va (prepQ n xθ vq)))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inl (.inl .Prepare)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  exact Known.parW_inl _ _ _ _ _ (HF1 n m k ℓ t) rfl _ (prep_stepQ n vq xθ)

theorem abSend_stepXa (vv vb va vq) (msg : AliceMsg n m k ℓ t) :
    Known (Xa n m k ℓ t).left.res (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb va vq))
      (.inr (.inl .Send)) (writeAll [] [] ((AUTH.O (AliceMsg n m k ℓ t)).Q (.inl (.inl .Send))) (msg, ()))
      (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb (sendV msg va) vq))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inl (.inr (.inl .Send))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  exact sendA_step _ va msg

theorem baRecv_stepXa (vv vb va vq) :
    Known (Xa n m k ℓ t).left.res (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb va vq))
      (.inr (.inr (.inl .Receive))) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb va vq))
      (writeAll [] [] [RegTy.of (Option (BobMsg n))] (recvV vb, ())) := by
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inl (.inr (.inr (.inl .Receive)))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (H3 n) rfl _ ?_
  exact recvA_step _ vb

theorem vbRecv_stepXa (vv vb va vq) :
    Known (Xa n m k ℓ t).left.res (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb va vq))
      (.inr (.inr (.inr .Receive))) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts (xsF n m k ℓ t vv vb va vq))
      (writeAll [] [] [RegTy.of (Option Bool)] (recvV vv, ())) := by
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inl (.inr (.inr (.inr .Receive)))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (H3 n) rfl _ ?_
  exact recvA_step _ vv

/-! ### The copies' steps, as Bob asks them -/

theorem measNone_stepXb (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) (θ' : BB84.Bits n) (hv : (!vq.2.2.1 || vq.2.2.2.1) = true) :
    Known (Xb n m k ℓ t).left.res (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))
      (.inl .Measure) (writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ()))
      (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))
      (writeAll [] [] [RegTy.of (Option (BB84.Bits n))] (none, ())) := by
  change Known ((Fa n m k ℓ t).res.restrict (ρb n m k ℓ t).toRelabel) _ (.inl (.inl .Measure)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.besideW_inr _ _ _ _ (Ha n m k ℓ t) rfl y ?_
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inr (.inl (.inl .Measure))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inl _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  exact measNone_step n vq θ' hv

theorem abRecv_stepXb (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) :
    Known (Xb n m k ℓ t).left.res (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))
      (.inr (.inl .Receive)) (writeAll [] [] [] PUnit.unit)
      (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))
      (writeAll [] [] [RegTy.of (Option (AliceMsg n m k ℓ t))] (recvV va, ())) := by
  change Known ((Fa n m k ℓ t).res.restrict (ρb n m k ℓ t).toRelabel) _ (.inl (.inr (.inl .Receive))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.besideW_inr _ _ _ _ (Ha n m k ℓ t) rfl y ?_
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inr (.inl (.inr (.inl .Receive)))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  exact recvB_step _ va

theorem baSend_stepXb (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) (msg : BobMsg n) :
    Known (Xb n m k ℓ t).left.res (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))
      (.inr (.inr (.inl .Send))) (writeAll [] [] ((AUTHR.O (BobMsg n)).Q (.inl (.inr .Send))) (msg, ()))
      (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv (sendV msg vb) va vq)))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((Fa n m k ℓ t).res.restrict (ρb n m k ℓ t).toRelabel) _ (.inl (.inr (.inr (.inl .Send)))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.besideW_inr _ _ _ _ (Ha n m k ℓ t) rfl y ?_
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inr (.inl (.inr (.inr (.inl .Send))))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  refine Known.parW_inl _ _ _ _ _ (H3 n) rfl _ ?_
  exact sendB_step _ vb msg

theorem vbSend_stepXb (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) (msg : Bool) :
    Known (Xb n m k ℓ t).left.res (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))
      (.inr (.inr (.inr .Send))) (writeAll [] [] ((AUTHR.O Bool).Q (.inl (.inr .Send))) (msg, ()))
      (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t (sendV msg vv) vb va vq)))
      (writeAll [] [] [] PUnit.unit) := by
  change Known ((Fa n m k ℓ t).res.restrict (ρb n m k ℓ t).toRelabel) _ (.inl (.inr (.inr (.inr .Send)))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.besideW_inr _ _ _ _ (Ha n m k ℓ t) rfl y ?_
  change Known ((F1 n m k ℓ t).res.restrict (ρa n m k ℓ t).toRelabel) _ (.inr (.inl (.inr (.inr (.inr .Send))))) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  refine Known.parW_inr _ _ _ _ _ (HF1 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (HF2 n m k ℓ t) rfl _ ?_
  refine Known.parW_inr _ _ _ _ _ (H3 n) rfl _ ?_
  exact sendB_step _ vv msg

/-! ### Alice's and Bob's steps, from the fields written -/

/-- Alice's step on her fused layer at `Start`: her handler run against the copies. -/
theorem faStep_Start (y : Vals (aliceY n m k ℓ t).Ts) (xs : Vals (Xa n m k ℓ t).Ts) :
    (((KEY.A ℓ).sum ((IB n m k ℓ t).sum (IE n m k ℓ t))).iface.In (.inl .Start) ◁
      writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts (Vals.append _ _ y xs)) ≫ (Fa n m k ℓ t).res.step (.inl .Start) =
    (assocJoin (regs []) [] (Fa n m k ℓ t).qf).hom ≫
      eqToHom (congrArg ctx (capp_assoc [] (aliceY n m k ℓ t).qf (Xa n m k ℓ t).qf).symm) ≫
      (join ([] ++ᶜ (aliceY n m k ℓ t).qf) (Xa n m k ℓ t).qf).inv ≫
        ((ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs) ≫
          run (Xa n m k ℓ t).left.res (((aliceY n m k ℓ t).handle .Start ⟨⟩ y).toProg fun r =>
            .ret (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Start) r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (Xa n m k ℓ t).Ts (Xa n m k ℓ t).qf) := by
  have h1 : (Fa n m k ℓ t).StepIs (besidePC (Xa n m k ℓ t) (pcXa n m k ℓ t) (aliceY n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  rw [h1 (.inl .Start)]
  exact congrArg (_ ≫ ·) (eval_stackHandle_run (Xa n m k ℓ t).left (pcXa n m k ℓ t).left
    (WRes.stepIs_left _ _ (Xa_stepIs n m k ℓ t)) (aliceY n m k ℓ t) .Start ⟨⟩ y xs)

/-- Alice's step on her fused layer at `Get`: her handler run against the copies. -/
theorem faStep_Get (y : Vals (aliceY n m k ℓ t).Ts) (xs : Vals (Xa n m k ℓ t).Ts) :
    (((KEY.A ℓ).sum ((IB n m k ℓ t).sum (IE n m k ℓ t))).iface.In (.inl .Get) ◁
      writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts (Vals.append _ _ y xs)) ≫ (Fa n m k ℓ t).res.step (.inl .Get) =
    (assocJoin (regs []) [] (Fa n m k ℓ t).qf).hom ≫
      eqToHom (congrArg ctx (capp_assoc [] (aliceY n m k ℓ t).qf (Xa n m k ℓ t).qf).symm) ≫
      (join ([] ++ᶜ (aliceY n m k ℓ t).qf) (Xa n m k ℓ t).qf).inv ≫
        ((ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs) ≫
          run (Xa n m k ℓ t).left.res (((aliceY n m k ℓ t).handle .Get ⟨⟩ y).toProg fun r =>
            .ret (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Get) r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (Xa n m k ℓ t).Ts (Xa n m k ℓ t).qf) := by
  have h1 : (Fa n m k ℓ t).StepIs (besidePC (Xa n m k ℓ t) (pcXa n m k ℓ t) (aliceY n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  rw [h1 (.inl .Get)]
  exact congrArg (_ ≫ ·) (eval_stackHandle_run (Xa n m k ℓ t).left (pcXa n m k ℓ t).left
    (WRes.stepIs_left _ _ (Xa_stepIs n m k ℓ t)) (aliceY n m k ℓ t) .Get ⟨⟩ y xs)


set_option maxRecDepth 20000 in
/-- **Alice's step on her fused layer, from a known run of her handler.** -/
theorem fa_known_Start (y y' : Vals (aliceY n m k ℓ t).Ts) (xs xs' : Vals (Xa n m k ℓ t).Ts)
    (a : Vals ((KEY.A ℓ).A .Start))
    (hrun : (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs) ≫
        run (Xa n m k ℓ t).left.res (((aliceY n m k ℓ t).handle .Start ⟨⟩ y).toProg fun r =>
          .ret (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Start) r.1 r.2)) =
      (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs') ≫
        (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Start) a y' ▷ _)) :
    Known (Fa n m k ℓ t).res (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts (Vals.append _ _ y xs)) (.inl .Start)
      (writeAll [] [] [] PUnit.unit) (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts (Vals.append _ _ y' xs'))
      (writeAll [] [] ((KEY.A ℓ).A .Start) a) := by
  unfold Known
  rw [faStep_Start, hrun]
  have e1 : (join ([] ++ᶜ (aliceY n m k ℓ t).qf) (Xa n m k ℓ t).qf).inv ≫
      (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Start) a y' ▷ ctx (Xa n m k ℓ t).qf) ≫
      (_ ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs') ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (Xa n m k ℓ t).Ts (Xa n m k ℓ t).qf) =
      eqToHom (congrArg ctx (capp_assoc [] (aliceY n m k ℓ t).qf (Xa n m k ℓ t).left.qf)) ≫
        QCode.finishH [] ((aliceY n m k ℓ t).qf ++ᶜ (Xa n m k ℓ t).left.qf)
          ((aliceY n m k ℓ t).Ts ++ (Xa n m k ℓ t).left.Ts) ((KEY.A ℓ).A .Start) a (Vals.append _ _ y' xs') := by
    rw [finishH_gJoin (X := (Xa n m k ℓ t).left)]
    beta_reduce
    rw [backMap_id, Category.id_comp]
    conv_rhs => rw [← Category.assoc, eqToHom_leafFinW]
    rfl
  rw [whisker_exchange]
  simp only [Category.assoc]
  rw [e1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, writeAll_nil, id_whiskerRight, Category.id_comp,
    assocJoin_nil_left_hom]
  exact finishH_known _ _ _ _ _

set_option maxRecDepth 20000 in
/-- **Alice's step on her fused layer, from a known run of her handler.** -/
theorem fa_known_Get (y y' : Vals (aliceY n m k ℓ t).Ts) (xs xs' : Vals (Xa n m k ℓ t).Ts)
    (a : Vals ((KEY.A ℓ).A .Get))
    (hrun : (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs) ≫
        run (Xa n m k ℓ t).left.res (((aliceY n m k ℓ t).handle .Get ⟨⟩ y).toProg fun r =>
          .ret (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Get) r.1 r.2)) =
      (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs') ≫
        (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Get) a y' ▷ _)) :
    Known (Fa n m k ℓ t).res (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts (Vals.append _ _ y xs)) (.inl .Get)
      (writeAll [] [] [] PUnit.unit) (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts (Vals.append _ _ y' xs'))
      (writeAll [] [] ((KEY.A ℓ).A .Get) a) := by
  unfold Known
  rw [faStep_Get, hrun]
  have e1 : (join ([] ++ᶜ (aliceY n m k ℓ t).qf) (Xa n m k ℓ t).qf).inv ≫
      (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Get) a y' ▷ ctx (Xa n m k ℓ t).qf) ≫
      (_ ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts xs') ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (Xa n m k ℓ t).Ts (Xa n m k ℓ t).qf) =
      eqToHom (congrArg ctx (capp_assoc [] (aliceY n m k ℓ t).qf (Xa n m k ℓ t).left.qf)) ≫
        QCode.finishH [] ((aliceY n m k ℓ t).qf ++ᶜ (Xa n m k ℓ t).left.qf)
          ((aliceY n m k ℓ t).Ts ++ (Xa n m k ℓ t).left.Ts) ((KEY.A ℓ).A .Get) a (Vals.append _ _ y' xs') := by
    rw [finishH_gJoin (X := (Xa n m k ℓ t).left)]
    beta_reduce
    rw [backMap_id, Category.id_comp]
    conv_rhs => rw [← Category.assoc, eqToHom_leafFinW]
    rfl
  rw [whisker_exchange]
  simp only [Category.assoc]
  rw [e1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, writeAll_nil, id_whiskerRight, Category.id_comp,
    assocJoin_nil_left_hom]
  exact finishH_known _ _ _ _ _

/-- Bob's step on the top fused layer at `Start`: his handler run against the copies. -/
theorem fbStep_Start (y : Vals (bobY n m k ℓ t).Ts) (xs : Vals (Xb n m k ℓ t).Ts) :
    (((KEY.B ℓ).sum ((KEY.A ℓ).sum (IE n m k ℓ t))).iface.In (.inl .Start) ◁
      writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts (Vals.append _ _ y xs)) ≫ (Fb n m k ℓ t).res.step (.inl .Start) =
    (assocJoin (regs []) [] (Fb n m k ℓ t).qf).hom ≫
      eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).symm) ≫
      (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
        ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs) ≫
          run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ y).toProg fun r =>
            .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) := by
  have h1 : (Fb n m k ℓ t).StepIs (besidePC (Xb n m k ℓ t) (pcXb n m k ℓ t) (bobY n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  rw [h1 (.inl .Start)]
  exact congrArg (_ ≫ ·) (eval_stackHandle_run (Xb n m k ℓ t).left (pcXb n m k ℓ t).left
    (WRes.stepIs_left _ _ (Xb_stepIs n m k ℓ t)) (bobY n m k ℓ t) .Start ⟨⟩ y xs)

/-- Bob's step on the top fused layer at `Get`: his handler run against the copies. -/
theorem fbStep_Get (y : Vals (bobY n m k ℓ t).Ts) (xs : Vals (Xb n m k ℓ t).Ts) :
    (((KEY.B ℓ).sum ((KEY.A ℓ).sum (IE n m k ℓ t))).iface.In (.inl .Get) ◁
      writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts (Vals.append _ _ y xs)) ≫ (Fb n m k ℓ t).res.step (.inl .Get) =
    (assocJoin (regs []) [] (Fb n m k ℓ t).qf).hom ≫
      eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).symm) ≫
      (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
        ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs) ≫
          run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Get ⟨⟩ y).toProg fun r =>
            .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Get) r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) := by
  have h1 : (Fb n m k ℓ t).StepIs (besidePC (Xb n m k ℓ t) (pcXb n m k ℓ t) (bobY n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  rw [h1 (.inl .Get)]
  exact congrArg (_ ≫ ·) (eval_stackHandle_run (Xb n m k ℓ t).left (pcXb n m k ℓ t).left
    (WRes.stepIs_left _ _ (Xb_stepIs n m k ℓ t)) (bobY n m k ℓ t) .Get ⟨⟩ y xs)


set_option maxRecDepth 20000 in
/-- **Bob's step on the top fused layer, from a known run of his handler.** -/
theorem fb_known_Start (y y' : Vals (bobY n m k ℓ t).Ts) (xs xs' : Vals (Xb n m k ℓ t).Ts)
    (a : Vals ((KEY.B ℓ).A .Start))
    (hrun : (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs) ≫
        run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ y).toProg fun r =>
          .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) r.1 r.2)) =
      (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs') ≫
        (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) a y' ▷ _)) :
    Known (Fb n m k ℓ t).res (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts (Vals.append _ _ y xs)) (.inl .Start)
      (writeAll [] [] [] PUnit.unit) (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts (Vals.append _ _ y' xs'))
      (writeAll [] [] ((KEY.B ℓ).A .Start) a) := by
  unfold Known
  rw [fbStep_Start, hrun]
  have e1 : (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
      (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) a y' ▷ ctx (Xb n m k ℓ t).qf) ≫
      (_ ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs') ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) =
      eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).left.qf)) ≫
        QCode.finishH [] ((bobY n m k ℓ t).qf ++ᶜ (Xb n m k ℓ t).left.qf)
          ((bobY n m k ℓ t).Ts ++ (Xb n m k ℓ t).left.Ts) ((KEY.B ℓ).A .Start) a (Vals.append _ _ y' xs') := by
    rw [finishH_gJoin (X := (Xb n m k ℓ t).left)]
    beta_reduce
    rw [backMap_id, Category.id_comp]
    conv_rhs => rw [← Category.assoc, eqToHom_leafFinW]
    rfl
  rw [whisker_exchange]
  simp only [Category.assoc]
  rw [e1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, writeAll_nil, id_whiskerRight, Category.id_comp,
    assocJoin_nil_left_hom]
  exact finishH_known _ _ _ _ _

set_option maxRecDepth 20000 in
/-- **Bob's step on the top fused layer, from a known run of his handler.** -/
theorem fb_known_Get (y y' : Vals (bobY n m k ℓ t).Ts) (xs xs' : Vals (Xb n m k ℓ t).Ts)
    (a : Vals ((KEY.B ℓ).A .Get))
    (hrun : (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs) ≫
        run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Get ⟨⟩ y).toProg fun r =>
          .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Get) r.1 r.2)) =
      (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs') ≫
        (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Get) a y' ▷ _)) :
    Known (Fb n m k ℓ t).res (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts (Vals.append _ _ y xs)) (.inl .Get)
      (writeAll [] [] [] PUnit.unit) (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts (Vals.append _ _ y' xs'))
      (writeAll [] [] ((KEY.B ℓ).A .Get) a) := by
  unfold Known
  rw [fbStep_Get, hrun]
  have e1 : (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
      (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Get) a y' ▷ ctx (Xb n m k ℓ t).qf) ≫
      (_ ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xs') ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) =
      eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).left.qf)) ≫
        QCode.finishH [] ((bobY n m k ℓ t).qf ++ᶜ (Xb n m k ℓ t).left.qf)
          ((bobY n m k ℓ t).Ts ++ (Xb n m k ℓ t).left.Ts) ((KEY.B ℓ).A .Get) a (Vals.append _ _ y' xs') := by
    rw [finishH_gJoin (X := (Xb n m k ℓ t).left)]
    beta_reduce
    rw [backMap_id, Category.id_comp]
    conv_rhs => rw [← Category.assoc, eqToHom_leafFinW]
    rfl
  rw [whisker_exchange]
  simp only [Category.assoc]
  rw [e1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, writeAll_nil, id_whiskerRight, Category.id_comp,
    assocJoin_nil_left_hom]
  exact finishH_known _ _ _ _ _

end ACBB84

