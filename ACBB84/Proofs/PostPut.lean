/-
# `post_secure`, S1: the catch-up at `qm.Put`

Eve's qubits arrive with the question, so the simulator's catch-up runs with them behind (`askQ [] [Qubits n] []`):
its look and blocks over that trailing context (`lookBlocks`), whose effect is the catch-up's (`sem_lookBlocks`), run
beside the qubits (`Interp_frame`).
-/
import ACBB84.Proofs.PostSem

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]
variable {I J : QIface C}

/-- A stacked port's end, the fields split and joined back. -/
theorem finishH_gJoin (QOut : List C) (As : List (RegTy C)) (Y : HConv I J) (X : WRes I) (a : Vals As)
    (u : Vals (Y.Ts ++ X.Ts)) :
    QCode.finishH QOut (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) As a u =
      (backMap QOut ((fun _ => 𝟙 _ : Vals (Y.Ts ++ X.Ts) → (ctx (Y.qf ++ᶜ X.qf) ⟶ ctx (Y.qf ++ᶜ X.qf))) u) ≫
        leafFinW QOut As Y X a (Vals.split Y.Ts X.Ts u).1 (Vals.split Y.Ts X.Ts u).2) ≫
        (ctx (regs As ++ᶜ QOut) ◁ gJoin Y.Ts Y.qf X.Ts X.qf) := by
  rw [← finishH_leafMapW QOut As (Y.Ts ++ X.Ts) (Y.qf ++ᶜ X.qf) Y X (Vals.split Y.Ts X.Ts) (fun _ => 𝟙 _) a u,
    finishH_eq]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, leafMapW, writeAll_readE_assoc]
  rw [← gJoin_written Y.Ts Y.qf X.Ts X.qf u]
  simp only [Category.assoc]

/-- **A stacked port, from the fields written**: the converter's handler run against the system from its fields
written, then the fields joined. -/
theorem eval_stackHandle_run (X : WRes I) (pc : PortCode I X.Ts X.qf) (hX : X.StepIs pc) (Y : HConv I J)
    (j : J.Port) (q : Vals (J.Q j)) (v : Vals Y.Ts) (w : Vals X.Ts) :
    ((stackHandle X pc Y j q (Vals.append _ _ v w)).toProg fun r =>
        .ret (QCode.finishH (J.QOut j) (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (J.A j) r.1 r.2)).eval =
      eqToHom (congrArg ctx (capp_assoc (J.QIn j) Y.qf X.qf).symm) ≫ (join (J.QIn j ++ᶜ Y.qf) X.qf).inv ≫
        ((ctx (J.QIn j ++ᶜ Y.qf) ◁ writeAll [] X.qf X.Ts w) ≫
          run X.res ((Y.handle j q v).toProg fun r => .ret (QCode.finishH (J.QOut j) Y.qf Y.Ts (J.A j) r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin Y.Ts Y.qf X.Ts X.qf) := by
  refine (eval_toProg_congr _ fun (r : Vals (J.A j) × Vals (Y.Ts ++ X.Ts)) =>
    finishH_gJoin (J.QOut j) (J.A j) Y X r.1 r.2).trans ?_
  have h := eval_toProg_comp (stackHandle X pc Y j q (Vals.append _ _ v w))
    (fun r => .ret (backMap (J.QOut j) ((fun _ => 𝟙 _ : Vals (Y.Ts ++ X.Ts) → (ctx (Y.qf ++ᶜ X.qf) ⟶
      ctx (Y.qf ++ᶜ X.qf))) r.2) ≫ leafFinW (J.QOut j) (J.A j) Y X r.1 (Vals.split Y.Ts X.Ts r.2).1
        (Vals.split Y.Ts X.Ts r.2).2)) (ctx (regs (J.A j) ++ᶜ J.QOut j) ◁ gJoin Y.Ts Y.qf X.Ts X.qf)
  simp only [AC.Prog.eval_ret] at h
  rw [← h, stack_ports X pc Y j q (Vals.append _ _ v w)]
  simp only [Vals.split_append, backMap_id, Category.id_comp, leafFinRW, Category.assoc]
  have h2 := eval_toProg_comp ((Y.handle j q v).interpW X.Ts X.qf pc w)
    (fun r => .ret ((join (J.QOut j ++ᶜ Y.qf) X.qf).inv ≫
      (QCode.finishH (J.QOut j) Y.qf Y.Ts (J.A j) r.1.1 r.1.2 ▷ ctx X.qf) ≫
        ((ctx (regs (J.A j) ++ᶜ J.QOut j) ⊗ ctx (regs Y.Ts ++ᶜ Y.qf)) ◁ writeAll [] X.qf X.Ts r.2)))
    (α_ (ctx (regs (J.A j) ++ᶜ J.QOut j)) (ctx (regs Y.Ts ++ᶜ Y.qf)) (ctx (regs X.Ts ++ᶜ X.qf))).hom
  simp only [AC.Prog.eval_ret, Category.assoc] at h2
  rw [← h2, reassoc_of% (run_toProg_interpW X pc hX (Y.handle j q v)
    (fun r => QCode.finishH (J.QOut j) Y.qf Y.Ts (J.A j) r.1 r.2) w), Iso.inv_hom_id_assoc]
  simp only [Category.assoc]

/-- One value `A` in front of a context `L`: regrouped, moved behind and braided back, a map from `L` is the same map
beside `A`. -/
theorem frame_one (A : C) (L : List C) {Z : C} (G : 𝟙_ C ⊗ ctx L ⟶ Z) :
    ((assocJoin (regs []) [A] ([] ++ᶜ L)).hom ≫ eqToHom (congrArg ctx (capp_assoc [A] [] L).symm) ≫
      (join ([A] ++ᶜ []) L).inv) ≫ ((β_ (ctx [A]) (ctx L)).hom ≫ ((λ_ (ctx L)).inv ▷ ctx [A])) ≫
        (G ▷ ctx [A]) ≫ (β_ Z (ctx [A])).hom =
      ctx (regs [] ++ᶜ [A]) ◁ ((join [] L).inv ≫ G) := by
  rw [BraidedCategory.braiding_naturality_left]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc,
    MonoidalCategory.whiskerLeft_comp]
  simp only [← Category.assoc]
  congr 1
  simp only [assocJoin, join, appendIso, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, whiskerRightIso_hom,
    MonoidalCategory.whiskerLeftIso_hom, Iso.trans_inv, eqToHom_refl, Category.id_comp, Category.assoc]
  simp only [MonoidalCategory.whiskerLeftIso_inv, Iso.symm_inv]
  dsimp only [ctx, regs, capp]
  monoidal

theorem frame_one_assoc (A : C) (L : List C) {Z Z' : C} (G : 𝟙_ C ⊗ ctx L ⟶ Z) (h : ctx [A] ⊗ Z ⟶ Z') :
    ((assocJoin (regs []) [A] ([] ++ᶜ L)).hom ≫ eqToHom (congrArg ctx (capp_assoc [A] [] L).symm) ≫
      (join ([A] ++ᶜ []) L).inv) ≫ ((β_ (ctx [A]) (ctx L)).hom ≫ ((λ_ (ctx L)).inv ▷ ctx [A])) ≫
        (G ▷ ctx [A]) ≫ (β_ Z (ctx [A])).hom ≫ h =
      (ctx (regs [] ++ᶜ [A]) ◁ ((join [] L).inv ≫ G)) ≫ h := by
  rw [← frame_one A L G]
  simp only [Category.assoc]

end ACLang

namespace ACBB84

variable {n m k ℓ t : ℕ}

variable (n m k ℓ t) in
/-- KEY looked at, then the four blocks, with `Θ` behind. -/
noncomputable def lookBlocks (Θ : List QSys) (v : SF n m k ℓ t) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ Θ) ([] ++ᶜ Θ) (SF n m k ℓ t) :=
  QCode.askQ [] Θ [] (Sum.inl KEY.E.Tag.Look) [] [RegTy.of (Bool × Bool × Bool × Bool)] PUnit.unit
    (Iso.refl _) (Iso.refl _) fun a => match a.1 with
    | (sA, gA, sB, gB) => (blkA n m k ℓ t Θ sA v).bind fun v => (blkB n m k ℓ t Θ sB v).bind fun v =>
        (blkGA n m k ℓ t Θ gA v).bind fun v => (blkGB n m k ℓ t Θ gB v).bind .done

/-- **The simulator at `qm.Put`**: its look and catch-up with Eve's qubits behind, then the qubits put. -/
theorem put_handler (q : Vals []) (v : SF n m k ℓ t) :
    post_secure.sim.handle__part_qm_E_Put n m k ℓ t q v =
      (lookBlocks n m k ℓ t [BB84.Qubits n] v).bind (simAct n m k ℓ t (.inl .Put) q) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ⟨⟩⟩ := v
  unfold post_secure.sim.handle__part_qm_E_Put
  simp only [lookBlocks, blkA, blkB, blkGA, blkGB, QCode_ite_bind, QCode.bind, simAct]

/-- The look and blocks, renamed: the look asked at KEY, then the blocks renamed. -/
theorem lookBlocks_rename (Θ : List QSys) (v : SF n m k ℓ t) :
    (lookBlocks n m k ℓ t Θ v).rename (σSI n m k ℓ t) =
      QCode.askQ [] Θ [] ((σSI n m k ℓ t).f (Sum.inl KEY.E.Tag.Look)) [] [RegTy.of (Bool × Bool × Bool × Bool)]
        PUnit.unit ((eqToIso ((σSI n m k ℓ t).hIn (Sum.inl KEY.E.Tag.Look))).symm ≪≫
          Iso.refl ((SIc n m k ℓ t).In (Sum.inl KEY.E.Tag.Look)))
        ((eqToIso ((σSI n m k ℓ t).hOut (Sum.inl KEY.E.Tag.Look))).symm ≪≫
          Iso.refl ((SIc n m k ℓ t).Out (Sum.inl KEY.E.Tag.Look))) fun a =>
        ((blkA n m k ℓ t Θ a.1.1 v).bind fun v => (blkB n m k ℓ t Θ a.1.2.2.1 v).bind fun v =>
          (blkGA n m k ℓ t Θ a.1.2.1 v).bind fun v => (blkGB n m k ℓ t Θ a.1.2.2.2 v).bind .done).rename
            (σSI n m k ℓ t) := by
  unfold lookBlocks
  rfl

/-- **The look and catch-up with `Θ` behind, from the copies' and KEY's fields written**: KEY's flags shown and
cleared, then the catch-up's effect. -/
theorem sem_lookBlocks (Θ : List QSys) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) :
    (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res (((lookBlocks n m k ℓ t Θ v).rename (σSI n m k ℓ t)).toProg κ) =
      Interp Θ (lookOut ℓ kf).2 (CU n m k ℓ t (lookOut ℓ kf).1.1.1 (lookOut ℓ kf).1.1.2.1 (lookOut ℓ kf).1.1.2.2.1
        (lookOut ℓ kf).1.1.2.2.2 v (vv, vb, va, vq)) κ := by
  obtain ⟨key, sA', sB', fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := kf
  rw [lookBlocks_rename]
  refine (run_askQ_of_knownΘ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
    (look_stepX vv vb va vq _)).trans ?_
  exact sem_blocks Θ nSA nGA nSB nGB v vv vb va vq _ _

variable (n m k ℓ t) in
/-- **The frame**: `Θ` moved behind the copies' quantum fields. -/
noncomputable abbrev Fr (Θ : List QSys) :
    ctx ([] ++ᶜ Θ) ⊗ ctx (Xs n m k ℓ t).qf ⟶ (ctx Γs ⊗ ctx (Xs n m k ℓ t).qf) ⊗ ctx Θ :=
  (β_ (ctx Θ) (ctx (Xs n m k ℓ t).qf)).hom ≫ ((λ_ _).inv ▷ ctx Θ)

/-- **Bob's measurement with `Θ` behind is the one with nothing behind, beside `Θ`.** -/
theorem Br_frame (Θ : List QSys) (θ' : BB84.Bits n) {Z Z' : QSys}
    (K : BB84.Bits n → (ctx Γs ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z)) (M : Z ⊗ ctx Θ ⟶ Z') :
    Br n m k ℓ t Θ θ' (fun y => Fr n m k ℓ t Θ ≫ (K y ▷ ctx Θ) ≫ M) =
      Fr n m k ℓ t Θ ≫ (Br n m k ℓ t post_secure.sim.QFields θ' K ▷ ctx Θ) ≫ M := by
  rw [Br_nil]
  unfold Br
  have e : ∀ y, (join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
      (((join [] (Xs n m k ℓ t).qf).inv ≫ (λ_ _).hom) ▷ ctx Θ) ≫ (β_ (ctx (Xs n m k ℓ t).qf) (ctx Θ)).hom ≫
        Fr n m k ℓ t Θ ≫ (K y ▷ ctx Θ) ≫ M =
      ((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
        ((Jm n m k ℓ t ≫ K y) ▷ ctx Θ)) ≫ M := fun y => by
    simp only [Fr, Jm, SymmetricCategory.symmetry_assoc, comp_whiskerRight, Category.assoc,
      ← leftUnitor_inv_naturality_assoc]
  have h2 : (((measC n m k ℓ t).extend Θ).toProg fun a => .ret
      ((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
        ((Jm n m k ℓ t ≫ K a) ▷ ctx Θ))).eval ≫ M =
      (((measC n m k ℓ t).extend Θ).toProg fun a => .ret
        (((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
          ((Jm n m k ℓ t ≫ K a) ▷ ctx Θ)) ≫ M)).eval := by
    rw [eval_toProg_comp]
    simp only [AC.Prog.eval_ret]
  rw [eval_toProg_congr _ e, ← h2, ← Category.assoc (join _ _).hom, eval_extend]
  simp only [Fr, comp_whiskerRight, Category.assoc]

/-- Bob's measurement, then a map: the map in each branch. -/
theorem Br_comp (Θ : List QSys) (θ' : BB84.Bits n) {Z Z' : QSys}
    (K : BB84.Bits n → (ctx ([] ++ᶜ Θ) ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z)) (N : Z ⟶ Z') :
    Br n m k ℓ t Θ θ' K ≫ N = Br n m k ℓ t Θ θ' fun y => K y ≫ N := by
  unfold Br
  simp only [Category.assoc]
  rw [eval_toProg_comp]
  simp only [AC.Prog.eval_ret, Category.assoc]

/-- **A result run on with `Θ` behind is the result run on with nothing behind, beside `Θ`**, when its leaves are. -/
theorem Interp_frame (Θ : List QSys) (kf : Vals (KEY.Fields ℓ)) {B B' Z : QSys}
    (κ' : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B')
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx Γs) B)
    (N : B' ⊗ (Xs n m k ℓ t).right.res.State ⟶ Z) (M : (B ⊗ (Xs n m k ℓ t).right.res.State) ⊗ ctx Θ ⟶ Z)
    (H : ∀ v c, (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsC n m k ℓ t c kf)) ≫
        run (Xs n m k ℓ t).right.res (κ' v) ≫ N =
      Fr n m k ℓ t Θ ≫ (((ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsC n m k ℓ t c kf)) ≫
        run (Xs n m k ℓ t).right.res (κ v)) ▷ ctx Θ) ≫ M) :
    ∀ r : CRes n m k ℓ t, Interp Θ kf r κ' ≫ N =
      Fr n m k ℓ t Θ ≫ (Interp post_secure.sim.QFields kf r κ ▷ ctx Θ) ≫ M
  | .det v c => (Category.assoc _ _ _).trans (H v c)
  | .br θ' f => by
    simp only [Interp]
    rw [Br_comp, Br_congr Θ θ' fun y => Interp_frame Θ kf κ' κ N M H (f y)]
    exact Br_frame Θ θ' _ M

variable (n m k ℓ t) in
/-- The question's context and the fused quantum fields, regrouped for the stacked port. -/
noncomputable def Pq : ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (Sum.inr (.inl .Put)) ⊗ ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶
    ctx ([BB84.Qubits n] ++ᶜ (simY n m k ℓ t).qf) ⊗ ctx (Xs n m k ℓ t).qf :=
  (assocJoin (regs []) [BB84.Qubits n] (Fs n m k ℓ t).qf).hom ≫
    eqToHom (congrArg ctx (capp_assoc [BB84.Qubits n] (simY n m k ℓ t).qf (Xs n m k ℓ t).qf).symm) ≫
    (join ([BB84.Qubits n] ++ᶜ (simY n m k ℓ t).qf) (Xs n m k ℓ t).qf).inv

/-- `Fs`'s step at Put from written fields: the simulator's handler run against the copies. -/
theorem putF_step (v : Vals (simY n m k ℓ t).Ts) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (Sum.inr (.inl .Put)) ◁
      writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts v xs)) ≫
      (Fs n m k ℓ t).res.step (Sum.inr (.inl .Put)) =
    Pq n m k ℓ t ≫
        ((ctx ([BB84.Qubits n] ++ᶜ (simY n m k ℓ t).qf) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts xs) ≫
          run (Xs n m k ℓ t).right.res (((simY n m k ℓ t).handle (.inl .Put) ⟨⟩ v).toProg fun r =>
            .ret (QCode.finishH [] (simY n m k ℓ t).qf (simY n m k ℓ t).Ts [] r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (simY n m k ℓ t).Ts (simY n m k ℓ t).qf (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf) := by
  have h1 : (Fs n m k ℓ t).StepIs (besideRPC (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  rw [h1 (Sum.inr (.inl .Put))]
  rw [Pq, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (eval_stackHandle_run (Xs n m k ℓ t).right (pcXs n m k ℓ t).right
    (WRes.stepIs_right _ _ (Xs_stepIs n m k ℓ t)) (simY n m k ℓ t) (.inl .Put) ⟨⟩ v xs)
theorem putF'_step (v : Vals (simY n m k ℓ t).Ts) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (Sum.inr (.inl .Put)) ◁
      writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts v xs)) ≫
      (Fs' n m k ℓ t).res.step (Sum.inr (.inl .Put)) =
    Pq n m k ℓ t ≫
        ((ctx ([BB84.Qubits n] ++ᶜ (simY n m k ℓ t).qf) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts xs) ≫
          run (Xs n m k ℓ t).right.res (((simE n m k ℓ t).handle (.inl .Put) ⟨⟩ v).toProg fun r =>
            .ret (QCode.finishH [] (simY n m k ℓ t).qf (simY n m k ℓ t).Ts [] r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (simY n m k ℓ t).Ts (simY n m k ℓ t).qf (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf) := by
  have h1 : (Fs' n m k ℓ t).StepIs (besideRPC (Xs n m k ℓ t) (pcXs n m k ℓ t) (simE n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  rw [h1 (Sum.inr (.inl .Put))]
  rw [Pq, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (eval_stackHandle_run (Xs n m k ℓ t).right (pcXs n m k ℓ t).right
    (WRes.stepIs_right _ _ (Xs_stepIs n m k ℓ t)) (simE n m k ℓ t) (.inl .Put) ⟨⟩ v xs)

/-- **The frame against the qubits beside**: regrouped, framed and braided, a map from the copies' fields is the
same map beside the qubits. -/
theorem put_KI {Z : QSys} (G : ctx Γs ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z) :
    Pq n m k ℓ t ≫ Fr n m k ℓ t [BB84.Qubits n] ≫ (G ▷ ctx [BB84.Qubits n]) ≫ (β_ Z (ctx [BB84.Qubits n])).hom =
      (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (Sum.inr (.inl .Put)) ◁ ((join Γs (Xs n m k ℓ t).qf).inv ≫ G)) := by
  unfold Pq
  exact frame_one (BB84.Qubits n) (Xs n m k ℓ t).qf G


theorem put_KI_assoc {Z Z' : QSys} (G : ctx Γs ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z) (h : ctx [BB84.Qubits n] ⊗ Z ⟶ Z') :
    Pq n m k ℓ t ≫ Fr n m k ℓ t [BB84.Qubits n] ≫ (G ▷ ctx [BB84.Qubits n]) ≫ (β_ Z (ctx [BB84.Qubits n])).hom ≫ h =
      (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (Sum.inr (.inl .Put)) ◁ ((join Γs (Xs n m k ℓ t).qf).inv ≫ G)) ≫ h := by
  unfold Pq
  exact frame_one_assoc (BB84.Qubits n) (Xs n m k ℓ t).qf G h

set_option maxRecDepth 20000 in
/-- **At `qm.Put`, from the fields written, the step is the catch-up, then the put**: the catch-up with Eve's qubits
behind is the catch-up beside them (`Interp_frame`), at every leaf the put from the fields written. -/
theorem eve_qmPut_written (v : Vals (simY n m k ℓ t).Ts) (vv vb va vq kf) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (Sum.inr (.inl .Put)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts v (xsOf n m k ℓ t vv vb va vq kf))) ≫
      (Fs n m k ℓ t).res.step (Sum.inr (.inl .Put)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (Sum.inr (.inl .Put)) ◁
        kC n m k ℓ t (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts v (xsOf n m k ℓ t vv vb va vq kf))) ≫
      (Fs' n m k ℓ t).res.step (Sum.inr (.inl .Put)) := by
  rw [putF_step]
  have hY : (simY n m k ℓ t).handle (.inl .Put) ⟨⟩ v =
      ((lookBlocks n m k ℓ t [BB84.Qubits n] v).rename (σSI n m k ℓ t)).bind fun v' =>
        (simAct n m k ℓ t (.inl .Put) ⟨⟩ v').rename (σSI n m k ℓ t) := by
    show QCode.rename _ (post_secure.sim.handle__part_qm_E_Put n m k ℓ t ⟨⟩ v) = _
    exact (congrArg (QCode.rename (σSI n m k ℓ t)) (put_handler ⟨⟩ v)).trans (QCode.rename_bind _ _ _)
  rw [hY]
  erw [QCode.toProg_bind]
  erw [sem_lookBlocks [BB84.Qubits n] v vv vb va vq kf, kC_sem v vv vb va vq kf]
  have H : ∀ v' c, (ctx ([] ++ᶜ [BB84.Qubits n]) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts
      (xsC n m k ℓ t c (lookOut ℓ kf).2)) ≫ run (Xs n m k ℓ t).right.res
        (((simAct n m k ℓ t (.inl .Put) ⟨⟩ v').rename (σSI n m k ℓ t)).toProg fun r =>
          .ret (QCode.finishH [] (simY n m k ℓ t).qf (simY n m k ℓ t).Ts [] r.1 r.2)) ≫
        ((α_ _ _ _).hom ≫ (_ ◁ gJoin (simY n m k ℓ t).Ts (simY n m k ℓ t).qf (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf)) =
      Fr n m k ℓ t [BB84.Qubits n] ≫ (((ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts
        (xsC n m k ℓ t c (lookOut ℓ kf).2)) ≫ run (Xs n m k ℓ t).right.res
          (.ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t) v'))) ▷ ctx [BB84.Qubits n]) ≫
        ((gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ▷
          ctx [BB84.Qubits n]) ≫ (β_ (Fs n m k ℓ t).res.State (ctx [BB84.Qubits n])).hom ≫
            (Fs' n m k ℓ t).res.step (Sum.inr (.inl .Put))) := by
    intro v' c
    have : IsIso (Pq n m k ℓ t) := by unfold Pq; infer_instance
    refine (cancel_epi (Pq n m k ℓ t)).1 ?_
    have hw : (join Γs (Xs n m k ℓ t).qf).inv ≫ ((ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts
        (xsC n m k ℓ t c (lookOut ℓ kf).2)) ≫ run (Xs n m k ℓ t).right.res
          (.ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t) v'))) ≫
        gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf =
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
          (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts v' (xsC n m k ℓ t c (lookOut ℓ kf).2)) := by
      rw [run_ret, whisker_exchange]
      have h := gJoin_append' (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts
        (Xs n m k ℓ t).qf v' (xsC n m k ℓ t c (lookOut ℓ kf).2)
      simp only [Category.assoc] at h ⊢
      exact h
    have key := put_KI_assoc (n := n) (m := m) (k := k) (ℓ := ℓ) (t := t)
      (((ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsC n m k ℓ t c (lookOut ℓ kf).2)) ≫
        run (Xs n m k ℓ t).right.res (.ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t) v'))) ≫
        gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf)
      ((Fs' n m k ℓ t).res.step (Sum.inr (.inl .Put)))
    rw [hw, comp_whiskerRight, Category.assoc] at key
    have L := putF'_step v' (xsC n m k ℓ t c (lookOut ℓ kf).2)
    rw [Category.assoc] at L
    exact L.symm.trans key.symm
  refine (congrArg (fun z => _ ≫ z) (Interp_frame [BB84.Qubits n] (lookOut ℓ kf).2 _ _ _ _ H _)).trans ?_
  rw [← comp_whiskerRight_assoc]
  exact (reassoc_of% (put_KI _)) _

/-- The copies' and KEY's fields, split into each copy's. -/
theorem xsOf_split (xs : Vals (Xs n m k ℓ t).Ts) :
    xsOf n m k ℓ t
      (Vals.split XV.Ts (XB n).Ts (Vals.split (F3 n).Ts (XA n m k ℓ t).Ts
        (Vals.split (F2 n m k ℓ t).Ts (XQ n).Ts (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts xs).1).1).1).1
      (Vals.split XV.Ts (XB n).Ts (Vals.split (F3 n).Ts (XA n m k ℓ t).Ts
        (Vals.split (F2 n m k ℓ t).Ts (XQ n).Ts (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts xs).1).1).1).2
      (Vals.split (F3 n).Ts (XA n m k ℓ t).Ts
        (Vals.split (F2 n m k ℓ t).Ts (XQ n).Ts (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts xs).1).1).2
      (Vals.split (F2 n m k ℓ t).Ts (XQ n).Ts (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts xs).1).2
      (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts xs).2 = xs := by
  simp only [xsOf, Vals.append_split]

/-- **`qm.Put`'s step is the catch-up, then the put.** -/
theorem eve_qmPut : EveWritten n m k ℓ t (.inl .Put) := fun u => by
  rw [← Vals.append_split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u, ← xsOf_split (Vals.split _ _ u).2]
  exact eve_qmPut_written _ _ _ _ _ _

end ACBB84
