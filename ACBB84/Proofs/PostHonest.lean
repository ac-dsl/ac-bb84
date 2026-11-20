/-
# `post_secure`, S1: the catch-up at KEY's honest ports

From the fields written, the catch-up map is its effect run on (`kC_sem`), read leaf by leaf (`DenL`). An honest step
is KEY's alone and known; catching up after it is catching up before it, then on the move it adds (`CU_sA`, …). So
at each honest port the eager step (the step, then the catch-up) agrees with the catch-up, then the eager step.
-/
import ACBB84.Proofs.PostCU

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable {n m k ℓ t : ℕ}

variable (n m k ℓ t) in
/-- The fused quantum fields, the simulator's context split off. -/
noncomputable def jF : ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶ ctx Γs ⊗ ctx (Xs n m k ℓ t).qf :=
  (join Γs (Xs n m k ℓ t).qf).inv

variable (n m k ℓ t) in
/-- … and joined back. -/
noncomputable def jF' : ctx Γs ⊗ ctx (Xs n m k ℓ t).qf ⟶ ctx ([] ++ᶜ (Fs n m k ℓ t).qf) :=
  (join Γs (Xs n m k ℓ t).qf).hom

@[reassoc (attr := simp)] theorem jF'_jF : jF' n m k ℓ t ≫ jF n m k ℓ t = 𝟙 _ := (join _ _).hom_inv_id

variable (n m k ℓ t) in
/-- The simulator's fields written beside KEY's and the copies', joined into the fused state. -/
noncomputable def gF : ctx ([] ++ᶜ (regs (post_secure.sim.Fields n m k ℓ t) ++ᶜ post_secure.sim.QFields)) ⊗
    (Xs n m k ℓ t).right.res.State ⟶ (Fs n m k ℓ t).res.State :=
  gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf

/-- **A result, leaf by leaf**: at each outcome, `L` of the fields after. -/
noncomputable def DenL {Z : QSys} (L : SF n m k ℓ t → Cop n m k ℓ t → (ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶ Z)) :
    CRes n m k ℓ t → (ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶ Z)
  | .det v c => L v c
  | .br θ' f => jF n m k ℓ t ≫ Pre n m k ℓ t θ' ≫
      ((measC n m k ℓ t).toProg fun y => .ret (Jm n m k ℓ t ≫ jF' n m k ℓ t ≫ DenL L (f y))).eval

theorem DenL_comp {Z Z' : QSys} (L : SF n m k ℓ t → Cop n m k ℓ t → (ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶ Z))
    (G : Z ⟶ Z') : ∀ r : CRes n m k ℓ t, DenL L r ≫ G = DenL (fun v c => L v c ≫ G) r
  | .det v c => rfl
  | .br θ' f => by
    simp only [DenL, Category.assoc]
    rw [eval_toProg_comp]
    simp only [AC.Prog.eval_ret, Category.assoc, DenL_comp L G (f _)]

theorem DenL_bind {Z : QSys} (L : SF n m k ℓ t → Cop n m k ℓ t → (ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶ Z))
    (g : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    ∀ r : CRes n m k ℓ t, DenL L (r.bind g) = DenL (fun v c => DenL L (g v c)) r
  | .det v c => rfl
  | .br θ' f => by simp only [DenL, CRes.bind, DenL_bind L g (f _)]

/-- The fused fields written, from the simulator's, the copies' and KEY's. -/
noncomputable def wF (kf : Vals (KEY.Fields ℓ)) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶ (Fs n m k ℓ t).res.State :=
  writeAll [] (post_secure.sim.QFields ++ᶜ (Xs n m k ℓ t).qf) (post_secure.sim.Fields n m k ℓ t ++ (Xs n m k ℓ t).Ts)
    (Vals.append _ _ v (xsC n m k ℓ t c kf))

set_option maxRecDepth 20000 in
/-- **A result run on, the simulator's fields written back**: leaf by leaf, the fields written. -/
theorem Interp_den (kf : Vals (KEY.Fields ℓ)) : ∀ r : CRes n m k ℓ t,
    jF n m k ℓ t ≫ Interp post_secure.sim.QFields kf r
        (fun v' => .ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t) v')) ≫
      gF n m k ℓ t = DenL (wF kf) r
  | .det v c => by
    simp only [Interp, run_ret, DenL]
    have h := gJoin_append' (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts
      (Xs n m k ℓ t).qf v (xsC n m k ℓ t c kf)
    simp only [Category.assoc] at h
    rw [← whisker_exchange_assoc] at h
    unfold jF gF wF
    exact h
  | .br θ' f => by
    simp only [Interp, DenL, Category.assoc, Br_nil]
    rw [eval_toProg_comp]
    simp only [AC.Prog.eval_ret, Category.assoc, ← Interp_den kf (f _), jF'_jF_assoc]

theorem CU_none' : CU n m k ℓ t false false false false = CRes.det := funext fun v => funext fun c => CU_none v c

/-- What KEY shows, as the catch-up reads it. -/
noncomputable abbrev CUk (kf : Vals (KEY.Fields ℓ)) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : CRes n m k ℓ t :=
  CU n m k ℓ t (lookOut ℓ kf).1.1.1 (lookOut ℓ kf).1.1.2.1 (lookOut ℓ kf).1.1.2.2.1 (lookOut ℓ kf).1.1.2.2.2 v c

/-- Nothing shown, nothing to catch up on. -/
theorem CUk_quiet (key : BB84.Bits ℓ) (sA sB : Bool) (fA fB : Option Bool) :
    CUk (n := n) (m := m) (k := k) (t := t) (key, sA, sB, fA, fB, false, false, false, false, ()) = CRes.det :=
  funext fun v => funext fun c => CU_none v c

/-- The catch-up map, from the fields written: leaf by leaf. -/
theorem kC_den (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (kf : Vals (KEY.Fields ℓ)) :
    kC n m k ℓ t (Vals.append _ _ v (xsC n m k ℓ t c kf)) = DenL (wF (lookOut ℓ kf).2) (CUk kf v c) := by
  obtain ⟨vv, vb, va, vq⟩ := c
  rw [kC_sem, ← Interp_den]
  rfl

@[reassoc]
theorem writeAll_Cm (u : Vals (Fs n m k ℓ t).Ts) :
    writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts u ≫ Cm n m k ℓ t = kC n m k ℓ t u :=
  writeAll_readE _ _ _ _

variable (n m k ℓ t) in
/-- The fused system's port for KEY's honest port `a`. -/
abbrev hP (a : (KEY.H ℓ).Port) : ((KEY.H ℓ).sum (IE n m k ℓ t)).Port := .inl a

/-- **The eager step at an honest port, from the fields written**: KEY's step, then the catch-up on what it showed. -/
theorem eager_written (a : (KEY.H ℓ).Port) (stepK : Vals (KEY.Fields ℓ) → Vals (KEY.Fields ℓ))
    (qi : 𝟙_ QSys ⟶ ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t a))
    (ao : Vals (KEY.Fields ℓ) → (𝟙_ QSys ⟶ ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.Out (hP n m k ℓ t a)))
    (hK : ∀ v c K, Known (Fs n m k ℓ t).res (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
      (Vals.append _ _ v (xsC n m k ℓ t c K))) (hP n m k ℓ t a) qi
      (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c (stepK K)))) (ao K))
    (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : Vals (KEY.Fields ℓ)) :
    (qi ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t a) ◁
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t a) ≫ (_ ◁ Cm n m k ℓ t) =
    (λ_ _).hom ≫ DenL (wF (lookOut ℓ (stepK K)).2) (CUk (stepK K) v c) ≫ (λ_ _).inv ≫ (ao K ▷ _) := by
  have h := hK v c K
  unfold Known at h
  rw [reassoc_of% h, ← whisker_exchange, ← leftUnitor_inv_naturality_assoc]
  rw [writeAll_Cm_assoc, kC_den]

/-- The eager step, from a leaf's fields written. -/
theorem eager_leaf (a : (KEY.H ℓ).Port) (stepK : Vals (KEY.Fields ℓ) → Vals (KEY.Fields ℓ))
    (qi : 𝟙_ QSys ⟶ ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t a))
    (ao : Vals (KEY.Fields ℓ) → (𝟙_ QSys ⟶ ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.Out (hP n m k ℓ t a)))
    (hK : ∀ v c K, Known (Fs n m k ℓ t).res (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
      (Vals.append _ _ v (xsC n m k ℓ t c K))) (hP n m k ℓ t a) qi
      (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c (stepK K)))) (ao K))
    (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : Vals (KEY.Fields ℓ)) :
    wF K v c ≫ (λ_ _).inv ≫ (qi ▷ _) ≫ (Fs n m k ℓ t).res.step (hP n m k ℓ t a) ≫ (_ ◁ Cm n m k ℓ t) =
      DenL (wF (lookOut ℓ (stepK K)).2) (CUk (stepK K) v c) ≫ (λ_ _).inv ≫ (ao K ▷ _) := by
  have h := eager_written a stepK qi ao hK v c K
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  rw [← Iso.inv_comp_eq] at h
  simp only [Category.assoc] at h ⊢
  exact h.trans (by simp only [Iso.inv_hom_id_assoc])

/-- **At an honest port, the eager step commutes with the catch-up**, once catching up after the step is catching up
before it, then on what it adds. -/
theorem honest_written (a : (KEY.H ℓ).Port) (stepK : Vals (KEY.Fields ℓ) → Vals (KEY.Fields ℓ))
    (qi : 𝟙_ QSys ⟶ ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t a))
    (ao : Vals (KEY.Fields ℓ) → (𝟙_ QSys ⟶ ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.Out (hP n m k ℓ t a)))
    (hK : ∀ v c K, Known (Fs n m k ℓ t).res (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
      (Vals.append _ _ v (xsC n m k ℓ t c K))) (hP n m k ℓ t a) qi
      (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c (stepK K)))) (ao K))
    (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : Vals (KEY.Fields ℓ))
    (hao : ao (lookOut ℓ K).2 = ao K) (hK2 : (lookOut ℓ (stepK (lookOut ℓ K).2)).2 = (lookOut ℓ (stepK K)).2)
    (hCU : CUk (stepK K) v c = (CUk K v c).bind (CUk (stepK (lookOut ℓ K).2))) :
    (qi ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t a) ◁
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t a) ≫ (_ ◁ Cm n m k ℓ t) =
    (qi ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t a) ◁
        kC n m k ℓ t (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t a) ≫ (_ ◁ Cm n m k ℓ t) := by
  rw [eager_written a stepK qi ao hK v c K, kC_den, ← whisker_exchange_assoc, id_whiskerLeft]
  simp only [Category.assoc]
  conv_rhs => rw [DenL_comp]
  simp only [eager_leaf a stepK qi ao hK]
  rw [← DenL_comp, ← DenL_bind, ← hCU]
  simp only [lookOut] at hK2 hao
  rw [hK2, hao]


/-- **Alice starts**: the eager step commutes with the catch-up. -/
theorem honest_startA (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : Vals (KEY.Fields ℓ)) :
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inl .Start)) ◁
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inl .Start)) ≫ (_ ◁ Cm n m k ℓ t) =
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inl .Start)) ◁
        kC n m k ℓ t (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inl .Start)) ≫ (_ ◁ Cm n m k ℓ t) := by
  refine honest_written (.inl .Start) (startA ℓ) _ (fun _ => writeAll [] [] [] PUnit.unit) (fun v c K => by
    obtain ⟨vv, vb, va, vq⟩ := c
    exact startA_stepF v vv vb va vq K) v c K ?_ ?_ ?_
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K
    exact CU_sA _ _ _ _ v c

/-- **Bob starts**: the eager step commutes with the catch-up. -/
theorem honest_startB (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : Vals (KEY.Fields ℓ)) (h : VerdictAfterMeas v) :
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inr .Start)) ◁
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Start)) ≫ (_ ◁ Cm n m k ℓ t) =
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inr .Start)) ◁
        kC n m k ℓ t (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Start)) ≫ (_ ◁ Cm n m k ℓ t) := by
  refine honest_written (.inr .Start) (startB ℓ) _ (fun _ => writeAll [] [] [] PUnit.unit) (fun v c K => by
    obtain ⟨vv, vb, va, vq⟩ := c
    exact startB_stepF v vv vb va vq K) v c K ?_ ?_ ?_
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K
    exact CU_sB _ _ _ _ v c h

/-- **Alice asks for the key**: the eager step commutes with the catch-up. -/
theorem honest_getA (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : Vals (KEY.Fields ℓ)) :
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inl .Get)) ◁
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inl .Get)) ≫ (_ ◁ Cm n m k ℓ t) =
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inl .Get)) ◁
        kC n m k ℓ t (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inl .Get)) ≫ (_ ◁ Cm n m k ℓ t) := by
  refine honest_written (.inl .Get) (getA ℓ) _ (fun K => writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ K.1 K.2.1 K.2.2.2.1, ())) (fun v c K => by
    obtain ⟨vv, vb, va, vq⟩ := c
    exact getA_stepF v vv vb va vq K) v c K ?_ ?_ ?_
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K
    cases sA
    · show _ = (CUk _ v c).bind (CUk (key, false, sB, fA, fB, false, false, false, false, ()))
      rw [CUk_quiet, CRes.bind_det]; rfl
    · exact CU_gA _ _ _ _ v c

/-- **Bob asks for the key**: the eager step commutes with the catch-up. -/
theorem honest_getB (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : Vals (KEY.Fields ℓ)) :
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inr .Get)) ◁
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Get)) ≫ (_ ◁ Cm n m k ℓ t) =
    (writeAll [] [] [] PUnit.unit ▷ _) ≫ (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inr .Get)) ◁
        kC n m k ℓ t (Vals.append _ _ v (xsC n m k ℓ t c K))) ≫
      (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Get)) ≫ (_ ◁ Cm n m k ℓ t) := by
  refine honest_written (.inr .Get) (getB ℓ) _ (fun K => writeAll [] [] [RegTy.of (Option (BB84.Bits ℓ))] (keyOut ℓ K.1 K.2.2.1 K.2.2.2.2.1, ())) (fun v c K => by
    obtain ⟨vv, vb, va, vq⟩ := c
    exact getB_stepF v vv vb va vq K) v c K ?_ ?_ ?_
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K; rfl
  · obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := K
    cases sB
    · show _ = (CUk _ v c).bind (CUk (key, sA, false, fA, fB, false, false, false, false, ()))
      rw [CUk_quiet, CRes.bind_det]; rfl
    · exact CU_gB _ _ _ _ v c

end ACBB84
