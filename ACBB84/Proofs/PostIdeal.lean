/-
# `post_secure`, S1: the ideal world, fused

The ideal world of `post_secure` (KEY, the simulator on its adversary's ports, running copies of the four resources
of its own) is simulated by one system given by code (`idealHom`), as the real world is (`PostReal`).
-/
import ACBB84.Proofs.PostReal

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable (n m k ℓ t : ℕ)

/-- The honest ports of the four resources. -/
noncomputable abbrev HR4 := (QMEAS.H n).iface ⊕ᵢ ((AUTH.H (AliceMsg n m k ℓ t)).iface ⊕ᵢ
  ((AUTHR.H (BobMsg n)).iface ⊕ᵢ (AUTHR.H Bool).iface))

/-- The simulator's questions to its copies, at the ports of the copies' honest faces split. -/
noncomputable def simIn : Relabel ((KEY.E ℓ).iface ⊕ᵢ (HR4 n m k ℓ t ⊕ᵢ ER n m k ℓ t))
    ((KEY.E ℓ).iface ⊕ᵢ ((((QMEAS.A n).iface ⊕ᵢ (QMEAS.B n).iface) ⊕ᵢ
      (((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ (AUTH.B (AliceMsg n m k ℓ t)).iface) ⊕ᵢ
        (((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.B (BobMsg n)).iface) ⊕ᵢ
          ((AUTHR.A Bool).iface ⊕ᵢ (AUTHR.B Bool).iface)))) ⊕ᵢ ER n m k ℓ t)) where
  f := id
  hIn j := by rcases j with _ | ((_ | _) | (_ | _) | (_ | _) | (_ | _)) | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with _ | ((_ | _) | (_ | _) | (_ | _) | (_ | _)) | (_ | _ | _ | _) <;> rfl

/-- The simulator, on KEY's adversary ports, with its copies. -/
noncomputable abbrev σS := ((Converter.relay (Relabel.rightUnitorInv (KEY.E ℓ).iface)).comp
  ((Converter.parR (KEY.E ℓ).iface (RR n m k ℓ t)).comp ((Converter.relay (simIn n m k ℓ t)).comp
    (post_secure.sim n m k ℓ t)))).comp
  (Converter.relay (Q := ER n m k ℓ t) ⟨id, fun j => by rcases j with _ | _ | _ | _ <;> rfl,
    fun j => by rcases j with _ | _ | _ | _ <;> rfl⟩)

/-! ### KEY beside the four resources, fused -/

noncomputable abbrev XK := (KEY.hres ℓ).toW
noncomputable abbrev pcK := (KEY.hres ℓ).pc

noncomputable abbrev cKey : QCode (Interface.empty (C := QSys)) [] [] (Vals (KEY.Fields ℓ)) :=
  QCode.sample (BB84.Bits ℓ) fun key => QCode.done (key, false, false, none, none, false, false, false, false, ())

theorem XK_init : (XK ℓ).init = codeInit (cKey ℓ) (fun _ => 𝟙 _) := by
  simp only [HRes.toW, KEY.hres, codeInit, Category.id_comp]
  rw [KEY.init_eq]

noncomputable abbrev vF1 : Vals (F1 n m k ℓ t).Ts := Vals.append _ _ (v2 n m k ℓ t) (none, false, false, false, ())

/-- KEY and the four resources, side by side. -/
noncomputable abbrev PK := parW (XK ℓ) (pcK ℓ) (F1 n m k ℓ t) (pc1 n m k ℓ t)
  (codeInit (fuseDraws (cKey ℓ) (.done (vF1 n m k ℓ t))) (fusePrep (fun _ => 𝟙 _) (fun _ => parQ (qQ n) (q2 n m k ℓ t))))

noncomputable def HK := par_hom_init (XK ℓ) (pcK ℓ) (HRes.stepIs _) (F1 n m k ℓ t) (pc1 n m k ℓ t)
  (WRes.ofCode_stepIs _ _ _ _) (cKey ℓ) (fun _ => 𝟙 _) (XK_init ℓ) (.done (vF1 n m k ℓ t))
  (fun _ => parQ (qQ n) (q2 n m k ℓ t)) rfl

/-! ### The simulator beside KEY's honest ports -/

/-- The copies' honest faces, each split into Alice's and Bob's. -/
noncomputable abbrev Hsplit := (QMEAS.H n).sum ((AUTH.H (AliceMsg n m k ℓ t)).sum ((AUTHR.H (BobMsg n)).sum (AUTHR.H Bool)))
/-- The simulator's faces. -/
noncomputable abbrev SIq := (KEY.E ℓ).sum ((Hsplit n m k ℓ t).sum (IE n m k ℓ t))

/-- The simulator's faces, hybrid sum read on the core's. -/
noncomputable def σSI : Relabel (SIq n m k ℓ t).iface ((KEY.E ℓ).iface ⊕ᵢ ((((QMEAS.A n).iface ⊕ᵢ (QMEAS.B n).iface) ⊕ᵢ
      (((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ (AUTH.B (AliceMsg n m k ℓ t)).iface) ⊕ᵢ
        (((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.B (BobMsg n)).iface) ⊕ᵢ
          ((AUTHR.A Bool).iface ⊕ᵢ (AUTHR.B Bool).iface)))) ⊕ᵢ ER n m k ℓ t)) where
  f := id
  hIn j := by rcases j with _ | (((_ | _) | (_ | _) | (_ | _) | (_ | _)) | (_ | _ | _ | _)) <;> rfl
  hOut j := by rcases j with _ | (((_ | _) | (_ | _) | (_ | _) | (_ | _)) | (_ | _ | _ | _)) <;> rfl

/-- The simulator, as a hybrid converter. -/
noncomputable def simY : HConv (SIq n m k ℓ t) (IE n m k ℓ t) where
  Ts := post_secure.sim.Fields n m k ℓ t
  qf := post_secure.sim.QFields
  init := (post_secure.sim.init n m k ℓ t).eval
  handle
    | .inl .Take => fun q v => (post_secure.sim.handle__part_qm_E_Take n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inl .Put => fun q v => (post_secure.sim.handle__part_qm_E_Put n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inl .Pass => fun q v => (post_secure.sim.handle__part_qm_E_Pass n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inr (.inl .Read) => fun q v => (post_secure.sim.handle__part__part_ab_E_Read n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inr (.inl .Deliver) => fun q v =>
        (post_secure.sim.handle__part__part_ab_E_Deliver n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inr (.inr (.inl .Read)) => fun q v =>
        (post_secure.sim.handle__part__part__part_ba_E_Read n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inr (.inr (.inl .Deliver)) => fun q v =>
        (post_secure.sim.handle__part__part__part_ba_E_Deliver n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inr (.inr (.inr .Read)) => fun q v =>
        (post_secure.sim.handle__part__part__part_vb_E_Read n m k ℓ t q v).rename (σSI n m k ℓ t)
    | .inr (.inr (.inr .Deliver)) => fun q v =>
        (post_secure.sim.handle__part__part__part_vb_E_Deliver n m k ℓ t q v).rename (σSI n m k ℓ t)

noncomputable abbrev cSim : QCode (Interface.empty (C := QSys)) [] [] (Vals (post_secure.sim.Fields n m k ℓ t)) :=
  QCode.sample (BB84.Bits n) fun x => QCode.sample (BB84.Bits n) fun θ => QCode.sample (TestSet m k) fun π =>
    QCode.sample (Seed m ℓ) fun pa => QCode.sample (Seed m t) fun au => QCode.sample (BB84.Bits n) fun θ' =>
      QCode.done (x, θ, π, pa, au, θ', fun _ => false, false, false, false, false, false, false, false, false, ())

theorem simY_init : (simY n m k ℓ t).init = codeInit (cSim n m k ℓ t) (fun _ => 𝟙 _) := by
  simp only [simY, codeInit, Category.id_comp]
  rw [post_secure.sim.init_eq]

/-- KEY and the copies' ports, as KEY's honest ones, then the simulator's. -/
noncomputable def ρs : QRelabel ((KEY.O ℓ).sum (OR n m k ℓ t)) ((KEY.H ℓ).sum (SIq n m k ℓ t)) where
  f
    | .inl h => .inl (.inl h)
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr (.inl (.inl h))) => .inr (.inl (.inl h))
    | .inr (.inr (.inl (.inr (.inl h)))) => .inr (.inr (.inl (.inl h)))
    | .inr (.inr (.inl (.inr (.inr (.inl h))))) => .inr (.inr (.inr (.inl (.inl h))))
    | .inr (.inr (.inl (.inr (.inr (.inr h))))) => .inr (.inr (.inr (.inr (.inl h))))
    | .inr (.inr (.inr (.inl e))) => .inr (.inl (.inr e))
    | .inr (.inr (.inr (.inr (.inl e)))) => .inr (.inr (.inl (.inr e)))
    | .inr (.inr (.inr (.inr (.inr (.inl e))))) => .inr (.inr (.inr (.inl (.inr e))))
    | .inr (.inr (.inr (.inr (.inr (.inr e))))) => .inr (.inr (.inr (.inr (.inr e))))
  hQ j := by rcases j with _ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl
  hA j := by rcases j with _ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl
  hQIn j := by rcases j with _ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl
  hQOut j := by rcases j with _ | _ | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl

noncomputable abbrev Xs := (PK n m k ℓ t).relabel (ρs n m k ℓ t)
noncomputable abbrev pcXs := (parPC (pcK ℓ) (pc1 n m k ℓ t)).relabel (ρs n m k ℓ t)

theorem Xs_stepIs : (Xs n m k ℓ t).StepIs (pcXs n m k ℓ t) :=
  WRes.relabel_stepIs _ _ (WRes.ofCode_stepIs _ _ _ _) _

noncomputable abbrev cPK : QCode (Interface.empty (C := QSys)) [] [] (Vals ((F1 n m k ℓ t).Ts ++ (XK ℓ).Ts)) :=
  fuseDraws (cKey ℓ) (.done (vF1 n m k ℓ t))
noncomputable abbrev QPK : Vals ((F1 n m k ℓ t).Ts ++ (XK ℓ).Ts) → (𝟙_ QSys ⟶ ctx ((F1 n m k ℓ t).qf ++ᶜ (XK ℓ).qf)) :=
  fusePrep (fun _ => 𝟙 _) (fun _ => parQ (qQ n) (q2 n m k ℓ t))

/-- The simulator beside KEY's honest ports, on KEY and its copies. -/
noncomputable abbrev Fs := besideRW (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t)
  (codeInit (fuseDraws (cPK n m k ℓ t) (cSim n m k ℓ t)) (fusePrep (QPK n m k ℓ t) (fun _ => 𝟙 _)))

noncomputable def Hs := besideR_hom_init (Xs n m k ℓ t) (pcXs n m k ℓ t) (Xs_stepIs n m k ℓ t) (simY n m k ℓ t)
  (cPK n m k ℓ t) (QPK n m k ℓ t) rfl (cSim n m k ℓ t) (fun _ => 𝟙 _) (simY_init n m k ℓ t)

/-- The simulator's answers, hybrid sum read on the core's. -/
noncomputable def σO : Relabel (IE n m k ℓ t).iface (ER n m k ℓ t) where
  f := id
  hIn j := by rcases j with _ | _ | _ | _ <;> rfl
  hOut j := by rcases j with _ | _ | _ | _ <;> rfl

/-- **The hybrid simulator is the generated one**, beside KEY's honest ports: its questions and answers read on the
core's sums. -/
noncomputable def simIso (Z₀ : Resource ((KEY.H ℓ).iface ⊕ᵢ (SIq n m k ℓ t).iface)) :
    Resource.Iso ((attach (Converter.parR (KEY.H ℓ).iface (simY n m k ℓ t).conv) Z₀).restrict
        ((Relabel.id _).sum (σO n m k ℓ t)))
      (attach (Converter.parR (KEY.H ℓ).iface ((post_secure.sim n m k ℓ t).relabelIn (σSI n m k ℓ t))) Z₀) :=
  by
  refine parRRenamedIso _ _ _ _ _ (σO n m k ℓ t) ?_ Z₀
  intro k
  rcases k with (_ | _ | _) | (_ | _) | (_ | _) | (_ | _) <;> apply heq_of_eq <;>
    simp only [simY, post_secure.sim, answerH_rename, outH_rename] <;> rfl

/-- KEY's ports, hybrid sum read on the core's. -/
noncomputable def κ : Relabel (KEY.O ℓ).iface ((KEY.H ℓ).iface ⊕ᵢ (KEY.E ℓ).iface) where
  f := id
  hIn j := by rcases j with _ | _ <;> rfl
  hOut j := by rcases j with _ | _ <;> rfl

/-- KEY, as the reshaped ideal world sees it: its fused resource restricted. -/
noncomputable def isoK : Resource.Iso
    (((KEY ℓ).toRes.restrict ((Relabel.id (KEY.H ℓ).iface).sum (Relabel.rightUnitorInv (KEY.E ℓ).iface))).restrict
      (Relabel.assocInv (KEY.H ℓ).iface (KEY.E ℓ).iface Interface.empty)).restrictL
    ((XK ℓ).res.restrict (κ ℓ)) := by
  have t := ((((unsumIso (XK ℓ).res).symm.restrict ((Relabel.id (KEY.H ℓ).iface).sum
    (Relabel.rightUnitorInv (KEY.E ℓ).iface))).trans (restrictRestrictIso _ _ _)).restrict
      (Relabel.assocInv (KEY.H ℓ).iface (KEY.E ℓ).iface Interface.empty)).trans (restrictRestrictIso _ _ _)
  exact (restrictLIso _).trans ((t.restrict _).trans ((restrictRestrictIso _ _ _).trans
    (restrictCongrIso _ _ (fun j => by rcases j with (_ | _) | _ <;> rfl) _)))



/-- The simulator's fused ports, read on the core's. -/
noncomputable def μs : Relabel ((KEY.H ℓ).sum (IE n m k ℓ t)).iface ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) where
  f := id
  hIn j := by rcases j with _ | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with _ | (_ | _ | _ | _) <;> rfl

/-- The last relay of the simulator's stack. -/
noncomputable abbrev eR : Relabel (ER n m k ℓ t) (ER n m k ℓ t) :=
  ⟨id, fun j => by rcases j with _ | _ | _ | _ <;> rfl, fun j => by rcases j with _ | _ | _ | _ <;> rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The ideal world, fused**: the simulator's fused layer, its ports read on the world's, simulates the ideal world. -/
noncomputable def idealHom : Resource.Hom
    (((Fs n m k ℓ t).res.restrict (μs n m k ℓ t)).restrict ((Relabel.id (KEY.H ℓ).iface).sum (eR n m k ℓ t)))
    ((KEY ℓ).comp (Converter.parR (KEY.H ℓ).iface (σS n m k ℓ t))).toRes := by
  rw [toRes_comp]
  refine Resource.Hom.comp ?h ((compParRIso _ _ _ _).trans (Resource.Iso.under _
    (((compParRIso _ _ _ _).trans (compParRIso _ _ _ _)).trans (compParRIso _ _ _ _)))).symm.toHom
  refine Resource.Hom.comp ?h2 ((relayParRIso _ _ _).trans (Resource.Iso.restrict (Resource.Iso.under _
    ((relayParRIso _ _ _).trans (Resource.Iso.restrict ((Resource.Iso.under _ (relayParRIso _ _ _)).trans
      ((parRParRIso _ _ _ _).trans (Resource.Iso.restrict (parRIso _ _) _))) _))) _)).symm.toHom
  refine Resource.Hom.restrict ?h3 _
  refine ((Hs n m k ℓ t).restrict (μs n m k ℓ t)).comp ?_
  refine Resource.Hom.comp ((restrictRestrictIso _ _ _).trans (restrictCongrIso _
    ((Relabel.id (KEY.H ℓ).iface).sum (σO n m k ℓ t)) ?hf _)).toHom ?_
  case hf => intro j; rcases j with _ | (_ | _ | _ | _) <;> rfl
  refine Resource.Hom.comp (simIso n m k ℓ t _).toHom ?_
  rw [attach_relabelIn_parR]
  refine Resource.Hom.under _ ?_
  refine Resource.Hom.comp ?_ ((((Resource.Hom.parR ((XK ℓ).res.restrict (κ ℓ)) (HR n m k ℓ t)).comp
    (Resource.Hom.parL (isoK ℓ).symm.toHom (RR n m k ℓ t).toRes)).restrict
      (Relabel.assoc (KEY.H ℓ).iface (KEY.E ℓ).iface (HR4 n m k ℓ t ⊕ᵢ ER n m k ℓ t))).restrict
        ((Relabel.id (KEY.H ℓ).iface).sum (simIn n m k ℓ t)))
  have tR := ((((parRestrictIso (κ ℓ) (ρR n m k ℓ t) (XK ℓ).res (F1 n m k ℓ t).res).restrict
    (Relabel.assoc (KEY.H ℓ).iface (KEY.E ℓ).iface (HR4 n m k ℓ t ⊕ᵢ ER n m k ℓ t))).trans
      (restrictRestrictIso _ _ _)).restrict ((Relabel.id (KEY.H ℓ).iface).sum (simIn n m k ℓ t))).trans
        (restrictRestrictIso _ _ _)
  have tL := (((restrictRestrictIso (ρs n m k ℓ t).toRelabel ((KEY.H ℓ).sumRelabel (SIq n m k ℓ t))
    (PK n m k ℓ t).res).restrict ((Relabel.id (KEY.H ℓ).iface).sum (σSI n m k ℓ t))).trans
      (restrictRestrictIso _ _ _))
  refine Resource.Hom.comp tL.toHom ?_
  refine Resource.Hom.comp ((HK n m k ℓ t).restrict _) ?_
  exact ((restrictRestrictIso _ _ _).trans ((restrictCongrIso _ _ (fun j => by
    rcases j with (_ | _) | _ | ((_ | _) | (_ | _) | (_ | _) | (_ | _)) | (_ | _ | _ | _) <;> rfl) _).trans
      tR.symm)).toHom

end ACBB84
