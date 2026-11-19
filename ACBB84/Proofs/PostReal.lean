/-
# `post_secure`, S1: the real world, fused

The real world of `post_secure` (the four resources under BB84's post-processing beside Eve's ports) is simulated by
one system given by code (`realHom`), built by the fusion lemmas of `ACHelpers.Target`:
- the four resources side by side (`parW`, `HR`);
- reshaped (`ACHelpers.Core.Reshape`): Alice beside Bob's and Eve's ports, Bob beside Alice's and Eve's;
- Alice then Bob fused beside the ports they pass on (`beside_hom_init`, `HLa`, `HLb`), the generated converters on the
  core's sum of faces read as hybrid converters (`aliceY`, `bobY`, questions renamed).
Restriction towers are compared by their port maps only (`restrictCongrIso`).
-/
import ACBB84.Specs
import ACHelpers
open ACLang ACQuantum CategoryTheory MonoidalCategory AC
namespace ACBB84

variable (n m k ℓ t : ℕ)

/-- The hybrid sum of four faces, read on the core's sum. -/
@[reducible] noncomputable def sum4Relabel (A₁ A₂ A₃ A₄ : QIface QSys) :
    Relabel (A₁.sum (A₂.sum (A₃.sum A₄))).iface (A₁.iface ⊕ᵢ (A₂.iface ⊕ᵢ (A₃.iface ⊕ᵢ A₄.iface))) :=
  (QIface.sumRelabel A₁ _).comp (Relabel.sum (Relabel.id _) ((QIface.sumRelabel A₂ _).comp
    (Relabel.sum (Relabel.id _) (QIface.sumRelabel A₃ A₄))))

/-- Alice's faces. -/
noncomputable abbrev IA := (QMEAS.A n).sum ((AUTH.A (AliceMsg n m k ℓ t)).sum ((AUTHR.A (BobMsg n)).sum (AUTHR.A Bool)))

/-- Alice, as a hybrid converter on the hybrid sum of her faces. -/
noncomputable def aliceY : HConv (IA n m k ℓ t) (KEY.A ℓ) where
  Ts := post.alice.Fields n m k ℓ t
  qf := post.alice.QFields
  init := (post.alice.init n m k ℓ t).eval
  handle
    | .Start => fun q v => (post.alice.handle_A_Start n m k ℓ t q v).rename (sum4Relabel _ _ _ _)
    | .Get => fun q v => (post.alice.handle_A_Get n m k ℓ t q v).rename (sum4Relabel _ _ _ _)

theorem aliceY_conv : (aliceY n m k ℓ t).conv = (post.alice n m k ℓ t).relabelIn (sum4Relabel _ _ _ _) := by
  simp only [HConv.conv, Converter.relabelIn, post.alice]
  congr 1
  funext j
  cases j <;> simp only [aliceY, answerH_rename, outH_rename]

end ACBB84

namespace ACBB84
open AC

variable (n m k ℓ t : ℕ)

/-- The honest ports of the four resources, as Alice's then Bob's (the protocol's first relay). -/
noncomputable def relayIn : Relabel
    ((QMEAS.H n).iface ⊕ᵢ ((AUTH.H (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.H (BobMsg n)).iface ⊕ᵢ (AUTHR.H Bool).iface)))
    (((QMEAS.A n).iface ⊕ᵢ ((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.A Bool).iface))) ⊕ᵢ
      ((QMEAS.B n).iface ⊕ᵢ ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface)))) where
  f
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr (.inl a)) => .inr (.inl (.inl a))
    | .inl (.inr (.inr (.inl a))) => .inr (.inr (.inl (.inl a)))
    | .inl (.inr (.inr (.inr a))) => .inr (.inr (.inr (.inl a)))
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr (.inl b)) => .inr (.inl (.inr b))
    | .inr (.inr (.inr (.inl b))) => .inr (.inr (.inl (.inr b)))
    | .inr (.inr (.inr (.inr b))) => .inr (.inr (.inr (.inr b)))
  hIn j := by rcases j with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl

theorem post_eq : post n m k ℓ t = (Converter.relay (relayIn n m k ℓ t)).comp
    (((post.alice n m k ℓ t).par (post.bob n m k ℓ t)).comp (Converter.relay (Q := (KEY.H ℓ).iface)
      ⟨id, fun j => by cases j <;> rfl, fun j => by cases j <;> rfl⟩)) := by
  unfold post
  rfl

/-- The adversary's ports of the four resources. -/
noncomputable abbrev ER := (QMEAS.E n).iface ⊕ᵢ ((AUTH.E (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.E (BobMsg n)).iface ⊕ᵢ (AUTHR.E Bool).iface))

/-- The four resources. -/
noncomputable abbrev RR := (QMEAS n).pair ((AUTH (AliceMsg n m k ℓ t)).pair ((AUTHR (BobMsg n)).pair (AUTHR Bool)))

/-! ### The four resources, fused -/

noncomputable abbrev XQ := (QMEAS.hres n).toW
noncomputable abbrev XA := (AUTH.hres (AliceMsg n m k ℓ t)).toW
noncomputable abbrev XB := (AUTHR.hres (BobMsg n)).toW
noncomputable abbrev XV := (AUTHR.hres Bool).toW

theorem XQ_init : (XQ n).init = ((QCode.prep (P := Interface.empty) [] [] (BB84.vacuum n)
    (QCode.done (α := Unit) ())).toProg (fun _ => .ret (𝟙 _))).eval ≫
      writeAll [] (QMEAS.QFields n) (QMEAS.Fields n) (none, false, false, false, ()) := by
  simp only [HRes.toW, QMEAS.hres]
  rw [QMEAS.init_eq]
  simp only [QCode.toProg, AC.eval_precomp, AC.Prog.eval_ret, Category.comp_id]

theorem XA_init : (XA n m k ℓ t).init = 𝟙 _ ≫ writeAll [] (AUTH.QFields (AliceMsg n m k ℓ t)) (AUTH.Fields (AliceMsg n m k ℓ t)) (none, false, ()) := by
  simp only [HRes.toW, AUTH.hres]
  rw [AUTH.init_eq]
  simp only [QCode.toProg, AC.Prog.eval_ret, Category.id_comp]

theorem XB_init : (XB n).init = 𝟙 _ ≫ writeAll [] (AUTHR.QFields (BobMsg n)) (AUTHR.Fields (BobMsg n)) (none, false, ()) := by
  simp only [HRes.toW, AUTHR.hres]
  rw [AUTHR.init_eq]
  simp only [QCode.toProg, AC.Prog.eval_ret, Category.id_comp]

theorem XV_init : (XV).init = 𝟙 _ ≫ writeAll [] (AUTHR.QFields Bool) (AUTHR.Fields Bool) (none, false, ()) := by
  simp only [HRes.toW, AUTHR.hres]
  rw [AUTHR.init_eq]
  simp only [QCode.toProg, AC.Prog.eval_ret, Category.id_comp]

noncomputable abbrev qQ := ((QCode.prep (P := Interface.empty) [] [] (BB84.vacuum n)
    (QCode.done (α := Unit) ())).toProg (fun _ => .ret (𝟙 _))).eval

noncomputable abbrev pcQ := (QMEAS.hres n).pc
noncomputable abbrev pcA := (AUTH.hres (AliceMsg n m k ℓ t)).pc
noncomputable abbrev pcB := (AUTHR.hres (BobMsg n)).pc
noncomputable abbrev pcV := (AUTHR.hres Bool).pc

/-- Two of the four resources. -/
noncomputable abbrev F3 := parW (XB n) (pcB n) XV pcV (parInit (𝟙 _) (𝟙 _) (none, false, ()) (none, false, ()))
noncomputable abbrev pc3 := parPC (pcB n) pcV
noncomputable abbrev q3 := parQ (C := QSys) (qf := AUTHR.QFields (BobMsg n)) (qf' := AUTHR.QFields Bool) (𝟙 _) (𝟙 _)
noncomputable abbrev v3 : Vals (XV.Ts ++ (XB n).Ts) := Vals.append _ _ (none, false, ()) (none, false, ())
/-- Three. -/
noncomputable abbrev F2 := parW (XA n m k ℓ t) (pcA n m k ℓ t) (F3 n) (pc3 n) (parInit (𝟙 _) (q3 n) (none, false, ()) (v3 n))
noncomputable abbrev pc2 := parPC (pcA n m k ℓ t) (pc3 n)
noncomputable abbrev pc1 := parPC (pcQ n) (pc2 n m k ℓ t)
noncomputable abbrev q2 := parQ (C := QSys) (qf := AUTH.QFields (AliceMsg n m k ℓ t)) (𝟙 _) (q3 n)
noncomputable abbrev v2 : Vals ((F3 n).Ts ++ (XA n m k ℓ t).Ts) := Vals.append _ _ (v3 n) (none, false, ())
/-- All four. -/
noncomputable abbrev F1 := parW (XQ n) (pcQ n) (F2 n m k ℓ t) (pc2 n m k ℓ t)
  (parInit (qQ n) (q2 n m k ℓ t) (none, false, false, false, ()) (v2 n m k ℓ t))

noncomputable def H3 := par_hom_written (XB n) (pcB n) (HRes.stepIs _) XV pcV (HRes.stepIs _)
  (𝟙 _) (none, false, ()) (XB_init n) (𝟙 _) (none, false, ()) XV_init

noncomputable def H2 := (par_hom_written (XA n m k ℓ t) (pcA n m k ℓ t) (HRes.stepIs _) (F3 n) (pc3 n)
  (WRes.ofCode_stepIs _ _ _ _) (𝟙 _) (none, false, ()) (XA_init n m k ℓ t) (q3 n) (v3 n) rfl).comp
  ((Resource.Hom.parR _ (H3 n)).restrict _)

noncomputable def H1 := (par_hom_written (XQ n) (pcQ n) (HRes.stepIs _) (F2 n m k ℓ t) (pc2 n m k ℓ t)
  (WRes.ofCode_stepIs _ _ _ _) (qQ n) _ (XQ_init n) (q2 n m k ℓ t) (v2 n m k ℓ t) rfl).comp
  ((Resource.Hom.parR _ (H2 n m k ℓ t)).restrict _)


/-- The core pair's ports, at the fused nest's. -/
noncomputable def ρR : Relabel ((QMEAS.O n).sum ((AUTH.O (AliceMsg n m k ℓ t)).sum ((AUTHR.O (BobMsg n)).sum (AUTHR.O Bool)))).iface
    (((QMEAS.H n).iface ⊕ᵢ ((AUTH.H (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.H (BobMsg n)).iface ⊕ᵢ (AUTHR.H Bool).iface))) ⊕ᵢ
      ER n m k ℓ t) where
  f
    | .inl (.inl h) => .inl (.inl h)
    | .inl (.inr (.inl h)) => .inr (.inl (.inl h))
    | .inl (.inr (.inr (.inl h))) => .inr (.inr (.inl (.inl h)))
    | .inl (.inr (.inr (.inr h))) => .inr (.inr (.inr (.inl h)))
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr (.inl e)) => .inr (.inl (.inr e))
    | .inr (.inr (.inr (.inl e))) => .inr (.inr (.inl (.inr e)))
    | .inr (.inr (.inr (.inr e))) => .inr (.inr (.inr (.inr e)))
  hIn j := by rcases j with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl

noncomputable abbrev mid3 := Relabel.mid (AUTHR.H (BobMsg n)).iface (AUTHR.E (BobMsg n)).iface (AUTHR.H Bool).iface
  (AUTHR.E Bool).iface
noncomputable abbrev mid2 := Relabel.mid (AUTH.H (AliceMsg n m k ℓ t)).iface (AUTH.E (AliceMsg n m k ℓ t)).iface
  ((AUTHR.H (BobMsg n)).iface ⊕ᵢ (AUTHR.H Bool).iface) ((AUTHR.E (BobMsg n)).iface ⊕ᵢ (AUTHR.E Bool).iface)
noncomputable abbrev mid1 := Relabel.mid (QMEAS.H n).iface (QMEAS.E n).iface
  ((AUTH.H (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.H (BobMsg n)).iface ⊕ᵢ (AUTHR.H Bool).iface))
  ((AUTH.E (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.E (BobMsg n)).iface ⊕ᵢ (AUTHR.E Bool).iface))

/-- The four resources, as the core's nested pairs, from their two-by-two forms. -/
noncomputable def HW : Resource.Hom
    ((Resource.par (QMEAS n).toRes ((Resource.par (AUTH (AliceMsg n m k ℓ t)).toRes
      ((Resource.par (AUTHR (BobMsg n)).toRes (AUTHR Bool).toRes).restrict (mid3 n))).restrict
        (mid2 n m k ℓ t))).restrict (mid1 n m k ℓ t))
    (RR n m k ℓ t).toRes :=
  (((Resource.Hom.parR _ (((Resource.Hom.parR _ (pairIso (AUTHR (BobMsg n)) (AUTHR Bool)).symm.toHom).restrict _).comp
    (pairIso (AUTH (AliceMsg n m k ℓ t)) _).symm.toHom)).restrict _).comp (pairIso (QMEAS n) _).symm.toHom)

set_option maxHeartbeats 1000000 in
/-- **The four resources, fused, simulate the core's nested pairs.** -/
noncomputable def HR : Resource.Hom ((F1 n m k ℓ t).res.restrict (ρR n m k ℓ t)) (RR n m k ℓ t).toRes := by
  refine ((H1 n m k ℓ t).restrict (ρR n m k ℓ t)).comp (Resource.Hom.comp ?_ (HW n m k ℓ t))
  refine Resource.Iso.toHom ?_
  have tM := ((Resource.Iso.parR _ (((Resource.Iso.parR _ (((((unsumIso (XB n).res).symm.parL _).trans
      (Resource.Iso.parR _ (unsumIso XV.res).symm)).trans (parRestrictIso _ _ _ _)).restrict (mid3 n) |>.trans
        (restrictRestrictIso _ _ _))).trans ((unsumIso (XA n m k ℓ t).res).symm.parL _) |>.trans
          (parRestrictIso _ _ _ _)).restrict (mid2 n m k ℓ t) |>.trans (restrictRestrictIso _ _ _))).trans
      ((unsumIso (XQ n).res).symm.parL _) |>.trans (parRestrictIso _ _ _ _)).restrict (mid1 n m k ℓ t)
      |>.trans (restrictRestrictIso _ _ _)
  have a3 := ((restrictIdIso (Relabel.id _) (fun _ => rfl) (XA n m k ℓ t).res).symm.parL
    (((XB n).res.par XV.res).restrict ((AUTHR.O (BobMsg n)).unsumRelabel (AUTHR.O Bool)))).trans
    (parRestrictIso _ _ _ _)
  have a2 := (a3.restrict ((AUTH.O (AliceMsg n m k ℓ t)).unsumRelabel ((AUTHR.O (BobMsg n)).sum (AUTHR.O Bool)))).trans
    (restrictRestrictIso _ _ _)
  have a1 := ((Resource.Iso.parR (XQ n).res a2).trans
    ((restrictIdIso (Relabel.id _) (fun _ => rfl) (XQ n).res).symm.parL _)).trans (parRestrictIso _ _ _ _)
  have tT := (((a1.restrict
    ((QMEAS.O n).unsumRelabel ((AUTH.O (AliceMsg n m k ℓ t)).sum ((AUTHR.O (BobMsg n)).sum (AUTHR.O Bool))))).trans
      (restrictRestrictIso _ _ _)).restrict (ρR n m k ℓ t)).trans (restrictRestrictIso _ _ _)
  refine tT.trans ((restrictCongrIso _ _ ?hf _).trans tM.symm)
  case hf =>
    intro j
    rcases j with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl


/-! ### Alice beside the ports she passes on -/

noncomputable abbrev IB := (QMEAS.B n).sum ((AUTH.B (AliceMsg n m k ℓ t)).sum ((AUTHR.B (BobMsg n)).sum (AUTHR.B Bool)))
noncomputable abbrev IE := (QMEAS.E n).sum ((AUTH.E (AliceMsg n m k ℓ t)).sum ((AUTHR.E (BobMsg n)).sum (AUTHR.E Bool)))
noncomputable abbrev OR := (QMEAS.O n).sum ((AUTH.O (AliceMsg n m k ℓ t)).sum ((AUTHR.O (BobMsg n)).sum (AUTHR.O Bool)))

/-- The fused resources' ports, as Alice's, then Bob's and Eve's. -/
noncomputable def ρa : QRelabel (OR n m k ℓ t) ((IA n m k ℓ t).sum ((IB n m k ℓ t).sum (IE n m k ℓ t))) where
  f
    | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr (.inl a)) => .inr (.inl (.inl (.inl a)))
    | .inl (.inr (.inr (.inl a))) => .inr (.inr (.inl (.inl (.inl a))))
    | .inl (.inr (.inr (.inr a))) => .inr (.inr (.inr (.inl (.inl a))))
    | .inr (.inl (.inl b)) => .inl (.inl (.inr b))
    | .inr (.inl (.inr (.inl b))) => .inr (.inl (.inl (.inr b)))
    | .inr (.inl (.inr (.inr (.inl b)))) => .inr (.inr (.inl (.inl (.inr b))))
    | .inr (.inl (.inr (.inr (.inr b)))) => .inr (.inr (.inr (.inl (.inr b))))
    | .inr (.inr (.inl e)) => .inl (.inr e)
    | .inr (.inr (.inr (.inl e))) => .inr (.inl (.inr e))
    | .inr (.inr (.inr (.inr (.inl e)))) => .inr (.inr (.inl (.inr e)))
    | .inr (.inr (.inr (.inr (.inr e)))) => .inr (.inr (.inr (.inr e)))
  hQ j := by rcases j with (_ | _ | _ | _) | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl
  hA j := by rcases j with (_ | _ | _ | _) | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl
  hQIn j := by rcases j with (_ | _ | _ | _) | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl
  hQOut j := by rcases j with (_ | _ | _ | _) | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl

/-- The fused resources, on Alice's ports and the ports she passes on. -/
noncomputable abbrev Xa := (F1 n m k ℓ t).relabel (ρa n m k ℓ t)

noncomputable abbrev pcXa := (pc1 n m k ℓ t).relabel (ρa n m k ℓ t)

theorem Xa_stepIs : (Xa n m k ℓ t).StepIs (pcXa n m k ℓ t) :=
  WRes.relabel_stepIs _ _ (WRes.ofCode_stepIs _ _ _ _) _

/-- Alice's initial draws. -/
noncomputable abbrev cAlice : QCode (Interface.empty (C := QSys)) [] post.alice.QFields
    (Vals (post.alice.Fields n m k ℓ t)) :=
  QCode.sample (BB84.Bits n) fun x => QCode.sample (BB84.Bits n) fun θ => QCode.sample (TestSet m k) fun π =>
    QCode.sample (Seed m ℓ) fun pa => QCode.sample (Seed m t) fun au => QCode.done (x, θ, π, pa, au, false, false, ())

theorem aliceY_init : (aliceY n m k ℓ t).init = codeInit (cAlice n m k ℓ t) (fun _ => 𝟙 _) := by
  simp only [aliceY, codeInit, Category.id_comp]
  rw [post.alice.init_eq]

/-- Alice beside the ports she passes on, on the fused resources. -/
noncomputable abbrev Fa := besideW (Xa n m k ℓ t) (pcXa n m k ℓ t) (aliceY n m k ℓ t)
  (codeInit (fuseDraws (.done (Vals.append _ _ (v2 n m k ℓ t) (none, false, false, false, ()))) (cAlice n m k ℓ t))
    (fusePrep (fun _ => parQ (qQ n) (q2 n m k ℓ t)) (fun _ => 𝟙 _)))

noncomputable def Ha := beside_hom_init (Xa n m k ℓ t) (pcXa n m k ℓ t) (Xa_stepIs n m k ℓ t) (aliceY n m k ℓ t)
  (.done (Vals.append _ _ (v2 n m k ℓ t) (none, false, false, false, ()))) (fun _ => parQ (qQ n) (q2 n m k ℓ t)) rfl
  (cAlice n m k ℓ t) (fun _ => 𝟙 _) (aliceY_init n m k ℓ t)


/-- The ports Alice passes on, hybrid sum read on the core's. -/
noncomputable def nB : Relabel ((IB n m k ℓ t).sum (IE n m k ℓ t)).iface
    (((QMEAS.B n).iface ⊕ᵢ ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface)))
      ⊕ᵢ ER n m k ℓ t) where
  f := id
  hIn j := by rcases j with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl

/-- Alice's fused ports, read on the core's. -/
noncomputable def μa : Relabel ((KEY.A ℓ).sum ((IB n m k ℓ t).sum (IE n m k ℓ t))).iface
    ((KEY.A ℓ).iface ⊕ᵢ (((QMEAS.B n).iface ⊕ᵢ ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ
      ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface))) ⊕ᵢ ER n m k ℓ t)) where
  f := id
  hIn j := by rcases j with _ | (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with _ | (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl

set_option maxHeartbeats 1000000 in
/-- **Alice's layer, fused, simulates the world's.** -/
noncomputable def HLa : Resource.Hom ((Fa n m k ℓ t).res.restrict (μa n m k ℓ t))
    (attach ((post.alice n m k ℓ t).parL _)
      (((RR n m k ℓ t).toRes.restrict ((relayIn n m k ℓ t).sum (Relabel.id (ER n m k ℓ t)))).restrict
        (Relabel.assoc _ _ _))) := by
  refine ((Ha n m k ℓ t).restrict (μa n m k ℓ t)).comp ?_
  refine Resource.Hom.comp ((restrictRestrictIso _ _ _).trans (restrictCongrIso _
    ((Relabel.id (KEY.A ℓ).iface).sum (nB n m k ℓ t)) ?hf _)).toHom ?_
  case hf => intro j; rcases j with _ | (_ | _ | _ | _) | (_ | _ | _ | _) <;> rfl
  rw [aliceY_conv, attach_relabelIn_parL]
  refine Resource.Hom.comp (parLPassIso _ _ _).symm.toHom (Resource.Hom.under _ ?_)
  refine Resource.Hom.comp ?_ (((HR n m k ℓ t).restrict ((relayIn n m k ℓ t).sum (Relabel.id (ER n m k ℓ t)))).restrict
    (Relabel.assoc _ _ _))
  have tL := (((restrictRestrictIso (ρa n m k ℓ t).toRelabel
    ((IA n m k ℓ t).sumRelabel ((IB n m k ℓ t).sum (IE n m k ℓ t))) (F1 n m k ℓ t).res).restrict
    ((sum4Relabel (QMEAS.A n) (AUTH.A (AliceMsg n m k ℓ t)) (AUTHR.A (BobMsg n)) (AUTHR.A Bool)).sum
      (Relabel.id _))).trans (restrictRestrictIso _ _ _)).restrict
      ((Relabel.id _).sum (nB n m k ℓ t)) |>.trans (restrictRestrictIso _ _ _)
  have tR := ((restrictRestrictIso (ρR n m k ℓ t) ((relayIn n m k ℓ t).sum (Relabel.id (ER n m k ℓ t)))
    (F1 n m k ℓ t).res).restrict (Relabel.assoc
      ((QMEAS.A n).iface ⊕ᵢ ((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.A Bool).iface)))
      ((QMEAS.B n).iface ⊕ᵢ ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface)))
      (ER n m k ℓ t))).trans
    (restrictRestrictIso _ _ _)
  exact (tL.trans ((restrictCongrIso _ _ (fun j => by
    rcases j with (_ | _ | _ | _) | ((_ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl) _).trans tR.symm)).toHom

/-! ### Bob beside the ports he passes on -/

/-- Bob, as a hybrid converter on the hybrid sum of his faces. -/
noncomputable def bobY : HConv (IB n m k ℓ t) (KEY.B ℓ) where
  Ts := post.bob.Fields n
  qf := post.bob.QFields
  init := (post.bob.init n).eval
  handle
    | .Start => fun q v => (post.bob.handle_B_Start n m k ℓ t q v).rename (sum4Relabel _ _ _ _)
    | .Get => fun q v => (post.bob.handle_B_Get n m k ℓ t q v).rename (sum4Relabel _ _ _ _)

theorem bobY_conv : (bobY n m k ℓ t).conv = (post.bob n m k ℓ t).relabelIn (sum4Relabel _ _ _ _) := by
  simp only [HConv.conv, Converter.relabelIn, post.bob]
  congr 1
  funext j
  cases j <;> simp only [bobY, answerH_rename, outH_rename]

noncomputable abbrev cBob : QCode (Interface.empty (C := QSys)) [] post.bob.QFields (Vals (post.bob.Fields n)) :=
  QCode.sample (BB84.Bits n) fun θ' => QCode.done (θ', fun _ => false, false, false, ())

theorem bobY_init : (bobY n m k ℓ t).init = codeInit (cBob n) (fun _ => 𝟙 _) := by
  simp only [bobY, codeInit, Category.id_comp]
  rw [post.bob.init_eq]

/-- Alice's fused layer's ports, as Bob's, then Alice's answers and Eve's. -/
noncomputable def ρb : QRelabel ((KEY.A ℓ).sum ((IB n m k ℓ t).sum (IE n m k ℓ t)))
    ((IB n m k ℓ t).sum ((KEY.A ℓ).sum (IE n m k ℓ t))) where
  f
    | .inl b => .inr (.inl b)
    | .inr (.inl a) => .inl a
    | .inr (.inr e) => .inr (.inr e)
  hQ j := by rcases j with _ | _ | _ <;> rfl
  hA j := by rcases j with _ | _ | _ <;> rfl
  hQIn j := by rcases j with _ | _ | _ <;> rfl
  hQOut j := by rcases j with _ | _ | _ <;> rfl

noncomputable abbrev Xb := (Fa n m k ℓ t).relabel (ρb n m k ℓ t)
noncomputable abbrev pcXb := (besidePC (Xa n m k ℓ t) (pcXa n m k ℓ t) (aliceY n m k ℓ t)).relabel (ρb n m k ℓ t)

theorem Xb_stepIs : (Xb n m k ℓ t).StepIs (pcXb n m k ℓ t) :=
  WRes.relabel_stepIs _ _ (WRes.ofCode_stepIs _ _ _ _) _

noncomputable abbrev cFa : QCode (Interface.empty (C := QSys)) [] []
    (Vals ((aliceY n m k ℓ t).Ts ++ (Xa n m k ℓ t).Ts)) :=
  fuseDraws (.done (Vals.append _ _ (v2 n m k ℓ t) (none, false, false, false, ()))) (cAlice n m k ℓ t)
noncomputable abbrev QFa : Vals ((aliceY n m k ℓ t).Ts ++ (Xa n m k ℓ t).Ts) →
    (𝟙_ QSys ⟶ ctx ((aliceY n m k ℓ t).qf ++ᶜ (Xa n m k ℓ t).qf)) :=
  fusePrep (fun _ => parQ (qQ n) (q2 n m k ℓ t)) (fun _ => 𝟙 _)

/-- Bob beside the ports he passes on, on Alice's fused layer. -/
noncomputable abbrev Fb := besideW (Xb n m k ℓ t) (pcXb n m k ℓ t) (bobY n m k ℓ t)
  (codeInit (fuseDraws (cFa n m k ℓ t) (cBob n)) (fusePrep (QFa n m k ℓ t) (fun _ => 𝟙 _)))

noncomputable def Hb := beside_hom_init (Xb n m k ℓ t) (pcXb n m k ℓ t) (Xb_stepIs n m k ℓ t) (bobY n m k ℓ t)
  (cFa n m k ℓ t) (QFa n m k ℓ t) rfl (cBob n) (fun _ => 𝟙 _) (bobY_init n m k ℓ t)


noncomputable abbrev PAc := (QMEAS.A n).iface ⊕ᵢ ((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ
  ((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.A Bool).iface))
noncomputable abbrev PBc := (QMEAS.B n).iface ⊕ᵢ ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ
  ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface))

/-- The ports Bob passes on, hybrid sum read on the core's. -/
noncomputable def nK : Relabel ((KEY.A ℓ).sum (IE n m k ℓ t)).iface ((KEY.A ℓ).iface ⊕ᵢ ER n m k ℓ t) where
  f := id
  hIn j := by rcases j with _ | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with _ | (_ | _ | _ | _) <;> rfl

/-- Bob's fused ports, read on the core's. -/
noncomputable def μb : Relabel ((KEY.B ℓ).sum ((KEY.A ℓ).sum (IE n m k ℓ t))).iface
    ((KEY.B ℓ).iface ⊕ᵢ ((KEY.A ℓ).iface ⊕ᵢ ER n m k ℓ t)) where
  f := id
  hIn j := by rcases j with _ | _ | (_ | _ | _ | _) <;> rfl
  hOut j := by rcases j with _ | _ | (_ | _ | _ | _) <;> rfl

set_option maxHeartbeats 1000000 in
/-- **Bob's layer, fused, simulates the world's.** -/
noncomputable def HLb : Resource.Hom ((Fb n m k ℓ t).res.restrict (μb n m k ℓ t))
    (attach ((post.bob n m k ℓ t).parL _)
      (((attach ((post.alice n m k ℓ t).parL _)
        (((RR n m k ℓ t).toRes.restrict ((relayIn n m k ℓ t).sum (Relabel.id (ER n m k ℓ t)))).restrict
          (Relabel.assoc _ _ _))).restrict (Relabel.assocInv (KEY.A ℓ).iface (PBc n m k ℓ t) (ER n m k ℓ t))).restrict
        (Relabel.midSwap (KEY.A ℓ).iface (PBc n m k ℓ t) (ER n m k ℓ t)))) := by
  refine ((Hb n m k ℓ t).restrict (μb n m k ℓ t)).comp ?_
  refine Resource.Hom.comp ((restrictRestrictIso _ _ _).trans (restrictCongrIso _
    ((Relabel.id (KEY.B ℓ).iface).sum (nK n m k ℓ t)) ?hf _)).toHom ?_
  case hf => intro j; rcases j with _ | _ | (_ | _ | _ | _) <;> rfl
  rw [bobY_conv, attach_relabelIn_parL]
  refine Resource.Hom.comp (parLPassIso _ _ _).symm.toHom (Resource.Hom.under _ ?_)
  refine Resource.Hom.comp ?_ (((HLa n m k ℓ t).restrict (Relabel.assocInv (KEY.A ℓ).iface (PBc n m k ℓ t)
    (ER n m k ℓ t))).restrict (Relabel.midSwap (KEY.A ℓ).iface (PBc n m k ℓ t) (ER n m k ℓ t)))
  have tL := (((restrictRestrictIso (ρb n m k ℓ t).toRelabel
    ((IB n m k ℓ t).sumRelabel ((KEY.A ℓ).sum (IE n m k ℓ t))) (Fa n m k ℓ t).res).restrict
    ((sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool)).sum
      (Relabel.id _))).trans (restrictRestrictIso _ _ _)).restrict
      ((Relabel.id _).sum (nK n m k ℓ t)) |>.trans (restrictRestrictIso _ _ _)
  have tR := ((restrictRestrictIso (μa n m k ℓ t) (Relabel.assocInv (KEY.A ℓ).iface (PBc n m k ℓ t) (ER n m k ℓ t))
    (Fa n m k ℓ t).res).restrict (Relabel.midSwap (KEY.A ℓ).iface (PBc n m k ℓ t) (ER n m k ℓ t))).trans
    (restrictRestrictIso _ _ _)
  exact (tL.trans ((restrictCongrIso _ _ (fun j => by
    rcases j with (_ | _ | _ | _) | (_ | (_ | _ | _ | _)) <;> rfl) _).trans tR.symm)).toHom

set_option maxHeartbeats 1000000 in
/-- **The real world, fused**: Bob's fused layer, its ports read on the world's, simulates the real world. -/
noncomputable def realHom : Resource.Hom
    ((((Fb n m k ℓ t).res.restrict (μb n m k ℓ t)).restrict
      (Relabel.midSwapInv (KEY.A ℓ).iface (KEY.B ℓ).iface (ER n m k ℓ t))).restrict
        ((Relabel.mk (P := (KEY.A ℓ).iface ⊕ᵢ (KEY.B ℓ).iface) (Q := (KEY.H ℓ).iface) id (fun j => by cases j <;> rfl) (fun j => by cases j <;> rfl)).sum
          (Relabel.id (ER n m k ℓ t))))
    ((RR n m k ℓ t).comp ((post n m k ℓ t).parL (ER n m k ℓ t))).toRes := by
  rw [toRes_comp, post_eq]
  refine Resource.Hom.comp ?h ((((compParLIso _ _ _ _).trans (compParLIso _ _ _ _)).trans
    ((Resource.Iso.under _ (Resource.Iso.under _ (relayParLIso _ _ _))).trans
      (relayParLIso _ _ _))).symm.toHom)
  refine Resource.Hom.comp ?h2 (Resource.Iso.restrict ((compParLIso _ _ _ _).trans
    ((parRParLIso _ _ _ _).trans (Resource.Iso.restrict (Resource.Iso.under _
      (Resource.Iso.restrict (parLParLIso _ _ _ _) _)) _))) _).symm.toHom
  exact ((HLb n m k ℓ t).restrict _).restrict _

end ACBB84
