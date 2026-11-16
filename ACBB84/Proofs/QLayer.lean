/-
# The quantum layer of BB84 is secure (`qlayer_secure`)

The real world (Alice and Bob on the insecure channel `QCHAN`) simulates the ideal one (`QMEAS`, Eve's attacks
through `sim`). The simulation is assembled from one leaf per party (`ACHelpers.Core.Leaves`): Alice's and Bob's by
`hom_attach_of_ports`, Eve's by `attach_hom_of_ports` (ac-helpers `Target.Leaf`, `Target.LeafE`), each closed port by
port on the substituted code (`QCode.interp`) with the positional laws of `Target.QNorm`. Every leaf maps states by
one map `M`: the ideal resource's fields to the channel's (`F`: something was sent if Alice prepared or Eve took),
and its quantum fields to the channel's, the wire prepared in front (`Φ`: Alice's qubits if she prepared and Eve did
not take them, the vacuum otherwise). The two coherence equations between the leaves are then coherence around `M`.

Availability is one converter simulation: the claim's adapter is a relay (one benign question, `Flush`), so `sim`
after the channel's blocker reads the same register as the ideal blocker.
-/
import ACBB84.Specs
import ACHelpers

open AcSpec ACLang ACQuantum ACQuantum.BB84 CategoryTheory MonoidalCategory

namespace ACBB84.QLayer

noncomputable section

/-- the real channel's wire, from what Alice prepared and whether Eve took it -/
def wire (n : ℕ) : Option (Bits n × Bits n) → Bool → (𝟙_ QSys ⟶ Qubits n)
  | some (x, θ), false => prepBB84 x θ
  | _, _ => vacuum n

@[reducible] noncomputable def mH (n : ℕ) : AC.Relabel (QMEAS.H n).iface ((QMEAS.A n).iface ⊕ᵢ (QMEAS.B n).iface) :=
  { f := fun x => match x with | .inl a => .inl a | .inr b => .inr b,
    hIn := fun j => by rcases j with j | j <;> rfl, hOut := fun j => by rcases j with j | j <;> rfl }

variable (n : ℕ)

/-- the real channel's fields, from the ideal resource's -/
abbrev F (v : Vals (QMEAS.Fields n)) : Vals (QCHAN.Fields n) := (v.1.isSome || v.2.1, v.2.1, v.2.2.1, v.2.2.2.1, ⟨⟩)
/-- the real channel's quantum fields, from the ideal resource's: the wire prepared in front -/
abbrev Φ (v : Vals (QMEAS.Fields n)) : ctx (QMEAS.QFields n) ⟶ ctx (QCHAN.QFields n) :=
  intro [] (QMEAS.QFields n) (wire n v.1 v.2.1)

abbrev R₁ := (QMEAS.hres n).restrictL.restrictL
abbrev X := (QCHAN.hres n).restrictL.restrictL
abbrev FA : Vals (QMEAS.Fields n) → Vals qlayer.alice.Fields × Vals (QCHAN.Fields n) := fun v => (⟨⟩, F n v)

/-- A leaf's port, before splitting on the fields' values: the codes substituted and the placements unfolded, once. -/
local syntax "qlayer_unfold" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| qlayer_unfold [$ls,*]) => `(tactic| simp only [$ls,*, QCode.interp, QCode.askI, QCode.writeC, QCode.readC, QCode.reindex, QCode.extend, QCode.toProg, QCode.toProg_bind, QCode.extend_bind,
    AC.eval_precomp, AC.Prog.eval_ret, eqToIso.hom, eqToHom_refl, Category.id_comp, backMap_nil,
    wholeCode, fullCode, QCode.place, readV, ownV, mergeV, sepIso_hom, sepIso_inv, selI,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, toFront_nil,
    Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id, backMap_id,
    pick, leave, whiskerRightIso_hom, whiskerRightIso_inv, toFront_nil_inv, backMap_cons, id_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id])

def leafA : AC.Resource.Hom (R₁ n).res (AC.attach (qlayer.alice n) (X n).res) := by
  refine hom_attach_of_ports (R₁ n) (qlayer.alice.hconv n) (X n) (FA n) (Φ n) ?init ?port
  case init =>
    simp only [R₁, X, HRes.restrictL, QMEAS.hres, QCHAN.hres, qlayer.alice.hconv, HConv.conv,
      HRes.res, leafMap]
    rw [QMEAS.init_eq, QCHAN.init_eq, qlayer.alice.init_eq]
    simp only [QCode.toProg, AC.eval_precomp, AC.Prog.eval_ret, Category.assoc, writeAll_readE, writeAll_readE_assoc]
    simp only [writeAll_nil, Φ, F, wire, intro_cons, intro_whiskerLeft_assoc, join, Iso.symm_inv, appendIso,
      id_tensorHom, id_whiskerRight, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
      Option.isSome_none, Bool.or_false, Iso.symm_hom]
    monoidal
  case port =>
    intro j q u
    cases j
    obtain ⟨⟨x, θ⟩, ⟨⟩⟩ := q
    obtain ⟨p, t, r, m, ⟨⟩⟩ := u
    simp only [R₁, X, Φ, F, HRes.restrictL, QMEAS.hres, QCHAN.hres, qlayer.alice.hconv]
    rw [QMEAS.handle_A_Prepare_eq, qlayer.alice.handle_A_Prepare_eq, QCHAN.handle_A_Send_eq]
    qlayer_unfold [wire, leafFinR_eq]
    rcases p with _ | ⟨x', θ'⟩ <;> cases t <;>
      simp only [Option.isNone_none, Option.isNone_some, Option.isSome_none, Option.isSome_some,
        Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, wire, QCode.interp,
        QCode.askI, QCode.writeC, QCode.readC, QCode.reindex, QCode.extend, QCode.toProg, QCode.toProg_bind, QCode.extend_bind,
        AC.eval_precomp, AC.Prog.eval_ret, eqToIso.hom, eqToHom_refl, Category.id_comp, backMap_nil,
        leafFinR_eq, wholeCode, fullCode, QCode.place, readV, ownV, mergeV, sepIso_hom, sepIso_inv, selI,
        Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, toFront_nil,
        Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id, backMap_nil, backMap_id,
        pick, leave, whiskerRightIso_hom, whiskerRightIso_inv, toFront_nil_inv, backMap_cons, id_whiskerRight,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id] <;>
      rw [askInIso_nil, askOutIso_nil] <;>
      simp only [eqToHom_refl, Category.id_comp, dropAt_cons, intro_whiskerLeft_assoc, intro_dropAt_assoc]

def isoIdeal : AC.Resource.Iso ((AC.Resource.relabel (mH n) (QMEAS n).toRes.restrictL).restrictL) (R₁ n).res where
  e := Iso.refl _
  init := Category.comp_id _
  step j := by
    cases j
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
      eqToHom_refl, id_whiskerRight]
    rfl

abbrev R₁B := (QMEAS.hres n).restrictL.restrictR
abbrev XB := (QCHAN.hres n).restrictL.restrictR
abbrev FB : Vals (QMEAS.Fields n) → Vals qlayer.bob.Fields × Vals (QCHAN.Fields n) := fun v => (⟨⟩, F n v)

def leafB : AC.Resource.Hom (R₁B n).res (AC.attach (qlayer.bob n) (XB n).res) := by
  refine hom_attach_of_ports (R₁B n) (qlayer.bob.hconv n) (XB n) (FB n) (Φ n) ?init ?port
  case init =>
    simp only [R₁B, XB, HRes.restrictL, HRes.restrictR, QMEAS.hres, QCHAN.hres, qlayer.bob.hconv, HConv.conv,
      HRes.res, leafMap]
    rw [QMEAS.init_eq, QCHAN.init_eq, qlayer.bob.init_eq]
    simp only [QCode.toProg, AC.eval_precomp, AC.Prog.eval_ret, Category.assoc, writeAll_readE, writeAll_readE_assoc]
    simp only [writeAll_nil, Φ, F, wire, intro_cons, intro_whiskerLeft_assoc, join, Iso.symm_inv, appendIso,
      id_tensorHom, id_whiskerRight, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
      Option.isSome_none, Bool.or_false, Iso.symm_hom]
    monoidal
  case port =>
    intro j q u
    cases j
    obtain ⟨θ, ⟨⟩⟩ := q
    obtain ⟨p, t, r, m, ⟨⟩⟩ := u
    simp only [R₁B, XB, Φ, F, HRes.restrictL, HRes.restrictR, QMEAS.hres, QCHAN.hres, qlayer.bob.hconv]
    rw [QMEAS.handle_B_Measure_eq, qlayer.bob.handle_B_Measure_eq, QCHAN.handle_B_Receive_eq]
    qlayer_unfold [leafFinR_eq]
    cases r <;> cases m <;>
      simp only [Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_true, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, QCode.interp, QCode.askI, QCode.writeC, QCode.readC, QCode.reindex,
        QCode.extend, QCode.toProg, QCode.toProg_bind, QCode.extend_bind, AC.eval_precomp, AC.Prog.eval_ret, eqToIso.hom, eqToHom_refl,
        Category.id_comp, backMap_nil, leafFinR_eq, wholeCode, fullCode, QCode.place, readV, ownV, mergeV, sepIso_hom, sepIso_inv, selI,
        Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, toFront_nil,
        Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id, backMap_nil, backMap_id,
        pick, leave, whiskerRightIso_hom, whiskerRightIso_inv, toFront_nil_inv, backMap_cons, id_whiskerRight,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id] <;>
      rw [askInIso_nil, askOutIso_nil] <;>
      simp only [eqToHom_refl, Category.id_comp, intro_eval_caseAt, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, QCode.interp, QCode.reindex, QCode.extend, QCode.toProg, QCode.toProg_bind, QCode.extend_bind,
        AC.eval_precomp, AC.Prog.eval_ret, eqToIso.hom]
    all_goals try simp only [intro_toFront_assoc, intro_dropAt_assoc, Category.id_comp]
    -- the channel's handler holds the second quantum field: the extension's frames, then its moves cancelled
    all_goals try simp only [Category.assoc]
    all_goals repeat rw [appendIso_nil_whiskerRight_assoc]
    all_goals try simp only [eqToHom_refl, Category.id_comp]
    all_goals try rw [intro_whiskerLeft_assoc, intro_dropAt_assoc, Iso.inv_hom_id_assoc]
    all_goals try rw [← toFront_swap]
    all_goals try simp only [intro_toFront_behind_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, intro_toFront_behind]
    all_goals try simp only [intro_cons, intro_whiskerLeft_assoc, intro_toFront_behind_assoc, mapAt_nil,
        whisker_exchange_assoc, whiskerLeft_eval_caseAt, AC.eval_precomp, Category.id_comp, AC.Prog.eval_ret,
        MonoidalCategory.whiskerLeft_comp]

abbrev XE := (QMEAS.hres n).restrictR
abbrev R₂E := (QCHAN.hres n).restrictR
abbrev FE : Vals qlayer_secure.sim.Fields → Vals (QMEAS.Fields n) → Vals (QCHAN.Fields n) := fun _ v => F n v
abbrev ΦE : Vals qlayer_secure.sim.Fields → Vals (QMEAS.Fields n) →
    (ctx (qlayer_secure.sim.QFields ++ᶜ QMEAS.QFields n) ⟶ ctx (QCHAN.QFields n)) :=
  fun _ v => Φ n v

theorem XE_handle (t) : (XE n).handle t = match t with
    | .Take => QMEAS.handle_E_Take n | .Put => QMEAS.handle_E_Put n | .Pass => QMEAS.handle_E_Pass n := by
  cases t <;> rfl
theorem R₂E_handle (t) : (R₂E n).handle t = match t with
    | .Take => QCHAN.handle_E_Take n | .Put => QCHAN.handle_E_Put n | .Pass => QCHAN.handle_E_Pass n := by
  cases t <;> rfl
theorem simE_handle (t) : (qlayer_secure.sim.hconv n).handle t = match t with
    | .Take => qlayer_secure.sim.handle_qc_E_Take n | .Put => qlayer_secure.sim.handle_qc_E_Put n
    | .Pass => qlayer_secure.sim.handle_qc_E_Pass n := by
  cases t <;> rfl

/-- The port equations of the quantum layer's leaves: substitute, reindex, then put the preparations last. -/
local syntax "qlayer_port" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| qlayer_port [$ls,*]) => `(tactic| (
  simp only [$ls,*, Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_true, Bool.and_false, Bool.and_true,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, QCode.interp, QCode.askI,
    QCode.writeC, QCode.readC, QCode.reindex, QCode.extend, QCode.toProg, QCode.toProg_bind, QCode.extend_bind, AC.eval_precomp,
    AC.Prog.eval_ret, eqToIso.hom, eqToHom_refl, Category.id_comp, backMap_nil, leafFinE_eq, wire, ΦE, FE, Φ, F,
    wholeCode, fullCode, QCode.place, readV, ownV, mergeV, sepIso_hom, sepIso_inv, selI,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, toFront_nil,
    Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id, backMap_nil, backMap_id,
    pick, leave, whiskerRightIso_hom, whiskerRightIso_inv, toFront_nil_inv, backMap_cons, id_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  try rw [askInIso_nil, askOutIso_nil]
  simp only [eqToHom_refl, Category.id_comp, intro_eval_caseAt, AC.eval_precomp, AC.Prog.eval_ret,
    ← intro_eq_backMap]
  try simp only [intro_toFront_assoc, intro_dropAt_assoc, Category.id_comp]
  try simp only [intro_cons, dropAt_cons, intro_whiskerLeft_assoc, intro_toFront_behind_assoc,
    whiskerLeft_intro_whiskerLeft_assoc, whiskerLeft_dropAt_assoc, whiskerLeft_intro_toFront_assoc,
    whiskerLeft_intro_toFront, mapAt_nil, whisker_exchange_assoc, whiskerLeft_eval_caseAt, AC.eval_precomp,
    Category.id_comp, AC.Prog.eval_ret]
  try simp only [Category.assoc, Iso.inv_hom_id_assoc]))

def leafE : AC.Resource.Hom (AC.attach (qlayer_secure.sim.hconv n).conv (XE n).res) (R₂E n).res := by
  refine attach_hom_of_ports (qlayer_secure.sim.hconv n) (XE n) (R₂E n) rfl rfl (FE n) (ΦE n) ?init ?port
  case init =>
    have hJ : (assocJoin ([] : List QSys) [] (QMEAS.QFields n)).hom = (λ_ _).hom := by
      simp only [assocJoin, join, appendIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
        MonoidalCategory.whiskerLeftIso_hom]
      monoidal
    simp only [XE, R₂E, HRes.restrictR, QMEAS.hres, QCHAN.hres, qlayer_secure.sim.hconv, HConv.conv, HRes.res,
      AC.attach]
    rw [QMEAS.init_eq, QCHAN.init_eq, qlayer_secure.sim.init_eq]
    simp only [QCode.toProg, AC.eval_precomp, AC.Prog.eval_ret, writeAll_nil, Category.comp_id, id_whiskerRight,
      Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [leafMapE, writeAll_readEL]
    simp only [readAll_nil, AC.Prog.eval_ret, ΦE, FE, Φ, F, wire, Option.isSome_none, Bool.or_false, hJ,
      leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, intro_cons, intro_whiskerLeft_assoc]
  case port =>
    intro j q w v
    obtain ⟨p, t, r, m, ⟨⟩⟩ := v
    cases j <;> simp only [XE_handle, R₂E_handle, simE_handle]
    case Pass =>
      rw [qlayer_secure.sim.handle_qc_E_Pass_eq, QCHAN.handle_E_Pass_eq]
      qlayer_unfold [XE_handle, QMEAS.handle_E_Pass_eq, leafFinE_eq]
      rcases p with _ | ⟨x, θ⟩ <;> cases t <;> cases r <;> qlayer_port [XE_handle, QMEAS.handle_E_Pass_eq]
    case Take =>
      rw [qlayer_secure.sim.handle_qc_E_Take_eq, QCHAN.handle_E_Take_eq]
      qlayer_unfold [XE_handle, QMEAS.handle_E_Take_eq, leafFinE_eq]
      rcases p with _ | ⟨x, θ⟩ <;> cases t <;> qlayer_port [XE_handle, QMEAS.handle_E_Take_eq]
    case Put =>
      rw [qlayer_secure.sim.handle_qc_E_Put_eq, QCHAN.handle_E_Put_eq]
      qlayer_unfold [XE_handle, QMEAS.handle_E_Put_eq, leafFinE_eq]
      cases r <;> qlayer_port [XE_handle, QMEAS.handle_E_Put_eq]
      -- Eve's qubit stored in the channel's second field: the wire prepared behind it, moved past, the old one dropped
      rw [← toFront_swap]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, intro_toFront_behind_assoc]
      rw [intro_cons, whiskerLeft_dropAt, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_intro_toFront_assoc]

/-- **The map of states**: the ideal resource's state to the real channel's. Every leaf's map is it. -/
def M : ctx (regs (QMEAS.Fields n) ++ᶜ QMEAS.QFields n) ⟶ ctx (regs (QCHAN.Fields n) ++ᶜ QCHAN.QFields n) :=
  readE (QMEAS.QFields n) (QMEAS.Fields n) fun v => Φ n v ≫ writeAll [] (QCHAN.QFields n) (QCHAN.Fields n) (F n v)

theorem leafA_h : (leafA n).h = M n ≫ (λ_ _).inv := by
  show leafMap _ _ _ _ _ _ = _
  rw [leafMap, M, readE, readE, Category.assoc, readEL_comp]
  congr 2
  funext v
  simp only [FA, writeAll_nil, id_tensorHom, join, appendIso, Iso.symm_inv, Iso.symm_hom, Category.assoc]
  rw [leftUnitor_inv_naturality]

theorem leafB_h : (leafB n).h = M n ≫ (λ_ _).inv := by
  show leafMap _ _ _ _ _ _ = _
  rw [leafMap, M, readE, readE, Category.assoc, readEL_comp]
  congr 2
  funext v
  simp only [FB, writeAll_nil, id_tensorHom, join, appendIso, Iso.symm_inv, Iso.symm_hom, Category.assoc]
  rw [leftUnitor_inv_naturality]

theorem leafE_h : (leafE n).h = (λ_ _).hom ≫ M n := by
  show leafMapE _ _ _ _ _ _ = _
  rw [leafMapE, M, readE, Iso.hom_inv_id_assoc]
  refine congrArg (readEL (L := 𝟙_ QSys) (QMEAS.QFields n) (QMEAS.Fields n)) (funext fun v => ?_)
  have : (assocJoin ([] : List QSys) [] (QMEAS.QFields n)).hom = (λ_ _).hom := by
    simp only [assocJoin, join, appendIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      MonoidalCategory.whiskerLeftIso_hom]
    monoidal
  simp only [readAll_nil, AC.Prog.eval_ret, ΦE, FE]
  exact congrArg (· ≫ _) this

/-- An empty state is the unit, by reduction. -/
theorem unit_ctx : ctx (regs ([] : List (RegTy QSys)) ++ᶜ []) = 𝟙_ QSys := rfl

/-- **Nobody attacking, the quantum layer is the ideal one blocked**: `sim` after the channel's blocker, adapted, is
the ideal resource's blocker. -/
theorem qlayer_available : ((qlayer_secure.sim n).comp
      (AC.Converter.relay { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl })).comp
      ((forward n).comp (qlayer_secure.zeta n)) ≈ forwardM n := by
  rw [qlayer_secure.zeta, qlayer_secure.adapter]
  refine AC.Converter.Hom.equiv
    ⟨(((λ_ _).hom ▷ _) ▷ _) ≫ ((λ_ _).hom ▷ _) ≫ (λ_ _).hom ≫ (λ_ _).hom, ?init, fun R j => ?_⟩
  case init => exact (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
  cases j
  ac_unfold
  simp only [QCode.answerC, forwardM.handle_out_Flush_eq, QCode.out, QCode.toProg, readAll_nil]
  simp only [AC.run, callAt, caseAt, AC.Prog.precomp, AC.attach, AC.Converter.relay, QCode.answerC,
    forward.handle_out_Flush_eq, QCode.out, QCode.toProg, readAll_nil, qlayer_secure.sim, HConv.conv,
    qlayer_secure.sim.hconv, qlayer_secure.sim.handle_qc_E_Pass_eq, QCode.answerH, QCode.outH, AC.Converter.comp,
    AC.subst, Category.assoc, id_eq, AC.Prog.whiskerLeft, AC.Prog.comp, QCode.writeC, QCode.readC,
    QCode.finishH, QCode.finish, AC.Prog.eval_ret]
  dsimp only [forward.Fields, forward.QFields, forwardM.Fields, forwardM.QFields, qlayer_secure.sim.Fields,
    qlayer_secure.sim.QFields]
  simp only [writeAll_nil, Iso.refl_hom, Iso.refl_inv, eqToHom_refl, braiding_tensorUnit_left,
    braiding_tensorUnit_right, join, appendIso, assocJoin, split, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    Iso.trans_inv, whiskerRightIso_hom, MonoidalCategory.whiskerLeftIso_hom, intro_nil, Category.id_comp,
    Category.comp_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, AC.Register.comp_case, AC.Register.case_comp,
    AC.Register.whiskerLeft_case]
  refine case_eq_of_maps _ _ _ _ ((λ_ _).hom ≫ (λ_ _).hom) (_ ◁ ((λ_ _).hom ▷ _ ≫ (λ_ _).hom)) ?hf fun x => ?hg
  case hf => monoidal
  case hg =>
    simp only [MonoidalCategory.tensorHom_def, Category.assoc, Iso.symm_symm_eq, MonoidalCategory.whiskerLeftIso_inv,
      MonoidalCategory.whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_inv, Iso.symm_hom,
      Iso.trans_hom, Iso.trans_inv]
    monoidal

/-- **The quantum layer is secure**: from the insecure quantum channel, Alice preparing and Bob measuring construct
the ideal quantum layer, Eve's attacks simulated by `sim`, with error `0`; nobody attacking, they are available. -/
theorem qlayer_secure_holds : qlayer_secure.statement n := by
  refine AC.Secure.available_of_equiv (AC.secure_of_equiv _ ?_) ?_
  · refine AC.equiv_of_hom (R := _) (R' := _) rfl rfl ?_
    rw [AC.toRes_comp, AC.toRes_comp, qlayer]
    refine AC.Resource.Hom.ofLeaves (C := QSys) ?HL ?HE ?hh
    case HL =>
      refine AC.Resource.Hom.ofWrap _ _ _ (mH n) (fun j => by rcases j with j | j <;> rfl) ?H
      case H =>
        refine AC.Resource.Hom.ofPar _ _ _ ?HA ?HB ?hhP
        case HA =>
          refine (((AC.carryUnitIso _ _ (λ_ (𝟙_ QSys)) _).relabel (mH n)).restrictL.toHom.comp ?leafA).comp
            ((AC.carryUnitIso _ _ (Iso.refl _) _).trans (AC.attachUnitIso _ (Iso.refl _) _)).symm.toHom
          case leafA =>
            refine (AC.Resource.Iso.toHom (isoIdeal n)).comp ((leafA n).comp ?rest)
            refine (AC.Resource.Iso.under (qlayer.alice n) ?iso).toHom.comp
              (AC.attachUnitIso (qlayer.alice n) (Iso.refl (qlayer.alice n).State) _).toHom
            refine ⟨Iso.refl _, Category.comp_id _, fun j => ?_⟩
            cases j
            simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
              eqToHom_refl, id_whiskerRight]
            rfl
        case HB =>
          refine (((AC.carryUnitIso _ _ (λ_ (𝟙_ QSys)) _).relabel (mH n)).restrictR.toHom.comp ?leafB)
          refine (AC.Resource.Iso.toHom ?isoB).comp ((leafB n).comp
            (AC.Resource.Iso.under (qlayer.bob n) ((?isoXB : AC.Resource.Iso _ _).trans
              (AC.carryUnitIso _ _ (Iso.refl _) _).symm)).toHom)
          case isoB =>
            refine ⟨Iso.refl _, Category.comp_id _, fun j => ?_⟩
            cases j
            simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
              eqToHom_refl, id_whiskerRight]
            rfl
          case isoXB =>
            refine ⟨Iso.refl _, Category.comp_id _, fun j => ?_⟩
            cases j
            simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
              eqToHom_refl, id_whiskerRight]
            rfl
        case hhP =>
          simp only [AC.Resource.Hom.comp, AC.Resource.Iso.toHom, AC.Resource.Iso.symm, AC.Resource.Iso.trans,
            AC.Resource.Iso.restrictL, AC.Resource.Iso.restrictR, AC.Resource.Iso.relabel, AC.Resource.Iso.under,
            AC.carryUnitIso, AC.attachUnitIso, AC.parLeftIso, AC.parRightIso, AC.attachCompIso, AC.parRRestrictL,
            AC.parLRestrictL, AC.parRRestrictR, AC.parLRestrictR, AC.restrictRelabelIso, AC.Resource.Iso.restrict,
            Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
            whiskerRightIso_hom, whiskerRightIso_inv, MonoidalCategory.whiskerLeftIso_hom, Category.assoc,
            Category.id_comp, Category.comp_id, leafA_h, leafB_h, isoIdeal, MonoidalCategory.whiskerLeft_id,
            id_whiskerRight]
          rw [← Category.assoc, ← Category.assoc _ (M n)]
          refine congrArg (_ ≫ ·) ?_
          dsimp only [qlayer.alice.Fields, qlayer.alice.QFields, qlayer.bob.Fields, qlayer.bob.QFields, regs, capp,
            ctx_nil, List.map_nil]
          simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
            whiskerRightIso_hom, whiskerRightIso_inv, MonoidalCategory.whiskerLeftIso_hom,
            MonoidalCategory.whiskerLeftIso_inv]
          monoidal
    case HE =>
      refine (AC.attachCompIso _ _ _).toHom.comp ((AC.attachRelayIso _ _).toHom.comp ?restE)
      refine (AC.Resource.Iso.toHom ?isoE1).comp ((AC.Resource.Iso.under (qlayer_secure.sim n)
          (?isoE2 : AC.Resource.Iso (QMEAS n).toRes.restrictR (XE n).res)).toHom.comp
          ((leafE n).comp ((AC.Resource.Iso.toHom ?isoE3).comp
            (AC.carryUnitIso _ _ (ρ_ _ ≪≫ λ_ _ ≪≫ λ_ _) _).symm.toHom)))
      case isoE1 =>
        refine ⟨Iso.refl _, by simp, fun j => ?_⟩
        simp only [AC.Resource.restrict_step, AC.Resource.restrict_State, Iso.refl_hom,
          MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp, eqToHom_refl, id_whiskerRight]
        rfl
      case isoE2 =>
        refine ⟨Iso.refl _, Category.comp_id _, fun j => ?_⟩
        cases j <;> simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
          eqToHom_refl, id_whiskerRight] <;> rfl
      case isoE3 =>
        refine ⟨Iso.refl _, Category.comp_id _, fun j => ?_⟩
        cases j <;> simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
          eqToHom_refl, id_whiskerRight] <;> rfl
    case hh =>
      simp only [AC.Resource.Hom.comp, AC.Resource.Iso.toHom, AC.Resource.Iso.symm, AC.Resource.Iso.trans,
        AC.Resource.Iso.restrictL, AC.Resource.Iso.restrictR, AC.Resource.Iso.relabel, AC.Resource.Iso.under,
        AC.carryUnitIso, AC.attachUnitIso, AC.parLeftIso, AC.parRightIso, AC.attachCompIso, AC.parRRestrictL,
        AC.parLRestrictL, AC.parRRestrictR, AC.parLRestrictR, AC.restrictRelabelIso, AC.Resource.Iso.restrict,
        AC.Resource.Hom.ofWrap, AC.Resource.Hom.ofPar, AC.Resource.Hom.ofRestrict, AC.relayWrapIso,
        AC.Resource.Hom.ofRound, AC.restrictRoundIso, AC.attachRelayIso, AC.Resource.Hom.restrict,
        Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
        whiskerRightIso_hom, whiskerRightIso_inv, MonoidalCategory.whiskerLeftIso_hom, Category.assoc,
        Category.id_comp, Category.comp_id, leafA_h, leafE_h, isoIdeal, MonoidalCategory.whiskerLeft_id,
        id_whiskerRight]
      dsimp only [AC.Resource.restrict_State, qlayer.alice.Fields, qlayer.alice.QFields, qlayer.bob.Fields,
        qlayer.bob.QFields, qlayer_secure.sim.Fields, qlayer_secure.sim.QFields, unit_ctx]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, Iso.refl_symm,
        whiskerRightIso_hom, whiskerRightIso_inv, MonoidalCategory.whiskerLeftIso_hom,
        MonoidalCategory.whiskerLeftIso_inv, Category.assoc, Category.id_comp, Category.comp_id,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight]
      monoidal
  · exact qlayer_available n

end

end ACBB84.QLayer
