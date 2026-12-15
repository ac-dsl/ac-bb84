/-
# Shared proof helpers for `ac-bb84`

Re-exports general `QSys` routing/fusion/switch helpers from `ACQuantum.Route`, and provides flat
zero-overhead `HSystem` views (`auth1Hsys`, `auth1BAHsys`, `keyAbortHsys`) proved equivalent via
`HSystem.ofClassicalHom` to `ACStd`'s model-generic classical resources (`AUTH1`, `AUTH1_BA`,
`KEY_ABORT`).
-/
import ACBB84.Specs
import ACQuantum.Route

open AcSpec ACLang ACStd ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACBB84.Proofs

export ACQuantum.Route (unitMat qkron single_unit_eq_unitMat single_pair_qkron smul_qkron qkron_smul
  mm_comp_apply mm_id_apply' mm_tensorHom_apply mm_whiskerLeft_apply mm_whiskerRight_apply
  mm_associator_hom_apply mm_associator_inv_apply mm_leftUnitor_hom_apply mm_leftUnitor_inv_apply
  mm_rightUnitor_hom_apply mm_rightUnitor_inv_apply mm_braiding_hom_apply mm_braiding_inv_apply
  mm_discard_comp mm_discard_unit mm_discard_single mm_discard_qkron
  mm_writeP_apply mm_writeQ_none_apply mm_writeQ_some_apply
  hom_ext_unit hom_ext_pair hom_ext_triple hom_ext_triple_l
  unsumIso comp_case_move case_eq_of_factor discard_state_of
  comp_sample_hom sample_const sample_comm eval_draw_eq
  regUnitIso writePUnitIso case_unit
  qMid sumFlatRel parRestrictIso pairFusedHom
  pinX_eq_pinReg hsys_pinX_init hsys_pinX_step writeP_eq_atState trace_blk_mm_writeP
  expectV_mm_writeP expectV_sample expectV_add expectV_sum)

noncomputable section

theorem discard_state (f : 𝟙_ QSys ⟶ Qubits n) :
    f ≫ AC.Affine.discard (Qubits n) = 𝟙 (𝟙_ QSys) :=
  discard_state_of f

/-! ## Lifting classical `ACStd` resources into flat `HSystem`s -/

/-- `QIface.ofCIface (H.sum E)` has the same ports and payloads as `(QIface.ofCIface H).sum (QIface.ofCIface E)`. -/
abbrev qRelabelOfCIfaceSum (H E : CIface QSys) :
    QRelabel (QIface.ofCIface (H.sum E)) ((QIface.ofCIface H).sum (QIface.ofCIface E)) where
  f | .inl h => .inl h
    | .inr e => .inr e
  hQ j := by rcases j with h | e <;> rfl
  hqIn j := by rcases j with h | e <;> rfl
  hA j := by rcases j with h | e <;> rfl
  hqOut j := by rcases j with h | e <;> rfl

/-- `CIface.unsum` iso for classical resources (analogous to `unsumIso`). -/
def cUnsumIso {H E : CIface QSys} (R : AC.Resource (H.sum E).iface) :
    AC.Resource.Iso (R.restrict (CIface.sumRelabel H E)) (CIface.unsum R) where
  e := Iso.refl _
  init := by simp [AC.Resource.restrict, CIface.unsum]
  step j := by
    rcases j with h | e <;>
      simp [AC.Resource.restrict, CIface.unsum, CIface.sumRelabel]

/-- Exact simulation from `(HSystem.ofClassical init h).relabel (qRelabelOfCIfaceSum H E)` to
`CIface.unsum (h.res init)`. -/
def ofClassicalHEHom {H E : CIface QSys} {Ts : List (RegTy QSys)}
    (init : Eff (CIface.empty (C := QSys)) (Vals Ts))
    (h : CIface.Handler (CIface.empty (C := QSys)) (H.sum E) Ts) :
    AC.Resource.Hom
      (((HSystem.ofClassical init h).relabel (qRelabelOfCIfaceSum H E)).res.restrict
        (sumFlatRel (AC.Relabel.id H.iface) (AC.Relabel.id E.iface)))
      (CIface.unsum (h.res init)) :=
  (((HSystem.relabelIso (HSystem.ofClassical init h) (qRelabelOfCIfaceSum H E)).restrict _).trans
    ((AC.restrictRestrictIso _ _ _).trans
      (AC.restrictCongrIso _ (CIface.sumRelabel H E)
        (fun j => by rcases j with h | e <;> rfl) _))).toHom.comp
    (((HSystem.ofClassicalHom init h).restrict _).comp (cUnsumIso (h.res init)).toHom)

/-! ### `ACStd.AUTH1` as a zero-overhead flat `HSystem` -/

abbrev auth1Hsys (M : Type) [CanHold QSys M] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (AUTH1.H (C := QSys) M)).sum (QIface.ofCIface (AUTH1.E (C := QSys) M))) where
  S := Option M × Bool
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .pure (none, false)
  handle
    | .inl (.inl .Send), m, (sent, deliv) => .pure ((), (sent.or (some m), deliv))
    | .inl (.inr .Receive), _, (sent, deliv) => .pure (if deliv then sent else none, (sent, deliv))
    | .inr .Read, _, (sent, deliv) => .pure (sent, (sent, deliv))
    | .inr .Deliver, _, (sent, deliv) => .pure ((), (sent, deliv || sent.isSome))

def auth1HsysToClassical (M : Type) [CanHold QSys M] :
    AC.Resource.Hom (auth1Hsys M).res
      ((HSystem.ofClassical (AUTH1.init (C := QSys) M) (AUTH1.handler (C := QSys) M)).relabel
        (qRelabelOfCIfaceSum (AUTH1.H (C := QSys) M) (AUTH1.E (C := QSys) M))).res :=
  let R₂ := (HSystem.ofClassical (AUTH1.init (C := QSys) M) (AUTH1.handler (C := QSys) M)).relabel
      (qRelabelOfCIfaceSum (AUTH1.H (C := QSys) M) (AUTH1.E (C := QSys) M))
  letI := R₂.canS
  HSystem.hom_of_ports (auth1Hsys M) R₂
    (fun s => writeP (C := QSys) (s.1, s.2, ()) (𝟙_ QSys))
    (by
      simp [auth1Hsys, R₂, HSystem.initM, HSystem.relabel, HSystem.ofClassical, AUTH1.init,
        HProg.ofEffEmpty, ← Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨sent, deliv⟩
      rcases j with (a | b) | e
      · cases a
        rw [R₂.step_written (.inl (.inl .Send)) q (sent, deliv, ())]
        dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases b
        rw [R₂.step_written (.inl (.inr .Receive)) q (sent, deliv, ())]
        dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases e
        · rw [R₂.step_written (.inr .Read) q (sent, deliv, ())]
          dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .Deliver) q (sent, deliv, ())]
          dsimp only [auth1Hsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq])

def auth1HsysHom (M : Type) [CanHold QSys M] :
    AC.Resource.Hom
      ((auth1Hsys M).res.restrict
        (sumFlatRel (AC.Relabel.id (AUTH1.H (C := QSys) M).iface)
          (AC.Relabel.id (AUTH1.E (C := QSys) M).iface)))
      (AUTH1 (C := QSys) M).toRes := by
  rw [AUTH1.eq_def, AUTH1.res.eq_def]
  exact ((auth1HsysToClassical M).restrict _).comp
    (ofClassicalHEHom (AUTH1.init (C := QSys) M) (AUTH1.handler (C := QSys) M))

/-! ### `ACStd.AUTH1_BA` as a zero-overhead flat `HSystem` -/

abbrev auth1BAHsys (M : Type) [CanHold QSys M] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (AUTH1_BA.H (C := QSys) M)).sum (QIface.ofCIface (AUTH1_BA.E (C := QSys) M))) where
  S := Option M × Bool
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .pure (none, false)
  handle
    | .inl (.inl .Receive), _, (sent, deliv) => .pure (if deliv then sent else none, (sent, deliv))
    | .inl (.inr .Send), m, (sent, deliv) => .pure ((), (sent.or (some m), deliv))
    | .inr .Read, _, (sent, deliv) => .pure (sent, (sent, deliv))
    | .inr .Deliver, _, (sent, deliv) => .pure ((), (sent, deliv || sent.isSome))

def auth1BAHsysToClassical (M : Type) [CanHold QSys M] :
    AC.Resource.Hom (auth1BAHsys M).res
      ((HSystem.ofClassical (AUTH1_BA.init (C := QSys) M) (AUTH1_BA.handler (C := QSys) M)).relabel
        (qRelabelOfCIfaceSum (AUTH1_BA.H (C := QSys) M) (AUTH1_BA.E (C := QSys) M))).res :=
  let R₂ := (HSystem.ofClassical (AUTH1_BA.init (C := QSys) M) (AUTH1_BA.handler (C := QSys) M)).relabel
      (qRelabelOfCIfaceSum (AUTH1_BA.H (C := QSys) M) (AUTH1_BA.E (C := QSys) M))
  letI := R₂.canS
  HSystem.hom_of_ports (auth1BAHsys M) R₂
    (fun s => writeP (C := QSys) (s.1, s.2, ()) (𝟙_ QSys))
    (by
      simp [auth1BAHsys, R₂, HSystem.initM, HSystem.relabel, HSystem.ofClassical, AUTH1_BA.init,
        HProg.ofEffEmpty, ← Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨sent, deliv⟩
      rcases j with (a | b) | e
      · cases a
        rw [R₂.step_written (.inl (.inl .Receive)) q (sent, deliv, ())]
        dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases b
        rw [R₂.step_written (.inl (.inr .Send)) q (sent, deliv, ())]
        dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
        simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
          HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases e
        · rw [R₂.step_written (.inr .Read) q (sent, deliv, ())]
          dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .Deliver) q (sent, deliv, ())]
          dsimp only [auth1BAHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [AUTH1_BA.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq])

def auth1BAHsysHom (M : Type) [CanHold QSys M] :
    AC.Resource.Hom
      ((auth1BAHsys M).res.restrict
        (sumFlatRel (AC.Relabel.id (AUTH1_BA.H (C := QSys) M).iface)
          (AC.Relabel.id (AUTH1_BA.E (C := QSys) M).iface)))
      (AUTH1_BA (C := QSys) M).toRes := by
  rw [AUTH1_BA.eq_def, AUTH1_BA.res.eq_def]
  exact ((auth1BAHsysToClassical M).restrict _).comp
    (ofClassicalHEHom (AUTH1_BA.init (C := QSys) M) (AUTH1_BA.handler (C := QSys) M))

/-! ### `ACStd.KEY_ABORT` as a zero-overhead flat `HSystem` -/

abbrev keyAbortHsys (K : Type) [Fintype K] [Nonempty K] [CanHold QSys K] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (KEY_ABORT.H (C := QSys) K)).sum (QIface.ofCIface (KEY_ABORT.E (C := QSys) K))) where
  S := K × KeyFlags
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .draw K inferInstance inferInstance inferInstance fun k => .pure (k, {})
  handle
    | .inl (.inl .Start), _, (k, f) => .pure ((), (k, f.startA))
    | .inl (.inl .Get), _, (k, f) =>
      let r := f.getA
      .pure (if r.1 then some k else none, (k, r.2))
    | .inl (.inr .Start), _, (k, f) => .pure ((), (k, f.startB))
    | .inl (.inr .Get), _, (k, f) =>
      let r := f.getB
      .pure (if r.1 then some k else none, (k, r.2))
    | .inr .Look, _, (k, f) =>
      let r := f.look
      .pure (r.1, (k, r.2))
    | .inr .ToAlice, ok, (k, f) => .pure ((), (k, f.toAlice ok))
    | .inr .ToBob, ok, (k, f) => .pure ((), (k, f.toBob ok))

def keyAbortHsysToClassical (K : Type) [Fintype K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom (keyAbortHsys K).res
      ((HSystem.ofClassical (KEY_ABORT.init (C := QSys) K) (KEY_ABORT.handler (C := QSys) K)).relabel
        (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) K) (KEY_ABORT.E (C := QSys) K))).res :=
  let R₂ := (HSystem.ofClassical (KEY_ABORT.init (C := QSys) K) (KEY_ABORT.handler (C := QSys) K)).relabel
      (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) K) (KEY_ABORT.E (C := QSys) K))
  letI := R₂.canS
  HSystem.hom_of_ports (keyAbortHsys K) R₂
    (fun s => writeP (C := QSys) (s.1, s.2, ()) (𝟙_ QSys))
    (by
      simp [keyAbortHsys, R₂, HSystem.initM, HSystem.relabel, HSystem.ofClassical, KEY_ABORT.init,
        Eff.uniform, Bind.bind, Eff.bind, HProg.ofEffEmpty, ← Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨k, f⟩
      rcases j with (a | b) | e
      · cases a
        · rw [R₂.step_written (.inl (.inl .Start)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inl .Get)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases b
        · rw [R₂.step_written (.inl (.inr .Start)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inr .Get)) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
      · cases e
        · rw [R₂.step_written (.inr .Look) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .ToAlice) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq]
        · rw [R₂.step_written (.inr .ToBob) q (k, f, ())]
          dsimp only [keyAbortHsys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [KEY_ABORT.handler.eq_def, HProg.ofEffEmpty, HProg.bind,
            HProg.eval_map, HProg.eval_pure, eqToHom_refl, ← Eff.pure_eq])

def keyAbortHsysHom (K : Type) [Fintype K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom
      ((keyAbortHsys K).res.restrict
        (sumFlatRel (AC.Relabel.id (KEY_ABORT.H (C := QSys) K).iface)
          (AC.Relabel.id (KEY_ABORT.E (C := QSys) K).iface)))
      (KEY_ABORT (C := QSys) K).toRes := by
  rw [KEY_ABORT.eq_def, KEY_ABORT.res.eq_def]
  exact ((keyAbortHsysToClassical K).restrict _).comp
    (ofClassicalHEHom (KEY_ABORT.init (C := QSys) K) (KEY_ABORT.handler (C := QSys) K))

end

end ACBB84.Proofs
