/-
# Shared proof helpers for `ac-bb84`

Re-exports general `QSys` routing/fusion/switch helpers from `ACQuantum.Route` and flat `HSystem`
bridges for `ACStd.{AUTH1, AUTH1_BA, KEY_ABORT}` from `ACQKD.StdHsys`.
-/
import ACBB84.Specs
import ACQuantum.Route
import ACQKD.StdHsys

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
  expectV_mm_writeP expectV_sample expectV_add expectV_sum
  qRelabelOfCIfaceSum cUnsumIso ofClassicalHEHom
  convOn_parL_iso convOn_parR_iso resToConv hsys_atState_stepM expectV_case_hsys_le
  expectV_branch_pure)

export ACQKD (auth1Hsys auth1HsysToClassical auth1HsysHom
  auth1BAHsys auth1BAHsysToClassical auth1BAHsysHom
  keyAbortHsys keyAbortHsysToClassical keyAbortHsysHom)

noncomputable section

theorem discard_state (f : 𝟙_ QSys ⟶ Qubits n) :
    f ≫ AC.Affine.discard (Qubits n) = 𝟙 (𝟙_ QSys) :=
  discard_state_of f

end

end ACBB84.Proofs
