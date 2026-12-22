/-
# Stage S3b: Quantum secrecy via one-shot switch + TL17 (`EPRRun .mid ≈[ε_pa + 2·ε_pe] EPRRun .ideal`)

Bridges the adaptive quantum distinguisher on `EPRRun .mid` vs `EPRRun .ideal` to the reusable
single-shot sifted-BB84 secrecy engine in `ACQKD.SiftSecrecy` (`stepMM_measAB_block`,
`half_traceNorm_sifted_emit_le`):

1. **`ACQuantum.QSys.dist_le_of_phase_switch`** on `i₀ = B.Start`, `Switched s := s.measured = true`,
   `Triggered s := s.ready = true ∧ s.measured = false` reduces ANY adaptive distinguisher's
   advantage to a single sub-normalized pre-switch state `τ` supported on `Triggered`.
2. Split `τ = τ_A + τ_B` according to `s.taken = true` (`w_A`) vs `s.taken = false` (`w_B`),
   with `w_A + w_B ≤ 1`:
   * **Case B (`s.taken = false`)**: Alice's bits `x` are fresh and independent of Bob's measurement
     outcome `y`; for any fixed sifted test set, `Pr_x[testBits x p π = testBits y p π] = 2^{-k}`,
     yielding `(1/2)‖Δ(τ_B)‖₁ ≤ w_B · 2^{-k} ≤ w_B · epsPE m k ν`.
   * **Case A (`s.taken = true`)**: delegated directly to `ACQKD.SiftSecrecy.stepMM_measAB_block`
     and `ACQKD.SiftSecrecy.half_traceNorm_sifted_emit_le`, yielding
     `(1/2)‖Δ(τ_A)‖₁ ≤ epsPA m ℓ t ν + 2 · √w_A · epsPE m k ν`.
3. Combine via `2 · √w_A + w_B ≤ 2 · √w_A + (1 - w_A) = 2 - (1 - √w_A)² ≤ 2`.

All quantum information assumptions (`QIFacts`, `SamplingBound`) are explicit theorem parameters;
zero custom Lean axioms are used.
-/
import ACBB84.Proofs.PostEPR
import ACBB84.Proofs.PostCorrect
import ACQKD.SiftSecrecy

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD
  ACBB84.Proofs ACBB84.PostRun ACBB84.PostEPR ACBB84.PostCorrect
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACBB84.PostSecrecy

noncomputable section

local instance instDecEqBits (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

local instance instDecEqTestSet (m k : ℕ) : DecidableEq (TestSet m k) :=
  Subtype.instDecidableEq

private theorem sum_qsys_tensor {A B : QSys} {M : Type*} [AddCommMonoid M]
    (f : (A ⊗ B : QSys).carrier → M) :
    @Finset.sum (A ⊗ B : QSys).carrier M _ (@Finset.univ _ (A ⊗ B).fintype) f =
      @Finset.sum A.carrier M _ (@Finset.univ _ A.fintype) fun a =>
        @Finset.sum B.carrier M _ (@Finset.univ _ B.fintype) fun b => f (a, b) := by
  let _ := A.fintype
  let _ := B.fintype
  have h : (A ⊗ B).fintype = @instFintypeProd A.carrier B.carrier A.fintype B.fintype :=
    Subsingleton.elim _ _
  rw [h]
  exact Fintype.sum_prod_type f

private theorem sum_qsys_id {Q : QSys} {M : Type*} [inst : Fintype Q.carrier] [AddCommMonoid M]
    (f : Q.carrier → M) :
    @Finset.sum Q.carrier M _ (@Finset.univ _ Q.fintype) f = ∑ a : Q.carrier, f a := by
  have h : Q.fintype = inst := Subsingleton.elim _ _
  rw [h]

/-! ## Secrecy error terms (re-exported from `ACQKD.PrivacyAmp`) and elementary inequalities -/

export ACQKD (epsPA epsPE epsPA_nonneg epsPE_nonneg two_pow_neg_le_epsPE)

/-- Combining Case A (`2√w_A`) and Case B (`w_B`) weights when `w_A + w_B ≤ 1`. -/
theorem two_sqrt_add_le_two {a b : ℝ} (ha : 0 ≤ a) (hab : a + b ≤ 1) :
    2 * √a + b ≤ 2 := by
  nlinarith [sq_nonneg (1 - √a), Real.sq_sqrt ha]

/-! ## Explicit matrix evaluation of `EPRRun` on `B.Start` (`i₀`) -/

section EvalBStart

variable (n m k ℓ t : ℕ)

/-- Switching port `B.Start` of `PostI`. -/
abbrev bStartPort : (PostI n m k ℓ t).Port := .inl (.inr .Start)

/-- Init morphism of `EPRRun`, typed directly on `AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)`
so `dist_le_of_phase_switch` infers the canonical `QSys.instRegister` instance cleanly. -/
def eprInit : 𝟙_ QSys ⟶ AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) :=
  (EPRRun .mid n m k ℓ t).initM

/-- Step morphism of `EPRRun mode`, typed directly on `(PostI n m k ℓ t).iface` and
`AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)` so `stepMM` infers `P` and `S` cleanly. -/
def eprStep (mode : EPRMode) : ∀ i,
    (PostI n m k ℓ t).iface.In i ⊗ (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) ⟶
    (PostI n m k ℓ t).iface.Out i ⊗ (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) :=
  (EPRRun mode n m k ℓ t).stepM

private theorem blk_stepMM_epr_eq_zero (mode : EPRMode)
    (P : EPRState n m k ℓ t → Prop) (j : (PostI n m k ℓ t).Port)
    (s s' : EPRState n m k ℓ t) (hs' : ¬ P s')
    (hP : ∀ q : (PostI n m k ℓ t).Q j,
      HProgAll (fun r => P r.2) (eprRunHandle mode n m k ℓ t j q s))
    (A : QSys)
    (M : Matrix ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys)
      ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ) :
    blk (A := A ⊗ (PostI n m k ℓ t).iface.Out j) (Q := Qubits n ⊗ Qubits n) s'
      (stepMM (eprStep n m k ℓ t mode) j A (inject s M)) = 0 := by
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  rw [stepMM_inject_eq (eprStep n m k ℓ t mode) j A s M,
    show eprStep n m k ℓ t mode j = (EPRRun mode n m k ℓ t).stepM j from rfl,
    ← writeP_eq_atState, hsys_atState_stepM (EPRRun mode n m k ℓ t) j s]
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp,
    register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hreassoc :
      ((α_ A (𝟙_ QSys) ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          (A ◁ ((λ_ ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom ≫
            ((EPRRun mode n m k ℓ t).handle j q s).eval fun r =>
              writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))) ≫
        (α_ A ((PostI n m k ℓ t).iface.Out j)
          (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv =
      ((α_ A (𝟙_ QSys) ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom ≫
          (A ◁ (λ_ ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom)) ≫
        (A ◁ (((EPRRun mode n m k ℓ t).handle j q s).eval fun r =>
          writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫
        (α_ A ((PostI n m k ℓ t).iface.Out j)
          (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hreassoc]
  set f_src := (α_ A (𝟙_ QSys) ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom ≫
    (A ◁ (λ_ ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))).hom)
  exact blk_hprog_eval_eq_zero (X := EPRState n m k ℓ t) (Y := (PostI n m k ℓ t).A j)
    (Q_out := Qubits n ⊗ Qubits n) ((PostI n m k ℓ t).qOut j) P s' hs' A
    (eprRunHandle mode n m k ℓ t j q s) f_src (hP q) _

/-- `emitVacMat s' N` is bounded in trace norm by `N.trace.re` when `N` is PSD. -/
theorem traceNorm_emitVacMat_sub_le {E : QSys} (s₁ s₂ : EPRState n m k ℓ t)
    {N : Matrix E E ℂ} (hN : N.PosSemidef) :
    letI := E.fintype
    (SiftSecrecy.emitVacMat n s₁ N - SiftSecrecy.emitVacMat n s₂ N).traceNorm ≤ 2 * N.trace.re := by
  let _ := E.fintype
  let _ := E.decEq
  let f : (s' : EPRState n m k ℓ t) →
      Matrix (((E ⊗ AC.reg QSys Unit) ⊗
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) E ℂ :=
    fun s' p e =>
      if p.1.1 = e ∧ p.2.1 = s' ∧ p.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n) then 1 else 0
  have hconj : ∀ s', SiftSecrecy.emitVacMat n s' N = f s' * N * (f s')ᴴ := fun s' => by
    ext p₁ p₂
    simp only [SiftSecrecy.emitVacMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [f]
    by_cases h1 : p₁.2.1 = s' ∧ p₁.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n)
    · by_cases h2 : p₂.2.1 = s' ∧ p₂.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n)
      · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ite_true]
        rw [Finset.sum_eq_single p₂.1.1 (fun e _ he => by simp [Ne.symm he]) (by simp)]
        rw [Finset.sum_eq_single p₁.1.1 (fun e _ he => by simp [Ne.symm he]) (by simp)]
        simp
      · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
            p₁.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n) ∧
            p₂.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n)) :=
          fun h => h2 ⟨h.2.1, h.2.2.2⟩
        simp only [hnot, ite_false]
        symm
        refine Finset.sum_eq_zero fun e _ => ?_
        have h2' : ¬ (p₂.1.1 = e ∧ p₂.2.1 = s' ∧
            p₂.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n)) :=
          fun h => h2 ⟨h.2.1, h.2.2⟩
        simp [h2']
    · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
          p₁.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n) ∧
          p₂.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n)) :=
        fun h => h1 ⟨h.1, h.2.2.1⟩
      simp only [hnot, ite_false]
      symm
      refine Finset.sum_eq_zero fun e₂ _ => ?_
      have hsum0 : (∑ e₁ : E, (if p₁.1.1 = e₁ ∧ p₁.2.1 = s' ∧
          p₁.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n)
          then (1 : ℂ) else 0) * N e₁ e₂) = 0 :=
        Finset.sum_eq_zero fun e₁ _ => by
          have h1' : ¬ (p₁.1.1 = e₁ ∧ p₁.2.1 = s' ∧
              p₁.2.2 = (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n)) :=
            fun h => h1 ⟨h.2.1, h.2.2⟩
          simp [h1']
      rw [hsum0, zero_mul]
  have hpsd : ∀ s', (SiftSecrecy.emitVacMat n s' N).PosSemidef := fun s' => by
    rw [hconj s']
    exact hN.mul_mul_conjTranspose_same (f s')
  have htr : ∀ s', (SiftSecrecy.emitVacMat n s' N).trace = N.trace := fun s' => by
    simp only [Matrix.trace, Matrix.diag, SiftSecrecy.emitVacMat]
    rw [sum_qsys_tensor]
    simp_rw [sum_qsys_tensor]
    refine Finset.sum_congr rfl fun e _ => ?_
    erw [Finset.sum_eq_single () (fun u _ hu => absurd (Subsingleton.elim u ()) hu) (by simp)]
    rw [sum_qsys_id (Q := AC.reg QSys (EPRState n m k ℓ t))]
    erw [Finset.sum_eq_single s' (fun s₀ _ hs => by
      rw [sum_qsys_id (Q := Qubits n)]
      exact Finset.sum_eq_zero fun _ _ => by
        rw [sum_qsys_id (Q := Qubits n)]
        exact Finset.sum_eq_zero fun _ _ => by simp [hs]) (by simp)]
    rw [sum_qsys_id (Q := Qubits n)]
    erw [Finset.sum_eq_single (SiftSecrecy.zeroBits n) (fun a _ ha => by
      rw [sum_qsys_id (Q := Qubits n)]
      exact Finset.sum_eq_zero fun x _ => by
        have hne : (a, x) ≠ (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n) :=
          fun h => ha (congrArg Prod.fst h)
        simp [hne]) (by simp)]
    rw [sum_qsys_id (Q := Qubits n)]
    erw [Finset.sum_eq_single (SiftSecrecy.zeroBits n) (fun b _ hb => by
      have hne : (SiftSecrecy.zeroBits n, b) ≠ (SiftSecrecy.zeroBits n, SiftSecrecy.zeroBits n) :=
        fun h => hb (congrArg Prod.snd h)
      simp [hne]) (by simp)]
    simp
  rw [sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg,
    traceNorm_of_posSemidef (hpsd s₁), traceNorm_of_posSemidef (hpsd s₂), htr s₁, htr s₂]
  linarith

/-- Evaluating `eprDiscardAMeasBQ θ'` + `eprResetQ n` on a block `M` yields the post-measurement
states on `toABEHerm.traceLeft` (tracing out Alice's qubits). -/
private theorem mm_eval_discardAB {E : QSys}
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) (θ' : Bits n) (g : Bits n → EPRState n m k ℓ t) :
    letI := E.fintype
    letI := E.decEq
    let f0 : (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) ⟶
        𝟙_ QSys ⊗ (AC.reg QSys Unit ⊗ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) :=
      ((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
        (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv
    let f1 := (α_ E ((PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Qubits n ⊗ Qubits n)).hom ≫
      (E ◁ f0) ≫ (α_ E (𝟙_ QSys) _).inv
    let p : HProg (QIface.empty (C := QSys)) (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
        (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) (Unit × EPRState n m k ℓ t) :=
      .meas (Bits n) inferInstance (eprDiscardAMeasBQ θ') fun y =>
      .map (eprResetQ n) <| .pure ((), g y)
    mm (((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) ≫
        (E ◁ (p.eval fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫
        (α_ E ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t))
          (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv)
      (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) () (mm f1 M)) =
    ∑ y : Bits n,
      SiftSecrecy.emitVacMat n (g y)
        (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).mat := by
  let _ := E.fintype
  let _ := E.decEq
  intro f0 f1 p
  have hdisc : eprDiscardAMeasBQ θ' =
      AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
        (eprMeasAQ (SiftSecrecy.zeroBits n)) (fun _ => eprMeasBQ θ') := by
    apply QSys.hom_ext
    change mm _ = mm _
    refine mm_ext fun ⟨⟨⟩, a₁, b₁⟩ ⟨⟨⟩, a₂, b₂⟩ => ?_
    have hsingle : Matrix.single (PUnit.unit, (a₁, b₁)) (PUnit.unit, (a₂, b₂)) (1 : ℂ) =
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
          ((Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
           (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
      ext ⟨⟨⟩, x₁, y₁⟩ ⟨⟨⟩, x₂, y₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.mk.injEq, true_and]
      by_cases ha1 : a₁ = x₁ <;> by_cases ha2 : a₂ = x₂ <;>
        by_cases hb1 : b₁ = y₁ <;> by_cases hb2 : b₂ = y₂ <;> simp [ha1, ha2, hb1, hb2]
    rw [hsingle, eprDiscardAMeasBQ, mm_whiskerLeft, MatrixMap.kron_map_of_kron_state]
    simp only [mm_comp, LinearMap.comp_apply, mm_whiskerRight]
    rw [MatrixMap.kron_map_of_kron_state]
    simp only [MatrixMap.id, LinearMap.id_apply]
    rw [register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, eprMeasAQ,
      eprMeasBQ, mm_comp, LinearMap.comp_apply, mm_whiskerLeft, mm_whiskerRight,
      mm_leftUnitor_hom, mm_leftUnitor_inv, select, MatrixMap.submatrix, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hbm0 : measBB84 (SiftSecrecy.zeroBits n) = 𝟙 (Qubits n) := by
      apply QSys.hom_ext
      change mm (hads (SiftSecrecy.zeroBits n)) = mm (𝟙 (Qubits n))
      refine LinearMap.ext fun X => ?_
      rw [mm_hads, mm_id]
      have h1 : (bu (SiftSecrecy.zeroBits n)).val = (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
        ext u v
        simp only [bu, bm, SiftSecrecy.zeroBits, bmat, Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
        by_cases h : u = v
        · subst h; simp
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr (fun hc => absurd hc hi))
      rw [h1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rfl
    rw [hbm0, mm_id, QSys.kron_id_id]
    have htr : mm (AC.Affine.discard (Qubits n)) (Matrix.single a₁ a₂ (1 : ℂ)) =
        (if a₁ = a₂ then (1 : ℂ) else 0) •
          (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) := by
      ext ⟨⟩ ⟨⟩
      have htp := (AC.Affine.discard (Qubits n) : CPTPMap (Qubits n) (𝟙_ QSys) ℂ).TP
        (Matrix.single a₁ a₂ (1 : ℂ))
      have htr1 : (mm (AC.Affine.discard (Qubits n)) (Matrix.single a₁ a₂ (1 : ℂ))).trace =
          mm (AC.Affine.discard (Qubits n)) (Matrix.single a₁ a₂ (1 : ℂ)) PUnit.unit PUnit.unit := by
        simp [Matrix.trace, Matrix.diag]; rfl
      rw [← htr1, htp]
      by_cases h : a₁ = a₂
      · subst h; simp [Matrix.trace_single_eq_same]
      · simp only [Matrix.trace, Matrix.diag, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
          h, ite_false, zero_mul]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : a₁ = x
          · subst hx; simp [Ne.symm h]
          · simp [hx]
    have hsub_smul : ∀ (c : ℂ) (X : Matrix (𝟙_ QSys ⊗ Qubits n : QSys) (𝟙_ QSys ⊗ Qubits n : QSys) ℂ)
        (f g : (Qubits n : QSys).carrier → (𝟙_ QSys ⊗ Qubits n : QSys).carrier),
        (c • X).submatrix f g = c • X.submatrix f g := fun _ _ _ _ => rfl
    rw [htr, smul_kronecker, hsub_smul, map_smul, map_smul, kronecker_smul]
    have hsub1 :
        ((Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
          (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)).submatrix
            (Equiv.punitProd (Qubits n)).symm (Equiv.punitProd (Qubits n)).symm =
        Matrix.single b₁ b₂ (1 : ℂ) := by
      ext u v; simp [Matrix.kroneckerMap_apply]
    rw [hsub1]
    have hsel_eq : ∀ x : AC.reg QSys (Bits n),
        ((((MatrixMap.id ((Qubits n).carrier × (Qubits n).carrier) ℂ)
            (((Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
              ((Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
               (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))).submatrix
              (Equiv.punitProd ((Qubits n ⊗ Qubits n : QSys).carrier)).symm
              (Equiv.punitProd ((Qubits n ⊗ Qubits n : QSys).carrier)).symm)).submatrix
            (Equiv.punitProd ((AC.reg QSys (Bits n) ⊗ Qubits n : QSys).carrier))
            (Equiv.punitProd ((AC.reg QSys (Bits n) ⊗ Qubits n : QSys).carrier))).submatrix
          (fun p : (𝟙_ QSys).carrier × (Qubits n).carrier => (p.1, (x, p.2)))
          (fun p : (𝟙_ QSys).carrier × (Qubits n).carrier => (p.1, (x, p.2)))) =
        (if a₁ = x ∧ a₂ = x then (1 : ℂ) else 0) •
          ((Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
            (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := fun x => by
      ext ⟨⟨⟩, u⟩ ⟨⟨⟩, v⟩
      simp only [Matrix.submatrix_apply, MatrixMap.id, LinearMap.id_apply,
        Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
        Equiv.punitProd_apply, Equiv.punitProd_symm_apply, true_and]
      split_ifs <;> simp_all
    simp_rw [hsel_eq, map_smul, ← Finset.sum_smul]
    have hrhs_kron : (MatrixMap.kron (MatrixMap.id (𝟙_ QSys) ℂ)
          (mm (ρ_ (AC.reg QSys (Bits n))).inv ∘ₗ mm (measBB84 θ')))
        ((Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
          (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) =
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
          ((mm (ρ_ (AC.reg QSys (Bits n))).inv) ((mm (measBB84 θ')) (Matrix.single b₁ b₂ (1 : ℂ)))) := by
      rw [MatrixMap.kron_map_of_kron_state]
      simp [MatrixMap.id]
    rw [hrhs_kron]
    congr 1
    by_cases ha : a₁ = a₂
    · subst ha
      symm
      erw [Finset.sum_eq_single a₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      simp
    · simp only [ha, ite_false]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : a₁ = x
      · subst h1; simp [Ne.symm ha]
      · simp [h1]
  have hcase_case : ∀ {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {A L₁ R₁ L₂ R₂ D : QSys}
      (f : A ⟶ L₁ ⊗ (AC.reg QSys X ⊗ R₁))
      (g₁ : X → (L₁ ⊗ R₁ ⟶ L₂ ⊗ (AC.reg QSys Y ⊗ R₂)))
      (k : Y → (L₂ ⊗ R₂ ⟶ D)),
      AC.Register.case (AC.Register.case f g₁) k =
        AC.Register.case f (fun x => AC.Register.case (g₁ x) k) := by
    intro X Y _ _ _ _ A L₁ R₁ L₂ R₂ D f g₁ k
    apply QSys.hom_ext; change mm _ = mm _
    refine LinearMap.ext fun M => ?_
    rw [register_case, register_case, register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [register_case]; simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  have hp_eq : p.eval (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)) =
      (HProg.meas (Bits n) inferInstance (SiftSecrecy.eprMeasAQ (SiftSecrecy.zeroBits n)) fun _ =>
       HProg.meas (Bits n) inferInstance (SiftSecrecy.eprMeasBQ θ') fun y =>
       HProg.map (SiftSecrecy.eprResetQ n) <| HProg.pure ((), g y)).eval
        (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)) := by
    simp only [p, HProg.eval_meas, HProg.eval_map, HProg.eval_pure]
    rw [hdisc, hcase_case]; rfl
  rw [hp_eq, SiftSecrecy.mm_eval_measAB (X := EPRState n m k ℓ t) n hM
    (SiftSecrecy.zeroBits n) θ' (fun _ y => g y)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum_emit : ∀ (F : Bits n → Matrix E E ℂ),
      ∑ x : Bits n, SiftSecrecy.emitVacMat n (g y) (F x) =
        SiftSecrecy.emitVacMat n (g y) (∑ x : Bits n, F x) := fun F => by
    ext p₁ p₂
    simp only [Matrix.sum_apply, SiftSecrecy.emitVacMat]
    split_ifs <;> simp
  rw [hsum_emit]
  congr 1
  have hsum_pm : (∑ x : Bits n,
      (postMeas (postMeas (SiftSecrecy.toABEHerm n hM) (bb84Kraus (SiftSecrecy.zeroBits n) x))
        (bb84Kraus θ' y)).mat) =
      (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).mat := by
    rw [← HermitianMat.mat_finset_sum]
    congr 1
    have hlin : ∀ (F : Bits n → HermitianMat (Bits n × E) ℂ) (K : Matrix (Bits n) (Bits n) ℂ),
        ∑ x : Bits n, postMeas (F x) K = postMeas (∑ x : Bits n, F x) K := fun F K => by
      apply HermitianMat.ext
      simp only [postMeas, HermitianMat.mat_finset_sum, HermitianMat.traceLeft_mat,
        HermitianMat.conj_apply_mat, Matrix.sum_mul, Matrix.mul_sum, Matrix.traceLeft]
      ext e e'
      simp only [Matrix.sum_apply, Matrix.of_apply]
      exact Finset.sum_comm
    rw [hlin, sum_postMeas_eq_traceLeft _ _ (bb84Kraus_sum_one (SiftSecrecy.zeroBits n))]
  exact hsum_pm

/-- Helper: pulling `sample` out of `E ◁ _` and `mm` on `bStartPort`. -/
private theorem mm_bStart_draw {E : QSys} {Z : Type} [Fintype Z] [Nonempty Z] [CanHold QSys Z]
    (g : Z → (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶
      (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t) ⊗
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))))
    (N : Matrix ((E ⊗ 𝟙_ QSys) ⊗ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) : QSys)
      ((E ⊗ 𝟙_ QSys) ⊗ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) : QSys) ℂ) :
    mm (((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) ≫
        (E ◁ ACLang.sample Z g) ≫
        (α_ E ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t))
          (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv) N =
      ((Fintype.card Z : ℝ)⁻¹ : ℂ) • ∑ z : Z,
        mm (((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) ≫
            (E ◁ g z) ≫
            (α_ E ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t))
              (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv) N := by
  rw [whiskerLeft_sample_hom, sample_comp_hom, comp_sample_hom, mm_sample, LinearMap.smul_apply,
    LinearMap.sum_apply]
  have hinv : (invCard Z : ℂ) = (((Fintype.card Z : ℝ)⁻¹ : ℝ) : ℂ) := by simp [invCard]
  rw [hinv, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Explicit matrix formula for `stepMM (EPRRun mode) bStartPort E (inject s M)` when
`s.ready = true`, `s.measured = false`, `s.taken = true` (delegated to `ACQKD.SiftSecrecy`). -/
theorem stepMM_epr_taken (mode : EPRMode) {E : QSys} (s : EPRState n m k ℓ t)
    (hready : s.ready = true) (hmeas : s.measured = false) (htaken : s.taken = true)
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) :
    letI := E.fintype
    letI := E.decEq
    stepMM (eprStep n m k ℓ t mode) (bStartPort n m k ℓ t) E (inject s M) =
      (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
        Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
      ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
        ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
          SiftSecrecy.emitVacMat n (finishEPRState mode s x θ π pa au θ' y kIdeal)
            (postMeas (postMeas (SiftSecrecy.toABEHerm n hM) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
  let _ := E.fintype
  let _ := E.decEq
  have hst : (AC.reg QSys Unit ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
      eprStep n m k ℓ t mode (bStartPort n m k ℓ t) =
    AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))
      (((packQIso Unit none).hom ▷ (Qubits n ⊗ Qubits n)) ≫
        (α_ (AC.reg QSys Unit) (𝟙_ QSys) (Qubits n ⊗ Qubits n)).hom ≫ (λ_ _).inv)
      (fun _ => (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).hom ≫
        ((HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
          HProg.draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
          HProg.draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
          HProg.draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
          HProg.draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
          HProg.draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
          HProg.meas (Bits n) inferInstance (SiftSecrecy.eprMeasAQ θ) fun x =>
          HProg.meas (Bits n) inferInstance (SiftSecrecy.eprMeasBQ θ') fun y =>
          HProg.map (SiftSecrecy.eprResetQ n) <|
            HProg.pure ((), finishEPRState mode s x θ π pa au θ' y kIdeal)).eval
          (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))) := by
    have h0 := hsys_atState_stepM (EPRRun mode n m k ℓ t) (bStartPort n m k ℓ t) s
    simp only [EPRRun, eprRunHandle, hready, hmeas, htaken, Bool.not_false,
      Bool.and_self, ↓reduceIte] at h0
    exact h0
  dsimp only [stepMM]
  have hmb := SiftSecrecy.stepMM_measAB_block (X := EPRState n m k ℓ t) (E := E) n m k ℓ t s
    (fun x θ π pa au θ' y kIdeal => finishEPRState mode s x θ π pa au θ' y kIdeal)
    (eprStep n m k ℓ t mode (bStartPort n m k ℓ t)) hst hM
  convert hmb

/-- Explicit matrix formula for `stepMM (EPRRun mode) bStartPort E (inject s M)` when
`s.ready = true`, `s.measured = false`, `s.taken = false`. -/
theorem stepMM_epr_untaken (mode : EPRMode) {E : QSys} (s : EPRState n m k ℓ t)
    (hready : s.ready = true) (hmeas : s.measured = false) (htaken : s.taken = false)
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) :
    letI := E.fintype
    letI := E.decEq
    stepMM (eprStep n m k ℓ t mode) (bStartPort n m k ℓ t) E (inject s M) =
      (((Fintype.card (Bits n) : ℝ) * Fintype.card (Bits n) * Fintype.card (TestSet m k) *
        Fintype.card (Seed m ℓ) * Fintype.card (Seed m t) * Fintype.card (Bits n) *
        Fintype.card (Bits ℓ))⁻¹ : ℂ) •
      ∑ x : Bits n, ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
        ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n,
          SiftSecrecy.emitVacMat n (finishEPRState mode s x θ π pa au θ' y kIdeal)
            (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).mat := by
  let _ := E.fintype
  let _ := E.decEq
  rw [stepMM_inject_eq (eprStep n m k ℓ t mode) (bStartPort n m k ℓ t) E s M,
    show eprStep n m k ℓ t mode (bStartPort n m k ℓ t) = (EPRRun mode n m k ℓ t).stepM (bStartPort n m k ℓ t) from rfl,
    ← writeP_eq_atState, hsys_atState_stepM (EPRRun mode n m k ℓ t) (bStartPort n m k ℓ t) s]
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp,
    register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single () (fun x _ hx => absurd (Subsingleton.elim x ()) hx) (by simp)]
  have hr : (α_ E (𝟙_ QSys) ((PostI n m k ℓ t).qInObj (bStartPort n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).hom ≫
      (E ◁ (λ_ ((PostI n m k ℓ t).qInObj (bStartPort n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).hom) =
      (ρ_ E).hom ▷ ((PostI n m k ℓ t).qInObj (bStartPort n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)) := by monoidal
  have hr' : ((α_ E (𝟙_ QSys) ((PostI n m k ℓ t).qInObj (bStartPort n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).hom ≫
      (E ◁ ((λ_ ((PostI n m k ℓ t).qInObj (bStartPort n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).hom ≫
        (eprRunHandle mode n m k ℓ t (bStartPort n m k ℓ t) () s).eval fun r =>
          writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)))) ≫
      (α_ E (packQ Unit none) (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv =
      ((ρ_ E).hom ▷ ((PostI n m k ℓ t).qInObj (bStartPort n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) ≫
      (E ◁ ((eprRunHandle mode n m k ℓ t (bStartPort n m k ℓ t) () s).eval fun r =>
        writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫
      (α_ E (packQ Unit none) (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, reassoc_of% hr]
  rw [hr']
  dsimp only [EPRRun, eprRunHandle]
  simp only [hready, hmeas, htaken, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    HProg.eval_draw]
  conv_lhs =>
    rw [mm_bStart_draw]
    arg 2; arg 2; ext x; rw [mm_bStart_draw]
    arg 2; arg 2; ext θ; rw [mm_bStart_draw]
    arg 2; arg 2; ext π; rw [mm_bStart_draw]
    arg 2; arg 2; ext pa; rw [mm_bStart_draw]
    arg 2; arg 2; ext au; rw [mm_bStart_draw]
    arg 2; arg 2; ext θ'; rw [mm_bStart_draw]
    arg 2; arg 2; ext kIdeal; rw [mm_eval_discardAB n m k ℓ t hM]
  simp only [← Finset.smul_sum, smul_smul]
  congr 1
  push_cast
  simp only [_root_.mul_inv_rev]
  ring

end EvalBStart

/-! ## Case B (`taken = false`): test-bit collision bound `≤ w_B · 2^{-k}` -/

section CaseB

variable (n m k ℓ t : ℕ)

private theorem traceNorm_sum_le {ι A : Type*} [Fintype A] [DecidableEq A]
    (s : Finset ι) (f : ι → Matrix A A ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [Matrix.traceNorm_add_le (f a) (∑ x ∈ s, f x)]

private theorem traceNorm_smul_ofReal_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    {c : ℝ} (hc : 0 ≤ c) (M : Matrix A A ℂ) :
    ((c : ℂ) • M).traceNorm = c * M.traceNorm := by
  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

theorem half_traceNorm_caseB_block {E : QSys} (s : EPRState n m k ℓ t)
    (hready : s.ready = true) (hmeas : s.measured = false) (htaken : s.taken = false)
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) :
    (1 / 2 : ℝ) *
      (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E (inject s M) -
       stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E (inject s M)).traceNorm ≤
      (2 : ℝ) ^ (-(k : ℤ)) * M.trace.re := by
  let _ := E.fintype
  let _ := E.decEq
  rw [stepMM_epr_untaken n m k ℓ t .mid s hready hmeas htaken hM,
      stepMM_epr_untaken n m k ℓ t .ideal s hready hmeas htaken hM]
  set invAll : ℝ := ((Fintype.card (Bits n) : ℝ) * Fintype.card (Bits n) *
    Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) * Fintype.card (Seed m t) *
    Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹
  have hinv_nn : 0 ≤ invAll := by positivity
  rw [← smul_sub]
  have hcast : (((Fintype.card (Bits n) : ℝ) * Fintype.card (Bits n) *
      Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) * Fintype.card (Seed m t) *
      Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) = (invAll : ℂ) := by
    simp [invAll]
  rw [hcast, traceNorm_smul_ofReal_nonneg hinv_nn]
  simp only [← Finset.sum_sub_distrib]
  have htri : (∑ x : Bits n, ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ,
      ∑ au : Seed m t, ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n,
        (SiftSecrecy.emitVacMat n (finishEPRState .mid s x θ π pa au θ' y kIdeal)
          (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).mat -
         SiftSecrecy.emitVacMat n (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
          (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).mat)).traceNorm ≤
      ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
        ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n, ∑ x : Bits n,
          if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
            2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace
          else 0 := by
    calc _ ≤ ∑ x : Bits n, ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ,
              ∑ au : Seed m t, ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n,
                (SiftSecrecy.emitVacMat n (finishEPRState .mid s x θ π pa au θ' y kIdeal)
                  (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).mat -
                 SiftSecrecy.emitVacMat n (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
                  (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).mat).traceNorm := by
            refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
              (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun θ _ =>
              (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun π _ =>
              (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun pa _ =>
              (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun au _ =>
              (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun θ' _ =>
              (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun kIdeal _ =>
              traceNorm_sum_le _ _)))))))
      _ ≤ ∑ x : Bits n, ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ,
            ∑ au : Seed m t, ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n,
              if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
                2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace
              else 0 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun θ _ =>
              Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun pa _ =>
              Finset.sum_le_sum fun au _ => Finset.sum_le_sum fun θ' _ =>
              Finset.sum_le_sum fun kIdeal _ => Finset.sum_le_sum fun y _ => ?_
            cases hpass : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1
            · have heq : finishEPRState .mid s x θ π pa au θ' y kIdeal =
                  finishEPRState .ideal s x θ π pa au θ' y kIdeal := by
                simp [finishEPRState, hpass]
              simp [heq, Matrix.traceNorm_zero]
            · simp only [↓reduceIte]
              have hpm_nn : 0 ≤ postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y) :=
                postMeas_nonneg (traceLeft_nonneg (SiftSecrecy.toABEHerm_nonneg n hM)) _
              have hpm_psd := HermitianMat.zero_le_iff.mp hpm_nn
              have htr := HermitianMat.trace_eq_re_trace
                (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y))
              rw [htr]
              exact traceNorm_emitVacMat_sub_le n m k ℓ t _ _ hpm_psd
      _ = ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
            ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n, ∑ x : Bits n,
              if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
                2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace
              else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun pa _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun au _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kIdeal _ => ?_
            exact Finset.sum_comm
  have hinner : ∀ (θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t)
      (θ' : Bits n) (y : Bits n),
      (∑ x : Bits n,
        if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
          2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace
        else 0) ≤
      (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
        (2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace) := by
    intro θ π pa au θ' y
    set tr : ℝ := (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace
    have htr_nn : 0 ≤ tr := HermitianMat.trace_nonneg
      (postMeas_nonneg (traceLeft_nonneg (SiftSecrecy.toABEHerm_nonneg n hM)) _)
    cases hs : sift m k θ θ' with
    | none =>
      have h0 : ∀ x : Bits n, (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false :=
        fun x => by simp [aliceMsg, bobFinish, hs]
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      positivity
    | some p =>
      have hinj : Function.Injective (fun j : Fin k => p (testIdx π j)) :=
        (SiftSecrecy.sift_injective hs).comp (π.1.orderEmbOfFin π.2).injective
      have hcard := SiftSecrecy.card_filter_comp_eq (fun j => p (testIdx π j)) hinj (testBits y p π)
      have hcardR : ((Finset.univ.filter fun x : Bits n =>
          testBits x p π = testBits y p π).card : ℝ) =
          (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hcast : ((Finset.univ.filter fun x : Bits n =>
            (fun j => x (p (testIdx π j))) = testBits y p π).card : ℝ) * (2 : ℝ) ^ k =
            (Fintype.card (Bits n) : ℝ) := by exact_mod_cast hcard
        rw [_root_.zpow_neg, zpow_natCast]
        change ((Finset.univ.filter fun x : Bits n =>
            (fun j => x (p (testIdx π j))) = testBits y p π).card : ℝ) = _
        calc _ = ((Finset.univ.filter fun x : Bits n =>
              (fun j => x (p (testIdx π j))) = testBits y p π).card : ℝ) * (2 : ℝ) ^ k *
              ((2 : ℝ) ^ k)⁻¹ := by field_simp
          _ = (Fintype.card (Bits n) : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by rw [hcast]
          _ = ((2 : ℝ) ^ k)⁻¹ * (Fintype.card (Bits n) : ℝ) := by ring
      calc (∑ x : Bits n,
              if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then 2 * tr else 0)
          ≤ ∑ x : Bits n, if testBits x p π = testBits y p π then 2 * tr else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases h1 : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = true
            · have h2 : testBits x p π = testBits y p π := by
                simp only [aliceMsg, bobFinish, hs] at h1
                split_ifs at h1 with hcond
                exact hcond.1.symm
              simp [h1, h2]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
              split_ifs <;> linarith
        _ = ((Finset.univ.filter fun x : Bits n =>
              testBits x p π = testBits y p π).card : ℝ) * (2 * tr) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) * (2 * tr) := by
            rw [hcardR]
  have hsum_y : ∀ θ' : Bits n,
      ∑ y : Bits n, (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace =
        M.trace.re := fun θ' => by
    rw [sum_trace_postMeas _ _ (bb84Kraus_sum_one θ'), HermitianMat.traceLeft_trace,
      SiftSecrecy.toABEHerm_trace n hM]
  have htot : (∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
      ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n, ∑ x : Bits n,
        if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
          2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace
        else 0) ≤
      (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
        (Fintype.card (Bits n) : ℝ) * (Fintype.card (TestSet m k) : ℝ) *
        (Fintype.card (Seed m ℓ) : ℝ) * (Fintype.card (Seed m t) : ℝ) *
        (Fintype.card (Bits n) : ℝ) * (Fintype.card (Bits ℓ) : ℝ) *
        (2 * M.trace.re) := by
    calc _ ≤ ∑ _θ : Bits n, ∑ _π : TestSet m k, ∑ _pa : Seed m ℓ, ∑ _au : Seed m t,
              ∑ θ' : Bits n, ∑ _kIdeal : Bits ℓ, ∑ y : Bits n,
                (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
                  (2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace) :=
            Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun π _ =>
              Finset.sum_le_sum fun pa _ => Finset.sum_le_sum fun au _ =>
              Finset.sum_le_sum fun θ' _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun y _ => hinner θ π pa au θ' y
      _ = _ := by
            have hy : ∀ θ' : Bits n,
                ∑ y : Bits n, (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
                  (2 * (postMeas (SiftSecrecy.toABEHerm n hM).traceLeft (bb84Kraus θ' y)).trace) =
                (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) * (2 * M.trace.re) := fun θ' => by
              simp_rw [← mul_assoc]
              rw [← Finset.mul_sum, hsum_y θ', mul_assoc]
            simp_rw [hy]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  have hpos_cards : (0 : ℝ) < (Fintype.card (Bits n) : ℝ) * Fintype.card (Bits n) *
      Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) * Fintype.card (Seed m t) *
      Fintype.card (Bits n) * Fintype.card (Bits ℓ) := by positivity
  calc (1 / 2 : ℝ) * (invAll * _)
      ≤ (1 / 2 : ℝ) * (invAll *
          ((2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
            (Fintype.card (Bits n) : ℝ) * (Fintype.card (TestSet m k) : ℝ) *
            (Fintype.card (Seed m ℓ) : ℝ) * (Fintype.card (Seed m t) : ℝ) *
            (Fintype.card (Bits n) : ℝ) * (Fintype.card (Bits ℓ) : ℝ) *
            (2 * M.trace.re))) := by
        gcongr
        exact htri.trans htot
    _ = (2 : ℝ) ^ (-(k : ℤ)) * M.trace.re := by
        dsimp only [invAll]
        have hne := hpos_cards.ne'
        field_simp

end CaseB

/-! ## Case A (`taken = true`): delegated directly to `ACQKD.SiftSecrecy.half_traceNorm_sifted_emit_le` -/

section CaseA

variable (n m k ℓ t : ℕ)

/-- Post-switch state update for `EPRState` when `s.taken = true`. -/
def putOutEPR (s : EPRState n m k ℓ t) (msg : AliceMsg n m k ℓ t) (θ' : BobMsg n)
    (pass : Bool) (keyOut : Option (Bits ℓ)) : EPRState n m k ℓ t :=
  { s with
    pubMsg := msg, bobBases := θ', pass := pass, keyOut := keyOut,
    lateX := fun _ => false, lateθ := fun _ => false, measured := true }

/-- **Case A bound**: for any sub-normalized pre-switch state `τ`, the `taken = true` component `τ_A`
satisfies `(1/2)‖Δ(τ_A)‖₁ ≤ epsPA m ℓ t ν + 2 · √w_A · epsPE m k ν`. -/
theorem half_traceNorm_caseA_le
    (hQI : QIFacts) (hSamp : SamplingBound)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    {E : QSys}
    (τ : HermitianMat (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) ℂ)
    (hτ_sub : SubNormalized τ) :
    let SA : Finset (EPRState n m k ℓ t) := Finset.univ.filter fun s =>
      s.ready = true ∧ s.measured = false ∧ s.taken = true
    let τ_A := ∑ s ∈ SA, inject (X := EPRState n m k ℓ t)
      (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
      s (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
        (Q := Qubits n ⊗ Qubits n) s τ.mat)
    let w_A : ℝ := ∑ s ∈ SA, (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
      (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re
    (1 / 2 : ℝ) *
      (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A -
       stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A).traceNorm ≤
      epsPA m ℓ t ν + 2 * √w_A * epsPE m k ν := by
  let _ := E.fintype
  let _ := E.decEq
  intro SA τ_A w_A
  have hτ_psd : τ.mat.PosSemidef := HermitianMat.zero_le_iff.mp hτ_sub.1
  let blkHerm : EPRState n m k ℓ t → HermitianMat (Bits n × (Bits n × E)) ℂ := fun s =>
    SiftSecrecy.toABEHerm n (blk_posSemidef (A := E ⊗ AC.reg QSys Unit) (Q := Qubits n ⊗ Qubits n) s hτ_psd)
  have hnn : ∀ s ∈ SA, 0 ≤ blkHerm s := fun s _ =>
    SiftSecrecy.toABEHerm_nonneg n (blk_posSemidef s hτ_psd)
  have hwA_eq : (∑ s ∈ SA, (blkHerm s).trace) = w_A := by
    refine Finset.sum_congr rfl fun s _ => ?_
    exact SiftSecrecy.toABEHerm_trace n (blk_posSemidef s hτ_psd)
  have hwA_le : (∑ s ∈ SA, (blkHerm s).trace) ≤ 1 := by
    rw [hwA_eq]
    have htr1 : τ.mat.trace.re ≤ 1 := by
      have := hτ_sub.2; rwa [HermitianMat.trace_eq_re_trace] at this
    have hle : w_A ≤ ∑ s : EPRState n m k ℓ t,
        (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
          (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re :=
      Finset.sum_le_univ_sum_of_nonneg fun s => trace_re_nonneg (blk_posSemidef s hτ_psd)
    have htot : (∑ s : EPRState n m k ℓ t,
        (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
          (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re) = τ.mat.trace.re := by
      have hsub : (AC.reg QSys (EPRState n m k ℓ t)).fintype =
          (inferInstance : Fintype (EPRState n m k ℓ t)) := Subsingleton.elim _ _
      have htr_pin : (mm ((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ◁
          pinX (EPRState n m k ℓ t) (Qubits n ⊗ Qubits n)) τ.mat).trace = τ.mat.trace :=
        (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ◁
          pinX (EPRState n m k ℓ t) (Qubits n ⊗ Qubits n)) : CPTPMap _ _ ℂ).TP τ.mat
      rw [← htr_pin, mm_pinX_eq, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr (by rw [hsub]) fun s _ => ?_
      rw [trace_inject]
    linarith
  have hdiff :
      stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A -
      stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A =
      ∑ s ∈ SA,
        (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
          Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
        ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
          ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
            let msg := aliceMsg x θ π pa au θ'
            let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
            (SiftSecrecy.emitVacMat n (putOutEPR n m k ℓ t s msg θ' pass (if pass then aliceKey x θ π pa θ' else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
             SiftSecrecy.emitVacMat n (putOutEPR n m k ℓ t s msg θ' pass (if pass then some kIdeal else none))
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat) := by
    simp only [τ_A, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hmem := (Finset.mem_filter.mp hs).2
    rw [stepMM_epr_taken n m k ℓ t .mid s hmem.1 hmem.2.1 hmem.2.2 (blk_posSemidef s hτ_psd),
        stepMM_epr_taken n m k ℓ t .ideal s hmem.1 hmem.2.1 hmem.2.2 (blk_posSemidef s hτ_psd),
        ← smul_sub]
    congr 1
    simp only [← Finset.sum_sub_distrib, finishEPRState, putOutEPR, hmem.2.2, ↓reduceIte]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun π _ =>
      Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun au _ =>
      Finset.sum_congr rfl fun θ' _ => Finset.sum_congr rfl fun kIdeal _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        cases (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 <;> rfl
  rw [hdiff, ← hwA_eq]
  exact SiftSecrecy.half_traceNorm_sifted_emit_le n m k ℓ t hQI hSamp hν0 hν1 SA blkHerm hnn hwA_le
    (putOutEPR n m k ℓ t)

end CaseA

/-! ## Assembly via `dist_le_of_phase_switch` -/

section Stage3b

variable (n m k ℓ t : ℕ)

/-- Single-shot switch bound on `(PostI n m k ℓ t).iface`. -/
theorem dist_epr_mid_ideal_raw
    (hQI : QIFacts) (hSamp : SamplingBound)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (D : AC.Distinguisher (PostI n m k ℓ t).iface) :
    |((AC.attach D (EPRRun .mid n m k ℓ t).res).obs) -
     ((AC.attach D (EPRRun .ideal n m k ℓ t).res).obs)| ≤
      epsPA m ℓ t ν + 2 * epsPE m k ν := by
  let W₁ := ACQuantum.Route.resToConv (EPRRun .mid n m k ℓ t).res
  let W₂ := ACQuantum.Route.resToConv (EPRRun .ideal n m k ℓ t).res
  have h1 : W₁.toRes = ⟨_, eprInit n m k ℓ t, eprStep n m k ℓ t .mid⟩ := rfl
  have h2 : W₂.toRes = ⟨_, eprInit n m k ℓ t, eprStep n m k ℓ t .ideal⟩ := rfl
  let Switched : EPRState n m k ℓ t → Prop := fun s => s.measured = true
  let Triggered : EPRState n m k ℓ t → Prop := fun s => s.ready = true ∧ s.measured = false
  have hdisj : ∀ s, Triggered s → ¬ Switched s := fun s ht hs => by
    have := ht.2.symm.trans hs; exact Bool.false_ne_true this
  have hpin_init : eprInit n m k ℓ t ≫
      pinX (EPRState n m k ℓ t) (Qubits n ⊗ Qubits n) = eprInit n m k ℓ t :=
    hsys_pinX_init (EPRRun .mid n m k ℓ t)
  have hpin_step₂ : ∀ j, eprStep n m k ℓ t .ideal j ≫
      ((PostI n m k ℓ t).iface.Out j ◁ pinX (EPRState n m k ℓ t) (Qubits n ⊗ Qubits n)) =
      ((PostI n m k ℓ t).iface.In j ◁ pinX (EPRState n m k ℓ t) (Qubits n ⊗ Qubits n)) ≫
      eprStep n m k ℓ t .ideal j :=
    fun j => hsys_pinX_step (EPRRun .ideal n m k ℓ t) j
  have hhandle_eq : ∀ j q s, (j ≠ bStartPort n m k ℓ t ∨ ¬ Triggered s) →
      eprRunHandle .mid n m k ℓ t j q s = eprRunHandle .ideal n m k ℓ t j q s := by
    intro j q s h
    rcases j with (a | b) | (e | e | e | e)
    · cases a <;> rfl
    · cases b
      · dsimp only [eprRunHandle]
        have hnt : ¬ Triggered s := h.resolve_left (fun hc => hc rfl)
        have hcond : (s.ready && !s.measured) = false := by
          cases hr : s.ready <;> cases hm : s.measured <;> simp_all [Triggered]
        simp [hcond]
      · rfl
    · cases e <;> rfl
    · cases e <;> rfl
    · cases e <;> rfl
    · cases e <;> rfl
  have hagree_other : ∀ j s, (j ≠ bStartPort n m k ℓ t ∨ ¬ Triggered s) →
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        eprStep n m k ℓ t .mid j =
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        eprStep n m k ℓ t .ideal j := by
    intro j s h
    change ((PostI n m k ℓ t).iface.In j ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
        (EPRRun .mid n m k ℓ t).stepM j =
      ((PostI n m k ℓ t).iface.In j ◁ writeP s (Qubits n ⊗ Qubits n)) ≫
        (EPRRun .ideal n m k ℓ t).stepM j
    rw [hsys_atState_stepM (EPRRun .mid n m k ℓ t) j s,
        hsys_atState_stepM (EPRRun .ideal n m k ℓ t) j s]
    congr 1; funext q
    change (λ_ _).hom ≫ ((eprRunHandle .mid n m k ℓ t j q s).eval _) =
      (λ_ _).hom ≫ ((eprRunHandle .ideal n m k ℓ t j q s).eval _)
    rw [hhandle_eq j q s h]
  have hagree_sw : ∀ j s, Switched s →
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        eprStep n m k ℓ t .mid j =
      ((PostI n m k ℓ t).iface.In j ◁ atState s (Qubits n ⊗ Qubits n)) ≫
        eprStep n m k ℓ t .ideal j :=
    fun j s hs => hagree_other j s (Or.inr fun ht => hdisj s ht hs)
  have hstay_sw : ∀ j s s' (A : QSys)
      (M : Matrix ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys)
        ((A ⊗ (PostI n m k ℓ t).iface.In j) ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ),
      Switched s → ¬ Switched s' →
      blk (A := A ⊗ (PostI n m k ℓ t).iface.Out j) (Q := Qubits n ⊗ Qubits n) s'
        (stepMM (eprStep n m k ℓ t .ideal) j A (inject s M)) = 0 := by
    intro j s s' A M hs hs'
    refine blk_stepMM_epr_eq_zero n m k ℓ t .ideal Switched j s s' hs' (fun q => ?_) A M
    rcases j with (a | b) | (e | e | e | e)
    · cases a
      · exact hs
      · dsimp only [eprRunHandle]; split_ifs <;> exact hs
    · cases b
      · have hsm : s.measured = true := hs
        dsimp only [eprRunHandle]
        simp only [hsm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hs
      · dsimp only [eprRunHandle]; split_ifs <;> exact hs
    · cases e
      · dsimp only [eprRunHandle]; split_ifs <;> exact hs
      · dsimp only [eprRunHandle]; split_ifs <;> exact hs
      · dsimp only [eprRunHandle]; split_ifs <;> exact hs
    · cases e
      · exact hs
      · exact hs
    · cases e
      · exact hs
      · exact hs
    · cases e
      · exact hs
      · exact hs
  have henter₂ : ∀ s s' (A : QSys)
      (M : Matrix ((A ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗ (Qubits n ⊗ Qubits n) : QSys)
        ((A ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ),
      Triggered s → ¬ Switched s' →
      blk (A := A ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n) s'
        (stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) A (inject s M)) = 0 := by
    intro s s' A M ht hs'
    refine blk_stepMM_epr_eq_zero n m k ℓ t .ideal Switched
      (bStartPort n m k ℓ t) s s' hs' (fun q => ?_) A M
    dsimp only [eprRunHandle]
    simp only [ht.1, ht.2, Bool.not_false, Bool.and_self, ↓reduceIte]
    split_ifs <;> intro _ _ _ _ _ _ _ _ <;> rfl
  have hswitch : ∀ (E : QSys)
      (τ : HermitianMat (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) ℂ),
      SubNormalized τ →
      mm ((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ◁
        pinX (EPRState n m k ℓ t) (Qubits n ⊗ Qubits n)) τ.mat = τ.mat →
      (∀ s, ¬ Triggered s →
        blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
          (Q := Qubits n ⊗ Qubits n) s τ.mat = 0) →
      (1 / 2 : ℝ) *
        (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ.mat -
         stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ.mat).traceNorm ≤
        epsPA m ℓ t ν + 2 * epsPE m k ν := by
    intro E τ hτ_sub hτ_pin hτ_supp
    have hτ_psd : τ.mat.PosSemidef := HermitianMat.zero_le_iff.mp hτ_sub.1
    let SA : Finset (EPRState n m k ℓ t) := Finset.univ.filter fun s =>
      s.ready = true ∧ s.measured = false ∧ s.taken = true
    let SB : Finset (EPRState n m k ℓ t) := Finset.univ.filter fun s =>
      s.ready = true ∧ s.measured = false ∧ s.taken = false
    let τ_A := ∑ s ∈ SA, inject (X := EPRState n m k ℓ t)
      (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
      s (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
        (Q := Qubits n ⊗ Qubits n) s τ.mat)
    let τ_B := ∑ s ∈ SB, inject (X := EPRState n m k ℓ t)
      (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
      s (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
        (Q := Qubits n ⊗ Qubits n) s τ.mat)
    let w_A : ℝ := ∑ s ∈ SA, (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
      (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re
    let w_B : ℝ := ∑ s ∈ SB, (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
      (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re
    have hdisjAB : Disjoint SA SB := Finset.disjoint_left.mpr fun s hA hB => by
      have ha := (Finset.mem_filter.mp hA).2.2.2
      have hb := (Finset.mem_filter.mp hB).2.2.2
      exact Bool.false_ne_true (hb.symm.trans ha)
    have hsplit : τ.mat = τ_A + τ_B := by
      rw [← hτ_pin, mm_pinX_eq]
      have hsubE : (AC.reg QSys (EPRState n m k ℓ t)).fintype =
          (inferInstance : Fintype (EPRState n m k ℓ t)) := Subsingleton.elim _ _
      have hconv : (∑ s : AC.reg QSys (EPRState n m k ℓ t),
          inject (X := EPRState n m k ℓ t)
            (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
            s (blk s τ.mat)) =
          ∑ s : EPRState n m k ℓ t,
            inject (X := EPRState n m k ℓ t)
              (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) (Q := Qubits n ⊗ Qubits n)
              s (blk s τ.mat) :=
        Finset.sum_congr (by rw [hsubE]) fun _ _ => rfl
      rw [hconv, ← Finset.sum_union hdisjAB]
      refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hnot => ?_).symm
      have hnt : ¬ Triggered s := by
        intro ht
        apply hnot
        rw [Finset.mem_union]
        cases htk : s.taken
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2, htk⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2, htk⟩)
      rw [hτ_supp s hnt]
      exact map_zero (injectLM s)
    have hwA_nn : 0 ≤ w_A := Finset.sum_nonneg fun s _ => trace_re_nonneg (blk_posSemidef s hτ_psd)
    have hwB_nn : 0 ≤ w_B := Finset.sum_nonneg fun s _ => trace_re_nonneg (blk_posSemidef s hτ_psd)
    have hwAB_le : w_A + w_B ≤ 1 := by
      have htr1 : τ.mat.trace.re ≤ 1 := by
        have := hτ_sub.2; rwa [HermitianMat.trace_eq_re_trace] at this
      have hsum : w_A + w_B = τ.mat.trace.re := by
        rw [hsplit, Matrix.trace_add, Complex.add_re]
        simp only [τ_A, τ_B, w_A, w_B, Matrix.trace_sum, Complex.re_sum, trace_inject]
      linarith
    have hcaseA := half_traceNorm_caseA_le n m k ℓ t hQI hSamp hν0 hν1 τ hτ_sub
    have hcaseB : (1 / 2 : ℝ) *
        (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_B -
         stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_B).traceNorm ≤
        w_B * epsPE m k ν := by
      have hstepB :
          (1 / 2 : ℝ) *
            (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_B -
             stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_B).traceNorm ≤
          (2 : ℝ) ^ (-(k : ℤ)) * w_B := by
        simp only [τ_B, map_sum, ← Finset.sum_sub_distrib, w_B, Finset.mul_sum]
        have hsum_le := ACQuantum.QSys.traceNorm_sum_le
          (X := (E ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) ⊗
            (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n)))
          SB (fun s =>
            stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E (inject s (blk s τ.mat)) -
            stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E (inject s (blk s τ.mat)))
        refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        have hmem := (Finset.mem_filter.mp hs).2
        exact half_traceNorm_caseB_block n m k ℓ t s hmem.1 hmem.2.1 hmem.2.2
          (blk_posSemidef s hτ_psd)
      calc _ ≤ (2 : ℝ) ^ (-(k : ℤ)) * w_B := hstepB
        _ ≤ epsPE m k ν * w_B := mul_le_mul_of_nonneg_right (two_pow_neg_le_epsPE m k hν0 hν1) hwB_nn
        _ = w_B * epsPE m k ν := mul_comm _ _
    have htri : (1 / 2 : ℝ) *
        (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ.mat -
         stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ.mat).traceNorm ≤
        (1 / 2 : ℝ) * (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A -
          stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A).traceNorm +
        (1 / 2 : ℝ) * (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_B -
          stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_B).traceNorm := by
      rw [hsplit, map_add, map_add]
      have hre : (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A +
          stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_B) -
          (stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A +
          stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_B) =
          (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A -
            stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A) +
          (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_B -
            stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_B) := by abel
      rw [hre]
      linarith [Matrix.traceNorm_add_le
        (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A -
          stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A)
        (stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_B -
          stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_B)]
    have hcomb := two_sqrt_add_le_two hwA_nn hwAB_le
    have hpe_nn := epsPE_nonneg m k ν
    nlinarith
  have hdist := dist_le_of_phase_switch
    (X := EPRState n m k ℓ t) (Q := Qubits n ⊗ Qubits n)
    (P := (PostI n m k ℓ t).iface)
    (init := eprInit n m k ℓ t)
    (step₁ := eprStep n m k ℓ t .mid)
    (step₂ := eprStep n m k ℓ t .ideal)
    (bStartPort n m k ℓ t) Switched Triggered hdisj
    hpin_init hpin_step₂ hagree_sw hstay_sw hagree_other henter₂ hswitch
    (W₁ := W₁) (W₂ := W₂) h1 h2 D
  have hobs1 : AC.obs (W₁.comp D) = (AC.attach D (EPRRun .mid n m k ℓ t).res).obs := by
    rw [AC.obs_comp]; rfl
  have hobs2 : AC.obs (W₂.comp D) = (AC.attach D (EPRRun .ideal n m k ℓ t).res).obs := by
    rw [AC.obs_comp]; rfl
  simpa only [AC.dist, hobs1, hobs2] using hdist

/-- **Stage S3b**: every distinguisher on `PostIface n m k ℓ t` has advantage at most
`epsPA m ℓ t ν + 2 * epsPE m k ν` between `EPRRun .mid` and `EPRRun .ideal`. -/
theorem dist_epr_mid_ideal
    (hQI : QIFacts) (hSamp : SamplingBound)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    |((AC.attach D ((EPRRun .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs) -
     ((AC.attach D ((EPRRun .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs)| ≤
      epsPA m ℓ t ν + 2 * epsPE m k ν := by
  let D' : AC.Distinguisher (PostI n m k ℓ t).iface :=
    (AC.Converter.relay (postRel n m k ℓ t)).comp D
  have hD : ∀ (R : AC.Resource (PostI n m k ℓ t).iface),
      (AC.attach D (R.restrict (postRel n m k ℓ t))).obs = (AC.attach D' R).obs := fun R =>
    ((AC.attachRelayIso (postRel n m k ℓ t) R).symm.under D).obs_eq.trans
      (AC.attachCompIso (AC.Converter.relay (postRel n m k ℓ t)) D R).symm.obs_eq
  rw [hD, hD]
  exact dist_epr_mid_ideal_raw n m k ℓ t hQI hSamp hν0 hν1 D'

end Stage3b

end

end ACBB84.PostSecrecy
