/-
# Stage S2: Correctness (`RUN .real ≈[2^{-t}] RUN .mid`)

Proves that every adaptive quantum distinguisher has advantage at most `2^{-t}` between `RUN .real`
(where Bob outputs `bobFinish`'s own key `hash pa (rawKey y p π)`) and `RUN .mid` (where Bob
outputs Alice's key `aliceKey x θ π pa θ'` whenever `bobFinish` accepts):

1. Defer drawing the authentication seed `au : Seed m t` from `init` to `A.Get` (`RUN_defer`),
   and prove exact `0`-error simulation `RUN_defer mode ⟶ RUN mode` up to `normRun`.
2. Apply `ACQuantum.QSys.dist_le_of_bad_switch` with:
   * `Bad s := s.answered = true ∧ ∃ p, sift m k s.θ s.θ' = some p ∧ rawKey s.y p s.π ≠ rawKey s.x p s.π ∧ hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)`
   * `V s := if s.answered then (if Bad s then 1 else 0) else (2 : ℝ) ^ (-(t : ℤ))`
   and `ACBB84.hash_collisions`.
-/
import ACBB84.Proofs.PostRun
import ACQuantum.Switch

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACBB84.Proofs ACBB84.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACBB84.PostCorrect

noncomputable section

/-! ## Generic `pinX` / `expectV` helpers for `HSystem` -/

theorem pinX_eq_pinReg {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X] (Q : QSys) :
    pinX X Q = pinReg (C := QSys) X Q := by
  unfold pinX pinReg
  refine congrArg (AC.Register.case (L := 𝟙_ QSys) (R := Q) (λ_ (AC.reg QSys X ⊗ Q)).inv) ?_
  funext x
  simp only [writeP]

theorem hsys_pinX_init {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S] :
    letI := R.canS
    R.initM ≫ pinX R.S R.Q = R.initM := by
  let _ := R.canS
  rw [pinX_eq_pinReg, R.initM_pin]

theorem hsys_pinX_step {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S] (j : I.Port) :
    letI := R.canS
    R.stepM j ≫ (I.iface.Out j ◁ pinX R.S R.Q) = (I.iface.In j ◁ pinX R.S R.Q) ≫ R.stepM j := by
  let _ := R.canS
  rw [pinX_eq_pinReg]
  rw [R.pin_step j]
  refine step_written_ext (C := QSys) (I.qIn j) R.Q _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
  · rw [← Category.assoc, R.pin_in_step j]
  · exact R.pin_in_step j
  · rw [← Category.assoc, R.pin_step j]
  · exact R.pin_step j
  · rw [← Category.assoc, R.step_written j q s, HProg.eval_comp]
    congr 1; funext r
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      writeP_pinReg, ← MonoidalCategory.tensorHom_def]

theorem writeP_eq_atState {X : Type} [Finite X] [Nonempty X] [CanHold QSys X] (x : X) (Q : QSys) :
    writeP (C := QSys) x Q = atState x Q := rfl

theorem trace_blk_mm_writeP {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {A B Q Q' : QSys} (f : A ⊗ Q ⟶ B ⊗ Q') (x y : X)
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    blk (A := B) (Q := Q') y (mm (f ≫ (B ◁ writeP x Q')) M) =
      if y = x then mm f M else 0 := by
  rw [mm_comp_apply, writeP_eq_atState, ← inject_eq_mm_atState]
  by_cases h : y = x
  · subst h; simp [blk_inject_self]
  · simp [h, blk_inject_ne h]

theorem expectV_mm_writeP {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    {A B Q Q' : QSys} (V : X → ℝ) (f : A ⊗ Q ⟶ B ⊗ Q') (x : X)
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    expectV V (mm (f ≫ (B ◁ writeP x Q')) M) = V x * M.trace.re := by
  unfold expectV
  have h1 : ∀ y : X,
      V y * (blk (A := B) (Q := Q') y (mm (f ≫ (B ◁ writeP x Q')) M)).trace.re =
        if y = x then V x * (mm f M).trace.re else 0 := fun y => by
    rw [trace_blk_mm_writeP]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, (f : CPTPMap _ _ ℂ).TP M]

theorem expectV_sample {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [CanHold QSys Y]
    {A B Q Q' : QSys} (V : X → ℝ) (g : Y → (A ⊗ Q ⟶ B ⊗ (AC.reg QSys X ⊗ Q')))
    (M : Matrix (A ⊗ Q : QSys) (A ⊗ Q : QSys) ℂ) :
    expectV V (mm (ACLang.sample Y g) M) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, expectV V (mm (g y) M) := by
  unfold expectV
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hinv : (invCard Y : ℂ) = (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [invCard]
  simp only [hinv, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hring : ∀ x : X,
      V x * ((Fintype.card Y : ℝ)⁻¹ * (blk (A := B) (Q := Q') x (mm (g y) M)).trace.re) =
        (Fintype.card Y : ℝ)⁻¹ * (V x * (blk (A := B) (Q := Q') x (mm (g y) M)).trace.re) :=
    fun x => by ring
  simp_rw [hring]

theorem expectV_add {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A Q : QSys}
    (V : X → ℝ) (M₁ M₂ : Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    expectV V (M₁ + M₂) = expectV V M₁ + expectV V M₂ := by
  unfold expectV
  simp only [map_add, Matrix.trace_add, Complex.add_re, mul_add, Finset.sum_add_distrib]

theorem expectV_sum {X ι : Type} [Fintype X] [DecidableEq X] [Nonempty X] {A Q : QSys}
    (V : X → ℝ) (s : Finset ι) (f : ι → Matrix (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) (A ⊗ (AC.reg QSys X ⊗ Q) : QSys) ℂ) :
    expectV V (∑ i ∈ s, f i) = ∑ i ∈ s, expectV V (f i) := by
  unfold expectV
  simp only [map_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Evaluating a closed `HSystem`'s `stepM` at a fixed classical state `s` pushes `writeP s` inside
the input `AC.Register.case`. -/
theorem hsys_atState_stepM {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    (j : I.Port) (s : R.S) :
    letI := R.canS
    (I.iface.In j ◁ writeP s R.Q) ≫ R.stepM j =
      AC.Register.case (L := 𝟙_ QSys) (R := I.qInObj j ⊗ R.Q)
        (((packQIso (I.Q j) (I.qIn j)).hom ▷ R.Q) ≫
          (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) R.Q).hom ≫ (λ_ _).inv)
        (fun q => (λ_ (I.qInObj j ⊗ R.Q)).hom ≫
          (R.handle j q s).eval fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q) := by
  let _ := R.canS
  unfold HSystem.stepM
  rw [AC.Register.comp_case]
  have e1 : (I.iface.In j ◁ writeP s R.Q) ≫
      ((packQIso (I.Q j) (I.qIn j)).hom ▷ (AC.reg QSys R.S ⊗ R.Q)) ≫
      (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) (AC.reg QSys R.S ⊗ R.Q)).hom ≫ (λ_ _).inv =
      (((packQIso (I.Q j) (I.qIn j)).hom ▷ R.Q) ≫
        (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) R.Q).hom ≫ (λ_ _).inv) ≫
      (𝟙 (𝟙_ QSys) ⊗ₘ (AC.reg QSys (I.Q j) ◁ (I.qInObj j ◁ writeP s R.Q))) := by
    simp only [id_tensorHom, Category.assoc]
    rw [whisker_exchange_assoc, ← leftUnitor_inv_naturality, ← associator_naturality_right_assoc]
  rw [e1, AC.Register.case_context]
  congr 1; funext q
  simp only [id_tensorHom]
  rw [AC.Register.comp_case]
  have e2 : (𝟙_ QSys ◁ (I.qInObj j ◁ writeP s R.Q)) ≫ (λ_ _).hom =
      (λ_ (I.qInObj j ⊗ R.Q)).hom ≫
      (I.qInObj j ◁ ((λ_ R.Q).inv ≫ (AC.Register.point s ▷ R.Q))) := by
    rw [leftUnitor_naturality]; rfl
  rw [e2, ← AC.Register.comp_case, AC.Register.case_point]

/-- Supermartingale bound for a single `AC.Register.case` branch sum from a per-query bound. -/
theorem expectV_case_hsys_le {I : QIface QSys} {S : Type} [Finite S] [Nonempty S] {Q : QSys}
    (V : S → ℝ) (j : I.Port) (s : S) (A : QSys)
    (M : Matrix ((A ⊗ I.iface.In j) ⊗ Q : QSys) ((A ⊗ I.iface.In j) ⊗ Q : QSys) ℂ)
    (hM : M.PosSemidef)
    (branch : I.Q j → (I.qInObj j ⊗ Q ⟶ I.iface.Out j ⊗ (AC.reg QSys S ⊗ Q)))
    (hq : ∀ (q : I.Q j)
      (N : Matrix ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ Q) : QSys) ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ Q) : QSys) ℂ),
      N.PosSemidef →
      expectV V (mm (((ρ_ A).hom ▷ (I.qInObj j ⊗ Q)) ≫
          (A ◁ branch q) ≫
          (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv) N) ≤ V s * N.trace.re) :
    letI := I.canQ j
    expectV V (mm ((α_ A (I.iface.In j) Q).hom ≫
        (A ◁ AC.Register.case (L := 𝟙_ QSys) (R := I.qInObj j ⊗ Q)
          (((packQIso (I.Q j) (I.qIn j)).hom ▷ Q) ≫
            (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) Q).hom ≫ (λ_ _).inv)
          (fun q => (λ_ (I.qInObj j ⊗ Q)).hom ≫ branch q)) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv) M) ≤
      V s * M.trace.re := by
  let _ := Fintype.ofFinite S
  let _ := Classical.decEq S
  let _ := I.canQ j
  set f0 : I.iface.In j ⊗ Q ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (I.Q j) ⊗ (I.qInObj j ⊗ Q)) :=
    ((packQIso (I.Q j) (I.qIn j)).hom ▷ Q) ≫
      (α_ (AC.reg QSys (I.Q j)) (I.qInObj j) Q).hom ≫ (λ_ _).inv
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp]
  set f1 : (A ⊗ I.iface.In j) ⊗ Q ⟶ (A ⊗ 𝟙_ QSys) ⊗ (AC.reg QSys (I.Q j) ⊗ (I.qInObj j ⊗ Q)) :=
    (α_ A (I.iface.In j) Q).hom ≫ (A ◁ f0) ≫ (α_ A (𝟙_ QSys) _).inv
  have hcase :
      mm (AC.Register.case (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) f1
        (fun q => ((α_ A (𝟙_ QSys) (I.qInObj j ⊗ Q)).hom ≫
          (A ◁ ((λ_ (I.qInObj j ⊗ Q)).hom ≫ branch q))) ≫
          (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv)) M =
      ∑ q : AC.reg QSys (I.Q j),
        mm (((ρ_ A).hom ▷ (I.qInObj j ⊗ Q)) ≫
          (A ◁ branch q) ≫
          (α_ A (I.iface.Out j) (AC.reg QSys S ⊗ Q)).inv)
          (select (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) q (mm f1 M)) := by
    rw [register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    have hr : (α_ A (𝟙_ QSys) (I.qInObj j ⊗ Q)).hom ≫ (A ◁ (λ_ (I.qInObj j ⊗ Q)).hom) =
        (ρ_ A).hom ▷ (I.qInObj j ⊗ Q) := by monoidal
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hr]
  rw [hcase, expectV_sum]
  let _ := (A ⊗ 𝟙_ QSys : QSys).fintype
  let _ := (I.qInObj j ⊗ Q : QSys).fintype
  calc ∑ q : AC.reg QSys (I.Q j), expectV V _
      ≤ ∑ q : AC.reg QSys (I.Q j),
          V s * (select (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) q (mm f1 M)).trace.re := by
        refine Finset.sum_le_sum fun q _ => hq q _ ((mm_posSemidef f1 hM).submatrix _)
    _ = V s * (∑ q : AC.reg QSys (I.Q j),
          (select (L := A ⊗ 𝟙_ QSys) (R := I.qInObj j ⊗ Q) q (mm f1 M)).trace).re := by
        rw [← Finset.mul_sum, Complex.re_sum]
    _ = V s * (mm f1 M).trace.re := by
        congr 2
        simp only [Matrix.trace, Matrix.diag, select, MatrixMap.submatrix, LinearMap.coe_mk]
        have hL : ∑ q : AC.reg QSys (I.Q j),
              ∑ p : (A ⊗ 𝟙_ QSys : QSys).carrier × (I.qInObj j ⊗ Q : QSys).carrier,
                mm f1 M (p.1, q, p.2) (p.1, q, p.2) =
            ∑ l : (A ⊗ 𝟙_ QSys : QSys), ∑ q : AC.reg QSys (I.Q j), ∑ rq : (I.qInObj j ⊗ Q : QSys),
              mm f1 M (l, q, rq) (l, q, rq) := by
          simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
        have hR : ∑ p : (A ⊗ 𝟙_ QSys : QSys).carrier × ((AC.reg QSys (I.Q j)).carrier × (I.qInObj j ⊗ Q : QSys).carrier),
              mm f1 M p p =
            ∑ l : (A ⊗ 𝟙_ QSys : QSys), ∑ q : AC.reg QSys (I.Q j), ∑ rq : (I.qInObj j ⊗ Q : QSys),
              mm f1 M (l, q, rq) (l, q, rq) := by
          simp_rw [Fintype.sum_prod_type]
        exact hL.trans hR.symm
    _ = V s * M.trace.re := by rw [(f1 : CPTPMap _ _ ℂ).TP M]

/-- Helper: `expectV` of a single pure/map `HProg` output `(a, s')` equals `V s' * N.trace.re`. -/
theorem expectV_branch_pure {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S]
    (V : R.S → ℝ) (j : I.Port) (A : QSys)
    (f : I.qInObj j ⊗ R.Q ⟶ I.qOutObj j ⊗ R.Q) (a : I.A j) (s' : R.S)
    (N : Matrix ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ R.Q) : QSys) ((A ⊗ 𝟙_ QSys) ⊗ (I.qInObj j ⊗ R.Q) : QSys) ℂ) :
    letI := R.canS
    letI := I.canA j
    expectV V (mm (((ρ_ A).hom ▷ (I.qInObj j ⊗ R.Q)) ≫
        (A ◁ (f ≫ (writeQ a (I.qOut j) ⊗ₘ writeP s' R.Q))) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv) N) =
      V s' * N.trace.re := by
  let _ := R.canS
  let _ := I.canA j
  have hfac :
      ((ρ_ A).hom ▷ (I.qInObj j ⊗ R.Q)) ≫
      (A ◁ (f ≫ (writeQ a (I.qOut j) ⊗ₘ writeP s' R.Q))) ≫
      (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv =
      (((ρ_ A).hom ▷ (I.qInObj j ⊗ R.Q)) ≫
        (A ◁ (f ≫ (writeQ a (I.qOut j) ▷ R.Q))) ≫ (α_ A (I.iface.Out j) R.Q).inv) ≫
      ((A ⊗ I.iface.Out j) ◁ writeP s' R.Q) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      associator_inv_naturality_right]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hfac, expectV_mm_writeP]

/-! ## `RUN_defer`: defers drawing `au : Seed m t` to `A.Get` -/

/-- Initial program of `RUN_defer`. -/
def runDeferInit (n m k ℓ t : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n) (RunState n m k ℓ t) :=
  .draw (Bits n) inferInstance inferInstance inferInstance fun x =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
  .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
  .map (vacuum n) <|
  .pure { x, θ, π, pa, au := Classical.ofNonempty, θ', y := fun _ => false, kIdeal,
          aliceSent := false, taken := false, ready := false, measured := false,
          baDelivered := false, answered := false, abDelivered := false,
          judged := false, vbDelivered := false }

/-- Step handler of `RUN_defer`. -/
def runDeferHandle (mode : RunMode) (n m k ℓ t : ℕ) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ Qubits n)
      ((PostI n m k ℓ t).qOutObj j ⊗ Qubits n)
      ((PostI n m k ℓ t).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), _, s =>
      .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then
        if !s.answered then
          .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
          let s' := { s with au, answered := true }
          .pure (s'.aKey mode, s')
        else
          .pure (s.aKey mode, s)
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.ready && !s.measured && !s.answered then
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (vacuum n ▷ Qubits n)) <|
        .meas (Bits n) inferInstance
          ((β_ (Qubits n) (Qubits n)).hom ≫ (measBB84 s.θ' ▷ Qubits n) ≫
            (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv) fun y =>
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv) <|
          .pure ((), { s with y := y, measured := true })
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered && s.answered then
        .pure (s.bKey mode, { s with judged := true })
      else
        .pure (none, s)
  | .inr (.inl .Take), _, s =>
      if s.aliceSent && !s.taken then
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (prepBB84 s.x s.θ ▷ Qubits n)) <|
        .pure (true, { s with taken := true })
      else
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (vacuum n ▷ Qubits n)) <|
        .pure (false, s)
  | .inr (.inl .Put), _, s =>
      if !s.ready then
        .map ((β_ (Qubits n) (Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n)) <|
        .pure ((), { s with ready := true })
      else
        .map (AC.Affine.discard (Qubits n) ▷ Qubits n) <|
        .pure ((), s)
  | .inr (.inl .Pass), _, s =>
      if s.aliceSent && !s.taken && !s.ready then
        .map ((λ_ (Qubits n)).hom ≫ AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ ≫
            (λ_ (Qubits n)).inv) <|
        .pure ((), { s with taken := true, ready := true })
      else
        .pure ((), s)
  | .inr (.inr (.inl .Read)), _, s =>
      .pure (if s.answered then some s.msg else none, s)
  | .inr (.inr (.inl .Deliver)), _, s =>
      .pure ((), { s with abDelivered := s.abDelivered || s.answered })
  | .inr (.inr (.inr (.inl .Read))), _, s =>
      .pure (if s.measured then some s.θ' else none, s)
  | .inr (.inr (.inr (.inl .Deliver))), _, s =>
      .pure ((), { s with baDelivered := s.baDelivered || s.measured })
  | .inr (.inr (.inr (.inr .Read))), _, s =>
      .pure (if s.judged then some s.pass else none, s)
  | .inr (.inr (.inr (.inr .Deliver))), _, s =>
      .pure ((), { s with vbDelivered := s.vbDelivered || s.judged })

/-- `RUN` with `au : Seed m t` deferred from `init` to `A.Get` (when `answered` flips `false → true`),
and with the reachability-equivalent guards `&& !s.answered` on `B.Start` and `&& s.answered` on `B.Get`.
Defined as an `abbrev` with opaque `runDeferInit`/`runDeferHandle` so `.S` and `.Q` reduce cleanly. -/
abbrev RUN_defer (mode : RunMode) (n m k ℓ t : ℕ) : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n
  init := runDeferInit n m k ℓ t
  handle := runDeferHandle mode n m k ℓ t

/-! ## Step 1: Exact simulation `RUN_defer mode ⟶ RUN mode` up to `normRun` -/

section Stage2
variable (n m k ℓ t : ℕ)

/-- State map from `RUN_defer mode` to `RUN mode`: draws `au` uniformly if `¬ s.answered`. -/
def mapDeferH (s : RunState n m k ℓ t) :
    Qubits n ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n :=
  if s.answered then writeP s (Qubits n)
  else ACLang.sample (Seed m t) (fun au => writeP { s with au } (Qubits n))

private theorem qkron_sum_right {A B : QSys} {ι : Type*} (s : Finset ι)
    (M : Matrix A A ℂ) (N : ι → Matrix B B ℂ) :
    qkron M (∑ i ∈ s, N i) = ∑ i ∈ s, qkron M (N i) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem tensorHom_sample_right {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    {A A' B B' : QSys} (f : A ⟶ A') (g : X → (B ⟶ B')) :
    f ⊗ₘ ACLang.sample X g = ACLang.sample X (fun x => f ⊗ₘ g x) := by
  apply QSys.hom_ext
  refine mm_ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
  rw [single_pair_qkron]
  change mm (f ⊗ₘ ACLang.sample X g) (qkron _ _) = mm (ACLang.sample X (fun x => f ⊗ₘ g x)) (qkron _ _)
  rw [mm_tensorHom_apply, mm_sample, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, qkron_smul]
  congr 1
  rw [qkron_sum_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mm_tensorHom_apply]

private theorem whiskerLeft_sample {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    (A : QSys) {B B' : QSys} (g : X → (B ⟶ B')) :
    A ◁ ACLang.sample X g = ACLang.sample X (fun x => A ◁ g x) := by
  simpa only [MonoidalCategory.id_tensorHom] using tensorHom_sample_right (𝟙 A) g

private theorem sample_comp_hom {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    {A B D : QSys} (g : X → (A ⟶ B)) (h : B ⟶ D) :
    ACLang.sample X g ≫ h = ACLang.sample X (fun x => g x ≫ h) := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (ACLang.sample X g ≫ h) (Matrix.single i j 1) =
    mm (ACLang.sample X (fun x => g x ≫ h)) (Matrix.single i j 1)
  simp only [mm_comp_apply, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]

private theorem normRun_defer_idem (s : RunState n m k ℓ t) : normRun (normRun s) = normRun s := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_aliceSent (s : RunState n m k ℓ t) :
    normRun { normRun s with aliceSent := true } = { normRun s with aliceSent := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_answered (s : RunState n m k ℓ t) (au' : Seed m t)
    (h : (normRun s).aliceSent = true ∧ (normRun s).baDelivered = true) :
    normRun { normRun s with au := au', answered := true } = { normRun s with au := au', answered := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_measured (s : RunState n m k ℓ t) (y' : Bits n)
    (h : (normRun s).ready = true) :
    normRun { normRun s with y := y', measured := true } = { normRun s with y := y', measured := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_judged (s : RunState n m k ℓ t)
    (h : (normRun s).measured = true ∧ (normRun s).abDelivered = true) :
    normRun { normRun s with judged := true } = { normRun s with judged := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_taken (s : RunState n m k ℓ t) :
    normRun { normRun s with taken := true } = { normRun s with taken := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_ready (s : RunState n m k ℓ t) :
    normRun { normRun s with ready := true } = { normRun s with ready := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_taken_ready (s : RunState n m k ℓ t) :
    normRun { normRun s with taken := true, ready := true } = { normRun s with taken := true, ready := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_abDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } =
      { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_baDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } =
      { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_vbDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } =
      { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem deferSim_initN (mode : RunMode) :
    (RUN_defer mode n m k ℓ t).init.eval (fun s => writeP (normRun s) (Qubits n)) =
      (RUN_defer mode n m k ℓ t).initM := by
  dsimp only [RUN_defer, runDeferInit, HSystem.initM]
  simp only [HProg.eval, normRun, Bool.and_false]

private theorem deferSim_stepN (mode : RunMode) (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA j
    ((RUN_defer mode n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (normRun r.2) (Qubits n)) =
    ((RUN_defer mode n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (Qubits n)) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA j
  rcases j with (a | b) | (e | e | e | e)
  · cases a
    · simp only [runDeferHandle, HProg.eval, normRun_defer_aliceSent]
    · dsimp only [runDeferHandle]
      split_ifs with h1 h2
      · simp only [HProg.eval, normRun_defer_answered n m k ℓ t s _ (Bool.and_eq_true _ _ |>.mp h1)]
      · simp only [HProg.eval, normRun_defer_idem]
      · simp only [HProg.eval, normRun_defer_idem]
  · cases b
    · dsimp only [runDeferHandle]
      split_ifs with h
      · have hrd : (normRun s).ready = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1
        simp only [HProg.eval, normRun_defer_measured n m k ℓ t s _ hrd]
      · simp only [HProg.eval, normRun_defer_idem]
    · dsimp only [runDeferHandle]
      split_ifs with h
      · have h1 := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1
        simp only [HProg.eval, normRun_defer_judged n m k ℓ t s h1]
      · simp only [HProg.eval, normRun_defer_idem]
  · cases e
    · dsimp only [runDeferHandle]; split_ifs <;> simp only [HProg.eval, normRun_defer_taken, normRun_defer_idem]
    · dsimp only [runDeferHandle]; split_ifs <;> simp only [HProg.eval, normRun_defer_ready, normRun_defer_idem]
    · dsimp only [runDeferHandle]; split_ifs <;> simp only [HProg.eval, normRun_defer_taken_ready, normRun_defer_idem]
  · cases e
    · simp only [runDeferHandle, HProg.eval, normRun_defer_idem]
    · simp only [runDeferHandle, HProg.eval, normRun_defer_abDelivered]
  · cases e
    · simp only [runDeferHandle, HProg.eval, normRun_defer_idem]
    · simp only [runDeferHandle, HProg.eval, normRun_defer_baDelivered]
  · cases e
    · simp only [runDeferHandle, HProg.eval, normRun_defer_idem]
    · simp only [runDeferHandle, HProg.eval, normRun_defer_vbDelivered]

private theorem deferSim_init (mode : RunMode) :
    (RUN_defer mode n m k ℓ t).init.eval (mapDeferH n m k ℓ t) = (RUN mode n m k ℓ t).initM := by
  dsimp only [RUN_defer, runDeferInit, RUN, runInit, HSystem.initM]
  simp only [HProg.eval_map, HProg.eval_pure, eval_draw_eq, mapDeferH, Bool.false_eq_true, ↓reduceIte,
    comp_sample_hom]
  refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
    congrArg (ACLang.sample (Bits n)) (funext fun θ =>
      congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
        congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa => ?_))))
  simp_rw [sample_comm (X := Bits ℓ) (Y := Seed m t)]
  rw [sample_comm (X := Bits n) (Y := Seed m t)]

/-- Exact `0`-error simulation `RUN_defer mode ⟶ RUN mode` up to `normRun`. -/
def deferSimHomOn (mode : RunMode) :
    AC.Resource.HomOn (RUN_defer mode n m k ℓ t).res (RUN mode n m k ℓ t).res := by
  refine HSystem.homOn_of_ports (RUN_defer mode n m k ℓ t) (RUN mode n m k ℓ t)
    normRun (mapDeferH n m k ℓ t) (deferSim_initN n m k ℓ t mode) (deferSim_stepN n m k ℓ t mode)
    (deferSim_init n m k ℓ t mode) ?port
  case port =>
    intro j q (s : RunState n m k ℓ t)
    set sn := normRun s
    have hms_an : sn.answered = true → sn.measured = true := fun h => by
      dsimp only [sn, normRun] at h ⊢
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).2).2
    have hab_an : sn.abDelivered = true → sn.answered = true := fun h => by
      dsimp only [sn, normRun] at h ⊢
      exact ((Bool.and_eq_true _ _).mp h).2
    have hjd_an : sn.judged = true → sn.answered = true := fun h =>
      hab_an (by dsimp only [sn, normRun] at h ⊢; exact ((Bool.and_eq_true _ _).mp h).2)
    have hvb_an : sn.vbDelivered = true → sn.answered = true := fun h =>
      hjd_an (by dsimp only [sn, normRun] at h ⊢; exact ((Bool.and_eq_true _ _).mp h).2)
    by_cases han : sn.answered = true
    · -- When `sn.answered = true`, `mapDeferH sn = writeP sn` and both systems act identically!
      have hms : sn.measured = true := hms_an han
      dsimp only [mapDeferH]
      simp only [han, ↓reduceIte]
      rw [RUN_step_written mode n m k ℓ t j q sn]
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte]
        · dsimp only [runDeferHandle, runHandle]
          simp only [han, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hsn : { sn with answered := true } = sn := by
            generalize sn = sn' at han ⊢; cases sn'; simp_all
          split_ifs <;> simp only [HProg.eval_pure, hsn, han, ↓reduceIte]
      · cases b
        · simp only [runDeferHandle, runHandle, han, hms, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
        · dsimp only [runDeferHandle, runHandle]
          simp only [han, Bool.and_true]
          split_ifs <;> simp only [HProg.eval_pure, han, ↓reduceIte]
      · cases e
        · dsimp only [runDeferHandle, runHandle]
          split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, han, ↓reduceIte]
        · dsimp only [runDeferHandle, runHandle]
          split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, han, ↓reduceIte]
        · dsimp only [runDeferHandle, runHandle]
          split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, han, ↓reduceIte]
      · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte]
      · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte]
      · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte]
    · -- When `sn.answered = false`, `abDelivered = judged = vbDelivered = false`, so `au` is untouched
      -- except at `A.Get` when `aliceSent && baDelivered` (where both sides draw `au` uniformly)!
      have hanF : sn.answered = false := Bool.eq_false_iff.mpr han
      have habF : sn.abDelivered = false := by
        cases h : sn.abDelivered with
        | false => rfl
        | true => exact absurd (hab_an h) han
      have hjdF : sn.judged = false := by
        cases h : sn.judged with
        | false => rfl
        | true => exact absurd (hjd_an h) han
      have hvbF : sn.vbDelivered = false := by
        cases h : sn.vbDelivered with
        | false => rfl
        | true => exact absurd (hvb_an h) han
      dsimp only [mapDeferH]
      simp only [hanF, Bool.false_eq_true, ↓reduceIte]
      rw [tensorHom_sample_right, sample_comp_hom]
      simp_rw [RUN_step_written mode n m k ℓ t j q]
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · simp only [runDeferHandle, runHandle, HProg.eval_pure, hanF, Bool.false_eq_true, ↓reduceIte,
            tensorHom_sample_right]
        · dsimp only [runDeferHandle, runHandle]
          by_cases hG : (sn.aliceSent && sn.baDelivered) = true
          · simp only [hG, hanF, hvbF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              eval_draw_eq, HProg.eval_pure, RunState.aKey]
          · simp only [hG, hanF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, tensorHom_sample_right]
      · cases b
        · dsimp only [runDeferHandle, runHandle]
          simp only [hanF, Bool.not_false, Bool.and_true]
          by_cases hM : (sn.ready && !sn.measured) = true
          · simp only [hM, ↓reduceIte, HProg.eval_meas, HProg.eval_map, HProg.eval_pure,
              Bool.false_eq_true, tensorHom_sample_right, comp_sample_hom]
            -- Commute `sample (Seed m t)` across `AC.Register.case`!
            apply QSys.hom_ext
            refine mm_ext fun i j => ?_
            simp only [mm_comp_apply, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply,
              register_case, mm_case, caseMap, Finset.smul_sum, LinearMap.comp_apply]
            rw [Finset.sum_comm]
          · simp only [hM, ↓reduceIte, HProg.eval_pure, hanF, Bool.false_eq_true, tensorHom_sample_right]
        · simp only [runDeferHandle, runHandle, habF, hanF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_pure, tensorHom_sample_right]
      · cases e
        · dsimp only [runDeferHandle, runHandle]
          split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, hanF, Bool.false_eq_true, ↓reduceIte,
            tensorHom_sample_right, comp_sample_hom]
        · dsimp only [runDeferHandle, runHandle]
          split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, hanF, Bool.false_eq_true, ↓reduceIte,
            tensorHom_sample_right, comp_sample_hom]
        · dsimp only [runDeferHandle, runHandle]
          split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, hanF, Bool.false_eq_true, ↓reduceIte,
            tensorHom_sample_right, comp_sample_hom]
      · cases e
        · simp only [runDeferHandle, runHandle, hanF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure,
            tensorHom_sample_right]
        · simp only [runDeferHandle, runHandle, hanF, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_pure, tensorHom_sample_right]
      · cases e
        · simp only [runDeferHandle, runHandle, hanF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure,
            tensorHom_sample_right]
        · simp only [runDeferHandle, runHandle, hanF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure,
            tensorHom_sample_right]
      · cases e
        · simp only [runDeferHandle, runHandle, hjdF, hanF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure,
            tensorHom_sample_right]
        · simp only [runDeferHandle, runHandle, hjdF, hanF, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_pure, tensorHom_sample_right]

/-! ## Step 2: Bad-event supermartingale bound `RUN_defer .real ≈[2^{-t}] RUN_defer .mid` -/

/-- Authentication hash collision bad event: Alice's message was sent (`answered = true`), sifting
succeeded (`sift = some p`), Alice's and Bob's raw keys differ, yet their `t`-bit authentication
tags collide. -/
def Bad (s : RunState n m k ℓ t) : Prop :=
  s.answered = true ∧
    ∃ p, sift m k s.θ s.θ' = some p ∧
      rawKey s.y p s.π ≠ rawKey s.x p s.π ∧
      hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)

instance instDecidablePredBad : DecidablePred (Bad n m k ℓ t) := fun s => by
  unfold Bad
  cases hs : sift m k s.θ s.θ' with
  | none =>
    exact isFalse fun ⟨_, p, hp, _⟩ => by cases hp
  | some p =>
    refine decidable_of_iff
      (s.answered = true ∧ rawKey s.y p s.π ≠ rawKey s.x p s.π ∧
        hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)) ?_
    constructor
    · rintro ⟨ha, hne, heq⟩; exact ⟨ha, p, rfl, hne, heq⟩
    · rintro ⟨ha, p', hp', hne, heq⟩; cases hp'; exact ⟨ha, hne, heq⟩

/-- Supermartingale potential: `2^{-t}` before `au` is drawn, `1` if `Bad`, `0` otherwise. -/
def V (s : RunState n m k ℓ t) : ℝ :=
  if s.answered then (if Bad n m k ℓ t s then 1 else 0) else (2 : ℝ) ^ (-(t : ℤ))

private theorem bKey_real_eq_mid_of_not_bad {s : RunState n m k ℓ t}
    (han : s.answered = true) (hnb : ¬ Bad n m k ℓ t s) :
    s.bKey .real = s.bKey .mid := by
  cases hs : sift m k s.θ s.θ' with
  | none =>
    simp [RunState.bKey, RunState.pass, RunState.finish, RunState.msg, bobFinish, aliceMsg, hs]
  | some p =>
    simp only [RunState.bKey, RunState.pass, RunState.finish, RunState.msg, bobFinish, aliceMsg, aliceKey, hs]
    by_cases h : testBits s.y p s.π = testBits s.x p s.π ∧
        hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)
    · have heq : rawKey s.y p s.π = rawKey s.x p s.π := by
        by_contra hne
        exact hnb ⟨han, p, hs, hne, h.2⟩
      simp [h, heq]
    · simp [h]

private theorem card_bad_au_le (s : RunState n m k ℓ t) :
    ((Finset.univ.filter fun au : Seed m t =>
        Bad n m k ℓ t { s with au, answered := true }).card : ℝ) ≤
      (Fintype.card (Seed m t) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
  cases hs : sift m k s.θ s.θ' with
  | none =>
    have hempty : (Finset.univ.filter fun au : Seed m t =>
        Bad n m k ℓ t { s with au, answered := true }) = ∅ := by
      ext au; simp [Bad, hs]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  | some p =>
    by_cases hne : rawKey s.y p s.π = rawKey s.x p s.π
    · have hempty : (Finset.univ.filter fun au : Seed m t =>
          Bad n m k ℓ t { s with au, answered := true }) = ∅ := by
        ext au; simp [Bad, hs, hne]
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hfilt : (Finset.univ.filter fun au : Seed m t =>
          Bad n m k ℓ t { s with au, answered := true }) =
        Finset.univ.filter fun au : Seed m t =>
          hash au (rawKey s.y p s.π) = hash au (rawKey s.x p s.π) := by
        ext au; simp [Bad, hs, hne]
      rw [hfilt]
      have hc := ACBB84.hash_collisions (k := t) hne
      have hcR : ((Finset.univ.filter fun au : Seed m t =>
          hash au (rawKey s.y p s.π) = hash au (rawKey s.x p s.π)).card : ℝ) * (2 : ℝ) ^ t =
          (Fintype.card (Seed m t) : ℝ) := by exact_mod_cast hc
      rw [_root_.zpow_neg, zpow_natCast]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      rw [le_mul_inv_iff₀ hpos, hcR]

def resToConv {P : AC.Interface QSys} (R : AC.Resource P) :
    AC.Converter (AC.Interface.empty (C := QSys)) P where
  State := R.State
  init := R.init
  answer j := .ret (R.step j)

private theorem dist_run_defer_real_mid (D : AC.Distinguisher (PostI n m k ℓ t).iface) :
    |((AC.attach D (RUN_defer .real n m k ℓ t).res).obs) -
     ((AC.attach D (RUN_defer .mid n m k ℓ t).res).obs)| ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
  let R₁ := (RUN_defer .real n m k ℓ t).res
  let R₂ := (RUN_defer .mid n m k ℓ t).res
  let W₁ : AC.Converter (AC.Interface.empty (C := QSys)) (PostI n m k ℓ t).iface := resToConv R₁
  let W₂ : AC.Converter (AC.Interface.empty (C := QSys)) (PostI n m k ℓ t).iface := resToConv R₂
  have h1 : W₁.toRes = R₁ := rfl
  have h2 : W₂.toRes = R₂ := rfl
  have hdist : AC.dist D W₁ W₂ ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
    refine ACQuantum.QSys.dist_le_of_bad_switch (X := RunState n m k ℓ t) (Q := Qubits n)
      (Bad n m k ℓ t) (V n m k ℓ t) ?hV_nn ?hV_bad ?hpin_init ?hpin_step₂ ?hagree ?hV_init ?hV_step
      h1 h2 D
    · -- hV_nn
      intro s; unfold V; split_ifs <;> positivity
    · -- hV_bad
      intro s hb; simp only [V, hb.1, hb, ↓reduceIte]; exact le_rfl
    · -- hpin_init
      exact hsys_pinX_init (RUN_defer .mid n m k ℓ t)
    · -- hpin_step₂
      exact hsys_pinX_step (RUN_defer .mid n m k ℓ t)
    · -- hagree: `step₁` and `step₂` agree on `¬ Bad s`
      intro j s hnb
      rw [← writeP_eq_atState, hsys_atState_stepM (RUN_defer .real n m k ℓ t) j s,
        hsys_atState_stepM (RUN_defer .mid n m k ℓ t) j s]
      congr 1; funext q
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · rfl
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs with h1 h2 <;> simp only [RunState.aKey]
      · cases b
        · rfl
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs with h1
          · have han : s.answered = true := (Bool.and_eq_true _ _ |>.mp h1).2
            rw [bKey_real_eq_mid_of_not_bad n m k ℓ t han hnb]
          · rfl
      · cases e <;> rfl
      · cases e <;> rfl
      · cases e <;> rfl
      · cases e <;> rfl
    · -- hV_init
      have hinit_m :
          mm (λ_ (AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n)).inv
            (stateOf (RUN_defer .real n m k ℓ t).initM).m =
          mm ((λ_ (𝟙_ QSys)).hom ≫ (RUN_defer .real n m k ℓ t).initM ≫
            (λ_ (AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n)).inv)
            (stateOf (λ_ (𝟙_ QSys)).inv).m := by
        rw [← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp,
          ← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp]
        exact congrArg (fun f => (stateOf f).m)
          (by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp])
      rw [hinit_m]
      have hleaf : ∀ (f : 𝟙_ QSys ⊗ 𝟙_ QSys ⟶ Qubits n) (s : RunState n m k ℓ t),
          (f ≫ writeP s (Qubits n)) ≫ (λ_ (AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n)).inv =
            (f ≫ (λ_ (Qubits n)).inv) ≫ (𝟙_ QSys ◁ writeP s (Qubits n)) := fun f s => by
        rw [Category.assoc, leftUnitor_inv_naturality, ← Category.assoc]
      dsimp only [RUN_defer, runDeferInit, HSystem.initM]
      simp only [HProg.eval_map, HProg.eval_pure, eval_draw_eq, comp_sample_hom, sample_comp_hom,
        ← Category.assoc]
      simp_rw [hleaf]
      simp only [expectV_sample, expectV_mm_writeP, V, Bool.false_eq_true, ↓reduceIte]
      have htr : (stateOf (λ_ (𝟙_ QSys)).inv).m.trace.re = 1 := by
        have h := (stateOf (λ_ (𝟙_ QSys)).inv).tr
        rwa [HermitianMat.trace_eq_re_trace] at h
      have hsum : ∀ {Y : Type} [Fintype Y] [Nonempty Y] (c : ℝ),
          (Fintype.card Y : ℝ)⁻¹ * ∑ _ : Y, c = c := fun c => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
      simp only [htr, mul_one, hsum]
      exact le_rfl
    · -- hV_step
      intro j s A M hnb hM
      let _ := (PostI n m k ℓ t).canQ j
      let _ := (PostI n m k ℓ t).canA j
      rw [stepMM_inject_eq (X := RunState n m k ℓ t) (Q := Qubits n) _ j A s M,
        ← writeP_eq_atState (X := RunState n m k ℓ t), hsys_atState_stepM (RUN_defer .mid n m k ℓ t) j s]
      refine expectV_case_hsys_le (I := PostI n m k ℓ t) (S := RunState n m k ℓ t) (Q := Qubits n)
        (V n m k ℓ t) j s A M hM _ ?_
      intro q N hN
      have hpure := fun (f : (PostI n m k ℓ t).qInObj j ⊗ Qubits n ⟶ (PostI n m k ℓ t).qOutObj j ⊗ Qubits n)
          (a : (PostI n m k ℓ t).A j) (s' : RunState n m k ℓ t) =>
        expectV_branch_pure (RUN_defer .mid n m k ℓ t) (V n m k ℓ t) j A f a s' N
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · -- A.Start: V unchanged
          have h := hpure (𝟙 _) () { s with aliceSent := true }
          simp only [RUN_defer, runDeferHandle, HProg.eval_pure, Category.id_comp] at h ⊢
          rw [h]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
        · -- A.Get: if `aliceSent && baDelivered && !answered`, draws `au` uniformly!
          dsimp only [RUN_defer, runDeferHandle]
          split_ifs with h1 h2
          · have hanF : s.answered = false := Bool.not_eq_true' _ |>.mp h2
            simp only [eval_draw_eq, HProg.eval_pure, whiskerLeft_sample, comp_sample_hom, sample_comp_hom,
              expectV_sample]
            have hterm : ∀ au : Seed m t,
                expectV (V n m k ℓ t) (mm (((ρ_ A).hom ▷ _) ≫
                  (A ◁ (writeQ (RunState.aKey RunMode.mid { s with au, answered := true }) none ⊗ₘ
                    writeP { s with au, answered := true } (Qubits n))) ≫
                  (α_ A _ _).inv) N) =
                (if Bad n m k ℓ t { s with au, answered := true } then 1 else 0) * N.trace.re := fun au => by
              have h := hpure (𝟙 _) (RunState.aKey RunMode.mid { s with au, answered := true }) { s with au, answered := true }
              simp only [Category.id_comp] at h
              rw [h]; simp [V]
            simp_rw [hterm, ← Finset.sum_mul, Finset.sum_boole]
            have htr_nn : 0 ≤ N.trace.re := trace_re_nonneg hN
            have hcard := card_bad_au_le n m k ℓ t s
            have hV : V n m k ℓ t s = (2 : ℝ) ^ (-(t : ℤ)) := by simp [V, hanF]
            rw [hV, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ htr_nn
            have hpos : (0 : ℝ) < (Fintype.card (Seed m t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            rw [inv_mul_le_iff₀ hpos]
            exact hcard
          · have h := hpure (𝟙 _) (s.aKey .mid) s
            simp only [HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
          · have h := hpure (𝟙 _) none s
            simp only [HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
      · cases b
        · -- B.Start: only measures when `!s.answered`, so `V s' = 2^{-t} = V s` for EVERY `y'`!
          dsimp only [RUN_defer, runDeferHandle]
          split_ifs with h1
          · have hanF : s.answered = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp h1).2
            simp only [HProg.eval_map, HProg.eval_meas, HProg.eval_pure]
            rw [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case,
              AC.Register.comp_case, ← Category.assoc, AC.Register.comp_case,
              AC.Register.case_comp, register_case]
            simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, expectV_sum]
            set fM := ((ρ_ A).hom ▷ (𝟙_ QSys ⊗ Qubits n)) ≫
              (A ◁ ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (vacuum n ▷ Qubits n))) ≫
              (A ◁ ((β_ (Qubits n) (Qubits n)).hom ≫ (measBB84 s.θ' ▷ Qubits n) ≫
                (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)) ≫
              (α_ A (𝟙_ QSys) _).inv
            let _ := (A ⊗ 𝟙_ QSys : QSys).fintype
            have hbranch : ∀ y' : Bits n,
                expectV (V n m k ℓ t) (mm ((α_ A (𝟙_ QSys) (Qubits n)).hom ≫
                  (A ◁ ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫
                    (writeQ () none ⊗ₘ writeP { s with y := y', measured := true } (Qubits n)))) ≫
                  (α_ A _ _).inv)
                  (select (L := A ⊗ 𝟙_ QSys) (R := Qubits n) y' (mm fM N))) =
                V n m k ℓ t s * (select (L := A ⊗ 𝟙_ QSys) (R := Qubits n) y' (mm fM N)).trace.re := fun y' => by
              have hfac :
                  (α_ A (𝟙_ QSys) (Qubits n)).hom ≫
                  (A ◁ ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫
                    (writeQ () none ⊗ₘ writeP { s with y := y', measured := true } (Qubits n)))) ≫
                  (α_ A _ _).inv =
                  ((α_ A (𝟙_ QSys) (Qubits n)).hom ≫
                    (A ◁ ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫
                      (writeQ () none ▷ Qubits n))) ≫
                    (α_ A _ _).inv) ≫
                  ((A ⊗ (PostI n m k ℓ t).iface.Out (.inl (.inr .Start))) ◁ writeP { s with y := y', measured := true } (Qubits n)) := by
                simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
                rw [associator_inv_naturality_right]
              rw [hfac, expectV_mm_writeP]
              simp [V, hanF]
            simp only [Category.assoc]
            rw [Finset.sum_congr rfl fun y' _ => hbranch y', ← Finset.mul_sum, ← Complex.re_sum]
            refine le_of_eq (congrArg (fun z : ℂ => V n m k ℓ t s * z.re) ?_)
            trans (mm fM N).trace
            · simp only [Matrix.trace, Matrix.diag, select, MatrixMap.submatrix, LinearMap.coe_mk,
                AddHom.coe_mk, Matrix.submatrix_apply]
              have hL : ∑ y' : AC.reg QSys (Bits n), ∑ p : (A ⊗ 𝟙_ QSys : QSys).carrier × (Qubits n).carrier,
                    mm fM N (p.1, y', p.2) (p.1, y', p.2) =
                  ∑ l, ∑ y' : AC.reg QSys (Bits n), ∑ r, mm fM N (l, y', r) (l, y', r) := by
                simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
              have hR : ∑ p : (A ⊗ 𝟙_ QSys : QSys).carrier × ((AC.reg QSys (Bits n)).carrier × (Qubits n).carrier),
                    mm fM N p p =
                  ∑ l, ∑ y' : AC.reg QSys (Bits n), ∑ r, mm fM N (l, y', r) (l, y', r) := by
                simp_rw [Fintype.sum_prod_type]
              exact hL.trans hR.symm
            · exact (fM : CPTPMap _ _ ℂ).TP N
          · have h := hpure (𝟙 _) () s
            simp only [HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
        · -- B.Get: V unchanged
          dsimp only [RUN_defer, runDeferHandle]
          split_ifs
          · have h := hpure (𝟙 _) (s.bKey .mid) { s with judged := true }
            simp only [HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
          · have h := hpure (𝟙 _) none s
            simp only [HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
      · cases e
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs
          · simp only [HProg.eval_map, HProg.eval_pure]
            rw [hpure]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
          · simp only [HProg.eval_map, HProg.eval_pure]
            rw [hpure]
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs
          · simp only [HProg.eval_map, HProg.eval_pure]
            rw [hpure]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
          · simp only [HProg.eval_map, HProg.eval_pure]
            rw [hpure]
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs
          · simp only [HProg.eval_map, HProg.eval_pure]
            rw [hpure]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
          · have h := hpure (𝟙 _) () s
            simp only [HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
      · cases e
        · have h := hpure (𝟙 _) (if s.answered then some s.msg else none) s
          simp only [RUN_defer, runDeferHandle, HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
        · have h := hpure (𝟙 _) () { s with abDelivered := s.abDelivered || s.answered }
          simp only [RUN_defer, runDeferHandle, HProg.eval_pure, Category.id_comp] at h ⊢
          rw [h]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
      · cases e
        · have h := hpure (𝟙 _) (if s.measured then some s.θ' else none) s
          simp only [RUN_defer, runDeferHandle, HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
        · have h := hpure (𝟙 _) () { s with baDelivered := s.baDelivered || s.measured }
          simp only [RUN_defer, runDeferHandle, HProg.eval_pure, Category.id_comp] at h ⊢
          rw [h]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
      · cases e
        · have h := hpure (𝟙 _) (if s.judged then some s.pass else none) s
          simp only [RUN_defer, runDeferHandle, HProg.eval_pure, Category.id_comp] at h ⊢; rw [h]
        · have h := hpure (𝟙 _) () { s with vbDelivered := s.vbDelivered || s.judged }
          simp only [RUN_defer, runDeferHandle, HProg.eval_pure, Category.id_comp] at h ⊢
          rw [h]; exact le_of_eq (congrArg (· * N.trace.re) (by simp [V, Bad]))
  have hobs1 : AC.obs (W₁.comp D) = (AC.attach D R₁).obs := by rw [AC.obs_comp, h1]
  have hobs2 : AC.obs (W₂.comp D) = (AC.attach D R₂).obs := by rw [AC.obs_comp, h2]
  simpa only [AC.dist, hobs1, hobs2] using hdist

/-- **Stage S2**: every distinguisher has advantage `≤ 2^{-t}` between `RUN .real` and `RUN .mid`. -/
theorem dist_run_real_mid (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    |((AC.attach D ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs) -
     ((AC.attach D ((RUN .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs)| ≤
      (2 : ℝ) ^ (-(t : ℤ)) := by
  let hR := (deferSimHomOn n m k ℓ t .real).restrict (postRel n m k ℓ t)
  let hM := (deferSimHomOn n m k ℓ t .mid).restrict (postRel n m k ℓ t)
  have eqR : (AC.attach D ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((RUN_defer .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    ((hR.normalSelf.under D).obs_eq.symm.trans (hR.normalHom.under D).obs_eq).symm
  have eqM : (AC.attach D ((RUN .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((RUN_defer .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    ((hM.normalSelf.under D).obs_eq.symm.trans (hM.normalHom.under D).obs_eq).symm
  rw [eqR, eqM]
  let D' : AC.Distinguisher (PostI n m k ℓ t).iface := (AC.Converter.relay (postRel n m k ℓ t)).comp D
  have hD : ∀ (R : AC.Resource (PostI n m k ℓ t).iface),
      (AC.attach D (R.restrict (postRel n m k ℓ t))).obs = (AC.attach D' R).obs := fun R =>
    ((AC.attachRelayIso (postRel n m k ℓ t) R).symm.under D).obs_eq.trans
      (AC.attachCompIso (AC.Converter.relay (postRel n m k ℓ t)) D R).symm.obs_eq
  rw [hD, hD]
  exact dist_run_defer_real_mid n m k ℓ t D'

end Stage2

end

end ACBB84.PostCorrect
