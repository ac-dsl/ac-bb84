/-
# Stage S3b: Quantum secrecy via one-shot switch + TL17 (`EPRRun .mid ≈[ε_pa + 2·ε_pe] EPRRun .ideal`)

Bridges the adaptive quantum distinguisher on `EPRRun .mid` vs `EPRRun .ideal` to the single-shot
Tomamichel–Leverrier theorem `ACQuantum.tl17_single_shot`:

1. **`ACQuantum.QSys.dist_le_of_phase_switch`** on `i₀ = B.Start`, `Switched s := s.measured = true`,
   `Triggered s := s.ready = true ∧ s.measured = false` reduces ANY adaptive distinguisher's
   advantage to a single sub-normalized pre-switch state `τ` supported on `Triggered`.
2. Split `τ = τ_A + τ_B` according to `s.taken = true` (`w_A`) vs `s.taken = false` (`w_B`),
   with `w_A + w_B ≤ 1`:
   * **Case B (`s.taken = false`)**: Alice's bits `x` are fresh and independent of Bob's measurement
     outcome `y`; for any fixed sifted test set, `Pr_x[testBits x p π = testBits y p π] = 2^{-k}`,
     yielding `(1/2)‖Δ(τ_B)‖₁ ≤ w_B · 2^{-k} ≤ w_B · epsPE m k ν`.
   * **Case A (`s.taken = true`)**: reparametrize `(θ, θ') ↦ (eqMask, θ)`, trace out the non-sifted
     qubits for each `(s, eqMask)` with `siftMask m k eqMask = some p`, pack all blocks into one
     sub-normalized tripartite state `τ₀` with `τ₀.trace ≤ w_A`, apply `ACQuantum.tl17_single_shot`
     for each authentication seed `au`, apply CPTP post-processing (`traceNorm_map_le`), and average
     over `au`, yielding `(1/2)‖Δ(τ_A)‖₁ ≤ epsPA m ℓ t ν + 2 · √w_A · epsPE m k ν`.
3. Combine via `2 · √w_A + w_B ≤ 2 · √w_A + (1 - w_A) = 2 - (1 - √w_A)² ≤ 2`.

All quantum information assumptions (`QIFacts`, `SamplingBound`) are explicit theorem parameters;
zero custom Lean axioms are used.
-/
import ACBB84.Proofs.PostEPR
import ACBB84.Proofs.PostCorrect
import ACQuantum.TL17
import Mathlib.Analysis.Complex.ExponentialBounds

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACBB84.Proofs ACBB84.PostRun
  ACBB84.PostEPR ACBB84.PostCorrect
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACBB84.PostSecrecy

noncomputable section

local instance instDecEqBits (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

local instance instDecEqTestSet (m k : ℕ) : DecidableEq (TestSet m k) :=
  Subtype.instDecidableEq

local instance instDecEqTL17Pub (m k : ℕ) (T_tag E : Type) [DecidableEq T_tag] [DecidableEq E] :
    DecidableEq (TL17Pub m k T_tag E) := by
  haveI : DecidableEq (Bits k × E) := instDecidableEqProd
  haveI : DecidableEq (TestChoice m k × (Bits k × E)) := instDecidableEqProd
  haveI : DecidableEq (Bits (m + k) × (TestChoice m k × (Bits k × E))) := instDecidableEqProd
  exact instDecidableEqProd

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

private theorem sum_qsys_fintype {Q : QSys} {α M : Type*} [Fintype α] [AddCommMonoid M]
    (e : Q.carrier ≃ α) (f : Q.carrier → M) :
    @Finset.sum Q.carrier M _ (@Finset.univ _ Q.fintype) f = ∑ a : α, f (e.symm a) := by
  let _ := Q.fintype
  exact Fintype.sum_equiv e f (fun a => f (e.symm a)) (fun x => by simp)

private theorem sum_qsys_id {Q : QSys} {M : Type*} [inst : Fintype Q.carrier] [AddCommMonoid M]
    (f : Q.carrier → M) :
    @Finset.sum Q.carrier M _ (@Finset.univ _ Q.fintype) f = ∑ a : Q.carrier, f a := by
  have h : Q.fintype = inst := Subsingleton.elim _ _
  rw [h]

private theorem kron_submatrix_id {A B R : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] (g : B → A) :
    MatrixMap.kron (MatrixMap.submatrix ℂ g) (MatrixMap.id R ℂ) =
      MatrixMap.submatrix ℂ (fun p : B × R => (g p.1, p.2)) := by
  refine mm_ext fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ => ?_
  rw [single_pair, MatrixMap.kron_map_of_kron_state]
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp only [MatrixMap.id, LinearMap.id_apply, MatrixMap.submatrix, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]

/-! ## Secrecy error terms and elementary inequalities -/

/-- Privacy-amplification error term from TL17 Thm. 3 (`r = 0`). -/
def epsPA (m ℓ t : ℕ) (ν : ℝ) : ℝ :=
  (1 / 2 : ℝ) * √(((2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ t) *
    Real.exp (-(m * Real.log 2 - m * Real.binEntropy ν)))

/-- Parameter-estimation error term from TL17 Thm. 3 (`δ = 0`). -/
def epsPE (m k : ℕ) (ν : ℝ) : ℝ :=
  Real.exp (-ν ^ 2 * m * k ^ 2 / ((m + k) * (k + 1)))

theorem epsPA_nonneg (m ℓ t : ℕ) (ν : ℝ) : 0 ≤ epsPA m ℓ t ν := by
  unfold epsPA; positivity

theorem epsPE_nonneg (m k : ℕ) (ν : ℝ) : 0 ≤ epsPE m k ν := by
  unfold epsPE; exact (Real.exp_pos _).le

/-- For every `m, k : ℕ` and `0 < ν ≤ 1/2`, `2^{-k} ≤ epsPE m k ν`. -/
theorem two_pow_neg_le_epsPE (m k : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ epsPE m k ν := by
  unfold epsPE
  cases k with
  | zero =>
    simp
  | succ k' =>
    set K : ℕ := k' + 1
    have hK_pos : (0 : ℝ) < K := by positivity
    have hden_pos : (0 : ℝ) < ((m : ℝ) + K) * (K + 1) := by positivity
    have h2 : (2 : ℝ) ^ (-(K : ℤ)) = Real.exp (-(K : ℝ) * Real.log 2) := by
      rw [_root_.zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [h2]
    apply Real.exp_le_exp.mpr
    have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hν2 : ν ^ 2 ≤ Real.log 2 := by
      have : ν ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    have hfrac : (m : ℝ) * K ≤ ((m : ℝ) + K) * (K + 1) := by nlinarith
    have hnum_le : ν ^ 2 * (m : ℝ) * (K : ℝ) ^ 2 ≤
        ((K : ℝ) * Real.log 2) * (((m : ℝ) + K) * (K + 1)) := by
      calc ν ^ 2 * (m : ℝ) * (K : ℝ) ^ 2
          = (ν ^ 2 * K) * ((m : ℝ) * K) := by ring
        _ ≤ (Real.log 2 * K) * (((m : ℝ) + K) * (K + 1)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_right hν2 hK_pos.le
            · exact hfrac
            · positivity
            · exact mul_nonneg (by linarith) hK_pos.le
        _ = ((K : ℝ) * Real.log 2) * (((m : ℝ) + K) * (K + 1)) := by ring
    have hdiv : ν ^ 2 * (m : ℝ) * (K : ℝ) ^ 2 / (((m : ℝ) + K) * (K + 1)) ≤ (K : ℝ) * Real.log 2 :=
      (div_le_iff₀ hden_pos).mpr hnum_le
    have hneg : -ν ^ 2 * (m : ℝ) * (K : ℝ) ^ 2 / (((m : ℝ) + K) * (K + 1)) =
        -(ν ^ 2 * (m : ℝ) * (K : ℝ) ^ 2 / (((m : ℝ) + K) * (K + 1))) := by ring
    linarith

/-- Combining Case A (`2√w_A`) and Case B (`w_B`) weights when `w_A + w_B ≤ 1`. -/
theorem two_sqrt_add_le_two {a b : ℝ} (ha : 0 ≤ a) (hab : a + b ≤ 1) :
    2 * √a + b ≤ 2 := by
  nlinarith [sq_nonneg (1 - √a), Real.sq_sqrt ha]

/-- `ACBB84.hash` satisfies `ACQuantum.Universal₂`. -/
theorem hash_universal2 (m ℓ : ℕ) : ACQuantum.Universal₂ (hash (m := m) (k := ℓ)) := by
  intro x x' hx
  have h := ACBB84.hash_collisions (m := m) (k := ℓ) hx
  have hcard : Fintype.card (Bits ℓ) = 2 ^ ℓ := card_bits_any ℓ
  rw [hcard]
  exact_mod_cast h

/-! ## Sifting combinatorics and qubit splitting -/

theorem agree_nodup {n : ℕ} (θ θ' : Bits n) : (agree θ θ').Nodup :=
  (List.nodup_finRange n).filter _

theorem sift_injective {n m k : ℕ} {θ θ' : Bits n} {p : Fin (m + k) → Fin n}
    (hp : sift m k θ θ' = some p) : Function.Injective p := by
  dsimp only [sift] at hp
  split_ifs at hp with hl
  cases hp
  intro j₁ j₂ h
  have hnd := agree_nodup θ θ'
  exact Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff hnd).mp h))

/-- Basis-agreement mask of `(θ, θ')`. -/
def eqMask {n : ℕ} (θ θ' : Bits n) : Bits n := fun i => θ i == θ' i

/-- Positions where `eq` is `true`, in order. -/
def agreeMask {n : ℕ} (eq : Bits n) : List (Fin n) := (List.finRange n).filter eq

/-- Sifting determined purely by the agreement mask `eq`. -/
def siftMask (m k : ℕ) {n : ℕ} (eq : Bits n) : Option (Fin (m + k) → Fin n) :=
  let ps := agreeMask eq
  if h : m + k ≤ ps.length then some fun j => ps.get ⟨j, lt_of_lt_of_le j.isLt h⟩ else none

theorem sift_eq_siftMask {n m k : ℕ} (θ θ' : Bits n) :
    sift m k θ θ' = siftMask m k (eqMask θ θ') := rfl

theorem siftMask_injective {n m k : ℕ} {eq : Bits n} {p : Fin (m + k) → Fin n}
    (hp : siftMask m k eq = some p) : Function.Injective p := by
  dsimp only [siftMask] at hp
  split_ifs at hp with hl
  cases hp
  intro j₁ j₂ h
  have hnd : (agreeMask eq).Nodup := (List.nodup_finRange n).filter _
  exact Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff hnd).mp h))

theorem siftMask_true {n m k : ℕ} {eq : Bits n} {p : Fin (m + k) → Fin n}
    (hp : siftMask m k eq = some p) (j : Fin (m + k)) : eq (p j) = true := by
  dsimp only [siftMask] at hp
  split_ifs at hp with hl
  cases hp
  have hmem := List.get_mem (agreeMask eq) ⟨j, lt_of_lt_of_le j.isLt hl⟩
  exact (List.mem_filter.mp hmem).2

theorem siftMask_le {n m k : ℕ} {eq : Bits n} {p : Fin (m + k) → Fin n}
    (hp : siftMask m k eq = some p) : m + k ≤ n := by
  have hinj := siftMask_injective hp
  have hcard := Fintype.card_le_of_injective p hinj
  simpa only [Fintype.card_fin] using hcard

/-- Reparametrize `(θ, θ')` as `(eqMask θ θ', θ)`. -/
def basesEquiv (n : ℕ) : Bits n × Bits n ≃ Bits n × Bits n where
  toFun p := (eqMask p.1 p.2, p.1)
  invFun q := (q.2, fun i => if q.1 i then q.2 i else !q.2 i)
  left_inv p := by
    rcases p with ⟨θ, θ'⟩
    ext i
    · rfl
    · dsimp only [eqMask]
      rcases Bool.eq_false_or_eq_true (θ i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (θ' i) with h2 | h2 <;> simp [h1, h2]
  right_inv q := by
    rcases q with ⟨eq, θ⟩
    ext i
    · dsimp only [eqMask]
      rcases Bool.eq_false_or_eq_true (eq i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (θ i) with h2 | h2 <;> simp [h1, h2]
    · rfl

/-- For any injective `f : Fin k → Fin n` and target `v : Bits k`, exactly a `2^{-k}` fraction
of `x : Bits n` satisfies `x ∘ f = v`. -/
theorem card_filter_comp_eq {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) (v : Bits k) :
    (Finset.univ.filter fun x : Bits n => (fun j => x (f j)) = v).card * 2 ^ k =
      Fintype.card (Bits n) := by
  have hbij : (Finset.univ.filter fun x : Bits n => (fun j => x (f j)) = v).card *
      Fintype.card (Bits k) = Fintype.card (Bits n) := by
    rw [← Finset.card_univ (α := Bits k), ← Finset.card_product, ← Finset.card_univ (α := Bits n)]
    refine Finset.card_bij
      (fun p _ => fun i : Fin n => if h : ∃ j, f j = i then xor (p.1 i) (p.2 h.choose) else p.1 i)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ heq => ?_)
      (fun z _ => ?_)
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hd : d₁ = d₂ := by
        funext j
        have h := congrFun heq (f j)
        have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
        have hch : hex.choose = j := hf hex.choose_spec
        simp only [hex, ↓reduceDIte, hch] at h
        have hx1 : x₁ (f j) = v j := congrFun hp₁.1 j
        have hx2 : x₂ (f j) = v j := congrFun hp₂.1 j
        rw [hx1, hx2] at h
        cases h1 : d₁ j <;> cases h2 : d₂ j <;> cases hv : v j <;> simp_all
      subst hd
      refine Prod.ext (funext fun i => ?_) rfl
      have h := congrFun heq i
      by_cases hex : ∃ j, f j = i
      · simp only [hex, ↓reduceDIte] at h
        cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hd1 : d₁ hex.choose <;> simp_all
      · simpa [hex] using h
    · let x₀ : Bits n := fun i => if h : ∃ j, f j = i then v h.choose else z i
      let d₀ : Bits k := fun j => xor (v j) (z (f j))
      refine ⟨(x₀, d₀), ?_, funext fun i => ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨funext fun j => ?_, trivial⟩
        have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
        have hch : hex.choose = j := hf hex.choose_spec
        simp [x₀, hex, hch]
      · by_cases hex : ∃ j, f j = i
        · simp only [hex, ↓reduceDIte, x₀, d₀]
          rw [hex.choose_spec]
          cases v hex.choose <;> cases z i <;> rfl
        · simp [hex, x₀]
  rw [card_bits_any k] at hbij
  exact hbij

/-- Partition `Bits n` into the `m + k` sifted bits (indexed by `p`) and the remaining
`n - (m + k)` bits (in increasing order). -/
def splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p) :
    Bits n ≃ Bits (m + k) × Bits (n - (m + k)) :=
  let S : Finset (Fin n) := Finset.univ.image p
  have hS : S.card = m + k := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hSc : (Sᶜ).card = n - (m + k) := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let q : Fin (n - (m + k)) ↪o Fin n := (Sᶜ).orderEmbOfFin hSc
  let qIso : Fin (n - (m + k)) ≃o (Sᶜ : Finset (Fin n)) := (Sᶜ).orderIsoOfFin hSc
  { toFun := fun z => (fun j => z (p j), fun j => z (q j))
    invFun := fun pair i =>
      if h : i ∈ S then
        pair.1 (Finset.mem_image.mp h).choose
      else
        pair.2 (qIso.symm ⟨i, Finset.mem_compl.mpr h⟩)
    left_inv := fun z => funext fun i => by
      dsimp only
      by_cases h : i ∈ S
      · simp only [h, ↓reduceDIte]
        rw [(Finset.mem_image.mp h).choose_spec.2]
      · simp only [h, ↓reduceDIte]
        change z ((qIso (qIso.symm ⟨i, Finset.mem_compl.mpr h⟩)).1) = z i
        rw [OrderIso.apply_symm_apply]
    right_inv := fun pair => by
      ext j
      · have hmem : p j ∈ S := Finset.mem_image_of_mem p (Finset.mem_univ j)
        dsimp only
        simp only [hmem, ↓reduceDIte]
        exact congrArg pair.1 (hp (Finset.mem_image.mp hmem).choose_spec.2)
      · have hnot : q j ∉ S := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem (Sᶜ) hSc j)
        dsimp only
        simp only [hnot, ↓reduceDIte]
        change pair.2 (qIso.symm (qIso j)) = pair.2 j
        rw [OrderIso.symm_apply_apply] }

theorem splitSift_symm_apply_sifted {n m k : ℕ} {p : Fin (m + k) → Fin n}
    (hp : Function.Injective p) (a : Bits (m + k)) (b : Bits (n - (m + k))) (j : Fin (m + k)) :
    (splitSift hp).symm (a, b) (p j) = a j :=
  congrFun (congrArg Prod.fst ((splitSift hp).apply_symm_apply (a, b))) j

theorem rawKey_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (π : TestSet m k) (x_key : Bits m) (x_test : Bits k) (x_out : Bits (n - (m + k))) :
    rawKey ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)) p π = x_key := by
  funext j
  simp only [rawKey, splitSift_symm_apply_sifted]
  exact congrFun (congrArg Prod.fst ((splitBits π).apply_symm_apply (x_key, x_test))) j

theorem testBits_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (π : TestSet m k) (x_key : Bits m) (x_test : Bits k) (x_out : Bits (n - (m + k))) :
    testBits ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)) p π = x_test := by
  funext j
  simp only [testBits, splitSift_symm_apply_sifted]
  exact congrFun (congrArg Prod.snd ((splitBits π).apply_symm_apply (x_key, x_test))) j

theorem bm_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (θ x y : Bits n) :
    bm θ x y =
      bm (splitSift hp θ).1 (splitSift hp x).1 (splitSift hp y).1 *
      bm (splitSift hp θ).2 (splitSift hp x).2 (splitSift hp y).2 := by
  let S : Finset (Fin n) := Finset.univ.image p
  have hS : S.card = m + k := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hSc : (Sᶜ).card = n - (m + k) := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  simp only [bm, splitSift, Equiv.coe_fn_mk]
  have hpart : (∏ i : Fin n, bmat (θ i) (x i) (y i)) =
      (∏ i ∈ S, bmat (θ i) (x i) (y i)) * (∏ i ∈ Sᶜ, bmat (θ i) (x i) (y i)) :=
    (Finset.prod_mul_prod_compl S _).symm
  rw [hpart]
  congr 1
  · refine (Finset.prod_bij (fun j _ => p j)
      (fun j _ => Finset.mem_image_of_mem p (Finset.mem_univ j))
      (fun a _ b _ h => hp h)
      (fun i hi => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun _ _ => rfl)).symm
  · refine (Finset.prod_bij (fun j _ => (Sᶜ).orderEmbOfFin hSc j)
      (fun j _ => Finset.orderEmbOfFin_mem (Sᶜ) hSc j)
      (fun a _ b _ h => ((Sᶜ).orderEmbOfFin hSc).injective h)
      (fun i hi => ⟨((Sᶜ).orderIsoOfFin hSc).symm ⟨i, hi⟩, Finset.mem_univ _, by
        change (((Sᶜ).orderIsoOfFin hSc) (((Sᶜ).orderIsoOfFin hSc).symm ⟨i, hi⟩)).1 = i
        rw [OrderIso.apply_symm_apply]⟩)
      (fun _ _ => rfl)).symm

theorem bb84Kraus_splitSift {n m k : ℕ} {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    (θ x : Bits n) :
    (bb84Kraus θ x).reindex (splitSift hp) (splitSift hp) =
      bb84Kraus (splitSift hp θ).1 (splitSift hp x).1 ⊗ₖ
        bb84Kraus (splitSift hp θ).2 (splitSift hp x).2 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    bb84Kraus, Matrix.diagonal_mul, Pi.single_apply]
  have hinj : (splitSift hp).symm (a₁, a₂) = x ↔
      a₁ = (splitSift hp x).1 ∧ a₂ = (splitSift hp x).2 := by
    rw [Equiv.symm_apply_eq, Prod.ext_iff]
  by_cases h1 : a₁ = (splitSift hp x).1 <;> by_cases h2 : a₂ = (splitSift hp x).2
  · subst h1 h2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply, ite_true, one_mul]
    have hb := bm_splitSift hp θ x ((splitSift hp).symm (b₁, b₂))
    simpa only [Equiv.apply_symm_apply] using hb
  · have hne : (splitSift hp).symm (a₁, a₂) ≠ x := fun h => h2 (hinj.mp h).2
    simp [hne, h2]
  · have hne : (splitSift hp).symm (a₁, a₂) ≠ x := fun h => h1 (hinj.mp h).1
    simp [hne, h1]
  · have hne : (splitSift hp).symm (a₁, a₂) ≠ x := fun h => h1 (hinj.mp h).1
    simp [hne, h1]

/-! ## `HProg` state-support predicate (for `hstay_sw` and `henter₂`) -/

/-- Every leaf value returned by a closed `HProg` satisfies predicate `P`. -/
def HProgAll {α : Type} (P : α → Prop) :
    {A B : QSys} → HProg (QIface.empty (C := QSys)) A B α → Prop
  | _, _, .pure r => P r
  | _, _, .map _ k => HProgAll P k
  | _, _, .draw _ _ _ _ k => ∀ y, HProgAll P (k y)
  | _, _, .meas _ _ _ k => ∀ y, HProgAll P (k y)
  | _, _, .ask j _ _ _ => j.elim

private theorem blk_hprog_eval_eq_zero_aux {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [CanHold QSys X] {A_out Q_out : QSys}
    (s' : X) (A_ext : QSys) :
    ∀ {Q_in Q_mid : QSys} {α : Type}
      (p : HProg (QIface.empty (C := QSys)) Q_in Q_mid α)
      (P : α → Prop)
      (K : α → (Q_mid ⟶ A_out ⊗ (AC.reg QSys X ⊗ Q_out)))
      (_hK : ∀ r, P r → ∀ {A_src : QSys} (f : A_src ⟶ A_ext ⊗ Q_mid) (M : Matrix A_src A_src ℂ),
        blk (A := A_ext ⊗ A_out) (Q := Q_out) s'
          (mm (f ≫ (A_ext ◁ K r) ≫ (α_ A_ext A_out (AC.reg QSys X ⊗ Q_out)).inv) M) = 0)
      {A_src : QSys} (f : A_src ⟶ A_ext ⊗ Q_in),
      HProgAll P p →
      ∀ (M : Matrix A_src A_src ℂ),
        blk (A := A_ext ⊗ A_out) (Q := Q_out) s'
          (mm (f ≫ (A_ext ◁ p.eval K) ≫ (α_ A_ext A_out (AC.reg QSys X ⊗ Q_out)).inv) M) = 0 := by
  intro Q_in Q_mid α p
  induction p with
  | pure r =>
    intro P K hK A_src f hP M
    simp only [HProg.eval_pure]
    exact hK r hP f M
  | map m k ih =>
    intro P K hK A_src f hP M
    simp only [HProg.eval_map, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have h := ih P K hK (f ≫ (A_ext ◁ m)) hP M
    simpa only [Category.assoc] using h
  | draw Z fZ nZ hZ k ih =>
    intro P K hK A_src f hP M
    let _ := fZ; let _ := nZ; let _ := hZ
    simp only [HProg.eval_draw]
    rw [whiskerLeft_sample_hom, sample_comp_hom, comp_sample_hom, mm_sample, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    suffices h0 : ∑ z : Z, blk (A := A_ext ⊗ A_out) (Q := Q_out) s'
        (mm (f ≫ (A_ext ◁ (k z).eval K) ≫
          (α_ A_ext A_out (AC.reg QSys X ⊗ Q_out)).inv) M) = 0 by
      rw [h0, smul_zero]
    refine Finset.sum_eq_zero fun z _ => ih z P K hK f (hP z) M
  | meas Z hZ g k ih =>
    intro P K hK A_src f hP M
    let _ := hZ
    simp only [HProg.eval_meas]
    rw [AC.Register.whiskerLeft_case, AC.Register.case_comp, AC.Register.comp_case, register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Category.assoc]
    exact ih z P K hK (α_ A_ext _ _).hom (hP z) _
  | ask j _ _ _ => exact j.elim

private theorem blk_hprog_eval_eq_zero {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [CanHold QSys X] [CanHold QSys Y] {Q_out : QSys} (qOut : Option QSys)
    (P : X → Prop) (s' : X) (hs' : ¬ P s') (A_ext : QSys)
    {Q_in : QSys}
    (p : HProg (QIface.empty (C := QSys)) Q_in (qObj qOut ⊗ Q_out) (Y × X))
    {A_src : QSys} (f : A_src ⟶ A_ext ⊗ Q_in) (hP : HProgAll (fun r : Y × X => P r.2) p)
    (M : Matrix A_src A_src ℂ) :
    blk (A := A_ext ⊗ packQ Y qOut) (Q := Q_out) s'
      (mm (f ≫ (A_ext ◁ p.eval fun r => writeQ r.1 qOut ⊗ₘ writeP r.2 Q_out) ≫
        (α_ A_ext (packQ Y qOut) (AC.reg QSys X ⊗ Q_out)).inv) M) = 0 := by
  refine blk_hprog_eval_eq_zero_aux s' A_ext p (fun r : Y × X => P r.2)
    (fun r => writeQ r.1 qOut ⊗ₘ writeP r.2 Q_out) (fun r hr A_src' f' M' => ?_) f hP M
  have hne : s' ≠ r.2 := fun h => hs' (h ▸ hr)
  have hfact : f' ≫ (A_ext ◁ (writeQ r.1 qOut ⊗ₘ writeP r.2 Q_out)) ≫
      (α_ A_ext (packQ Y qOut) (AC.reg QSys X ⊗ Q_out)).inv =
      (f' ≫ (A_ext ◁ (writeQ r.1 qOut ▷ Q_out)) ≫ (α_ A_ext (packQ Y qOut) Q_out).inv) ≫
        ((A_ext ⊗ packQ Y qOut) ◁ writeP r.2 Q_out) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right]
  rw [hfact, mm_comp_apply, writeP_eq_atState, ← inject_eq_mm_atState, blk_inject_ne hne]

private theorem blk_stepMM_hsys_eq_zero {I : QIface QSys}
    (R : HSystem (QIface.empty (C := QSys)) I)
    [Fintype R.S] [DecidableEq R.S] [Nonempty R.S]
    (step : ∀ j, I.iface.In j ⊗ (AC.reg QSys R.S ⊗ R.Q) ⟶ I.iface.Out j ⊗ (AC.reg QSys R.S ⊗ R.Q))
    (hstep : ∀ j, step j = R.stepM j)
    (P : R.S → Prop) (j : I.Port) (s s' : R.S) (hs' : ¬ P s')
    (hP : ∀ q : I.Q j, HProgAll (fun r => P r.2) (R.handle j q s))
    (A : QSys)
    (M : Matrix ((A ⊗ I.iface.In j) ⊗ R.Q : QSys) ((A ⊗ I.iface.In j) ⊗ R.Q : QSys) ℂ) :
    blk (A := A ⊗ I.iface.Out j) (Q := R.Q) s'
      (stepMM step j A (inject (X := R.S) (A := A ⊗ I.iface.In j) (Q := R.Q) s M)) = 0 := by
  let _ := R.canS
  let _ := I.canQ j
  let _ := I.canA j
  rw [stepMM_inject_eq step j A s M, hstep j, ← writeP_eq_atState, hsys_atState_stepM R j s]
  rw [AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp,
    register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hreassoc :
      ((α_ A (𝟙_ QSys) (I.qInObj j ⊗ R.Q)).hom ≫
          (A ◁ ((λ_ (I.qInObj j ⊗ R.Q)).hom ≫
            (R.handle j q s).eval fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q))) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv =
      ((α_ A (𝟙_ QSys) (I.qInObj j ⊗ R.Q)).hom ≫ (A ◁ (λ_ (I.qInObj j ⊗ R.Q)).hom)) ≫
        (A ◁ ((R.handle j q s).eval fun r => writeQ r.1 (I.qOut j) ⊗ₘ writeP r.2 R.Q)) ≫
        (α_ A (I.iface.Out j) (AC.reg QSys R.S ⊗ R.Q)).inv := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hreassoc]
  set f_src := (α_ A (𝟙_ QSys) (I.qInObj j ⊗ R.Q)).hom ≫ (A ◁ (λ_ (I.qInObj j ⊗ R.Q)).hom)
  exact blk_hprog_eval_eq_zero (X := R.S) (Y := I.A j) (Q_out := R.Q) (I.qOut j) P s' hs' A
    (R.handle j q s) f_src (hP q) _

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
    (hP : ∀ q : (PostI n m k ℓ t).Q j, HProgAll (fun r => P r.2) (eprRunHandle mode n m k ℓ t j q s))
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

/-- Zero `n`-bit string (basis label of `vacuum n`). -/
abbrev zeroBits (n : ℕ) : Bits n := fun _ => false

/-- Embed a matrix `N` on `E` into `(E ⊗ P.Out i₀) ⊗ (reg EPRState ⊗ (Qubits n ⊗ Qubits n))`
at classical state `s'` and vacuum qubits `(0ⁿ, 0ⁿ)`. -/
def emitMat {E : QSys} (s' : EPRState n m k ℓ t) (N : Matrix E E ℂ) :
    Matrix (((E ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) ⊗
      (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) ⊗
      (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) ℂ :=
  fun p₁ p₂ =>
    if p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
        p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n) then
      N p₁.1.1 p₂.1.1
    else 0

theorem emitMat_add {E : QSys} (s' : EPRState n m k ℓ t) (N₁ N₂ : Matrix E E ℂ) :
    emitMat n m k ℓ t s' (N₁ + N₂) = emitMat n m k ℓ t s' N₁ + emitMat n m k ℓ t s' N₂ := by
  ext p₁ p₂
  simp only [emitMat, Matrix.add_apply]
  split_ifs <;> simp

theorem emitMat_smul {E : QSys} (s' : EPRState n m k ℓ t) (c : ℂ) (N : Matrix E E ℂ) :
    emitMat n m k ℓ t s' (c • N) = c • emitMat n m k ℓ t s' N := by
  ext p₁ p₂
  simp only [emitMat, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `emitMat s' N` is bounded in trace norm by `N.trace.re` when `N` is PSD. -/
theorem traceNorm_emitMat_sub_le {E : QSys} (s₁ s₂ : EPRState n m k ℓ t)
    {N : Matrix E E ℂ} (hN : N.PosSemidef) :
    letI := E.fintype
    (emitMat n m k ℓ t s₁ N - emitMat n m k ℓ t s₂ N).traceNorm ≤ 2 * N.trace.re := by
  let _ := E.fintype
  let _ := E.decEq
  let f : (s' : EPRState n m k ℓ t) →
      Matrix (((E ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) ⊗
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) E ℂ :=
    fun s' p e =>
      if p.1.1 = e ∧ p.2.1 = s' ∧ p.2.2 = (zeroBits n, zeroBits n) then 1 else 0
  have hconj : ∀ s', emitMat n m k ℓ t s' N = f s' * N * (f s')ᴴ := fun s' => by
    ext p₁ p₂
    simp only [emitMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
    dsimp only [f]
    by_cases h1 : p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
    · by_cases h2 : p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)
      · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ite_true]
        rw [Finset.sum_eq_single p₂.1.1 (fun e _ he => by simp [Ne.symm he]) (by simp)]
        rw [Finset.sum_eq_single p₁.1.1 (fun e _ he => by simp [Ne.symm he]) (by simp)]
        simp
      · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
            p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
          fun h => h2 ⟨h.2.1, h.2.2.2⟩
        simp only [hnot, ite_false]
        symm
        refine Finset.sum_eq_zero fun e _ => ?_
        have h2' : ¬ (p₂.1.1 = e ∧ p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
          fun h => h2 ⟨h.2.1, h.2.2⟩
        simp [h2']
    · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
          p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
        fun h => h1 ⟨h.1, h.2.2.1⟩
      simp only [hnot, ite_false]
      symm
      refine Finset.sum_eq_zero fun e₂ _ => ?_
      have hsum0 : (∑ e₁ : E, (if p₁.1.1 = e₁ ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
          then (1 : ℂ) else 0) * N e₁ e₂) = 0 :=
        Finset.sum_eq_zero fun e₁ _ => by
          have h1' : ¬ (p₁.1.1 = e₁ ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)) :=
            fun h => h1 ⟨h.2.1, h.2.2⟩
          simp [h1']
      rw [hsum0, zero_mul]
  have hpsd : ∀ s', (emitMat n m k ℓ t s' N).PosSemidef := fun s' => by
    rw [hconj s']
    exact hN.mul_mul_conjTranspose_same (f s')
  have htr : ∀ s', (emitMat n m k ℓ t s' N).trace = N.trace := fun s' => by
    simp only [Matrix.trace, Matrix.diag, emitMat]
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
    erw [Finset.sum_eq_single (zeroBits n) (fun a _ ha => by
      rw [sum_qsys_id (Q := Qubits n)]
      exact Finset.sum_eq_zero fun x _ => by
        have hne : (a, x) ≠ (zeroBits n, zeroBits n) := fun h => ha (congrArg Prod.fst h)
        simp [hne]) (by simp)]
    rw [sum_qsys_id (Q := Qubits n)]
    erw [Finset.sum_eq_single (zeroBits n) (fun b _ hb => by
      have hne : (zeroBits n, b) ≠ (zeroBits n, zeroBits n) := fun h => hb (congrArg Prod.snd h)
      simp [hne]) (by simp)]
    simp
  rw [sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg,
    traceNorm_of_posSemidef (hpsd s₁), traceNorm_of_posSemidef (hpsd s₂), htr s₁, htr s₂]
  linarith

/-- Strip the trivial `P.In bStartPort = reg Unit` factor from a block `M` and reorder to
`Bits n × (Bits n × E)` (`(qA, (qInbox, E))`). -/
def toABE {E : QSys}
    (M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ) :
    Matrix (Bits n × (Bits n × E)) (Bits n × (Bits n × E)) ℂ :=
  fun ⟨a, b, e⟩ ⟨a', b', e'⟩ => M ((e, ()), (a, b)) ((e', ()), (a', b'))

theorem toABE_posSemidef {E : QSys}
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) : (toABE n m k ℓ t M).PosSemidef :=
  hM.submatrix (fun p : Bits n × (Bits n × E) => ((p.2.2, ()), (p.1, p.2.1)))

theorem toABE_trace {E : QSys}
    (M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ) :
    letI := E.fintype
    (toABE n m k ℓ t M).trace = M.trace := by
  let _ := E.fintype
  simp only [Matrix.trace, Matrix.diag, toABE]
  have hL : ∑ p : Bits n × (Bits n × E), M ((p.2.2, ()), (p.1, p.2.1)) ((p.2.2, ()), (p.1, p.2.1)) =
      ∑ a : Bits n, ∑ b : Bits n, ∑ e : E, M ((e, ()), (a, b)) ((e, ()), (a, b)) := by
    simp only [Fintype.sum_prod_type]
  have hR : @Finset.sum (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
        (Qubits n ⊗ Qubits n) : QSys).carrier) ℂ _
        (@Finset.univ _ ((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
          (Qubits n ⊗ Qubits n)).fintype) (fun p => M p p) =
      ∑ e : E, ∑ a : Bits n, ∑ b : Bits n, M ((e, ()), (a, b)) ((e, ()), (a, b)) := by
    rw [sum_qsys_tensor]
    simp_rw [sum_qsys_tensor]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_qsys_fintype (Equiv.refl Unit), Fintype.sum_unique]
    rw [sum_qsys_fintype (Equiv.refl (Bits n))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_qsys_fintype (Equiv.refl (Bits n))]
    rfl
  rw [hL, hR]
  have hswap : ∀ a : Bits n,
      (∑ b : Bits n, ∑ e : E, M ((e, ()), (a, b)) ((e, ()), (a, b))) =
      ∑ e : E, ∑ b : Bits n, M ((e, ()), (a, b)) ((e, ()), (a, b)) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  exact Finset.sum_comm

/-- Hermitian version of `toABE` on `Bits n × (Bits n × E)`. -/
def toABEHerm {E : QSys}
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) : HermitianMat (Bits n × (Bits n × E)) ℂ :=
  ⟨toABE n m k ℓ t M, (toABE_posSemidef n m k ℓ t hM).isHermitian⟩

theorem toABEHerm_nonneg {E : QSys}
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ} (hM : M.PosSemidef) : 0 ≤ toABEHerm n m k ℓ t hM :=
  HermitianMat.zero_le_iff.mpr (toABE_posSemidef n m k ℓ t hM)

theorem toABEHerm_trace {E : QSys}
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ} (hM : M.PosSemidef) :
    letI := E.fintype
    (toABEHerm n m k ℓ t hM).trace = M.trace.re := by
  let _ := E.fintype
  rw [HermitianMat.trace_eq_re_trace]
  exact congrArg Complex.re (toABE_trace n m k ℓ t M)

/-- Entrywise formula for `postMeas ρ (bb84Kraus θ x)`. -/
theorem postMeas_bb84Kraus_apply {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (ρ : HermitianMat (Bits d × B) ℂ) (θ x : Bits d) (b b' : B) :
    (postMeas ρ (bb84Kraus θ x)).mat b b' =
      ∑ a₁ : Bits d, ∑ a₂ : Bits d,
        bm θ x a₁ * ρ.mat (a₁, b) (a₂, b') * star (bm θ x a₂) := by
  have hK : ∀ i j : Bits d, bb84Kraus θ x i j = if i = x then bm θ x j else 0 := fun i j => by
    simp only [bb84Kraus, Matrix.diagonal_mul, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [postMeas, HermitianMat.traceLeft_mat, HermitianMat.conj_apply_mat, Matrix.traceLeft,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, hK]
  rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [ha]) (by simp)]
  simp only [ite_true]
  have h1 : ∀ a₂ : Bits d,
      ∑ b₂ : B, (∑ a₁ : Bits d, ∑ b₁ : B,
          (bm θ x a₁ * if b = b₁ then 1 else 0) * ρ.mat (a₁, b₁) (a₂, b₂)) *
        star (bm θ x a₂ * if b' = b₂ then 1 else 0) =
      ∑ a₁ : Bits d, bm θ x a₁ * ρ.mat (a₁, b) (a₂, b') * star (bm θ x a₂) := fun a₂ => by
    rw [Finset.sum_eq_single b' (fun b₂ _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, mul_one]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_eq_single b (fun b₁ _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, mul_one]
  simp_rw [h1]
  exact Finset.sum_comm

private theorem mm_eprReset_emit {E : QSys} (s' : EPRState n m k ℓ t)
    (N : Matrix (E ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) : QSys) (E ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) : QSys) ℂ) :
    mm ((E ◁ (eprResetQ n ≫ (writeQ () none ⊗ₘ writeP s' (Qubits n ⊗ Qubits n)))) ≫
      (α_ E ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t))
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv) N =
      emitMat n m k ℓ t s' (fun e e' => N (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit))) := by
  let _ := E.fintype
  let _ := E.decEq
  let L : MatrixMap (E ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) ⊗
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) ℂ :=
    { toFun := fun M => emitMat n m k ℓ t s'
        (fun e e' => M (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit)))
      map_add' := fun M₁ M₂ => emitMat_add n m k ℓ t s' _ _
      map_smul' := fun c M => emitMat_smul n m k ℓ t s' c _ }
  suffices h : mm ((E ◁ (eprResetQ n ≫ (writeQ () none ⊗ₘ writeP s' (Qubits n ⊗ Qubits n)))) ≫
      (α_ E ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t))
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv) = L from
    congrArg (fun g => g N) h
  refine mm_ext fun ⟨e₁, ⟨⟨⟩, ⟨⟩⟩⟩ ⟨e₂, ⟨⟨⟩, ⟨⟩⟩⟩ => ?_
  set u1 : Matrix (𝟙_ QSys ⊗ 𝟙_ QSys : QSys) (𝟙_ QSys ⊗ 𝟙_ QSys : QSys) ℂ :=
    Matrix.single (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) 1
  have hsingle : Matrix.single (e₁, (PUnit.unit, PUnit.unit)) (e₂, (PUnit.unit, PUnit.unit)) (1 : ℂ) =
      (Matrix.single e₁ e₂ (1 : ℂ) : Matrix E E ℂ) ⊗ₖ u1 := by
    ext ⟨a, ⟨⟨⟩, ⟨⟩⟩⟩ ⟨b, ⟨⟨⟩, ⟨⟩⟩⟩
    simp [u1, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [mm_comp, LinearMap.comp_apply, mm_whiskerLeft, hsingle, MatrixMap.kron_map_of_kron_state]
  have hreset : mm (eprResetQ n ≫ (writeQ () none ⊗ₘ writeP s' (Qubits n ⊗ Qubits n))) u1 =
      (Matrix.single () () (1 : ℂ) : Matrix ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) _ ℂ) ⊗ₖ
      ((Matrix.single s' s' (1 : ℂ) : Matrix (AC.reg QSys (EPRState n m k ℓ t)) _ ℂ) ⊗ₖ
        ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
         (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))) := by
    have hu1 : u1 = (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩; simp [u1, Matrix.kroneckerMap_apply]
    have hvac : mm (vacuum n) (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) =
        Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) := by
      unfold vacuum
      erw [@QSys.prepare_map (Bits n) (Qubits n).fintype (Qubits n).decEq (zeroBits n)
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
      ext a b; simp [Matrix.single_apply]
    have hptU : mm (AC.Register.point (C := QSys) ()) (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) =
        Matrix.single () () (1 : ℂ) := by
      erw [@QSys.prepare_map Unit (AC.reg QSys Unit).fintype (AC.reg QSys Unit).decEq ()
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
      ext a b; simp
    have hptS : mm (AC.Register.point (C := QSys) s') (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) =
        Matrix.single s' s' (1 : ℂ) := by
      erw [@QSys.prepare_map (EPRState n m k ℓ t)
        (AC.reg QSys (EPRState n m k ℓ t)).fintype (AC.reg QSys (EPRState n m k ℓ t)).decEq s'
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
      ext a b; simp [Matrix.single_apply]
    have hsub1 : mm (λ_ (𝟙_ QSys)).inv (Matrix.single PUnit.unit PUnit.unit (1 : ℂ)) = u1 := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩; simp [u1, mm_leftUnitor_inv, MatrixMap.submatrix]
    have heprReset : mm (eprResetQ n) u1 =
        (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
        ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
         (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
      rw [eprResetQ, mm_whiskerLeft, hu1, MatrixMap.kron_map_of_kron_state]
      simp only [MatrixMap.id, LinearMap.id_apply, mm_comp, LinearMap.comp_apply]
      rw [hsub1, hu1, mm_tensorHom, MatrixMap.kron_map_of_kron_state, hvac]
      ext ⟨⟨⟩, a, b⟩ ⟨⟨⟩, a', b'⟩
      rcases eq_or_ne (zeroBits n) b with rfl | h1 <;> rcases eq_or_ne (zeroBits n) b' with rfl | h2 <;>
        rcases eq_or_ne (zeroBits n) a with rfl | h3 <;> rcases eq_or_ne (zeroBits n) a' with rfl | h4 <;>
        simp [Matrix.kroneckerMap_apply, *]
    rw [mm_comp, LinearMap.comp_apply, heprReset, mm_tensorHom, MatrixMap.kron_map_of_kron_state,
      writeQ_none, hptU]
    congr 1
    · ext ⟨⟩ ⟨⟩; simp
    · have hsubQ : mm (λ_ (Qubits n ⊗ Qubits n)).inv
          ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
           (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) =
          (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
          ((Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
           (Matrix.single (zeroBits n) (zeroBits n) (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
        ext ⟨⟨⟩, a, b⟩ ⟨⟨⟩, a', b'⟩
        simp [mm_leftUnitor_inv, MatrixMap.submatrix, Matrix.kroneckerMap_apply]
      dsimp only [writeP]
      rw [mm_comp, LinearMap.comp_apply, hsubQ, mm_whiskerRight,
        MatrixMap.kron_map_of_kron_state, hptS]
      ext ⟨s₁, a, b⟩ ⟨s₂, a', b'⟩
      simp [MatrixMap.id, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [hreset]
  ext ⟨⟨e, ⟨⟩⟩, ⟨s₁, ⟨a₁, b₁⟩⟩⟩ ⟨⟨e', ⟨⟩⟩, ⟨s₂, ⟨a₂, b₂⟩⟩⟩
  change (mm (α_ E ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t))
      (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv _) _ _ =
    emitMat n m k ℓ t s' (fun u v =>
      ((Matrix.single e₁ e₂ (1 : ℂ) : Matrix E E ℂ) ⊗ₖ u1) (u, (PUnit.unit, PUnit.unit)) (v, (PUnit.unit, PUnit.unit)))
      ((e, ()), (s₁, (a₁, b₁))) ((e', ()), (s₂, (a₂, b₂)))
  simp only [emitMat, mm_associator_inv, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.submatrix_apply, MatrixMap.id, LinearMap.id_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, u1, and_true]
  by_cases h : s₁ = s' ∧ s₂ = s' ∧ a₁ = zeroBits n ∧ b₁ = zeroBits n ∧ a₂ = zeroBits n ∧ b₂ = zeroBits n
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    by_cases he : e₁ = e ∧ e₂ = e' <;> simp [he]
  · have hnot : ¬ (s₁ = s' ∧ s₂ = s' ∧ (a₁, b₁) = (zeroBits n, zeroBits n) ∧
        (a₂, b₂) = (zeroBits n, zeroBits n)) := by
      rintro ⟨rfl, rfl, h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnot)]
    by_cases hss : s' = s₁ ∧ s' = s₂
    · rcases hss with ⟨rfl, rfl⟩
      by_cases ha : zeroBits n = a₁ ∧ zeroBits n = a₂
      · rcases ha with ⟨rfl, rfl⟩
        by_cases hb : zeroBits n = b₁ ∧ zeroBits n = b₂
        · rcases hb with ⟨rfl, rfl⟩; exact absurd ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h
        · simp [hb]
      · simp [ha]
    · simp [hss]

/-- Entrywise evaluation of `eprMeasAQ θ` followed by selecting classical outcome `x`. -/
private lemma mm_eprMeasAQ_select {E : QSys} (θ x : Bits n)
    (N : Matrix (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys)
      (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys) ℂ)
    (u u' : E) (b b' : Bits n) :
    (mm (α_ E (𝟙_ QSys) (Qubits n)).hom
      (select (L := E ⊗ 𝟙_ QSys) (R := Qubits n) x
        (mm ((E ◁ eprMeasAQ θ) ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ Qubits n)).inv) N)))
      (u, (PUnit.unit, b)) (u', (PUnit.unit, b')) =
    ∑ a₁ : Bits n, ∑ a₂ : Bits n,
      bm θ x a₁ * N (u, (PUnit.unit, (a₁, b))) (u', (PUnit.unit, (a₂, b'))) * star (bm θ x a₂) := by
  let _ := E.fintype
  let _ := E.decEq
  let L : MatrixMap (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys)
      (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys) ℂ :=
    { toFun := fun M p q =>
        ∑ a₁ : Bits n, ∑ a₂ : Bits n,
          bm θ x a₁ * M (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
            star (bm θ x a₂)
      map_add' := fun M₁ M₂ => by
        ext p q
        change (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * (M₁ + M₂) (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)) =
          (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * M₁ (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)) +
          (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * M₂ (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂))
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext p q
        change (∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * (c • M) (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)) =
          c * ∑ a₁ : Bits n, ∑ a₂ : Bits n,
            bm θ x a₁ * M (p.1, (PUnit.unit, (a₁, p.2.2))) (q.1, (PUnit.unit, (a₂, q.2.2))) *
              star (bm θ x a₂)
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring }
  have hlin :
      (mm (α_ E (𝟙_ QSys) (Qubits n)).hom ∘ₗ
        (select (L := E ⊗ 𝟙_ QSys) (R := Qubits n) x ∘ₗ
          mm ((E ◁ eprMeasAQ θ) ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ Qubits n)).inv))) = L := by
    refine mm_ext fun ⟨e₁, ⟨⟨⟩, ⟨a₁, b₁⟩⟩⟩ ⟨e₂, ⟨⟨⟩, ⟨a₂, b₂⟩⟩⟩ => ?_
    have hsingle : ∀ (dec : DecidableEq (E ⊗ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) : QSys).carrier),
        @Matrix.single _ _ _ dec dec _
          (e₁, ((PUnit.unit : (𝟙_ QSys).carrier), (a₁, b₁)))
          (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), (a₂, b₂))) (1 : ℂ) =
        (Matrix.single e₁ e₂ (1 : ℂ) : Matrix E.carrier E.carrier ℂ) ⊗ₖ
          ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)) ⊗ₖ
            ((Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
             (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))) := by
      intro dec
      ext ⟨e₀, ⟨⟨⟩, ⟨a₀, b₀⟩⟩⟩ ⟨e₀', ⟨⟨⟩, ⟨a₀', b₀'⟩⟩⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases h : e₁ = e₀ ∧ e₂ = e₀' ∧ a₁ = a₀ ∧ a₂ = a₀' ∧ b₁ = b₀ ∧ b₂ = b₀'
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp
      · have hne : ¬((e₁, ((PUnit.unit : (𝟙_ QSys).carrier), (a₁, b₁))) =
            (e₀, ((PUnit.unit : (𝟙_ QSys).carrier), (a₀, b₀))) ∧
            (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), (a₂, b₂))) =
            (e₀', ((PUnit.unit : (𝟙_ QSys).carrier), (a₀', b₀')))) := by
          rintro ⟨h1, h2⟩
          simp only [Prod.mk.injEq, true_and] at h1 h2
          exact h ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
        by_cases he : e₁ = e₀ ∧ e₂ = e₀'
        · by_cases ha : a₁ = a₀ ∧ a₂ = a₀'
          · by_cases hb : b₁ = b₀ ∧ b₂ = b₀'
            · exact absurd ⟨he.1, he.2, ha.1, ha.2, hb.1, hb.2⟩ h
            · simp [hb]
          · simp [ha]
        · simp [he]
    have hsub_u :
        MatrixMap.submatrix ℂ (Equiv.punitProd (Qubits n ⊗ Qubits n : QSys).carrier).symm
          ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)) ⊗ₖ
            ((Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
             (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ))) =
        (Matrix.single a₁ a₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ
          (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ) := by
      ext ⟨a₀, b₀⟩ ⟨a₀', b₀'⟩
      simp [MatrixMap.submatrix, Matrix.kroneckerMap_apply, Matrix.single_apply]
    simp only [LinearMap.comp_apply]
    rw [hsingle]
    rw [mm_comp, LinearMap.comp_apply, eprMeasAQ, mm_whiskerLeft, mm_comp, mm_comp,
      mm_whiskerRight, mm_leftUnitor_hom, mm_leftUnitor_inv]
    rw [MatrixMap.kron_map_of_kron_state]
    simp only [LinearMap.comp_apply, MatrixMap.id, LinearMap.id_apply, hsub_u]
    rw [MatrixMap.kron_map_of_kron_state]
    simp only [LinearMap.id_apply]
    ext ⟨e₀, ⟨⟨⟩, b₀⟩⟩ ⟨e₀', ⟨⟨⟩, b₀'⟩⟩
    -- Simplify LHS entry.
    simp only [mm_associator_hom, mm_associator_inv, select, MatrixMap.submatrix,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.punitProd_apply]
    -- Simplify RHS double sum.
    have hrhs_sum :
        (∑ c : Bits n, ∑ d : Bits n,
          bm θ x c *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                ((Matrix.single a₁ a₂ (1 : ℂ) c d) * (Matrix.single b₁ b₂ (1 : ℂ) b₀ b₀')))) *
            star (bm θ x d)) =
        bm θ x a₁ *
          ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
            ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
              ((Matrix.single a₁ a₂ (1 : ℂ) a₁ a₂) * (Matrix.single b₁ b₂ (1 : ℂ) b₀ b₀')))) *
          star (bm θ x a₂) := by
      trans (∑ d : Bits n,
          bm θ x a₁ *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                ((Matrix.single a₁ a₂ (1 : ℂ) a₁ d) * (Matrix.single b₁ b₂ (1 : ℂ) b₀ b₀')))) *
            star (bm θ x d))
      · exact Finset.sum_eq_single_of_mem a₁ (@Finset.mem_univ (Bits n) inferInstance a₁)
          fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Matrix.single_apply, hc.symm]
      · exact Finset.sum_eq_single_of_mem a₂ (@Finset.mem_univ (Bits n) inferInstance a₂)
          fun d _ hd => by simp [Matrix.single_apply, hd.symm]
    refine Eq.trans ?_ hrhs_sum.symm
    simp only [Matrix.single_apply, and_self, ↓reduceIte, one_mul]
    rw [measBB84, mm_hads]
    simp only [bu, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    have hsub : (Qubits n).fintype = (inferInstance : Fintype (Bits n)) := Subsingleton.elim _ _
    erw [hsub]
    erw [Finset.sum_eq_single a₂ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [and_true, mul_ite, mul_one, mul_zero]
    erw [Finset.sum_eq_single a₁ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [ite_true]
    by_cases he : e₁ = e₀ ∧ e₂ = e₀' <;> by_cases hb : b₁ = b₀ ∧ b₂ = b₀' <;>
      simp [he, hb] <;> ring
  exact congrArg (fun f => f N (u, (PUnit.unit, b)) (u', (PUnit.unit, b'))) hlin

/-- Entrywise evaluation of `eprMeasBQ θ'` followed by selecting classical outcome `y`. -/
private lemma mm_eprMeasBQ_select {E : QSys} (θ' y : Bits n)
    (N : Matrix (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys)
      (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys) ℂ)
    (e e' : E) :
    (mm (α_ E (𝟙_ QSys) (𝟙_ QSys)).hom
      (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys) y
        (mm ((E ◁ eprMeasBQ θ') ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys)).inv) N)))
      (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit)) =
    ∑ b₁ : Bits n, ∑ b₂ : Bits n,
      bm θ' y b₁ * N (e, (PUnit.unit, b₁)) (e', (PUnit.unit, b₂)) * star (bm θ' y b₂) := by
  let _ := E.fintype
  let _ := E.decEq
  let L : MatrixMap (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys)
      (E ⊗ 𝟙_ QSys ⊗ 𝟙_ QSys : QSys) ℂ :=
    { toFun := fun M p q =>
        ∑ b₁ : Bits n, ∑ b₂ : Bits n,
          bm θ' y b₁ * M (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)
      map_add' := fun M₁ M₂ => by
        ext p q
        change (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * (M₁ + M₂) (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)) =
          (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * M₁ (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)) +
          (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * M₂ (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂))
        simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext p q
        change (∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * (c • M) (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)) =
          c * ∑ b₁ : Bits n, ∑ b₂ : Bits n,
            bm θ' y b₁ * M (p.1, (PUnit.unit, b₁)) (q.1, (PUnit.unit, b₂)) * star (bm θ' y b₂)
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring }
  have hlin :
      (mm (α_ E (𝟙_ QSys) (𝟙_ QSys)).hom ∘ₗ
        (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys) y ∘ₗ
          mm ((E ◁ eprMeasBQ θ') ≫ (α_ E (𝟙_ QSys) (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys)).inv))) = L := by
    refine mm_ext fun ⟨e₁, ⟨⟨⟩, b₁⟩⟩ ⟨e₂, ⟨⟨⟩, b₂⟩⟩ => ?_
    have hsingle : ∀ (dec : DecidableEq (E ⊗ 𝟙_ QSys ⊗ Qubits n : QSys).carrier),
        @Matrix.single _ _ _ dec dec _
          (e₁, ((PUnit.unit : (𝟙_ QSys).carrier), b₁))
          (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), b₂)) (1 : ℂ) =
        (Matrix.single e₁ e₂ (1 : ℂ) : Matrix E.carrier E.carrier ℂ) ⊗ₖ
          ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)) ⊗ₖ
            (Matrix.single b₁ b₂ (1 : ℂ) : Matrix (Qubits n) (Qubits n) ℂ)) := by
      intro dec
      ext ⟨e₀, ⟨⟨⟩, b₀⟩⟩ ⟨e₀', ⟨⟨⟩, b₀'⟩⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases h : e₁ = e₀ ∧ e₂ = e₀' ∧ b₁ = b₀ ∧ b₂ = b₀'
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
      · have hne : ¬((e₁, ((PUnit.unit : (𝟙_ QSys).carrier), b₁)) =
            (e₀, ((PUnit.unit : (𝟙_ QSys).carrier), b₀)) ∧
            (e₂, ((PUnit.unit : (𝟙_ QSys).carrier), b₂)) =
            (e₀', ((PUnit.unit : (𝟙_ QSys).carrier), b₀'))) := by
          rintro ⟨h1, h2⟩
          simp only [Prod.mk.injEq, true_and] at h1 h2
          exact h ⟨h1.1, h2.1, h1.2, h2.2⟩
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
        by_cases he : e₁ = e₀ ∧ e₂ = e₀'
        · by_cases hb : b₁ = b₀ ∧ b₂ = b₀'
          · exact absurd ⟨he.1, he.2, hb.1, hb.2⟩ h
          · simp [hb]
        · simp [he]
    simp only [LinearMap.comp_apply]
    rw [hsingle]
    rw [mm_comp, LinearMap.comp_apply, eprMeasBQ, mm_whiskerLeft, mm_whiskerLeft, mm_comp,
      mm_rightUnitor_inv]
    rw [MatrixMap.kron_map_of_kron_state, MatrixMap.kron_map_of_kron_state]
    simp only [LinearMap.comp_apply, MatrixMap.id, LinearMap.id_apply]
    ext ⟨e₀, ⟨⟨⟩, ⟨⟩⟩⟩ ⟨e₀', ⟨⟨⟩, ⟨⟩⟩⟩
    simp only [mm_associator_hom, mm_associator_inv, select, MatrixMap.submatrix,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply]
    have hrhs_sum :
        (∑ c : Bits n, ∑ d : Bits n,
          bm θ' y c *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                (Matrix.single b₁ b₂ (1 : ℂ) c d))) *
            star (bm θ' y d)) =
        bm θ' y b₁ *
          ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
            ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
              (Matrix.single b₁ b₂ (1 : ℂ) b₁ b₂))) *
          star (bm θ' y b₂) := by
      trans (∑ d : Bits n,
          bm θ' y b₁ *
            ((Matrix.single e₁ e₂ (1 : ℂ) e₀ e₀') *
              ((Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ) PUnit.unit PUnit.unit) *
                (Matrix.single b₁ b₂ (1 : ℂ) b₁ d))) *
            star (bm θ' y d))
      · exact Finset.sum_eq_single_of_mem b₁ (@Finset.mem_univ (Bits n) inferInstance b₁)
          fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Matrix.single_apply, hc.symm]
      · exact Finset.sum_eq_single_of_mem b₂ (@Finset.mem_univ (Bits n) inferInstance b₂)
          fun d _ hd => by simp [Matrix.single_apply, hd.symm]
    refine Eq.trans ?_ hrhs_sum.symm
    simp only [Matrix.single_apply, and_self, ↓reduceIte, one_mul]
    rw [measBB84, mm_hads]
    simp only [bu, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    have hsub : (Qubits n).fintype = (inferInstance : Fintype (Bits n)) := Subsingleton.elim _ _
    erw [hsub]
    erw [Finset.sum_eq_single b₂ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [and_true, mul_ite, mul_one, mul_zero]
    erw [Finset.sum_eq_single b₁ (fun c _ hc => by simp [hc.symm]) (by simp)]
    simp only [ite_true]
    by_cases he : e₁ = e₀ ∧ e₂ = e₀' <;> simp [he] <;> ring
  exact congrArg (fun f => f N (e, (PUnit.unit, PUnit.unit)) (e', (PUnit.unit, PUnit.unit))) hlin

/-- Matrix evaluation of the two-measurement suffix of `B.Start` when `s.taken = true`. -/
private theorem mm_eval_measAB {E : QSys}
    {M : Matrix (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys)
      (((E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t)) ⊗
      (Qubits n ⊗ Qubits n)) : QSys) ℂ}
    (hM : M.PosSemidef) (θ θ' : Bits n) (g : Bits n → Bits n → EPRState n m k ℓ t) :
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
      .meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
      .meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
      .map (eprResetQ n) <| .pure ((), g x y)
    mm (((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))) ≫
        (E ◁ (p.eval fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫
        (α_ E ((PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t))
          (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))).inv)
      (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) () (mm f1 M)) =
    ∑ x : Bits n, ∑ y : Bits n,
      emitMat n m k ℓ t (g x y)
        (postMeas (postMeas (toABEHerm n m k ℓ t hM) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
  let _ := E.fintype
  let _ := E.decEq
  intro f0 f1 p
  -- Step 1: Simplify the input matrix on `E ⊗ (𝟙 ⊗ (Qubits n ⊗ Qubits n))`.
  set N0 := mm ((ρ_ E).hom ▷ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)))
      (select (L := E ⊗ 𝟙_ QSys) (R := 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n)) () (mm f1 M))
  have hN0 : ∀ (e e' : E) (a b a' b' : Bits n),
      N0 (e, (PUnit.unit, (a, b))) (e', (PUnit.unit, (a', b'))) =
        M ((e, ()), (a, b)) ((e', ()), (a', b')) := by
    intro e e' a b a' b'
    simp only [N0, f1, f0, MonoidalCategory.whiskerLeft_comp, packQIso, Iso.symm_hom, mm_comp,
      LinearMap.comp_apply, mm_whiskerRight, mm_whiskerLeft, mm_associator_hom, mm_associator_inv,
      mm_rightUnitor_hom, mm_rightUnitor_inv, mm_leftUnitor_inv, select, kron_id_submatrix,
      kron_submatrix_id]
    simp only [MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply]
    rfl
  -- Step 2: Expand `p.eval` (`meas` A, then `meas` B, then `eprResetQ`).
  rw [mm_comp, LinearMap.comp_apply]
  change mm ((E ◁ (p.eval fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n))) ≫ _) N0 = _
  simp only [p, HProg.eval_meas, HProg.eval_map, HProg.eval_pure]
  rw [AC.Register.whiskerLeft_case, AC.Register.case_comp, register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun x _ => ?_
  -- For fixed `x : Bits n`, expand the second measurement (`eprMeasBQ θ'`).
  rw [AC.Register.whiskerLeft_case, AC.Register.comp_case, AC.Register.case_comp, register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun y _ => ?_
  -- Apply `mm_eprReset_emit` at the leaf.
  rw [Category.assoc, mm_comp, LinearMap.comp_apply, mm_eprReset_emit]
  congr 1
  ext e e'
  -- Step 3: Evaluate both measurements via `mm_eprMeasBQ_select` and `mm_eprMeasAQ_select`.
  rw [mm_comp, LinearMap.comp_apply, mm_eprMeasBQ_select, postMeas_bb84Kraus_apply]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  rw [mm_eprMeasAQ_select, postMeas_bb84Kraus_apply]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [hN0]
  rfl

/-- Matrix evaluation of the discard-A + measure-B suffix of `B.Start` when `s.taken = false`. -/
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
      emitMat n m k ℓ t (g y)
        (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).mat := by
  let _ := E.fintype
  let _ := E.decEq
  intro f0 f1 p
  -- Factor `eprDiscardAMeasBQ θ'` as `(E ◁ (𝟙 ◁ discardA))` followed by `eprMeasBQ θ'`.
  -- Since `discardA = ∑ x, proj_Z x`, we obtain the exact same formula by summing `mm_eval_measAB`
  -- over `x` in the computational basis `θ = 0ⁿ`!
  have hdisc : eprDiscardAMeasBQ θ' =
      AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
        (eprMeasAQ (zeroBits n)) (fun _ => eprMeasBQ θ') := by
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
    have hbm0 : measBB84 (zeroBits n) = 𝟙 (Qubits n) := by
      apply QSys.hom_ext
      change mm (hads (zeroBits n)) = mm (𝟙 (Qubits n))
      refine LinearMap.ext fun X => ?_
      rw [mm_hads, mm_id]
      have h1 : (bu (zeroBits n)).val = (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
        ext u v
        simp only [bu, bm, zeroBits, bmat, Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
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
  -- Now substitute `hdisc` and apply `mm_eval_measAB` with `θ = zeroBits n`!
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
      (HProg.meas (Bits n) inferInstance (eprMeasAQ (zeroBits n)) fun _ =>
       HProg.meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
       HProg.map (eprResetQ n) <| HProg.pure ((), g y)).eval
        (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (Qubits n ⊗ Qubits n)) := by
    simp only [p, HProg.eval_meas, HProg.eval_map, HProg.eval_pure]
    rw [hdisc, hcase_case]
  rw [hp_eq, mm_eval_measAB n m k ℓ t hM (zeroBits n) θ' (fun _ y => g y)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum_emit : ∀ (F : Bits n → Matrix E E ℂ),
      ∑ x : Bits n, emitMat n m k ℓ t (g y) (F x) =
        emitMat n m k ℓ t (g y) (∑ x : Bits n, F x) := fun F => by
    ext p₁ p₂
    simp only [Matrix.sum_apply, emitMat]
    split_ifs <;> simp
  rw [hsum_emit]
  congr 1
  have hsum_pm : (∑ x : Bits n,
      (postMeas (postMeas (toABEHerm n m k ℓ t hM) (bb84Kraus (zeroBits n) x))
        (bb84Kraus θ' y)).mat) =
      (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).mat := by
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
    rw [hlin, sum_postMeas_eq_traceLeft _ _ (bb84Kraus_sum_one (zeroBits n))]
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
`s.ready = true`, `s.measured = false`, `s.taken = true`. -/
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
          emitMat n m k ℓ t (finishEPRState mode s x θ π pa au θ' y kIdeal)
            (postMeas (postMeas (toABEHerm n m k ℓ t hM) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat := by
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
  simp only [hready, hmeas, htaken, Bool.not_false, Bool.and_self, ↓reduceIte, HProg.eval_draw]
  conv_lhs =>
    rw [mm_bStart_draw]
    arg 2; arg 2; ext θ; rw [mm_bStart_draw]
    arg 2; arg 2; ext π; rw [mm_bStart_draw]
    arg 2; arg 2; ext pa; rw [mm_bStart_draw]
    arg 2; arg 2; ext au; rw [mm_bStart_draw]
    arg 2; arg 2; ext θ'; rw [mm_bStart_draw]
    arg 2; arg 2; ext kIdeal; rw [mm_eval_measAB n m k ℓ t hM]
  simp only [← Finset.smul_sum, smul_smul]
  congr 1
  push_cast
  simp only [_root_.mul_inv_rev]
  ring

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
          emitMat n m k ℓ t (finishEPRState mode s x θ π pa au θ' y kIdeal)
            (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).mat := by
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
  -- Push trace norm inside all 8 sums.
  have htri : (∑ x : Bits n, ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ,
      ∑ au : Seed m t, ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n,
        (emitMat n m k ℓ t (finishEPRState .mid s x θ π pa au θ' y kIdeal)
          (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).mat -
         emitMat n m k ℓ t (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
          (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).mat)).traceNorm ≤
      ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
        ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n, ∑ x : Bits n,
          if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
            2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace
          else 0 := by
    calc _ ≤ ∑ x : Bits n, ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ,
              ∑ au : Seed m t, ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n,
                (emitMat n m k ℓ t (finishEPRState .mid s x θ π pa au θ' y kIdeal)
                  (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).mat -
                 emitMat n m k ℓ t (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
                  (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).mat).traceNorm := by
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
                2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace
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
              have hpm_nn : 0 ≤ postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y) :=
                postMeas_nonneg (traceLeft_nonneg (toABEHerm_nonneg n m k ℓ t hM)) _
              have hpm_psd := HermitianMat.zero_le_iff.mp hpm_nn
              have htr := HermitianMat.trace_eq_re_trace
                (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y))
              rw [htr]
              exact traceNorm_emitMat_sub_le n m k ℓ t _ _ hpm_psd
      _ = ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
            ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n, ∑ x : Bits n,
              if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
                2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace
              else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun pa _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun au _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun θ' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kIdeal _ => ?_
            exact Finset.sum_comm
  -- For each fixed `(θ, π, pa, au, θ', kIdeal, y)`, bound the inner sum over `x` by `2^{-k} * |Bits n| * 2 * tr`.
  have hinner : ∀ (θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t)
      (θ' : Bits n) (y : Bits n),
      (∑ x : Bits n,
        if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
          2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace
        else 0) ≤
      (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
        (2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace) := by
    intro θ π pa au θ' y
    set tr : ℝ := (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace
    have htr_nn : 0 ≤ tr := HermitianMat.trace_nonneg
      (postMeas_nonneg (traceLeft_nonneg (toABEHerm_nonneg n m k ℓ t hM)) _)
    cases hs : sift m k θ θ' with
    | none =>
      have h0 : ∀ x : Bits n, (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false :=
        fun x => by simp [aliceMsg, bobFinish, hs]
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      positivity
    | some p =>
      have hinj : Function.Injective (fun j : Fin k => p (testIdx π j)) :=
        (sift_injective hs).comp (π.1.orderEmbOfFin π.2).injective
      have hcard := card_filter_comp_eq (fun j => p (testIdx π j)) hinj (testBits y p π)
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
  -- Sum over all remaining indices using `∑ y, tr = M.trace.re`.
  have hsum_y : ∀ θ' : Bits n,
      ∑ y : Bits n, (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace =
        M.trace.re := fun θ' => by
    rw [sum_trace_postMeas _ _ (bb84Kraus_sum_one θ'), HermitianMat.traceLeft_trace,
      toABEHerm_trace n m k ℓ t hM]
  have htot : (∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
      ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ y : Bits n, ∑ x : Bits n,
        if (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 then
          2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace
        else 0) ≤
      (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
        (Fintype.card (Bits n) : ℝ) * (Fintype.card (TestSet m k) : ℝ) *
        (Fintype.card (Seed m ℓ) : ℝ) * (Fintype.card (Seed m t) : ℝ) *
        (Fintype.card (Bits n) : ℝ) * (Fintype.card (Bits ℓ) : ℝ) *
        (2 * M.trace.re) := by
    calc _ ≤ ∑ _θ : Bits n, ∑ _π : TestSet m k, ∑ _pa : Seed m ℓ, ∑ _au : Seed m t,
              ∑ θ' : Bits n, ∑ _kIdeal : Bits ℓ, ∑ y : Bits n,
                (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
                  (2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace) :=
            Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun π _ =>
              Finset.sum_le_sum fun pa _ => Finset.sum_le_sum fun au _ =>
              Finset.sum_le_sum fun θ' _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun y _ => hinner θ π pa au θ' y
      _ = _ := by
            have hy : ∀ θ' : Bits n,
                ∑ y : Bits n, (2 : ℝ) ^ (-(k : ℤ)) * (Fintype.card (Bits n) : ℝ) *
                  (2 * (postMeas (toABEHerm n m k ℓ t hM).traceLeft (bb84Kraus θ' y)).trace) =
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

/-! ## Case A (`taken = true`): reduction to `ACQuantum.tl17_single_shot` -/

section CaseA

variable (n m k ℓ t : ℕ)

/-- Reorder `Bits n × (Bits n × E)` along `splitSift hp` into
`(Bits (n - (m + k)) × Bits (n - (m + k))) × (Bits (m + k) × (Bits (m + k) × E))`
so that `traceLeft` traces out the non-sifted qubits of both Alice and Bob. -/
def siftReorderEquiv {p : Fin (m + k) → Fin n} (hp : Function.Injective p) (E : Type) :
    (Bits n × (Bits n × E)) ≃
      ((Bits (n - (m + k)) × Bits (n - (m + k))) × (Bits (m + k) × (Bits (m + k) × E))) where
  toFun q :=
    let a := splitSift hp q.1
    let b := splitSift hp q.2.1
    ((a.2, b.2), (a.1, (b.1, q.2.2)))
  invFun r :=
    ((splitSift hp).symm (r.2.1, r.1.1), ((splitSift hp).symm (r.2.2.1, r.1.2), r.2.2.2))
  left_inv q := by simp
  right_inv r := by simp

/-- Reduced state on the `m + k` sifted qubits of Alice and Bob beside `E`, obtained by tracing out
the `n - (m + k)` non-sifted qubits. -/
def reduceToSifted {p : Fin (m + k) → Fin n} (hp : Function.Injective p) {E : Type}
    [Fintype E] [DecidableEq E]
    (ρ : HermitianMat (Bits n × (Bits n × E)) ℂ) :
    HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ :=
  (ρ.reindex (siftReorderEquiv n m k hp E)).traceLeft

theorem reduceToSifted_nonneg {p : Fin (m + k) → Fin n} (hp : Function.Injective p) {E : Type}
    [Fintype E] [DecidableEq E]
    {ρ : HermitianMat (Bits n × (Bits n × E)) ℂ} (hρ : 0 ≤ ρ) :
    0 ≤ reduceToSifted n m k hp ρ :=
  traceLeft_nonneg ((reindex_nonneg_iff _).mpr hρ)

theorem reduceToSifted_trace {p : Fin (m + k) → Fin n} (hp : Function.Injective p) {E : Type}
    [Fintype E] [DecidableEq E]
    (ρ : HermitianMat (Bits n × (Bits n × E)) ℂ) :
    (reduceToSifted n m k hp ρ).trace = ρ.trace := by
  rw [reduceToSifted, HermitianMat.traceLeft_trace, HermitianMat.trace_reindex]

private theorem bm_orth (d : ℕ) (η a₁ a₂ : Bits d) :
    ∑ z : Bits d, bm η z a₁ * star (bm η z a₂) = if a₁ = a₂ then 1 else 0 := by
  have hu := congrFun (congrFun (bm_mul_conjTranspose_canon η) a₁) a₂
  have hsym : ∀ u v, bm η u v = star (bm η v u) := fun u v => by
    have h := congrFun (congrFun (bm_conjTranspose η) u) v
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hreal : ∀ u v, star (bm η u v) = bm η u v := fun u v => by
    simp only [bm, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases η i <;> cases u i <;> cases v i <;> simp [bmat, hm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
  rw [← hu]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hsym z a₁, hsym z a₂, star_star, hreal a₁ z, hreal a₂ z]

private def traceOutLeft {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    {B : Type} [Fintype B] [DecidableEq B]
    (ρ : HermitianMat (Bits n × B) ℂ) : HermitianMat (Bits (m + k) × B) ℂ :=
  let e : (Bits n × B) ≃ (Bits (n - (m + k)) × (Bits (m + k) × B)) :=
    { toFun := fun q => ((splitSift hp q.1).2, ((splitSift hp q.1).1, q.2))
      invFun := fun r => ((splitSift hp).symm (r.2.1, r.1), r.2.2)
      left_inv := fun q => by simp
      right_inv := fun r => by simp }
  (ρ.reindex e).traceLeft

private theorem sum_postMeas_splitSift {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    {B : Type} [Fintype B] [DecidableEq B]
    (ρ : HermitianMat (Bits n × B) ℂ)
    (θ_in : Bits (m + k)) (θ_out : Bits (n - (m + k))) (x_in : Bits (m + k)) :
    ∑ x_out : Bits (n - (m + k)),
      postMeas ρ (bb84Kraus ((splitSift hp).symm (θ_in, θ_out))
        ((splitSift hp).symm (x_in, x_out))) =
    postMeas (traceOutLeft n m k hp ρ) (bb84Kraus θ_in x_in) := by
  set θ := (splitSift hp).symm (θ_in, θ_out)
  have hθ : splitSift hp θ = (θ_in, θ_out) := (splitSift hp).apply_symm_apply _
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  ext b b'
  rw [Matrix.sum_apply, postMeas_bb84Kraus_apply]
  simp_rw [postMeas_bb84Kraus_apply]
  have hsplit : ∀ x_out : Bits (n - (m + k)),
      (∑ a₁ : Bits n, ∑ a₂ : Bits n,
        bm θ ((splitSift hp).symm (x_in, x_out)) a₁ * ρ.mat (a₁, b) (a₂, b') *
          star (bm θ ((splitSift hp).symm (x_in, x_out)) a₂)) =
      ∑ a₁_in : Bits (m + k), ∑ a₂_in : Bits (m + k),
        ∑ a₁_out : Bits (n - (m + k)), ∑ a₂_out : Bits (n - (m + k)),
          (bm θ_out x_out a₁_out * star (bm θ_out x_out a₂_out)) *
            (bm θ_in x_in a₁_in *
              ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
                    ((splitSift hp).symm (a₂_in, a₂_out), b') *
              star (bm θ_in x_in a₂_in)) := by
    intro x_out
    rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁_in _ => ?_
    have h2 : ∀ a₁_out : Bits (n - (m + k)),
        (∑ a₂ : Bits n,
          bm θ ((splitSift hp).symm (x_in, x_out)) ((splitSift hp).symm (a₁_in, a₁_out)) *
            ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b) (a₂, b') *
            star (bm θ ((splitSift hp).symm (x_in, x_out)) a₂)) =
        ∑ a₂_in : Bits (m + k), ∑ a₂_out : Bits (n - (m + k)),
          (bm θ_out x_out a₁_out * star (bm θ_out x_out a₂_out)) *
            (bm θ_in x_in a₁_in *
              ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
                    ((splitSift hp).symm (a₂_in, a₂_out), b') *
              star (bm θ_in x_in a₂_in)) := by
      intro a₁_out
      rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂_in _ => Finset.sum_congr rfl fun a₂_out _ => ?_
      have ha1 := bm_splitSift hp θ ((splitSift hp).symm (x_in, x_out)) ((splitSift hp).symm (a₁_in, a₁_out))
      have ha2 := bm_splitSift hp θ ((splitSift hp).symm (x_in, x_out)) ((splitSift hp).symm (a₂_in, a₂_out))
      simp only [hθ, Equiv.apply_symm_apply] at ha1 ha2
      rw [ha1, ha2, star_mul']
      ring
    simp_rw [h2]
    exact Finset.sum_comm
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁_in _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂_in _ => ?_
  rw [Finset.sum_comm]
  have hcol : ∀ a₁_out : Bits (n - (m + k)),
      (∑ x_out : Bits (n - (m + k)), ∑ a₂_out : Bits (n - (m + k)),
        (bm θ_out x_out a₁_out * star (bm θ_out x_out a₂_out)) *
          (bm θ_in x_in a₁_in *
            ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
                  ((splitSift hp).symm (a₂_in, a₂_out), b') *
            star (bm θ_in x_in a₂_in))) =
      bm θ_in x_in a₁_in *
        ρ.mat ((splitSift hp).symm (a₁_in, a₁_out), b)
              ((splitSift hp).symm (a₂_in, a₁_out), b') *
        star (bm θ_in x_in a₂_in) := by
    intro a₁_out
    rw [Finset.sum_comm, Finset.sum_eq_single a₁_out]
    · rw [← Finset.sum_mul, bm_orth]; simp
    · intro a₂_out _ ha
      rw [← Finset.sum_mul, bm_orth, ite_eq_right_iff.mpr (fun h => absurd h.symm ha), zero_mul]
    · simp
  simp_rw [hcol]
  simp only [traceOutLeft, HermitianMat.traceLeft_mat, HermitianMat.mat_reindex, Matrix.traceLeft,
    Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk]
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Summing post-measurement states over the non-sifted outcomes `(x_out, y_out)` equals
`measBlock` on the reduced sifted state `reduceToSifted hp ρ`, independently of `(θ_out, θ'_out)`! -/
theorem sum_postMeas_sift_eq_measBlock {p : Fin (m + k) → Fin n} (hp : Function.Injective p)
    {E : Type} [Fintype E] [DecidableEq E]
    (ρ : HermitianMat (Bits n × (Bits n × E)) ℂ)
    (θ_in : Bits (m + k)) (θ_out θ'_out : Bits (n - (m + k)))
    (x_in y_in : Bits (m + k)) :
    ∑ x_out : Bits (n - (m + k)), ∑ y_out : Bits (n - (m + k)),
      postMeas (postMeas ρ
        (bb84Kraus ((splitSift hp).symm (θ_in, θ_out)) ((splitSift hp).symm (x_in, x_out))))
        (bb84Kraus ((splitSift hp).symm (θ_in, θ'_out)) ((splitSift hp).symm (y_in, y_out))) =
      measBlock (reduceToSifted n m k hp ρ) θ_in x_in y_in := by
  have hlin : ∀ (F : Bits (n - (m + k)) → HermitianMat (Bits n × E) ℂ)
      (K : Matrix (Bits n) (Bits n) ℂ),
      ∑ x_out : Bits (n - (m + k)), postMeas (F x_out) K =
        postMeas (∑ x_out : Bits (n - (m + k)), F x_out) K := fun F K => by
    apply HermitianMat.ext
    simp only [postMeas, HermitianMat.mat_finset_sum, HermitianMat.traceLeft_mat,
      HermitianMat.conj_apply_mat, Matrix.sum_mul, Matrix.mul_sum, Matrix.traceLeft]
    ext e e'
    simp only [Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_comm
  rw [Finset.sum_comm]
  simp_rw [hlin, sum_postMeas_splitSift n m k hp ρ θ_in θ_out x_in]
  rw [sum_postMeas_splitSift n m k hp _ θ_in θ'_out y_in]
  dsimp only [measBlock]
  congr 1
  apply HermitianMat.ext
  ext b₁ b₂
  simp only [traceOutLeft, reduceToSifted, postMeas_bb84Kraus_apply, HermitianMat.traceLeft_mat,
    HermitianMat.mat_reindex, Matrix.traceLeft, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, siftReorderEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁_in _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂_in _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
  congr 1; congr 1
  exact Finset.sum_comm

/-- Equivalence moving `(S_epr × Bits n)` behind the two `Bits (m + k)` registers into `E_big`. -/
def packSEEquiv (E : Type) :
    ((EPRState n m k ℓ t × Bits n) × (Bits (m + k) × (Bits (m + k) × E))) ≃
      (Bits (m + k) × (Bits (m + k) × ((EPRState n m k ℓ t × Bits n) × E))) where
  toFun p := (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
  invFun q := (q.2.2.1, (q.1, (q.2.1, q.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `measBlock` commutes with packing a block-diagonal classical index `se` into `E`. -/
theorem measBlock_packSE {E : Type} [Fintype E] [DecidableEq E]
    (B : EPRState n m k ℓ t × Bits n → HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ)
    (θ x y : Bits (m + k)) :
    measBlock ((cq B).reindex (packSEEquiv n m k ℓ t E)) θ x y =
      cq fun se => measBlock (B se) θ x y := by
  apply HermitianMat.ext
  ext ⟨se₁, e₁⟩ ⟨se₂, e₂⟩
  simp only [measBlock, postMeas_bb84Kraus_apply, cq, HermitianMat.mat_reindex,
    HermitianMat.mat_finset_sum, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
    Matrix.reindex_apply, Matrix.submatrix_apply, packSEEquiv, Equiv.coe_fn_symm_mk,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hse : se₁ = se₂
  · subst hse
    rw [Finset.sum_eq_single se₁ (fun se _ h => by simp [Ne.symm h]) (by simp)]
    simp only [ite_true, map_one, one_mul]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    congr 1; congr 1
    rw [Finset.sum_eq_single se₁ (fun se _ h => by simp [Ne.symm h]) (by simp)]
    simp
  · simp [hse]

/-- Classical index type of `ρ_real au` and `ρ_ideal au` in `tl17_single_shot`. -/
abbrev TL17Cl (n m k ℓ t : ℕ) :=
  Bits ℓ × (Seed m ℓ × (Bits t × (Bits (m + k) × (TestChoice m k × (Bits k × (EPRState n m k ℓ t × Bits n))))))

local instance instDecEqTL17Cl (n m k ℓ t : ℕ) : DecidableEq (TL17Cl n m k ℓ t) := by
  haveI : DecidableEq (EPRState n m k ℓ t × Bits n) := instDecidableEqProd
  haveI : DecidableEq (TL17Pub m k (Bits t) (EPRState n m k ℓ t × Bits n)) := inferInstance
  haveI : DecidableEq (Seed m ℓ × TL17Pub m k (Bits t) (EPRState n m k ℓ t × Bits n)) :=
    instDecidableEqProd
  exact instDecidableEqProd

/-- Reassociate `Bits ℓ × (Seed m ℓ × TL17Pub m k (Bits t) ((EPRState × Bits n) × E))`
into `TL17Cl × E`. -/
def tl17SplitEquiv (E : Type) :
    (Bits ℓ × (Seed m ℓ × TL17Pub m k (Bits t) ((EPRState n m k ℓ t × Bits n) × E))) ≃
      (TL17Cl n m k ℓ t × E) where
  toFun p := ((p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1, (p.2.2.2.2.2.1, p.2.2.2.2.2.2.1)))))),
    p.2.2.2.2.2.2.2)
  invFun q := (q.1.1, (q.1.2.1, (q.1.2.2.1, (q.1.2.2.2.1, (q.1.2.2.2.2.1,
    (q.1.2.2.2.2.2.1, (q.1.2.2.2.2.2.2, q.2)))))))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Output `EPRState` reconstructed by the post-processing CPTP map `postProcCPTP au` from a
classical tuple `c : TL17Cl` and a sampled non-sifted basis string `θ_out : Bits (n - (m + k))`. -/
def postProcState (au : Seed m t) (c : TL17Cl n m k ℓ t) (θ_out : Bits (n - (m + k))) :
    EPRState n m k ℓ t :=
  let (k_out, pa, tag, θ_in, π, x_test, s, eqMask') := c
  match h : siftMask m k eqMask' with
  | none => defaultEPRState n m k ℓ t
  | some p =>
    let hp : Function.Injective p := siftMask_injective h
    let θ : Bits n := (splitSift hp).symm (θ_in, θ_out)
    let θ' : Bits n := fun i => if eqMask' i then θ i else !θ i
    let msg : AliceMsg n m k ℓ t := (θ, π, x_test, pa, au, tag)
    { s with
      pubMsg := msg, bobBases := θ', pass := true, keyOut := some k_out,
      lateX := zeroBits n, lateθ := zeroBits n, measured := true }

/-- Kraus operator projecting onto classical record `c : TL17Cl` and emitting `s' : EPRState`
scaled by `1 / √(2^{n - (m + k)})`. -/
def postProcKraus {E : QSys} (c : TL17Cl n m k ℓ t) (s' : EPRState n m k ℓ t) :
    Matrix (((E ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) ⊗
      (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys)
      (TL17Cl n m k ℓ t × E) ℂ :=
  letI := E.decEq
  fun p q =>
    if q.1 = c ∧ p.1.1 = q.2 ∧ p.2.1 = s' ∧ p.2.2 = (zeroBits n, zeroBits n) then
      (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ)
    else 0

/-- CPTP post-processing map `TL17Cl × E ⟶ OutE` reconstructing `(pubMsg, bobBases, pass, keyOut)`
by sampling `θ_out` uniformly on the non-sifted positions. -/
def postProcCPTP {E : QSys} (au : Seed m t) :
    letI := E.fintype
    letI := E.decEq
    CPTPMap (TL17Cl n m k ℓ t × E)
      (((E ⊗ (PostI n m k ℓ t).iface.Out (bStartPort n m k ℓ t)) ⊗
        (AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n))) : QSys) :=
  letI := E.fintype
  letI := E.decEq
  { toLinearMap :=
      ∑ c : TL17Cl n m k ℓ t, ∑ θ_out : Bits (n - (m + k)),
        MatrixMap.conj (postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t au c θ_out))
    cp :=
      MatrixMap.IsCompletelyPositive.finset_sum fun c =>
        MatrixMap.IsCompletelyPositive.finset_sum fun θ_out =>
          MatrixMap.conj_isCompletelyPositive _
    TP := fun M => by
      have hpos : (0 : ℝ) < (Fintype.card (Bits (n - (m + k))) : ℝ) := by positivity
      have hsq : (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) *
          star (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) =
          (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hpos.le]
      simp only [LinearMap.sum_apply, Matrix.trace_sum]
      have hterm : ∀ (c : TL17Cl n m k ℓ t) (s' : EPRState n m k ℓ t),
          (MatrixMap.conj (postProcKraus n m k ℓ t (E := E) c s') M).trace =
            (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ e : E, M (c, e) (c, e) := by
        intro c s'
        change (postProcKraus n m k ℓ t (E := E) c s' * M *
          (postProcKraus n m k ℓ t (E := E) c s')ᴴ).trace = _
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          postProcKraus]
        rw [sum_qsys_tensor]
        simp_rw [sum_qsys_tensor]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        erw [Finset.sum_eq_single () (fun u _ hu => absurd (Subsingleton.elim u ()) hu) (by simp)]
        rw [sum_qsys_id (Q := AC.reg QSys (EPRState n m k ℓ t))]
        erw [Finset.sum_eq_single s' (fun s₀ _ hs => by
          rw [sum_qsys_id (Q := Qubits n)]
          exact Finset.sum_eq_zero fun _ _ => by
            rw [sum_qsys_id (Q := Qubits n)]
            exact Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hs]) (by simp)]
        rw [sum_qsys_id (Q := Qubits n)]
        erw [Finset.sum_eq_single (zeroBits n) (fun a _ ha => by
          rw [sum_qsys_id (Q := Qubits n)]
          exact Finset.sum_eq_zero fun x _ =>
            Finset.sum_eq_zero fun _ _ => by
              have hne : (a, x) ≠ (zeroBits n, zeroBits n) := fun h => ha (congrArg Prod.fst h)
              simp [hne]) (by simp)]
        rw [sum_qsys_id (Q := Qubits n)]
        erw [Finset.sum_eq_single (zeroBits n) (fun b _ hb =>
          Finset.sum_eq_zero fun _ _ => by
            have hne : (zeroBits n, b) ≠ (zeroBits n, zeroBits n) := fun h => hb (congrArg Prod.snd h)
            simp [hne]) (by simp)]
        erw [Finset.sum_eq_single (c, e) (fun p _ hp => by
          have hne : ¬ (p.1 = c ∧ e = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2.symm)
          simp [hne]) (by simp)]
        erw [Finset.sum_eq_single (c, e) (fun p _ hp => by
          have hne : ¬ (p.1 = c ∧ e = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2.symm)
          simp [hne]) (by simp)]
        simp only [ite_true, and_self]
        rw [mul_right_comm, hsq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      have h1 : (Fintype.card (Bits (n - (m + k))) : ℂ) *
          (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
          Complex.ofReal_one]
      simp only [h1, one_mul, Matrix.trace, Matrix.diag]
      exact (Fintype.sum_prod_type (α₁ := TL17Cl n m k ℓ t) (α₂ := E) (fun p => M p p)).symm }

/-- Action of `postProcCPTP au` on a classical-quantum matrix `cq B` (reindexed to `TL17Cl × E`). -/
theorem postProcCPTP_apply_cq {E : QSys} (au : Seed m t)
    (B : TL17Cl n m k ℓ t → Matrix E E ℂ) :
    letI := E.fintype
    letI := E.decEq
    (postProcCPTP n m k ℓ t (E := E) au).map
      (fun ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ => if c₁ = c₂ then B c₁ e₁ e₂ else 0) =
    ∑ c : TL17Cl n m k ℓ t, ∑ θ_out : Bits (n - (m + k)),
      (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
        emitMat n m k ℓ t (postProcState n m k ℓ t au c θ_out) (B c) := by
  let _ := E.fintype
  let _ := E.decEq
  have hpos : (0 : ℝ) < (Fintype.card (Bits (n - (m + k))) : ℝ) := by positivity
  have hsq : (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le]
  let M : Matrix (TL17Cl n m k ℓ t × E) (TL17Cl n m k ℓ t × E) ℂ :=
    fun ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ => if c₁ = c₂ then B c₁ e₁ e₂ else 0
  have hmap : (postProcCPTP n m k ℓ t (E := E) au).map M =
      ∑ c : TL17Cl n m k ℓ t, ∑ θ_out : Bits (n - (m + k)),
        postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t au c θ_out) * M *
          (postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t au c θ_out))ᴴ := by
    change (∑ c : TL17Cl n m k ℓ t, ∑ θ_out : Bits (n - (m + k)),
      MatrixMap.conj (postProcKraus n m k ℓ t (E := E) c (postProcState n m k ℓ t au c θ_out))) M = _
    simp only [LinearMap.sum_apply, MatrixMap.conj_apply]
  change (postProcCPTP n m k ℓ t (E := E) au).map M = _
  rw [hmap]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun θ_out _ => ?_
  set s' := postProcState n m k ℓ t au c θ_out
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, postProcKraus,
    Matrix.smul_apply, smul_eq_mul, emitMat]
  by_cases h1 : p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
  · by_cases h2 : p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)
    · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ite_true]
      erw [Finset.sum_eq_single (c, p₂.1.1) (fun p _ hp => by
        have hne : ¬ (p.1 = c ∧ p₂.1.1 = p.2) := fun ⟨ha, hb⟩ => hp (Prod.ext ha hb.symm)
        simp [hne]) (by simp)]
      erw [Finset.sum_eq_single (c, p₁.1.1) (fun p _ hp => by
        have hne : ¬ (p.1 = c ∧ p₁.1.1 = p.2) := fun ⟨ha, hb⟩ => hp (Prod.ext ha hb.symm)
        simp [hne]) (by simp)]
      simp only [M, ite_true, and_self]
      rw [mul_right_comm, hsq]
    · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
          p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
        fun h => h2 ⟨h.2.1, h.2.2.2⟩
      simp only [hnot, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      have h2' : ¬ (p.1 = c ∧ p₂.1.1 = p.2 ∧ p₂.2.1 = s' ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
        fun h => h2 ⟨h.2.2.1, h.2.2.2⟩
      simp [h2']
  · have hnot : ¬ (p₁.2.1 = s' ∧ p₂.2.1 = s' ∧
        p₁.2.2 = (zeroBits n, zeroBits n) ∧ p₂.2.2 = (zeroBits n, zeroBits n)) :=
      fun h => h1 ⟨h.1, h.2.2.1⟩
    simp only [hnot, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun p₂' _ => ?_
    have h0 : (∑ p₁' : TL17Cl n m k ℓ t × E,
        (if p₁'.1 = c ∧ p₁.1.1 = p₁'.2 ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)
          then (((Real.sqrt (Fintype.card (Bits (n - (m + k))) : ℝ))⁻¹ : ℝ) : ℂ) else 0) *
          M p₁' p₂') = 0 :=
      Finset.sum_eq_zero fun p₁' _ => by
        have h1' : ¬ (p₁'.1 = c ∧ p₁.1.1 = p₁'.2 ∧ p₁.2.1 = s' ∧ p₁.2.2 = (zeroBits n, zeroBits n)) :=
          fun h => h1 ⟨h.2.2.1, h.2.2.2⟩
        simp [h1']
    rw [h0, zero_mul]

set_option maxHeartbeats 1600000 in
/-- **Case A (`s.taken = true`)**: trace distance on the taken pre-switch state `τ_A` is bounded by
`epsPA m ℓ t ν + 2 * √w_A * epsPE m k ν`. -/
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
  have hblk_psd : ∀ s : EPRState n m k ℓ t,
      (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
        (Q := Qubits n ⊗ Qubits n) s τ.mat).PosSemidef :=
    fun s => blk_posSemidef s hτ_psd
  -- 1. Build the single packed tripartite state `τ₀` on `Bits (m + k) × (Bits (m + k) × ((EPRState × Bits n) × E))`.
  let blkHerm : EPRState n m k ℓ t → HermitianMat (Bits n × (Bits n × E)) ℂ :=
    fun s => toABEHerm n m k ℓ t (hblk_psd s)
  let τ_blk : EPRState n m k ℓ t × Bits n → HermitianMat (Bits (m + k) × (Bits (m + k) × E)) ℂ :=
    fun ⟨s, eqMask'⟩ =>
      if s ∈ SA then
        match h : siftMask m k eqMask' with
        | none => 0
        | some p =>
          (Fintype.card (Bits n) : ℝ)⁻¹ •
            reduceToSifted n m k (siftMask_injective h) (blkHerm s)
      else 0
  let τ₀ : HermitianMat (Bits (m + k) × (Bits (m + k) × ((EPRState n m k ℓ t × Bits n) × E))) ℂ :=
    (cq τ_blk).reindex (packSEEquiv n m k ℓ t E)
  have hτ_blk_nn : ∀ se, 0 ≤ τ_blk se := fun ⟨s, eqMask'⟩ => by
    dsimp only [τ_blk]
    split_ifs
    · split
      · exact le_rfl
      · exact smul_nonneg (by positivity) (reduceToSifted_nonneg n m k _ (toABEHerm_nonneg n m k ℓ t _))
    · exact le_rfl
  have hτ₀_nn : 0 ≤ τ₀ := (reindex_nonneg_iff _).mpr (cq_nonneg hτ_blk_nn)
  have hwA_le_1 : w_A ≤ 1 := by
    have htr1 : τ.mat.trace.re ≤ 1 := by
      have := hτ_sub.2; rwa [HermitianMat.trace_eq_re_trace] at this
    have htot : τ.mat.trace.re = ∑ s : AC.reg QSys (EPRState n m k ℓ t),
        (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
          (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re := by
      rw [← Complex.re_sum, sum_trace_blk_eq_trace]
    have hsubE : (AC.reg QSys (EPRState n m k ℓ t)).fintype =
        (inferInstance : Fintype (EPRState n m k ℓ t)) := Subsingleton.elim _ _
    have hle : w_A ≤ τ.mat.trace.re := by
      rw [htot]
      have hconv : (∑ s : AC.reg QSys (EPRState n m k ℓ t),
          (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
            (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re) =
          ∑ s : EPRState n m k ℓ t,
            (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
              (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re :=
        Finset.sum_congr (by rw [hsubE]) fun _ _ => rfl
      rw [hconv]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ =>
        trace_re_nonneg (hblk_psd s)
    exact hle.trans htr1
  have hτ₀_tr_le : τ₀.trace ≤ w_A := by
    rw [HermitianMat.trace_reindex, trace_cq, Fintype.sum_prod_type]
    have hs_eq : ∀ s : EPRState n m k ℓ t,
        (∑ eq : Bits n, (τ_blk (s, eq)).trace) ≤
          if s ∈ SA then (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
            (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re else 0 := fun s => by
      by_cases hs : s ∈ SA
      · simp only [hs, ↓reduceIte]
        calc ∑ eq : Bits n, (τ_blk (s, eq)).trace
            ≤ ∑ _eq : Bits n, (Fintype.card (Bits n) : ℝ)⁻¹ *
                (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
                  (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re := by
              refine Finset.sum_le_sum fun eq _ => ?_
              dsimp only [τ_blk]
              simp only [hs, ↓reduceIte]
              split
              · simp only [HermitianMat.trace_zero]
                exact mul_nonneg (by positivity) (trace_re_nonneg (hblk_psd s))
              · rw [HermitianMat.trace_smul, reduceToSifted_trace, toABEHerm_trace]
          _ = (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
                (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
              have hpos : (0 : ℝ) < Fintype.card (Bits n) := by positivity
              rw [mul_inv_cancel₀ hpos.ne', one_mul]
      · simp [τ_blk, hs]
    calc ∑ s : EPRState n m k ℓ t, ∑ eq : Bits n, (τ_blk (s, eq)).trace
        ≤ ∑ s : EPRState n m k ℓ t,
            if s ∈ SA then (blk (A := E ⊗ (PostI n m k ℓ t).iface.In (bStartPort n m k ℓ t))
              (Q := Qubits n ⊗ Qubits n) s τ.mat).trace.re else 0 :=
          Finset.sum_le_sum fun s _ => hs_eq s
      _ = w_A := by rw [← Finset.sum_filter]; simp [w_A]
  have hτ₀_sub : SubNormalized τ₀ := ⟨hτ₀_nn, hτ₀_tr_le.trans hwA_le_1⟩
  -- 2. For each `au : Seed m t`, define the TL17 states `ρ_real au`, `ρ_ideal au` and apply `tl17_single_shot`.
  let σ_pass (au : Seed m t) : Bits m →
      HermitianMat (TL17Pub m k (Bits t) ((EPRState n m k ℓ t × Bits n) × E)) ℂ := fun x_key =>
    cq fun tag => cq fun θ_in => cq fun π => cq fun x_test =>
      ((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ •
        ∑ y_key : Bits m,
          if hash au x_key = tag ∧ hash au y_key = tag then
            measBlock τ₀ θ_in ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test))
          else 0
  let ρ_real (au : Seed m t) :
      HermitianMat (Bits ℓ × (Seed m ℓ × TL17Pub m k (Bits t) ((EPRState n m k ℓ t × Bits n) × E))) ℂ :=
    cq fun k_out : Bits ℓ => cq fun pa : Seed m ℓ =>
      (Fintype.card (Seed m ℓ) : ℝ)⁻¹ •
        ∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out), σ_pass au x_key
  let ρ_ideal (au : Seed m t) :
      HermitianMat (Bits ℓ × (Seed m ℓ × TL17Pub m k (Bits t) ((EPRState n m k ℓ t × Bits n) × E))) ℂ :=
    cq fun _ : Bits ℓ => cq fun _ : Seed m ℓ =>
      ((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ))⁻¹ • ∑ x_key : Bits m, σ_pass au x_key
  have htl17 : ∀ au : Seed m t,
      (1 / 2 : ℝ) * (ρ_real au - ρ_ideal au).mat.traceNorm ≤
        epsPA m ℓ t ν + 2 * √τ₀.trace * epsPE m k ν := fun au => by
    have h := ACQuantum.tl17_single_shot hQI hSamp τ₀ hτ₀_sub
      (hash (m := m) (k := ℓ)) (hash_universal2 m ℓ) (hash (m := m) (k := t) au) hν0 hν1
    have hK : (Fintype.card (Bits ℓ) : ℝ) = (2 : ℝ) ^ ℓ := by exact_mod_cast card_bits_any ℓ
    have hT : (Fintype.card (Bits t) : ℝ) = (2 : ℝ) ^ t := by exact_mod_cast card_bits_any t
    simpa only [epsPA, epsPE, hK, hT, ρ_real, ρ_ideal, σ_pass] using h
  -- 3. Express `stepMM step_mid τ_A - stepMM step_ideal τ_A` as the average over `au` of `postProcCPTP au (ρ_real au - ρ_ideal au)`.
  have hbridge :
      stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A -
      stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A =
      (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ au : Seed m t,
          (postProcCPTP n m k ℓ t (E := E) au).map
            (((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t E)).mat) := by
    -- Expand LHS via `stepMM_epr_taken` for each `s ∈ SA`, cancel non-passing terms, and match RHS!
    have hlhs :
        stepMM (eprStep n m k ℓ t .mid) (bStartPort n m k ℓ t) E τ_A -
        stepMM (eprStep n m k ℓ t .ideal) (bStartPort n m k ℓ t) E τ_A =
        ∑ s ∈ SA,
          (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
            Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
          ∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
            ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
              (emitMat n m k ℓ t (finishEPRState .mid s x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
               emitMat n m k ℓ t (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat) := by
      simp only [τ_A, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hmem := (Finset.mem_filter.mp hs).2
      rw [stepMM_epr_taken n m k ℓ t .mid s hmem.1 hmem.2.1 hmem.2.2 (hblk_psd s),
          stepMM_epr_taken n m k ℓ t .ideal s hmem.1 hmem.2.1 hmem.2.2 (hblk_psd s),
          ← smul_sub]
      simp only [← Finset.sum_sub_distrib]
      rfl
    -- Compute the `(c, c)` block of `(ρ_real au - ρ_ideal au).reindex tl17SplitEquiv`.
    let Δ_blk (au : Seed m t) (c : TL17Cl n m k ℓ t) : Matrix E E ℂ :=
      let (k_out, pa, tag, θ_in, π, x_test, se) := c
      (((Fintype.card (Seed m ℓ) : ℝ) * (Fintype.card (Bits (m + k)) : ℝ) *
        Fintype.card (TestChoice m k))⁻¹ : ℂ) •
      (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out),
         ∑ y_key : Bits m,
           if hash au x_key = tag ∧ hash au y_key = tag then
             (measBlock (τ_blk se) θ_in ((splitBits π).symm (x_key, x_test))
               ((splitBits π).symm (y_key, x_test))).mat
           else 0) -
      (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
        (Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℂ) •
      (∑ x_key : Bits m,
         ∑ y_key : Bits m,
           if hash au x_key = tag ∧ hash au y_key = tag then
             (measBlock (τ_blk se) θ_in ((splitBits π).symm (x_key, x_test))
               ((splitBits π).symm (y_key, x_test))).mat
           else 0)
    have hreidx : ∀ au : Seed m t,
        ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t E)).mat =
        fun ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ => if c₁ = c₂ then Δ_blk au c₁ e₁ e₂ else 0 := by
      intro au
      ext ⟨⟨k₁, pa₁, tag₁, θ₁, π₁, xt₁, se₁⟩, e₁⟩ ⟨⟨k₂, pa₂, tag₂, θ₂, π₂, xt₂, se₂⟩, e₂⟩
      simp only [HermitianMat.mat_reindex, HermitianMat.mat_sub, Matrix.reindex_apply,
        Matrix.submatrix_apply, tl17SplitEquiv, Equiv.coe_fn_symm_mk, Matrix.sub_apply,
        ρ_real, ρ_ideal, σ_pass, τ₀, measBlock_packSE]
      -- Unpack the 7 nested `cq` layers directly.
      have hcq : ∀ {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A]
          (F : X → HermitianMat A ℂ) (x₁ x₂ : X) (a₁ a₂ : A),
          (cq F).mat (x₁, a₁) (x₂, a₂) = if x₁ = x₂ then (F x₁).mat a₁ a₂ else 0 := by
        intro X A _ _ _ F x₁ x₂ a₁ a₂
        simp only [cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat,
          HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Pi.single_apply]
        by_cases hx : x₁ = x₂
        · subst hx
          rw [Finset.sum_eq_single x₁ (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
          simp
        · simp [hx]
      simp only [hcq, HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.smul_apply,
        Matrix.sum_apply, Complex.real_smul, Prod.mk.injEq]
      by_cases h : k₁ = k₂ ∧ pa₁ = pa₂ ∧ tag₁ = tag₂ ∧ θ₁ = θ₂ ∧ π₁ = π₂ ∧ xt₁ = xt₂ ∧ se₁ = se₂
      · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [ite_true, and_self, Δ_blk, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.sum_apply, smul_eq_mul]
        have hpull : ∀ (S : Finset (Bits m)),
            (∑ x_key ∈ S,
              ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
                (∑ y_key : Bits m,
                  (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                    (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                      ((splitBits π₁).symm (y_key, xt₁))).mat
                  else 0) e₁ e₂)) =
            ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
              ∑ x_key ∈ S, ∑ y_key : Bits m,
                (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                  (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                    ((splitBits π₁).symm (y_key, xt₁))).mat
                else 0) e₁ e₂ := fun S => (Finset.mul_sum _ _ _).symm
        have hite_mat : ∀ (P : Prop) [Decidable P] (H : HermitianMat E ℂ),
            (if P then H else 0).mat e₁ e₂ = (if P then H.mat else 0) e₁ e₂ := by
          intro P _ H; split_ifs <;> rfl
        have hite_cq : ∀ (x_key : Bits m),
            (∑ y_key : Bits m,
              (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                  ((splitBits π₁).symm (y_key, xt₁))
              else 0).mat (se₁, e₁) (se₁, e₂)) =
            ∑ y_key : Bits m,
              (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                  ((splitBits π₁).symm (y_key, xt₁))).mat
              else 0) e₁ e₂ := fun x_key => by
          refine Finset.sum_congr rfl fun y_key _ => ?_
          split_ifs
          · rw [hcq]; simp
          · rfl
        have hsum_eq : ∀ (S : Finset (Bits m)),
            (∑ x_key ∈ S,
              ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
                (∑ y_key : Bits m,
                  (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                    cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                      ((splitBits π₁).symm (y_key, xt₁))
                  else 0).mat (se₁, e₁) (se₁, e₂))) =
            ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
              ∑ x_key ∈ S, ∑ y_key : Bits m,
                (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                  (measBlock (τ_blk se₁) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                    ((splitBits π₁).symm (y_key, xt₁))).mat
                else 0) e₁ e₂ := fun S => by
          rw [← hpull S]
          exact Finset.sum_congr rfl fun x_key _ => congrArg _ (hite_cq x_key)
        erw [hsum_eq, hsum_eq]
        push_cast
        simp only [_root_.mul_inv_rev]
        ring
      · simp only [h, ite_false]
        by_cases h1 : k₁ = k₂
        · subst h1
          by_cases h2 : pa₁ = pa₂
          · subst h2
            by_cases h3 : tag₁ = tag₂
            · subst h3
              by_cases h4 : θ₁ = θ₂
              · subst h4
                by_cases h5 : π₁ = π₂
                · subst h5
                  by_cases h6 : xt₁ = xt₂
                  · subst h6
                    have h7 : se₁ ≠ se₂ := fun hse => h ⟨rfl, rfl, rfl, rfl, rfl, rfl, hse⟩
                    have h0 : ∀ x_key : Bits m,
                        (∑ y_key : Bits m,
                          (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                            cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                              ((splitBits π₁).symm (y_key, xt₁))
                          else 0).mat (se₁, e₁) (se₂, e₂)) = 0 := fun x_key =>
                      Finset.sum_eq_zero fun y_key _ => by
                        split_ifs
                        · rw [hcq, ite_eq_right_iff.mpr fun hc => absurd hc h7]
                        · rfl
                    have hS0 : ∀ (S : Finset (Bits m)),
                        (∑ x_key ∈ S,
                          ((((Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (TestChoice m k))⁻¹ : ℝ) : ℂ) *
                            (∑ y_key : Bits m,
                              (if hash au x_key = tag₁ ∧ hash au y_key = tag₁ then
                                cq fun se => measBlock (τ_blk se) θ₁ ((splitBits π₁).symm (x_key, xt₁))
                                  ((splitBits π₁).symm (y_key, xt₁))
                              else 0).mat (se₁, e₁) (se₂, e₂))) = 0 := fun S =>
                      Finset.sum_eq_zero fun x_key _ => by rw [h0 x_key, mul_zero]
                    simp only [ite_true]
                    erw [hS0, hS0]
                    simp
                  · simp [h6]
                · simp [h5]
              · simp [h4]
            · simp [h3]
          · simp [h2]
        · simp [h1]
    -- Apply `postProcCPTP_apply_cq` on RHS and equate with LHS term-by-term!
    rw [hlhs]
    have hpp : ∀ au : Seed m t,
        (postProcCPTP n m k ℓ t (E := E) au).map
          ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t E)).mat =
        ∑ c : TL17Cl n m k ℓ t, ∑ θ_out : Bits (n - (m + k)),
          (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
            emitMat n m k ℓ t (postProcState n m k ℓ t au c θ_out) (Δ_blk au c) := fun au => by
      rw [hreidx au, postProcCPTP_apply_cq]
    conv_rhs =>
      arg 2; arg 2; ext au
      rw [hpp au]
    -- Expand `∑ c : TL17Cl` on RHS and match with `∑ s ∈ SA` on LHS.
    -- On LHS, reparametrize `(θ, θ') ↦ (eq, θ)` via `basesEquiv n`, filter to `siftMask m k eq = some p`,
    -- then split `θ`, `x`, `y` via `splitSift hp` and `splitBits π`, and sum over `(x_out, y_out)` via
    -- `sum_postMeas_sift_eq_measBlock`!
    have hcard_split : ∀ {p : Fin (m + k) → Fin n} (hp : Function.Injective p),
        (Fintype.card (Bits (m + k)) : ℝ) * Fintype.card (Bits (n - (m + k))) =
          Fintype.card (Bits n) := fun {p} hp => by
      have hle : m + k ≤ n := by
        have := Fintype.card_le_of_injective p hp
        simpa only [Fintype.card_fin] using this
      rw [card_bits_any (m + k), card_bits_any (n - (m + k)), card_bits_any n]
      norm_cast
      rw [← pow_add, Nat.add_sub_of_le hle]
    -- Rewrite RHS by expanding the tuple sum `∑ c : TL17Cl` and pulling `∑ s ∈ SA` outside.
    have hrhs_expand :
        (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ au : Seed m t, ∑ c : TL17Cl n m k ℓ t, ∑ θ_out : Bits (n - (m + k)),
            (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
              emitMat n m k ℓ t (postProcState n m k ℓ t au c θ_out) (Δ_blk au c) =
        ∑ s ∈ SA, ∑ eq : Bits n,
          match h : siftMask m k eq with
          | none => 0
          | some p =>
            let hp := siftMask_injective h
            (((Fintype.card (Seed m t) : ℝ) * Fintype.card (Seed m ℓ) *
              Fintype.card (Bits n) * Fintype.card (Bits n) *
              Fintype.card (TestSet m k) * Fintype.card (Bits ℓ))⁻¹ : ℂ) •
            ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestSet m k,
              ∑ θ_in : Bits (m + k), ∑ θ_out : Bits (n - (m + k)),
              ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ,
                if hash au y_key = hash au x_key then
                  (emitMat n m k ℓ t
                    (postProcState n m k ℓ t au
                      (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat -
                   emitMat n m k ℓ t
                    (postProcState n m k ℓ t au
                      (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat)
                else 0 := by
      -- Unpack `c : TL17Cl` into `(k_out, pa, tag, θ_in, π, x_test, (s, eq))`.
      have hΔ0 : ∀ (au : Seed m t) (k_out : Bits ℓ) (pa : Seed m ℓ) (tag : Bits t)
          (θ_in : Bits (m + k)) (π : TestChoice m k) (x_test : Bits k)
          (s : EPRState n m k ℓ t) (eq : Bits n),
          (s ∉ SA ∨ siftMask m k eq = none) →
          Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq) = 0 := by
        intro au k_out pa tag θ_in π x_test s eq h0
        have hτ0 : τ_blk (s, eq) = 0 := by
          dsimp only [τ_blk]
          rcases h0 with hns | hn
          · simp [hns]
          · split_ifs
            · split
              · rfl
              · rename_i p hp; rw [hn] at hp; cases hp
            · rfl
        have htl0 : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
            HermitianMat.traceLeft (0 : HermitianMat (A × B) ℂ) = 0 := by
          intro A B _ _ _ _; apply HermitianMat.ext; ext u v
          simp [HermitianMat.traceLeft, Matrix.traceLeft]
        have hmb0 : ∀ a b, measBlock (τ_blk (s, eq)) θ_in a b = 0 := fun a b => by
          rw [hτ0]; simp only [measBlock, postMeas, map_zero, htl0]
        simp [Δ_blk, hmb0]
      have hemit0 : ∀ s', emitMat n m k ℓ t s' (0 : Matrix E E ℂ) = 0 := fun s' => by
        ext p₁ p₂; simp [emitMat]
      have htl17_sum : ∀ {M : Type} [AddCommMonoid M] (F : TL17Cl n m k ℓ t → M),
          (∑ c : TL17Cl n m k ℓ t, F c) =
          ∑ k_out : Bits ℓ, ∑ pa : Seed m ℓ, ∑ tag : Bits t, ∑ θ_in : Bits (m + k),
          ∑ π : TestChoice m k, ∑ x_test : Bits k, ∑ s : EPRState n m k ℓ t, ∑ eq : Bits n,
            F (k_out, pa, tag, θ_in, π, x_test, s, eq) := fun F => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
        exact Fintype.sum_prod_type _
      -- Swap `∑ (s, eq)` to the outermost position.
      conv_lhs => arg 2; arg 2; ext au; rw [htl17_sum]
      rw [Finset.smul_sum]
      -- Move `s` and `eq` out of `au, k_out, pa, tag, θ_in, π, x_test`.
      have hcomm :
          (∑ au : Seed m t,
            (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ k_out : Bits ℓ, ∑ pa : Seed m ℓ, ∑ tag : Bits t, ∑ θ_in : Bits (m + k),
            ∑ π : TestChoice m k, ∑ x_test : Bits k, ∑ s : EPRState n m k ℓ t, ∑ eq : Bits n,
            ∑ θ_out : Bits (n - (m + k)),
              (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
                emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                  (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq))) =
          ∑ s : EPRState n m k ℓ t, ∑ eq : Bits n,
            (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestChoice m k,
            ∑ θ_in : Bits (m + k), ∑ θ_out : Bits (n - (m + k)), ∑ x_test : Bits k,
            ∑ tag : Bits t, ∑ k_out : Bits ℓ,
              (((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) •
                emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                  (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq)) := by
        simp_rw [← Finset.smul_sum]
        rw [Finset.sum_comm] -- swap au, k_out
        have hswap_inner : ∀ {M : Type} [AddCommMonoid M]
            (F : Seed m t → Bits ℓ → Seed m ℓ → Bits t → Bits (m + k) →
              TestChoice m k → Bits k → EPRState n m k ℓ t → Bits n → Bits (n - (m + k)) → M),
            (∑ k_out, ∑ au, ∑ pa, ∑ tag, ∑ θ_in, ∑ π, ∑ x_test, ∑ s, ∑ eq, ∑ θ_out,
              F au k_out pa tag θ_in π x_test s eq θ_out) =
            ∑ s, ∑ eq, ∑ au, ∑ pa, ∑ π, ∑ θ_in, ∑ θ_out, ∑ x_test, ∑ tag, ∑ k_out,
              F au k_out pa tag θ_in π x_test s eq θ_out := by
          intro M _ F
          -- Pull `s` to the front, then `eq`, then reorder the rest.
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits k))) (t := (Finset.univ : Finset (EPRState n m k ℓ t)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (TestChoice m k))) (t := (Finset.univ : Finset (EPRState n m k ℓ t)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (m + k)))) (t := (Finset.univ : Finset (EPRState n m k ℓ t)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (EPRState n m k ℓ t)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset (EPRState n m k ℓ t)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m t))) (t := (Finset.univ : Finset (EPRState n m k ℓ t)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits k))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (TestChoice m k))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (m + k)))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset (Bits n)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m t))) (t := (Finset.univ : Finset (Bits n)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun eq _ => ?_
          rw [Finset.sum_comm] -- k_out behind au
          refine Finset.sum_congr rfl fun au _ => ?_
          rw [Finset.sum_comm] -- k_out behind pa
          refine Finset.sum_congr rfl fun pa _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (m + k)))) (t := (Finset.univ : Finset (TestChoice m k)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (TestChoice m k)))]
          rw [Finset.sum_comm] -- k_out behind π
          refine Finset.sum_congr rfl fun π _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits (m + k))))]
          rw [Finset.sum_comm] -- k_out behind θ_in
          refine Finset.sum_congr rfl fun θ_in _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits k))) (t := (Finset.univ : Finset (Bits (n - (m + k)))))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits (n - (m + k)))))]
          rw [Finset.sum_comm] -- k_out behind θ_out
          refine Finset.sum_congr rfl fun θ_out _ => ?_
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits k)))]
          rw [Finset.sum_comm] -- k_out behind x_test
          refine Finset.sum_congr rfl fun x_test _ => ?_
          exact Finset.sum_comm
        exact congrArg _ (congrArg _ (hswap_inner _))
      rw [hcomm]
      -- Restrict `∑ s` to `s ∈ SA` since `Δ_blk = 0` for `s ∉ SA`.
      rw [← Finset.sum_subset (Finset.subset_univ SA)]
      · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun eq _ => ?_
        split
        · rename_i h
          have hz : ∀ au pa π θ_in θ_out x_test tag k_out,
              emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq)) = 0 := fun _ _ _ _ _ _ _ _ => by
            rw [hΔ0 _ _ _ _ _ _ _ _ _ (Or.inr h), hemit0]
          simp [hz]
        · rename_i p h
          set hp := siftMask_injective h
          have hτeq : τ_blk (s, eq) = (Fintype.card (Bits n) : ℝ)⁻¹ •
              reduceToSifted n m k hp (blkHerm s) := by
            dsimp only [τ_blk]
            simp only [hs, ↓reduceIte]
            split
            · rename_i h'; rw [h] at h'; cases h'
            · rename_i p' h'; have hp' : p' = p := Option.some.inj (h'.symm.trans h); subst hp'; rfl
          have hmb_eq : ∀ θ_in a b,
              (measBlock (τ_blk (s, eq)) θ_in a b).mat =
                (((Fintype.card (Bits n) : ℝ)⁻¹ : ℝ) : ℂ) •
                  (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in a b).mat := fun θ_in a b => by
            rw [hτeq]
            ext u v
            simp only [measBlock, postMeas_bb84Kraus_apply, HermitianMat.mat_smul, Matrix.smul_apply,
              Complex.real_smul, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
            rw [← mul_assoc]
            congr 1
            erw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            erw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => by ring
          -- Evaluate the inner `∑ tag, ∑ k_out` for fixed `(au, pa, π, θ_in, θ_out, x_test)`.
          have hinner : ∀ au pa π θ_in θ_out x_test,
              (∑ tag : Bits t, ∑ k_out : Bits ℓ,
                emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                  (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq))) =
              (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                Fintype.card (Bits n))⁻¹ : ℂ) •
              ∑ x_key : Bits m, ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ,
                if hash au y_key = hash au x_key then
                  (emitMat n m k ℓ t
                    (postProcState n m k ℓ t au
                      (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat -
                   emitMat n m k ℓ t
                    (postProcState n m k ℓ t au
                      (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat)
                else 0 := by
            intro au pa π θ_in θ_out x_test
            have hemit_sub : ∀ s' (A B : Matrix E E ℂ), emitMat n m k ℓ t s' (A - B) =
                emitMat n m k ℓ t s' A - emitMat n m k ℓ t s' B := fun s' A B => by
              ext u v; simp only [emitMat, Matrix.sub_apply]; split_ifs <;> simp
            have hemit_sum : ∀ {ι : Type} (S : Finset ι) s' (F : ι → Matrix E E ℂ),
                emitMat n m k ℓ t s' (∑ i ∈ S, F i) = ∑ i ∈ S, emitMat n m k ℓ t s' (F i) := by
              intro ι S s' F; ext u v; simp only [emitMat, Matrix.sum_apply]; split_ifs <;> simp
            have hKpos : (0 : ℝ) < Fintype.card (Bits ℓ) := by positivity
            -- Split into the real part (sum over `k_out` with `hash pa x_key = k_out`) and ideal part.
            have hreal_part :
                (∑ tag : Bits t, ∑ k_out : Bits ℓ,
                  emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out),
                      ∑ y_key : Bits m,
                        if hash au x_key = tag ∧ hash au y_key = tag then
                          (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                            ((splitBits π).symm (x_key, x_test))
                            ((splitBits π).symm (y_key, x_test))).mat
                        else 0)) =
                ∑ x_key : Bits m, ∑ y_key : Bits m,
                  if hash au y_key = hash au x_key then
                    emitMat n m k ℓ t
                      (postProcState n m k ℓ t au
                        (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                      (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                  else 0 := by
              have h1 : ∀ tag k_out,
                  emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out),
                      ∑ y_key : Bits m,
                        if hash au x_key = tag ∧ hash au y_key = tag then
                          (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                            ((splitBits π).symm (x_key, x_test))
                            ((splitBits π).symm (y_key, x_test))).mat
                        else 0) =
                  ∑ x_key : Bits m, ∑ y_key : Bits m,
                    if hash pa x_key = k_out ∧ hash au x_key = tag ∧ hash au y_key = tag then
                      emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                        (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                    else 0 := by
                intro tag k_out
                rw [hemit_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun x_key _ => ?_
                by_cases hk : hash pa x_key = k_out
                · simp only [hk, true_and, ↓reduceIte, hemit_sum]
                  refine Finset.sum_congr rfl fun y_key _ => ?_
                  split_ifs <;> simp [hemit0]
                · simp [hk]
              simp_rw [h1]
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits m)))]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x_key _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y_key _ => ?_
              rw [Finset.sum_eq_single (hash pa x_key)
                (fun k_out _ hk => Finset.sum_eq_zero fun tag _ => by simp [Ne.symm hk]) (by simp)]
              rw [Finset.sum_eq_single (hash au x_key)
                (fun tag _ ht => by simp [Ne.symm ht]) (by simp)]
              simp only [true_and]
            have hideal_part :
                (∑ tag : Bits t, ∑ k_out : Bits ℓ,
                  emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key : Bits m, ∑ y_key : Bits m,
                      if hash au x_key = tag ∧ hash au y_key = tag then
                        (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                      else 0)) =
                ∑ x_key : Bits m, ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ,
                  if hash au y_key = hash au x_key then
                    emitMat n m k ℓ t
                      (postProcState n m k ℓ t au
                        (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                      (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                  else 0 := by
              have h1 : ∀ tag k_out,
                  emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                    (∑ x_key : Bits m, ∑ y_key : Bits m,
                      if hash au x_key = tag ∧ hash au y_key = tag then
                        (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                      else 0) =
                  ∑ x_key : Bits m, ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
                        (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                    else 0 := by
                intro tag k_out
                rw [hemit_sum]; refine Finset.sum_congr rfl fun x_key _ => ?_
                rw [hemit_sum]; refine Finset.sum_congr rfl fun y_key _ => ?_
                split_ifs <;> simp [hemit0]
              simp_rw [h1]
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits t))) (t := (Finset.univ : Finset (Bits m)))]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x_key _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y_key _ => ?_
              refine Finset.sum_congr rfl fun kIdeal _ => ?_
              rw [Finset.sum_eq_single (hash au x_key) (fun tag _ ht => by simp [Ne.symm ht]) (by simp)]
              simp only [true_and]
            -- Combine `hreal_part` and `hideal_part`.
            have hΔ_rw : ∀ tag k_out,
                Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq) =
                (((Fintype.card (Seed m ℓ) : ℝ) * Fintype.card (Bits (m + k)) *
                  Fintype.card (TestChoice m k) * Fintype.card (Bits n))⁻¹ : ℂ) •
                  (∑ x_key ∈ Finset.univ.filter (fun x => hash pa x = k_out), ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                    else 0) -
                (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                  Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                  Fintype.card (Bits n))⁻¹ : ℂ) •
                  (∑ x_key : Bits m, ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                    else 0) := fun tag k_out => by
              dsimp only [Δ_blk]
              have hpull_smul : ∀ (S : Finset (Bits m)),
                  (∑ x_key ∈ S, ∑ y_key : Bits m,
                    if hash au x_key = tag ∧ hash au y_key = tag then
                      (measBlock (τ_blk (s, eq)) θ_in ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                    else 0) =
                  (((Fintype.card (Bits n) : ℝ)⁻¹ : ℝ) : ℂ) •
                    (∑ x_key ∈ S, ∑ y_key : Bits m,
                      if hash au x_key = tag ∧ hash au y_key = tag then
                        (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                      else 0) := fun S => by
                have hite_smul : ∀ (P : Prop) [Decidable P] (c : ℂ) (X : Matrix E E ℂ),
                    (if P then c • X else 0) = c • (if P then X else 0) := fun P _ c X => by
                  split_ifs <;> simp
                simp_rw [hmb_eq, hite_smul, ← Finset.smul_sum]
              rw [hpull_smul, hpull_smul, smul_smul, smul_smul]
              congr 2 <;> (push_cast; simp only [_root_.mul_inv_rev]; ring)
            simp_rw [hΔ_rw, hemit_sub, emitMat_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
            rw [hreal_part, hideal_part]
            have hconst_k : ∀ x_key y_key,
                (if hash au y_key = hash au x_key then
                  emitMat n m k ℓ t
                    (postProcState n m k ℓ t au
                      (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                    (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                      ((splitBits π).symm (x_key, x_test))
                      ((splitBits π).symm (y_key, x_test))).mat
                else 0) =
                (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) •
                  ∑ _kIdeal : Bits ℓ,
                    if hash au y_key = hash au x_key then
                      emitMat n m k ℓ t
                        (postProcState n m k ℓ t au
                          (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                        (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                          ((splitBits π).symm (x_key, x_test))
                          ((splitBits π).symm (y_key, x_test))).mat
                    else 0 := fun x_key y_key => by
              simp only [Finset.sum_const, Finset.card_univ]
              rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
              have h1 : (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card (Bits ℓ) : ℂ) = 1 := by
                rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hKpos.ne',
                  Complex.ofReal_one]
              rw [h1, one_smul]
            have hreal_const :
                (∑ x_key : Bits m, ∑ y_key : Bits m,
                  if hash au y_key = hash au x_key then
                    emitMat n m k ℓ t
                      (postProcState n m k ℓ t au
                        (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                      (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                        ((splitBits π).symm (x_key, x_test))
                        ((splitBits π).symm (y_key, x_test))).mat
                  else 0) =
                ∑ x_key : Bits m, ∑ y_key : Bits m,
                  (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) •
                    ∑ _kIdeal : Bits ℓ,
                      if hash au y_key = hash au x_key then
                        emitMat n m k ℓ t
                          (postProcState n m k ℓ t au
                            (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                          (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                            ((splitBits π).symm (x_key, x_test))
                            ((splitBits π).symm (y_key, x_test))).mat
                      else 0 :=
              Finset.sum_congr rfl fun x_key _ => Finset.sum_congr rfl fun y_key _ =>
                hconst_k x_key y_key
            rw [hreal_const]
            simp_rw [← Finset.smul_sum, smul_smul]
            have hcoef :
                (((Fintype.card (Seed m ℓ) : ℝ) * Fintype.card (Bits (m + k)) *
                  Fintype.card (TestChoice m k) * Fintype.card (Bits n))⁻¹ : ℂ) *
                (((Fintype.card (Bits ℓ) : ℝ)⁻¹ : ℝ) : ℂ) =
                (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                  Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                  Fintype.card (Bits n))⁻¹ : ℂ) := by
              push_cast; simp only [_root_.mul_inv_rev]; ring
            rw [hcoef, ← smul_sub]
            congr 1
            simp only [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x_key _ => Finset.sum_congr rfl fun y_key _ =>
              Finset.sum_congr rfl fun kIdeal _ => ?_
            split_ifs <;> simp
          conv_lhs =>
            arg 2; arg 2; ext au; arg 2; ext pa; arg 2; ext π; arg 2; ext θ_in; arg 2; ext θ_out; arg 2; ext x_test
            enter [2, tag]; rw [← Finset.smul_sum]
          conv_lhs =>
            arg 2; arg 2; ext au; arg 2; ext pa; arg 2; ext π; arg 2; ext θ_in; arg 2; ext θ_out; arg 2; ext x_test
            rw [← Finset.smul_sum, hinner, smul_smul]
          -- Reorder `x_test` behind `x_key` and combine scalar factors!
          have hcoef_all :
              (((Fintype.card (Seed m t) : ℝ)⁻¹ : ℝ) : ℂ) *
              ((((Fintype.card (Bits (n - (m + k))) : ℝ)⁻¹ : ℝ) : ℂ) *
                (((Fintype.card (Bits ℓ) : ℝ) * Fintype.card (Seed m ℓ) *
                  Fintype.card (Bits (m + k)) * Fintype.card (TestChoice m k) *
                  Fintype.card (Bits n))⁻¹ : ℂ)) =
              (((Fintype.card (Seed m t) : ℝ) * Fintype.card (Seed m ℓ) *
                Fintype.card (Bits n) * Fintype.card (Bits n) *
                Fintype.card (TestSet m k) * Fintype.card (Bits ℓ))⁻¹ : ℂ) := by
            have hcs := hcard_split hp
            have hcsC : (Fintype.card (Bits (m + k)) : ℂ) * Fintype.card (Bits (n - (m + k))) =
                Fintype.card (Bits n) := by exact_mod_cast hcs
            push_cast
            simp only [_root_.mul_inv_rev]
            rw [show (Fintype.card (TestChoice m k) : ℂ) = Fintype.card (TestSet m k) from rfl]
            have h1 : (Fintype.card (Bits (m + k)) : ℂ)⁻¹ * (Fintype.card (Bits (n - (m + k))) : ℂ)⁻¹ =
                (Fintype.card (Bits n) : ℂ)⁻¹ := by rw [← hcsC, _root_.mul_inv_rev, mul_comm]
            linear_combination (Fintype.card (Seed m t) : ℂ)⁻¹ * (Fintype.card (Bits n) : ℂ)⁻¹ *
              (Fintype.card (TestSet m k) : ℂ)⁻¹ * (Fintype.card (Seed m ℓ) : ℂ)⁻¹ *
              (Fintype.card (Bits ℓ) : ℂ)⁻¹ * h1
          -- Pull the constant out of all 6 sums cleanly.
          have hpull6 : ∀ {M : Type} [AddCommMonoid M] [Module ℂ M] (c : ℂ)
              (F : Seed m t → Seed m ℓ → TestChoice m k → Bits (m + k) → Bits (n - (m + k)) → Bits k → M),
              (∑ au, ∑ pa, ∑ π, ∑ θ_in, ∑ θ_out, ∑ x_test, c • F au pa π θ_in θ_out x_test) =
              c • ∑ au, ∑ pa, ∑ π, ∑ θ_in, ∑ θ_out, ∑ x_test, F au pa π θ_in θ_out x_test := by
            intro M _ _ c F; simp only [← Finset.smul_sum]
          rw [hpull6, smul_smul, hcoef_all]
          refine congrArg (_ • ·) ?_
          refine Finset.sum_congr rfl fun au _ => Finset.sum_congr rfl fun pa _ =>
            Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun θ_in _ =>
            Finset.sum_congr rfl fun θ_out _ => ?_
          exact Finset.sum_comm
      · intro s _ hns
        have hz : ∀ eq au pa π θ_in θ_out x_test tag k_out,
            emitMat n m k ℓ t (postProcState n m k ℓ t au (k_out, pa, tag, θ_in, π, x_test, s, eq) θ_out)
              (Δ_blk au (k_out, pa, tag, θ_in, π, x_test, s, eq)) = 0 := fun _ _ _ _ _ _ _ _ _ => by
          rw [hΔ0 _ _ _ _ _ _ _ _ _ (Or.inl hns), hemit0]
        simp [hz]
    rw [hrhs_expand]
    -- Now prove the LHS equals the expanded RHS, term by term for each `s ∈ SA`!
    refine Finset.sum_congr rfl fun s hs => ?_
    have htaken : s.taken = true := (Finset.mem_filter.mp hs).2.2.2
    -- Swap `θ'` next to `θ`, apply `basesEquiv n`, and split by `siftMask m k eq`.
    have hreparam :
        (∑ θ : Bits n, ∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t,
          ∑ θ' : Bits n, ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
            (emitMat n m k ℓ t (finishEPRState .mid s x θ π pa au θ' y kIdeal)
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
             emitMat n m k ℓ t (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat)) =
        ∑ eq : Bits n, ∑ θ : Bits n,
          let θ' : Bits n := fun i => if eq i then θ i else !θ i
          ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestSet m k,
          ∑ x : Bits n, ∑ y : Bits n, ∑ kIdeal : Bits ℓ,
            (emitMat n m k ℓ t (finishEPRState .mid s x θ π pa au θ' y kIdeal)
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
             emitMat n m k ℓ t (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat) := by
      -- Move `θ'` right after `θ`, reindex `(θ, θ')` by `(basesEquiv n).symm`, and reorder inner sums.
      have hmove : ∀ θ : Bits n,
          (∑ π : TestSet m k, ∑ pa : Seed m ℓ, ∑ au : Seed m t, ∑ θ' : Bits n,
            ∑ kIdeal : Bits ℓ, ∑ x : Bits n, ∑ y : Bits n,
              (emitMat n m k ℓ t (finishEPRState .mid s x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
               emitMat n m k ℓ t (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat)) =
          ∑ θ' : Bits n, ∑ au : Seed m t, ∑ pa : Seed m ℓ, ∑ π : TestSet m k,
            ∑ x : Bits n, ∑ y : Bits n, ∑ kIdeal : Bits ℓ,
              (emitMat n m k ℓ t (finishEPRState .mid s x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat -
               emitMat n m k ℓ t (finishEPRState .ideal s x θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ x)) (bb84Kraus θ' y)).mat) := by
        intro θ
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m t))) (t := (Finset.univ : Finset (Bits n)))]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset (Bits n)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ' _ => ?_
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Seed m ℓ))) (t := (Finset.univ : Finset (Seed m t)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun au _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      refine (Finset.sum_congr rfl fun θ _ => hmove θ).trans ?_
      rw [← Fintype.sum_prod_type', ← (basesEquiv n).symm.sum_comp, Fintype.sum_prod_type]
      rfl
    rw [hreparam, Finset.smul_sum]
    refine Finset.sum_congr rfl fun eq _ => ?_
    split
    · rename_i h
      have h0 : ∀ θ au pa π x y kIdeal,
          let θ' : Bits n := fun i => if eq i then θ i else !θ i
          finishEPRState .mid s x θ π pa au θ' y kIdeal =
            finishEPRState .ideal s x θ π pa au θ' y kIdeal := by
        intro θ au pa π x y kIdeal θ'
        have heqM : eqMask θ θ' = eq := funext fun i => by
          dsimp only [eqMask, θ']; cases eq i <;> cases θ i <;> rfl
        have hsift : sift m k θ θ' = none := by rw [sift_eq_siftMask, heqM, h]
        have hpass : (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 = false := by
          simp [aliceMsg, bobFinish, hsift]
        simp [finishEPRState, hpass]
      simp [h0]
    · rename_i p h
      set hp := siftMask_injective h
      -- Reparametrize `θ` via `(splitSift hp).symm (θ_in, θ_out)`, and `x, y` via `splitSift hp` + `splitBits π`!
      rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
      have hcoef_eq :
          (((Fintype.card (Bits n) : ℝ) * Fintype.card (TestSet m k) * Fintype.card (Seed m ℓ) *
            Fintype.card (Seed m t) * Fintype.card (Bits n) * Fintype.card (Bits ℓ))⁻¹ : ℂ) =
          (((Fintype.card (Seed m t) : ℝ) * Fintype.card (Seed m ℓ) *
            Fintype.card (Bits n) * Fintype.card (Bits n) *
            Fintype.card (TestSet m k) * Fintype.card (Bits ℓ))⁻¹ : ℂ) := by
        push_cast; ring
      rw [hcoef_eq]
      congr 1
      -- Move `au, pa, π` outside `θ_in, θ_out`.
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (n - (m + k))))) (t := (Finset.univ : Finset (Seed m t)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun au _ => ?_
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (n - (m + k))))) (t := (Finset.univ : Finset (Seed m ℓ)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pa _ => ?_
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bits (n - (m + k))))) (t := (Finset.univ : Finset (TestSet m k)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun θ_in _ =>
        Finset.sum_congr rfl fun θ_out _ => ?_
      set θ : Bits n := (splitSift hp).symm (θ_in, θ_out)
      set θ' : Bits n := fun i => if eq i then θ i else !θ i
      have heqM : eqMask θ θ' = eq := funext fun i => by
        dsimp only [eqMask, θ']; cases eq i <;> cases θ i <;> rfl
      have hsift : sift m k θ θ' = some p := by rw [sift_eq_siftMask, heqM, h]
      have hθ'_in : (splitSift hp θ').1 = θ_in := funext fun j => by
        change θ' (p j) = θ_in j
        simp only [θ', siftMask_true h j, ↓reduceIte, θ, splitSift_symm_apply_sifted]
      set θ'_out : Bits (n - (m + k)) := (splitSift hp θ').2
      have hθ'_eq : θ' = (splitSift hp).symm (θ_in, θ'_out) := by
        rw [← hθ'_in]; exact ((splitSift hp).symm_apply_apply θ').symm
      -- Split `x` into `((x_key, x_test), x_out)` and `y` into `((y_key, y_test), y_out)`.
      rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
      have hx_split :
          (∑ x_in : Bits (m + k), ∑ x_out : Bits (n - (m + k)), ∑ y : Bits n, ∑ kIdeal : Bits ℓ,
            (emitMat n m k ℓ t (finishEPRState .mid s ((splitSift hp).symm (x_in, x_out)) θ π pa au θ' y kIdeal)
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ ((splitSift hp).symm (x_in, x_out)))) (bb84Kraus θ' y)).mat -
             emitMat n m k ℓ t (finishEPRState .ideal s ((splitSift hp).symm (x_in, x_out)) θ π pa au θ' y kIdeal)
              (postMeas (postMeas (blkHerm s) (bb84Kraus θ ((splitSift hp).symm (x_in, x_out)))) (bb84Kraus θ' y)).mat)) =
          ∑ x_key : Bits m, ∑ x_test : Bits k, ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ,
            if hash au y_key = hash au x_key then
              (emitMat n m k ℓ t
                (postProcState n m k ℓ t au
                  (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                  ((splitBits π).symm (x_key, x_test))
                  ((splitBits π).symm (y_key, x_test))).mat -
               emitMat n m k ℓ t
                (postProcState n m k ℓ t au
                  (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                (measBlock (reduceToSifted n m k hp (blkHerm s)) θ_in
                  ((splitBits π).symm (x_key, x_test))
                  ((splitBits π).symm (y_key, x_test))).mat)
            else 0 := by
        rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x_key _ => Finset.sum_congr rfl fun x_test _ => ?_
        -- Split `y` inside `∑ x_out`.
        have hy_split : ∀ x_out : Bits (n - (m + k)),
            (∑ y : Bits n, ∑ kIdeal : Bits ℓ,
              (emitMat n m k ℓ t (finishEPRState .mid s ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)) θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)))) (bb84Kraus θ' y)).mat -
               emitMat n m k ℓ t (finishEPRState .ideal s ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)) θ π pa au θ' y kIdeal)
                (postMeas (postMeas (blkHerm s) (bb84Kraus θ ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)))) (bb84Kraus θ' y)).mat)) =
            ∑ y_key : Bits m, ∑ kIdeal : Bits ℓ, ∑ y_out : Bits (n - (m + k)),
              if hash au y_key = hash au x_key then
                (emitMat n m k ℓ t
                  (postProcState n m k ℓ t au
                    (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                  (postMeas (postMeas (blkHerm s)
                    (bb84Kraus θ ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out))))
                    (bb84Kraus θ' ((splitSift hp).symm ((splitBits π).symm (y_key, x_test), y_out)))).mat -
                 emitMat n m k ℓ t
                  (postProcState n m k ℓ t au
                    (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out)
                  (postMeas (postMeas (blkHerm s)
                    (bb84Kraus θ ((splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out))))
                    (bb84Kraus θ' ((splitSift hp).symm ((splitBits π).symm (y_key, x_test), y_out)))).mat)
              else 0 := by
          intro x_out
          rw [← (splitSift hp).symm.sum_comp, Fintype.sum_prod_type]
          rw [← (splitBits π).symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y_key _ => ?_
          -- Only `y_test = x_test` survives!
          rw [Finset.sum_eq_single x_test]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun kIdeal _ => Finset.sum_congr rfl fun y_out _ => ?_
            set xFull := (splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)
            set yFull := (splitSift hp).symm ((splitBits π).symm (y_key, x_test), y_out)
            have hrx : rawKey xFull p π = x_key := rawKey_splitSift hp π x_key x_test x_out
            have htx : testBits xFull p π = x_test := testBits_splitSift hp π x_key x_test x_out
            have hry : rawKey yFull p π = y_key := rawKey_splitSift hp π y_key x_test y_out
            have hty : testBits yFull p π = x_test := testBits_splitSift hp π y_key x_test y_out
            by_cases htag : hash au y_key = hash au x_key
            · simp only [htag, ↓reduceIte]
              have hmid : finishEPRState .mid s xFull θ π pa au θ' yFull kIdeal =
                  postProcState n m k ℓ t au
                    (hash pa x_key, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out := by
                dsimp only [postProcState]
                split
                · rename_i h'; rw [h] at h'; cases h'
                · rename_i p' h'
                  have hp' : p' = p := Option.some.inj (h'.symm.trans h)
                  subst hp'
                  simp only [finishEPRState, aliceMsg, aliceKey, bobFinish, hsift, hrx, htx, hry, hty,
                    htag, true_and, ↓reduceIte, Option.map_some, htaken]
                  rfl
              have hid : finishEPRState .ideal s xFull θ π pa au θ' yFull kIdeal =
                  postProcState n m k ℓ t au
                    (kIdeal, pa, hash au x_key, θ_in, π, x_test, s, eq) θ_out := by
                dsimp only [postProcState]
                split
                · rename_i h'; rw [h] at h'; cases h'
                · rename_i p' h'
                  have hp' : p' = p := Option.some.inj (h'.symm.trans h)
                  subst hp'
                  simp only [finishEPRState, aliceMsg, bobFinish, hsift, hrx, htx, hry, hty,
                    htag, true_and, ↓reduceIte, htaken]
                  rfl
              rw [hmid, hid]
            · simp only [htag, ↓reduceIte]
              have hpassF : (bobFinish (ℓ := ℓ) yFull θ' (aliceMsg xFull θ π pa au θ')).1 = false := by
                simp [aliceMsg, bobFinish, hsift, hrx, htx, hry, hty, htag]
              have heq : finishEPRState .mid s xFull θ π pa au θ' yFull kIdeal =
                  finishEPRState .ideal s xFull θ π pa au θ' yFull kIdeal := by
                simp [finishEPRState, hpassF]
              rw [heq, sub_self]
          · intro y_test _ hyt
            refine Finset.sum_eq_zero fun y_out _ => Finset.sum_eq_zero fun kIdeal _ => ?_
            set xFull := (splitSift hp).symm ((splitBits π).symm (x_key, x_test), x_out)
            set yFull := (splitSift hp).symm ((splitBits π).symm (y_key, y_test), y_out)
            have htx : testBits xFull p π = x_test := testBits_splitSift hp π x_key x_test x_out
            have hty : testBits yFull p π = y_test := testBits_splitSift hp π y_key y_test y_out
            have hpassF : (bobFinish (ℓ := ℓ) yFull θ' (aliceMsg xFull θ π pa au θ')).1 = false := by
              simp [aliceMsg, bobFinish, hsift, htx, hty, hyt]
            have heq : finishEPRState .mid s xFull θ π pa au θ' yFull kIdeal =
                finishEPRState .ideal s xFull θ π pa au θ' yFull kIdeal := by
              simp [finishEPRState, hpassF]
            rw [heq, sub_self]
          · simp
        simp_rw [hy_split]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y_key _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kIdeal _ => ?_
        by_cases htag : hash au y_key = hash au x_key
        · simp only [htag, ↓reduceIte, Finset.sum_sub_distrib]
          have hemit_sum : ∀ {ι : Type} (S : Finset ι) s' (F : ι → Matrix E E ℂ),
              ∑ i ∈ S, emitMat n m k ℓ t s' (F i) = emitMat n m k ℓ t s' (∑ i ∈ S, F i) := by
            intro ι S s' F; ext u v; simp only [Matrix.sum_apply, emitMat]; split_ifs <;> simp
          simp_rw [hemit_sum]
          have hmb := congrArg HermitianMat.mat
            (sum_postMeas_sift_eq_measBlock n m k hp (blkHerm s) θ_in θ_out θ'_out
              ((splitBits π).symm (x_key, x_test)) ((splitBits π).symm (y_key, x_test)))
          rw [HermitianMat.mat_finset_sum] at hmb
          simp_rw [HermitianMat.mat_finset_sum] at hmb
          rw [hθ'_eq]
          rw [hmb]
        · simp [htag]
      exact hx_split
  -- 4. Apply triangle inequality + `traceNorm_map_le` + `htl17`!
  rw [hbridge]
  have hinvT_nn : 0 ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ := by positivity
  rw [traceNorm_smul_ofReal_nonneg hinvT_nn]
  calc (1 / 2 : ℝ) * ((Fintype.card (Seed m t) : ℝ)⁻¹ *
        (∑ au : Seed m t, (postProcCPTP n m k ℓ t (E := E) au).map
          ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t E)).mat).traceNorm)
      ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ * ∑ au : Seed m t,
          (1 / 2 : ℝ) * ((postProcCPTP n m k ℓ t (E := E) au).map
            ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t E)).mat).traceNorm := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
        gcongr
        exact traceNorm_sum_le _ _
    _ ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ * ∑ au : Seed m t,
          (1 / 2 : ℝ) * (ρ_real au - ρ_ideal au).mat.traceNorm := by
        gcongr with au
        have h1 := traceNorm_map_le (postProcCPTP n m k ℓ t (E := E) au)
          ((ρ_real au - ρ_ideal au).reindex (tl17SplitEquiv n m k ℓ t E))
        rw [traceNorm_reindex_herm] at h1
        exact h1
    _ ≤ (Fintype.card (Seed m t) : ℝ)⁻¹ * ∑ _au : Seed m t,
          (epsPA m ℓ t ν + 2 * √τ₀.trace * epsPE m k ν) := by
        gcongr with au
        exact htl17 au
    _ = epsPA m ℓ t ν + 2 * √τ₀.trace * epsPE m k ν := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hpos : (0 : ℝ) < Fintype.card (Seed m t) := by positivity
        rw [inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ epsPA m ℓ t ν + 2 * √w_A * epsPE m k ν := by
        have hsq : √τ₀.trace ≤ √w_A := Real.sqrt_le_sqrt hτ₀_tr_le
        have hpe : 0 ≤ epsPE m k ν := epsPE_nonneg m k ν
        nlinarith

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
  let W₁ := resToConv (EPRRun .mid n m k ℓ t).res
  let W₂ := resToConv (EPRRun .ideal n m k ℓ t).res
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
