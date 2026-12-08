/-
# Stage S4: Availability within `honestAbort n m k` (`post_available`)

Proves the availability half of `post_secure.statement`: when nobody attacks (the assumed
resources are blocked by `forwardM`, `deliver`, `deliverR` + `post_secure.adapter`, and `KEY ℓ`
is blocked by `release ℓ`), the real and ideal worlds are within `honestAbort n m k` for every
quantum distinguisher:

1. **Relay collapse of benign blockers**: `forwardM`, `deliver`, `deliverR` are single-port `Unit`
   relays (`unitRelay_equiv`), so `βR ≈ (relay allFlushRel).comp post_secure.adapter`.
2. **Fusion onto `RUN .real`**: `PostRun.obs_real_eq_run` + `post_secure.adapter` reduces the real
   benign world to the 5-port flat system `AvailReal` (`A.{Start,Get}, B.{Start,Get}, Flush`).
3. **Bridge 4a (`AvailMid false ⟶ AvailReal`, 0 error)**: classical `AvailMid` (`Q = 𝟙_ QSys`)
   simulates `AvailReal` via `HSystem.homOn_of_ports`, using `prepBB84_measBB84_case`,
   `hash_offset_injective` (`solveOffset`), `honest_keys_agree`, and `honest_abort_iff`.
4. **Bridge 4b (`AvailMid false ≈[honestAbort n m k] AvailMid true`)**: `dist_le_of_bad_switch`
   with `Bad s := (agree s.θ s.θ').length < m + k` and constant `V s := if Bad s then 1 else 0`.
5. **Bridge 4c (`besideR (release.hsys ℓ) (KEY.hsys ℓ) ⟶ AvailMid true`, 0 error)**: exact
   classical simulation via `HSystem.homOn_of_ports`.
-/
import ACBB84.Proofs.PostRun
import ACBB84.Proofs.PostCorrect

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACBB84.Proofs ACBB84.PostRun
  ACBB84.PostCorrect
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACBB84.PostAvail

noncomputable section

local instance instDecEqBits (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

/-! ## `Unit`-register collapse and honest BB84 measurement -/

/-- `AC.reg QSys Unit` is isomorphic to `𝟙_ QSys` via discard and `point ()`. -/
def regUnitIso : AC.reg QSys Unit ≅ 𝟙_ QSys where
  hom := AC.Affine.discard (AC.reg QSys Unit)
  inv := AC.Register.point (C := QSys) ()
  hom_inv_id := by
    apply QSys.hom_ext
    change mm _ = mm _
    refine mm_ext fun i j => ?_
    cases i; cases j
    rw [mm_id, mm_comp, LinearMap.comp_apply]
    ext ⟨⟩ ⟨⟩
    have htp := (AC.Affine.discard (AC.reg QSys Unit) : CPTPMap (AC.reg QSys Unit) (𝟙_ QSys) ℂ).TP
      (Matrix.single () () (1 : ℂ))
    have htr1 : (mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ)))
        PUnit.unit PUnit.unit = 1 := by
      have h1 : (mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ))).trace =
          mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ)) PUnit.unit PUnit.unit := by
        simp [Matrix.trace, Matrix.diag]; rfl
      rw [← h1, htp, Matrix.trace_single_eq_same]
    have hmat : mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ)) =
        Matrix.single PUnit.unit PUnit.unit (1 : ℂ) := by
      ext ⟨⟩ ⟨⟩; simpa [Matrix.single_apply] using htr1
    rw [hmat]
    erw [@QSys.prepare_map Unit (AC.reg QSys Unit).fintype (AC.reg QSys Unit).decEq ()
      (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))]
    simp [MatrixMap.id]
  inv_hom_id := (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm

/-- `AC.Register.case` on `Unit` collapses to its unique branch `()`. -/
theorem case_unit {A L R D : QSys}
    (f : A ⟶ L ⊗ (AC.reg QSys Unit ⊗ R)) (k : Unit → (L ⊗ R ⟶ D)) :
    AC.Register.case f k = f ≫ (L ◁ ((regUnitIso.hom ▷ R) ≫ (λ_ R).hom)) ≫ k () := by
  apply QSys.hom_ext
  change mm _ = mm _
  rw [register_case]
  refine LinearMap.ext fun M => ?_
  simp only [mm_case, caseMap, LinearMap.comp_apply, mm_comp, Fintype.sum_unique]
  congr 1
  have hsel : select (L := L) (R := R) () =
      mm (L ◁ ((regUnitIso.hom ▷ R) ≫ (λ_ R).hom)) := by
    refine mm_ext fun ⟨l₁, ⟨⟩, r₁⟩ ⟨l₂, ⟨⟩, r₂⟩ => ?_
    have h1 : Matrix.single (l₁, ((), r₁)) (l₂, ((), r₂)) (1 : ℂ) =
        (Matrix.single l₁ l₂ (1 : ℂ) : Matrix L L ℂ) ⊗ₖ
          ((Matrix.single () () (1 : ℂ) : Matrix (AC.reg QSys Unit) (AC.reg QSys Unit) ℂ) ⊗ₖ
           (Matrix.single r₁ r₂ (1 : ℂ) : Matrix R R ℂ)) := by
      ext ⟨a, ⟨⟩, b⟩ ⟨a', ⟨⟩, b'⟩
      by_cases h1 : l₁ = a <;> by_cases h2 : l₂ = a' <;> by_cases h3 : r₁ = b <;> by_cases h4 : r₂ = b' <;>
        simp [Matrix.kroneckerMap_apply, h1, h2, h3, h4]
    rw [h1, mm_whiskerLeft, mm_comp, MatrixMap.kron_map_of_kron_state, LinearMap.comp_apply,
      mm_whiskerRight, MatrixMap.kron_map_of_kron_state]
    have hdisc : mm regUnitIso.hom (Matrix.single () () (1 : ℂ)) =
        Matrix.single PUnit.unit PUnit.unit (1 : ℂ) := by
      ext ⟨⟩ ⟨⟩
      have htp := (regUnitIso.hom : CPTPMap (AC.reg QSys Unit) (𝟙_ QSys) ℂ).TP
        (Matrix.single () () (1 : ℂ))
      have htr : (mm regUnitIso.hom (Matrix.single () () (1 : ℂ))).trace =
          mm regUnitIso.hom (Matrix.single () () (1 : ℂ)) PUnit.unit PUnit.unit := by
        simp [Matrix.trace, Matrix.diag]; rfl
      rw [← htr, htp, Matrix.trace_single_eq_same]; rfl
    rw [hdisc]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [select, mm_leftUnitor_hom, MatrixMap.submatrix, MatrixMap.id, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
  exact congrArg (fun g => g (mm f M)) hsel

/-- `writeP () Q : Q ⟶ reg Unit ⊗ Q` is an isomorphism (with inverse `(regUnitIso.hom ▷ Q) ≫ (λ_ Q).hom`). -/
def writePUnitIso (Q : QSys) : Q ≅ AC.reg QSys Unit ⊗ Q where
  hom := writeP (C := QSys) () Q
  inv := (regUnitIso.hom ▷ Q) ≫ (λ_ Q).hom
  hom_inv_id := by
    simp only [writeP, Category.assoc, ← comp_whiskerRight_assoc]
    change (λ_ Q).inv ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ Q) ≫ (λ_ Q).hom = 𝟙 Q
    rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    simp only [writeP, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight]
    change (regUnitIso.hom ≫ regUnitIso.inv) ▷ Q = 𝟙 (AC.reg QSys Unit ⊗ Q)
    rw [regUnitIso.hom_inv_id, id_whiskerRight]

/-- **Honest BB84 measurement in arbitrary bases**: preparing `x` in basis `θ` and measuring in basis
`θ'` agrees with `x` at every position where `θ i = θ' i` and yields an independent uniform bit at
every position where `θ i ≠ θ' i`. -/
theorem prepBB84_measBB84_case {n : ℕ} (x θ θ' : Bits n) {D : QSys}
    (k : Bits n → (𝟙_ QSys ⟶ D)) :
    AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
      ((prepBB84 x θ ≫ measBB84 θ') ≫ (λ_ (AC.reg QSys (Bits n))).inv ≫
        (𝟙_ QSys ◁ (ρ_ (AC.reg QSys (Bits n))).inv))
      (fun y => (λ_ (𝟙_ QSys)).hom ≫ k y) =
    ACLang.sample (C := QSys) (Bits n)
      (fun r => k (fun i => if θ i == θ' i then x i else r i)) := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine mm_ext fun u v => ?_
  obtain ⟨⟩ := u; obtain ⟨⟩ := v
  let M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ := Matrix.single PUnit.unit PUnit.unit 1
  have hM : M PUnit.unit PUnit.unit = 1 := by simp [M]
  -- Expand LHS: `∑ y, |(bm θ' * bm θ) y x|² • mm (k y) M`.
  have hlhs : mm (AC.Register.case (L := 𝟙_ QSys) (R := 𝟙_ QSys)
      ((prepBB84 x θ ≫ measBB84 θ') ≫ (λ_ (AC.reg QSys (Bits n))).inv ≫
        (𝟙_ QSys ◁ (ρ_ (AC.reg QSys (Bits n))).inv))
      (fun y => (λ_ (𝟙_ QSys)).hom ≫ k y)) M =
      ∑ y : Bits n,
        (∏ i : Fin n, if θ i == θ' i then (if y i = x i then (1 : ℂ) else 0) else (2 : ℂ)⁻¹) •
          mm (k y) M := by
    rw [register_case]
    simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr (congr_arg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun y _ => ?_
    have hsel : mm (λ_ (𝟙_ QSys)).hom
        (select (L := 𝟙_ QSys) (R := 𝟙_ QSys) y
          (mm ((prepBB84 x θ ≫ measBB84 θ') ≫ (λ_ (AC.reg QSys (Bits n))).inv ≫
            (𝟙_ QSys ◁ (ρ_ (AC.reg QSys (Bits n))).inv)) M)) =
        (∏ i : Fin n, if θ i == θ' i then (if y i = x i then (1 : ℂ) else 0) else (2 : ℂ)⁻¹) • M := by
      ext ⟨⟩ ⟨⟩
      have hX : ((mm (measBB84 θ')) ((mm (prepBB84 x θ)) M)).submatrix
            ⇑(Equiv.punitProd (AC.reg QSys (Bits n)).carrier)
            ⇑(Equiv.punitProd (AC.reg QSys (Bits n)).carrier) =
          (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) ⊗ₖ
            (mm (measBB84 θ') (mm (prepBB84 x θ) M)) := by
        ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; simp [Matrix.kroneckerMap_apply]
      simp only [mm_comp, LinearMap.comp_apply, mm_leftUnitor_hom, mm_leftUnitor_inv,
        mm_whiskerLeft, mm_rightUnitor_inv, select, MatrixMap.submatrix,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
        hM, mul_one]
      rw [hX, MatrixMap.kron_map_of_kron_state]
      simp only [MatrixMap.id, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.submatrix_apply,
        Equiv.punitProd_symm_apply, Equiv.prodPUnit_apply, and_self, ↓reduceIte, one_mul]
      rw [measBB84, mm_hads]
      simp only [bu, Matrix.mul_apply, Matrix.conjTranspose_apply, mm_prepBB84, hM, mul_one]
      have hconv :
          (∑ b₂ : Qubits n, (∑ b₁ : Qubits n, bm θ' y b₁ * (bm θ b₁ x * star (bm θ b₂ x))) *
            star (bm θ' y b₂)) =
          (∑ b₂ : Bits n, (∑ b₁ : Bits n, bm θ' y b₁ * (bm θ b₁ x * star (bm θ b₂ x))) *
            star (bm θ' y b₂)) := by
        refine Finset.sum_congr (congr_arg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun b₂ _ => ?_
        congr 1
        exact Finset.sum_congr (congr_arg (@Finset.univ (Bits n)) (Subsingleton.elim _ _)) fun _ _ => rfl
      change (∑ b₂ : Qubits n, (∑ b₁ : Qubits n, bm θ' y b₁ * (bm θ b₁ x * star (bm θ b₂ x))) *
            star (bm θ' y b₂)) = _
      rw [hconv]
      -- Factor `∑ b₂, (∑ b₁, bm θ' y b₁ * (bm θ b₁ x * star (bm θ b₂ x))) * star (bm θ' y b₂)`
      -- as `(∑ b₁, bm θ' y b₁ * bm θ b₁ x) * star (∑ b₂, bm θ' y b₂ * bm θ b₂ x)`!
      have hfac :
          (∑ b₂ : Bits n, (∑ b₁ : Bits n, bm θ' y b₁ * (bm θ b₁ x * star (bm θ b₂ x))) *
            star (bm θ' y b₂)) =
          (∑ b₁ : Bits n, bm θ' y b₁ * bm θ b₁ x) * star (∑ b₂ : Bits n, bm θ' y b₂ * bm θ b₂ x) := by
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [star_mul', Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => by ring
      rw [hfac]
      have hprod : (∑ b : Bits n, bm θ' y b * bm θ b x) =
          ∏ i : Fin n, ∑ a : Bool, bmat (θ' i) (y i) a * bmat (θ i) a (x i) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [bm, ← Finset.prod_mul_distrib]
      rw [hprod, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsq2 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsq4 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 4 = (4 : ℂ)⁻¹ := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq2]; norm_num
      cases hθ : θ i <;> cases hθ' : θ' i <;> cases hy : y i <;> cases hx : x i <;>
        simp [bmat, hm, Complex.conj_ofReal] <;>
        (ring_nf; simp only [hsq2, hsq4]; norm_num)
    rw [mm_comp, LinearMap.comp_apply, hsel, map_smul]
  -- Expand RHS using `mm_sample` and `Fintype.prod_sum`.
  have hrhs : mm (ACLang.sample (C := QSys) (Bits n)
      (fun r => k (fun i => if θ i == θ' i then x i else r i))) M =
      ∑ y : Bits n,
        (∏ i : Fin n, if θ i == θ' i then (if y i = x i then (1 : ℂ) else 0) else (2 : ℂ)⁻¹) •
          mm (k y) M := by
    rw [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply]
    have hinv : (invCard (Bits n) : ℂ) = (((2 : ℂ) ^ n)⁻¹) := by
      simp only [invCard, card_bits_any n]; push_cast; rfl
    rw [hinv]
    have hsplit : (∑ r : Bits n, mm (k (fun i => if θ i == θ' i then x i else r i)) M) =
        ∑ y : Bits n,
          (∑ r : Bits n, if (fun i => if θ i == θ' i then x i else r i) = y then (1 : ℂ) else 0) •
            mm (k y) M := by
      have h1 : ∀ r : Bits n,
          mm (k (fun i => if θ i == θ' i then x i else r i)) M =
          ∑ y : Bits n, (if (fun i => if θ i == θ' i then x i else r i) = y then (1 : ℂ) else 0) •
            mm (k y) M := fun r => by
        rw [Finset.sum_eq_single (fun i => if θ i == θ' i then x i else r i)
          (fun y _ hy => by simp only [Ne.symm hy, ↓reduceIte, zero_smul]) (by simp)]
        simp
      conv_lhs => arg 2; ext r; rw [h1 r]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_smul.symm
    rw [hsplit, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul]
    congr 1
    have hprod_sum : (∑ r : Bits n, if (fun i => if θ i == θ' i then x i else r i) = y then (1 : ℂ) else 0) =
        ∏ i : Fin n, ∑ b : Bool, if (if θ i == θ' i then x i else b) = y i then (1 : ℂ) else 0 := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : (fun i => if θ i == θ' i then x i else r i) = y
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        have hi := congrFun h i
        simp only [hi, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])
    rw [hprod_sum]
    have h2pow : ((2 : ℂ) ^ n)⁻¹ = ∏ _i : Fin n, (2 : ℂ)⁻¹ := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h2pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hθ : θ i <;> cases hθ' : θ' i <;> cases hy : y i <;> cases hx : x i <;>
      simp
  exact hlhs.trans hrhs.symm

/-! ## Step 1: Collapse `forwardM`, `deliver`, `deliverR` to relays -/

section BlockerRelays

private theorem reg_eq_of_eq {X Y : Type} [CanHold QSys X] [CanHold QSys Y] (h : X = Y) :
    AC.reg QSys X = AC.reg QSys Y := by
  subst h; rfl

private theorem packQ_eq_reg_unit {X : Type} [CanHold QSys X] {q : Option QSys}
    (hX : X = Unit) (hq : q = none) :
    AC.reg QSys Unit = packQ (C := QSys) X q := by
  subst hX; subst hq; rfl

private theorem case_eq_unit {X : Type} [CanHold QSys X] (hX : X = Unit)
    {A L Rc D : QSys} (f : A ⟶ L ⊗ (AC.reg QSys X ⊗ Rc)) (k : X → (L ⊗ Rc ⟶ D)) :
    AC.Register.case f k =
      f ≫ (L ◁ (((eqToHom (reg_eq_of_eq hX) ≫ regUnitIso.hom) ▷ Rc) ≫ (λ_ Rc).hom)) ≫
        k (cast hX.symm ()) := by
  subst hX
  simpa only [eqToHom_refl, Category.id_comp, cast_eq] using case_unit f k

private theorem point_cast_unit {X : Type} [CanHold QSys X] (hX : X = Unit) :
    AC.Register.point (C := QSys) (cast hX.symm ()) =
      AC.Register.point (C := QSys) () ≫ eqToHom (reg_eq_of_eq hX.symm) := by
  subst hX; simp

/-- Collapse of a single-ask `Unit ↦ Unit` `HProg` body run against any resource `R`. -/
private theorem run_unit_single_ask {I : QIface QSys}
    (i₀ : I.Port) (hIQ : I.Q i₀ = Unit) (hIqIn : I.qIn i₀ = none)
    (hIA : I.A i₀ = Unit) (hIqOut : I.qOut i₀ = none)
    (pre₀ : 𝟙_ QSys ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys)
    (pre : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ I.qInObj i₀)
    (post₁ : 𝟙_ QSys ⊗ I.qOutObj i₀ ⟶ 𝟙_ QSys)
    (post₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ 𝟙_ QSys)
    (R : AC.Resource I.iface) :
    letI := I.canQ i₀
    letI := I.canA i₀
    let hIn : AC.reg QSys Unit = I.iface.In i₀ := packQ_eq_reg_unit hIQ hIqIn
    let hOut : AC.reg QSys Unit = I.iface.Out i₀ := packQ_eq_reg_unit hIA hIqOut
    let p : HProg I (𝟙_ QSys ⊗ 𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) (Unit × Unit) :=
      HProg.map pre₀ <|
        HProg.ask (Q₂ := 𝟙_ QSys) i₀ (cast hIQ.symm ()) pre
          (fun _ => HProg.map post₁ (HProg.map post₂ (HProg.pure ((), ()))))
    (AC.reg QSys Unit ◁ writeP (C := QSys) () (𝟙_ QSys)) ▷ R.State ≫
      AC.run R (AC.Prog.case Unit (𝟙_ QSys) (𝟙_ QSys ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys))
        (((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv)
        (fun _ => AC.Prog.case Unit (𝟙_ QSys) (𝟙_ QSys) (λ_ _).hom
          (fun _ => p.toProg (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (𝟙_ QSys))))) =
    AC.run R (.call i₀ (𝟙_ QSys) ((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom hIn ≫ (λ_ _).inv)
      (.ret ((λ_ _).hom ≫ eqToHom hOut.symm ≫ (ρ_ (AC.reg QSys Unit)).inv))) ≫
      (AC.reg QSys Unit ◁ writeP (C := QSys) () (𝟙_ QSys)) ▷ R.State := by
  let _ := I.canQ i₀
  let _ := I.canA i₀
  intro hIn hOut p
  -- Every `AC.Prog.case Unit` collapses via `case_unit`, leaving just `R.step i₀` conjugated by
  -- `Unit` isomorphisms (`regUnitIso`, `writePUnitIso`) which cancel identically!
  simp only [AC.run, HProg.toProg, HProg.toProgK, AC.Prog.precomp, p, writeQ_none, writeP,
    case_unit, Category.assoc]
  have hpre :
      ((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ▷ R.State) ≫
        ((((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
        (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
        (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
        (α_ (𝟙_ QSys) _ R.State).inv ≫ ((λ_ _).hom ▷ R.State) ≫
        (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
        (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
        (α_ (𝟙_ QSys) _ R.State).inv ≫
        ((pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) ≫
        (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom =
      (((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom hIn ≫ (λ_ (I.iface.In i₀)).inv) ▷ R.State) ≫
        (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom := by
    have hunit : ∀ (f g : AC.reg QSys Unit ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ I.iface.In i₀),
        f ▷ R.State ≫ (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom =
          g ▷ R.State ≫ (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom := by
      intro f g
      have hfg : f = g := by
        let eCod : 𝟙_ QSys ⊗ I.iface.In i₀ ≅ 𝟙_ QSys :=
          (λ_ (I.iface.In i₀)).trans ((eqToIso hIn.symm).trans regUnitIso)
        have h1 : f ≫ eCod.hom = g ≫ eCod.hom :=
          (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
        exact (cancel_mono eCod.hom).mp h1
      rw [hfg]
    have hL :
        ((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ▷ R.State) ≫
          ((((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
            (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
          (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          (α_ (𝟙_ QSys) _ R.State).inv ≫ ((λ_ _).hom ▷ R.State) ≫
          (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          (α_ (𝟙_ QSys) _ R.State).inv ≫
          ((pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) =
        (((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ≫
          ((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫ (λ_ _).hom ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) := by
      have hmid : ∀ (X : QSys),
          (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ X) R.State).hom ≫
            (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) X R.State).hom) ≫
            (𝟙_ QSys ◁ ((regUnitIso.hom ▷ (X ⊗ R.State)) ≫ (λ_ (X ⊗ R.State)).hom)) ≫
            (α_ (𝟙_ QSys) X R.State).inv =
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ X) ≫ (λ_ X).hom)) ▷ R.State := by
        intro X
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (α_ (AC.reg QSys Unit) X R.State).hom,
          ← associator_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc]
        have h1 : (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ X) R.State).hom ≫
            (𝟙_ QSys ◁ (regUnitIso.hom ▷ X ▷ R.State)) =
            ((𝟙_ QSys ◁ (regUnitIso.hom ▷ X)) ▷ R.State) ≫ (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ X) R.State).hom := by
          rw [associator_naturality_middle]
        rw [reassoc_of% h1]
        congr 1; monoidal
      rw [reassoc_of% (hmid _), reassoc_of% (hmid _)]
      simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% hL]
    exact hunit _ _
  have hpost :
      (α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom)) ≫
        (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State) ≫
          (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv ≫
        ((post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) =
      (α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫
        (((λ_ (I.iface.Out i₀)).hom ≫ eqToHom hOut.symm ≫ (ρ_ (AC.reg QSys Unit)).inv ≫
          (AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) := by
    have hR :
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom)) ≫
        (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State) ≫
          (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv ≫
        ((post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) =
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ≫
          (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀) ≫ (λ_ (I.qOutObj i₀)).hom)) ≫
          post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) := by
      have hmid :
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
            (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom) ≫
            (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State)) ≫
              (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
            (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv =
          (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀) ≫
            (λ_ (I.qOutObj i₀)).hom)) ▷ R.State := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom,
          ← associator_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc]
        have h1 : (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
            (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀ ▷ R.State)) =
            ((𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀)) ▷ R.State) ≫
            (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ I.qOutObj i₀) R.State).hom := by
          rw [associator_naturality_middle]
        rw [reassoc_of% h1, comp_whiskerRight]
        monoidal
      simp only [Category.assoc]
      rw [reassoc_of% hmid]
      simp only [comp_whiskerRight, Category.assoc]
    have hunit2 : ∀ (f g : 𝟙_ QSys ⊗ I.iface.Out i₀ ⟶ AC.reg QSys Unit ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys)),
        f = g := by
      intro f g
      let eCod : AC.reg QSys Unit ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys) ≅ 𝟙_ QSys :=
        (AC.reg QSys Unit ◁ᵢ ((ρ_ (AC.reg QSys Unit)).trans regUnitIso)).trans
          ((ρ_ (AC.reg QSys Unit)).trans regUnitIso)
      exact (cancel_mono eCod.hom).mp
        ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)
    simp only [Category.assoc] at hR ⊢
    rw [hR]
    exact congrArg ((α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫ ·)
      (congrArg (· ▷ R.State) (hunit2 _ _))
  rw [case_eq_unit hIA]
  simp only [Category.assoc]
  rw [reassoc_of% hpre]
  simp only [comp_whiskerRight, Category.assoc] at hpost ⊢
  rw [hpost]

/-- Relabelling for `forwardM n`: `.Flush ↦ .Pass`. -/
def forwardMRel (n : ℕ) : AC.Relabel (QMEAS.E n).iface (forwardM.out n).iface where
  f | .Flush => .Pass
  hIn | .Flush => rfl
  hOut | .Flush => rfl

/-- Relabelling for `deliver M`: `.Flush ↦ .Deliver`. -/
def deliverRel (M : Type) [CanHold QSys M] :
    AC.Relabel (AUTH.E M).iface (deliver.out M).iface where
  f | .Flush => .Deliver
  hIn | .Flush => rfl
  hOut | .Flush => rfl

/-- Relabelling for `deliverR M`: `.Flush ↦ .Deliver`. -/
def deliverRRel (M : Type) [CanHold QSys M] :
    AC.Relabel (AUTHR.E M).iface (deliverR.out M).iface where
  f | .Flush => .Deliver
  hIn | .Flush => rfl
  hOut | .Flush => rfl

theorem forwardM_equiv_relay (n : ℕ) :
    AC.Converter.relay (forwardMRel n) ≈ forwardM n := by
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (forwardMRel n)) (β := forwardM n)
    (h := (forwardM.hsys n).initM) (init := Category.id_comp _) (answer := fun R j => ?_)).equiv
  cases j
  have hInit : (forwardM.hsys n).initM = writeP (C := QSys) () (𝟙_ QSys) := by
    simp only [HSystem.initM, forwardM.hsys, forwardM.init_eq, HProg.eval_pure]
  rw [hInit]
  dsimp only [forwardM, HSystem.conv, HSystem.answer, forwardM.hsys, AC.Converter.relay, forwardMRel]
  rw [forwardM.handle_out_Flush_eq]
  exact (run_unit_single_ask (I := QMEAS.E n) .Pass rfl rfl rfl rfl _ _ _ _ R).symm

theorem deliver_equiv_relay (M : Type) [CanHold QSys M] :
    AC.Converter.relay (deliverRel M) ≈ deliver M := by
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (deliverRel M)) (β := deliver M)
    (h := (deliver.hsys M).initM) (init := Category.id_comp _) (answer := fun R j => ?_)).equiv
  cases j
  have hInit : (deliver.hsys M).initM = writeP (C := QSys) () (𝟙_ QSys) := by
    simp only [HSystem.initM, deliver.hsys, deliver.init_eq, HProg.eval_pure]
  rw [hInit]
  dsimp only [deliver, HSystem.conv, HSystem.answer, deliver.hsys, AC.Converter.relay, deliverRel]
  rw [deliver.handle_out_Flush_eq]
  exact (run_unit_single_ask (I := AUTH.E M) .Deliver rfl rfl rfl rfl _ _ _ _ R).symm

theorem deliverR_equiv_relay (M : Type) [CanHold QSys M] :
    AC.Converter.relay (deliverRRel M) ≈ deliverR M := by
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (deliverRRel M)) (β := deliverR M)
    (h := (deliverR.hsys M).initM) (init := Category.id_comp _) (answer := fun R j => ?_)).equiv
  cases j
  have hInit : (deliverR.hsys M).initM = writeP (C := QSys) () (𝟙_ QSys) := by
    simp only [HSystem.initM, deliverR.hsys, deliverR.init_eq, HProg.eval_pure]
  rw [hInit]
  dsimp only [deliverR, HSystem.conv, HSystem.answer, deliverR.hsys, AC.Converter.relay, deliverRRel]
  rw [deliverR.handle_out_Flush_eq]
  exact (run_unit_single_ask (I := AUTHR.E M) .Deliver rfl rfl rfl rfl _ _ _ _ R).symm

end BlockerRelays

/-! ## Step 2: `AvailReal` and `AvailMid` flat systems -/

section Systems

variable (n m k ℓ t : ℕ)

/-- Benign 5-port interface `(KEY.H ℓ).sum (QIface.ofCIface (release.out ℓ))`. -/
abbrev AvailI (ℓ : ℕ) : QIface QSys := (KEY.H ℓ).sum (QIface.ofCIface (release.out ℓ))

/-- Target availability core interface `(KEY.H ℓ).iface ⊕ᵢ (release.out ℓ).iface`. -/
abbrev AvailIface (ℓ : ℕ) : AC.Interface QSys := (KEY.H ℓ).iface ⊕ᵢ (release.out ℓ).iface

/-- Relabelling from `(AvailI ℓ).iface` to `AvailIface ℓ`. -/
abbrev availRel (ℓ : ℕ) : AC.Relabel (AvailI ℓ).iface (AvailIface ℓ) :=
  QIface.sumRelabel (KEY.H ℓ) (QIface.ofCIface (release.out ℓ))

/-- Real benign system: `RUN .real` with Eve's ports replaced by a single `Flush` calling
`qm.Pass`, `ab.Deliver`, `ba.Deliver`, `vb.Deliver` in sequence. -/
def availRealHandle (n m k ℓ t : ℕ) :
    (j : (AvailI ℓ).Port) → (AvailI ℓ).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((AvailI ℓ).qInObj j ⊗ Qubits n)
      ((AvailI ℓ).qOutObj j ⊗ Qubits n)
      ((AvailI ℓ).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), q, s => runHandle .real n m k ℓ t (.inl (.inl .Start)) q s
  | .inl (.inl .Get), q, s => runHandle .real n m k ℓ t (.inl (.inl .Get)) q s
  | .inl (.inr .Start), q, s => runHandle .real n m k ℓ t (.inl (.inr .Start)) q s
  | .inl (.inr .Get), q, s => runHandle .real n m k ℓ t (.inl (.inr .Get)) q s
  | .inr release.out.Tag.Flush, _, s =>
      if s.aliceSent && !s.taken && !s.ready then
        .map (𝟙_ QSys ◁ (AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ)) <|
          .pure ((), { s with
            taken := true, ready := true,
            abDelivered := s.abDelivered || s.answered,
            baDelivered := s.baDelivered || s.measured,
            vbDelivered := s.vbDelivered || s.judged })
      else
        .pure ((), { s with
          abDelivered := s.abDelivered || s.answered,
          baDelivered := s.baDelivered || s.measured,
          vbDelivered := s.vbDelivered || s.judged })

abbrev AvailReal (n m k ℓ t : ℕ) : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n
  init := runInit n m k ℓ t
  handle := availRealHandle n m k ℓ t

/-- Purely classical state for `AvailMid honestOnly` (`Q = 𝟙_ QSys`). -/
structure AvailMidState (n ℓ : ℕ) where
  key : Bits ℓ
  θ : Bits n
  θ' : Bits n
  aliceSent : Bool
  arrived : Bool
  bobMeasured : Bool
  baDone : Bool
  answered : Bool
  abDone : Bool
  judged : Bool
  vbDone : Bool

def AvailMidState.equivTuple (n ℓ : ℕ) : AvailMidState n ℓ ≃
    (Bits ℓ × (Bits n × Bits n)) ×
    ((Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool)) where
  toFun s := ((s.key, (s.θ, s.θ')),
    ((s.aliceSent, s.arrived), (s.bobMeasured, s.baDone),
     (s.answered, s.abDone), (s.judged, s.vbDone)))
  invFun p :=
    { key := p.1.1, θ := p.1.2.1, θ' := p.1.2.2,
      aliceSent := p.2.1.1, arrived := p.2.1.2, bobMeasured := p.2.2.1.1,
      baDone := p.2.2.1.2, answered := p.2.2.2.1.1, abDone := p.2.2.2.1.2,
      judged := p.2.2.2.2.1, vbDone := p.2.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by
    rcases p with ⟨⟨_, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl

instance (n ℓ : ℕ) : DecidableEq (AvailMidState n ℓ) := Classical.decEq _
instance (n ℓ : ℕ) : Fintype (AvailMidState n ℓ) :=
  Fintype.ofEquiv _ (AvailMidState.equivTuple n ℓ).symm
instance (n ℓ : ℕ) : Nonempty (AvailMidState n ℓ) :=
  ⟨(AvailMidState.equivTuple n ℓ).symm
    (((fun _ => false, (fun _ => false, fun _ => false)),
      ((false, false), (false, false), (false, false), (false, false))))⟩
instance (n ℓ : ℕ) : CanHold QSys (AvailMidState n ℓ) := inferInstance

def availMidInit (n ℓ : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (𝟙_ QSys) (AvailMidState n ℓ) :=
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun key =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .pure { key, θ, θ', aliceSent := false, arrived := false, bobMeasured := false,
          baDone := false, answered := false, abDone := false, judged := false, vbDone := false }

def availMidHandle (honestOnly : Bool) (n m k ℓ : ℕ) :
    (j : (AvailI ℓ).Port) → (AvailI ℓ).Q j → AvailMidState n ℓ →
    HProg (QIface.empty (C := QSys))
      ((AvailI ℓ).qInObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).qOutObj j ⊗ 𝟙_ QSys)
      ((AvailI ℓ).A j × AvailMidState n ℓ)
  | .inl (.inl .Start), _, s => .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDone then
        let ok := honestOnly || decide (m + k ≤ (agree s.θ s.θ').length)
        .pure (if s.vbDone && ok then some s.key else none, { s with answered := true })
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.arrived && !s.bobMeasured then
        .pure ((), { s with bobMeasured := true })
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.bobMeasured && s.abDone then
        let ok := honestOnly || decide (m + k ≤ (agree s.θ s.θ').length)
        .pure (if ok then some s.key else none, { s with judged := true })
      else
        .pure (none, s)
  | .inr release.out.Tag.Flush, _, s =>
      .pure ((), { s with
        arrived := s.arrived || s.aliceSent,
        baDone := s.baDone || s.bobMeasured,
        abDone := s.abDone || s.answered,
        vbDone := s.vbDone || s.judged })

/-- Purely classical intermediate benign system (`honestOnly = false`: aborts when
`(agree θ θ').length < m + k`; `honestOnly = true`: always succeeds). -/
abbrev AvailMid (honestOnly : Bool) (n m k ℓ : ℕ) :
    HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := AvailMidState n ℓ
  canS := inferInstance
  Q := 𝟙_ QSys
  init := availMidInit n ℓ
  handle := availMidHandle honestOnly n m k ℓ

end Systems

/-! ## Step 3: Real benign world equals `AvailReal` (`obs_avail_real`) -/

section RealToAvailReal

variable (n m k ℓ t : ℕ)

/-- Combined real blocking converter `βR` in `post_secure.statement`. -/
abbrev postBetaR : AC.Converter (EPostIface n m k ℓ t) (release.out ℓ).iface :=
  ((forwardM n).par ((deliver (AliceMsg n m k ℓ t)).par
    ((deliverR (BobMsg n)).par (deliverR Bool)))).comp (post_secure.zeta n m k ℓ t)

/-- The 4-port relabelling from `EPostIface` to the adapter's inside interface, sending the 4
`Flush` ports to `qm.Pass`, `ab.Deliver`, `ba.Deliver`, `vb.Deliver`. -/
def allFlushRel : AC.Relabel (EPostIface n m k ℓ t)
    ((forwardM.out n).iface ⊕ᵢ ((deliver.out (AliceMsg n m k ℓ t)).iface ⊕ᵢ
      ((deliverR.out (BobMsg n)).iface ⊕ᵢ (deliverR.out Bool).iface))) :=
  (forwardMRel n).sum ((deliverRel (AliceMsg n m k ℓ t)).sum
    ((deliverRRel (BobMsg n)).sum (deliverRRel Bool)))

theorem postBetaR_equiv :
    postBetaR n m k ℓ t ≈
      (AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t) := by
  have hpar_relay : ∀ {P₁ Q₁ P₂ Q₂ : AC.Interface QSys} (m₁ : AC.Relabel P₁ Q₁) (m₂ : AC.Relabel P₂ Q₂),
      AC.Converter.relay (m₁.sum m₂) ≈ (AC.Converter.relay m₁).par (AC.Converter.relay m₂) := by
    intro P₁ Q₁ P₂ Q₂ m₁ m₂
    refine AC.Converter.q_eq_q.mp ?_
    rw [AC.Converter.q_par, MonoidalCategory.tensorHom_def, AC.q_parL_relay, AC.q_parR_relay, AC.q_relay_comp]
    exact AC.q_relay_congr fun j => by cases j <;> rfl
  have h1 : AC.Converter.relay (allFlushRel n m k ℓ t) ≈
      (AC.Converter.relay (forwardMRel n)).par
        ((AC.Converter.relay (deliverRel (AliceMsg n m k ℓ t))).par
          ((AC.Converter.relay (deliverRRel (BobMsg n))).par
            (AC.Converter.relay (deliverRRel Bool)))) :=
    (hpar_relay _ _).trans
      ((AC.Converter.Equiv.refl _).par
        ((hpar_relay _ _).trans
          ((AC.Converter.Equiv.refl _).par (hpar_relay _ _))))
  have hpar : (AC.Converter.relay (forwardMRel n)).par
        ((AC.Converter.relay (deliverRel (AliceMsg n m k ℓ t))).par
          ((AC.Converter.relay (deliverRRel (BobMsg n))).par
            (AC.Converter.relay (deliverRRel Bool)))) ≈
      (forwardM n).par ((deliver (AliceMsg n m k ℓ t)).par
        ((deliverR (BobMsg n)).par (deliverR Bool))) :=
    (forwardM_equiv_relay n).par
      ((deliver_equiv_relay (AliceMsg n m k ℓ t)).par
        ((deliverR_equiv_relay (BobMsg n)).par (deliverR_equiv_relay Bool)))
  exact (h1.trans hpar).symm.comp_left (post_secure.zeta n m k ℓ t)

/-- Stepping `RUN .real` sequentially through `qm.Pass`, `ab.Deliver`, `ba.Deliver`, `vb.Deliver`
equals `AvailReal`'s `Flush` step. -/
private theorem run_four_flushes_eq_availReal :
    let R := (RUN .real n m k ℓ t).res
    let S := R.State
    let passS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inl .Pass)) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let abS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inr (.inl .Deliver))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let baS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inr (.inr (.inl .Deliver)))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let vbS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inr (.inr (.inr .Deliver)))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    ((regUnitIso.hom ▷ S) ≫ (λ_ S).hom ≫ passS ≫ abS ≫ baS ≫ vbS ≫
      (λ_ S).inv ≫ (AC.Register.point () ▷ S)) =
      (AvailReal n m k ℓ t).stepM (.inr release.out.Tag.Flush) := by
  intro R S passS abS baS vbS
  refine step_written_ext (C := QSys) (q := none) (Qubits n) _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
  · have hpin : pinQ (C := QSys) Unit none = 𝟙 (AC.reg QSys Unit) := by
      unfold pinQ pinReg readP packQIso
      rw [case_unit]
      simp only [Iso.symm_hom, Iso.symm_inv, writeP, Category.assoc]
      have h1 : (ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
          (λ_ (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫
          (ρ_ (AC.reg QSys Unit)).hom = regUnitIso.hom ≫ regUnitIso.inv := by
        have e : regUnitIso.hom ≫ regUnitIso.inv = 𝟙 (AC.reg QSys Unit) := regUnitIso.hom_inv_id
        have hdisc : ∀ f g : AC.reg QSys Unit ⟶ 𝟙_ QSys, f = g := fun _ _ =>
          (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
        calc _ = ((ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
              (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
              (λ_ (𝟙_ QSys)).hom) ≫
              ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom) := by
                simp only [Category.assoc]
          _ = regUnitIso.hom ≫ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom) := by
                rw [hdisc ((ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
                  (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
                  (λ_ (𝟙_ QSys)).hom) regUnitIso.hom]
          _ = regUnitIso.hom ≫ regUnitIso.inv := by
                congr 1
                have h2 : (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom =
                    AC.Register.point () := by
                  rw [rightUnitor_naturality, ← MonoidalCategory.unitors_equal]; simp
                exact h2
      rw [h1, regUnitIso.hom_inv_id]
    rw [hpin, id_whiskerRight, Category.id_comp]
  · exact (AvailReal n m k ℓ t).pin_in_step (.inr .Flush)
  · dsimp only [packQ]
    have hp : pinReg (RunState n m k ℓ t) (Qubits n) ≫ passS = passS := by
      dsimp only [passS, S, R, HSystem.res]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        reassoc_of% ((RUN .real n m k ℓ t).pin_step (.inr (.inl .Pass)))]
    have hcomp : ((AC.reg QSys Unit ◁ pinReg (RunState n m k ℓ t) (Qubits n)) ≫
        (regUnitIso.hom ▷ S)) = (regUnitIso.hom ▷ S) ≫ (𝟙_ QSys ◁ pinReg _ _) := by
      rw [whisker_exchange]
    rw [reassoc_of% hcomp, leftUnitor_naturality_assoc, reassoc_of% hp]
  · exact (AvailReal n m k ℓ t).pin_step (.inr .Flush)
  · cases q
    rw [(AvailReal n m k ℓ t).step_written (.inr .Flush) () s]
    have hstep1 : ∀ (step : AC.reg QSys Unit ⊗ S ⟶ AC.reg QSys Unit ⊗ S)
        (s₀ : RunState n m k ℓ t) (f : Qubits n ⟶ Qubits n) (s₁ : RunState n m k ℓ t),
        (writeQ (C := QSys) () none ⊗ₘ writeP s₀ (Qubits n)) ≫ step =
          ((𝟙_ QSys ◁ f) ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₁ (Qubits n))) →
        writeP s₀ (Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
          step ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom =
          f ≫ writeP s₁ (Qubits n) := by
      intro step s₀ f s₁ heq
      have hl : writeP s₀ (Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) =
          (λ_ (Qubits n)).inv ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₀ (Qubits n)) := by
        dsimp only [S, R, HSystem.res]
        simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
      rw [reassoc_of% hl, reassoc_of% heq]
      simp only [writeQ_none, MonoidalCategory.tensorHom_def, Category.assoc]
      have hr : (AC.Register.point () ▷ Qubits n) ≫ (AC.reg QSys Unit ◁ writeP s₁ (Qubits n)) ≫
          (regUnitIso.hom ▷ S) ≫ (λ_ S).hom = (λ_ (Qubits n)).hom ≫ writeP s₁ (Qubits n) := by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
        change (𝟙_ QSys ◁ writeP s₁ (Qubits n)) ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ S) ≫
          (λ_ S).hom = _
        rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, leftUnitor_naturality]
      dsimp only [packQ]
      rw [hr, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    have hpass : writeP s (Qubits n) ≫ passS =
        if s.aliceSent && !s.taken && !s.ready then
          (AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ) ≫
            writeP { s with taken := true, ready := true } (Qubits n)
        else writeP s (Qubits n) := by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inl .Pass)) () s
      dsimp only [RUN, runHandle] at h
      split_ifs with hc
      · simp only [hc, ↓reduceIte, HProg.eval_map, HProg.eval_pure] at h
        have hf : (λ_ (Qubits n)).hom ≫ AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ ≫
            (λ_ (Qubits n)).inv = 𝟙_ QSys ◁ (AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ) := by
          rw [← Category.assoc (AC.Affine.discard _), ← leftUnitor_naturality_assoc,
            Iso.hom_inv_id, Category.comp_id]
        rw [hf] at h
        exact hstep1 (R.step (.inr (.inl .Pass))) s _ _ h
      · simp only [hc] at h
        have h' := hstep1 (R.step (.inr (.inl .Pass))) s (𝟙 _) s (by
          rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
        rwa [Category.id_comp] at h'
    have hab : ∀ s₀, writeP s₀ (Qubits n) ≫ abS =
        writeP { s₀ with abDelivered := s₀.abDelivered || s₀.answered } (Qubits n) := fun s₀ => by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inr (.inl .Deliver))) () s₀
      dsimp only [RUN, runHandle] at h
      simp only [HProg.eval_pure] at h
      have h' := hstep1 (R.step (.inr (.inr (.inl .Deliver)))) s₀ (𝟙 _) _ (by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
      rwa [Category.id_comp] at h'
    have hba : ∀ s₀, writeP s₀ (Qubits n) ≫ baS =
        writeP { s₀ with baDelivered := s₀.baDelivered || s₀.measured } (Qubits n) := fun s₀ => by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inr (.inr (.inl .Deliver)))) () s₀
      dsimp only [RUN, runHandle] at h
      simp only [HProg.eval_pure] at h
      have h' := hstep1 (R.step (.inr (.inr (.inr (.inl .Deliver))))) s₀ (𝟙 _) _ (by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
      rwa [Category.id_comp] at h'
    have hvb : ∀ s₀, writeP s₀ (Qubits n) ≫ vbS =
        writeP { s₀ with vbDelivered := s₀.vbDelivered || s₀.judged } (Qubits n) := fun s₀ => by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inr (.inr (.inr .Deliver)))) () s₀
      dsimp only [RUN, runHandle] at h
      simp only [HProg.eval_pure] at h
      have h' := hstep1 (R.step (.inr (.inr (.inr (.inr .Deliver))))) s₀ (𝟙 _) _ (by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
      rwa [Category.id_comp] at h'
    have hpreW : (writeQ (C := QSys) () none ⊗ₘ writeP s (Qubits n)) ≫
        (regUnitIso.hom ▷ S) ≫ (λ_ S).hom = (λ_ (Qubits n)).hom ≫ writeP s (Qubits n) := by
      dsimp only [S, R, HSystem.res]
      simp only [writeQ_none, MonoidalCategory.tensorHom_def, Category.assoc]
      rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
      change (𝟙_ QSys ◁ writeP s (Qubits n)) ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ S) ≫
        (λ_ _).hom = _
      rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, leftUnitor_naturality]
    have hpostW : ∀ s₁, writeP s₁ (Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) =
        (λ_ (Qubits n)).inv ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₁ (Qubits n)) := fun s₁ => by
      dsimp only [S, R, HSystem.res]
      simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
    simp only
    rw [reassoc_of% hpreW, reassoc_of% hpass]
    dsimp only [AvailReal, availRealHandle]
    split_ifs with hc
    · simp only [Category.assoc, reassoc_of% (hab _), reassoc_of% (hba _), reassoc_of% (hvb _),
        hpostW, HProg.eval_map, HProg.eval_pure]
      rw [← leftUnitor_naturality_assoc, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
    · simp only [reassoc_of% (hab _), reassoc_of% (hba _), reassoc_of% (hvb _),
        hpostW, HProg.eval_pure]
      rw [Iso.hom_inv_id_assoc]

/-- Running a single `Eff.ask i ()` step of a `Unit ↦ Unit` classical program against `R`. -/
private theorem run_eff_ask_unit {I : CIface QSys} (R : AC.Resource I.iface)
    (i : I.Port) (hQ : I.Q i = Unit) (hA : I.A i = Unit)
    {α : Type} (c : I.A i → ACLang.Eff I α) {B : QSys}
    (k : α → AC.Prog I.iface (𝟙_ QSys) B) :
    letI := I.canQ i
    letI := I.canA i
    AC.run R ((ACLang.Eff.ask i (cast hQ.symm ()) c).toProg (Γ := []) k) =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫ R.step i ≫
        (eqToHom (reg_eq_of_eq hA) ▷ R.State) ≫
        (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv ≫
        AC.run R ((c (cast hA.symm ())).toProg (Γ := []) k) := by
  let _ := I.canQ i
  let _ := I.canA i
  simp only [ACLang.Eff.toProg, ACLang.callAt, ACLang.caseAt, ACLang.intro, ACLang.split,
    ACLang.join, ACLang.appendIso, ACLang.ctx, Iso.symm_symm_eq, Iso.symm_hom, Iso.symm_inv,
    AC.run_precomp, AC.run, case_eq_unit hA, Category.assoc]
  -- Simplify the pre-step and post-step monoidal bookkeeping around `R.step i`.
  have hpre :
      (((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫
        (AC.Register.point (cast hQ.symm ()) ▷ 𝟙_ QSys))) ≫ (λ_ _).hom) ▷ R.State) ≫
      ((β_ (I.iface.In i) (𝟙_ QSys)).hom ▷ R.State) ≫
      (α_ (𝟙_ QSys) (I.iface.In i) R.State).hom =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫
        (λ_ (I.iface.In i ⊗ R.State)).inv := by
    rw [point_cast_unit hQ]
    have h1 : ∀ (X : QSys) (p : 𝟙_ QSys ⟶ X),
        ((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (p ▷ 𝟙_ QSys))) ≫
          (λ_ (X ⊗ 𝟙_ QSys)).hom ≫ (β_ X (𝟙_ QSys)).hom) ▷ R.State ≫
          (α_ (𝟙_ QSys) X R.State).hom =
        (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (p ▷ R.State) ≫ (λ_ (X ⊗ R.State)).inv := by
      intro X p
      have hp : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (p ▷ 𝟙_ QSys))) ≫
          (λ_ (X ⊗ 𝟙_ QSys)).hom ≫ (β_ X (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ p) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftUnitor_naturality_assoc,
          BraidedCategory.braiding_naturality_left]
        have hβ : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv) ≫
            (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).hom ≫ (β_ (𝟙_ QSys) (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).inv := by
          rw [braiding_tensorUnit_right]; monoidal
        rw [reassoc_of% hβ]
      rw [hp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, associator_naturality_middle]
      have hl : (λ_ (𝟙_ QSys)).inv ▷ R.State ≫ (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).hom =
          (λ_ (𝟙_ QSys ⊗ R.State)).inv := by monoidal
      rw [reassoc_of% hl, ← leftUnitor_inv_naturality]
    have h1' := h1 (I.iface.In i) (AC.Register.point () ≫ eqToHom (reg_eq_of_eq hQ.symm))
    simp only [comp_whiskerRight, Category.assoc] at h1' ⊢
    exact h1'
  have hpost :
      (α_ (𝟙_ QSys) (I.iface.Out i) R.State).inv ≫
      ((β_ (𝟙_ QSys) (I.iface.Out i)).hom ▷ R.State) ≫
      ((λ_ (I.iface.Out i ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
      (α_ (𝟙_ QSys) (I.iface.Out i ⊗ 𝟙_ QSys) R.State).hom ≫
      (𝟙_ QSys ◁ (α_ (I.iface.Out i) (𝟙_ QSys) R.State).hom) ≫
      (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hA) ≫ regUnitIso.hom) ▷ (𝟙_ QSys ⊗ R.State)) ≫
        (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
      (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ R.State) =
      (λ_ (I.iface.Out i ⊗ R.State)).hom ≫
        (eqToHom (reg_eq_of_eq hA) ▷ R.State) ≫
        (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv := by
    have h2 : ∀ (X : QSys) (d : X ⟶ 𝟙_ QSys),
        (α_ (𝟙_ QSys) X R.State).inv ≫
        ((β_ (𝟙_ QSys) X).hom ▷ R.State) ≫
        ((λ_ (X ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
        (α_ (𝟙_ QSys) (X ⊗ 𝟙_ QSys) R.State).hom ≫
        (𝟙_ QSys ◁ (α_ X (𝟙_ QSys) R.State).hom) ≫
        (𝟙_ QSys ◁ ((d ▷ (𝟙_ QSys ⊗ R.State)) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ R.State) =
        (λ_ (X ⊗ R.State)).hom ≫ (d ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv := by
      intro X d
      rw [MonoidalCategory.whiskerLeft_comp (𝟙_ QSys) (d ▷ (𝟙_ QSys ⊗ R.State)), Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_left,
        MonoidalCategory.whiskerLeft_comp_assoc]
      have hpull : (α_ (𝟙_ QSys) (X ⊗ 𝟙_ QSys) R.State).hom ≫
          (𝟙_ QSys ◁ (d ▷ 𝟙_ QSys ▷ R.State)) =
          ((𝟙_ QSys ◁ (d ▷ 𝟙_ QSys)) ▷ R.State) ≫ (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) R.State).hom := by
        rw [associator_naturality_middle]
      rw [reassoc_of% hpull]
      have hpull2 : ((β_ (𝟙_ QSys) X).hom ▷ R.State) ≫ ((λ_ (X ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
          ((𝟙_ QSys ◁ (d ▷ 𝟙_ QSys)) ▷ R.State) =
          (((𝟙_ QSys ◁ d) ≫ (β_ (𝟙_ QSys) (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).inv) ▷ R.State) := by
        simp only [← comp_whiskerRight]
        congr 1
        rw [← leftUnitor_inv_naturality, ← BraidedCategory.braiding_naturality_right_assoc]
      rw [reassoc_of% hpull2, comp_whiskerRight_assoc]
      have hleft : (α_ (𝟙_ QSys) X R.State).inv ≫ ((𝟙_ QSys ◁ d) ▷ R.State) =
          (λ_ (X ⊗ R.State)).hom ≫ (d ▷ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).inv ≫
            (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv := by
        rw [← associator_inv_naturality_middle, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% hleft]
      congr 1; congr 1
      simp only [braiding_tensorUnit_left, comp_whiskerRight, Category.assoc]
      monoidal
    have h2' := h2 (I.iface.Out i) (eqToHom (reg_eq_of_eq hA) ≫ regUnitIso.hom)
    simp only [comp_whiskerRight, Category.assoc] at h2' ⊢
    exact h2'
  rw [reassoc_of% hpre, ← leftUnitor_inv_naturality_assoc, reassoc_of% hpost, Iso.inv_hom_id_assoc]

private theorem run_eff_ask_unit' {I : CIface QSys} (R : AC.Resource I.iface)
    (i : I.Port) (hQ : I.Q i = Unit) (hA : I.A i = Unit)
    {α : Type} (c : I.A i → ACLang.Eff I α) {B : QSys}
    (k : α → AC.Prog I.iface (𝟙_ QSys) B)
    (f : AC.reg QSys Unit ⊗ R.State ⟶ AC.reg QSys Unit ⊗ R.State)
    (hf : (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫ R.step i ≫
      (eqToHom (reg_eq_of_eq hA) ▷ R.State) = f) :
    letI := I.canQ i
    letI := I.canA i
    AC.run R ((ACLang.Eff.ask i (cast hQ.symm ()) c).toProg (Γ := []) k) =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        f ≫ (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv ≫
        AC.run R ((c (cast hA.symm ())).toProg (Γ := []) k) := by
  let _ := I.canQ i; let _ := I.canA i
  rw [run_eff_ask_unit R i hQ hA c k, ← hf]
  simp only [Category.assoc]

/-- Exact simulation from `AvailReal` to `AC.attach (parR (KEY.H ℓ) ((relay allFlushRel).comp zeta)) ((RUN .real).res.restrict postRel)`. -/
def availRealHom :
    AC.Resource.Hom
      ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))
      (AC.attach
        (AC.Converter.parR (KEY.H ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))
        ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))) where
  h := (λ_ _).inv ≫
    (((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)).init ▷ _)
  init := by
    simp only [AC.Resource.restrict, HSystem.res, AC.attach, AC.Converter.parR,
      AvailReal, RUN, HSystem.initM]
    monoidal
  step j := by
    rcases j with h | f
    · -- Honest ports `A.Start, A.Get, B.Start, B.Get`: `parR` passes straight through!
      have hst : (AvailReal n m k ℓ t).stepM (.inl h) = (RUN .real n m k ℓ t).stepM (.inl h) := by
        rcases h with a | b
        · cases a <;> (unfold HSystem.stepM; rfl)
        · cases b <;> (unfold HSystem.stepM; rfl)
      have heq_step : ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t)).step (.inl h) =
          (AvailReal n m k ℓ t).stepM (.inl h) := by
        rcases h with a | b
        · cases a <;>
            (dsimp only [AC.Resource.restrict, HSystem.res, postRel, sumFlatRel,
              QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim,
              Function.comp, _root_.id];
             simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, hst])
        · cases b <;>
            (dsimp only [AC.Resource.restrict, HSystem.res, postRel, sumFlatRel,
              QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim,
              Function.comp, _root_.id];
             simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, hst])
      dsimp only [AC.attach, AC.Converter.parR]
      rw [AC.run_pass, heq_step]
      dsimp only [AC.Resource.restrict, HSystem.res, availRel, QIface.sumRelabel]
      set Cinit := ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)).init
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
      have hb : ∀ {A B S T : QSys} (f : A ⊗ S ⟶ B ⊗ S) (c : 𝟙_ QSys ⟶ T),
          (A ◁ ((λ_ S).inv ≫ (c ▷ S))) ≫ (α_ A T S).inv ≫ ((β_ A T).hom ▷ S) ≫
            (α_ T A S).hom ≫ (T ◁ f) ≫ (α_ T B S).inv ≫ ((β_ B T).inv ▷ S) ≫ (α_ B T S).hom =
          f ≫ (B ◁ ((λ_ S).inv ≫ (c ▷ S))) := by
        intro A B S T f c
        have h1 : (A ◁ ((λ_ S).inv ≫ (c ▷ S))) ≫ (α_ A T S).inv ≫ ((β_ A T).hom ▷ S) ≫
            (α_ T A S).hom = (λ_ (A ⊗ S)).inv ≫ (c ▷ (A ⊗ S)) := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
            ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
            comp_whiskerRight_assoc, associator_naturality_left]
          have hc : (A ◁ (λ_ S).inv) ≫ (α_ A (𝟙_ QSys) S).inv ≫ ((β_ A (𝟙_ QSys)).hom ▷ S) ≫
              (α_ (𝟙_ QSys) A S).hom = (λ_ (A ⊗ S)).inv := by
            rw [braiding_tensorUnit_right, comp_whiskerRight_assoc]; monoidal
          rw [reassoc_of% hc]
        have h2 : (c ▷ (B ⊗ S)) ≫ (α_ T B S).inv ≫ ((β_ B T).inv ▷ S) ≫ (α_ B T S).hom =
            (λ_ (B ⊗ S)).hom ≫ (B ◁ ((λ_ S).inv ≫ (c ▷ S))) := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight_assoc,
            associator_naturality_middle]
          have hc : (α_ (𝟙_ QSys) B S).inv ≫ ((β_ B (𝟙_ QSys)).inv ▷ S) ≫ (α_ B (𝟙_ QSys) S).hom =
              (λ_ (B ⊗ S)).hom ≫ (B ◁ (λ_ S).inv) := by
            rw [braiding_inv_tensorUnit_right, comp_whiskerRight_assoc]; monoidal
          rw [reassoc_of% hc, ← MonoidalCategory.whiskerLeft_comp]
        rw [reassoc_of% h1, ← whisker_exchange_assoc, h2, ← leftUnitor_inv_naturality_assoc,
          Iso.inv_hom_id_assoc]
      exact (hb _ Cinit).symm
    · -- `Flush` port: unfold `post_secure.adapter` via 4× `run_eff_ask_unit` and close with `run_four_flushes_eq_availReal`!
      cases f
      have hR := run_four_flushes_eq_availReal n m k ℓ t
      have hL_step : ((AvailReal n m k ℓ t).res.restrict (availRel ℓ)).step (.inr .Flush) =
          (AvailReal n m k ℓ t).stepM (.inr .Flush) := by
        dsimp only [AC.Resource.restrict, HSystem.res, availRel, QIface.sumRelabel, _root_.id]
        simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
      have hparR : (AC.Converter.parR (KEY.H ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))).answer
          (.inr .Flush) =
          (((AC.Converter.relay (allFlushRel n m k ℓ t)).comp
            (post_secure.zeta n m k ℓ t)).answer .Flush).embedR := rfl
      rw [hL_step, AC.attach_step, hparR, AC.run_embedR, AC.run_comp_answer]
      rw [post_secure.zeta.eq_def, AC.run_comp_answer]
      rw [AC.run_iso' (AC.attachRelayIso _ _), AC.run_iso' ((AC.attachRelayIso _ _).restrict _)]
      rw [post_secure.adapter.eq_def]
      dsimp only [ACLang.CIface.Handler.conv, ACLang.CIface.Handler.answer,
        ACLang.readVals, ACLang.writeVals, ACLang.Eff.query]
      simp only [AC.run_precomp, AC.run, case_unit, Bind.bind, Pure.pure,
        ACLang.Eff.bind, Category.assoc]
      have hcl : ∀ {P : AC.Interface QSys} [IsEmpty P.Port] (p : AC.Prog P (𝟙_ QSys) (𝟙_ QSys)),
          p.close = 𝟙 (𝟙_ QSys) := fun p =>
        (AC.Affine.discard_unique p.close).trans (AC.Affine.discard_unique _).symm
      rw [run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inl .Pass)))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliverRel, deliverRRel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inr (.inl .Deliver))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliverRel, deliverRRel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inr (.inr (.inl .Deliver)))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliverRel, deliverRRel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inr (.inr (.inr .Deliver)))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliverRel, deliverRRel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id])]
      rw [← hR]
      simp only [AC.Resource.Iso.restrict, AC.attachRelayIso,
        AC.attach, AC.Resource.restrictR, AC.Resource.restrict,
        HSystem.res, AC.Converter.relay, allFlushRel, forwardMRel, deliverRel,
        deliverRRel, postRel, ePostRel, sumFlatRel, QIface.sumRelabel, AC.Relabel.comp,
        AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim, Function.comp, _root_.id,
        ACLang.Eff.toProg, AC.run, hcl, packQ, MonoidalCategory.tensorHom_def,
        id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      monoidal

/-- Real benign world observations equal `AvailReal` observations. -/
theorem obs_avail_real (D : AC.Distinguisher (AvailIface ℓ)) :
    AC.obs ((((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
      (AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t))).comp D) =
      (AC.attach D ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))).obs := by
  -- 1. Move `parR _ postBetaR` onto `D`, then apply `PostRun.obs_real_eq_run`.
  have h1 :
      AC.obs ((((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
        (AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t))).comp D) =
      AC.obs (((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
        ((AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t)).comp D)) := by
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp]
    exact (AC.attachCompIso (AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t)) D
      ((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).toRes).obs_eq.symm
  rw [h1, PostRun.obs_real_eq_run n m k ℓ t]
  -- 2. Replace `postBetaR` by `(relay allFlushRel).comp zeta` using `postBetaR_equiv`!
  have h2 :
      (AC.attach ((AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t)).comp D)
        ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach ((AC.Converter.parR (KEY.H ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))).comp D)
        ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
    have heq : AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t) ≈
        AC.Converter.parR (KEY.H ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)) :=
      AC.Converter.q_eq_q.mp (by
        simp only [AC.Converter.q_parR, AC.Converter.q_eq_q.mpr (postBetaR_equiv n m k ℓ t)])
    have hconv : ((resToConv ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).comp
        (AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t))) ≈
        ((resToConv ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).comp
          (AC.Converter.parR (KEY.H ℓ).iface
            ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))) :=
      AC.Converter.Equiv.comp_right _ heq
    have hobs := AC.obs_congr (hconv.comp_left D)
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp, AC.toRes_comp] at hobs
    have hobs' :
        (AC.attach D (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t))
          ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t)))).obs =
        (AC.attach D (AC.attach (AC.Converter.parR (KEY.H ℓ).iface
            ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))
          ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t)))).obs := hobs
    have ha1 := (AC.attachCompIso (AC.Converter.parR (KEY.H ℓ).iface (postBetaR n m k ℓ t)) D
      ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
    have ha2 := (AC.attachCompIso (AC.Converter.parR (KEY.H ℓ).iface
      ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))) D
      ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
    exact ha1.trans (hobs'.trans ha2.symm)
  rw [h2]
  have ha := (AC.attachCompIso (AC.Converter.parR (KEY.H ℓ).iface
      ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))) D
      ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
  rw [ha]
  exact ((availRealHom n m k ℓ t).under D).obs_eq.symm

end RealToAvailReal

/-! ## Step 4: Bridge 4a (`AvailMid false ⟶ AvailReal`, 0 error) -/

section Bridge4a

variable (n m k ℓ t : ℕ)

/-- Solve for the hash offset `b` so that `hash (A, b) r = key`. -/
def solveOffset {m ℓ : ℕ} (A : Fin ℓ → Fin m → Bool) (r : Bits m) (key : Bits ℓ) : Bits ℓ :=
  fun j => xor (key j) (hash (A, fun _ => false) r j)

theorem hash_solveOffset {m ℓ : ℕ} (A : Fin ℓ → Fin m → Bool) (r : Bits m) (key : Bits ℓ) :
    hash (A, solveOffset A r key) r = key := by
  funext j
  rw [hash_eq_xor]
  simp only [solveOffset]
  generalize hash (A, fun _ => false) r j = c
  cases key j <;> cases c <;> rfl

/-- Bijection `Bits ℓ ≃ Bits ℓ` solving for the hash offset (or identity when `sift = none`). -/
def offsetEquiv (θ θ' x : Bits n) (π : TestSet m k) (A : Fin ℓ → Fin m → Bool) :
    Bits ℓ ≃ Bits ℓ where
  toFun key :=
    match sift m k θ θ' with
    | some p => solveOffset A (rawKey x p π) key
    | none => key
  invFun b :=
    match sift m k θ θ' with
    | some p => hash (A, b) (rawKey x p π)
    | none => b
  left_inv key := by
    cases hs : sift m k θ θ' with
    | none => rfl
    | some p => exact hash_solveOffset A (rawKey x p π) key
  right_inv b := by
    cases hs : sift m k θ θ' with
    | none => rfl
    | some p =>
      funext j
      simp only [solveOffset]
      rw [hash_eq_xor (A, b) (rawKey x p π) j]
      dsimp only
      generalize hash (A, fun _ => false) (rawKey x p π) j = c
      cases b j <;> cases c <;> rfl

/-- Classical normalizer on `AvailMidState` enforcing the flag monotonicity chain
`vbDone → judged → abDone → answered → baDone → bobMeasured → arrived → aliceSent`. -/
def normAvailMid {n ℓ : ℕ} (s : AvailMidState n ℓ) : AvailMidState n ℓ :=
  let aS := s.aliceSent
  let ar := s.arrived && aS
  let bm := s.bobMeasured && ar
  let ba := s.baDone && bm
  let an := s.answered && ba
  let ab := s.abDone && an
  let jd := s.judged && ab
  let vb := s.vbDone && jd
  { s with
    aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
    answered := an, abDone := ab, judged := jd, vbDone := vb }

private theorem normAvailMid_idem {n ℓ : ℕ} (s : AvailMidState n ℓ) :
    normAvailMid (normAvailMid s) = normAvailMid s := by
  dsimp only [normAvailMid]
  have h : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b) && (c && b)) = ((a && b) && c) := by decide
  simp only [h]

private theorem normAvailMid_step_aS {n ℓ : ℕ} (s : AvailMidState n ℓ) :
    let sn := normAvailMid s
    normAvailMid { sn with aliceSent := true } = { sn with aliceSent := true } := by
  dsimp only [normAvailMid]
  have h : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have ht : ∀ a : Bool, (a && true) = a := Bool.and_true
  simp only [ht, h]

private theorem normAvailMid_step_an {n ℓ : ℕ} (s : AvailMidState n ℓ)
    (hba : (normAvailMid s).baDone = true) :
    let sn := normAvailMid s
    normAvailMid { sn with answered := true } = { sn with answered := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at hba ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_bm {n ℓ : ℕ} (s : AvailMidState n ℓ)
    (har : (normAvailMid s).arrived = true) :
    let sn := normAvailMid s
    normAvailMid { sn with bobMeasured := true } = { sn with bobMeasured := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at har ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_jd {n ℓ : ℕ} (s : AvailMidState n ℓ)
    (hab : (normAvailMid s).abDone = true) :
    let sn := normAvailMid s
    normAvailMid { sn with judged := true } = { sn with judged := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at hab ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_flush {n ℓ : ℕ} (s : AvailMidState n ℓ) :
    let sn := normAvailMid s
    normAvailMid { sn with
      arrived := sn.arrived || sn.aliceSent,
      baDone := sn.baDone || sn.bobMeasured,
      abDone := sn.abDone || sn.answered,
      vbDone := sn.vbDone || sn.judged } =
    { sn with
      arrived := sn.arrived || sn.aliceSent,
      baDone := sn.baDone || sn.bobMeasured,
      abDone := sn.abDone || sn.answered,
      vbDone := sn.vbDone || sn.judged } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid]
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

/-- State-and-qubit lifting map from `AvailMidState n ℓ` (on `𝟙_ QSys`) into `AvailReal`
(on `reg RunState ⊗ Qubits n`). -/
def mapMidToReal (s : AvailMidState n ℓ) :
    𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n :=
  ACLang.sample (Bits n) fun x =>
  ACLang.sample (TestSet m k) fun π =>
  ACLang.sample (Fin ℓ → Fin m → Bool) fun A =>
  ACLang.sample (Seed m t) fun au =>
  ACLang.sample (Bits ℓ) fun kIdeal =>
  ACLang.sample (Bits n) fun r =>
    let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ s.θ s.θ' x π A s.key)
    let y : Bits n := if s.bobMeasured then (fun i => if s.θ i == s.θ' i then x i else r i)
                      else fun _ => false
    let rs : RunState n m k ℓ t :=
      { x, θ := s.θ, π, pa, au, θ' := s.θ', y, kIdeal,
        aliceSent := s.aliceSent, taken := s.arrived, ready := s.arrived,
        measured := s.bobMeasured, baDelivered := s.baDone, answered := s.answered,
        abDelivered := s.abDone, judged := s.judged, vbDelivered := s.vbDone }
    (if s.arrived && !s.bobMeasured then prepBB84 x s.θ else vacuum n) ≫ writeP rs (Qubits n)

private theorem sample_equiv {X Y : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [Nonempty Y] [CanHold QSys Y] {A D : QSys}
    (e : X ≃ Y) (g : Y → (A ⟶ D)) :
    ACLang.sample (C := QSys) X (fun x => g (e x)) = ACLang.sample (C := QSys) Y g := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply]
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr e
  have hinv : invCard X = invCard Y := by simp [invCard, hcard]
  rw [hinv]
  congr 1
  exact e.sum_comp fun y => mm (g y) M

private theorem sample_prod_eq {X Y : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [Nonempty Y] [CanHold QSys Y] {A D : QSys}
    (g : X × Y → (A ⟶ D)) :
    ACLang.sample (C := QSys) X (fun x => ACLang.sample (C := QSys) Y fun y => g (x, y)) =
      ACLang.sample (C := QSys) (X × Y) g := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum, smul_smul]
  have hinv : invCard X * invCard Y = invCard (X × Y) := by
    simp [invCard, Fintype.card_prod, _root_.mul_inv_rev, mul_comm]
  rw [hinv]
  congr 1
  exact (Fintype.sum_prod_type (fun p => mm (g p) M)).symm

private theorem sample_init_reorder {Z : QSys}
    {TKey TΘ TΘ' TX TPi TA TAu TK : Type}
    [Fintype TKey] [Fintype TΘ] [Fintype TΘ'] [Fintype TX]
    [Fintype TPi] [Fintype TA] [Fintype TAu] [Fintype TK]
    [Nonempty TKey] [Nonempty TΘ] [Nonempty TΘ'] [Nonempty TX]
    [Nonempty TPi] [Nonempty TA] [Nonempty TAu] [Nonempty TK]
    (e : TΘ → TΘ' → TX → TPi → TA → (TKey ≃ TKey))
    (F : TX → TΘ → TΘ' → TPi → TA → TKey → TAu → TK → (𝟙_ QSys ⟶ Z)) :
    (ACLang.sample (C := QSys) TKey fun key =>
     ACLang.sample TΘ fun θ =>
     ACLang.sample TΘ' fun θ' =>
     ACLang.sample TX fun x =>
     ACLang.sample TPi fun π =>
     ACLang.sample TA fun A =>
     ACLang.sample TAu fun au =>
     ACLang.sample TK fun kIdeal =>
       F x θ θ' π A (e θ θ' x π A key) au kIdeal) =
    (ACLang.sample (C := QSys) TX fun x =>
     ACLang.sample TΘ fun θ =>
     ACLang.sample TPi fun π =>
     ACLang.sample TA fun A =>
     ACLang.sample TKey fun b =>
     ACLang.sample TAu fun au =>
     ACLang.sample TΘ' fun θ' =>
     ACLang.sample TK fun kIdeal =>
       F x θ θ' π A b au kIdeal) := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum, smul_smul]
  congr 1
  · ring
  · -- Move `x`, `θ`, `π`, `A` out, reindex `key` via `e`, then move `θ'` inside `(b, au)`.
    rw [Finset.sum_comm]
    have h1 : ∀ θ : TΘ,
        (∑ key : TKey, ∑ θ' : TΘ', ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ au : TAu, ∑ kIdeal : TK,
          mm (F x θ θ' π A (e θ θ' x π A key) au kIdeal) M) =
        ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ b : TKey, ∑ au : TAu, ∑ θ' : TΘ', ∑ kIdeal : TK,
          mm (F x θ θ' π A b au kIdeal) M := fun θ => by
      rw [Finset.sum_comm]
      have h2 : ∀ θ' : TΘ',
          (∑ key : TKey, ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ au : TAu, ∑ kIdeal : TK,
            mm (F x θ θ' π A (e θ θ' x π A key) au kIdeal) M) =
          ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ b : TKey, ∑ au : TAu, ∑ kIdeal : TK,
            mm (F x θ θ' π A b au kIdeal) M := fun θ' => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        exact Fintype.sum_equiv (e θ θ' x π A) _ _ (fun _ => rfl)
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm

private theorem availMidToReal_init :
    (AvailMid false n m k ℓ).init.eval (mapMidToReal n m k ℓ t) = (AvailReal n m k ℓ t).initM := by
  -- `offsetEquiv` turns `(A, key)` into uniform `pa : Seed m ℓ`, matching `runInit`!
  dsimp only [AvailMid, AvailReal, availMidInit, runInit, HSystem.initM]
  simp only [eval_draw_eq, HProg.eval_map, HProg.eval_pure, mapMidToReal,
    Bool.false_eq_true, Bool.false_and, Bool.not_false, ↓reduceIte,
    sample_const]
  -- On RHS, split `pa : Seed m ℓ = (Fin ℓ → Fin m → Bool) × Bits ℓ` via `sample_prod_eq`!
  let F : Bits n → Bits n → Bits n → TestSet m k → (Fin ℓ → Fin m → Bool) → Bits ℓ → Seed m t → Bits ℓ →
      (𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n) :=
    fun x θ θ' π A b au kIdeal =>
      vacuum n ≫ writeP (X := RunState n m k ℓ t)
        { x, θ, π, au, θ', kIdeal, pa := (A, b), y := (fun _ => false),
          aliceSent := false, taken := false, ready := false, measured := false,
          baDelivered := false, answered := false, abDelivered := false,
          judged := false, vbDelivered := false } (Qubits n)
  have hpa : ∀ (x θ : Bits n) (π : TestSet m k),
      (ACLang.sample (C := QSys) (Seed m ℓ) fun pa =>
       ACLang.sample (Seed m t) fun au =>
       ACLang.sample (Bits n) fun θ' =>
       ACLang.sample (Bits ℓ) fun kIdeal =>
         F x θ θ' π pa.1 pa.2 au kIdeal) =
      (ACLang.sample (C := QSys) (Fin ℓ → Fin m → Bool) fun A =>
       ACLang.sample (Bits ℓ) fun b =>
       ACLang.sample (Seed m t) fun au =>
       ACLang.sample (Bits n) fun θ' =>
       ACLang.sample (Bits ℓ) fun kIdeal =>
         F x θ θ' π A b au kIdeal) :=
    fun x θ π => (sample_prod_eq (X := Fin ℓ → Fin m → Bool) (Y := Bits ℓ) _).symm
  refine (sample_init_reorder (offsetEquiv n m k ℓ) F).trans ?_
  refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
    congrArg (ACLang.sample (Bits n)) (funext fun θ =>
    congrArg (ACLang.sample (TestSet m k)) (funext fun π => (hpa x θ π).symm)))

private theorem case_whisker_right {A L R₁ R₂ D : QSys} {X : Type} [CanHold QSys X]
    (f : A ⟶ L ⊗ (AC.reg QSys X ⊗ R₁)) (h : R₁ ⟶ R₂) (k : X → (L ⊗ R₂ ⟶ D)) :
    AC.Register.case (f ≫ (L ◁ (AC.reg QSys X ◁ h))) k =
      AC.Register.case f (fun x => (L ◁ h) ≫ k x) := by
  apply QSys.hom_ext
  change mm _ = mm _
  rw [register_case, register_case]
  refine LinearMap.ext fun M => ?_
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, mm_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hsel : select (L := L) (R := R₂) x ∘ₗ mm (L ◁ (AC.reg QSys X ◁ h)) =
      mm (L ◁ h) ∘ₗ select (L := L) (R := R₁) x := by
    let _ := (AC.reg QSys X).decEq
    refine mm_ext fun ⟨l₁, x₁, r₁⟩ ⟨l₂, x₂, r₂⟩ => ?_
    have h1 : (Matrix.single (l₁, (x₁, r₁)) (l₂, (x₂, r₂)) (1 : ℂ) :
          Matrix (L ⊗ (AC.reg QSys X ⊗ R₁) : QSys) (L ⊗ (AC.reg QSys X ⊗ R₁) : QSys) ℂ) =
        (Matrix.single l₁ l₂ (1 : ℂ) : Matrix L L ℂ) ⊗ₖ
          ((Matrix.single x₁ x₂ (1 : ℂ) : Matrix (AC.reg QSys X) (AC.reg QSys X) ℂ) ⊗ₖ
           (Matrix.single r₁ r₂ (1 : ℂ) : Matrix R₁ R₁ ℂ)) := by
      rw [single_pair, single_pair]
    have hsel_kron : ∀ {R : QSys} (P : Matrix L L ℂ) (Q : Matrix R R ℂ),
        select (L := L) (R := R) x (P ⊗ₖ (Matrix.single x₁ x₂ (1 : ℂ) ⊗ₖ Q)) =
          if x₁ = x ∧ x₂ = x then P ⊗ₖ Q else 0 := by
      intro R P Q
      ext ⟨a, c⟩ ⟨a', c'⟩
      by_cases hx1 : x₁ = x <;> by_cases hx2 : x₂ = x <;>
        simp [select, Matrix.kroneckerMap_apply, hx1, hx2]
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    erw [h1]
    rw [mm_whiskerLeft, mm_whiskerLeft,
      MatrixMap.kron_map_of_kron_state, MatrixMap.kron_map_of_kron_state]
    simp only [MatrixMap.id, LinearMap.id_apply]
    rw [hsel_kron, hsel_kron]
    split_ifs
    · rw [mm_whiskerLeft, MatrixMap.kron_map_of_kron_state]; rfl
    · simp
  exact congrArg (fun g => g (mm f M)) hsel

/-- **Bridge 4a**: exact `0`-error simulation `AvailMid false ⟶ AvailReal`. -/
def availMidToRealHomOn :
    AC.Resource.HomOn (AvailMid false n m k ℓ).res (AvailReal n m k ℓ t).res :=
  HSystem.homOn_of_ports (AvailMid false n m k ℓ) (AvailReal n m k ℓ t)
    normAvailMid (mapMidToReal n m k ℓ t)
    (by
      dsimp only [AvailMid, availMidInit, HSystem.initM]
      simp only [eval_draw_eq, HProg.eval_pure]
      rfl)
    (by
      intro j q s
      rcases j with (a | b) | f
      · cases a
        · dsimp only [AvailMid, availMidHandle]
          simp only [HProg.eval_pure, normAvailMid_step_aS]
        · dsimp only [AvailMid, availMidHandle]
          by_cases hcond : ((normAvailMid s).aliceSent && (normAvailMid s).baDone) = true
          · have hba : (normAvailMid s).baDone = true := (Bool.and_eq_true _ _).mp hcond |>.2
            simp only [hcond, ↓reduceIte, HProg.eval_pure, normAvailMid_step_an s hba]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, normAvailMid_idem]
      · cases b
        · dsimp only [AvailMid, availMidHandle]
          by_cases hcond : ((normAvailMid s).arrived && !(normAvailMid s).bobMeasured) = true
          · have har : (normAvailMid s).arrived = true := (Bool.and_eq_true _ _).mp hcond |>.1
            simp only [hcond, ↓reduceIte, HProg.eval_pure, normAvailMid_step_bm s har]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, normAvailMid_idem]
        · dsimp only [AvailMid, availMidHandle]
          by_cases hcond : ((normAvailMid s).bobMeasured && (normAvailMid s).abDone) = true
          · have hab : (normAvailMid s).abDone = true := (Bool.and_eq_true _ _).mp hcond |>.2
            simp only [hcond, ↓reduceIte, HProg.eval_pure, normAvailMid_step_jd s hab]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, normAvailMid_idem]
      · cases f
        dsimp only [AvailMid, availMidHandle]
        simp only [HProg.eval_pure, normAvailMid_step_flush])
    (availMidToReal_init n m k ℓ t)
    (by
      intro j q s
      let _ := (AvailI ℓ).canQ j
      let _ := (AvailI ℓ).canA j
      set sn := normAvailMid s
      have hmono_ba_bm : sn.baDone = true → sn.bobMeasured = true := by
        rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
        cases aS <;> cases ar <;> cases bm <;> cases ba <;> simp [sn, normAvailMid]
      have hhonest : ∀ (x r : Bits n),
          Honest x (fun i => if sn.θ i == sn.θ' i then x i else r i) sn.θ sn.θ' := by
        intro x r i hi; simp [hi]
      have hsift_ok : decide (m + k ≤ (agree sn.θ sn.θ').length) =
          (sift m k sn.θ sn.θ').isSome := by
        unfold sift; dsimp only; split_ifs with h <;> simp [h]
      have hkey_agree : ∀ (x r : Bits n) (π : TestSet m k) (A : Fin ℓ → Fin m → Bool)
          (au : Seed m t),
          let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key)
          let y : Bits n := fun i => if sn.θ i == sn.θ' i then x i else r i
          let ok : Bool := decide (m + k ≤ (agree sn.θ sn.θ').length)
          (bobFinish (ℓ := ℓ) y sn.θ' (aliceMsg x sn.θ π pa au sn.θ')).1 = ok ∧
          (bobFinish (ℓ := ℓ) y sn.θ' (aliceMsg x sn.θ π pa au sn.θ')).2 =
            (if ok then some sn.key else none) ∧
          (if (bobFinish (ℓ := ℓ) y sn.θ' (aliceMsg x sn.θ π pa au sn.θ')).1 then
            aliceKey x sn.θ π pa sn.θ' else none) = (if ok then some sn.key else none) := by
        intro x r π A au pa y ok
        have hh := hhonest x r
        cases hs : sift m k sn.θ sn.θ' with
        | none =>
          have hok : ok = false := by dsimp only [ok]; rw [hsift_ok, hs]; rfl
          have hab := (honest_abort_iff (ℓ := ℓ) hh π pa au).mpr hs
          simp [hok, aliceMsg, bobFinish, hs]
        | some p =>
          have hok : ok = true := by dsimp only [ok]; rw [hsift_ok, hs]; rfl
          have hka := honest_keys_agree hh π pa au hs
          have hhash : hash pa (rawKey x p π) = sn.key := by
            simp only [pa, offsetEquiv, Equiv.coe_fn_mk, hs, hash_solveOffset]
          rw [hhash] at hka
          simp only [y, hok, hka.1, hka.2, ↓reduceIte, and_self]
      -- Push `mapMidToReal` past `stepM` on RHS via `sample` naturality + `(AvailReal).step_written`!
      have hrhs_pull :
          (writeQ q ((AvailI ℓ).qIn j) ⊗ₘ mapMidToReal n m k ℓ t sn) ≫
            (AvailReal n m k ℓ t).stepM j =
          ACLang.sample (Bits n) fun x =>
          ACLang.sample (TestSet m k) fun π =>
          ACLang.sample (Fin ℓ → Fin m → Bool) fun A =>
          ACLang.sample (Seed m t) fun au =>
          ACLang.sample (Bits ℓ) fun kIdeal =>
          ACLang.sample (Bits n) fun r =>
            let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key)
            let y : Bits n := if sn.bobMeasured then
                (fun i => if sn.θ i == sn.θ' i then x i else r i) else (fun _ => false : Bits n)
            let rs : RunState n m k ℓ t :=
              { x, θ := sn.θ, π, pa, au, θ' := sn.θ', y, kIdeal,
                aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := sn.bobMeasured, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            ((AvailI ℓ).qInObj j ◁ (if sn.arrived && !sn.bobMeasured then prepBB84 x sn.θ else vacuum n)) ≫
              ((availRealHandle n m k ℓ t j q rs).eval
                fun out => writeQ out.1 ((AvailI ℓ).qOut j) ⊗ₘ writeP out.2 (Qubits n)) := by
        conv_lhs =>
          simp only [mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom,
            comp_sample_hom, sample_comp_hom]
        refine congrArg (ACLang.sample _) (funext fun x =>
          congrArg (ACLang.sample _) (funext fun π =>
          congrArg (ACLang.sample _) (funext fun A =>
          congrArg (ACLang.sample _) (funext fun au =>
          congrArg (ACLang.sample _) (funext fun kIdeal =>
          congrArg (ACLang.sample _) (funext fun r => ?_))))))
        rw [← MonoidalCategory.tensorHom_def, ← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom,
          Category.assoc, (AvailReal n m k ℓ t).step_written j q _, id_tensorHom]
      rw [hrhs_pull]
      -- Dispatch the 5 ports of `AvailI ℓ`!
      rcases j with (a | b) | f
      · cases a
        · -- `A.Start`
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          simp only [HProg.eval_pure, mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom,
            comp_sample_hom]
          refine congrArg (ACLang.sample _) (funext fun x =>
            congrArg (ACLang.sample _) (funext fun π =>
            congrArg (ACLang.sample _) (funext fun A =>
            congrArg (ACLang.sample _) (funext fun au =>
            congrArg (ACLang.sample _) (funext fun kIdeal =>
            congrArg (ACLang.sample _) (funext fun r => ?_))))))
          rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
        · -- `A.Get`
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          by_cases hcond : (sn.aliceSent && sn.baDone) = true
          · have hbaT : sn.baDone = true := (Bool.and_eq_true _ _).mp hcond |>.2
            have hbmT : sn.bobMeasured = true := hmono_ba_bm hbaT
            simp only [hcond, ↓reduceIte, Bool.false_or, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            have hka := (hkey_agree x r π A au).2.2
            let rs : RunState n m k ℓ t :=
              { x := x, θ := sn.θ, π := π,
                pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                au := au, θ' := sn.θ',
                y := if sn.bobMeasured then (fun i => if sn.θ i == sn.θ' i then x i else r i)
                     else (fun _ => false : Bits n),
                kIdeal := kIdeal, aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := sn.bobMeasured, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            have haKey : RunState.aKey .real rs =
                if sn.vbDone && decide (m + k ≤ (agree sn.θ sn.θ').length) then some sn.key else none := by
              simp only [rs, RunState.aKey, RunState.pass, RunState.finish, RunState.msg, hbmT, ↓reduceIte]
              cases hvb : sn.vbDone
              · simp
              · simpa using hka
            change writeQ _ none ▷ 𝟙_ QSys ≫ packQ _ none ◁ _ =
              _ ≫ writeQ (RunState.aKey .real rs) none ▷ Qubits n ≫ packQ _ none ◁ _
            rw [haKey, MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
          · have hcondF := Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
      · cases b
        · -- `B.Start`: the ONE quantum port (`prepBB84_measBB84_case`)!
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          by_cases hcond : (sn.arrived && !sn.bobMeasured) = true
          · simp only [hcond, ↓reduceIte, HProg.eval_pure, HProg.eval_meas, HProg.eval_map,
              mapMidToReal, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom, sample_const]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal => ?_)))))
            simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp]
            rw [AC.Register.comp_case, AC.Register.comp_case]
            have hpre :
                (𝟙_ QSys ◁ prepBB84 x sn.θ) ≫ (vacuum n ▷ Qubits n) ≫
                  (β_ (Qubits n) (Qubits n)).hom ≫ (measBB84 sn.θ' ▷ Qubits n) ≫
                  (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv =
                (λ_ (𝟙_ QSys)).hom ≫
                  ((prepBB84 x sn.θ ≫ measBB84 sn.θ') ≫ (λ_ (AC.reg QSys (Bits n))).inv ≫
                    (𝟙_ QSys ◁ (ρ_ (AC.reg QSys (Bits n))).inv)) ≫
                  (𝟙_ QSys ◁ (AC.reg QSys (Bits n) ◁ vacuum n)) := by
              rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
                BraidedCategory.braiding_naturality_left_assoc]
              have hbu : (β_ (𝟙_ QSys) (𝟙_ QSys)).hom = 𝟙 (𝟙_ QSys ⊗ 𝟙_ QSys) := by
                rw [braiding_tensorUnit_left]; exact Iso.hom_inv_id (λ_ (𝟙_ QSys))
              rw [hbu, Category.id_comp, ← comp_whiskerRight_assoc, whisker_exchange_assoc,
                leftUnitor_inv_naturality, ← Category.assoc _ (λ_ _).inv]
              have hleft :
                  (prepBB84 x sn.θ ≫ measBB84 sn.θ') ▷ 𝟙_ QSys ≫
                    (λ_ (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys)).inv =
                  (λ_ (𝟙_ QSys)).hom ≫
                    ((prepBB84 x sn.θ ≫ measBB84 sn.θ') ≫ (λ_ (AC.reg QSys (Bits n))).inv ≫
                      𝟙_ QSys ◁ (ρ_ (AC.reg QSys (Bits n))).inv) := by
                set g := prepBB84 x sn.θ ≫ measBB84 sn.θ'
                have hg : g ▷ 𝟙_ QSys = (ρ_ (𝟙_ QSys)).hom ≫ g ≫ (ρ_ (AC.reg QSys (Bits n))).inv := by
                  rw [rightUnitor_inv_naturality, Iso.hom_inv_id_assoc]
                have hrl : (ρ_ (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).hom := by monoidal
                rw [hg, hrl, Category.assoc, Category.assoc, leftUnitor_inv_naturality]
              rw [hleft, Category.assoc]
            rw [hpre, ← AC.Register.comp_case, case_whisker_right]
            let rs_of (y : Bits n) : RunState n m k ℓ t :=
              { x := x, θ := sn.θ, π := π,
                pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                au := au, θ' := sn.θ', y := y, kIdeal := kIdeal,
                aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := true, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            have hcase := prepBB84_measBB84_case x sn.θ sn.θ' (fun y =>
              (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ vacuum n) ≫
                writeQ () none ▷ Qubits n ≫ packQ Unit none ◁ writeP (rs_of y) (Qubits n))
            have hcase' := congrArg ((λ_ (𝟙_ QSys)).hom ≫ ·) hcase
            simp only [Iso.hom_inv_id_assoc] at hcase'
            dsimp only [rs_of] at hcase'
            rw [hcase', comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun r => ?_)
            simp only [Iso.hom_inv_id_assoc]
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
          · have hcondF := Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
        · -- `B.Get`
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          by_cases hcond : (sn.bobMeasured && sn.abDone) = true
          · have hbmT : sn.bobMeasured = true := (Bool.and_eq_true _ _).mp hcond |>.1
            simp only [hcond, ↓reduceIte, Bool.false_or, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            let rs : RunState n m k ℓ t :=
              { x := x, θ := sn.θ, π := π,
                pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                au := au, θ' := sn.θ',
                y := if sn.bobMeasured then (fun i => if sn.θ i == sn.θ' i then x i else r i)
                     else (fun _ => false : Bits n),
                kIdeal := kIdeal, aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := sn.bobMeasured, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            have hbKey : RunState.bKey .real rs =
                if decide (m + k ≤ (agree sn.θ sn.θ').length) then some sn.key else none := by
              simp only [rs, RunState.bKey, RunState.finish, RunState.msg, hbmT, ↓reduceIte]
              exact (hkey_agree x r π A au).2.1
            change writeQ _ none ▷ 𝟙_ QSys ≫ packQ _ none ◁ _ =
              _ ≫ writeQ (RunState.bKey .real rs) none ▷ Qubits n ≫ packQ _ none ◁ _
            rw [hbKey, MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
          · have hcondF := Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
      · -- `Flush`
        cases f; cases q
        dsimp only [AvailMid, availMidHandle, availRealHandle]
        by_cases hcond : (sn.aliceSent && !sn.arrived) = true
        · have haS : sn.aliceSent = true := (Bool.and_eq_true _ _).mp hcond |>.1
          have harF : sn.arrived = false := by
            have := (Bool.and_eq_true _ _).mp hcond |>.2
            simpa using this
          have hbmF : sn.bobMeasured = false := by
            rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
            cases aS <;> cases ar <;> cases bm <;> simp_all [sn, normAvailMid]
          simp only [haS, harF, hbmF, Bool.not_false, Bool.and_self, Bool.or_true,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure,
            mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
          refine congrArg (ACLang.sample _) (funext fun x =>
            congrArg (ACLang.sample _) (funext fun π =>
            congrArg (ACLang.sample _) (funext fun A =>
            congrArg (ACLang.sample _) (funext fun au =>
            congrArg (ACLang.sample _) (funext fun kIdeal =>
            congrArg (ACLang.sample _) (funext fun r => ?_))))))
          rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (vacuum n),
            ← Category.assoc (vacuum n),
            show vacuum n ≫ AC.Affine.discard (Qubits n) = 𝟙 (𝟙_ QSys) from
              (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm,
            Category.id_comp, MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
        · have hcondF : (sn.aliceSent && !sn.arrived) = false := Bool.eq_false_iff.mpr hcond
          have hcond2 : (sn.aliceSent && !sn.arrived && !sn.arrived) = false := by
            cases haS : sn.aliceSent <;> cases har : sn.arrived <;> simp_all
          have hor : (sn.arrived || sn.aliceSent) = sn.arrived := by
            cases haS : sn.aliceSent <;> cases har : sn.arrived <;> simp_all
          simp only [hcondF, hor, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_pure, mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom,
            comp_sample_hom]
          refine congrArg (ACLang.sample _) (funext fun x =>
            congrArg (ACLang.sample _) (funext fun π =>
            congrArg (ACLang.sample _) (funext fun A =>
            congrArg (ACLang.sample _) (funext fun au =>
            congrArg (ACLang.sample _) (funext fun kIdeal =>
            congrArg (ACLang.sample _) (funext fun r => ?_))))))
          rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc])

theorem obs_avail_mid_false_eq_real (D : AC.Distinguisher (AvailIface ℓ)) :
    (AC.attach D ((AvailMid false n m k ℓ).res.restrict (availRel ℓ))).obs =
      (AC.attach D ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))).obs := by
  let h := (availMidToRealHomOn n m k ℓ t).restrict (availRel ℓ)
  exact (h.normalSelf.under D).obs_eq.symm.trans (h.normalHom.under D).obs_eq

end Bridge4a

/-! ## Step 5: Bridge 4b (`AvailMid false ≈[honestAbort n m k] AvailMid true`) -/

section Bridge4b

variable (n m k ℓ : ℕ)

def AvailBad (n m k ℓ : ℕ) (s : AvailMidState n ℓ) : Prop :=
  (agree s.θ s.θ').length < m + k

instance (n m k ℓ : ℕ) : DecidablePred (AvailBad n m k ℓ) :=
  fun s => inferInstanceAs (Decidable ((agree s.θ s.θ').length < m + k))

def AvailV (n m k ℓ : ℕ) (s : AvailMidState n ℓ) : ℝ :=
  if AvailBad n m k ℓ s then 1 else 0

theorem dist_avail_mid_raw (D : AC.Distinguisher (AvailI ℓ).iface) :
    |((AC.attach D (AvailMid false n m k ℓ).res).obs) -
     ((AC.attach D (AvailMid true n m k ℓ).res).obs)| ≤ honestAbort n m k := by
  let R₁ := (AvailMid false n m k ℓ).res
  let R₂ := (AvailMid true n m k ℓ).res
  let W₁ : AC.Converter (AC.Interface.empty (C := QSys)) (AvailI ℓ).iface := resToConv R₁
  let W₂ : AC.Converter (AC.Interface.empty (C := QSys)) (AvailI ℓ).iface := resToConv R₂
  have h1 : W₁.toRes = R₁ := rfl
  have h2 : W₂.toRes = R₂ := rfl
  have hdist : AC.dist D W₁ W₂ ≤ honestAbort n m k := by
    refine ACQuantum.QSys.dist_le_of_bad_switch (X := AvailMidState n ℓ) (Q := 𝟙_ QSys)
      (AvailBad n m k ℓ) (AvailV n m k ℓ) ?hV_nn ?hV_bad ?hpin_init ?hpin_step₂ ?hagree ?hV_init
      ?hV_step h1 h2 D
    · intro s; unfold AvailV; split_ifs <;> norm_num
    · intro s hs; simp [AvailV, hs]
    · exact hsys_pinX_init (AvailMid true n m k ℓ)
    · exact fun j => hsys_pinX_step (AvailMid true n m k ℓ) j
    · intro j s hnb
      have hge : m + k ≤ (agree s.θ s.θ').length := Nat.not_lt.mp hnb
      rw [← writeP_eq_atState (X := AvailMidState n ℓ),
        hsys_atState_stepM (AvailMid false n m k ℓ) j s,
        hsys_atState_stepM (AvailMid true n m k ℓ) j s]
      congr 1; funext q
      rcases j with (a | b) | f
      · cases a
        · rfl
        · dsimp only [AvailMid, availMidHandle]; simp [hge]
      · cases b
        · rfl
        · dsimp only [AvailMid, availMidHandle]; simp [hge]
      · cases f; rfl
    · have hinit_m :
          mm (λ_ (AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys)).inv
            (stateOf (AvailMid false n m k ℓ).initM).m =
          mm ((λ_ (𝟙_ QSys)).hom ≫ (AvailMid false n m k ℓ).initM ≫
            (λ_ (AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys)).inv)
            (stateOf (λ_ (𝟙_ QSys)).inv).m := by
        rw [← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp,
          ← CPTPMap.mat_coe_eq_apply_mat, ← stateOf_comp]
        exact congrArg (fun f => (stateOf f).m)
          (by simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp])
      rw [hinit_m]
      have hinit : (λ_ (𝟙_ QSys)).hom ≫ (AvailMid false n m k ℓ).initM ≫
          (λ_ (AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys)).inv =
          ACLang.sample (Bits ℓ) fun key =>
          ACLang.sample (Bits n) fun θ =>
          ACLang.sample (Bits n) fun θ' =>
            ((λ_ (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys)).inv) ≫ (𝟙_ QSys ◁ writeP
              { key, θ, θ', aliceSent := false, arrived := false, bobMeasured := false,
                baDone := false, answered := false, abDone := false, judged := false, vbDone := false }
              (𝟙_ QSys)) := by
        dsimp only [AvailMid, availMidInit, HSystem.initM]
        simp only [HProg.eval_draw, HProg.eval_pure, comp_sample_hom, sample_comp_hom]
        refine congrArg (ACLang.sample _) (funext fun key =>
          congrArg (ACLang.sample _) (funext fun θ =>
          congrArg (ACLang.sample _) (funext fun θ' => ?_)))
        rw [Category.assoc, leftUnitor_inv_naturality]
      rw [hinit, expectV_sample]
      simp_rw [expectV_sample, expectV_mm_writeP]
      have htr1 : (stateOf (λ_ (𝟙_ QSys)).inv).m.trace.re = 1 := by
        have := (stateOf (λ_ (𝟙_ QSys)).inv).tr
        rwa [HermitianMat.trace_eq_re_trace] at this
      simp only [htr1, mul_one, AvailV, AvailBad]
      have hsum_key :
          (Fintype.card (Bits ℓ) : ℝ)⁻¹ * ∑ _key : Bits ℓ,
            (Fintype.card (Bits n) : ℝ)⁻¹ * ∑ θ : Bits n,
              (Fintype.card (Bits n) : ℝ)⁻¹ * ∑ θ' : Bits n,
                (if (agree θ θ').length < m + k then (1 : ℝ) else 0) =
          honestAbort n m k := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hposL : (0 : ℝ) < Fintype.card (Bits ℓ) := by positivity
        rw [inv_mul_cancel₀ hposL.ne', one_mul]
        simp only [← Finset.mul_sum, ← mul_assoc]
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        unfold honestAbort
        rw [Fintype.card_prod, Nat.cast_mul, div_eq_inv_mul, _root_.mul_inv_rev, mul_comm]
      exact le_of_eq hsum_key
    · intro j s A M _ hM
      let _ := (AvailI ℓ).canQ j
      let _ := (AvailI ℓ).canA j
      rw [stepMM_inject_eq (X := AvailMidState n ℓ) (Q := 𝟙_ QSys) _ j A s M,
        ← writeP_eq_atState (X := AvailMidState n ℓ), hsys_atState_stepM (AvailMid true n m k ℓ) j s]
      refine expectV_case_hsys_le (I := AvailI ℓ) (S := AvailMidState n ℓ) (Q := 𝟙_ QSys)
        (AvailV n m k ℓ) j s A M hM _ ?_
      intro q N _
      have hpure := fun (a : (AvailI ℓ).A j) (s' : AvailMidState n ℓ) =>
        expectV_branch_pure (AvailMid true n m k ℓ) (AvailV n m k ℓ) j A (𝟙 _) a s' N
      rcases j with (a | b) | f
      · cases a
        · have h := hpure () { s with aliceSent := true }
          simp only [AvailMid, availMidHandle, HProg.eval_pure, Category.id_comp] at h ⊢
          rw [h]; exact le_rfl
        · dsimp only [AvailMid, availMidHandle]
          by_cases hc : (s.aliceSent && s.baDone) = true
          · simp only [hc, ↓reduceIte]
            have h := hpure (if (s.vbDone && (true || decide (m + k ≤ (agree s.θ s.θ').length))) = true
                then some s.key else none) { s with answered := true }
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]; exact le_rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have h := hpure none s
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]
      · cases b
        · dsimp only [AvailMid, availMidHandle]
          by_cases hc : (s.arrived && !s.bobMeasured) = true
          · simp only [hc, ↓reduceIte]
            have h := hpure () { s with bobMeasured := true }
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]; exact le_rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have h := hpure () s
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]
        · dsimp only [AvailMid, availMidHandle]
          by_cases hc : (s.bobMeasured && s.abDone) = true
          · simp only [hc, ↓reduceIte]
            have h := hpure (if (true || decide (m + k ≤ (agree s.θ s.θ').length)) = true
                then some s.key else none) { s with judged := true }
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]; exact le_rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            have h := hpure none s
            simp only [AvailMid, HProg.eval_pure, Category.id_comp] at h ⊢
            rw [h]
      · cases f
        have h := hpure () { s with
          arrived := s.arrived || s.aliceSent,
          baDone := s.baDone || s.bobMeasured,
          abDone := s.abDone || s.answered,
          vbDone := s.vbDone || s.judged }
        simp only [AvailMid, availMidHandle, HProg.eval_pure, Category.id_comp] at h ⊢
        rw [h]; exact le_rfl
  have hobs1 : AC.obs (W₁.comp D) = (AC.attach D R₁).obs := by rw [AC.obs_comp, h1]
  have hobs2 : AC.obs (W₂.comp D) = (AC.attach D R₂).obs := by rw [AC.obs_comp, h2]
  simpa only [AC.dist, hobs1, hobs2] using hdist

theorem dist_avail_mid (D : AC.Distinguisher (AvailIface ℓ)) :
    |((AC.attach D ((AvailMid false n m k ℓ).res.restrict (availRel ℓ))).obs) -
     ((AC.attach D ((AvailMid true n m k ℓ).res.restrict (availRel ℓ))).obs)| ≤
      honestAbort n m k := by
  let D' : AC.Distinguisher (AvailI ℓ).iface := (AC.Converter.relay (availRel ℓ)).comp D
  have hD : ∀ (R : AC.Resource (AvailI ℓ).iface),
      (AC.attach D (R.restrict (availRel ℓ))).obs = (AC.attach D' R).obs := fun R =>
    ((AC.attachRelayIso (availRel ℓ) R).symm.under D).obs_eq.trans
      (AC.attachCompIso (AC.Converter.relay (availRel ℓ)) D R).symm.obs_eq
  rw [hD, hD]
  exact dist_avail_mid_raw n m k ℓ D'

end Bridge4b

/-! ## Step 6: Bridge 4c (`besideR (release.hsys ℓ) (KEY.hsys ℓ) ⟶ AvailMid true`, 0 error) -/

section Bridge4c

variable (n m k ℓ : ℕ)

/-- Fused ideal benign system `besideR (release.hsys ℓ) (KEY.hsys ℓ)`. -/
abbrev IdealAvailSys (ℓ : ℕ) : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) :=
  HSystem.besideR (release.hsys ℓ) (KEY.hsys ℓ)

/-- Plain alias for `(IdealAvailSys ℓ).S` to keep `whnf` fast. -/
abbrev IdealAvailState (ℓ : ℕ) : Type := release.State ℓ × KEY.State ℓ

/-- Classical normalizer on `release.State ℓ × KEY.State ℓ`. -/
def normIdealAvail (s : IdealAvailState ℓ) : IdealAvailState ℓ :=
  let (r, ks) := s
  let stA := ks.startedA
  let stB := ks.startedB
  let aS := r.aliceSent && stA
  let ar := r.arrived && aS
  let bm := r.bobMeasured && ar && stB
  let ba := r.baDone && bm
  let an := r.answered && ba
  let ab := r.abDone && an
  let jd := r.judged && ab
  let tB := ab
  let tA := r.toAlice && jd
  let nSA := (ks.newStartA && stA) || (stA && !aS)
  let nGA := ks.newGetA && stA
  let nSB := ks.newStartB && stB
  let nGB := ks.newGetB && stB
  ({ aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
     answered := an, abDone := ab, judged := jd, toAlice := tA, toBob := tB },
   { key := ks.key, startedA := stA, startedB := stB,
     forA := if tA then some true else none,
     forB := if tB then some true else none,
     newStartA := nSA, newGetA := nGA, newStartB := nSB, newGetB := nGB })

private theorem normIdealAvail_idem (s : IdealAvailState ℓ) :
    normIdealAvail ℓ (normIdealAvail ℓ s) = normIdealAvail ℓ s := by
  dsimp only [normIdealAvail]
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b && c) = (a && b && c) := by decide
  have h3 : ∀ a b c : Bool, ((((a && b) || (b && !c)) && b) || (b && !c)) =
      ((a && b) || (b && !c)) := by decide
  simp only [h1, h2, h3]

private theorem normIdealAvail_aS_or_nSA (s : IdealAvailState ℓ) :
    ((normIdealAvail ℓ s).1.aliceSent || (normIdealAvail ℓ s).2.newStartA) =
      (normIdealAvail ℓ s).2.startedA := by
  dsimp only [normIdealAvail]
  cases s.1.aliceSent <;> cases s.2.startedA <;> cases s.2.newStartA <;> rfl

private theorem normIdealAvail_step_A_Start (s : IdealAvailState ℓ) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with startedA := true, newStartA := true }) =
      (sn.1, { sn.2 with startedA := true, newStartA := true }) := by
  dsimp only [normIdealAvail]
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b && c) = (a && b && c) := by decide
  simp only [Bool.and_true, Bool.true_and, Bool.true_or, h1, h2]

private theorem normIdealAvail_step_A_Get (s : IdealAvailState ℓ)
    (hstA : (normIdealAvail ℓ s).2.startedA = true) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with newGetA := true }) =
      (sn.1, { sn.2 with newGetA := true }) := by
  dsimp only [normIdealAvail] at hstA ⊢
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b && c) = (a && b && c) := by decide
  have h3 : ∀ a c : Bool, ((a || !c) || !c) = (a || !c) := by decide
  simp only [hstA, Bool.and_true, Bool.true_and, h1, h2, h3]

private theorem normIdealAvail_step_B_Start (s : IdealAvailState ℓ) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with startedB := true, newStartB := true }) =
      (sn.1, { sn.2 with startedB := true, newStartB := true }) := by
  dsimp only [normIdealAvail]
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b && c) && b) = (a && b && c) := by decide
  have h3 : ∀ a b c : Bool, ((((a && b) || (b && !c)) && b) || (b && !c)) =
      ((a && b) || (b && !c)) := by decide
  simp only [Bool.and_true, h1, h2, h3]

private theorem normIdealAvail_step_B_Get (s : IdealAvailState ℓ)
    (hstB : (normIdealAvail ℓ s).2.startedB = true) :
    let sn := normIdealAvail ℓ s
    normIdealAvail ℓ (sn.1, { sn.2 with newGetB := true }) =
      (sn.1, { sn.2 with newGetB := true }) := by
  dsimp only [normIdealAvail] at hstB ⊢
  have h1 : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h3 : ∀ a b c : Bool, ((((a && b) || (b && !c)) && b) || (b && !c)) =
      ((a && b) || (b && !c)) := by decide
  simp only [hstB, Bool.and_true, h1, h3]

/-- Helper computing the exact post-Flush state of `IdealAvailSys ℓ` on a normalized state `sn`. -/
def flushIdealState (sn : IdealAvailState ℓ) : IdealAvailState ℓ :=
  let r := sn.1
  let ks := sn.2
  let aS := r.aliceSent || ks.newStartA
  let bm := r.bobMeasured || (ks.newStartB && r.arrived)
  let an := r.answered || (ks.newGetA && r.baDone)
  let jd := r.judged || (ks.newGetB && r.abDone)
  let ar := r.arrived || aS
  let ba := r.baDone || bm
  let ab := r.abDone || an
  let tB := r.toBob || ab
  let tA := r.toAlice || jd
  ({ aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
     answered := an, abDone := ab, judged := jd, toAlice := tA, toBob := tB },
   { key := ks.key, startedA := ks.startedA, startedB := ks.startedB,
     forA := if jd && !r.toAlice then some true else ks.forA,
     forB := if ab && !r.toBob then some true else ks.forB,
     newStartA := false, newGetA := false, newStartB := false, newGetB := false })

private theorem normIdealAvail_flush (s : IdealAvailState ℓ) :
    normIdealAvail ℓ (flushIdealState ℓ (normIdealAvail ℓ s)) =
      flushIdealState ℓ (normIdealAvail ℓ s) := by
  set sn := normIdealAvail ℓ s
  have haS_eq : (sn.1.aliceSent || sn.2.newStartA) = sn.2.startedA := normIdealAvail_aS_or_nSA ℓ s
  have har_aS : sn.1.arrived = true → sn.1.aliceSent = true := by
    dsimp only [sn, normIdealAvail]; cases s.1.arrived <;> cases s.1.aliceSent <;> cases s.2.startedA <;> simp
  have hbm_ar : sn.1.bobMeasured = true → sn.1.arrived = true ∧ sn.2.startedB = true := by
    dsimp only [sn, normIdealAvail]
    cases s.1.bobMeasured <;> cases s.1.arrived <;> cases s.1.aliceSent <;>
      cases s.2.startedA <;> cases s.2.startedB <;> simp
  have hba_bm : sn.1.baDone = true → sn.1.bobMeasured = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have han_ba : sn.1.answered = true → sn.1.baDone = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have hab_an : sn.1.abDone = true → sn.1.answered = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have hjd_ab : sn.1.judged = true → sn.1.abDone = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have htA_jd : sn.1.toAlice = true → sn.1.judged = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  have htB_ab : sn.1.toBob = sn.1.abDone := rfl
  have hfA : sn.2.forA = if sn.1.toAlice then some true else none := rfl
  have hfB : sn.2.forB = if sn.1.toBob then some true else none := rfl
  have hnSB : sn.2.newStartB = true → sn.2.startedB = true := by
    dsimp only [sn, normIdealAvail]; intro h; exact (Bool.and_eq_true _ _).mp h |>.2
  dsimp only [flushIdealState, normIdealAvail]
  rw [haS_eq]
  have h_aS : (sn.2.startedA && sn.2.startedA) = sn.2.startedA := Bool.and_self _
  have h_ar : ((sn.1.arrived || sn.2.startedA) && sn.2.startedA) = (sn.1.arrived || sn.2.startedA) := by
    cases har : sn.1.arrived with
    | false => simp [Bool.and_self]
    | true =>
      have h1 : sn.2.startedA = true := by rw [← haS_eq, har_aS har]; rfl
      simp [h1]
  have h_bm : ((sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived)) &&
      (sn.1.arrived || sn.2.startedA) && sn.2.startedB) =
      (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived)) := by
    cases h1 : sn.1.bobMeasured with
    | true => have h := hbm_ar h1; simp [h.1, h.2]
    | false =>
      cases h2 : sn.2.newStartB with
      | false => simp
      | true =>
        cases h3 : sn.1.arrived with
        | false => simp
        | true => simp [hnSB h2]
  have h_ba : ((sn.1.baDone || (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived))) &&
      (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived))) =
      (sn.1.baDone || (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived))) := by
    cases h1 : sn.1.baDone with
    | false => simp [Bool.and_self]
    | true => simp [hba_bm h1]
  have h_an : ((sn.1.answered || (sn.2.newGetA && sn.1.baDone)) &&
      (sn.1.baDone || (sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived)))) =
      (sn.1.answered || (sn.2.newGetA && sn.1.baDone)) := by
    cases h1 : sn.1.answered with
    | true => simp [han_ba h1]
    | false =>
      cases h2 : sn.2.newGetA <;> cases h3 : sn.1.baDone <;> simp
  have h_ab : ((sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) &&
      (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) =
      (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) := by
    cases h1 : sn.1.abDone with
    | false => simp [Bool.and_self]
    | true => simp [hab_an h1]
  have h_jd : ((sn.1.judged || (sn.2.newGetB && sn.1.abDone)) &&
      (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone)))) =
      (sn.1.judged || (sn.2.newGetB && sn.1.abDone)) := by
    cases h1 : sn.1.judged with
    | true => simp [hjd_ab h1]
    | false =>
      cases h2 : sn.2.newGetB <;> cases h3 : sn.1.abDone <;> simp
  have h_tA : ((sn.1.toAlice || (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) &&
      (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) =
      (sn.1.toAlice || (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) := by
    cases h1 : sn.1.toAlice with
    | false => simp [Bool.and_self]
    | true => simp [htA_jd h1]
  have h_tB : (sn.1.toBob || (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone)))) =
      (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) := by
    rw [htB_ab]; cases sn.1.abDone <;> simp
  have h_fA : (if (sn.1.toAlice || (sn.1.judged || (sn.2.newGetB && sn.1.abDone))) then some true else none) =
      (if (sn.1.judged || (sn.2.newGetB && sn.1.abDone)) && !sn.1.toAlice then some true else sn.2.forA) := by
    rw [hfA]; cases sn.1.toAlice <;> cases (sn.1.judged || (sn.2.newGetB && sn.1.abDone)) <;> rfl
  have h_fB : (if (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) then some true else none) =
      (if (sn.1.abDone || (sn.1.answered || (sn.2.newGetA && sn.1.baDone))) && !sn.1.toBob then some true else sn.2.forB) := by
    rw [hfB, htB_ab]; cases sn.1.abDone <;> cases (sn.1.answered || (sn.2.newGetA && sn.1.baDone)) <;> rfl
  have h_nSA : (sn.2.startedA && !sn.2.startedA) = false := by
    cases sn.2.startedA <;> rfl
  simp only [h_aS, h_ar, h_bm, h_ba, h_an, h_ab, h_jd, h_tA, h_tB, h_fA, h_fB, Bool.false_and,
    Bool.false_or, h_nSA]

/-- Map `IdealAvailState ℓ` (with `Q = 𝟙_ QSys ⊗ 𝟙_ QSys`) into `AvailMid true` (with `Q = 𝟙_ QSys`),
sampling dummy uniform `(θ, θ')`. -/
def mapIdealToMid (s : IdealAvailState ℓ) :
    𝟙_ QSys ⊗ 𝟙_ QSys ⟶ AC.reg QSys (AvailMidState n ℓ) ⊗ 𝟙_ QSys :=
  ACLang.sample (Bits n) fun θ =>
  ACLang.sample (Bits n) fun θ' =>
    (λ_ (𝟙_ QSys)).hom ≫
      writeP {
        key := s.2.key, θ, θ',
        aliceSent := s.1.aliceSent || s.2.newStartA,
        arrived := s.1.arrived,
        bobMeasured := s.1.bobMeasured || (s.1.arrived && s.2.newStartB),
        baDone := s.1.baDone,
        answered := s.1.answered || (s.1.baDone && s.2.newGetA),
        abDone := s.1.abDone,
        judged := s.1.judged || (s.1.abDone && s.2.newGetB),
        vbDone := s.1.toAlice } (𝟙_ QSys)

/-- Evaluate `IdealAvailSys.Flush` on a normalized state `sn` into `flushIdealState ℓ sn`. -/
private theorem eval_idealAvail_flush {D : QSys} (s : IdealAvailState ℓ)
    (g : Unit × IdealAvailState ℓ → (𝟙_ QSys ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) ⟶ D)) :
    ((IdealAvailSys ℓ).handle (.inr release.out.Tag.Flush) () (normIdealAvail ℓ s)).eval g =
      (eqToHom rfl) ≫ g ((), flushIdealState ℓ (normIdealAvail ℓ s)) := by
  set sn := normIdealAvail ℓ s
  have hfA : sn.2.forA = if sn.1.toAlice then some true else none := rfl
  have hfB : sn.2.forB = if sn.1.toBob then some true else none := rfl
  dsimp only [IdealAvailSys, HSystem.besideR, release.hsys]
  rw [release.handle_out_Flush_eq]
  -- Collapse the 7 pure state-update `when` branches of `release.handle_out_Flush` linearly into `tailProg`.
  set aS := sn.1.aliceSent || sn.2.newStartA
  set bm := sn.1.bobMeasured || (sn.2.newStartB && sn.1.arrived)
  set an := sn.1.answered || (sn.2.newGetA && sn.1.baDone)
  set jd := sn.1.judged || (sn.2.newGetB && sn.1.abDone)
  set ar := sn.1.arrived || aS
  set ba := sn.1.baDone || bm
  set ab := sn.1.abDone || an
  let tailProg (aS' ar' bm' ba' an' ab' jd' : Bool) :
      HProg (KEY.E ℓ) (𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) (Unit × release.State ℓ) :=
    if (ab' && !sn.1.toBob) = true then
      HProg.ask KEY.E.Tag.ToBob true (ρ_ (𝟙_ QSys)).inv fun _ =>
        HProg.map (ρ_ (𝟙_ QSys)).hom
          (if (jd' && !sn.1.toAlice) = true then
            HProg.ask KEY.E.Tag.ToAlice true (ρ_ (𝟙_ QSys)).inv fun _ =>
              HProg.map (ρ_ (𝟙_ QSys)).hom
                (HProg.map (λ_ (𝟙_ QSys)).inv
                  (HProg.pure ((), (
                    { aliceSent := aS', arrived := ar', bobMeasured := bm',
                      baDone := ba', answered := an', abDone := ab', judged := jd',
                      toAlice := true, toBob := true } : release.State ℓ))))
          else
            HProg.map (λ_ (𝟙_ QSys)).inv
              (HProg.pure ((), (
                { aliceSent := aS', arrived := ar', bobMeasured := bm',
                  baDone := ba', answered := an', abDone := ab', judged := jd',
                  toAlice := sn.1.toAlice, toBob := true } : release.State ℓ))))
    else
      if (jd' && !sn.1.toAlice) = true then
        HProg.ask KEY.E.Tag.ToAlice true (ρ_ (𝟙_ QSys)).inv fun _ =>
          HProg.map (ρ_ (𝟙_ QSys)).hom
            (HProg.map (λ_ (𝟙_ QSys)).inv
              (HProg.pure ((), (
                { aliceSent := aS', arrived := ar', bobMeasured := bm',
                  baDone := ba', answered := an', abDone := ab', judged := jd',
                  toAlice := true, toBob := sn.1.toBob } : release.State ℓ))))
      else
        HProg.map (λ_ (𝟙_ QSys)).inv
          (HProg.pure ((), (
            { aliceSent := aS', arrived := ar', bobMeasured := bm',
              baDone := ba', answered := an', abDone := ab', judged := jd',
              toAlice := sn.1.toAlice, toBob := sn.1.toBob } : release.State ℓ)))
  have hifP : ∀ (c x : Bool) (P : Bool → HProg (KEY.E ℓ) (𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) (Unit × release.State ℓ)),
      (if c = true then P true else P x) = P (x || c) := fun c x P => by
    cases c <;> simp
  let K6 (aS' ar' bm' ba' an' jd' : Bool) :=
    if an' = true then tailProg aS' ar' bm' ba' an' true jd' else tailProg aS' ar' bm' ba' an' sn.1.abDone jd'
  let K5 (aS' ar' bm' an' jd' : Bool) :=
    if bm' = true then K6 aS' ar' bm' true an' jd' else K6 aS' ar' bm' sn.1.baDone an' jd'
  let K4 (aS' bm' an' jd' : Bool) :=
    if aS' = true then K5 aS' true bm' an' jd' else K5 aS' sn.1.arrived bm' an' jd'
  let K3 (aS' bm' an' : Bool) :=
    if (sn.2.newGetB && sn.1.abDone) = true then K4 aS' bm' an' true else K4 aS' bm' an' sn.1.judged
  let K2 (aS' bm' : Bool) :=
    if (sn.2.newGetA && sn.1.baDone) = true then K3 aS' bm' true else K3 aS' bm' sn.1.answered
  let K1 (aS' : Bool) :=
    if (sn.2.newStartB && sn.1.arrived) = true then K2 aS' true else K2 aS' sn.1.bobMeasured
  have hcollapse :
      (if sn.2.newStartA = true then K1 true else K1 sn.1.aliceSent) =
        tailProg aS ar bm ba an ab jd := by
    rw [hifP sn.2.newStartA sn.1.aliceSent K1]
    dsimp only [K1]
    rw [hifP (sn.2.newStartB && sn.1.arrived) sn.1.bobMeasured (K2 _)]
    dsimp only [K2]
    rw [hifP (sn.2.newGetA && sn.1.baDone) sn.1.answered (K3 _ _)]
    dsimp only [K3]
    rw [hifP (sn.2.newGetB && sn.1.abDone) sn.1.judged (K4 _ _ _)]
    dsimp only [K4]
    rw [hifP aS sn.1.arrived (fun ar' => K5 aS ar' bm an jd)]
    dsimp only [K5]
    rw [hifP bm sn.1.baDone (fun ba' => K6 aS ar bm ba' an jd)]
    dsimp only [K6]
    rw [hifP an sn.1.abDone (fun ab' => tailProg aS ar bm ba an ab' jd)]
  let Rkey := (KEY.hsys ℓ).relabel
    { f := Sum.inr, hQ := fun _ => rfl, hqIn := fun _ => rfl, hA := fun _ => rfl, hqOut := fun _ => rfl }
  have hlook : ∀ (P : Bool × Bool × Bool × Bool →
      HProg (KEY.E ℓ) (𝟙_ QSys ⊗ 𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) (Unit × release.State ℓ))
      (k : (Unit × release.State ℓ) × KEY.State ℓ → ((𝟙_ QSys ⊗ 𝟙_ QSys) ⊗ 𝟙_ QSys ⟶ D)),
      (HProg.interp Rkey
        (HProg.map (λ_ (𝟙_ QSys)).hom (HProg.ask KEY.E.Tag.Look () (ρ_ (𝟙_ QSys)).inv P)) sn.2).eval k =
      ((λ_ (𝟙_ QSys)).hom ▷ 𝟙_ QSys) ≫
        ((ρ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys ≫ (α_ (𝟙_ QSys) (𝟙_ QSys) (𝟙_ QSys)).hom) ≫
        (𝟙_ QSys ◁ (eqToHom rfl ▷ 𝟙_ QSys)) ≫
        (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).hom) ≫
        (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv) ≫
        (𝟙_ QSys ◁ (eqToHom rfl ▷ 𝟙_ QSys)) ≫
        (α_ (𝟙_ QSys) (𝟙_ QSys) (𝟙_ QSys)).inv ≫
        (HProg.interp Rkey
          (P (sn.2.newStartA, sn.2.newGetA, sn.2.newStartB, sn.2.newGetB))
          { sn.2 with newStartA := false, newGetA := false, newStartB := false, newGetB := false }).eval k := by
    intro P k
    rw [HProg.interp, HProg.interp]
    simp only [HProg.eval_map]
    have hL : Rkey.handle KEY.E.Tag.Look () sn.2 =
        HProg.map (eqToHom rfl ▷ KEY.QState ℓ)
          ((KEY.handle_E_Look ℓ () sn.2).bind fun r =>
            HProg.map (eqToHom rfl ▷ KEY.QState ℓ) (HProg.pure (r.1, r.2))) := rfl
    rw [hL, KEY.handle_E_Look_eq]
    simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, eqToHom_refl, Category.assoc]
    rfl
  rw [HProg.eval_map, HProg.eval_bind]
  dsimp -zeta only
  erw [hlook]
  dsimp -zeta only
  rw [HProg.interp, HProg.eval_map]
  change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫
    (HProg.interp Rkey
      (if sn.2.newStartA = true then K1 true else K1 sn.1.aliceSent) _).eval _ = _
  rw [hcollapse]
  have hcond_b : (ab && !sn.1.toBob) = true → sn.2.forB = none := fun h => by
    have htBF : sn.1.toBob = false := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    rw [hfB, htBF]; rfl
  have hcond_a : (jd && !sn.1.toAlice) = true → sn.2.forA = none := fun h => by
    have htAF : sn.1.toAlice = false := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    rw [hfA, htAF]; rfl
  have hm : ∀ (f : 𝟙_ QSys ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) ⟶ 𝟙_ QSys ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys)),
      f ≫ g ((), flushIdealState ℓ sn) = g ((), flushIdealState ℓ sn) := fun f => by
    have hf : f = 𝟙 _ := by
      let e : 𝟙_ QSys ⊗ (𝟙_ QSys ⊗ 𝟙_ QSys) ≅ 𝟙_ QSys :=
        (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).trans (λ_ (𝟙_ QSys))
      exact (cancel_mono e.hom).mp
        ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)
    rw [hf, Category.id_comp]
  have hTB : ∀ st, Rkey.handle KEY.E.Tag.ToBob true st =
      HProg.map (eqToHom rfl ▷ KEY.QState ℓ)
        ((KEY.handle_E_ToBob ℓ true st).bind fun r =>
          HProg.map (eqToHom rfl ▷ KEY.QState ℓ) (HProg.pure (r.1, r.2))) := fun _ => rfl
  have hTA : ∀ st, Rkey.handle KEY.E.Tag.ToAlice true st =
      HProg.map (eqToHom rfl ▷ KEY.QState ℓ)
        ((KEY.handle_E_ToAlice ℓ true st).bind fun r =>
          HProg.map (eqToHom rfl ▷ KEY.QState ℓ) (HProg.pure (r.1, r.2))) := fun _ => rfl
  dsimp only [tailProg]
  by_cases hB : (ab && !sn.1.toBob) = true <;> by_cases hA : (jd && !sn.1.toAlice) = true
  · have hfB0 := hcond_b hB
    have hfA0 := hcond_a hA
    have htB_or : (sn.1.toBob || ab) = true := by
      have : ab = true := (Bool.and_eq_true _ _).mp hB |>.1; simp [this]
    have htA_or : (sn.1.toAlice || jd) = true := by
      have : jd = true := (Bool.and_eq_true _ _).mp hA |>.1; simp [this]
    simp only [hB, hA, ↓reduceIte, HProg.interp, hTB, hTA, HProg.bind, HProg.whiskerL, HProg.eval_map,
      HProg.eval_pure, KEY.handle_E_ToBob_eq, KEY.handle_E_ToAlice_eq, hfB0, hfA0,
      Option.isNone_none, eqToHom_refl, Category.id_comp, ← Category.assoc]
    have hst : (
        { aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
          answered := an, abDone := ab, judged := jd, toAlice := true, toBob := true },
        { key := sn.2.key, startedA := sn.2.startedA, startedB := sn.2.startedB,
          forA := some true, forB := some true, newStartA := false, newGetA := false,
          newStartB := false, newGetB := false }) = flushIdealState ℓ sn := by
      dsimp only [flushIdealState]
      simp only [aS, bm, an, jd, ar, ba, ab, hB, hA, htB_or, htA_or, ↓reduceIte]
    rw [hst]; exact hm _
  · have hfB0 := hcond_b hB
    have hAF : (jd && !sn.1.toAlice) = false := Bool.eq_false_iff.mpr hA
    have htB_or : (sn.1.toBob || ab) = true := by
      have : ab = true := (Bool.and_eq_true _ _).mp hB |>.1; simp [this]
    have htA_or : (sn.1.toAlice || jd) = sn.1.toAlice := by
      cases ht : sn.1.toAlice <;> cases hj : jd <;> simp_all
    simp only [hB, hAF, Bool.false_eq_true, ↓reduceIte, HProg.interp, hTB, HProg.bind, HProg.whiskerL,
      HProg.eval_map, HProg.eval_pure, KEY.handle_E_ToBob_eq, hfB0, Option.isNone_none,
      eqToHom_refl, Category.id_comp, ← Category.assoc]
    have hst : (
        { aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
          answered := an, abDone := ab, judged := jd, toAlice := sn.1.toAlice, toBob := true },
        { key := sn.2.key, startedA := sn.2.startedA, startedB := sn.2.startedB,
          forA := sn.2.forA, forB := some true, newStartA := false, newGetA := false,
          newStartB := false, newGetB := false }) = flushIdealState ℓ sn := by
      dsimp only [flushIdealState]
      simp only [aS, bm, an, jd, ar, ba, ab, hB, hAF, htB_or, htA_or, Bool.false_eq_true, ↓reduceIte]
    rw [hst]; exact hm _
  · have hBF : (ab && !sn.1.toBob) = false := Bool.eq_false_iff.mpr hB
    have hfA0 := hcond_a hA
    have htB_or : (sn.1.toBob || ab) = sn.1.toBob := by
      cases ht : sn.1.toBob <;> cases hab' : ab <;> simp_all
    have htA_or : (sn.1.toAlice || jd) = true := by
      have : jd = true := (Bool.and_eq_true _ _).mp hA |>.1; simp [this]
    simp only [hBF, hA, Bool.false_eq_true, ↓reduceIte, HProg.interp, hTA, HProg.bind, HProg.whiskerL,
      HProg.eval_map, HProg.eval_pure, KEY.handle_E_ToAlice_eq, hfA0, Option.isNone_none,
      eqToHom_refl, Category.id_comp, ← Category.assoc]
    have hst : (
        { aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
          answered := an, abDone := ab, judged := jd, toAlice := true, toBob := sn.1.toBob },
        { key := sn.2.key, startedA := sn.2.startedA, startedB := sn.2.startedB,
          forA := some true, forB := sn.2.forB, newStartA := false, newGetA := false,
          newStartB := false, newGetB := false }) = flushIdealState ℓ sn := by
      dsimp only [flushIdealState]
      simp only [aS, bm, an, jd, ar, ba, ab, hBF, hA, htB_or, htA_or, Bool.false_eq_true, ↓reduceIte]
    rw [hst]; exact hm _
  · have hBF : (ab && !sn.1.toBob) = false := Bool.eq_false_iff.mpr hB
    have hAF : (jd && !sn.1.toAlice) = false := Bool.eq_false_iff.mpr hA
    have htB_or : (sn.1.toBob || ab) = sn.1.toBob := by
      cases ht : sn.1.toBob <;> cases hab' : ab <;> simp_all
    have htA_or : (sn.1.toAlice || jd) = sn.1.toAlice := by
      cases ht : sn.1.toAlice <;> cases hj : jd <;> simp_all
    simp only [hBF, hAF, Bool.false_eq_true, ↓reduceIte, HProg.interp,
      HProg.eval_map, HProg.eval_pure, eqToHom_refl, Category.id_comp, ← Category.assoc]
    have hst : (
        { aliceSent := aS, arrived := ar, bobMeasured := bm, baDone := ba,
          answered := an, abDone := ab, judged := jd, toAlice := sn.1.toAlice, toBob := sn.1.toBob },
        { key := sn.2.key, startedA := sn.2.startedA, startedB := sn.2.startedB,
          forA := sn.2.forA, forB := sn.2.forB, newStartA := false, newGetA := false,
          newStartB := false, newGetB := false }) = flushIdealState ℓ sn := by
      dsimp only [flushIdealState]
      simp only [aS, bm, an, jd, ar, ba, ab, hBF, hAF, htB_or, htA_or, Bool.false_eq_true, ↓reduceIte]
    rw [hst]; exact hm _

/-- **Bridge 4c**: exact `0`-error simulation `IdealAvailSys ℓ ⟶ AvailMid true`. -/
def idealAvailToMidHomOn :
    AC.Resource.HomOn (IdealAvailSys ℓ).res (AvailMid true n m k ℓ).res :=
  HSystem.homOn_of_ports (IdealAvailSys ℓ) (AvailMid true n m k ℓ)
    (normIdealAvail ℓ) (mapIdealToMid n ℓ)
    (by
      -- `initN`
      dsimp only [IdealAvailSys, HSystem.besideR, HSystem.initM, release.hsys, KEY.hsys]
      rw [release.init_eq, KEY.init_eq]
      simp only [HProg.bind, HProg.whiskerR, HProg.whiskerL, HProg.eval_map, HProg.eval_draw,
        HProg.eval_pure, normIdealAvail, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte])
    (by
      -- `stepN`
      intro j q s
      set sn := normIdealAvail ℓ s
      rcases j with (a | b) | f
      · cases a
        · -- `A.Start`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys]
          rw [KEY.handle_A_Start_eq]
          simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
          dsimp only [sn]
          rw [normIdealAvail_step_A_Start]
        · -- `A.Get`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys]
          rw [KEY.handle_A_Get_eq]
          cases hstA : sn.2.startedA
          · simp only [hstA, Bool.not_false, ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map,
              HProg.eval_pure]
            have hEq : (sn.1, (
                { key := sn.2.key, startedA := false, startedB := sn.2.startedB,
                  forA := sn.2.forA, forB := sn.2.forB, newStartA := sn.2.newStartA,
                  newGetA := sn.2.newGetA, newStartB := sn.2.newStartB, newGetB := sn.2.newGetB } : KEY.State ℓ)) =
              sn := by rw [← hstA]
            rw [hEq]; dsimp only [sn]; rw [normIdealAvail_idem]
          · simp only [hstA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hfA : sn.2.forA with
            | none =>
              simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
              have hEq : (sn.1, (
                  { key := sn.2.key, startedA := true, startedB := sn.2.startedB,
                    forA := none, forB := sn.2.forB, newStartA := sn.2.newStartA, newGetA := true,
                    newStartB := sn.2.newStartB, newGetB := sn.2.newGetB } : KEY.State ℓ)) =
                (sn.1, { sn.2 with newGetA := true }) := by
                rw [← hstA, ← hfA]
              rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_A_Get ℓ s hstA]
            | some b =>
              cases b with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte,
                  HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
                have hEq : (sn.1, (
                    { key := sn.2.key, startedA := true, startedB := sn.2.startedB,
                      forA := some false, forB := sn.2.forB, newStartA := sn.2.newStartA, newGetA := true,
                      newStartB := sn.2.newStartB, newGetB := sn.2.newGetB } : KEY.State ℓ)) =
                  (sn.1, { sn.2 with newGetA := true }) := by
                  rw [← hstA, ← hfA]
                rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_A_Get ℓ s hstA]
              | true =>
                simp only [↓reduceIte,
                  HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
                have hEq : (sn.1, (
                    { key := sn.2.key, startedA := true, startedB := sn.2.startedB,
                      forA := some true, forB := sn.2.forB, newStartA := sn.2.newStartA, newGetA := true,
                      newStartB := sn.2.newStartB, newGetB := sn.2.newGetB } : KEY.State ℓ)) =
                  (sn.1, { sn.2 with newGetA := true }) := by
                  rw [← hfA, ← hstA]
                rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_A_Get ℓ s hstA]
      · cases b
        · -- `B.Start`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys]
          rw [KEY.handle_B_Start_eq]
          simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
          dsimp only [sn]
          rw [normIdealAvail_step_B_Start]
        · -- `B.Get`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys]
          rw [KEY.handle_B_Get_eq]
          cases hstB : sn.2.startedB
          · simp only [hstB, Bool.not_false, ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map,
              HProg.eval_pure]
            have hEq : (sn.1, (
                { key := sn.2.key, startedA := sn.2.startedA, startedB := false,
                  forA := sn.2.forA, forB := sn.2.forB, newStartA := sn.2.newStartA,
                  newGetA := sn.2.newGetA, newStartB := sn.2.newStartB, newGetB := sn.2.newGetB } : KEY.State ℓ)) =
              sn := by rw [← hstB]
            rw [hEq]; dsimp only [sn]; rw [normIdealAvail_idem]
          · simp only [hstB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hfB : sn.2.forB with
            | none =>
              simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
              have hEq : (sn.1, (
                  { key := sn.2.key, startedA := sn.2.startedA, startedB := true,
                    forA := sn.2.forA, forB := none, newStartA := sn.2.newStartA, newGetA := sn.2.newGetA,
                    newStartB := sn.2.newStartB, newGetB := true } : KEY.State ℓ)) =
                (sn.1, { sn.2 with newGetB := true }) := by
                rw [← hstB, ← hfB]
              rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_B_Get ℓ s hstB]
            | some b =>
              cases b with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte,
                  HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
                have hEq : (sn.1, (
                    { key := sn.2.key, startedA := sn.2.startedA, startedB := true,
                      forA := sn.2.forA, forB := some false, newStartA := sn.2.newStartA, newGetA := sn.2.newGetA,
                      newStartB := sn.2.newStartB, newGetB := true } : KEY.State ℓ)) =
                  (sn.1, { sn.2 with newGetB := true }) := by
                  rw [← hstB, ← hfB]
                rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_B_Get ℓ s hstB]
              | true =>
                simp only [↓reduceIte,
                  HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
                have hEq : (sn.1, (
                    { key := sn.2.key, startedA := sn.2.startedA, startedB := true,
                      forA := sn.2.forA, forB := some true, newStartA := sn.2.newStartA, newGetA := sn.2.newGetA,
                      newStartB := sn.2.newStartB, newGetB := true } : KEY.State ℓ)) =
                  (sn.1, { sn.2 with newGetB := true }) := by
                  rw [← hfB, ← hstB]
                rw [hEq]; dsimp only [sn]; rw [normIdealAvail_step_B_Get ℓ s hstB]
      · -- `Flush`
        cases f; cases q
        rw [eval_idealAvail_flush, eval_idealAvail_flush, normIdealAvail_flush])
    (by
      -- `init`
      dsimp only [IdealAvailSys, AvailMid, HSystem.besideR, HSystem.initM, release.hsys,
        KEY.hsys, availMidInit]
      rw [release.init_eq, KEY.init_eq]
      simp only [HProg.bind, HProg.whiskerR, HProg.whiskerL, HProg.eval_map, HProg.eval_draw,
        HProg.eval_pure, mapIdealToMid, Bool.or_false, Bool.false_and, comp_sample_hom]
      refine congrArg (ACLang.sample _) (funext fun key =>
        congrArg (ACLang.sample _) (funext fun θ =>
        congrArg (ACLang.sample _) (funext fun θ' => ?_)))
      simp only [Iso.inv_hom_id_assoc])
    (by
      -- `step`
      intro j q s
      let _ := (AvailI ℓ).canQ j
      let _ := (AvailI ℓ).canA j
      set sn := normIdealAvail ℓ s
      have haS_eq : (sn.1.aliceSent || sn.2.newStartA) = sn.2.startedA := normIdealAvail_aS_or_nSA ℓ s
      have htA_ba : sn.1.toAlice = true → sn.1.baDone = true ∧ sn.2.startedA = true := by
        dsimp only [sn, normIdealAvail]
        intro h
        have hjd := (Bool.and_eq_true _ _).mp h |>.2
        have hab := (Bool.and_eq_true _ _).mp hjd |>.2
        have han := (Bool.and_eq_true _ _).mp hab |>.2
        have hba := (Bool.and_eq_true _ _).mp han |>.2
        have hbm := (Bool.and_eq_true _ _).mp hba |>.2
        have har := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbm |>.1) |>.2
        have haS := (Bool.and_eq_true _ _).mp har |>.2
        exact ⟨hba, (Bool.and_eq_true _ _).mp haS |>.2⟩
      have hab_bm : sn.1.abDone = true → sn.1.bobMeasured = true ∧ sn.2.startedB = true := by
        dsimp only [sn, normIdealAvail]
        intro h
        have han := (Bool.and_eq_true _ _).mp h |>.2
        have hba := (Bool.and_eq_true _ _).mp han |>.2
        have hbm := (Bool.and_eq_true _ _).mp hba |>.2
        exact ⟨hbm, (Bool.and_eq_true _ _).mp hbm |>.2⟩
      have hfA : sn.2.forA = if sn.1.toAlice then some true else none := rfl
      have hfB : sn.2.forB = if sn.1.abDone then some true else none := rfl
      have hrhs_pull :
          (writeQ q ((AvailI ℓ).qIn j) ⊗ₘ mapIdealToMid n ℓ sn) ≫
            (AvailMid true n m k ℓ).stepM j =
          ACLang.sample (Bits n) fun θ =>
          ACLang.sample (Bits n) fun θ' =>
            ((AvailI ℓ).qInObj j ◁ (λ_ (𝟙_ QSys)).hom) ≫
              ((availMidHandle true n m k ℓ j q
                { key := sn.2.key, θ, θ',
                  aliceSent := sn.1.aliceSent || sn.2.newStartA,
                  arrived := sn.1.arrived,
                  bobMeasured := sn.1.bobMeasured || (sn.1.arrived && sn.2.newStartB),
                  baDone := sn.1.baDone,
                  answered := sn.1.answered || (sn.1.baDone && sn.2.newGetA),
                  abDone := sn.1.abDone,
                  judged := sn.1.judged || (sn.1.abDone && sn.2.newGetB),
                  vbDone := sn.1.toAlice }).eval
                fun r => writeQ r.1 ((AvailI ℓ).qOut j) ⊗ₘ writeP r.2 (𝟙_ QSys)) := by
        conv_lhs =>
          simp only [mapIdealToMid, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom,
            comp_sample_hom, sample_comp_hom]
        refine congrArg (ACLang.sample _) (funext fun θ =>
          congrArg (ACLang.sample _) (funext fun θ' => ?_))
        rw [← MonoidalCategory.tensorHom_def, ← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom,
          Category.assoc, (AvailMid true n m k ℓ).step_written j q _, id_tensorHom]
      rw [hrhs_pull]
      have hmon : (α_ (𝟙_ QSys) (𝟙_ QSys) (𝟙_ QSys)).inv ≫
          ((β_ (𝟙_ QSys) (𝟙_ QSys)).hom ▷ 𝟙_ QSys) ≫
          (α_ (𝟙_ QSys) (𝟙_ QSys) (𝟙_ QSys)).hom ≫
          (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).hom) ≫
          (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv) ≫
          (α_ (𝟙_ QSys) (𝟙_ QSys) (𝟙_ QSys)).inv ≫
          ((β_ (𝟙_ QSys) (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ≫
          (α_ (𝟙_ QSys) (𝟙_ QSys) (𝟙_ QSys)).hom ≫
          (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).hom) = 𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).hom :=
        (cancel_mono (λ_ (𝟙_ QSys)).hom).mp
          ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)
      rcases j with (a | b) | f
      · cases a
        · -- `A.Start`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys, availMidHandle]
          rw [KEY.handle_A_Start_eq]
          simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealToMid,
            MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom, Bool.or_true]
          refine congrArg (ACLang.sample _) (funext fun θ =>
            congrArg (ACLang.sample _) (funext fun θ' => ?_))
          simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
          rw [← whisker_exchange_assoc, reassoc_of% hmon]
        · -- `A.Get`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys, availMidHandle]
          rw [KEY.handle_A_Get_eq, haS_eq]
          cases hstA : sn.2.startedA
          · simp only [hstA, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealToMid, haS_eq,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun θ =>
              congrArg (ACLang.sample _) (funext fun θ' => ?_))
            simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
            rw [← whisker_exchange_assoc, reassoc_of% hmon]
          · cases hba : sn.1.baDone
            · have htAF : sn.1.toAlice = false := by
                cases h : sn.1.toAlice
                · rfl
                · exact Bool.noConfusion ((htA_ba h).1.symm.trans hba)
              have hfA0 : sn.2.forA = none := by rw [hfA, htAF]; rfl
              simp only [hstA, hba, hfA0, Bool.not_true, Bool.and_false,
                Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealToMid, haS_eq,
                MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
              refine congrArg (ACLang.sample _) (funext fun θ =>
                congrArg (ACLang.sample _) (funext fun θ' => ?_))
              simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
              rw [← whisker_exchange_assoc, reassoc_of% hmon]
            · cases htA : sn.1.toAlice
              · have hfA0 : sn.2.forA = none := by rw [hfA, htA]; rfl
                simp only [hstA, hba, htA, hfA0, Bool.not_true, Bool.and_true,
                  Bool.or_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealToMid, haS_eq,
                  MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
                refine congrArg (ACLang.sample _) (funext fun θ =>
                  congrArg (ACLang.sample _) (funext fun θ' => ?_))
                simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
                rw [← whisker_exchange_assoc, reassoc_of% hmon]
              · have hfA1 : sn.2.forA = some true := by rw [hfA, htA]; rfl
                simp only [hstA, hba, htA, hfA1, Bool.not_true, Bool.and_true,
                  Bool.true_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte, HProg.bind,
                  HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealToMid, haS_eq,
                  MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
                refine congrArg (ACLang.sample _) (funext fun θ =>
                  congrArg (ACLang.sample _) (funext fun θ' => ?_))
                simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
                rw [← whisker_exchange_assoc, reassoc_of% hmon]
      · cases b
        · -- `B.Start`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys, availMidHandle]
          rw [KEY.handle_B_Start_eq]
          cases har : sn.1.arrived <;> cases hbm : sn.1.bobMeasured <;> cases hnSB : sn.2.newStartB <;>
            (simp only [har, hbm, Bool.and_true, Bool.and_false,
              Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map,
              HProg.eval_pure, mapIdealToMid, MonoidalCategory.tensorHom_def,
              whiskerLeft_sample_hom, comp_sample_hom];
             refine congrArg (ACLang.sample _) (funext fun θ =>
               congrArg (ACLang.sample _) (funext fun θ' => ?_));
             simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp];
             rw [← whisker_exchange_assoc, reassoc_of% hmon])
        · -- `B.Get`
          cases q
          dsimp only [IdealAvailSys, HSystem.besideR, KEY.hsys, availMidHandle]
          rw [KEY.handle_B_Get_eq]
          cases hab : sn.1.abDone
          · have hfB0 : sn.2.forB = none := by rw [hfB, hab]; rfl
            cases hstB : sn.2.startedB <;>
              (simp only [hab, hstB, hfB0, Bool.not_true, Bool.not_false, Bool.and_false,
                Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealToMid,
                MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom];
               refine congrArg (ACLang.sample _) (funext fun θ =>
                 congrArg (ACLang.sample _) (funext fun θ' => ?_));
               simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp];
               rw [← whisker_exchange_assoc, reassoc_of% hmon])
          · have ⟨hbmT, hstBT⟩ := hab_bm hab
            have hfB1 : sn.2.forB = some true := by rw [hfB, hab]; rfl
            simp only [hab, hbmT, hstBT, hfB1, Bool.not_true, Bool.true_or, Bool.and_true,
              Bool.or_true, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
              HProg.eval_map, HProg.eval_pure, mapIdealToMid, MonoidalCategory.tensorHom_def,
              whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun θ =>
              congrArg (ACLang.sample _) (funext fun θ' => ?_))
            simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
            rw [← whisker_exchange_assoc, reassoc_of% hmon]
      · -- `Flush`
        cases f; cases q
        rw [eval_idealAvail_flush]
        dsimp only [availMidHandle, flushIdealState, mapIdealToMid]
        simp only [eqToHom_refl, Category.id_comp, HProg.eval_pure, MonoidalCategory.tensorHom_def,
          whiskerLeft_sample_hom, comp_sample_hom, Bool.or_false, Bool.and_false]
        refine congrArg (ACLang.sample _) (funext fun θ =>
          congrArg (ACLang.sample _) (funext fun θ' => ?_))
        rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
        refine congrArg ((𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).hom) ≫ (writeQ () none ▷ 𝟙_ QSys) ≫
          packQ Unit none ◁ writeP · (𝟙_ QSys)) ?_
        dsimp only [sn]
        simp only [Bool.and_comm])

theorem obs_avail_ideal (D : AC.Distinguisher (AvailIface ℓ)) :
    AC.obs (((KEY ℓ).comp (AC.Converter.parR (KEY.H ℓ).iface (release ℓ))).comp D) =
      (AC.attach D ((AvailMid true n m k ℓ).res.restrict (availRel ℓ))).obs := by
  rw [AC.obs_comp, AC.toRes_comp]
  let hFuse : AC.Resource.Hom ((IdealAvailSys ℓ).res.restrict (availRel ℓ))
      (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (release ℓ)) (KEY ℓ).toRes) :=
    (HSystem.besideRHom (release.hsys ℓ) (KEY.hsys ℓ)).comp
      (AC.Resource.Hom.under _ (unsumIso (KEY.hsys ℓ).res).toHom)
  let hSim := (idealAvailToMidHomOn n m k ℓ).restrict (availRel ℓ)
  have h1 : (AC.attach D ((IdealAvailSys ℓ).res.restrict (availRel ℓ))).obs =
      (AC.attach D (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (release ℓ)) (KEY ℓ).toRes)).obs :=
    (hFuse.under D).obs_eq
  have h2 : (AC.attach D ((IdealAvailSys ℓ).res.restrict (availRel ℓ))).obs =
      (AC.attach D ((AvailMid true n m k ℓ).res.restrict (availRel ℓ))).obs :=
    (hSim.normalSelf.under D).obs_eq.symm.trans (hSim.normalHom.under D).obs_eq
  exact h1.symm.trans h2

end Bridge4c

/-! ## Assembly: `post_available` -/

/-- **Stage S4**: `post` constructs `KEY ℓ` with availability error at most `honestAbort n m k`. -/
theorem post_available (n m k ℓ t : ℕ) :
    AC.Available Set.univ
      (assumpRes n m k ℓ t)
      (post n m k ℓ t)
      (KEY ℓ)
      (postBetaR n m k ℓ t)
      (release ℓ)
      (fun _ => honestAbort n m k) := by
  intro D _
  rw [AC.dist, obs_avail_real n m k ℓ t D, obs_avail_ideal n m k ℓ D,
    ← obs_avail_mid_false_eq_real n m k ℓ t D]
  exact dist_avail_mid n m k ℓ D

end

end ACBB84.PostAvail
