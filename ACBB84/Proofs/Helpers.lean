/-
# Shared proof helpers for `ac-bb84`

Small, reusable lemmas used across `QLayer` and `Post*`:
* `qkron` + `qroute_simp` — direct Kronecker-factor normalisation for `mm` of every `QSys` monoidal
  combinator (`≫`, `𝟙`, `⊗ₘ`, `◁`, `▷`, `α_`, `λ_`, `ρ_`, `β_`, `discard`, `writeP`, `writeQ`).
  Keeping `qkron` as a semireducible `def` typed directly as `Matrix (X ⊗ Y) (X ⊗ Y) ℂ` preserves
  exact syntactic matching at arbitrary nesting depth.
* `hom_ext_unit` / `hom_ext_pair` / `hom_ext_triple` / `hom_ext_triple_l` — extensionality on
  `qkron` products of matrix units.
* `unsumIso` — relates `(R.restrict sumRelabel)` to `QIface.unsum R`.
* `comp_case_move` / `case_eq_of_factor` — commutes a morphism across `AC.Register.case`.
-/
import ACBB84.Specs

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys CategoryTheory MonoidalCategory
open Matrix Kronecker MatrixMap

namespace ACBB84.Proofs

noncomputable section

/-! ## `qkron` and direct Kronecker normalisation (`qroute_simp`) -/

/-- The unique matrix unit `|()⟩⟨()|` of `𝟙_ QSys`. -/
def unitMat : Matrix (𝟙_ QSys).carrier (𝟙_ QSys).carrier ℂ :=
  Matrix.single (PUnit.unit : (𝟙_ QSys).carrier) PUnit.unit (1 : ℂ)

/-- Kronecker product typed directly on `(X ⊗ Y).carrier` so `simp` matches nested tensors
syntactically without unfolding `MonoidalCategoryStruct.tensorObj`. -/
def qkron {X Y : QSys} (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) : Matrix (X ⊗ Y) (X ⊗ Y) ℂ :=
  M ⊗ₖ N

theorem single_unit_eq_unitMat :
    Matrix.single (m := (𝟙_ QSys).carrier) (n := (𝟙_ QSys).carrier)
      PUnit.unit PUnit.unit (1 : ℂ) = unitMat := rfl

@[simp] theorem single_pair_qkron (X Y : QSys) (x x' : X) (y y' : Y) :
    Matrix.single (m := (X ⊗ Y).carrier) (n := (X ⊗ Y).carrier) (x, y) (x', y') (1 : ℂ) =
      qkron (Matrix.single (m := X.carrier) (n := X.carrier) x x' (1 : ℂ))
        (Matrix.single (m := Y.carrier) (n := Y.carrier) y y' (1 : ℂ)) := by
  rw [qkron, Subsingleton.elim (X ⊗ Y).decEq instDecidableEqProd]
  exact single_pair x x' y y'

@[simp] theorem smul_qkron {X Y : QSys} (c : ℂ) (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    qkron (c • M) N = c • qkron M N := smul_kronecker c M N

@[simp] theorem qkron_smul {X Y : QSys} (c : ℂ) (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    qkron M (c • N) = c • qkron M N := kronecker_smul c M N

@[simp] theorem mm_comp_apply {X Y Z : QSys} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Matrix X X ℂ) :
    mm (f ≫ g) M = mm g (mm f M) := rfl

@[simp] theorem mm_id_apply' (X : QSys) (M : Matrix X X ℂ) :
    mm (𝟙 X) M = M := rfl

@[simp] theorem mm_tensorHom_apply {X X' Y Y' : QSys} (f : X ⟶ X') (g : Y ⟶ Y')
    (MX : Matrix X X ℂ) (MY : Matrix Y Y ℂ) :
    mm (f ⊗ₘ g) (qkron MX MY) = qkron (mm f MX) (mm g MY) :=
  kron_map_of_kron_state (mm f) (mm g) MX MY

@[simp] theorem mm_whiskerLeft_apply (X : QSys) {Y Y' : QSys} (g : Y ⟶ Y')
    (MX : Matrix X X ℂ) (MY : Matrix Y Y ℂ) :
    mm (X ◁ g) (qkron MX MY) = qkron MX (mm g MY) :=
  kron_map_of_kron_state (MatrixMap.id X ℂ) (mm g) MX MY

@[simp] theorem mm_whiskerRight_apply {X X' : QSys} (f : X ⟶ X') (Y : QSys)
    (MX : Matrix X X ℂ) (MY : Matrix Y Y ℂ) :
    mm (f ▷ Y) (qkron MX MY) = qkron (mm f MX) MY :=
  kron_map_of_kron_state (mm f) (MatrixMap.id Y ℂ) MX MY

@[simp] theorem mm_associator_hom_apply (X Y Z : QSys)
    (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) (P : Matrix Z Z ℂ) :
    mm (α_ X Y Z).hom (qkron (qkron M N) P) = qkron M (qkron N P) :=
  kronecker_assoc' M N P

@[simp] theorem mm_associator_inv_apply (X Y Z : QSys)
    (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) (P : Matrix Z Z ℂ) :
    mm (α_ X Y Z).inv (qkron M (qkron N P)) = qkron (qkron M N) P := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [mm_associator_inv, qkron, kroneckerMap_apply, mul_assoc]

@[simp] theorem mm_leftUnitor_hom_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (λ_ X).hom (qkron unitMat M) = M := by
  ext a a'
  simp [mm_leftUnitor_hom, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_leftUnitor_inv_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (λ_ X).inv M = qkron unitMat M := by
  ext ⟨u, a⟩ ⟨u', a'⟩
  cases u; cases u'
  simp [mm_leftUnitor_inv, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_rightUnitor_hom_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (ρ_ X).hom (qkron M unitMat) = M := by
  ext a a'
  simp [mm_rightUnitor_hom, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_rightUnitor_inv_apply (X : QSys) (M : Matrix X X ℂ) :
    mm (ρ_ X).inv M = qkron M unitMat := by
  ext ⟨a, u⟩ ⟨a', u'⟩
  cases u; cases u'
  simp [mm_rightUnitor_inv, qkron, unitMat, kroneckerMap_apply]

@[simp] theorem mm_braiding_hom_apply (X Y : QSys) (M : Matrix X X ℂ) (N : Matrix Y Y ℂ) :
    mm (β_ X Y).hom (qkron M N) = qkron N M := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  change ((M ⊗ₖ N).submatrix (Equiv.prodComm X Y).symm (Equiv.prodComm X Y).symm) (b, a) (b', a') = _
  simp [qkron, kroneckerMap_apply, mul_comm]

@[simp] theorem mm_braiding_inv_apply (X Y : QSys) (M : Matrix Y Y ℂ) (N : Matrix X X ℂ) :
    mm (β_ X Y).inv (qkron M N) = qkron N M := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  change ((M ⊗ₖ N).submatrix (Equiv.prodComm X Y) (Equiv.prodComm X Y)) (a, b) (a', b') = _
  simp [qkron, kroneckerMap_apply, mul_comm]

@[simp] theorem mm_discard_comp {X Y : QSys} (c : X ⟶ Y) (M : Matrix X X ℂ) :
    mm (AC.Affine.discard Y) (mm c M) = mm (AC.Affine.discard X) M := by
  have h : c ≫ AC.Affine.discard Y = AC.Affine.discard X := AC.Affine.discard_unique _
  rw [← mm_comp_apply, h]

@[simp] theorem mm_discard_unit (M : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ) :
    mm (AC.Affine.discard (𝟙_ QSys)) M = M := by
  have h : AC.Affine.discard (𝟙_ QSys) = 𝟙 (𝟙_ QSys) :=
    (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
  rw [h, mm_id_apply']

@[simp] theorem mm_discard_single (X : QSys) (a b : X) :
    mm (AC.Affine.discard X) (Matrix.single a b (1 : ℂ)) =
      (if a = b then (1 : ℂ) else 0) • unitMat := by
  ext ⟨⟩ ⟨⟩
  rw [mm_discard, Matrix.trace]
  by_cases h : a = b
  · subst h; simp [unitMat, Matrix.single]
  · simp [unitMat, Matrix.single, h, Ne.symm h]

@[simp] theorem mm_discard_qkron (X Y : QSys) (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    mm (AC.Affine.discard (X ⊗ Y)) (qkron A B) = (A.trace * B.trace) • unitMat := by
  ext ⟨⟩ ⟨⟩
  rw [mm_discard, qkron, Matrix.trace_kronecker]
  simp [unitMat]

@[simp] theorem mm_writeP_apply {X : Type} [CanHold QSys X] (x : X) (Q : QSys) (M : Matrix Q Q ℂ) :
    mm (writeP x Q) M = qkron (mm (AC.Register.point x) unitMat) M := by
  simp only [writeP, mm_comp_apply, mm_leftUnitor_inv_apply, mm_whiskerRight_apply]

@[simp] theorem mm_writeQ_none_apply {X : Type} [CanHold QSys X] (x : X) :
    mm (writeQ (C := QSys) x none) unitMat = mm (AC.Register.point x) unitMat := by
  simp only [writeQ_none]

@[simp] theorem mm_writeQ_some_apply {X : Type} [CanHold QSys X] (x : X) (Q : QSys)
    (M : Matrix Q Q ℂ) :
    mm (writeQ (C := QSys) x (some Q)) M = qkron (mm (AC.Register.point x) unitMat) M := by
  simp only [writeQ_some, mm_writeP_apply]

/-- Normalise a `QSys` structural/routing equality on a `qkron` of matrix units. -/
macro "qroute_simp" : tactic =>
  `(tactic| simp only [
      single_unit_eq_unitMat,
      mm_comp_apply, mm_id_apply',
      mm_tensorHom_apply, mm_whiskerLeft_apply, mm_whiskerRight_apply,
      mm_associator_hom_apply, mm_associator_inv_apply,
      mm_leftUnitor_hom_apply, mm_leftUnitor_inv_apply,
      mm_rightUnitor_hom_apply, mm_rightUnitor_inv_apply,
      mm_braiding_hom_apply, mm_braiding_inv_apply,
      mm_writeP_apply, mm_writeQ_none_apply, mm_writeQ_some_apply,
      mm_discard_comp, mm_discard_unit, mm_discard_single, mm_discard_qkron,
      smul_qkron, qkron_smul, map_smul,
      mul_smul, one_smul, zero_smul, eqToHom_refl])

/-! ## Extensionality on `qkron` products of matrix units -/

theorem hom_ext_unit {Z : QSys} {f g : 𝟙_ QSys ⟶ Z}
    (h : mm f unitMat = mm g unitMat) : f = g :=
  QSys.hom_ext <| mm_ext fun ⟨⟩ ⟨⟩ => h

theorem hom_ext_pair {X Y Z : QSys} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x x' : X) (y y' : Y),
      mm f (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ))) =
        mm g (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ)))) : f = g :=
  QSys.hom_ext <| mm_ext fun ⟨x, y⟩ ⟨x', y'⟩ => by
    rw [single_pair_qkron]; exact h x x' y y'

theorem hom_ext_triple {X Y Z W : QSys} {f g : X ⊗ (Y ⊗ Z) ⟶ W}
    (h : ∀ (x x' : X) (y y' : Y) (z z' : Z),
      mm f (qkron (Matrix.single x x' (1 : ℂ))
          (qkron (Matrix.single y y' (1 : ℂ)) (Matrix.single z z' (1 : ℂ)))) =
        mm g (qkron (Matrix.single x x' (1 : ℂ))
          (qkron (Matrix.single y y' (1 : ℂ)) (Matrix.single z z' (1 : ℂ))))) : f = g :=
  hom_ext_pair fun x x' ⟨y, z⟩ ⟨y', z'⟩ => by
    rw [single_pair_qkron]; exact h x x' y y' z z'

theorem hom_ext_triple_l {X Y Z W : QSys} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ (x x' : X) (y y' : Y) (z z' : Z),
      mm f (qkron (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ)))
          (Matrix.single z z' (1 : ℂ))) =
        mm g (qkron (qkron (Matrix.single x x' (1 : ℂ)) (Matrix.single y y' (1 : ℂ)))
          (Matrix.single z z' (1 : ℂ)))) : f = g :=
  hom_ext_pair fun ⟨x, y⟩ ⟨x', y'⟩ z z' => by
    rw [single_pair_qkron]; exact h x x' y y' z z'

/-! ## General categorical / `HSystem` helpers -/

def unsumIso {H E : QIface QSys} (R : AC.Resource (H.sum E).iface) :
    AC.Resource.Iso (R.restrict (QIface.sumRelabel H E)) (QIface.unsum R) where
  e := Iso.refl _
  init := by simp [AC.Resource.restrict, QIface.unsum]
  step j := by
    rcases j with h | e <;>
      simp [AC.Resource.restrict, QIface.unsum, QIface.sumRelabel]

theorem comp_case_move {A B L₁ L₂ R₁ R₂ : QSys} {X : Type} [CanHold QSys X] {D : QSys}
    (g : A ⟶ B) (f₁ : A ⟶ L₁ ⊗ (AC.reg QSys X ⊗ R₁)) (f₂ : B ⟶ L₂ ⊗ (AC.reg QSys X ⊗ R₂))
    (p : L₁ ⟶ L₂) (q : R₁ ⟶ R₂)
    (hf : g ≫ f₂ = f₁ ≫ (p ⊗ₘ (AC.reg QSys X ◁ q)))
    (k₁ : X → (L₁ ⊗ R₁ ⟶ D)) (k₂ : X → (L₂ ⊗ R₂ ⟶ D))
    (hk : ∀ x, (p ⊗ₘ q) ≫ k₂ x = k₁ x) :
    AC.Register.case f₁ k₁ = g ≫ AC.Register.case f₂ k₂ := by
  rw [AC.Register.comp_case, hf, AC.Register.case_context]
  exact congrArg (AC.Register.case f₁) (funext fun x => (hk x).symm)

theorem case_eq_of_factor {A L₁ L₂ R₁ R₂ D : QSys} {X : Type} [CanHold QSys X]
    {f₁ : A ⟶ L₁ ⊗ (AC.reg QSys X ⊗ R₁)} {f₂ : A ⟶ L₂ ⊗ (AC.reg QSys X ⊗ R₂)}
    {k₁ : X → (L₁ ⊗ R₁ ⟶ D)} {k₂ : X → (L₂ ⊗ R₂ ⟶ D)}
    (p : L₁ ⟶ L₂) (q : R₁ ⟶ R₂)
    (hf : f₂ = f₁ ≫ (p ⊗ₘ (AC.reg QSys X ◁ q)))
    (hk : ∀ x, (p ⊗ₘ q) ≫ k₂ x = k₁ x) :
    AC.Register.case f₁ k₁ = AC.Register.case f₂ k₂ := by
  rw [hf, AC.Register.case_context]
  exact congrArg (AC.Register.case f₁) (funext fun x => (hk x).symm)

theorem discard_state (f : 𝟙_ QSys ⟶ Qubits n) :
    f ≫ AC.Affine.discard (Qubits n) = 𝟙 (𝟙_ QSys) :=
  (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm

theorem comp_sample_hom {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A B D : QSys}
    (f : A ⟶ B) (g : X → (B ⟶ D)) :
    f ≫ ACLang.sample X g = ACLang.sample X (fun x => f ≫ g x) := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (f ≫ ACLang.sample X g) (Matrix.single i j 1) =
    mm (ACLang.sample X (fun x => f ≫ g x)) (Matrix.single i j 1)
  simp only [mm_comp_apply, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply]

theorem sample_const {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A D : QSys}
    (f : A ⟶ D) :
    ACLang.sample X (fun _ => f) = f := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (ACLang.sample X (fun _ => f)) (Matrix.single i j 1) = mm f (Matrix.single i j 1)
  rw [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h1 : invCard X * (Fintype.card X : ℂ) = 1 := by
    simp [invCard, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  rw [h1, one_smul]

theorem sample_comm {X Y : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [Nonempty Y] [CanHold QSys Y] {A D : QSys}
    (g : X → Y → (A ⟶ D)) :
    ACLang.sample X (fun x => ACLang.sample Y (fun y => g x y)) =
      ACLang.sample Y (fun y => ACLang.sample X (fun x => g x y)) := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (ACLang.sample X (fun x => ACLang.sample Y (fun y => g x y))) (Matrix.single i j 1) =
    mm (ACLang.sample Y (fun y => ACLang.sample X (fun x => g x y))) (Matrix.single i j 1)
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum]
  rw [smul_comm, Finset.sum_comm]

theorem eval_draw_eq {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {Q₁ Q₂ D : QSys}
    {α : Type} (k : X → HProg (QIface.empty (C := QSys)) Q₁ Q₂ α) (g : α → (Q₂ ⟶ D)) :
    (HProg.draw X inferInstance inferInstance inferInstance k).eval g =
      ACLang.sample X (fun x => (k x).eval g) := rfl

end

end ACBB84.Proofs
