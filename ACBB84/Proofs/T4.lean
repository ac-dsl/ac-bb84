/-
# T4: privacy amplification, from the leftover hash lemma (`eps_le_of_lhl`)

The two worlds `PA` and `PAU` are flat `HSystem`s on `AC.reg QSys (PA.State n ℓ) ⊗ Qubits n` that differ
only on Alice's first `A.Get`. Using `ACQuantum.QSys.Budget.ofRelease`:
- Eve's `E.Take` and `E.Look` agree in both worlds and commute with both `A.Get` releases (proved directly
  on plain `PA.State` values via `step_written_ext`).
- After the ideal `A.Get` release, `key` is `some k`, so both releases agree (`rel_after`).
- At `init`, both releases factor through a single CPTP post-processing map after the leftover hash lemma's
  real and ideal c-q states (`core₁`, `core₂`), whose distance is bounded by `LeftoverHash` + `hash_collisions`.
-/
import ACBB84.Toys.T4

open ACLang ACQuantum ACQuantum.QSys CategoryTheory MonoidalCategory
open scoped Kronecker

noncomputable section

namespace ACBB84.T4

variable (n ℓ : ℕ)

/-- The worlds' interface, state and steps. -/
abbrev Pc := (PA.H n ℓ).iface ⊕ᵢ (PA.E n ℓ).iface
abbrev Sc : QSys := AC.reg QSys (PA.State n ℓ) ⊗ BB84.Qubits n
def step₁ : ∀ i, (Pc n ℓ).In i ⊗ Sc n ℓ ⟶ (Pc n ℓ).Out i ⊗ Sc n ℓ := (QIface.unsum (PA.res n ℓ)).step
def step₂ : ∀ i, (Pc n ℓ).In i ⊗ Sc n ℓ ⟶ (Pc n ℓ).Out i ⊗ Sc n ℓ := (QIface.unsum (PAU.res n ℓ)).step
abbrev get : (Pc n ℓ).Port := Sum.inl PA.A.Tag.Get
abbrev take : (Pc n ℓ).Port := Sum.inr PA.E.Tag.Take
abbrev look : (Pc n ℓ).Port := Sum.inr PA.E.Tag.Look

private theorem tensorHom_comp_whiskerLeft {A B C D E : QSys} (f : A ⟶ B) (g : C ⟶ D) (h : D ⟶ E) :
    (f ⊗ₘ g) ≫ (B ◁ h) = f ⊗ₘ (g ≫ h) := by
  rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

private theorem comp_sample_hom {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A B D : QSys}
    (f : A ⟶ B) (g : X → (B ⟶ D)) :
    f ≫ ACLang.sample X g = ACLang.sample X (fun x => f ≫ g x) := by
  apply CPTPMap.ext
  refine mm_ext fun i j => ?_
  change mm (f ≫ ACLang.sample X g) (Matrix.single i j 1) =
    mm (ACLang.sample X fun x => f ≫ g x) (Matrix.single i j 1)
  rw [mm_comp, LinearMap.comp_apply, mm_sample, mm_sample, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]
  congr 1

private theorem trace_eq_single {α : Type} {inst : Fintype α} (a : α) (ha : ∀ x : α, x = a)
    (M : Matrix α α ℂ) : @Matrix.trace α ℂ inst _ M = M a a := by
  change ∑ i ∈ @Finset.univ α inst, M.diag i = M a a
  rw [Finset.sum_eq_single a (fun x _ hx => (hx (ha x)).elim) (fun h => absurd (@Finset.mem_univ α inst a) h)]
  rfl

/-- `AC.reg QSys Unit` is isomorphic to `𝟙_ QSys` via discard and `point ()`. -/
private def regUnitIso : AC.reg QSys Unit ≅ 𝟙_ QSys where
  hom := AC.Affine.discard (AC.reg QSys Unit)
  inv := AC.Register.point (C := QSys) ()
  hom_inv_id := by
    apply CPTPMap.ext
    refine mm_ext fun i j => ?_
    cases i; cases j
    change mm (AC.Affine.discard (AC.reg QSys Unit) ≫ AC.Register.point (C := QSys) ()) (Matrix.single () () 1) =
      mm (𝟙 (AC.reg QSys Unit)) (Matrix.single () () 1)
    rw [mm_id, mm_comp, LinearMap.comp_apply]
    ext a b; cases a; cases b
    simp only [MatrixMap.id, LinearMap.id_apply, Matrix.single_apply, and_self, ite_true]
    have htr : (mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ))) PUnit.unit PUnit.unit = 1 := by
      have h := (AC.Affine.discard (AC.reg QSys Unit) : CPTPMap (AC.reg QSys Unit) (𝟙_ QSys) ℂ).TP
        (Matrix.single () () 1)
      have h' : (mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ))).trace =
          (Matrix.single () () (1 : ℂ) : Matrix (AC.reg QSys Unit) (AC.reg QSys Unit) ℂ).trace := h
      rw [trace_eq_single (PUnit.unit : (𝟙_ QSys : QSys).carrier) (fun x => by cases x; rfl),
        trace_eq_single (() : (AC.reg QSys Unit).carrier) (fun x => by cases x; rfl)] at h'
      simpa [Matrix.single_apply] using h'
    have hpt : (mm (AC.Register.point (C := QSys) ()) (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))) () () = 1 := by
      have h := (AC.Register.point (C := QSys) () : CPTPMap (𝟙_ QSys) (AC.reg QSys Unit) ℂ).TP
        (Matrix.single PUnit.unit PUnit.unit 1)
      have h' : (mm (AC.Register.point (C := QSys) ()) (Matrix.single PUnit.unit PUnit.unit (1 : ℂ))).trace =
          (Matrix.single PUnit.unit PUnit.unit (1 : ℂ) : Matrix (𝟙_ QSys) (𝟙_ QSys) ℂ).trace := h
      rw [trace_eq_single (() : (AC.reg QSys Unit).carrier) (fun x => by cases x; rfl),
        trace_eq_single (PUnit.unit : (𝟙_ QSys : QSys).carrier) (fun x => by cases x; rfl)] at h'
      simpa [Matrix.single_apply] using h'
    have hmat : mm (AC.Affine.discard (AC.reg QSys Unit)) (Matrix.single () () (1 : ℂ)) =
        Matrix.single PUnit.unit PUnit.unit (1 : ℂ) := by
      ext ⟨⟩ ⟨⟩; simpa using htr
    rw [hmat, hpt]
  inv_hom_id := (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm

/-- Alice's `Get` release in `PA` and `PAU`: prepare `()` and run `A.Get`. -/
def rel₁ : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ := writeP () (Sc n ℓ) ≫ step₁ n ℓ (get n ℓ)
def rel₂ : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ := writeP () (Sc n ℓ) ≫ step₂ n ℓ (get n ℓ)

private theorem step_eq_rel {Out : QSys} (st : AC.reg QSys Unit ⊗ Sc n ℓ ⟶ Out ⊗ Sc n ℓ) :
    st = (regUnitIso.hom ▷ Sc n ℓ) ≫ (λ_ (Sc n ℓ)).hom ≫ writeP () (Sc n ℓ) ≫ st := by
  unfold writeP
  rw [← Category.assoc ((λ_ (Sc n ℓ)).hom), Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
  change st = (regUnitIso.hom ≫ regUnitIso.inv) ▷ Sc n ℓ ≫ st
  rw [regUnitIso.hom_inv_id, id_whiskerRight, Category.id_comp]

private theorem writeP_writeP_unit (s : PA.State n ℓ) :
    writeP s (BB84.Qubits n) ≫ writeP () (Sc n ℓ) =
      (λ_ (BB84.Qubits n)).inv ≫ (writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) := by
  simp only [writeP, writeQ_none, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]

/-! ## Step evaluation on written `PA.State` -/

private theorem rel₁_written (s : PA.State n ℓ) :
    writeP s (BB84.Qubits n) ≫ rel₁ n ℓ =
      match s.key with
      | none =>
          (λ_ (BB84.Qubits n)).inv ≫
            (writeQ (hash s.s s.x) none ⊗ₘ
              writeP { s with x := fun _ => false, key := some (hash s.s s.x) } (BB84.Qubits n))
      | some k =>
          (λ_ (BB84.Qubits n)).inv ≫ (writeQ k none ⊗ₘ writeP s (BB84.Qubits n)) := by
  rw [rel₁, ← Category.assoc, writeP_writeP_unit, Category.assoc]
  have h := (PA.hsys n ℓ).step_written (Sum.inl PA.A.Tag.Get) () s
  rcases s with ⟨x, seed, taken, key⟩
  change (λ_ (BB84.Qubits n)).inv ≫
    ((writeQ () none ⊗ₘ writeP ⟨x, seed, taken, key⟩ (BB84.Qubits n)) ≫ (PA.hsys n ℓ).stepM (.inl .Get)) = _
  rw [h]
  dsimp only [PA.hsys]
  rw [PA.handle_A_Get.eq_def]
  cases key <;> simp [HProg.eval_map, HProg.eval_pure]

private theorem rel₂_written (s : PA.State n ℓ) :
    writeP s (BB84.Qubits n) ≫ rel₂ n ℓ =
      match s.key with
      | none =>
          ACLang.sample (BB84.Bits ℓ) fun k =>
            (λ_ (BB84.Qubits n)).inv ≫
              (writeQ k none ⊗ₘ writeP { s with x := fun _ => false, key := some k } (BB84.Qubits n))
      | some k =>
          (λ_ (BB84.Qubits n)).inv ≫ (writeQ k none ⊗ₘ writeP s (BB84.Qubits n)) := by
  rw [rel₂, ← Category.assoc, writeP_writeP_unit, Category.assoc]
  have h := (PAU.hsys n ℓ).step_written (Sum.inl PA.A.Tag.Get) () s
  rcases s with ⟨x, seed, taken, key⟩
  change (λ_ (BB84.Qubits n)).inv ≫
    ((writeQ () none ⊗ₘ writeP ⟨x, seed, taken, key⟩ (BB84.Qubits n)) ≫ (PAU.hsys n ℓ).stepM (.inl .Get)) = _
  rw [h]
  dsimp only [PAU.hsys]
  rw [PAU.handle_A_Get.eq_def]
  cases key
  · simp [HProg.eval_map, HProg.eval_draw, HProg.eval_pure, comp_sample_hom]
  · simp [HProg.eval_map, HProg.eval_pure]

private theorem step_take_written (s : PA.State n ℓ) :
    (writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ step₁ n ℓ (take n ℓ) =
      if s.taken then
        (λ_ (BB84.Qubits n)).hom ≫ (λ_ (BB84.Qubits n)).inv ≫ (BB84.vacuum n ▷ BB84.Qubits n) ≫
          (writeQ () (some (BB84.Qubits n)) ⊗ₘ writeP s (BB84.Qubits n))
      else
        (λ_ (BB84.Qubits n)).hom ≫ (λ_ (BB84.Qubits n)).inv ≫ (BB84.vacuum n ▷ BB84.Qubits n) ≫
          (β_ (BB84.Qubits n) (BB84.Qubits n)).hom ≫
          (writeQ () (some (BB84.Qubits n)) ⊗ₘ writeP { s with taken := true } (BB84.Qubits n)) := by
  have h := (PA.hsys n ℓ).step_written (Sum.inr PA.E.Tag.Take) () s
  rcases s with ⟨x, seed, taken, key⟩
  change (writeQ () none ⊗ₘ writeP ⟨x, seed, taken, key⟩ (BB84.Qubits n)) ≫ (PA.hsys n ℓ).stepM (.inr .Take) = _
  rw [h]
  dsimp only [PA.hsys]
  rw [PA.handle_E_Take]
  cases taken <;> simp [HProg.eval_map, HProg.eval_pure, Category.assoc]

private theorem step_look_written (s : PA.State n ℓ) :
    (writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ step₁ n ℓ (look n ℓ) =
      (λ_ (BB84.Qubits n)).hom ≫ (λ_ (BB84.Qubits n)).inv ≫
        (writeQ s.s none ⊗ₘ writeP s (BB84.Qubits n)) := by
  have h := (PA.hsys n ℓ).step_written (Sum.inr PA.E.Tag.Look) () s
  rcases s with ⟨x, seed, taken, key⟩
  change (writeQ () none ⊗ₘ writeP ⟨x, seed, taken, key⟩ (BB84.Qubits n)) ≫ (PA.hsys n ℓ).stepM (.inr .Look) = _
  rw [h]
  dsimp only [PA.hsys]
  rw [PA.handle_E_Look]
  simp [HProg.eval_map, HProg.eval_pure]

/-- `PA` and `PAU` share the same initial state and Eve steps. -/
theorem init_eq' : (PA.res n ℓ).init = (PAU.res n ℓ).init := by
  show (PA.init n ℓ).eval _ = (PAU.init n ℓ).eval _
  rw [PA.init, PAU.init]

theorem step_take_eq : step₁ n ℓ (take n ℓ) = step₂ n ℓ (take n ℓ) := by
  refine step_written_ext (C := QSys) none (BB84.Qubits n) _ _ _
    ((PA.hsys n ℓ).pin_in_step (.inr .Take)) ((PAU.hsys n ℓ).pin_in_step (.inr .Take))
    ((PA.hsys n ℓ).pin_step (.inr .Take)) ((PAU.hsys n ℓ).pin_step (.inr .Take))
    fun ⟨⟩ s => ?_
  change (writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ (PA.hsys n ℓ).stepM (.inr .Take) =
    (writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ (PAU.hsys n ℓ).stepM (.inr .Take)
  rw [(PA.hsys n ℓ).step_written (.inr .Take) () s, (PAU.hsys n ℓ).step_written (.inr .Take) () s]
  dsimp only [PA.hsys, PAU.hsys]
  rw [PA.handle_E_Take, PAU.handle_E_Take]

theorem step_look_eq : step₁ n ℓ (look n ℓ) = step₂ n ℓ (look n ℓ) := by
  refine step_written_ext (C := QSys) none (BB84.Qubits n) _ _ _
    ((PA.hsys n ℓ).pin_in_step (.inr .Look)) ((PAU.hsys n ℓ).pin_in_step (.inr .Look))
    ((PA.hsys n ℓ).pin_step (.inr .Look)) ((PAU.hsys n ℓ).pin_step (.inr .Look))
    fun ⟨⟩ s => ?_
  change (writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ (PA.hsys n ℓ).stepM (.inr .Look) =
    (writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ (PAU.hsys n ℓ).stepM (.inr .Look)
  rw [(PA.hsys n ℓ).step_written (.inr .Look) () s, (PAU.hsys n ℓ).step_written (.inr .Look) () s]
  dsimp only [PA.hsys, PAU.hsys]
  rw [PA.handle_E_Look, PAU.handle_E_Look]

/-! ## Commutation of Eve's steps with Alice's `Get` release, and idempotence after `Get` -/

private theorem comm_rel_helper {Out : QSys} (q : Option QSys) {X : Type} [CanHold QSys X]
    (F : packQ (C := QSys) X q ⊗ Sc n ℓ ⟶ Out ⊗ Sc n ℓ)
    (hpinIn : (pinQ (C := QSys) X q ▷ Sc n ℓ) ≫ F = F)
    (hpinS : (packQ (C := QSys) X q ◁ pinReg (PA.State n ℓ) (BB84.Qubits n)) ≫ F = F)
    (r : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ)
    (hpinR : pinReg (PA.State n ℓ) (BB84.Qubits n) ≫ r = r)
    (h : ∀ x s,
      (writeQ x q ⊗ₘ writeP s (BB84.Qubits n)) ≫ F ≫ (Out ◁ r) =
      (writeQ x q ⊗ₘ writeP s (BB84.Qubits n)) ≫ (packQ (C := QSys) X q ◁ r) ≫
        (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ F) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom) :
    F ≫ (Out ◁ r) =
      (packQ (C := QSys) X q ◁ r) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ F) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom := by
  refine step_written_ext (C := QSys) q (BB84.Qubits n) _ _ _ ?_ ?_ ?_ ?_ h
  · rw [← Category.assoc, hpinIn]
  · rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hpinIn]
  · rw [← Category.assoc, hpinS]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, hpinR]

private theorem pin_rel₁ : pinReg (PA.State n ℓ) (BB84.Qubits n) ≫ rel₁ n ℓ = rel₁ n ℓ := by
  rw [rel₁, ← Category.assoc]
  have h1 : pinReg (PA.State n ℓ) (BB84.Qubits n) ≫ writeP () (Sc n ℓ) =
      writeP () (Sc n ℓ) ≫ (AC.reg QSys Unit ◁ pinReg (PA.State n ℓ) (BB84.Qubits n)) := by
    unfold writeP; rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc]
  rw [h1, Category.assoc]
  exact congrArg (writeP () (Sc n ℓ) ≫ ·) ((PA.hsys n ℓ).pin_step (.inl .Get))

private theorem pin_rel₂ : pinReg (PA.State n ℓ) (BB84.Qubits n) ≫ rel₂ n ℓ = rel₂ n ℓ := by
  rw [rel₂, ← Category.assoc]
  have h1 : pinReg (PA.State n ℓ) (BB84.Qubits n) ≫ writeP () (Sc n ℓ) =
      writeP () (Sc n ℓ) ≫ (AC.reg QSys Unit ◁ pinReg (PA.State n ℓ) (BB84.Qubits n)) := by
    unfold writeP; rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc]
  rw [h1, Category.assoc]
  exact congrArg (writeP () (Sc n ℓ) ≫ ·) ((PAU.hsys n ℓ).pin_step (.inl .Get))

/-- Braiding a classical output `b : 𝟙 ⟶ B` prepared beside `w : Q₁ ⟶ C₁` across any morphism `f : A ⊗ C₁ ⟶ D ⊗ C₂`. -/
private theorem comm_braid {A B Q₁ C₁ D C₂ : QSys} (a : 𝟙_ QSys ⟶ A) (b : 𝟙_ QSys ⟶ B)
    (w : Q₁ ⟶ C₁) (f : A ⊗ C₁ ⟶ D ⊗ C₂) :
    (a ⊗ₘ ((λ_ Q₁).inv ≫ (b ⊗ₘ w))) ≫ (α_ A B C₁).inv ≫ ((β_ A B).hom ▷ C₁) ≫ (α_ B A C₁).hom ≫
      (B ◁ f) ≫ (α_ B D C₂).inv ≫ ((β_ D B).inv ▷ C₂) ≫ (α_ D B C₂).hom =
      ((a ⊗ₘ w) ≫ f) ≫ (D ◁ ((λ_ C₂).inv ≫ (b ▷ C₂))) := by
  have hb1 : (β_ (𝟙_ QSys) (𝟙_ QSys)).hom = 𝟙 (𝟙_ QSys ⊗ 𝟙_ QSys) := by
    rw [braiding_tensorUnit_left]; monoidal
  have hfront : (a ⊗ₘ ((λ_ Q₁).inv ≫ (b ⊗ₘ w))) ≫ (α_ A B C₁).inv ≫ ((β_ A B).hom ▷ C₁) ≫ (α_ B A C₁).hom =
      (λ_ (𝟙_ QSys ⊗ Q₁)).inv ≫ (b ▷ (𝟙_ QSys ⊗ Q₁)) ≫ (B ◁ (a ⊗ₘ w)) := by
    have hsplit : a ⊗ₘ ((λ_ Q₁).inv ≫ (b ⊗ₘ w)) =
        (𝟙_ QSys ◁ (λ_ Q₁).inv) ≫ (𝟙_ QSys ◁ (𝟙_ QSys ◁ w)) ≫ (a ⊗ₘ (b ⊗ₘ 𝟙 C₁)) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hnat : (a ⊗ₘ (b ⊗ₘ 𝟙 C₁)) ≫ (α_ A B C₁).inv ≫ ((β_ A B).hom ▷ C₁) ≫ (α_ B A C₁).hom =
        (α_ (𝟙_ QSys) (𝟙_ QSys) C₁).inv ≫ ((β_ (𝟙_ QSys) (𝟙_ QSys)).hom ▷ C₁) ≫
        (α_ (𝟙_ QSys) (𝟙_ QSys) C₁).hom ≫ (b ▷ (𝟙_ QSys ⊗ C₁)) ≫ (B ◁ (a ▷ C₁)) := by
      rw [associator_inv_naturality_assoc]
      have hbb : ((a ⊗ₘ b) ⊗ₘ 𝟙 C₁) ≫ ((β_ A B).hom ▷ C₁) =
          ((β_ (𝟙_ QSys) (𝟙_ QSys)).hom ▷ C₁) ≫ ((b ⊗ₘ a) ⊗ₘ 𝟙 C₁) := by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
          BraidedCategory.braiding_naturality]
      rw [reassoc_of% hbb, associator_naturality]
      simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [hsplit, Category.assoc, Category.assoc, hnat, hb1, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
    have hu : (𝟙_ QSys ◁ (λ_ Q₁).inv) ≫ (𝟙_ QSys ◁ (𝟙_ QSys ◁ w)) =
        (λ_ (𝟙_ QSys ⊗ Q₁)).inv ≫ (𝟙_ QSys ◁ (𝟙_ QSys ◁ w)) := by
      congr 1; monoidal
    rw [← Category.assoc (𝟙_ QSys ◁ (λ_ Q₁).inv), hu, Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, ← tensorHom_def']
  have hout : (λ_ (𝟙_ QSys ⊗ Q₁)).inv ≫ (b ▷ (𝟙_ QSys ⊗ Q₁)) ≫ (B ◁ ((a ⊗ₘ w) ≫ f)) ≫
      (α_ B D C₂).inv ≫ ((β_ D B).inv ▷ C₂) ≫ (α_ D B C₂).hom =
      ((a ⊗ₘ w) ≫ f) ≫ (D ◁ ((λ_ C₂).inv ≫ (b ▷ C₂))) := by
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    congr 1
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight_assoc,
      associator_naturality_middle]
    have : (λ_ (D ⊗ C₂)).inv ≫ (α_ (𝟙_ QSys) D C₂).inv ≫ ((β_ D (𝟙_ QSys)).inv ▷ C₂) ≫
        (α_ D (𝟙_ QSys) C₂).hom = D ◁ (λ_ C₂).inv := by
      simp only [braiding_inv_tensorUnit_right]
      monoidal
    rw [reassoc_of% this, ← MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% hfront, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact hout

/-- Helper: when `s` and `s'` agree on `taken`, `step₁ take` commutes with preparing `k` and updating state `s ↦ s'`. -/
private theorem take_comm_update (s s' : PA.State n ℓ) (k : BB84.Bits ℓ) (ht : s'.taken = s.taken) :
    (writeQ () none ⊗ₘ ((λ_ (BB84.Qubits n)).inv ≫ (writeQ k none ⊗ₘ writeP s' (BB84.Qubits n)))) ≫
        (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ (take n ℓ)) ≫
        (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom =
      (if s.taken then
        (λ_ (BB84.Qubits n)).hom ≫ (λ_ (BB84.Qubits n)).inv ≫ (BB84.vacuum n ▷ BB84.Qubits n) ≫
          (writeQ () (some (BB84.Qubits n)) ⊗ₘ ((λ_ (BB84.Qubits n)).inv ≫
            (writeQ k none ⊗ₘ writeP s' (BB84.Qubits n))))
      else
        (λ_ (BB84.Qubits n)).hom ≫ (λ_ (BB84.Qubits n)).inv ≫ (BB84.vacuum n ▷ BB84.Qubits n) ≫
          (β_ (BB84.Qubits n) (BB84.Qubits n)).hom ≫
          (writeQ () (some (BB84.Qubits n)) ⊗ₘ ((λ_ (BB84.Qubits n)).inv ≫
            (writeQ k none ⊗ₘ writeP { s' with taken := true } (BB84.Qubits n))))) := by
  have hw : ∀ t : PA.State n ℓ,
      writeP t (BB84.Qubits n) ≫ (λ_ (Sc n ℓ)).inv ≫ (writeQ k none ▷ Sc n ℓ) =
        (λ_ (BB84.Qubits n)).inv ≫ (writeQ k none ⊗ₘ writeP t (BB84.Qubits n)) := fun t => by
    simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
  rw [comm_braid (writeQ () none) (writeQ k none) (writeP s' (BB84.Qubits n)) (step₁ n ℓ (take n ℓ)),
    step_take_written, ht]
  cases s.taken <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Category.assoc] <;>
    rw [tensorHom_comp_whiskerLeft, hw]

theorem take_comm_rel₁ :
    step₁ n ℓ (take n ℓ) ≫ ((Pc n ℓ).Out (take n ℓ) ◁ rel₁ n ℓ) =
      ((Pc n ℓ).In (take n ℓ) ◁ rel₁ n ℓ) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ (take n ℓ)) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom := by
  refine comm_rel_helper n ℓ none (X := Unit) (step₁ n ℓ (take n ℓ)) ((PA.hsys n ℓ).pin_in_step (.inr .Take))
    ((PA.hsys n ℓ).pin_step (.inr .Take)) _ (pin_rel₁ n ℓ) fun ⟨⟩ s => ?_
  rw [← Category.assoc, step_take_written]
  conv_rhs => rw [← Category.assoc, tensorHom_comp_whiskerLeft, rel₁_written]
  cases hk : s.key
  · rw [take_comm_update n ℓ s { s with x := fun _ => false, key := some (hash s.s s.x) } (hash s.s s.x) rfl]
    cases ht : s.taken <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Category.assoc] <;>
      · rw [tensorHom_comp_whiskerLeft, rel₁_written]
        try simp [hk, ht]
  · rename_i k
    rw [take_comm_update n ℓ s s k rfl]
    cases ht : s.taken <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Category.assoc] <;>
      · rw [tensorHom_comp_whiskerLeft, rel₁_written]
        try simp [hk]

theorem take_comm_rel₂ :
    step₁ n ℓ (take n ℓ) ≫ ((Pc n ℓ).Out (take n ℓ) ◁ rel₂ n ℓ) =
      ((Pc n ℓ).In (take n ℓ) ◁ rel₂ n ℓ) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ (take n ℓ)) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom := by
  refine comm_rel_helper n ℓ none (X := Unit) (step₁ n ℓ (take n ℓ)) ((PA.hsys n ℓ).pin_in_step (.inr .Take))
    ((PA.hsys n ℓ).pin_step (.inr .Take)) _ (pin_rel₂ n ℓ) fun ⟨⟩ s => ?_
  rw [← Category.assoc, step_take_written]
  conv_rhs => rw [← Category.assoc, tensorHom_comp_whiskerLeft, rel₂_written]
  cases hk : s.key
  · have hsm : ∀ (Q₁ : QSys) (a : 𝟙_ QSys ⟶ Q₁) {B D : QSys} (g : BB84.Bits ℓ → (B ⟶ D)),
        a ⊗ₘ ACLang.sample (BB84.Bits ℓ) g = ACLang.sample (BB84.Bits ℓ) fun k => a ⊗ₘ g k := by
      intro Q₁ a B D g
      rw [tensorHom_def', whiskerLeft_sample_hom, sample_comp_hom]
      congr 1; funext k; rw [tensorHom_def']
    rw [hsm, sample_comp_hom]
    cases ht : s.taken <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Category.assoc] <;>
      · rw [tensorHom_comp_whiskerLeft, rel₂_written]
        simp only [hk, tensorHom_def', whiskerLeft_sample_hom, sample_comp_hom, comp_sample_hom]
        refine congrArg (ACLang.sample (BB84.Bits ℓ)) (funext fun k => ?_)
        have := take_comm_update n ℓ s { s with x := fun _ => false, key := some k } k rfl
        simp only [ht, ite_true, ite_false, Bool.false_eq_true] at this
        simpa only [tensorHom_def', Category.assoc, ht] using this.symm
  · rename_i k
    rw [take_comm_update n ℓ s s k rfl]
    cases ht : s.taken <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Category.assoc] <;>
      · rw [tensorHom_comp_whiskerLeft, rel₂_written]
        simp [hk]

private theorem look_comm_update (s s' : PA.State n ℓ) (k : BB84.Bits ℓ) (hs : s'.s = s.s) :
    (writeQ () none ⊗ₘ ((λ_ (BB84.Qubits n)).inv ≫ (writeQ k none ⊗ₘ writeP s' (BB84.Qubits n)))) ≫
        (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ (look n ℓ)) ≫
        (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom =
      (λ_ (BB84.Qubits n)).hom ≫ (λ_ (BB84.Qubits n)).inv ≫
        (writeQ s.s none ⊗ₘ ((λ_ (BB84.Qubits n)).inv ≫
          (writeQ k none ⊗ₘ writeP s' (BB84.Qubits n)))) := by
  have hw : writeP s' (BB84.Qubits n) ≫ (λ_ (Sc n ℓ)).inv ≫ (writeQ k none ▷ Sc n ℓ) =
      (λ_ (BB84.Qubits n)).inv ≫ (writeQ k none ⊗ₘ writeP s' (BB84.Qubits n)) := by
    simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
  rw [comm_braid (writeQ () none) (writeQ k none) (writeP s' (BB84.Qubits n)) (step₁ n ℓ (look n ℓ)),
    step_look_written, hs, Category.assoc, Category.assoc, tensorHom_comp_whiskerLeft, hw]

theorem look_comm_rel₁ :
    step₁ n ℓ (look n ℓ) ≫ ((Pc n ℓ).Out (look n ℓ) ◁ rel₁ n ℓ) =
      ((Pc n ℓ).In (look n ℓ) ◁ rel₁ n ℓ) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ (look n ℓ)) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom := by
  refine comm_rel_helper n ℓ none (X := Unit) (step₁ n ℓ (look n ℓ)) ((PA.hsys n ℓ).pin_in_step (.inr .Look))
    ((PA.hsys n ℓ).pin_step (.inr .Look)) _ (pin_rel₁ n ℓ) fun ⟨⟩ s => ?_
  rw [← Category.assoc, step_look_written]
  conv_rhs => rw [← Category.assoc, tensorHom_comp_whiskerLeft, rel₁_written]
  cases hk : s.key
  · simp only [Category.assoc]
    rw [look_comm_update n ℓ s { s with x := fun _ => false, key := some (hash s.s s.x) } (hash s.s s.x) rfl]
    rw [tensorHom_comp_whiskerLeft, rel₁_written]
    simp [hk]
  · rename_i k
    simp only [Category.assoc]
    rw [look_comm_update n ℓ s s k rfl]
    rw [tensorHom_comp_whiskerLeft, rel₁_written]
    simp [hk]

theorem look_comm_rel₂ :
    step₁ n ℓ (look n ℓ) ≫ ((Pc n ℓ).Out (look n ℓ) ◁ rel₂ n ℓ) =
      ((Pc n ℓ).In (look n ℓ) ◁ rel₂ n ℓ) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ (look n ℓ)) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom := by
  refine comm_rel_helper n ℓ none (X := Unit) (step₁ n ℓ (look n ℓ)) ((PA.hsys n ℓ).pin_in_step (.inr .Look))
    ((PA.hsys n ℓ).pin_step (.inr .Look)) _ (pin_rel₂ n ℓ) fun ⟨⟩ s => ?_
  rw [← Category.assoc, step_look_written]
  conv_rhs => rw [← Category.assoc, tensorHom_comp_whiskerLeft, rel₂_written]
  cases hk : s.key
  · simp only [Category.assoc]
    have hsm : ∀ (Q₁ : QSys) (a : 𝟙_ QSys ⟶ Q₁) {B D : QSys} (g : BB84.Bits ℓ → (B ⟶ D)),
        a ⊗ₘ ACLang.sample (BB84.Bits ℓ) g = ACLang.sample (BB84.Bits ℓ) fun k => a ⊗ₘ g k := by
      intro Q₁ a B D g
      rw [tensorHom_def', whiskerLeft_sample_hom, sample_comp_hom]
      congr 1; funext k; rw [tensorHom_def']
    rw [hsm, sample_comp_hom]
    rw [tensorHom_comp_whiskerLeft, rel₂_written]
    simp only [hk, tensorHom_def', whiskerLeft_sample_hom, sample_comp_hom, comp_sample_hom]
    refine congrArg (ACLang.sample (BB84.Bits ℓ)) (funext fun k => ?_)
    simpa only [tensorHom_def', Category.assoc] using
      (look_comm_update n ℓ s { s with x := fun _ => false, key := some k } k rfl).symm
  · rename_i k
    simp only [Category.assoc]
    rw [look_comm_update n ℓ s s k rfl]
    rw [tensorHom_comp_whiskerLeft, rel₂_written]
    simp [hk]

/-- **After the ideal `Get`, both releases agree**: `key` is `some k`, so both just return `k`. -/
theorem rel_after :
    step₂ n ℓ (get n ℓ) ≫ ((Pc n ℓ).Out (get n ℓ) ◁ rel₁ n ℓ) =
      step₂ n ℓ (get n ℓ) ≫ ((Pc n ℓ).Out (get n ℓ) ◁ rel₂ n ℓ) := by
  refine step_written_ext (C := QSys) none (BB84.Qubits n) _ _ _
    (by rw [← Category.assoc]; exact congrArg (· ≫ _) ((PAU.hsys n ℓ).pin_in_step (.inl .Get)))
    (by rw [← Category.assoc]; exact congrArg (· ≫ _) ((PAU.hsys n ℓ).pin_in_step (.inl .Get)))
    (by rw [← Category.assoc]; exact congrArg (· ≫ _) ((PAU.hsys n ℓ).pin_step (.inl .Get)))
    (by rw [← Category.assoc]; exact congrArg (· ≫ _) ((PAU.hsys n ℓ).pin_step (.inl .Get)))
    fun ⟨⟩ s => ?_
  rw [← Category.assoc, ← Category.assoc]
  have hs := (PAU.hsys n ℓ).step_written (Sum.inl PA.A.Tag.Get) () s
  change ((writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ (PAU.hsys n ℓ).stepM (.inl .Get)) ≫ _ =
    ((writeQ () none ⊗ₘ writeP s (BB84.Qubits n)) ≫ (PAU.hsys n ℓ).stepM (.inl .Get)) ≫ _
  rw [hs]
  dsimp only [PAU.hsys]
  rw [PAU.handle_A_Get.eq_def]
  rcases s with ⟨x, seed, taken, key⟩
  cases key
  · simp only [HProg.eval_map, HProg.eval_draw, HProg.eval_pure, Category.assoc, sample_comp_hom]
    refine congrArg (_ ≫ ·) (congrArg (ACLang.sample (BB84.Bits ℓ)) (funext fun k => ?_))
    refine congrArg ((λ_ (BB84.Qubits n)).inv ≫ ·) ?_
    rw [tensorHom_comp_whiskerLeft, tensorHom_comp_whiskerLeft, rel₁_written, rel₂_written]
  · simp only [HProg.eval_map, HProg.eval_pure, Category.assoc]
    refine congrArg ((λ_ (BB84.Qubits n)).hom ≫ ·) (congrArg ((λ_ (BB84.Qubits n)).inv ≫ ·) ?_)
    rw [tensorHom_comp_whiskerLeft, tensorHom_comp_whiskerLeft, rel₁_written, rel₂_written]

/-! ## Budget (`Budget.ofRelease`) -/

private theorem whisker_comm {W X X' S T : QSys} (F : X ⊗ S ⟶ X' ⊗ S) (F' : X ⊗ T ⟶ X' ⊗ T) (r : S ⟶ T)
    (h : F ≫ (X' ◁ r) = (X ◁ r) ≫ F') :
    ((α_ W X S).hom ≫ (W ◁ F) ≫ (α_ W X' S).inv) ≫ ((W ⊗ X') ◁ r) =
      ((W ⊗ X) ◁ r) ≫ ((α_ W X T).hom ≫ (W ◁ F') ≫ (α_ W X' T).inv) := by
  simp only [Category.assoc, ← associator_inv_naturality_right]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_right_assoc]

private theorem spend_eve (i : (Pc n ℓ).Port) (hi : step₁ n ℓ i = step₂ n ℓ i)
    (h₁ : step₁ n ℓ i ≫ ((Pc n ℓ).Out i ◁ rel₁ n ℓ) =
      ((Pc n ℓ).In i ◁ rel₁ n ℓ) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ i) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom)
    (h₂ : step₁ n ℓ i ≫ ((Pc n ℓ).Out i ◁ rel₂ n ℓ) =
      ((Pc n ℓ).In i ◁ rel₂ n ℓ) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ Sc n ℓ) ≫ (α_ _ _ _).hom ≫
        ((Pc n ℓ).Out (get n ℓ) ◁ step₁ n ℓ i) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).inv ▷ Sc n ℓ) ≫ (α_ _ _ _).hom)
    (W : QSys) (σ : Matrix ((W ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ((W ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ℂ)
    (hσ : σ.IsHermitian) :
    (stepMM (step₁ n ℓ) i W σ - stepMM (step₂ n ℓ) i W σ).traceNorm +
        releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) i W σ) ≤
      releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ σ := by
  rw [stepMM, stepMM, ← hi, sub_self, Matrix.traceNorm_zero, zero_add]
  exact releaseGap_comm_le _ _ _ _ (whisker_comm _ _ _ h₁) (whisker_comm _ _ _ h₂) hσ

private theorem spend_get (W : QSys)
    (σ : Matrix ((W ⊗ (Pc n ℓ).In (get n ℓ)) ⊗ Sc n ℓ : QSys) ((W ⊗ (Pc n ℓ).In (get n ℓ)) ⊗ Sc n ℓ : QSys) ℂ)
    (hσ : σ.IsHermitian) :
    (stepMM (step₁ n ℓ) (get n ℓ) W σ - stepMM (step₂ n ℓ) (get n ℓ) W σ).traceNorm +
        releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) (get n ℓ) W σ) ≤
      releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ σ := by
  have h0 : releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) (get n ℓ) W σ) = 0 := by
    have e : ∀ r : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ,
        mm ((W ⊗ (Pc n ℓ).Out (get n ℓ)) ◁ r) (stepMM (step₂ n ℓ) (get n ℓ) W σ) =
          mm ((α_ W _ _).hom ≫ (W ◁ (step₂ n ℓ (get n ℓ) ≫ ((Pc n ℓ).Out (get n ℓ) ◁ r))) ≫ (α_ W _ _).inv) σ := by
      intro r
      rw [stepMM, ← LinearMap.comp_apply, ← mm_comp]
      congr 1
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← associator_inv_naturality_right]
    rw [releaseGap, e, e, rel_after, sub_self, Matrix.traceNorm_zero]
  have d : ∀ st : (Pc n ℓ).In (get n ℓ) ⊗ Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ,
      mm ((α_ W _ _).hom ≫ (W ◁ st) ≫ (α_ W _ _).inv) σ =
        mm ((((W ◁ regUnitIso.hom) ≫ (ρ_ W).hom) ▷ ((Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ)) ≫ (α_ W _ _).inv)
          (mm ((W ⊗ (Pc n ℓ).In (get n ℓ)) ◁ (writeP () (Sc n ℓ) ≫ st)) σ) := by
    intro st
    rw [← LinearMap.comp_apply, ← mm_comp]
    apply congrArg (fun g => mm g σ)
    conv_lhs => rw [step_eq_rel n ℓ st]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have h1 : (α_ W (AC.reg QSys Unit) (Sc n ℓ)).hom ≫ (W ◁ (regUnitIso.hom ▷ Sc n ℓ)) ≫
        (W ◁ (λ_ (Sc n ℓ)).hom) =
        (((W ◁ regUnitIso.hom) ≫ (ρ_ W).hom) ▷ Sc n ℓ) := by
      rw [comp_whiskerRight, ← associator_naturality_middle_assoc]; congr 1; monoidal
    rw [reassoc_of% h1, ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
  rw [h0, add_zero, stepMM, stepMM, d, d, ← map_sub]
  unfold releaseGap
  set G : (W ⊗ (Pc n ℓ).In (get n ℓ)) ⊗ ((Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ) ⟶
      (W ⊗ (Pc n ℓ).Out (get n ℓ)) ⊗ Sc n ℓ :=
    (((W ◁ regUnitIso.hom) ≫ (ρ_ W).hom) ▷ ((Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ)) ≫
      (α_ W ((Pc n ℓ).Out (get n ℓ)) (Sc n ℓ)).inv
  have h1 : (W ⊗ (Pc n ℓ).In (get n ℓ)) ◁ (writeP () (Sc n ℓ) ≫ step₁ n ℓ (get n ℓ)) =
      (W ⊗ (Pc n ℓ).In (get n ℓ)) ◁ rel₁ n ℓ := rfl
  have h2 : (W ⊗ (Pc n ℓ).In (get n ℓ)) ◁ (writeP () (Sc n ℓ) ≫ step₂ n ℓ (get n ℓ)) =
      (W ⊗ (Pc n ℓ).In (get n ℓ)) ◁ rel₂ n ℓ := rfl
  rw [h1, h2]
  exact traceNorm_mm_le G ((isHermitian_mm ((W ⊗ (Pc n ℓ).In (get n ℓ)) ◁ rel₁ n ℓ) hσ).sub
    (isHermitian_mm ((W ⊗ (Pc n ℓ).In (get n ℓ)) ◁ rel₂ n ℓ) hσ))

theorem toRes₂ : (PAU n ℓ).toRes = ⟨Sc n ℓ, (PA.res n ℓ).init, step₂ n ℓ⟩ := by
  change QIface.unsum (PAU.res n ℓ) = ⟨Sc n ℓ, (PA.res n ℓ).init, step₂ n ℓ⟩
  unfold QIface.unsum step₂
  have hi : (PAU.res n ℓ).init = (PA.res n ℓ).init := (init_eq' n ℓ).symm
  exact congrArg (fun x => AC.Resource.mk (P := Pc n ℓ) (Sc n ℓ) x _) hi

theorem eps_le (ε : ℝ)
    (hstart : ∀ {A : QSys} (τ : 𝟙_ QSys ⟶ A),
      releaseGap (rel₁ n ℓ) (rel₂ n ℓ) A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m ≤ 2 * ε)
    (D : AC.Converter (Pc n ℓ) AC.Interface.verdict) : eps n ℓ D ≤ ε := by
  unfold eps
  have hstep : ∀ (i : (Pc n ℓ).Port) (W : QSys)
      (σ : Matrix ((W ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ((W ⊗ (Pc n ℓ).In i) ⊗ Sc n ℓ : QSys) ℂ),
      σ.IsHermitian →
      (stepMM (step₁ n ℓ) i W σ - stepMM (step₂ n ℓ) i W σ).traceNorm +
          releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ (stepMM (step₂ n ℓ) i W σ) ≤
        releaseGap (rel₁ n ℓ) (rel₂ n ℓ) _ σ := by
    intro i W σ hσ
    cases i with
    | inl a => cases a; convert spend_get n ℓ W σ hσ
    | inr e =>
      cases e with
      | Take => convert spend_eve n ℓ (take n ℓ) (step_take_eq n ℓ) (take_comm_rel₁ n ℓ) (take_comm_rel₂ n ℓ) W σ hσ
      | Look => convert spend_eve n ℓ (look n ℓ) (step_look_eq n ℓ) (look_comm_rel₁ n ℓ) (look_comm_rel₂ n ℓ) W σ hσ
  exact (Budget.ofRelease (P := Pc n ℓ) (S := Sc n ℓ) (init := (PA.res n ℓ).init)
    (step₁ := step₁ n ℓ) (step₂ := step₂ n ℓ)
    (rel₁ n ℓ) (rel₂ n ℓ) hstart hstep).dist_le (W₁ := PA n ℓ) rfl (toRes₂ n ℓ) D

/-! ## The start: the leftover hash lemma -/

/-- Post-processing from `(k, s, wire)` to `(Out Get) ⊗ Sc`: writes `k` on output and `(0, s, false, some k)` on state. -/
private def postStart :
    AC.reg QSys (BB84.Bits ℓ) ⊗ (AC.reg QSys (Seed n ℓ) ⊗ BB84.Qubits n) ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ :=
  readP _ _ fun k => readP _ _ fun s =>
    (λ_ (BB84.Qubits n)).inv ≫ (writeQ k none ⊗ₘ writeP ⟨fun _ => false, s, false, some k⟩ (BB84.Qubits n))

/-- The leftover hash lemma's real and ideal states. -/
def core₁ : 𝟙_ QSys ⟶ AC.reg QSys (BB84.Bits ℓ) ⊗ (AC.reg QSys (Seed n ℓ) ⊗ BB84.Qubits n) :=
  ACLang.sample (BB84.Bits n) fun x => ACLang.sample (Seed n ℓ) fun s =>
    prepAvg n x ≫ writeP s (BB84.Qubits n) ≫ writeP (hash s x) _

def core₂ : 𝟙_ QSys ⟶ AC.reg QSys (BB84.Bits ℓ) ⊗ (AC.reg QSys (Seed n ℓ) ⊗ BB84.Qubits n) :=
  ACLang.sample (BB84.Bits n) fun x => ACLang.sample (Seed n ℓ) fun s => ACLang.sample (BB84.Bits ℓ) fun k =>
    prepAvg n x ≫ writeP s (BB84.Qubits n) ≫ writeP k _

private theorem start₁ : (PA.res n ℓ).init ≫ rel₁ n ℓ = core₁ n ℓ ≫ postStart n ℓ := by
  show (PA.init n ℓ).eval (fun s => writeP s (BB84.Qubits n)) ≫ rel₁ n ℓ = _
  rw [PA.init, core₁, HProg.eval_comp]
  simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_pure, sample_comp_hom, Category.assoc]
  refine congrArg (ACLang.sample (BB84.Bits n)) (funext fun x =>
    congrArg (ACLang.sample (Seed n ℓ)) (funext fun s => ?_))
  rw [rel₁_written]
  simp only [postStart, writeP_readP]

private theorem start₂ : (PA.res n ℓ).init ≫ rel₂ n ℓ = core₂ n ℓ ≫ postStart n ℓ := by
  show (PA.init n ℓ).eval (fun s => writeP s (BB84.Qubits n)) ≫ rel₂ n ℓ = _
  rw [PA.init, core₂, HProg.eval_comp]
  simp only [HProg.eval_draw, HProg.eval_map, HProg.eval_pure, sample_comp_hom, Category.assoc]
  refine congrArg (ACLang.sample (BB84.Bits n)) (funext fun x =>
    congrArg (ACLang.sample (Seed n ℓ)) (funext fun s => ?_))
  rw [rel₂_written, comp_sample_hom]
  refine congrArg (ACLang.sample (BB84.Bits ℓ)) (funext fun k => ?_)
  simp only [postStart, writeP_readP]

private theorem tensor_after {A B : QSys} (τ : 𝟙_ QSys ⟶ A) (g : 𝟙_ QSys ⟶ B) :
    (λ_ _).inv ≫ (τ ⊗ₘ g) = g ≫ (λ_ B).inv ≫ (τ ▷ B) := by
  rw [tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

theorem gap_start_le {A : QSys} (τ : 𝟙_ QSys ⟶ A) :
    releaseGap (rel₁ n ℓ) (rel₂ n ℓ) A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m ≤
      ((stateOf (core₁ n ℓ)).m - (stateOf (core₂ n ℓ)).m).traceNorm := by
  have e : ∀ (r : Sc n ℓ ⟶ (Pc n ℓ).Out (get n ℓ) ⊗ Sc n ℓ) c, (PA.res n ℓ).init ≫ r = c ≫ postStart n ℓ →
      mm (A ◁ r) (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m =
        mm (postStart n ℓ ≫ (λ_ _).inv ≫ (τ ▷ _)) (stateOf c).m := by
    intro r c h
    rw [← stateOf_m_comp, ← stateOf_m_comp, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, h, tensor_after, Category.assoc]
  rw [releaseGap, e _ _ (start₁ n ℓ), e _ _ (start₂ n ℓ), ← map_sub]
  exact traceNorm_mm_le _ ((stateOf _).M.H.sub (stateOf _).M.H)

/-- Alice's bits beside Eve's qubits: the blocks of the state the leftover hash lemma hashes. -/
def src (x : AC.reg QSys (BB84.Bits n)) : HermitianMat (BB84.Qubits n) ℂ :=
  (Fintype.card (AC.reg QSys (BB84.Bits n)) : ℝ)⁻¹ • (stateOf (prepAvg n x)).M

private theorem mm_writeP {X : Type} [Finite X] [Nonempty X] {Q : QSys} (x : X) (M : Matrix Q Q ℂ) :
    mm (writeP x Q) M =
      @Matrix.single (AC.reg QSys X) (AC.reg QSys X) _ (AC.reg QSys X).decEq (AC.reg QSys X).decEq _ x x (1 : ℂ) ⊗ₖ M := by
  let : DecidableEq (AC.reg QSys X) := (AC.reg QSys X).decEq
  rw [writeP, mm_comp, LinearMap.comp_apply, mm_point_whiskerRight]

private theorem collapse {T : Type} {inst : Fintype T} (a : T) (f : T → ℂ) (i : ∀ c, Decidable (a = c)) :
    ∑ c ∈ @Finset.univ T inst, ((RCLike.ofReal (@ite ℝ (a = c) (i c) 1 0) : ℂ) * f c) = f a := by
  classical
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

private theorem collapse₂ {T U : Type} {iT : Fintype T} {iU : Fintype U} (a : T) (b : U) (g : ℂ)
    (i : ∀ y, Decidable (y = a)) (j : ∀ z, Decidable (z = b)) :
    ∑ y ∈ @Finset.univ T iT, ∑ z ∈ @Finset.univ U iU, @ite _ (y = a) (i y) (@ite _ (z = b) (j z) g 0) 0 = g := by
  classical
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
  rw [Finset.sum_eq_single b (fun z _ hz => by simp [hz]) (by simp)]
  simp

theorem core₁_m : (stateOf (core₁ n ℓ)).m = (cq fun k : AC.reg QSys (BB84.Bits ℓ) => cq fun s : AC.reg QSys (Seed n ℓ) =>
    (Fintype.card (AC.reg QSys (Seed n ℓ)) : ℝ)⁻¹ •
      ∑ x ∈ Finset.univ.filter (fun x : AC.reg QSys (BB84.Bits n) =>
        (hash s x : AC.reg QSys (BB84.Bits ℓ)) = k), src n x).mat := by
  rw [stateOf_m_eq, core₁]
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, mm_comp,
    LinearMap.comp_apply, mm_writeP, ← stateOf_m_eq]
  ext ⟨k, s, d⟩ ⟨k', s', d'⟩
  simp only [cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat, HermitianMat.mat_smul,
    HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply,
    Matrix.smul_apply, src, Finset.sum_filter, Finset.smul_sum]
  by_cases hk : k = k' <;> by_cases hs : s = s'
  · subst hk hs
    have e : ∀ (y : Seed n ℓ) (x : BB84.Bits n) (c : ℂ) (i₁ : Decidable (hash y x = k ∧ hash y x = k))
        (i₂ : Decidable (y = s ∧ y = s)),
        (@ite _ (hash y x = k ∧ hash y x = k) i₁ (1 : ℂ) 0) * ((@ite _ (y = s ∧ y = s) i₂ 1 0) * c) =
          if y = s then (if hash s x = k then c else 0) else 0 := by
      intro y x c _ _; by_cases hy : y = s <;> simp [hy]
    simp only [e, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, collapse]
    have cX : Fintype.card (AC.reg QSys (BB84.Bits n)).carrier = Fintype.card (BB84.Bits n) :=
      Fintype.card_congr (Equiv.refl _)
    have cS : Fintype.card (AC.reg QSys (Seed n ℓ)).carrier = Fintype.card (Seed n ℓ) :=
      Fintype.card_congr (Equiv.refl _)
    refine Finset.sum_congr (by convert rfl) fun x _ => ?_
    by_cases h : hash s x = k
    · simp only [h, ite_true, HermitianMat.mat_smul, Matrix.smul_apply, cX, cS, invCard, Complex.real_smul,
        smul_eq_mul]
      push_cast
      exact mul_left_comm _ _ _
    · simp [h]
  all_goals
    have h0 : ∀ y : Seed n ℓ, ∀ x : BB84.Bits n, ¬ ((hash y x = k ∧ hash y x = k') ∧ (y = s ∧ y = s')) :=
      fun y x h => by first | exact hs (h.2.1.symm.trans h.2.2) | exact hk (h.1.1.symm.trans h.1.2)
    simp only [hk, hs, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    have := h0 y x
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ this
    all_goals simp

theorem core₂_m : (stateOf (core₂ n ℓ)).m = (cq fun _ : AC.reg QSys (BB84.Bits ℓ) => cq fun _ : AC.reg QSys (Seed n ℓ) =>
    ((Fintype.card (AC.reg QSys (BB84.Bits ℓ)) : ℝ) * Fintype.card (AC.reg QSys (Seed n ℓ)))⁻¹ •
      ∑ x : AC.reg QSys (BB84.Bits n), src n x).mat := by
  rw [stateOf_m_eq, core₂]
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, mm_comp,
    LinearMap.comp_apply, mm_writeP, ← stateOf_m_eq]
  ext ⟨k, s, d⟩ ⟨k', s', d'⟩
  simp only [cq, HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.kronecker_mat, HermitianMat.mat_smul,
    HermitianMat.diagonal_mat, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply,
    Matrix.smul_apply, src, Finset.smul_sum]
  by_cases hk : k = k' <;> by_cases hs : s = s'
  · subst hk hs
    have e : ∀ (y : Seed n ℓ) (z : BB84.Bits ℓ) (c : ℂ) (i₁ : Decidable (z = k ∧ z = k))
        (i₂ : Decidable (y = s ∧ y = s)),
        (@ite _ (z = k ∧ z = k) i₁ (1 : ℂ) 0) * ((@ite _ (y = s ∧ y = s) i₂ 1 0) * c) =
          if y = s then (if z = k then c else 0) else 0 := by
      intro y z c _ _; by_cases hy : y = s <;> simp [hy]
    simp only [e, smul_ite, smul_zero, collapse₂, ite_true, collapse]
    have cX : Fintype.card (AC.reg QSys (BB84.Bits n)).carrier = Fintype.card (BB84.Bits n) :=
      Fintype.card_congr (Equiv.refl _)
    have cK : Fintype.card (AC.reg QSys (BB84.Bits ℓ)).carrier = Fintype.card (BB84.Bits ℓ) :=
      Fintype.card_congr (Equiv.refl _)
    have cS : Fintype.card (AC.reg QSys (Seed n ℓ)).carrier = Fintype.card (Seed n ℓ) :=
      Fintype.card_congr (Equiv.refl _)
    refine Finset.sum_congr (by convert rfl) fun x _ => ?_
    simp only [cX, cS, cK, invCard, Complex.real_smul, smul_eq_mul]
    push_cast
    rw [mul_inv]
    change _ = _ * (_ * (stateOf (prepAvg n x)).m d d')
    ring
  all_goals
    have h0 : ∀ y : Seed n ℓ, ∀ z : BB84.Bits ℓ, ¬ ((z = k ∧ z = k') ∧ (y = s ∧ y = s')) :=
      fun y z h => by first | exact hs (h.2.1.symm.trans h.2.2) | exact hk (h.1.1.symm.trans h.1.2)
    simp only [hk, hs, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    have := h0 y z
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ this
    all_goals simp

theorem hash_universal₂ :
    Universal₂ (S := AC.reg QSys (Seed n ℓ)) (X := AC.reg QSys (BB84.Bits n)) (K := AC.reg QSys (BB84.Bits ℓ)) hash := by
  intro x x' hx
  have h := hash_collisions (k := ℓ) hx
  have cK : Fintype.card (AC.reg QSys (BB84.Bits ℓ)) = 2 ^ ℓ := by
    rw [show Fintype.card (AC.reg QSys (BB84.Bits ℓ)) = Fintype.card (BB84.Bits ℓ) from
      Fintype.card_congr (Equiv.refl _)]; simp
  have cS : Fintype.card (AC.reg QSys (Seed n ℓ)) = Fintype.card (Seed n ℓ) := Fintype.card_congr (Equiv.refl _)
  rw [cK, cS, ← h]
  push_cast
  congr 3
  convert rfl

theorem src_subNormalized : SubNormalized (cq (src n)) ∧ (cq (src n)).trace = 1 := by
  have ht : (cq (src n)).trace = 1 := by
    rw [trace_cq]
    simp only [src, HermitianMat.trace_smul, MState.tr, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (AC.reg QSys (BB84.Bits n)) : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨⟨cq_nonneg fun x => ?_, ht.le⟩, ht⟩
  exact smul_nonneg (by positivity) (stateOf (prepAvg n x)).nonneg

theorem traceNorm_tensor_le {K S D : QSys} (P Q : HermitianMat (K × (S × D)) ℂ) {b : ℝ}
    (h : (P.mat - Q.mat).traceNorm ≤ b) : Matrix.traceNorm (n := (K ⊗ (S ⊗ D) : QSys)) (P.mat - Q.mat) ≤ b := h

theorem gap_start (hLHL : LeftoverHash) {ε h : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hh : (h : EReal) ≤ HminSmooth ε (cq (src n))) {A : QSys} (τ : 𝟙_ QSys ⟶ A) :
    releaseGap (rel₁ n ℓ) (rel₂ n ℓ) A (stateOf ((λ_ _).inv ≫ (τ ⊗ₘ (PA.res n ℓ).init))).m ≤
      2 * ((1 / 2 : ℝ) * √(Fintype.card (AC.reg QSys (BB84.Bits ℓ)) * Real.exp (-h)) + 2 * ε) := by
  obtain ⟨hsub, htr⟩ := src_subNormalized n
  have := hLHL (X := AC.reg QSys (BB84.Bits n)) (D := BB84.Qubits n) (K := AC.reg QSys (BB84.Bits ℓ))
    (S := AC.reg QSys (Seed n ℓ)) (src n) hash ε h hsub hε (by rw [htr, Real.sqrt_one]; exact hε1)
    (hash_universal₂ n ℓ) hh
  refine (gap_start_le n ℓ τ).trans ?_
  rw [core₁_m, core₂_m]
  have h2 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, HermitianMat.mat_sub] at h2
  refine traceNorm_tensor_le _ _ ?_
  convert h2 using 12

/-- **`pa_close`, from the leftover hash lemma**: no distinguisher tells `PA` from `PAU` by more than
`½·√(2^ℓ e^{-h}) + 2ε`, if `h` bounds the smooth min-entropy of Alice's bits given Eve's qubits. -/
theorem eps_le_of_lhl (hLHL : LeftoverHash) {ε h : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hh : (h : EReal) ≤ HminSmooth ε (cq (src n))) (D : AC.Converter (Pc n ℓ) AC.Interface.verdict) :
    eps n ℓ D ≤ (1 / 2 : ℝ) * √(2 ^ ℓ * Real.exp (-h)) + 2 * ε := by
  have cK : (Fintype.card (AC.reg QSys (BB84.Bits ℓ)) : ℝ) = 2 ^ ℓ := by
    rw [show Fintype.card (AC.reg QSys (BB84.Bits ℓ)) = Fintype.card (BB84.Bits ℓ) from
      Fintype.card_congr (Equiv.refl _)]; simp
  exact eps_le n ℓ _ (fun τ => cK ▸ gap_start n ℓ hLHL hε hε1 hh τ) D

end ACBB84.T4

end
