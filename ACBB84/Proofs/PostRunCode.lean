/-
# `post_secure`, S1: the eager run and the real protocol's shape, as code against the copies

Both systems' steps are code run against the same copies (`F1`), with state that does not take part: KEY's fields on
the eager run's side, Alice's converter on the real one's. Running through a converter that only passes a port on is
running against the system beneath, its state carried alongside (`run_attach_carry`), so each port of the comparison
is an equation of code (the simulator's block against the party's handler).
-/
import ACBB84.Proofs.PostRunHom

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {P : Interface C}

/-- A step passed through a converter is the step with the converter's state braided out. -/
theorem pass_braid {In Out T S : C} (st : In ⊗ S ⟶ Out ⊗ S) :
    (α_ In T S).inv ≫ ((β_ In T).hom ▷ S) ≫ (α_ T In S).hom ≫ (T ◁ st) ≫ (α_ T Out S).inv ≫
      ((β_ Out T).inv ▷ S) ≫ (α_ Out T S).hom ≫ (Out ◁ (β_ T S).hom) =
    (In ◁ (β_ T S).hom) ≫ (α_ In S T).inv ≫ (st ▷ T) ≫ (α_ Out S T).hom := by
  rw [whiskerLeft_eq_braiding T st]
  simp only [BraidedCategory.braiding_tensor_right_hom, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    Category.assoc]
  rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc]
  congr 3
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
    Category.id_comp]
  rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, SymmetricCategory.symmetry,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **A converter that only carries its state is the resource with that state beside it.** -/
def carryIso (R : Resource P) (E : C) (e : 𝟙_ C ⟶ E) :
    Resource.Iso (attach (Converter.carry P E e) R) (R.withRight E e) where
  e := β_ E R.State
  init := by
    simp only [attach, Resource.withRight, Converter.carry, Category.assoc]
    rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    monoidal
  step i := by
    simp only [attach, Resource.withRight, Converter.carry, run_pass, Category.assoc]
    exact pass_braid (R.step i)

/-- **Running through a converter that only carries its state** is running against the resource, the state beside. -/
theorem run_attach_carry (R : Resource P) (E : C) (e : 𝟙_ C ⟶ E) {A B : C} (p : Prog P A B) :
    run (attach (Converter.carry P E e) R) p ≫ (B ◁ (β_ E R.State).hom) =
      (A ◁ (β_ E R.State).hom) ≫ (α_ A R.State E).inv ≫ (run R p ▷ E) ≫ (α_ B R.State E).hom := by
  have h := run_hom (carryIso R E e).toHom p
  rw [run_withRight] at h
  exact h

end ACLang
