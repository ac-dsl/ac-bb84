/-
# `post_secure`, S1: the eager run simulates the fused ideal system, up to an invariant

`homOn_of_written`: a system given by code is simulated, up to a normaliser that rewrites its fields (`N`), as soon as
its steps from normal fields written keep them normal and commute with the map. The normaliser here forces the
simulator's progress flags into the order a run reaches them (`norm`).
-/
import ACBB84.Proofs.PostHonest
import ACHelpers.Core.HomOn

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]

/-- **A system given by code, simulated up to a normaliser of its fields**, from its steps at normal fields written. -/
noncomputable def homOn_of_written {I : QIface C} (R₁ : WRes I) (S : Resource I.iface) (N : Vals R₁.Ts → Vals R₁.Ts)
    (k : Vals R₁.Ts → (ctx R₁.qf ⟶ S.State))
    (hinitI : R₁.init ≫ readE R₁.qf R₁.Ts (fun u => writeAll [] R₁.qf R₁.Ts (N u)) = R₁.init)
    (hstepI : ∀ j u, (I.iface.In j ◁ writeAll [] R₁.qf R₁.Ts (N u)) ≫ R₁.res.step j ≫
      (I.iface.Out j ◁ readE R₁.qf R₁.Ts (fun u => writeAll [] R₁.qf R₁.Ts (N u))) =
      (I.iface.In j ◁ writeAll [] R₁.qf R₁.Ts (N u)) ≫ R₁.res.step j)
    (hinit : R₁.init ≫ readE R₁.qf R₁.Ts k = S.init)
    (hstep : ∀ j u, (I.iface.In j ◁ writeAll [] R₁.qf R₁.Ts (N u)) ≫ R₁.res.step j ≫
      (I.iface.Out j ◁ readE R₁.qf R₁.Ts k) = (I.iface.In j ◁ k (N u)) ≫ S.step j) :
    Resource.HomOn R₁.res S where
  I := readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)
  h := readE R₁.qf R₁.Ts k
  init_I := hinitI
  init := hinit
  step_I j := by
    have e : ∀ {D : C} (A : I.iface.In j ⊗ R₁.res.State ⟶ D),
        (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A =
          (I.iface.In j ◁ pinS R₁.qf (allOf R₁.Ts) R₁.Ts) ≫
            (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A := fun A => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinS_readE]
    rw [e, e (R₁.res.step j)]
    refine pinS_ext _ _ _ _ _ fun u => ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, writeAll_readE, hstepI, ← MonoidalCategory.whiskerLeft_comp_assoc,
      writeAll_readE]
  step j := by
    have e : ∀ {D : C} (A : I.iface.In j ⊗ R₁.res.State ⟶ D),
        (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A =
          (I.iface.In j ◁ pinS R₁.qf (allOf R₁.Ts) R₁.Ts) ≫
            (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A := fun A => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinS_readE]
    rw [e, MonoidalCategory.whiskerLeft_comp, Category.assoc, e (_ ≫ S.step j)]
    refine pinS_ext _ _ _ _ _ fun u => ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, writeAll_readE, hstep, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, writeAll_readE, writeAll_readE]

end ACLang
