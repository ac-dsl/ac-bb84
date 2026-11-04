/-
# T2: conjugate coding, honest

Alice prepares the bit `x` in the basis `θ`; Bob measures in `θ'`. In the same basis he gets `x`; in the
other, a fair coin. This is the whole quantum content of BB84's honest run.
-/
import ACQuantum

open ACQuantum ACQuantum.Qubit CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84.T2

/-- Same basis: Bob holds Alice's bit. -/
theorem same_basis (x θ : Bool) : prep x θ ≫ meas θ = AC.Register.point x := prep_meas_same x θ

/-- Another basis: Bob holds a fair coin, whatever Alice's bit was. -/
theorem other_basis (x θ θ' : Bool) (h : θ ≠ θ') :
    prep x θ ≫ meas θ' = (ACLang.Uniform.unif (C := QSys) (X := Bool)) := prep_meas_diff x θ θ' h

end ACBB84.T2

end
