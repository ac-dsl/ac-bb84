/-
# T4: privacy amplification against quantum side information (toy, the probe of Gate G1)

Alice holds bits `x`; Eve may take them as BB84 qubits in bases nobody keeps (`prepAvg`), and read the public
seed `s` of a hash, at any time and in any order. Alice's key is `hash s x`, and she forgets `x` once it is
computed. The ideal key is uniform (`PAU`). The two worlds differ in one step, Alice's first `Get`.

What is to be proved (`pa_close`): no distinguisher tells them apart by more than the leftover hash lemma's
bound, `½·√(2^ℓ e^{-h}) + 2ε`, if `h` bounds the smooth min-entropy of `x` given the qubits. The tool is
`ACQuantum.QSys.Budget.dist_le`, with the budget the trace distance a `Get` would open if asked now.
-/
import ACLang
import ACHelpers
import ACQuantum
import ACBB84.Algorithms

open AcSpec ACLang ACQuantum ACQuantum.BB84 CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84.T4

model ACQuantum.QSys

/-- Alice's bits as BB84 qubits, in bases drawn and forgotten. -/
def prepAvg (n : ℕ) (x : Bits n) : 𝟙_ QSys ⟶ Qubits n := ACLang.sample (Bits n) fun θ => prepBB84 x θ

resource PA (n ℓ : ℕ) where
  -- Alice's key, hashed from bits Eve may hold as BB84 qubits; the seed is public.
  interface A : Get => Key (Bits ℓ)
  interface E
    Take => Taken (Qubits n)
    Look => Seeded (Seed n ℓ)
  state x : Bits n <-$ uniform (Bits n)
  state s : Seed n ℓ <-$ uniform (Seed n ℓ)
  state wire : Qubits n := prepAvg n x
  state taken : Bool := false
  state key : Option (Bits ℓ) := none
  rule get: on A.Get do
    when key is none:
      let k := hash s x
      key := some k
      x := fun _ => false
      reply A.Key k
    reply A.Key (key value)
  rule take: on E.Take do
    when taken:
      q <- vacuum n
      reply E.Taken q
    taken := true
    fresh <- vacuum n
    let w := wire
    wire := fresh
    reply E.Taken w
  rule look: on E.Look do reply E.Seeded s

resource PAU := PA with
  -- The same, Alice's key drawn uniformly when she first asks.
  rule get: on A.Get do
    when key is none:
      k <-$ uniform (Bits ℓ)
      key := some k
      x := fun _ => false
      reply A.Key k
    reply A.Key (key value)

variable (n ℓ : ℕ)

assumption pa_close : eps := PA n ℓ ~[eps] PAU n ℓ

example : AC.Err ((PA.H n ℓ).iface ⊕ᵢ (PA.E n ℓ).iface) := eps n ℓ

end ACBB84.T4

end
