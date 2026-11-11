/-
# T1: the quantum one-time pad (toy)

Two key bits `(a, b)` shared by Alice and Bob; Alice sends `X^a Z^b` of her qubit; Eve, who holds the
channel, can take the ciphertext away but cannot put anything back. The pad builds a secure channel on
which Eve sees only that a qubit was sent, and can drop it. The key pads one qubit, so the channels carry
one (a second `Send` is dropped), and Bob decrypts only what arrived.
-/
import ACLang
import ACHelpers
import ACQuantum

open AcSpec ACLang ACQuantum ACQuantum.Qubit CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84.T1

model ACQuantum.QSys

/-- The qubit of a protocol's questions and answers. -/
abbrev Q : QSys := Qb

/-- A fresh qubit, |0⟩. -/
def qzero : 𝟙_ QSys ⟶ Q := prep false false

/-- Alice's encryption: the Pauli the key names. -/
def padOf (k : Bool × Bool) : Q ⟶ Q := pauli k

/-- A qubit holding the bit `b`. -/
def pt (b : Bool) : 𝟙_ QSys ⟶ Q := AC.Register.point b

/-- What Eve takes: a random bit if something was sent, an empty qubit if not. -/
def fake (sent b : Bool) : 𝟙_ QSys ⟶ Q := if sent then pt b else qzero

resource KEY2 where
  -- Two uniform bits, drawn when the resource is prepared; Alice and Bob read them.
  interface A : Read => Value (Bool × Bool)
  interface B : Read => Value (Bool × Bool)
  state k : Bool × Bool <-$ uniform (Bool × Bool)
  rule read (i in {A, B}): on i.Read do reply i.Value k

resource QCH where
  -- An insecure quantum channel, for one qubit: Alice puts it in, Bob takes it out; Eve can take it away.
  interface A : Send Q => Sent
  interface B : Recv => Got (Bool × Q)
  interface E : Take => Got (Bool × Q)
  state q : Q := qzero
  state full : Bool := false
  state sent : Bool := false
  rule send: on A.Send x requires not sent do
    drop q
    q := x
    full := true
    sent := true
    reply A.Sent
  rule sendAgain: on A.Send x do
    drop x
    reply A.Sent
  rule recv: on B.Recv do
    r <- qzero
    let z := q
    q := r
    let f := full
    full := false
    reply B.Got (f, z)
  rule take: on E.Take do
    r <- qzero
    let z := q
    q := r
    let f := full
    full := false
    reply E.Got (f, z)

resource SECQ where
  -- A secure quantum channel, for one qubit: Eve learns only that it was sent, and can drop it.
  interface A : Send Q => Sent
  interface B : Recv => Got (Bool × Q)
  interface E : Take => Seen Bool
  state q : Q := qzero
  state full : Bool := false
  state sent : Bool := false
  rule send: on A.Send x requires not sent do
    drop q
    q := x
    full := true
    sent := true
    reply A.Sent
  rule sendAgain: on A.Send x do
    drop x
    reply A.Sent
  rule recv: on B.Recv do
    r <- qzero
    let z := q
    q := r
    let f := full
    full := false
    reply B.Got (f, z)
  rule take: on E.Take do
    drop q
    r <- qzero
    q := r
    let f := full
    full := false
    reply E.Seen f

protocol qotp where
  assumes key  : KEY2
  assumes chan : QCH
  builds  sec  : SECQ

  converter enc at A :=
    on out.Send x =>
      k <- key.Read
      y <- padOf k x
      chan.Send y
      reply out.Sent

  converter dec at B :=
    on out.Recv =>
      k <- key.Read
      (f, z) <- chan.Recv
      when not f: reply out.Got (f, z)
      y <- unpauli k z
      reply out.Got (f, y)

-- Nobody attacking: Eve does nothing.
blocking quietQ for E of QCH := skip
blocking quietS for E of SECQ := skip

claim qotp_secure : [ key : KEY2, chan : QCH ] -[ qotp, 0 ]-> sec : SECQ
where
  simulator sim :=
    on out.chan.Take =>
      sent <- sec.Take
      b <-$ uniform Bool
      y <- fake sent b
      reply out.chan.Got (sent, y)

example : Prop := qotp_secure.statement

/-! ## What the pad does

The claim `qotp_secure` is stated and elaborates. Its proof is an equivalence of two *hybrid* worlds,
which fusion does not cover (`ac-lang/doc/lang.md` §10, "prove on the core"): a simulation of the ideal
world (a qubit in a cell, and a simulator) by the real one (the key, the ciphertext in the channel),
normalised so that the key is forgotten once the ciphertext is taken. What it rests on is proved:
the pad decrypts, and a uniformly random Pauli turns any qubit into the maximally mixed state. -/

/-- **Correctness**: with the same key, Bob undoes Alice. -/
theorem qotp_correct (k : Bool × Bool) : padOf k ≫ unpauli k = 𝟙 Q := pauli_unpauli k

/-- **Secrecy**: the ciphertext, the key being uniform and unknown, is the maximally mixed state
whatever the plaintext was. This is the simulator's `fake`. -/
theorem qotp_secret : ACLang.sample (C := QSys) (Bool × Bool) padOf =
    AC.Affine.discard Q ≫ (ACLang.Uniform.unif (C := QSys) (X := Bool)) := twirl

end ACBB84.T1

end
