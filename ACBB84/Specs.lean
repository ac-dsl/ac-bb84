/-
# BB84, specified

Quantum key distribution in the sense of Portmann and Renner (*Security in quantum cryptography*,
Rev. Mod. Phys. 94, 2022, §IV): from an **insecure quantum channel** (`ACQKD.QCHAN`) and
**authenticated classical channels** (`ACStd.AUTH1`, `ACStd.AUTH1_BA`), the BB84 protocol
**constructs a secret key** (`ACStd.KEY_ABORT (Bits ℓ)`).

Shared resources (`KEY_ABORT`, `AUTH1`, `AUTH1_BA`, `QCHAN`) and their benign blockers
(`releaseKey`, `deliver1`, `deliver1BA`, `forward`) are imported from `ac-std` and `ac-qkd` rather
than duplicated here. Because `bb84` builds `ACStd.KEY_ABORT (Bits ℓ)` directly, it composes with
`ACOtp.Lang.otp_abort` to build `ACStd.SEC_ABORT (Bits ℓ)`.
-/
import ACLang
import ACStd
import ACQuantum
import ACQKD
import ACBB84.Algorithms

open AcSpec ACLang ACStd ACQuantum ACQuantum.BB84 ACQKD CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84

model ACQuantum.QSys

-- One form for every declaration: the claims mix classical and quantum ones (`acspec.hybrid`).
set_option acspec.hybrid true

/-! ## BB84's intermediate quantum layer resource -/

resource QMEAS (n : ℕ) where
  -- BB84's quantum layer: qubits prepared by Alice and measured by Bob, Eve holding them in between.
  -- Alice chooses the bits and the bases to prepare them in; Bob chooses the bases to measure in.
  -- Eve takes Alice's qubits — she can do anything with them — and decides what Bob measures.

  interface A : Prepare (Bits n × Bits n) => Prepared        -- her bits, and her bases
  interface B : Measure (Bits n) => Outcome (Option (Bits n)) -- his bases; `none`: nothing to measure
  interface E
    Take => Taken (Bool × Qubits n)
    Put (Qubits n) => Done
    Pass => Done                                   -- take Alice's qubits and put them back, untouched

  state prepared : Option (Bits n × Bits n) := none
  state taken : Bool := false
  state ready : Bool := false
  state inbox : Qubits n := vacuum n
  state measured : Bool := false

  rule prepare: on A.Prepare xθ requires prepared is none do
    prepared := some xθ
    reply A.Prepared
  rule take: on E.Take do
    when taken:
      q <- vacuum n
      reply E.Taken (false, q)
    when prepared is none:
      q <- vacuum n
      reply E.Taken (false, q)
    taken := true
    let (x, θ) := prepared value
    q <- prepBB84 x θ
    reply E.Taken (true, q)
  rule put: on E.Put q requires not ready do
    drop inbox
    inbox := q
    ready := true
    reply E.Done
  rule putAgain: on E.Put q do
    drop q
    reply E.Done
  rule pass: on E.Pass requires not taken and not ready do
    when prepared is none: reply E.Done
    drop inbox
    taken := true
    let (x, θ) := prepared value
    q <- prepBB84 x θ
    inbox := q
    ready := true
    reply E.Done
  rule passNothing: on E.Pass do reply E.Done
  rule measure: on B.Measure θ' do
    when not ready or measured: reply B.Outcome none
    measured := true
    fresh <- vacuum n
    let q := inbox
    inbox := fresh
    y <- measBB84 θ' q
    reply B.Outcome (some y)

-- Nobody attacking: Eve passes the qubits on to Bob, untouched.
blocking forwardM (n : ℕ) for E of QMEAS n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

/-! ## How, first: the quantum layer -/

variable (n m k ℓ t : ℕ)

protocol qlayer where
  assumes qc : QCHAN n
  builds qm : QMEAS n

  converter alice at A :=
    on out.Prepare (x, θ) =>
      q <- prepBB84 x θ
      qc.Send q
      reply out.Prepared

  converter bob at B :=
    on out.Measure θ' =>
      (arrived, q) <- qc.Receive
      when not arrived:
        drop q
        reply out.Outcome none
      y <- measBB84 θ' q
      reply out.Outcome (some y)

claim qlayer_secure :
  [ qc : QCHAN n ]  -[ qlayer, 0 ]->  qm : QMEAS n
where
  -- Eve does to the quantum layer exactly what she does to the channel.
  simulator sim :=
    on out.qc.Pass =>
      qm.Pass
      reply out.qc.Done
    on out.qc.Take =>
      (was, w) <- qm.Take
      reply out.qc.Taken (was, w)
    on out.qc.Put q =>
      qm.Put q
      reply out.qc.Done

/-! ## How, then: classical post-processing -/

protocol post where
  assumes qm : QMEAS n
  assumes ab : AUTH1 (AliceMsg n m k ℓ t)
  assumes ba : AUTH1_BA (BobMsg n)
  assumes vb : AUTH1_BA Bool
  builds key : KEY_ABORT (Bits ℓ)

  converter alice at A :=
    state x : Bits n <-$ uniform (Bits n)            -- her bits
    state θ : Bits n <-$ uniform (Bits n)            -- her bases
    state π : TestSet m k <-$ uniform (TestSet m k)  -- the test set
    state pa : Seed m ℓ <-$ uniform (Seed m ℓ)       -- privacy amplification
    state au : Seed m t <-$ uniform (Seed m t)       -- authentication of the raw key
    state aliceSent : Bool := false
    state answered : Bool := false

    on out.Start =>
      when aliceSent: reply out.Started
      aliceSent := true
      qm.Prepare (x, θ)
      reply out.Started
    on out.Get =>
      -- nothing is cached: every answer is recomputed from the messages delivered
      when not aliceSent: reply out.Key none
      heard <- ba.Receive
      when heard is none: reply out.Key none
      let θb := heard value
      when not answered:
        answered := true
        ab.Send (aliceMsg x θ π pa au θb)
      verdict <- vb.Receive
      when verdict is none: reply out.Key none
      when verdict value: reply out.Key (aliceKey x θ π pa θb)
      reply out.Key none

  converter bob at B :=
    state θ' : Bits n <-$ uniform (Bits n)           -- his bases
    state y : Bits n := fun _ => false               -- his outcomes
    state measured : Bool := false
    state judged : Bool := false

    on out.Start =>
      when measured: reply out.Started
      outcome <- qm.Measure θ'
      when outcome is none: reply out.Started
      y := outcome value
      measured := true
      ba.Send θ'
      reply out.Started
    on out.Get =>
      when not measured: reply out.Key none
      heard <- ab.Receive
      when heard is none: reply out.Key none
      let (ok, k) := bobFinish y θ' (heard value)
      when not judged:
        judged := true
        vb.Send ok
      reply out.Key k

/-! ## The claims -/

variable (ε : ℝ)

example : Prop := qlayer_secure.statement n

claim post_secure :
  [ qm : QMEAS n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ post, (ε) ]->  key : KEY_ABORT (Bits ℓ)
    available within (honestAbort n m k)
where
  -- Eve's view of the real world, made from the ideal one: run BB84 on resources of its own,
  -- catching up on what Alice and Bob have done whenever Eve acts, and tell the key resource,
  -- when a party could finish, whether it accepts.
  simulator sim uses [ qm : QMEAS n, ab : AUTH1 (AliceMsg n m k ℓ t), ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] :=
    state x : Bits n <-$ uniform (Bits n)
    state θ : Bits n <-$ uniform (Bits n)
    state π : TestSet m k <-$ uniform (TestSet m k)
    state pa : Seed m ℓ <-$ uniform (Seed m ℓ)
    state au : Seed m t <-$ uniform (Seed m t)
    state θ' : Bits n <-$ uniform (Bits n)
    state y : Bits n := fun _ => false
    state aliceSent : Bool := false
    state measured : Bool := false
    state baDone : Bool := false
    state answered : Bool := false
    state abDone : Bool := false
    state judged : Bool := false
    state toAlice : Bool := false
    state toBob : Bool := false

    helper catchup :=
      (sA, gA, sB, gB) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send θ'
      when gA and baDone and not answered:
        answered := true
        ab.Send (aliceMsg x θ π pa au θ')
      when gB and abDone and not judged:
        judged := true
        vb.Send (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1

    on out.qm.Take =>
      catchup
      (was, w) <- qm.Take
      reply out.qm.Taken (was, w)
    on out.qm.Put q =>
      catchup
      qm.Put q
      reply out.qm.Done
    on out.qm.Pass =>
      catchup
      qm.Pass
      reply out.qm.Done
    on out.ba.Read =>
      catchup
      said <- ba.Read
      reply out.ba.Message said
    on out.ba.Deliver =>
      catchup
      ba.Deliver
      when measured: baDone := true
      reply out.ba.Done
    on out.ab.Read =>
      catchup
      said <- ab.Read
      reply out.ab.Message said
    on out.ab.Deliver =>
      catchup
      ab.Deliver
      when answered and not toBob:
        abDone := true
        toBob := true
        key.ToBob (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1
      reply out.ab.Done
    on out.vb.Read =>
      catchup
      said <- vb.Read
      reply out.vb.Message said
    on out.vb.Deliver =>
      catchup
      vb.Deliver
      when judged and not toAlice:
        toAlice := true
        key.ToAlice (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1
      reply out.vb.Done

/-! ## BB84: the quantum layer, then post-processing -/

protocol bb84 := qlayer_secure on qc ; post_secure

claim bb84_secure :
  [ qc : QCHAN n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ bb84 ]->  key : KEY_ABORT (Bits ℓ)

/-- **BB84 is secure if its two steps are**: the pipeline's proof, from the proofs of the steps. -/
theorem bb84_secure_of (hq : (qlayer_secure.statement n)) (hp : post_secure.statement n m k ℓ t ε) :
    bb84_secure.statement n m k ℓ t ε :=
  bb84_secure.proof n m k ℓ t ε hq hp

end ACBB84

end
