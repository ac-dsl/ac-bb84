/-
# BB84, specified

Quantum key distribution in the sense of Portmann and Renner (*Security in quantum cryptography*,
Rev. Mod. Phys. 94, 2022, §IV): from an **insecure quantum channel** and **authenticated classical
channels**, the BB84 protocol **constructs a secret key**. Written entirely in the language, in the
quantum model (`open AcSpec.Quantum`); no proofs here.

Read `KEY` first: it is what is being built, and the only declaration a user of the key needs to
understand. Everything after it is how BB84 builds it — in two steps, the way QKD is usually
explained: a **quantum layer** (`QMEAS`: qubits prepared by Alice and measured by Bob, Eve holding
them in between) built from the quantum channel, then **classical post-processing** (sifting, testing,
authenticating, privacy amplification) built on the quantum layer and the classical channels. The
pipeline `bb84` composes them, and its claim is proved by the language.

The operations the protocol applies by name are Lean definitions: `prepBB84`, `measBB84` and
`vacuum` (quantum, `AcQuantum.Bricks`), `aliceFinish`, `bobFinish`, `onTests` and `honestAbort`
(classical, `AcBB84/Algorithms.lean`).
-/
import ACLang
import ACHelpers
import ACQuantum
import ACBB84.Algorithms

open AcSpec ACLang ACQuantum ACQuantum.BB84 CategoryTheory MonoidalCategory

noncomputable section

namespace ACBB84

model ACQuantum.QSys

/-! ## What QKD builds -/

resource KEY (ℓ : ℕ) where
  -- A secret key for Alice and Bob.
  -- Each of them starts, then asks for the key. Whoever gets it gets the same key, drawn uniformly
  -- at random, and Eve learns nothing about it.
  -- Eve decides, once for each of them, whether they get it: she can always make key distribution
  -- fail, never make it lie. She sees who has started, and who has asked for the key after
  -- starting, since she last looked.

  interface A
    Start => Started
    Get => Key (Option (Bits ℓ))
  interface B
    Start => Started
    Get => Key (Option (Bits ℓ))
  interface E
    Look => Seen (Bool × Bool × Bool × Bool)  -- Alice started, asked; Bob started, asked
    ToAlice Bool => Done                       -- whether Alice gets the key
    ToBob Bool => Done                         -- whether Bob gets the key

  state key : Bits ℓ <-$ uniform (Bits ℓ)
  state startedA : Bool := false
  state startedB : Bool := false
  state forA : Option Bool := none             -- Eve's decision for Alice, once made
  state forB : Option Bool := none
  state newStartA : Bool := false              -- since Eve last looked
  state newGetA : Bool := false
  state newStartB : Bool := false
  state newGetB : Bool := false

  rule startA: on A.Start do
    startedA := true
    newStartA := true
    reply A.Started
  rule startB: on B.Start do
    startedB := true
    newStartB := true
    reply B.Started
  rule getA: on A.Get do
    when not startedA: reply A.Key none
    newGetA := true
    when forA is none: reply A.Key none
    when forA value: reply A.Key (some key)
    reply A.Key none
  rule getB: on B.Get do
    when not startedB: reply B.Key none
    newGetB := true
    when forB is none: reply B.Key none
    when forB value: reply B.Key (some key)
    reply B.Key none
  rule look: on E.Look do
    let seen := (newStartA, newGetA, newStartB, newGetB)
    newStartA := false
    newGetA := false
    newStartB := false
    newGetB := false
    reply E.Seen seen
  rule toAlice: on E.ToAlice ok requires forA is none do
    forA := some ok
    reply E.Done
  rule toBob: on E.ToBob ok requires forB is none do
    forB := some ok
    reply E.Done

/-! ## What QKD assumes -/

resource QCHAN (n : ℕ) where
  -- An insecure quantum channel, for one transmission of `n` qubits.
  -- Eve takes what Alice sends — she can do anything with it — and decides what Bob receives.

  interface A : Send (Qubits n) => Sent
  interface B : Receive => Got (Bool × Qubits n)   -- whether anything had arrived, and it
  interface E
    Take => Taken (Bool × Qubits n)                -- whether Alice had sent anything, and it
    Put (Qubits n) => Done
    Pass => Done                                   -- take what Alice sent and put it back, untouched

  state sent : Bool := false
  state wire : Qubits n := vacuum n
  state taken : Bool := false
  state ready : Bool := false
  state inbox : Qubits n := vacuum n
  state received : Bool := false

  rule send: on A.Send q requires not sent do
    drop wire
    wire := q
    sent := true
    reply A.Sent
  rule sendAgain: on A.Send q do
    drop q
    reply A.Sent
  rule take: on E.Take requires sent and not taken do
    taken := true
    fresh <- vacuum n
    let w := wire
    wire := fresh
    reply E.Taken (true, w)
  rule takeNothing: on E.Take do
    w <- vacuum n
    reply E.Taken (false, w)
  rule put: on E.Put q requires not ready do
    drop inbox
    inbox := q
    ready := true
    reply E.Done
  rule putAgain: on E.Put q do
    drop q
    reply E.Done
  rule pass: on E.Pass requires sent and not taken and not ready do
    drop inbox
    taken := true
    ready := true
    fresh <- vacuum n
    inbox := wire
    wire := fresh
    reply E.Done
  rule passNothing: on E.Pass do reply E.Done
  rule receive: on B.Receive requires ready and not received do
    received := true
    fresh <- vacuum n
    let q := inbox
    inbox := fresh
    reply B.Got (true, q)
  rule receiveNothing: on B.Receive do
    q <- vacuum n
    reply B.Got (false, q)

resource AUTH (M : Type) where
  -- An authenticated classical channel, for one message.
  -- Eve reads it, and decides whether and when Bob gets it; she cannot change it, or make Bob
  -- receive a message Alice did not send.

  interface A : Send M => Sent
  interface B : Receive => Got (Option M)
  interface E
    Read => Message (Option M)
    Deliver => Done

  state sent : Option M := none
  state delivered : Bool := false

  rule send: on A.Send msg requires sent is none do
    sent := some msg
    reply A.Sent
  rule read: on E.Read do
    reply E.Message sent
  rule deliver: on E.Deliver requires sent is some do
    delivered := true
    reply E.Done
  rule receive: on B.Receive do
    when not delivered: reply B.Got none
    reply B.Got sent

resource AUTHR (M : Type) where
  -- The same channel the other way round: Bob sends, Alice receives.
  interface A : Receive => Got (Option M)
  interface B : Send M => Sent
  interface E
    Read => Message (Option M)
    Deliver => Done

  state sent : Option M := none
  state delivered : Bool := false

  rule send: on B.Send msg requires sent is none do
    sent := some msg
    reply B.Sent
  rule read: on E.Read do
    reply E.Message sent
  rule deliver: on E.Deliver requires sent is some do
    delivered := true
    reply E.Done
  rule receive: on A.Receive do
    when not delivered: reply A.Got none
    reply A.Got sent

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

/-! ## Nobody attacking -/

-- Eve passes Alice's qubits on to Bob, untouched.
blocking forward (n : ℕ) for E of QCHAN n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

-- Eve delivers what was sent.
blocking deliver (M : Type) for E of AUTH M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

-- Eve delivers what was sent, the other way round.
blocking deliverR (M : Type) for E of AUTHR M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

-- Eve passes the qubits on to Bob, untouched.
blocking forwardM (n : ℕ) for E of QMEAS n :=
  interface out : Flush => Done
  on out.Flush =>
    E.Pass
    reply out.Done

-- Eve lets each party have the key as soon as BB84, run without her, would give it: Alice once
-- Bob's message has reached her, Bob once Alice's has reached him. Each `Flush` carries everything
-- sent since the last one.
blocking release (ℓ : ℕ) for E of KEY ℓ :=
  interface out : Flush => Done
  state aliceSent : Bool := false
  state arrived : Bool := false
  state bobMeasured : Bool := false
  state toAlice : Bool := false
  state aliceDone : Bool := false
  state toBob : Bool := false
  on out.Flush =>
    (sA, gA, sB, _) <- E.Look
    -- what happened since the last flush
    when sA: aliceSent := true
    when sB and arrived: bobMeasured := true
    when gA and toAlice: aliceDone := true
    -- what this flush carries
    when aliceSent: arrived := true
    when bobMeasured and not toAlice:
      toAlice := true
      E.ToAlice true
    when aliceDone and not toBob:
      toBob := true
      E.ToBob true
    reply out.Done

/-! ## How, first: the quantum layer -/

variable (n m ℓ t : ℕ)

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
  assumes ab : AUTH (AliceMsg n m ℓ t)
  assumes ba : AUTHR (BobMsg n)
  builds key : KEY ℓ

  converter alice at A :=
    state x : Bits n <-$ uniform (Bits n)            -- her bits
    state θ : Bits n <-$ uniform (Bits n)            -- her bases
    state pa : Seed m ℓ <-$ uniform (Seed m ℓ)       -- privacy amplification
    state au : Seed m t <-$ uniform (Seed m t)       -- authentication of the raw key
    state aliceSent : Bool := false
    state aliceKey : Option (Option (Bits ℓ)) := none

    on out.Start =>
      when aliceSent: reply out.Started
      aliceSent := true
      qm.Prepare (x, θ)
      reply out.Started
    on out.Get =>
      when not aliceSent: reply out.Key none
      when aliceKey is none:
        heard <- ba.Receive
        when heard is none: reply out.Key none
        let (toBob, k) := aliceFinish x θ pa au (heard value)
        ab.Send toBob
        aliceKey := some k
        reply out.Key k
      reply out.Key (aliceKey value)

  converter bob at B :=
    state θ' : Bits n <-$ uniform (Bits n)           -- his bases
    state T : Bits n <-$ uniform (Bits n)            -- the positions he tests
    state y : Bits n := fun _ => false               -- his outcomes
    state measured : Bool := false
    state bobKey : Option (Option (Bits ℓ)) := none

    on out.Start =>
      when measured: reply out.Started
      outcome <- qm.Measure θ'
      when outcome is none: reply out.Started
      y := outcome value
      measured := true
      ba.Send (θ', T, onTests T y)
      reply out.Started
    on out.Get =>
      when not measured: reply out.Key none
      when bobKey is none:
        heard <- ab.Receive
        when heard is none: reply out.Key none
        let k := bobFinish y θ' T (heard value)
        bobKey := some k
        reply out.Key k
      reply out.Key (bobKey value)

/-! ## The claims

Their errors are parameters: what bounds them is not assumed here. `qlayer_secure` is exact. For
`post_secure`, the bound is Tomamichel and Leverrier's (arXiv:1506.08458, Thm. 2) and rests on two
facts about *states*, not about this protocol — an entropic uncertainty relation that bounds what Eve
knows of the raw key from the test, and the quantum leftover hash lemma — which are proved, or
assumed, where they are used. With nobody attacking, BB84 still fails when too few positions are sifted:
`post_secure` is available within that probability, `honestAbort`. -/

variable (ε : ℝ)

example : Prop := qlayer_secure.statement n


claim post_secure :
  [ qm : QMEAS n, [ ab : AUTH (AliceMsg n m ℓ t), ba : AUTHR (BobMsg n) ] ]
    -[ post, (ε) ]->  key : KEY ℓ
    available within (honestAbort n m)
where
  -- Eve's view of the real world, made from the ideal one: run BB84 on resources of its own,
  -- catching up on what Alice and Bob have done whenever Eve acts, and tell the key resource,
  -- when a party could finish, whether it accepts.
  simulator sim uses [ qm : QMEAS n, ab : AUTH (AliceMsg n m ℓ t), ba : AUTHR (BobMsg n) ] :=
    state x : Bits n <-$ uniform (Bits n)
    state θ : Bits n <-$ uniform (Bits n)
    state pa : Seed m ℓ <-$ uniform (Seed m ℓ)
    state au : Seed m t <-$ uniform (Seed m t)
    state θ' : Bits n <-$ uniform (Bits n)
    state T : Bits n <-$ uniform (Bits n)
    state y : Bits n := fun _ => false
    state aliceSent : Bool := false
    state measured : Bool := false
    state toAlice : Bool := false
    state aliceDone : Bool := false
    state toBob : Bool := false

    on out.qm.Take =>
      (sA, gA, sB, _) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send (θ', T, onTests T y)
      when gA and toAlice and not aliceDone:
        aliceDone := true
        ab.Send (aliceFinish x θ pa au (θ', T, onTests T y)).1
      (was, w) <- qm.Take
      reply out.qm.Taken (was, w)
    on out.qm.Put q =>
      (sA, gA, sB, _) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send (θ', T, onTests T y)
      when gA and toAlice and not aliceDone:
        aliceDone := true
        ab.Send (aliceFinish x θ pa au (θ', T, onTests T y)).1
      qm.Put q
      reply out.qm.Done
    on out.qm.Pass =>
      (sA, gA, sB, _) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send (θ', T, onTests T y)
      when gA and toAlice and not aliceDone:
        aliceDone := true
        ab.Send (aliceFinish x θ pa au (θ', T, onTests T y)).1
      qm.Pass
      reply out.qm.Done
    on out.ba.Read =>
      (sA, gA, sB, _) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send (θ', T, onTests T y)
      when gA and toAlice and not aliceDone:
        aliceDone := true
        ab.Send (aliceFinish x θ pa au (θ', T, onTests T y)).1
      said <- ba.Read
      reply out.ba.Message said
    on out.ba.Deliver =>
      (sA, gA, sB, _) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send (θ', T, onTests T y)
      when gA and toAlice and not aliceDone:
        aliceDone := true
        ab.Send (aliceFinish x θ pa au (θ', T, onTests T y)).1
      ba.Deliver
      when measured and not toAlice:
        toAlice := true
        key.ToAlice (aliceFinish x θ pa au (θ', T, onTests T y)).2.isSome
      reply out.ba.Done
    on out.ab.Read =>
      (sA, gA, sB, _) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send (θ', T, onTests T y)
      when gA and toAlice and not aliceDone:
        aliceDone := true
        ab.Send (aliceFinish x θ pa au (θ', T, onTests T y)).1
      said <- ab.Read
      reply out.ab.Message said
    on out.ab.Deliver =>
      (sA, gA, sB, _) <- key.Look
      when sA and not aliceSent:
        aliceSent := true
        qm.Prepare (x, θ)
      when sB and not measured:
        outcome <- qm.Measure θ'
        when outcome.isSome:
          y := outcome.getD y
          measured := true
          ba.Send (θ', T, onTests T y)
      when gA and toAlice and not aliceDone:
        aliceDone := true
        ab.Send (aliceFinish x θ pa au (θ', T, onTests T y)).1
      ab.Deliver
      when aliceDone and not toBob:
        toBob := true
        key.ToBob (bobFinish y θ' T (aliceFinish x θ pa au (θ', T, onTests T y)).1).isSome
      reply out.ab.Done

/-! ## BB84: the quantum layer, then post-processing -/

protocol bb84 := qlayer_secure on qc ; post_secure

claim bb84_secure :
  [ qc : QCHAN n, [ ab : AUTH (AliceMsg n m ℓ t), ba : AUTHR (BobMsg n) ] ]  -[ bb84 ]->  key : KEY ℓ

/-- **BB84 is secure if its two steps are**: the pipeline's proof, from the proofs of the steps. -/
theorem bb84_secure_of (hq : (qlayer_secure.statement n)) (hp : post_secure.statement n m ℓ t ε) :
    bb84_secure.statement n m ℓ t ε :=
  bb84_secure.proof n m ℓ t ε hq hp

end ACBB84

end
