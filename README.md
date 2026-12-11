# ac-bb84

**BB84 quantum key distribution** in the AC DSL: from an insecure quantum channel and authenticated
classical channels, BB84 builds a secret key (Portmann–Renner, *Rev. Mod. Phys.* 94, 2022, §IV),
with Tomamichel–Leverrier's error (arXiv:1506.08458, Thm. 2 and 3). Written in
[`ac-lang`](../ac-lang), read in the quantum model [`ac-quantum`](../ac-quantum).

**Status: v0.1.0.** BB84's security is proved end to end, standard axioms only, **from two named
hypotheses**: `ACQuantum.QIFacts` (six quantum-information facts from TL17: uncertainty relation,
leftover hash lemma, data processing, chain rule, two smoothing lemmas) and `ACQuantum.SamplingBound`
(a Serfling-type bound). They are arguments of the theorem, never Lean `axiom`s. Proving them is the
open work (`AGENTS.md`, *Plan*).

## The example

What is built, as a user of the key reads it (`ACBB84/Specs.lean`):

```lean
resource KEY (ℓ : ℕ) where
  -- Each of Alice and Bob starts, then asks for the key. Whoever gets it gets the same key, drawn
  -- uniformly at random, and Eve learns nothing about it. Eve decides, once for each of them,
  -- whether they get it: she can always make key distribution fail, never make it lie.
  interface A
    Start => Started
    Get => Key (Option (Bits ℓ))
  interface B ...
  interface E
    Look => Seen (Bool × Bool × Bool × Bool)
    ToAlice Bool => Done
    ToBob Bool => Done
  state key : Bits ℓ <-$ uniform (Bits ℓ)
  ...
```

How, in two steps, as QKD is usually explained: a quantum layer (qubits prepared by Alice, measured
by Bob, Eve holding them in between), then classical post-processing (sifting, testing,
authentication, privacy amplification):

```lean
claim qlayer_secure : [ qc : QCHAN n ]  -[ qlayer, 0 ]->  qm : QMEAS n

claim post_secure :
  [ qm : QMEAS n, [ ab : AUTH (AliceMsg n m k ℓ t), [ ba : AUTHR (BobMsg n), vb : AUTHR Bool ] ] ]
    -[ post, (ε) ]->  key : KEY ℓ
    available within (honestAbort n m k)

protocol bb84 := qlayer_secure on qc ; post_secure

claim bb84_secure :
  [ qc : QCHAN n, [ ab : AUTH (AliceMsg n m k ℓ t), [ ba : AUTHR (BobMsg n), vb : AUTHR Bool ] ] ]
    -[ bb84 ]->  key : KEY ℓ
```

and the theorem (`ACBB84/Proofs/Post.lean`):

```lean
theorem bb84_secure_from_assumptions (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hQI : ACQuantum.QIFacts) (hSamp : ACQuantum.SamplingBound) :
    bb84_secure.statement n m k ℓ t (bb84Eps m k ℓ t ν)
-- bb84Eps = 2^-t (authentication) + epsPA (privacy amplification) + 2·epsPE (parameter estimation)
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Where to read

| | Files |
|---|---|
| **Specification** | [`ACBB84/Specs.lean`](ACBB84/Specs.lean): resources (`KEY` first), protocols, claims; no proofs. `ACBB84/Algorithms.lean`: sifting, testing, hashing, the three messages, as plain Lean |
| **What is assumed** | [`../ac-quantum/ACQuantum/Assumptions.lean`](../ac-quantum/ACQuantum/Assumptions.lean): `QIFacts`, `SamplingBound`, each stated as in TL17 |
| **The headline proof** | [`ACBB84/Proofs/Post.lean`](ACBB84/Proofs/Post.lean): the chain of hybrids, each a file below |
| quantum layer | `Proofs/QLayer.lean` (`qlayer_secure_holds`, error `0`) |
| real world ↔ a run | `Proofs/PostRun.lean`, `Proofs/PostRunIdeal.lean` (error `0`) |
| correctness | `Proofs/PostCorrect.lean` (`2^-t`: authentication of the raw key) |
| to an entanglement-based run | `Proofs/PostEPR.lean` (error `0`) |
| secrecy | `Proofs/PostSecrecy.lean` (`epsPA + 2·epsPE`, from the hypotheses, through TL17's bound in `ac-quantum`) |
| availability | `Proofs/PostAvail.lean` (`post_available`: with nobody attacking, BB84 fails only if too few positions are sifted, `honestAbort`) |
| **Toys** (warm-ups) | `Toys/T1.lean` quantum one-time pad (`qotp_secure` stated, still open); `T2` conjugate coding; `T3` intercept-and-resend; `T4` + `Proofs/T4.lean` privacy amplification from the leftover hash lemma |

## Building

```
./build.sh        # diagnostics only
```

## Where it sits

```
ac-core  ←  ac-lang  ←  ac-classical  ←  ac-quantum
                          ↑       ↑           ↑
                       ac-otp  ac-schnorr   ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; a model package gives the language its
meaning (`ac-classical`: probability, `PMF`; `ac-quantum`: quantum channels, physlib); `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples. Each is its own repository; clone them side by side
(the `path`s in `lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
