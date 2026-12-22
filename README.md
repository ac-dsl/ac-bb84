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

What is built uses shared resources from [`ac-std`](../ac-std) (`KEY_ABORT`, `AUTH1`, `AUTH1_BA`,
`SEC_ABORT`) and reusable QKD primitives from [`ac-qkd`](../ac-qkd) (`QCHAN`, hashing, sifting,
privacy amplification):

```lean
claim qlayer_secure : [ qc : QCHAN n ]  -[ qlayer, 0 ]->  qm : QMEAS n

claim post_secure :
  [ qm : QMEAS n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ post, (ε) ]->  key : KEY_ABORT (Bits ℓ)
    available within (honestAbort n m k)

protocol bb84 := qlayer_secure on qc ; post_secure

claim bb84_secure :
  [ qc : QCHAN n, [ ab : AUTH1 (AliceMsg n m k ℓ t), [ ba : AUTH1_BA (BobMsg n), vb : AUTH1_BA Bool ] ] ]
    -[ bb84 ]->  key : KEY_ABORT (Bits ℓ)
```

and the headline theorems (`ACBB84/Proofs/Post.lean` and `ACBB84/Proofs/Compose.lean`):

```lean
theorem bb84_secure_from_assumptions (n m k ℓ t : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 2)
    (hQI : ACQuantum.QIFacts) (hSamp : ACQuantum.SamplingBound) :
    bb84_secure.statement n m k ℓ t (bb84Eps m k ℓ t ν)
-- bb84Eps = 2^-t (authentication) + epsPA (privacy amplification) + 2·epsPE (parameter estimation)
-- depends on axioms: [propext, Classical.choice, Quot.sound]

-- Composing BB84 directly with ac-otp's model-generic `otp_abort` builds `ACStd.SEC_ABORT (Bits ℓ)`:
theorem bb84_otp_secure_from_assumptions ...
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Where to read

| | Files |
|---|---|
| **Specification** | [`ACBB84/Specs.lean`](ACBB84/Specs.lean): `QMEAS`, `qlayer`, `post`, `bb84`, built on `ACStd.{KEY_ABORT, AUTH1, AUTH1_BA}` and `ACQKD.QCHAN`. `ACBB84/Algorithms.lean`: BB84 message formats & correctness lemmas (re-exporting `ACQKD.{Hashing, Sifting}`) |
| **What is assumed** | [`../ac-quantum/ACQuantum/Assumptions.lean`](../ac-quantum/ACQuantum/Assumptions.lean): `QIFacts`, `SamplingBound`, each stated as in TL17 |
| **The headline proofs** | [`ACBB84/Proofs/Post.lean`](ACBB84/Proofs/Post.lean) (`bb84_secure_from_assumptions`) and [`ACBB84/Proofs/Compose.lean`](ACBB84/Proofs/Compose.lean) (`bb84_otp_secure_from_assumptions`: BB84 + `ACOtp.Lang.otp_abort` → `ACStd.SEC_ABORT`) |
| quantum layer | `Proofs/QLayer.lean` (`qlayer_secure_holds`, error `0`) |
| flat `ACStd` bridges | `Proofs/Helpers.lean`, `Proofs/KeyHsys.lean` (zero-overhead `HSystem` equivalents for `ACStd.{AUTH1, AUTH1_BA, KEY_ABORT}` and `releaseKey`) |
| real world ↔ a run | `Proofs/PostRun.lean`, `Proofs/PostRunIdeal.lean` (error `0`) |
| correctness | `Proofs/PostCorrect.lean` (`2^-t`: authentication of the raw key) |
| to an entanglement-based run | `Proofs/PostEPR.lean` (error `0`) |
| secrecy | `Proofs/PostSecrecy.lean` (`epsPA + 2·epsPE`, from the hypotheses, through TL17's bound in `ac-quantum`) |
| availability | `Proofs/PostAvail.lean` (`post_available`: with nobody attacking, BB84 fails only if too few positions are sifted, `honestAbort`) |
| **Toys** (warm-ups) | `Toys/T1.lean` quantum one-time pad on `ACStd.KEY (Bool × Bool)` (`qotp_secure` stated, still open); `T2` conjugate coding; `T3` intercept-and-resend; `T4` + `Proofs/T4.lean` privacy amplification from the leftover hash lemma |

## Building

```
./build.sh        # fetches Mathlib & Physlib caches on first run, shows only diagnostics
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first — `physlib` (via `ac-quantum`) imports `Mathlib` in full, so without the
cache Lake will compile all of Mathlib from source.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).
