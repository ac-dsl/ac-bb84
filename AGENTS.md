# ac-bb84: BB84 and the toy protocols that lead to it

For agents picking up work on the AC stack. Working rules: `../ac-core/AGENTS.md` (§ Working on the
stack). The model is `../ac-quantum`. Plan: `../ac-quantum/plans/roadmap.md`; the run of 2026-11-05 is
reported in `../ac-quantum/plans/REPORT.md`.

## State

| File | What | Status |
|---|---|---|
| `ACBB84/Algorithms.lean` | sifting (the first `m + k` agreeing positions, `sift`), a uniform `k`-subset tested (`TestSet`, `testIdx`/`keyIdx`), the three messages (`aliceMsg`, `aliceKey`, `bobFinish`), hashing (plain Lean) | done (TL17's prepare-and-measure protocol, 2026-11-18); **proved**: an honest run accepts with equal keys (`honest_keys_agree`), aborts only if too few positions are sifted (`honest_abort_iff`); a hash with a uniform offset is uniform (`hash_offset_injective`); the hash is universal₂ (`hash_collisions`, over GF(2): half the rows kill a nonzero difference) |
| `ACBB84/Toys/T1.lean` | quantum one-time pad: spec + claim `qotp_secure` | spec fixed 2026-11-11 (one-shot channels, Bob decrypts only what arrived: the claim was false before); **proof not done** (needs `HomOn` leaves: the key is forgotten once the ciphertext is taken); `qotp_correct`, `qotp_secret` (the pad's two facts) proved |
| `ACBB84/Toys/T2.lean` | conjugate coding | proved (same basis: the bit; other basis: a fair coin) |
| `ACBB84/Toys/T3.lean` | intercept-and-resend, one qubit | proved (`guessed`, `missed`: error ½ when the basis is missed, so ¼ overall) |
| `ACBB84/Toys/T4.lean`, `ACBB84/Proofs/T4.lean` | privacy amplification against quantum side information: `PA` vs `PAU := PA with` a uniform key, `assumption pa_close` | **proved from the leftover hash lemma** (2026-11-18): `eps_le_of_lhl`, every distinguisher's advantage is at most `½·√(2^ℓ e^{-h}) + 2ε` if `h ≤ H^ε_min` of Alice's bits given Eve's qubits (`src`), with `LeftoverHash` a hypothesis; standard axioms, ≈109k heartbeats for the file. Route `Budget.ofReleaseFix` with the pinch of the seed (`pin`): Eve's steps spend nothing (`spend_eve`), `Get` closes the gap (`spend_get`, `rel_after`). The start (Gate G2): both releases at the start are one map `E` after the lemma's two states (`start₁`/`start₂`, the code evaluated once by `whiskerLeft_writeAll_actH`), so the gap is at most their distance (`gap_start_le`); their matrices are the lemma's cq states (`core₁_m`/`core₂_m`, ≈20k each, entrywise); the hash is universal₂ (`Algorithms` `hash_collisions`). Pitfall: the model's registers carry `Fintype.ofFinite`/`Classical.decEq`, so a term from `LeftoverHash` and one from the model differ in hidden instances: give `LeftoverHash` its types explicitly (else `whnf` timeout) and close by `convert … using 12` |
| `ACBB84/Specs.lean` | BB84: `KEY`, `QCHAN`, `AUTH`, `AUTHR`, `QMEAS`, blockers, protocols `qlayer` and `post`, claim `qlayer_secure` (statement) | elaborates (≈55 s). `post` is **three messages** (user, 2026-11-18, to match TL17): Bob's bases (`ba`), Alice's bases, test set, test bits, seeds and tag (`ab`), Bob's verdict (`vb : AUTHR Bool`); Alice keys only on an accepting verdict |
| `ACBB84/Proofs/QLayer.lean` | `qlayer_secure` | **proved** (2026-11-10; re-proved 2026-11-16 on footprint resources, standard axioms): one leaf per party (`hom_attach_of_ports` for Alice and Bob, `attach_hom_of_ports` for Eve), every leaf's map of states through one map `M` (read from the end, `readE`); availability one converter simulation (the claim's adapter is a relay). Heartbeats: leaves 22k/49k/60k (were 17k/24k/42k before footprints; codes unfolded once before the case split, `qlayer_unfold`; `bind` through `toProg_bind`), total ≈185k (was ≈131k); findings in `../ac-helpers/AGENTS.md` |
| `post_secure`, the pipeline `bb84`, `bb84_secure_of` | in `Specs.lean` | **elaborate; `bb84_secure_of` proved** (BB84 is secure if `qlayer_secure` and `post_secure` are) |
| the quantum-information assumptions | `../ac-quantum/ACQuantum/{Entropy,Assumptions}.lean` | **stated** (2026-11-11): `QIFacts` and `SamplingBound`, below; the support bound proved |
| `ACBB84/Proofs/PostReal.lean`, `PostIdeal.lean` | S1: each world of `post_secure` simulated by one fused system (`realHom`, `idealHom`) | **done** (2026-11-19, standard axioms, ≈7 s and ≈4 s): ac-helpers' fusion lemmas; the generated converters on sums of faces as hybrid converters (`aliceY`, `bobY`, `simY`) |
| `ACBB84/Proofs/PostCatch.lean` … `PostRun.lean` | S1: the catch-up simulation (eager ideal run) | **gate P1 passed** (2026-11-20): at every adversary port the fused step is the catch-up then the simulator's action (`EveWritten`; `qm.Put` through the catch-up's semantics over a trailing context, `PostPut`); KEY's honest ports commute with the catch-up (`PostHonest`); `PostEager`: `homOn_of_written`, the flags' order kept (`step_I`); **`PostRun`: the fused ideal system is simulated by the eager run (`eagerHom`, `eager_obs`, standard axioms)**. Next: the ideal world to `RUNe` under restrictions, then `RUNe` against the real protocol's shape |
| `post_secure`, `bb84_secure` | — | **in progress**: plan `plans/post_secure.md` (stages S0–S5, gates P1, P3b); S0 done; S1: worlds fused, catch-up at Eve's ports |

## Decisions (user, 2026-11-04)

- The two quantum-information theorems (an entropic uncertainty/sampling bound, the quantum leftover
  hash lemma) are assumed at first, as statements about primitives, never about BB84; proved later.
- The old repository assumed `REALKEYS ~[eps] IDEALKEYS`, a statement about the protocol's own run:
  that is exactly what is not done here (`bb84_tl` is gone; `post_secure` takes its error as a parameter).

## The assumptions (decided 2026-11-11, design in `../ac-quantum/plans/assumptions.md`)

`bb84_secure` is proved first from named assumptions, stated in physlib's vocabulary exactly as in Tomamichel &
Leverrier (arXiv:1506.08458, the paper `Specs.lean` cites): sub-normalized states, purified-distance smoothing.
They are hypotheses of the final theorem (never Lean `axiom`s), so a false one makes it vacuous, not inconsistent.
- **Assumed** (quantum, rest on fidelity theory physlib lacks), bundled as `ACQuantum.QIFacts`:
  - the entropic uncertainty relation (Prop. 4);
  - the leftover hash lemma (Prop. 9);
  - data processing (eq. 18);
  - the chain rule (eq. 19);
  - smoothing an unlikely event (Lemma 7);
  - restriction to an event (Lemma 10). It was meant to be proved, but its proof needs two fidelity facts from
    stage 3 (`../ac-quantum/plans/assumptions.md`).
- **Assumed, classical, marked apart**: the Serfling-type sampling bound (Lemma 6, `ACQuantum.SamplingBound`).
- **Proved**: max-entropy below the log of the support (Prop. 8's step, `ACQuantum.Hmax_diagonal_le`).

## Plan: towards a fully proved BB84 (2026-11-11)

Goal: `bb84_secure` with Lean's standard axioms only. Each stage ends with the stack green and the trust base smaller;
quantum-information results go upstream to physlib first and are consumed from there, classical ones to Mathlib.

1. **From assumptions** (now): definitions and statements (`ACQuantum`), `post_secure` from them (classical part by
   `by_coupling` and the embedding ι, quantum part through the assumptions, bridged by "trace distance bounds every
   distinguisher's advantage"), `bb84_secure` via `bb84_secure_of`. Also `qotp_secure` (T1: `HomOn` leaves).
2. **Serfling** (classical): Hoeffding–Serfling for sampling without replacement, in Mathlib's probability. Removes
   the classical assumption. Self-contained; a Mathlib contribution.
3. **The smooth-entropy toolkit** (physlib): generalized fidelity (Uhlmann, monotonicity under CPTP maps), the
   purified distance (a metric, contractive, extensions at equal distance, at least the trace distance: TL17
   eqs. 3–4); then data processing, the chain rule and Lemmas 7 and 10 follow. Removes four assumptions; the base
   for 4 and 5.
4. **Leftover hash lemma** (physlib): Renner's proof through the collision entropy (`H₂ ≥ H_min`), the
   two-universal family, and a Cauchy–Schwarz bound on the trace norm; then the smooth form (TL17 App. B).
   - **A Lean proof exists** (checked 2026-11-12): QCryptLean (github.com/maorbenshahar/QCryptLean, arXiv:2610.17286).
   - It is Apache-2.0, about 800 files, on Mathlib `v4.34.1` (ours is `v4.34.0`), and does not use physlib.
   - `InfoTheory/QuantumLHL/Main.lean` `SeedKey.traceDistanceGen_output_le_of_le_smoothMinEntropyOpt` is our
     `LeftoverHash` shape: for every `k ≤ H^ε_min`, the bound is `½·√(|Z|·2^{-k}) + 2ε`. It uses its own `CQState`,
     purified distance and `smoothMinEntropyOpt` (`ENNReal`).
   - Porting it, or bridging its definitions to ours, is the cheap route for this stage. It has no uncertainty
     relation; FVQKD (Rocq) has one.
5. **Entropic uncertainty relation** (physlib): the deepest (Tomamichel's thesis, Cor. 7.4; TL17 App. A), through
   the duality of min- and max-entropy and an operator inequality for the overlap `c`.

Order: 2 and 3 are independent and can run in parallel; 4 needs 3; 5 needs 3 and is the longest. A stage that turns
out to need a definition physlib would rather have otherwise (e.g. cq states as `MState`s, or `H_min` through
`D_max`) is the moment to agree it upstream before proving more.

## Pending

- (ac-lang Q2 is fixed; `plans/post_secure.repro.lean.txt` is kept only as history and can go.)
- Hybrid-world proofs: the route is settled and works (`Proofs/QLayer.lean`; notes in
  `../ac-quantum/plans/hybrid-proofs.md`). Next: `qotp_secure` (T1), then `post_secure`, whose adapter fans one `Flush`
  out to three components (classical code, not a relay: its availability needs reads cancelled through call frames,
  or no registers for `Unit` at classical ports). Eve's leaf theorem covers simulators without fields only.
- The adversary leaf splits each port on every field it could read (14 cases, ~2.5k each); splitting on the guards
  would roughly halve its 42k.

## Checking work

`./build.sh` here, then `../ac-core/scripts/stack.sh` (it does not list ac-quantum and ac-bb84: adding
them to the script is an ac-core change, to approve).
