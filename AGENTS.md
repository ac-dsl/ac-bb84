# ac-bb84: BB84 and the toy protocols that lead to it

For agents picking up work on the AC stack. Working rules: `../ac-core/AGENTS.md` (§ Working on the
stack). The model is `../ac-quantum`. `plans/` was dropped here in `46d93f1` and in ac-quantum in
`2cd9a54`; a plan named below is read with `git show <commit>~1:plans/X.md` in its repository.

## State

| File | What | Status |
|---|---|---|
| `ACBB84/Algorithms.lean` | sifting (the first `m + k` agreeing positions, `sift`), a uniform `k`-subset tested (`TestSet`, `testIdx`/`keyIdx`), the three messages (`aliceMsg`, `aliceKey`, `bobFinish`), hashing (plain Lean) | done (TL17's prepare-and-measure protocol, 2026-11-18); **proved**: an honest run accepts with equal keys (`honest_keys_agree`), aborts only if too few positions are sifted (`honest_abort_iff`); a hash with a uniform offset is uniform (`hash_offset_injective`); the hash is universal₂ (`hash_collisions`, over GF(2): half the rows kill a nonzero difference) |
| `ACBB84/Toys/T1.lean` | quantum one-time pad: spec + claim `qotp_secure` | spec fixed 2026-11-11 (one-shot channels, Bob decrypts only what arrived); `qotp_correct`, `qotp_secret` proved; `qotp_secure` still open (`HomOn` leaves) |
| `ACBB84/Toys/T2.lean` | conjugate coding | proved (same basis: the bit; other basis: a fair coin) |
| `ACBB84/Toys/T3.lean` | intercept-and-resend, one qubit | proved (`guessed`, `missed`: error ½ when the basis is missed, so ¼ overall) |
| `ACBB84/Toys/T4.lean`, `ACBB84/Proofs/T4.lean` | privacy amplification against quantum side information: `PA` vs `PAU := PA with` a uniform key, `assumption pa_close` | **proved unconditionally** (`pa_close_holds`, discharging `LeftoverHash` via `ACQuantum.leftoverHash_holds`, standard axioms) |
| `ACBB84/Specs.lean` | BB84: `KEY`, `QCHAN`, `AUTH`, `AUTHR`, `QMEAS`, blockers, protocols `qlayer` and `post`, claims `qlayer_secure`, `post_secure`, pipeline `bb84`, `bb84_secure_of` | done (`post` is three messages matching TL17) |
| `ACBB84/Proofs/QLayer.lean` | `qlayer_secure` | **proved** (`qlayer_secure_holds`, `0` error, standard axioms) |
| `ACBB84/Proofs/Helpers.lean` | shared BB84 proof helpers (hybrid fusion, register/matrix lemmas) | done |
| `ACBB84/Proofs/PostRun.lean` | `Real ↔ RUN .real` (`obs_real_eq_run`, `0` error) | **proved** (standard axioms) |
| `ACBB84/Proofs/PostRunIdeal.lean` | `RUN .ideal ↔ Ideal` (`obs_ideal_eq_run`, `0` error) | **proved** (standard axioms) |
| `ACBB84/Proofs/PostCorrect.lean` | `RUN .real ≈[2^{-t}] RUN .mid` (`dist_run_real_mid`) | **proved** (standard axioms) |
| `ACBB84/Proofs/PostEPR.lean` | `RUN .mid ↔ EPRRun .mid` and `RUN .ideal ↔ EPRRun .ideal` (`obs_run_eq_epr`, `0` error) | **proved** (standard axioms) |
| `ACBB84/Proofs/PostSecrecy.lean` | `EPRRun .mid ≈[ε_pa + 2·ε_pe] EPRRun .ideal` (`dist_epr_mid_ideal`) | **proved** (from `QIFacts`, `SamplingBound`, standard axioms) |
| `ACBB84/Proofs/PostAvail.lean` | `post_available` (`honestAbort n m k`) | **proved** (standard axioms) |
| `ACBB84/Proofs/Post.lean` | `post_secure_of`, `bb84_secure_from_assumptions` | **proved from `UncertaintyRelation` only** (6 of 7 assumptions discharged; `#guard_msgs` verified: `[propext, Classical.choice, Quot.sound]`) |
| `ACBB84/Proofs/Compose.lean` | `bb84_otp_secure_from_assumptions` | **proved from `UncertaintyRelation` only** (BB84 + OTP → `SEC_ABORT`, `#guard_msgs` verified: `[propext, Classical.choice, Quot.sound]`) |
| the quantum-information assumptions | `../ac-quantum/ACQuantum/{Entropy,Assumptions,Sampling,Smoothing,PurifiedDist,LeftoverHash,SmoothToolkit,TL17}.lean` | `SamplingBound`, `SmoothingEvent`, `LeftoverHash`, `DataProcessing`, `ChainRule`, `RestrictEvent` **proved unconditionally**; only `UncertaintyRelation` remains |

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

- `qotp_secure` (`ACBB84/Toys/T1.lean`): still open (`HomOn` leaves).
- Discharging the sole remaining hypothesis `ACQuantum.UncertaintyRelation` (stage 5 above; stages 2–4 are done in `../ac-quantum`).

## Checking work

`./build.sh` here, then `../ac-core/scripts/stack.sh`.
