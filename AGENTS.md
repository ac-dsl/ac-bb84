# ac-bb84: BB84 and the toy protocols that lead to it

For agents picking up work on the AC stack. Working rules: `../ac-core/AGENTS.md` (§ Working on the
stack). The model is `../ac-quantum`. Plan: `../ac-quantum/plans/roadmap.md`; the run of 2026-11-05 is
reported in `../ac-quantum/plans/REPORT.md`.

## State

| File | What | Status |
|---|---|---|
| `ACBB84/Algorithms.lean` | sifting, testing, hashing, `aliceFinish`/`bobFinish` (plain Lean) | done; **proved**: an honest run's test passes, Bob's raw key is Alice's, both finish with the same key (`honest_keys_agree`), it aborts only if too few positions are sifted (`honest_abort_iff`); a hash with a uniform offset is uniform (`hash_offset_injective`) |
| `ACBB84/Toys/T1.lean` | quantum one-time pad: spec + claim `qotp_secure` | spec and claim statement elaborate; **proof of the claim not done** (hybrid worlds are not covered by fusion); `qotp_correct`, `qotp_secret` (the pad's two facts) proved |
| `ACBB84/Toys/T2.lean` | conjugate coding | proved (same basis: the bit; other basis: a fair coin) |
| `ACBB84/Toys/T3.lean` | intercept-and-resend, one qubit | proved (`guessed`, `missed`: error ½ when the basis is missed, so ¼ overall) |
| `ACBB84/Specs.lean` | BB84: `KEY`, `QCHAN`, `AUTH`, `AUTHR`, `QMEAS`, blockers, protocols `qlayer` and `post`, claim `qlayer_secure` (statement) | elaborates |
| `post_secure`, the pipeline `bb84`, `bb84_secure_of` | in `Specs.lean` | **elaborate; `bb84_secure_of` proved** (BB84 is secure if `qlayer_secure` and `post_secure` are) |
| the two quantum-information assumptions, `bb84_secure` | — | **not started**: how to state them is open (below) |

## Decisions (user, 2026-11-04)

- The two quantum-information theorems (an entropic uncertainty/sampling bound, the quantum leftover
  hash lemma) are assumed at first, as statements about primitives, never about BB84; proved later.
- The old repository assumed `REALKEYS ~[eps] IDEALKEYS`, a statement about the protocol's own run:
  that is exactly what is not done here (`bb84_tl` is gone; `post_secure` takes its error as a parameter).

## Open: how to state the assumptions

A min-entropy bound is a statement about a *state*, not a resource. Options, to decide with the user:
(a) a "weak key" resource whose Eve face can only choose among distributions of min-entropy ≥ k, and
the leftover hash lemma as a construction claim from it; (b) assumptions as Props about `MState`s with
physlib's entropies (needs min-entropy and its smoothing, absent from physlib), used by a bridge lemma
from states to the AC error (trace distance ≥ advantage); (c) leave `post_secure`'s ε a parameter and
discharge it only in phase Q.

## Pending

- (ac-lang Q2 is fixed; `plans/post_secure.repro.lean.txt` is kept only as history and can go.)
- Hybrid-world proofs (plan and probes: `../ac-quantum/plans/hybrid-proofs.md`; the nesting is not the problem, a `cc`-normal-form theorem for hybrid leaves is missing): `Resource.Hom` between generated hybrid worlds, with a normaliser; the state map
  alone is between nested `toRes.State` types, and every port's step runs through the whole composite
  (probe: `ACQuantum/plans`, report M5). A tool for resources with one quantum cell is the missing piece.

## Checking work

`./build.sh` here, then `../ac-core/scripts/stack.sh` (it does not list ac-quantum and ac-bb84: adding
them to the script is an ac-core change, to approve).
