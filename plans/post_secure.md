# post_secure: BB84's post-processing, proved from the named assumptions

## Context

`bb84_secure` follows from `qlayer_secure` (proved) and `post_secure` (`ac-bb84/ACBB84/Specs.lean`, statement only).
T4 (privacy amplification against quantum side information) is now proved from `LeftoverHash` (`Proofs/T4.lean`,
≈109k). `post_secure` is the rest of Tomamichel–Leverrier (TL17, arXiv:1506.08458) inside an adaptive, composable
world: Eve schedules everything, and the simulator `sim` replays BB84 on its own resources, catching up lazily.

The old repository (`old/AC_BB84/AcBB84/Proofs/Post/`, ≈6k lines) only proved the *structural* half. It assumed the
protocol-level closeness `REALKEYS ~ IDEALKEYS` (exactly what we no longer do) and still needed `maxHeartbeats 0`
109 times. Its costly part was the lazy simulator: `normS`, `bobCache`, ten ports × steps × invariants. So cost
control is a first-class goal here. Every stage has a measured gate, and nothing is built at scale before a
one-port probe meets its budget.

Decided (user, 2026-11-18): **align the spec with TL17**. The test set becomes a uniform `k`-subset of the first
`m + k` sifted positions, and the other `m` are the raw key. `SamplingBound` (TL17 Lemma 6) then applies as
stated. We keep error *detection*: a test fails on any error, and there is no error correction (`r = 0`).

## Target theorem

```
post_secure_of (hQI : QIFacts) (hS : SamplingBound) {ν εs h …} (hν : 0 < ν) (hν2 : ν ≤ 1/2) … 
  (hε : εpe ν + εpa ν + 2^{-t} ≤ ε) : post_secure.statement n m ℓ t ε
```
- `εpe ν = 2·exp(−m k² ν² / ((m+k)(k+1)))` (nats as in `Assumptions.lean`).
- `εpa ν = ½·√(2^ℓ · 2^t · e^{−m(log 2 − h(ν))})`, where `log(1/c̄) = log 2` for BB84 bases.
- `2^{-t}` is the correctness term (the tag), proved from `hash_collisions`.
- `hν2 : ν ≤ 1/2` is needed by G5.
- Case split: if `Pr[pass] ≤ ε_TL²` the gap is trivially `≤ 2·Pr[pass] ≤ 2εpe`. The assumptions need `ε < √tr`.
- The constants are rederived from our `QIFacts`/`SamplingBound`, not quoted from TL17:
  `εpe = 2·ε_TL`, `ε_TL = exp(−m k² ν² / ((m+k)(k+1)))`, and `SamplingBound` gives `ε_TL²`.
- The error is a parameter of the claim, as now; the theorem gives the condition under which it holds.

## Stages (each ends green, measured, committed; gates are stop-and-report points)

### S0 · Spec and algorithms aligned with TL17 (small)
- `Algorithms.lean`:
  - test sets become `TestSet m k := {π : Finset (Fin (m+k)) // π.card = k}`;
  - `siftedPositions` gives the first `m + k` positions where the bases agree;
  - `rawKey` takes the positions outside `π`, `passes` the positions in `π`;
  - Bob's message carries `π`.
- `honestAbort` becomes "fewer than `m + k` sifted". The honest facts are re-proved: `honest_keys_agree` and
  `honest_abort_iff`.
- `Specs.lean`: Bob draws `π` uniformly, and `sim` mirrors the change. The bound in the claims' docs follows TL17.
- Verify: `./build.sh`, `bb84_secure_of` still elaborates, and `qlayer_secure` is untouched.

### S1 · One fused run, two key sources (exact; the old repo's cost centre)
- Define one hybrid resource `RUN κ`: the post-processing converters fused with `QMEAS`, `AUTH`, `AUTHR` and the key
  bookkeeping, with three key sources `κ ∈ {real, mid, ideal}`:
  - `real`: Alice gets `hash pa rA` and Bob gets what `bobFinish` gives;
  - `mid`: Bob gets Alice's key whenever he accepts;
  - `ideal`: one uniform key for both, drawn lazily at the first release.
- Prove `real world ≡ RUN real` by one `Resource.Hom` per party (the `qlayer_secure` route: `hom_attach_of_ports`,
  code evaluated once, `toProg_bind`).
- Prove `sim ⋈ KEY ≡ RUN ideal` by a Hom whose state map **catches up**: it performs what `KEY`'s pending flags say
  Alice and Bob did. Lazy and eager agree because Eve sees nothing until she acts, and `sim` catches up first.
- **Gate P1 (probe first):** one port (`ba.Deliver`, the richest) of the catch-up Hom, on footprints. Budget: ≤ 60k
  for the port and no heartbeat overrides. If it misses, stop and report the profile before building the other nine.

### S2 · Correctness: `RUN real` → `RUN mid`, error `2^{-t}` (T4 pattern, classical event)
- Budget: the gap of releasing Bob's own key versus Alice's. It opens only at Alice's finish, when the tag is
  computed.
- `au` is drawn independently and Bob's raw key is fixed before `au` is sent, so the gap is at most
  `Pr[rA ≠ rB ∧ hash au rA = hash au rB] ≤ 2^{-t}`, by `hash_collisions` (already proved).
- Reuse: `Budget.ofRelease`/`ofReleaseFix` (`ac-quantum/ACQuantum/ReleaseGap.lean`), `actH_comm`/`spend_eve`-style
  lemmas, `actH_seq`/`actH_release` (`ac-helpers/ACHelpers/Target/Seq.lean`).

### S3 · Secrecy: `RUN mid` → `RUN ideal`, error `εpe + εpa` (TL17 Prop. 11, the mathematics)
- **S3a · Source replacement** (exact, quantum). Alice's `x` uniform, `θ` uniform and `prepBB84 x θ` equal EPR pairs
  with Alice measuring her halves in `θ` *when she needs `x`* (her finish), and Eve gets the other halves.
  - Proved per qubit (the T2/T3 algebra), then n-fold.
  - Then a Hom whose state map measures Alice's halves: virtual → real.
- **S3b · The switch lemma**, applied once at Bob's measurement (not a per-branch claim at Alice's finish; the
  design note below rejects that).
  - Data: `A` = Alice's `n` virtual halves; `B` = Bob's `n`-qubit input; `E` = everything else (QMEAS wire, Eve's
    memory, transcript).
  - Input: any `ρ_ABE ≥ 0`, `tr ρ ≤ 1`. Pre-measurement: the uncertainty relation needs Bob's system still quantum.
  - State at Bob's measurement: `σ = Σ u(θ,θ',π,pa,au)|θ,θ',π,pa,au⟩⟨·| ⊗ Σ_y |y⟩⟨y| ⊗ tr_B[(1⊗P^{θ'}_y)ρ]`,
    `u` the uniform product.
  - Completion `C_κ` (`κ ∈ {mid, ideal}`): measure `A` in `θ` → `x`; `M = aliceMsg x θ π pa au θ'`;
    `v = (bobFinish y θ' M).1`; output `E ⊗ θ' ⊗ M ⊗ v ⊗ K`, with `K = if v then aliceKey … else ⊥` (mid) or
    uniform `U` (ideal); trace out `x`, `y`, unrevealed seeds.
  - Claim: `‖C_mid(σ) − C_ideal(σ)‖₁ ≤ 2(εpe ν + εpa ν)·tr ρ`.
  - Linear in `ρ`, so phase 1's per-branch use follows by scaling.
  - Phase 2 covers arbitrary `ρ_ABE` (Eve may take Alice's qubits late): do not add a "maximally mixed `A`"
    hypothesis.
  - The chain, TL17's:
  - uncertainty relation (`c̄ = ½`);
  - sampling bound (zero test errors ⇒ fewer than `mν` key errors, except with probability `εpe`) with
    `SmoothingEvent` and `RestrictEvent`;
  - `Hmax_diagonal_le` (the support ⇒ `m·h(ν)`);
  - `ChainRule` (the tag's `t` bits; Bob's message is classical);
  - `DataProcessing`;
  - `LeftoverHash`, reusing T4's `start`/`core` technique (`ACBB84/Proofs/T4.lean`: one map `E` after two cq states,
    `core_m` by entries).
- **Gate P3a (probe):** the one-qubit EPR identity plus the n-fold lift.
- **Gate P3b (probe):** a written-out TL17 inequality chain against our `Entropy.lean` definitions, as a Lean
  statement with `sorry`s per step. It checks that the assumptions compose as stated, before any protocol work.
  - Risk: a mismatch between `cq`/`reindex` shapes and what the chain needs.
  - If a statement in `Assumptions.lean` turns out unusable as written, stop and report: it is a hypothesis of the
    final theorem.

### S4 · Availability within `honestAbort` (classical-heavy)
- With the blockers (`forwardM`, `deliver`, `deliverR`, `release`), an honest run gives both parties the same key
  unless fewer than `m + k` positions are sifted.
- This is a Hom/coupling argument with matching-basis measurement facts (`prep_meas_same`, `honest_keys_agree`).

### S5 · Assembly
- `post_secure_of`, then `bb84_secure` from the assumptions via `bb84_secure_of`; `#print axioms` gives the
  standard three.

## Order and why
1. S0, then gates P3b and P1. The two probes go first: P3b is the mathematical risk and P1 the cost risk (the old
   pain point). Each reports measurements before scaling.
2. Then S3a, S1, S2, S3b, S4, S5.
3. Each stage updates `ac-bb84/AGENTS.md` (state table), and `ac-helpers`/`ac-quantum` notes for generic lemmas.
   Generic lemmas go to the package they belong to (fold first, AGENTS rule 7).

## Cost rules (from T4 and the qlayer leaves)
- Footprint resources; evaluate the codes once (`whiskerLeft_writeAll_actH`, `HRes.whiskerLeft_writeAll_step`). No
  hand unsealing, no `maxHeartbeats 0`.
- Build only via `build.sh`. Measure each declaration with `#count_heartbeats in` (scratch copy) and record it in
  the AGENTS table.
- Matrix identities only on small cores, as T4 does. When model terms meet assumption terms, give explicit types
  (the `Fintype.ofFinite`/`Classical.decEq` pitfall).

## Verification
- `./build.sh` in ac-bb84 and ac-quantum, `../ac-core/scripts/stack.sh` after ac-helpers changes.
- `#print axioms ACBB84.post_secure_of`.
- The per-stage heartbeat table, recorded in `ac-bb84/AGENTS.md`.

## Design note (2026-11-18): TL17's one-shot bound in an adaptive world (for S2/S3)

T4's budget (`Budget.ofRelease`: the gap if the key were released *now*, never increasing) does not carry over.
Here the secrecy rests on a test that happens later, after Eve's attack. So the release-now gap *grows*:
- Eve's `Take`/`Put` increase it;
- Alice's announcements (θ, π, test bits, tag) increase it.

A budget whose gap may never increase can't track that.

A per-branch bound also fails. If Eve post-selects on a public-information-dependent outcome (e.g. "my guess of the
key is right"), a branch can have gap ≫ 2ε × its weight. Only the gap of the joint state is bounded by TL17.

**Two-phase potential.** It splits on the classical flag `measured` (Bob has measured):
- **Before Bob measures:** `μ(σ) = 2ε · tr σ`.
  - Nothing public depends on the secrets yet: KEY's `Look` flags are timing only, and Bob sends θ' after measuring.
  - So a branch of Eve's, renormalized, is again a valid attack. TL17 holds per branch, which is what the
    branch rule needs.
  - Not-yet-taken qubits count as Eve's: QMEAS lets her `Take` Alice's qubits late, so they are in the channel she
    controls.
  - This holds in phase 2 and before Alice prepares too (QMEAS `put` has no `prepared` guard). In the virtual
    model the EPR pairs exist from initialisation, `Prepare` only moves `B` halves into QMEAS, and the completion
    keeps the wire on Eve's side, discarding only private registers (`x`, `y`, unrevealed seeds, Bob's key).
  - `comm_le` details: the completion map outputs the public flags as before it ran (Eve's `ab.Read` before Alice
    answers is `none`); `RUN κ` should cache the key at the first release.
- **After Bob measures:** `μ(σ)` = the gap of *completing the protocol honestly and releasing*. Completing means Alice
  answers, Bob judges, the key is released if he accepts.
  - Every later step either commutes with the completion or is part of it: Eve's reads and deliveries, Eve's own
    processing, the honest steps. So `μ` never increases (`releaseGap_comm_le` and `releaseGap_map`/`_branch`
    apply).
  - The release step spends at most `μ`.
- **The switch, at Bob's measurement:** the completion gap of the state just after the measurement is at most
  `2ε · tr σ`. This is TL17's statement for the attack "whatever Eve did so far", normalized: the only quantum fact
  needed, and the target of S3b.

To build: a generic `Budget.ofPhases` in `ACQuantum/ReleaseGap.lean`, a budget split by a classical flag, with a
linear first phase and a release-gap second phase. S2 (correctness, `2^{-t}`) uses the same shape: before Alice
answers, `2^{-t} · tr σ`; after, the gap of completing with Bob's own key versus Alice's.

## Gate P3b result (2026-11-18): passed

Probe `plans/tl17_chain.probe.lean.txt` (compile it as `ACQuantum/ProbeChain.lean` in ac-quantum). TL17's chain is written over abstract cq
states with the real `QIFacts` statements:
- the uncertainty relation, then data processing on Bob's side (`hmin_ge`);
- smoothing an unlikely event, with the support bound (`hmax_le`);
- the chain rule for the tag (`hmin_tag`);
- the move into the leftover hash lemma's `cq` form (`behind_cq`).

Every application typechecks against the statements as written, and the `EReal` arithmetic between steps closes
(`EReal.sub_le_of_le_add'`, `EReal.sub_le_sub`). No assumption needs changing.

Glue lemmas found missing (all generic, for `ac-quantum`):
- **G0** purified-distance symmetry for sub-normalized states: `SmoothingEvent` bounds `purifiedDist (cq ρ) ρ̃`,
  while `ball` needs `purifiedDist ρ̃ ρ`. physlib's `MState.fidelity_symm` is sorry-free and uses only positivity,
  so it adapts.
- **G1** `SmoothingEvent` takes an event on the block index, while the sampling event lives on `(x, y)` of a
  classical state. This needs `cq` with `1 × 1` blocks equal to `diagonal`, and reindex-invariance of
  `purifiedDist`, `ball` and `Hmax`.
- **G2** measuring then tracing out keeps sub-normalization and the trace (`postMeas_traceLeft_sub`).
- **G4** `behind_cq`: the chain rule's output is the `cq` form `LeftoverHash` takes.
- **G5** classical: `∑_{λ ≤ mν} C(m, λ) ≤ e^{m h(ν)}` for `ν ≤ ½`.

Seeds independent of everything else enter the side information by data processing, since appending an independent
register is a channel. Restriction to Bob's tag check uses `RestrictEvent`'s second form (Bob's raw key
forgotten).

## Gate P1 result (2026-11-18): blocked on infrastructure, not on cost

The one-port probe cannot be written yet. The two worlds of `post_secure` exceed what the `qlayer_secure` tooling
covers in three ways:

1. **The simulator brings its own resources and holds fields.** `post_secure.sim` is one converter over `KEY.E`
   plus full copies of `qm`, `ab`, `ba` and `vb`, with 15 fields: the honest parties' secrets and the progress flags.
   - `attach_hom_of_ports` (the Eve leaf) assumes a simulator without fields.
   - Running the simulator against its resources (`QCode.interp`) needs them as one `HRes`, and there is no
     `HRes` for a pair of resources.
2. **The map between the worlds must measure.** The ideal world is lazy: the simulator catches up on Alice's and
   Bob's moves only when Eve acts. The map from the ideal state to the real one must perform pending moves, and
   Bob's is a measurement whose outcome is his classical field `y`. Leaf maps (`leafMap`) only read fields, map
   quantum fields, and write fields computed from the values read. A measurement outcome cannot reach a classical
   field.
3. **The map is global.** It reads the simulator's fields, which live on Eve's side, and writes the honest
   parties' fields. `ofLeaves` can carry the simulator's state along the honest leaf, so this part fits the leaves;
   points 1 and 2 do not.

The equivalence itself checks out by hand, port by port: Eve never sees the lag, since the simulator catches up
before every action of hers. One spec fix was needed for an exact map. The honest converters cached their finished
keys (`finalA`, `finalB`), which the ideal world keeps no record of. They now recompute from the delivered messages
(`cfe5a35`).

**Infrastructure needed (generic, `ac-helpers`, proof packaging only):**
- `HRes.pair`: two hybrid resources as one (fields and quantum fields concatenated, masks padded with `none` and
  `false`), with an isomorphism to the core's pair. The work is footprint steps on appended field lists versus the
  step on one side, tensored with the identity.
- `HConv.over`: a converter absorbed into a hybrid resource (fields `Y.Ts ++ X.Ts`, handler `Y.handle` interpreted
  in `X`, whole footprint), with an isomorphism to `attach`.
- `HRes.hom_of_ports`: a `Resource.Hom` between two hybrid resources, from one `QCode` equation per port and
  question. The map of states is given **as code**, so it may measure and write fields from outcomes.

With these, each world is one `HRes` and S1's simulation is one QCode equation per port, no leaves. P1's cost
probe then runs on `ba.Deliver`.

## Gate P1, continued (2026-11-19): infrastructure built, worlds fused

The three missing pieces are built, generically, in ac-helpers (see its AGENTS, "Hybrid fusion"): two hybrid resources
as one (`parW`), a converter absorbed into a system (`stackW`, `besideW`), and simulations proved from code-level port
equations with any map of states, measurements included (`hom_of_written`). Both worlds of `post_secure` are fused:
`Proofs/PostReal.lean` (`realHom`, ≈7 s) and `Proofs/PostIdeal.lean` (`idealHom`, ≈4 s), standard axioms.

Next: the eager ideal run (the real protocol with a shared uniform key released as KEY releases it; a proof-only
protocol in the DSL, fused the same way), then the catch-up simulation from the fused ideal world, one port first
(`ba.Deliver`), measured.

## Gate P1 passed (2026-11-20): the catch-up, port by port

`Proofs/PostCatch.lean`. The eager ideal run is the fused ideal system `Fs` with the simulator's catch-up `Cm` done
after each step. `Cm` reads the fields and runs the simulator's look and catch-up (`lookCatch`), its questions answered
by KEY and the copies (`ccF`, `kC`). At an adversary port the eager step is the simulator's **action** alone
(`simAct`: what follows its catch-up; `simE`, `Fs'`): the run has already caught up, so no idempotence of `Cm` is
needed there.
- Port fact (`EveWritten`): from the fields written, `Fs`'s step is `Cm`'s, then `Fs'`'s. The handler is its catch-up
  bound to its action (`lookCatch_bind`; the generated handler unfolded once, by name). The port codes then agree after
  `interpW_bind`, `rename_bind`, `split_append`; only identity casts between unit contexts differ.
- Measured: `ba.Deliver` 30.1k (budget 60k); all eight ports whose question and quantum input are empty 28–31k each,
  one tactic (`eve_written`).
- Pitfalls: `(simY ..).Ts` is `sim.Fields` only by unfolding `simY`, and `rw`/`simp` check motives reducibly, so a
  value of one type passed where the other is expected blocks every rewrite near it (`change … at u`, `dsimp only
  [simY]`). `Fs'` must reuse `Fs`'s fields and initial state syntactically (`WRes.ofCode Fs.Ts Fs.qf Fs.init …`):
  comparing `besideRW … simE` with `besideRW … simY` by unification unfolds the handlers. Casts under binders: `erw`
  pointwise through `eval_toProg_congr` (`comp_eval_congr`); `simp` cannot see that the contexts agree.

Next:
1. `qm.Put`. Its catch-up carries the qubits in (`askQ [] [Qubits n] []`), so `catchK` needs a trailing context, and
   a frame lemma is needed: the fused catch-up with a context riding behind is the catch-up beside it.
2. The honest ports (KEY's: `A.Start`, `B.Start`, `A.Get`, `B.Get`). The eager step is `Fs`'s, then `Cm`. KEY's
   handler touches only KEY's fields and answers from `startedX`, `forX`, `key`, which the look leaves alone. So, from
   the fields written, the port reduces to **one property of the catch-up, for all four ports**: with `F` the flags
   pending and `g` the one the port sets, catching up on `F ∪ {g}` equals catching up on `F`, then on `{g}`.
   - The catch-up is four guarded blocks in a fixed order: `sA` (Alice prepares: `QMEAS.A Prepare`), `sB` (Bob
     measures: `QMEAS.B Measure`, then `ba.Send`), `gA` (Alice answers: `ab.Send`, needs `baDone`), `gB` (Bob judges:
     `vb.Send`, needs `abDone`). Moving `g`'s block after the blocks of `F` that follow it in this order:
     - against blocks on other resources: they commute (pairs; `run_par_embedR`, `known_beside`);
     - `sA` against `sB`: `Prepare` and `Measure` act on disjoint parts of QMEAS (footprints, `actH_comm`);
     - `sB` against `gA`/`gB`, and `gA` against `gB`: one of the two is a no-op, by the invariant
       `judged → abDone → answered → baDone → measured` on the simulator's fields;
     - `g ∈ F` (a repeated call): the guards make the second block a no-op, except `sB` when `Measure` found nothing
       (`measured` stays false). That needs `Measure` with nothing delivered to answer `none` and change nothing.
   - The invariant is preserved by every step: Eve's tails set `baDone` only if `measured` and `abDone` only if
     `answered`; the catch-up sets `answered` only if `baDone` and `judged` only if `abDone`. So the simulation is a
     `HomOn` (or a Hom from the fused system restricted to its reachable states).
3. Assemble the `Resource.Hom` `Fs → RUNe` (`hom_of_written` with `k := kC`).

## S1, honest ports: design as built (2026-11-20, `Proofs/PostKnown.lean`)

Kept the fused route (`Fs`, `Cm`, `EveWritten`): `hom_of_written` absorbs pinches, which an unfused (program-level,
`Resource.Hom.ofProg`) route would not (hybrid steps pinch only their footprint).
- **Known steps on fused systems without unfolding fused code.** A fused step from written fields is the simulated
  system's step from the split fields, then a left inverse of the split (`WRes.step_of_hom`, `gJoin`,
  `gJoin_written`). So `Known` (answer and fields after, from fields written) lifts through pairs, relabellings,
  `parW` and the converter-beside fusion (`Known.par_inl/inr`, `restrict`, `parW_inl/inr`, `besideRW_inl`), each
  layer a one-liner; single-resource steps are one unfolding each (`prep_stepQ`, `sendA/B_step`, `measNone_step`,
  KEY's `startA/B_step`, `getA/B_step`). Measured: 2–9k per lemma.
- **Bob's measurement**: on `Xs` its code is a fixed measuring code `measC`, then the fields with `measured` set
  (`meas_code`, syntactic); run against a resource, a question whose step branches over code is that code, then the
  rest (`run_askQ_branch`).
- **Done (2026-11-20)**: the catch-up's effect is a Lean value (`CRes`, `CU`, `Proofs/PostSem.lean`), proved against
  KEY and its copies block by block (`sem_blkA/B/GA/GB`, `sem_catch`); the catch-up map on written fields is that
  effect run on (`kC_sem`, 11k). The blocks commute and are idempotent (`Proofs/PostCU.lean`), so catching up on one
  more move is catching up after (`CU_sA`, `CU_gA`, `CU_gB`; `CU_sB` needs `abDone → measured`). At KEY's four honest
  ports the eager step commutes with the catch-up from the fields written (`Proofs/PostHonest.lean`,
  `honest_startA/startB/getA/getB`, via the leafwise reading `DenL`).
  Pitfalls: terms equal only up to unfolding (`(Fs ..).Ts` against the expanded lists, `[] ++ᶜ Γ` against `Γ`,
  `(simY ..).Ts` against `sim.Fields`) make `rw` motives fail and `exact` slow or recursive; give helper maps a
  declared type (`jF`, `gF`, `wF` as `def`s) and state lemmas in the goal's own syntax. A term-mode proof can pass
  the elaborator cheaply and still take minutes in the kernel (`debug.skipKernelTC` locates it); proving the same
  step through the `Known` lifting instead was instant.
- **Next (was)**: the catch-up's semantics as a pure Lean function `CU` (a result: fields after, or one branch over Bob's
  outcome), proved once against `Xs` (cases on the four guards and on QMEAS's `ready`/`measured`); then each honest
  port is a Lean identity about `CU` (`F ∪ {g}` versus `F`, then `{g}`), with the invariant
  `judged → abDone → answered → baDone → measured` only where Bob's measurement meets his verdict.
- **Remaining for the catch-up simulation**: a written-state `HomOn` builder (`homOn_of_written`, normaliser forcing
  the invariant on the simulator's fields); `step_I` at every port (honest: KEY's steps keep the simulator's fields;
  adversary: the catch-up and the simulator's actions keep the invariant); `qm.Put`'s `EveWritten`; assembly. Then
  the eager run against `RUN ideal` (the real protocol's shape).

## S1, eager simulation: progress (2026-11-20, `Proofs/PostEager.lean`)

- Done: `homOn_of_written` (a `HomOn` from written fields, up to a normaliser `N`); `normV` (the simulator's flags
  forced into run order: `bD := bD && ms`, `an := an && bD`, `aD := aD && an`), `NF` on the fused fields;
  `step_I` at KEY's four honest ports (`stepI_honest`: `carryCode` leaves the simulator's fields alone) and at the eight
  adversary ports with empty input (`stepI_*`: catch-up blocks and actions keep the order, `Closed`/`ClosedP`).
- **`qm.Put`** (input: Eve's qubits). Its handler is the same catch-up with the qubits as the trailing context of every
  question (`askQ [] [Qubits n] []` instead of `askQ [] [] []`). A structural frame lemma (framed code runs as the code
  whiskered) needs braided coherence at every `callAt`/`case` (no tactic: `monoidal` is not braided). Route taken:
  generalise the catch-up's *semantics* over the trailing context `Θ`:
  1. `run_askQ_of_known`/`run_askQ_branch` for `askQ [] Θ []` (the braid of the question past `ctx Θ` meets a written
     question `qi : 𝟙 ⟶ In`, so it cancels against unit braidings; the branch's code runs extended by `Θ`,
     `eval_extend`);
  2. blocks, `Interp`, `sem_*`, `kC_sem` over `Θ` (old uses at `Θ := QFields = []`), `catchK`/`lookCatch` over `Θ`;
  3. `EveWritten` at `qm.Put`: both sides through `Interp` (`Θ = [Qubits n]` against `In ◁` the `Θ = []` one), by
     induction on the result (`det`: written fields; `br`: `whiskerLeft_eq_braiding` and `eval_extend`).
- Then `hstep` at every port (adversary: `EveWritten`; honest: `honest_*`), assembly.
- **Done (2026-11-20, later)**: steps 1–2 above (`run_askQ_knownΘ`/`run_askQ_branchΘ` in `PostKnown`; PostSem over `Θ`,
  `Br`/`Br_nil`, `sem_blocks`); `Proofs/PostPut.lean`: `simAct` at Put is now the put alone; `lookBlocks Θ`,
  `put_handler` (the generated handler is `lookBlocks [Qubits n]` then the put), `sem_lookBlocks`, and the semantic
  frame `Fr Θ := β ≫ (λ⁻¹ ▷ ctx Θ)`, `Br_frame`, `Interp_frame` (a result run on with `Θ` behind is the result with
  nothing behind, beside `Θ`, when its leaves are).
- **Remaining for `EveWritten` at Put** (state it for `u = append v (xsOf vv vb va vq kf)`, then all `u` by
  `Vals.append_split`):
  - LHS to run level: `WRes.step_of_hom` with `Hs` (as `Known.besideRW_inl` does through `Known.fused`), then the
    attached converter's step from written fields as the handler run against `Xs.right` (look in ac-helpers
    `hom_attach_of_portsW`'s proof / `LeafE`); or fused-level via ac-helpers `stack_ports` (eval of `stackHandle`
    = `eqToHom ≫ eval(interpW … leafFinRW)`) and `run_toProg_interpW` backwards. Then `put_handler`,
    `QCode.rename_bind`, `toProg_bind`, `sem_lookBlocks`.
  - Generalise `Interp_frame` with a post-map `N` on the `Θ` side (`Interp Θ r κ' ≫ N = Fr ≫ (Interp QF r κ ▷ Θ) ≫ M`;
    `br` by `eval_toProg_comp` into `Br`), with `M := (gJoin ▷ Θ) ≫ braid ≫ Fs'.step (inr Put)`.
  - RHS: `kC_sem`, `whiskerLeft_eq_braiding`; leaves (`H`): `Fs'` from written fields by the same bridge (a `Hom` for
    `Fs'` like `Hs`, `besideR_hom_init` with `simE`), `gJoin_append'`.
- **Done (2026-11-20, evening): `EveWritten` at `qm.Put`** (`eve_qmPut`, standard axioms). Route as built:
  `eval_stackHandle_run` (generic: a stacked adversary port from written fields is the handler run against the system,
  then `gJoin`; from ac-helpers' `stack_ports`, `finishH_leafMapW`, `run_toProg_interpW`); `putF_step`/`putF'_step`;
  `sem_lookBlocks`; `Interp_frame` with a post-map; the structural identity `frame_one` (generic: one value in front,
  braided behind and back) as `put_KI`/`put_KI_assoc`. Pitfalls: `Pq` must be a `def` (as an abbrev, `rfl`/`exact`
  recurse through the expanded field lists); rewrite inside hypotheses built with consistently typed terms (`key`,
  `L`) and close with `exact` (`rw` motives fail where `ctx ([Q] ++ᶜ QF)` meets `ctx ([] ++ᶜ [Q])`); one
  `maxRecDepth 20000` (as `Interp_den`).
- **Next**: `hstep` at every port for `homOn_of_written` (adversary: `EveWritten`, now all nine; honest: `honest_*`),
  `hinitI`, the eager run `RUNe` and the assembly.
- **Done (2026-11-20, night): the eager simulation** (`Proofs/PostRun.lean`, standard axioms): `RUNe` (the simulator
  without its catch-up, the catch-up after every step; KEY's honest steps taken from `Fs` directly), `eagerHom :
  HomOn Fs.res RUNe` from `homOn_of_written` (`NF`, `kC`; `hinitI` from `codeInit_fuse_normal`, `hstepI_all`,
  `hstep_all`: `hstep_honest` from `honest_*`, `hstep_eve` from the nine `EveWritten`), and `eager_obs`.
  Kernel pitfall: never make the kernel compare `Fs'.res.State` with `Fs.res.State` (same head, so it unfolds both
  systems: deterministic timeout, even for `rfl : Fs'.step (inl a) = Fs.step (inl a)`); write the state as
  `ctx (regs Fs.Ts ++ᶜ Fs.qf)` and take honest steps from `Fs`.
- **Next (S1, last part)**: chain the ideal world to `RUNe` (`idealHom` is on `Fs` restricted by `μs` then `id.sum eR`;
  needs `eager_obs` under those restrictions: a `HomOn.restrict`, or `attach` of a restriction as a relabelled
  distinguisher), then `RUNe` against `RUN ideal` (the real protocol's shape, `PostReal`'s fused system with the ideal
  key source).
- **Done (2026-11-23)**: `HomOn.restrict` (ac-helpers `Core/HomOn`); `ideal_eager_obs`: the ideal world and the eager
  run, through the world's ports, are indistinguishable.

## S1, last part: the eager run in the real protocol's shape (design, 2026-11-23)

`RUNe` and the real world are both eager (Alice and Bob act at their own port calls); they differ in
representation: `RUNe` keeps KEY's fields, the simulator's mirror of Alice's and Bob's fields, and releases keys from
KEY; the real world keeps Alice's and Bob's converters' fields and releases keys they compute.
- `RUN κ` (real shape): Alice's and Bob's converters with their key outputs taken from a key source `κ` (`real`: their
  own `aliceKey`/`bobFinish`; `ideal`: one key drawn at the start, `Some key` exactly when the real one is `Some`;
  `mid`: Bob's is Alice's). Built as a second post-processing protocol over the same resources plus a key-source
  resource, fused by `PostReal`'s machinery, so `RUN real` is the real world itself (`realHom`).
- `RUNe ≈ RUN ideal`: a re-representation, deterministic on fields: the simulator's fields are Alice's and Bob's
  (`x θ π pa au aliceSent answered`, `θ' y measured judged`), the copies are the copies, KEY's key is the source's.
  KEY's other fields (`startedX`, `forX`, `newX`) and the simulator's mirrors (`baDone`, `abDone`, `toAlice`, `toBob`)
  are functions of these on reachable states (after the catch-up `newX` are false; `forA` is the delivered verdict
  …): a `HomOn` with a normaliser forcing them, or a `Hom` from `RUN ideal` reconstructing them.
- **Refined (2026-11-23).**
  - `RUN κ`: a generic wrapper of the real fused system `Fb`: one drawn field `K` in front, the code at Alice's and
    Bob's `Get` post-processed by `κ` (`ideal`: `some K` exactly when the real answer is `some`). `RUN real` is `Fb`
    with a dead field (a projection `Hom`).
  - Direction `RUNe → RUN ideal`, a `HomOn` whose map is a projection: Alice's and Bob's fields from the simulator's,
    the copies, `K :=` KEY's key. It drops KEY's other fields and the simulator's mirrors, so the normaliser
    (on `RUNe`) forces them to what the kept fields say on reachable states:
    - `newX := false` (the catch-up clears them);
    - `startedA := aliceSent`;
    - `startedB := startedB || measured`: not `:= measured`, because a failed `Measure` leaves `startedB` set and
      `measured` clear. Unobservable: with `measured` clear, `forB` is `none` and the catch-up's `gB` is a no-op;
    - `forA := if toAlice then some (bobFinish y θ' msg).1 else none`, `forB` likewise with `toBob`;
    - `baDone`/`abDone`/`toAlice`/`toBob` from the copies' delivered flags;
    - and `normV`'s order.
  - Per port: `RUNe`'s step from written normal fields through `Interp`/`CU` (as `kC_sem`), `RUN ideal`'s through
    the converters' code. Bob's `Start` branches over `measC` on both sides.
- Semantic check (2026-11-23), real converters against KEY and the catch-up, port by port: no mismatch found. Alice's
  answer and Bob's verdict follow `newGetX` and the copies' flags; `forA` is set at `vb.Deliver` exactly when the
  real verdict would be delivered; AUTH/AUTHR are authenticated, so the delivered `θb` is Bob's `θ'`.
- **Done (2026-11-23)**: `Proofs/PostRunK.lean`: `PortCode.withField` (one field in front, answers post-processed from
  it and the fields after), `withField_drop` (a dead field dropped: a `Hom`), `RUN κ` on the real fused system `Fb`
  with the key drawn first (`initK`, `sample` then `ins`; `initK_drop` by `sample_const`), `κReal`, `κIdeal`,
  `runRealHom : RUN κReal ⟶ Fb`.
- **Next**: `RUNe` as a `WRes` (its fields are `Fs`'s), the normaliser and projection, then per port: `RUN`'s step from
  written fields as a Lean value, by the `Known` lifting on `Xa`/`Xb` (Alice's and Bob's handlers against the copies:
  the catch-up blocks' steps plus the channels' `Receive`s), against `RUNe`'s (`Interp`/`CU`).
- **Done**: `Known.besideW_inr` (`Proofs/PostRunKnown.lean`): a known step of the system beneath a converter `besideW`,
  at a port it passes on.
- **Per-port analysis for `RUNe → RUN ideal`** (from normal written fields):
  - Eve's ports: `RUNe`'s step is the simulator's action (the copies' step at that port plus mirror bookkeeping,
    `ToAlice`/`ToBob` at the deliveries), then the catch-up. The catch-up is KEY's `Look` alone: every `newX` is
    false, since the last catch-up cleared it and Eve's ports do not set it. So `CU` with all flags false is `det`
    (`CU_none`). `RUN`'s step is the copies' step, carried through Bob and Alice (`Known.besideW_inr`, relabels).
    Equal after the projection, provided the mirrors and `forX` stay normal.
  - Honest ports: `RUNe` is KEY's step (one flag set), then the catch-up runs exactly that block (`CU_sA`, …);
    `RUN` is Alice's or Bob's handler. Both are read through `eval_stackHandle_run` (Bob at `Fb`'s `inl`; Alice
    carried through Bob to `Fa`'s `inl`). `Get`s also need the channels' `Receive` steps (new resource-level `Known`
    lemmas, as `sendA_step`), and the key: KEY's `forX`/`key` against `κIdeal`.
  - The copies: `Xs` (KEY beside `F1`) on one side, `Xa = F1.relabel ρa` on the other; the same `F1` steps
    (`HF1`/`HF2` lifts), so the projection on the copies is the identity up to the KEY part.
- **Done (2026-11-23)**: `PostRunKnown`: `recvA_step`/`recvB_step` (the channels' `Receive`), the copies' steps as Alice
  asks them on `Xa` (`prep/abSend/baRecv/vbRecv_stepXa`) and as Bob asks them on `Xb` (`measNone/abRecv/baSend/
  vbSend_stepXb`, through `Known.besideW_inr` with `Ha`), `faStep_Start`/`faStep_Get` (Alice's step on `Fa` from
  written fields: her handler run against `Xa.left`, `eval_stackHandle_run`).
- **Next**: Alice's handlers as `Known` steps of `Fa` (Start: prepare unless sent; Get: `ba.Receive`, answer unless
  answered, `vb.Receive`, `aliceKey`), lifted to `Fb` (`Known.besideW_inr` with `Hb`, relabel `ρb`); Bob's Get as
  a `Known` step of `Fb`; Bob's Start as a branch (`meas_stepXb`, like `meas_stepX`: `Xb`'s code at the measure
  port is the measuring code with the fields carried); then the per-port `HomOn` obligations.
- **Done (2026-11-23)**: `PostRunSem`: Alice's `Start`/`Get` as values (`aliceStart_run`/`aliceGet_run`, `aStart`,
  `aGetY`/`aGetVa`/`aGetOut`), as `Known` steps of `Fa` and of `Fb` (`*_knownF`); Bob's `Get` (`bobGet_run`,
  `bobGet_known`); Bob's measurement on his layer (`measCb`, `meas_codeXb`, `meas_stepXb`). The bridge from a
  handler's run to a `Known` step of the fused layer: `fa_known_*`/`fb_known_*` (`finishH_gJoin`,
  `eqToHom_leafFinW`, `finishH_known`).
- **Remaining for `RUNe → RUN ideal`**:
  1. Bob's `Start` on `Fb` as a branch (`run_askQ_branch'` with `meas_stepXb`, `measNone_stepXb`, then `baSend`).
  2. The measurement on both stacks is the same: `Pre ≫ eval(measC …)` (on `Xs`) against `PreB ≫ eval(measCb …)`
     (on `Xb`), through the map of states (both carry QMEAS's measuring code past the other copies' fields).
  3. The map `h` (projection, the quantum fields `[] ++ F1.qf` on both sides), the normaliser on `RUNe`'s fields;
     `step_I` and `step` at the 13 ports, from the values above and `RUNe`'s (`honest_*` semantics, `CU`), `init`.
- **Better route for the per-port comparison (2026-11-23), to try before more value semantics.**
  - Both sides' steps are code run against the same copies `F1`, with inert extra state: KEY's fields on `RUNe`'s
    side (`HK`, `Hs`), Alice's converter on `RUN`'s (`Ha`, `run_pass`).
  - Through those `Hom`s, `run` commutes with the state maps (a `Hom`'s run lemma). So:
    - a `RUNe` honest step (KEY's step, then the catch-up `Look` + blocks run against `Xs.right`) becomes the block
      code run against `F1`;
    - the `RUN` step (the handler run against `Xb.left`/`Xa.left`) becomes the handler code run against `F1`.
  - The comparison is then **equality of QCode**: `blkB` against Bob's `Start` handler, `blkA` against Alice's `Start`,
    up to the fields' projection, by unfolding and `split_ifs`. The sim's blocks were written to mirror the handlers.
  - No measurement bridge (`measC` against `measCb`) is needed: the measurement is the same question to the same
    `F1`.
  - `Get` ports also read the channels (`Receive`) and the key, which the blocks don't: there, compare KEY's answer
    (`keyOut`/`forX`) with the source's (`κIdeal`), and the `Receive`s are steps of `F1` leaving it unchanged.
- **Done**: Bob's `Start` on his layer (`bobStart_run_done/_none/_meas`); `PostRunHom`: `projRun` (key, Bob's and
  Alice's fields from the simulator's, the copies), `hRun`. The quantum fields of `Fs`, `Fb` and `F1` agree by `rfl`.
- **The normaliser on `RUNe` (design)**: it forces every field `hRun` drops, and the copies' consistency that `RUN`
  relies on, to what a run reaches:
  - mirrors: `baDone := vb.delivered`, `abDone := va.delivered`, `toBob := va.delivered`, `toAlice := vv.delivered`;
  - KEY: `newX := false`, `startedA := aliceSent`, `startedB := startedB || measured`,
    `forA := if toAlice then some ok else none`, `forB` likewise with `toBob`, where `ok = (bobFinish y θ' msg).1`;
  - channels:
    - `vb.sent := if measured then some θ' else none`;
    - `va.sent := if answered then some (aliceMsg …) else none`;
    - `vv.sent := if judged then some ok else none`;
    - `delivered := delivered && sent.isSome`;
  - QMEAS: `prepared := if aliceSent then some (x, θ) else none`, `measured_q := measured`;
  - `normV`'s order.
  - Each port keeps it (`step_I`), and from such states `RUNe`'s step, mapped, is `RUN`'s.


## S1, last part: route chosen (2026-11-23)

Two routes for an honest port of `RUNe → RUN ideal`, probed on Bob's `Start` (the richest):
- **A (semantic values)**: compute each side's run as values (`PostRunSem`). Value lemmas cost 3–33k each, but Bob's
  measurement bridge cost 206k and still stalled on term shapes.
- **B (code equality, chosen by the user)**: both sides run the *same code* against `F1` on Bob's ports, with a
  bystander (KEY's fields in the ideal run, Alice's converter state in the real one). The code equality
  (`probeB_code`) cost 3.8k, first try.

Built (`Proofs/PostRunCode.lean`, ≈6 s): `homE_bob`, `homR_bob`, the two simulations onto
`(F1.res.restrict bobInF1).withRight _ _`. They are chains of generic isos: `parInrIso`, `withRightRestrictIso`,
`rightIso`/`leftIso`, `relabelIso`, `restrictRIso`, `withRightIso`, plus ac-core `carryIso` and `parLRestrictR`.

Next:
1. Equate Bob's `Start` runs through `run_hom` on both sides and `probeB_code`.
2. The frame assembly, then the other ports the same way (Alice's ports through `Xa` directly). Also the relabel
   iso between `ideal_eager_obs`'s port shape and `RUN`'s (`vw` view; see Gate P3c, finding (a)).
3. Prune the Route A lemmas once they are superseded.

### The frame for an honest port (design, 2026-11-23)

After a run, the copies' state is a mixture, not written values, so `hRun` cannot be pushed through pointwise. The
generic fix:
- **Encode the results.** Each continuation writes its results into registers: `run R (c.toProg (ret ∘ f ∘ e))` =
  the run writing `e a`, then `readE f`, whiskered.
- **Extensionality by pinches.** A map out of `X ⊗ ctx (regs Ts ++ᶜ qf)` that absorbs every pinch of the fields is
  determined by its values on written fields (`pinS_ext` + absorption). `readE`-defined maps absorb pinches
  (`pinS_readE`).
- **Factoring.** Each side's post-map factors through its simulation's state map: `post = (B ◁ H.h) ≫ post'`, by
  extensionality. Then `run_hom` and `run_withRight` turn the run into `F1`'s run with a written bystander.
- **Comparison.** The two `post'` (with their bystander points) are compared on written values. That is `projRun`
  arithmetic.

## Gate P3c (2026-11-25): design review and skeleton, passed

- **Review** (top-tier reviewer, no code): APPROVE.
  - The two-phase potential is sound, given the S3b rewrite above (switch lemma at Bob's measurement, input the
    pre-measurement state, the QMEAS wire on Eve's side in both phases).
  - `2^{-t}` is sound: `y` is fixed at `Measure`, before `θ'` is sent; `π` and `au` are first public in `aliceMsg`.
  - No statement in `QIFacts` was found false or vacuous; no `ε` term is missing (side conditions only:
    `ν ≤ ½`, the `Pr[pass]` case split).
- **Skeleton** `probes/PostSkeleton.lean` (`ea8fc3e`, ≈6 s): `post_secure_of` and `bb84_secure_from_assumptions`
  proved from the sorries `s1b_rest`, `s2`, `s3a`, `s3b_gap`, `s4`. S1a proved (`realHom`, `runRealHom`); S5 is a
  triangle in ℝ (`abs_sub_le`, `AC.dist`, `AC.obs_comp`); no missing generic lemma.
- **Findings:**
  - (a) Port shapes: `ideal_eager_obs` ends in `RUNe` restricted by `μs` and `id.sum eR`; `RUN`'s side goes through
    `rIF` and `μb`. `s1b_rest` also needs a relabel iso (the `vw` view).
  - (b) `IsEPRRun` needs a proof-only DSL protocol (EPR source, Alice measures late), fused like `RUN`.
  - (c) The claim's `σ` is defeq, not syntactically, `σS`: rewrite in hypotheses, then `exact`.
  - (d) `κMid` relies on AUTHR's authentication (the `θ'` Alice receives is Bob's field).
- **Next:** `s1b_rest` by Route B (Bob's `Start`, the frame, the other ports, the relabel iso).
