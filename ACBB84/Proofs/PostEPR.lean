/-
# Stage S3a: Entanglement-based reduction (`RUN mode ↔ EPRRun mode`, `mode ∈ {.mid, .ideal}`)

Replaces Alice's prepare-and-measure step (`prepBB84 x θ`) with an EPR pair (`eprN n`) whose
measurement is deferred to `B.Start`, in two exact `0`-error hops:

1. **`EPRRunFull mode ⟶ RUN mode`** (`eprFullToRunHomOn`): holds `RunState` + `(qA, qInbox) : Qubits n ⊗ Qubits n`,
   prepares `eprN n` lazily on `qm.Take` / `qm.Pass`, and defers all randomness and Alice's
   measurement of `qA` to `B.Start`. Proved exact via `ACQuantum.BB84.eprN_meas_case`.
2. **`EPRRunFull mode ⟶ EPRRun mode`** (`eprFullToEPRHomOn`): purely classical state quotient
   (identity on `Qubits n ⊗ Qubits n`) that erases `(x, y, kIdeal)` at `B.Start` into the minimal
   post-switch record `(pubMsg, bobBases, pass, keyOut, lateX, lateθ)`.

Consequently, `EPRRun .mid` and `EPRRun .ideal` have identical `init` and identical `stepM` on
every port except `B.Start` when `ready && !measured` — the exact setup for
`ACQuantum.QSys.dist_le_of_phase_switch` in Stage S3b (`PostSecrecy.lean`).
-/
import ACBB84.Proofs.PostRun

open AcSpec ACLang ACStd ACQuantum ACQuantum.BB84 ACQuantum.QSys ACBB84.Proofs ACBB84.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACBB84.PostEPR

noncomputable section

/-! ## Mode and quantum routing building blocks -/

/-- Secrecy-stage mode: `.mid` (Alice's real hashed key) vs `.ideal` (independent uniform key). -/
inductive EPRMode
  | mid
  | ideal
  deriving DecidableEq

/-- Embed `EPRMode` into `RunMode`. -/
def EPRMode.toRunMode : EPRMode → RunMode
  | .mid => .mid
  | .ideal => .ideal

/-- Default `RunState` with all flags `false` (used as `EPRRunFull.init` classical state). -/
def defaultRunState (n m k ℓ t : ℕ) : RunState n m k ℓ t :=
  { x := fun _ => false, θ := fun _ => false, π := Classical.ofNonempty,
    pa := Classical.ofNonempty, au := Classical.ofNonempty, θ' := fun _ => false,
    y := fun _ => false, kIdeal := fun _ => false,
    aliceSent := false, taken := false, ready := false, measured := false,
    baDelivered := false, answered := false, abDelivered := false,
    judged := false, vbDelivered := false }

/-- Measure `qA` in basis `θ` from `𝟙 ⊗ (qA ⊗ qInbox)`, leaving `𝟙 ⊗ (reg (Bits n) ⊗ qInbox)`. -/
def eprMeasAQ {n : ℕ} (θ : Bits n) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (Bits n) ⊗ Qubits n) :=
  (λ_ (Qubits n ⊗ Qubits n)).hom ≫ (measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv

/-- Measure `qInbox` in basis `θ'` from `𝟙 ⊗ qInbox`, leaving `𝟙 ⊗ (reg (Bits n) ⊗ 𝟙)`. -/
def eprMeasBQ {n : ℕ} (θ' : Bits n) :
    𝟙_ QSys ⊗ Qubits n ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys) :=
  𝟙_ QSys ◁ (measBB84 θ' ≫ (ρ_ (AC.reg QSys (Bits n))).inv)

/-- Discard `qA` and measure `qInbox` in basis `θ'`, leaving `𝟙 ⊗ (reg (Bits n) ⊗ 𝟙)`. -/
def eprDiscardAMeasBQ {n : ℕ} (θ' : Bits n) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys) :=
  𝟙_ QSys ◁ ((AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom ≫
    measBB84 θ' ≫ (ρ_ (AC.reg QSys (Bits n))).inv)

/-- Restore `(vacuum n, vacuum n)` from `𝟙 ⊗ 𝟙`. -/
def eprResetQ (n : ℕ) : 𝟙_ QSys ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) :=
  𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n))

/-- `qm.Take` (`!measured`): discard old `qA`, prepare `eprN n` into `(qA, qWire)`, output `qWire`. -/
def eprTakeQ (n : ℕ) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Qubits n ⊗ (Qubits n ⊗ Qubits n) :=
  (λ_ (Qubits n ⊗ Qubits n)).hom ≫
    (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
    ((eprN n ≫ (β_ (Qubits n) (Qubits n)).hom) ▷ Qubits n) ≫
    (α_ (Qubits n) (Qubits n) (Qubits n)).hom

/-- `qm.Take` (`measured`): prepare `prepBB84 x θ` on output wire, keeping `(qA, qInbox)`. -/
def eprTakeLateQ {n : ℕ} (x θ : Bits n) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Qubits n ⊗ (Qubits n ⊗ Qubits n) :=
  prepBB84 x θ ▷ (Qubits n ⊗ Qubits n)

/-- `qm.Take` (inactive): prepare `vacuum n` on output wire, keeping `(qA, qInbox)`. -/
def eprTakeVacQ (n : ℕ) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Qubits n ⊗ (Qubits n ⊗ Qubits n) :=
  vacuum n ▷ (Qubits n ⊗ Qubits n)

/-- `qm.Put` (`!ready`): discard old `qInbox`, move input `q` into `qInbox`, keep `qA`. -/
def eprPutQ (n : ℕ) :
    Qubits n ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) :=
  (α_ (Qubits n) (Qubits n) (Qubits n)).inv ≫
    ((β_ (Qubits n) (Qubits n)).hom ▷ Qubits n) ≫
    (α_ (Qubits n) (Qubits n) (Qubits n)).hom ≫
    (Qubits n ◁ ((β_ (Qubits n) (Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
      (λ_ (Qubits n)).hom)) ≫
    (λ_ (Qubits n ⊗ Qubits n)).inv

/-- `qm.Put` (`ready`): discard input `q`, keep `(qA, qInbox)`. -/
def eprPutDropQ (n : ℕ) :
    Qubits n ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) :=
  AC.Affine.discard (Qubits n) ▷ (Qubits n ⊗ Qubits n)

/-- `qm.Pass` (`aliceSent ∧ !taken ∧ !ready`): discard `(qA, qInbox)`, prepare `eprN n` into `(qA, qInbox)`. -/
def eprPassQ (n : ℕ) :
    𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) :=
  𝟙_ QSys ◁ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ eprN n)

/-! ## `EPRRunFull`: intermediate EPR system on `RunState` -/

/-- EPR-based BB84 run keeping full `RunState` after `B.Start`, on `Q = Qubits n ⊗ Qubits n`. -/
def EPRRunFull (mode : EPRMode) (n m k ℓ t : ℕ) :
    HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init :=
    .map ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) <|
      .pure (defaultRunState n m k ℓ t)
  handle
    | .inl (.inl .Start), _, s =>
        .pure ((), { s with aliceSent := true })
    | .inl (.inl .Get), _, s =>
        if s.aliceSent && s.baDelivered then
          .pure (s.aKey mode.toRunMode, { s with answered := true })
        else
          .pure (none, s)
    | .inl (.inr .Start), _, s =>
        if s.ready && !s.measured then
          if s.taken then
            .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
            .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
            .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
            .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
            .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
            .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
            .meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
            .meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
            .map (eprResetQ n) <|
              .pure ((), { s with x, θ, π, pa, au, θ', y, kIdeal, measured := true })
          else
            .draw (Bits n) inferInstance inferInstance inferInstance fun x =>
            .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
            .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
            .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
            .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
            .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
            .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
            .meas (Bits n) inferInstance (eprDiscardAMeasBQ θ') fun y =>
            .map (eprResetQ n) <|
              .pure ((), { s with x, θ, π, pa, au, θ', y, kIdeal, measured := true })
        else
          .pure ((), s)
    | .inl (.inr .Get), _, s =>
        if s.measured && s.abDelivered then
          .pure (s.bKey mode.toRunMode, { s with judged := true })
        else
          .pure (none, s)
    | .inr (.inl .Take), _, s =>
        if s.aliceSent && !s.taken then
          if s.measured then
            .map (eprTakeLateQ s.x s.θ) <|
              .pure (true, { s with taken := true })
          else
            .map (eprTakeQ n) <|
              .pure (true, { s with taken := true })
        else
          .map (eprTakeVacQ n) <|
            .pure (false, s)
    | .inr (.inl .Put), _, s =>
        if !s.ready then
          .map (eprPutQ n) <| .pure ((), { s with ready := true })
        else
          .map (eprPutDropQ n) <| .pure ((), s)
    | .inr (.inl .Pass), _, s =>
        if s.aliceSent && !s.taken && !s.ready then
          .map (eprPassQ n) <| .pure ((), { s with taken := true, ready := true })
        else
          .pure ((), s)
    | .inr (.inr (.inl .Read)), _, s =>
        .pure (if s.answered then some s.msg else none, s)
    | .inr (.inr (.inl .Deliver)), _, s =>
        .pure ((), { s with abDelivered := s.abDelivered || s.answered })
    | .inr (.inr (.inr (.inl .Read))), _, s =>
        .pure (if s.measured then some s.θ' else none, s)
    | .inr (.inr (.inr (.inl .Deliver))), _, s =>
        .pure ((), { s with baDelivered := s.baDelivered || s.measured })
    | .inr (.inr (.inr (.inr .Read))), _, s =>
        .pure (if s.judged then some s.pass else none, s)
    | .inr (.inr (.inr (.inr .Deliver))), _, s =>
        .pure ((), { s with vbDelivered := s.vbDelivered || s.judged })

/-! ## `EPRRun`: minimal post-switch EPR system (only differs on `B.Start`!) -/

/-- Minimal classical state of `EPRRun`: after `measured = true`, `(x, y, kIdeal)` are erased
into `(pubMsg, bobBases, pass, keyOut)` (plus `(lateX, lateθ)` only when `taken = false`). -/
structure EPRState (n m k ℓ t : ℕ) where
  pubMsg : AliceMsg n m k ℓ t
  bobBases : BobMsg n
  pass : Bool
  keyOut : Option (Bits ℓ)
  lateX : Bits n
  lateθ : Bits n
  aliceSent : Bool
  taken : Bool
  ready : Bool
  measured : Bool
  baDelivered : Bool
  answered : Bool
  abDelivered : Bool
  judged : Bool
  vbDelivered : Bool

/-- Tuple equivalence for `Fintype` / `CanHold` on `EPRState`. -/
def EPRState.equivTuple (n m k ℓ t : ℕ) : EPRState n m k ℓ t ≃
    (((AliceMsg n m k ℓ t × BobMsg n) × (Bool × Option (Bits ℓ))) × (Bits n × Bits n)) ×
    (((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × (Bool × Bool)))) where
  toFun s :=
    ((((s.pubMsg, s.bobBases), (s.pass, s.keyOut)), (s.lateX, s.lateθ)),
     (((s.aliceSent, s.taken), (s.ready, s.measured)),
      ((s.baDelivered, s.answered), (s.abDelivered, (s.judged, s.vbDelivered)))))
  invFun p :=
    { pubMsg := p.1.1.1.1, bobBases := p.1.1.1.2, pass := p.1.1.2.1, keyOut := p.1.1.2.2,
      lateX := p.1.2.1, lateθ := p.1.2.2,
      aliceSent := p.2.1.1.1, taken := p.2.1.1.2, ready := p.2.1.2.1, measured := p.2.1.2.2,
      baDelivered := p.2.2.1.1, answered := p.2.2.1.2, abDelivered := p.2.2.2.1,
      judged := p.2.2.2.2.1, vbDelivered := p.2.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by
    rcases p with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩⟩
    rfl

instance (n m k ℓ t : ℕ) : DecidableEq (EPRState n m k ℓ t) :=
  Classical.decEq _

instance (n m k ℓ t : ℕ) : Fintype (EPRState n m k ℓ t) :=
  Fintype.ofEquiv _ (EPRState.equivTuple n m k ℓ t).symm

instance (n m k ℓ t : ℕ) : Nonempty (EPRState n m k ℓ t) :=
  ⟨(EPRState.equivTuple n m k ℓ t).symm
    ((((Classical.ofNonempty, fun _ => false), (false, none)), (fun _ => false, fun _ => false)),
     (((false, false), (false, false)), ((false, false), (false, (false, false)))))⟩

instance (n m k ℓ t : ℕ) : CanHold QSys (EPRState n m k ℓ t) := inferInstance

/-- Default `EPRState` with all flags `false`. -/
def defaultEPRState (n m k ℓ t : ℕ) : EPRState n m k ℓ t :=
  { pubMsg := Classical.ofNonempty, bobBases := fun _ => false, pass := false, keyOut := none,
    lateX := fun _ => false, lateθ := fun _ => false,
    aliceSent := false, taken := false, ready := false, measured := false,
    baDelivered := false, answered := false, abDelivered := false,
    judged := false, vbDelivered := false }

/-- Post-switch state update for `EPRRun mode` at `B.Start`. -/
def finishEPRState (mode : EPRMode) {n m k ℓ t : ℕ} (s : EPRState n m k ℓ t)
    (x θ : Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t)
    (θ' y : Bits n) (kIdeal : Bits ℓ) : EPRState n m k ℓ t :=
  let msg := aliceMsg x θ π pa au θ'
  let pass := (bobFinish (ℓ := ℓ) y θ' msg).1
  let keyOut :=
    if pass then
      match mode with
      | .mid => aliceKey x θ π pa θ'
      | .ideal => some kIdeal
    else none
  { s with
    pubMsg := msg, bobBases := θ', pass := pass, keyOut := keyOut,
    lateX := if s.taken then fun _ => false else x,
    lateθ := if s.taken then fun _ => false else θ,
    measured := true }

/-- Initial program of `EPRRun`. -/
def eprRunInit (n m k ℓ t : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n ⊗ Qubits n) (EPRState n m k ℓ t) :=
  .map ((λ_ (𝟙_ QSys)).inv ≫ (vacuum n ⊗ₘ vacuum n)) <|
    .pure (defaultEPRState n m k ℓ t)

/-- Step handler of `EPRRun`. -/
def eprRunHandle (mode : EPRMode) (n m k ℓ t : ℕ) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → EPRState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).qOutObj j ⊗ (Qubits n ⊗ Qubits n))
      ((PostI n m k ℓ t).A j × EPRState n m k ℓ t)
  | .inl (.inl .Start), _, s =>
      .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then
        .pure (if s.vbDelivered then s.keyOut else none, { s with answered := true })
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.ready && !s.measured then
        if s.taken then
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
          .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
          .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
          .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
          .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
          .meas (Bits n) inferInstance (eprMeasAQ θ) fun x =>
          .meas (Bits n) inferInstance (eprMeasBQ θ') fun y =>
          .map (eprResetQ n) <|
            .pure ((), finishEPRState mode s x θ π pa au θ' y kIdeal)
        else
          .draw (Bits n) inferInstance inferInstance inferInstance fun x =>
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
          .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
          .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
          .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
          .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
          .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
          .meas (Bits n) inferInstance (eprDiscardAMeasBQ θ') fun y =>
          .map (eprResetQ n) <|
            .pure ((), finishEPRState mode s x θ π pa au θ' y kIdeal)
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered then
        .pure (s.keyOut, { s with judged := true })
      else
        .pure (none, s)
  | .inr (.inl .Take), _, s =>
      if s.aliceSent && !s.taken then
        if s.measured then
          .map (eprTakeLateQ s.lateX s.lateθ) <|
            .pure (true, { s with lateX := fun _ => false, lateθ := fun _ => false, taken := true })
        else
          .map (eprTakeQ n) <|
            .pure (true, { s with taken := true })
      else
        .map (eprTakeVacQ n) <|
          .pure (false, s)
  | .inr (.inl .Put), _, s =>
      if !s.ready then
        .map (eprPutQ n) <| .pure ((), { s with ready := true })
      else
        .map (eprPutDropQ n) <| .pure ((), s)
  | .inr (.inl .Pass), _, s =>
      if s.aliceSent && !s.taken && !s.ready then
        .map (eprPassQ n) <| .pure ((), { s with taken := true, ready := true })
      else
        .pure ((), s)
  | .inr (.inr (.inl .Read)), _, s =>
      .pure (if s.answered then some s.pubMsg else none, s)
  | .inr (.inr (.inl .Deliver)), _, s =>
      .pure ((), { s with abDelivered := s.abDelivered || s.answered })
  | .inr (.inr (.inr (.inl .Read))), _, s =>
      .pure (if s.measured then some s.bobBases else none, s)
  | .inr (.inr (.inr (.inl .Deliver))), _, s =>
      .pure ((), { s with baDelivered := s.baDelivered || s.measured })
  | .inr (.inr (.inr (.inr .Read))), _, s =>
      .pure (if s.judged then some s.pass else none, s)
  | .inr (.inr (.inr (.inr .Deliver))), _, s =>
      .pure ((), { s with vbDelivered := s.vbDelivered || s.judged })

/-- **Minimal EPR BB84 system**: `EPRRun .mid` and `EPRRun .ideal` have identical `init` and
identical `handle` on every port except `B.Start` when `s.ready && !s.measured`.
Defined as an `abbrev` with opaque `eprRunInit`/`eprRunHandle` so `.S` and `.Q` reduce cleanly. -/
abbrev EPRRun (mode : EPRMode) (n m k ℓ t : ℕ) :
    HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := EPRState n m k ℓ t
  canS := inferInstance
  Q := Qubits n ⊗ Qubits n
  init := eprRunInit n m k ℓ t
  handle := eprRunHandle mode n m k ℓ t

theorem EPRRun_step_written (mode : EPRMode) (n m k ℓ t : ℕ)
    (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j) (s : EPRState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ writeP (X := EPRState n m k ℓ t) s (Qubits n ⊗ Qubits n)) ≫
      (EPRRun mode n m k ℓ t).stepM j =
    ((EPRRun mode n m k ℓ t).handle j q s).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := EPRState n m k ℓ t) r.2 (Qubits n ⊗ Qubits n)) :=
  (EPRRun mode n m k ℓ t).step_written j q s

/-! ## Generic `sample` & `case` combinator lemmas -/

private theorem qkron_sum_right {A B : QSys} {ι : Type*} (s : Finset ι)
    (M : Matrix A A ℂ) (N : ι → Matrix B B ℂ) :
    qkron M (∑ i ∈ s, N i) = ∑ i ∈ s, qkron M (N i) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem qkron_sum_left {A B : QSys} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix A A ℂ) (N : Matrix B B ℂ) :
    qkron (∑ i ∈ s, M i) N = ∑ i ∈ s, qkron (M i) N := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [qkron, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem sample_comp_hom {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A B D : QSys}
    (f : X → (A ⟶ B)) (g : B ⟶ D) :
    ACLang.sample X f ≫ g = ACLang.sample X (fun x => f x ≫ g) := by
  apply QSys.hom_ext
  refine mm_ext fun i j => ?_
  change mm (ACLang.sample X f ≫ g) (Matrix.single i j 1) =
    mm (ACLang.sample X (fun x => f x ≫ g)) (Matrix.single i j 1)
  simp only [mm_comp_apply, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]

private theorem sample_whiskerLeft {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {L A B : QSys}
    (f : X → (A ⟶ B)) :
    L ◁ ACLang.sample X f = ACLang.sample X (fun x => L ◁ f x) := by
  refine hom_ext_pair fun l₁ l₂ a₁ a₂ => ?_
  rw [mm_whiskerLeft_apply, mm_sample, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, qkron_smul, qkron_sum_right]
  congr 1; refine Finset.sum_congr rfl fun x _ => (mm_whiskerLeft_apply _ _ _ _).symm

private theorem sample_whiskerRight {X : Type} [Fintype X] [Nonempty X] [CanHold QSys X] {A B R : QSys}
    (f : X → (A ⟶ B)) :
    ACLang.sample X f ▷ R = ACLang.sample X (fun x => f x ▷ R) := by
  refine hom_ext_pair fun a₁ a₂ r₁ r₂ => ?_
  rw [mm_whiskerRight_apply, mm_sample, mm_sample, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_qkron, qkron_sum_left]
  congr 1; refine Finset.sum_congr rfl fun x _ => (mm_whiskerRight_apply _ _ _ _).symm

private theorem tensorHom_sample_right {A B C D : QSys} {Y : Type}
    [Fintype Y] [Nonempty Y] [CanHold QSys Y]
    (f : A ⟶ B) (g : Y → (C ⟶ D)) :
    f ⊗ₘ ACLang.sample Y g = ACLang.sample Y (fun y => f ⊗ₘ g y) := by
  rw [tensorHom_def', sample_whiskerLeft, sample_comp_hom]
  refine congrArg (ACLang.sample Y) (funext fun y => ?_)
  rw [← tensorHom_def']

/-- Move the left bystander `L` across `AC.reg QSys X` to the right inside `AC.Register.case`. -/
private theorem case_move_left_to_right {A L R D : QSys} {X : Type}
    [Fintype X] [DecidableEq X] [Nonempty X]
    (f : A ⟶ L ⊗ (AC.reg QSys X ⊗ R)) (k : X → (L ⊗ R ⟶ D)) :
    AC.Register.case f k =
      AC.Register.case (L := 𝟙_ QSys) (R := L ⊗ R)
        (f ≫ (α_ L (AC.reg QSys X) R).inv ≫ ((β_ L (AC.reg QSys X)).hom ▷ R) ≫
          (α_ (AC.reg QSys X) L R).hom ≫ (λ_ (AC.reg QSys X ⊗ (L ⊗ R))).inv)
        (fun x => (λ_ (L ⊗ R)).hom ≫ k x) := by
  have h1 : AC.Register.case f k = f ≫ AC.Register.case (L := L) (R := R) (𝟙 _) k := by
    rw [AC.Register.comp_case, Category.comp_id]
  have h2 : AC.Register.case (L := 𝟙_ QSys) (R := L ⊗ R)
        (f ≫ (α_ L (AC.reg QSys X) R).inv ≫ ((β_ L (AC.reg QSys X)).hom ▷ R) ≫
          (α_ (AC.reg QSys X) L R).hom ≫ (λ_ (AC.reg QSys X ⊗ (L ⊗ R))).inv)
        (fun x => (λ_ (L ⊗ R)).hom ≫ k x) =
      f ≫ AC.Register.case (L := 𝟙_ QSys) (R := L ⊗ R)
        ((α_ L (AC.reg QSys X) R).inv ≫ ((β_ L (AC.reg QSys X)).hom ▷ R) ≫
          (α_ (AC.reg QSys X) L R).hom ≫ (λ_ (AC.reg QSys X ⊗ (L ⊗ R))).inv)
        (fun x => (λ_ (L ⊗ R)).hom ≫ k x) := by
    rw [AC.Register.comp_case]
  rw [h1, h2]
  congr 1
  refine hom_ext_triple fun l₁ l₂ x₁ x₂ r₁ r₂ => ?_
  rw [register_case, register_case]
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mm_comp_apply]
  congr 1
  rw [mm_id_apply', mm_comp_apply, mm_comp_apply, mm_comp_apply, mm_associator_inv_apply,
    mm_whiskerRight_apply, mm_braiding_hom_apply, mm_associator_hom_apply, mm_leftUnitor_inv_apply]
  ext ⟨l, r⟩ ⟨l', r'⟩
  simp only [mm_leftUnitor_hom, select, MatrixMap.submatrix, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.submatrix_apply, Equiv.punitProd_symm_apply, qkron, unitMat, Matrix.kroneckerMap_apply,
    Matrix.single_apply, and_self, ↓reduceIte]
  ring

/-- Extensionality for `𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Z`. -/
private theorem hom_ext_u_qq {n : ℕ} {Z : QSys} {f g : 𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n) ⟶ Z}
    (h : ∀ a₁ a₂ b₁ b₂ : Qubits n,
      mm f (qkron unitMat (qkron (Matrix.single a₁ a₂ (1 : ℂ)) (Matrix.single b₁ b₂ (1 : ℂ)))) =
      mm g (qkron unitMat (qkron (Matrix.single a₁ a₂ (1 : ℂ)) (Matrix.single b₁ b₂ (1 : ℂ))))) :
    f = g := by
  refine hom_ext_pair fun ⟨⟩ ⟨⟩ p₁ p₂ => ?_
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  simp only [single_pair_qkron, single_unit_eq_unitMat]
  exact h a₁ a₂ b₁ b₂

/-- Extensionality for `Qubits n ⊗ (Qubits n ⊗ Qubits n) ⟶ Z`. -/
private theorem hom_ext_q_qq {n : ℕ} {Z : QSys} {f g : Qubits n ⊗ (Qubits n ⊗ Qubits n) ⟶ Z}
    (h : ∀ p₁ p₂ a₁ a₂ b₁ b₂ : Qubits n,
      mm f (qkron (Matrix.single p₁ p₂ (1 : ℂ))
        (qkron (Matrix.single a₁ a₂ (1 : ℂ)) (Matrix.single b₁ b₂ (1 : ℂ)))) =
      mm g (qkron (Matrix.single p₁ p₂ (1 : ℂ))
        (qkron (Matrix.single a₁ a₂ (1 : ℂ)) (Matrix.single b₁ b₂ (1 : ℂ))))) :
    f = g := by
  refine hom_ext_pair fun p₁ p₂ q₁ q₂ => ?_
  rcases q₁ with ⟨a₁, b₁⟩
  rcases q₂ with ⟨a₂, b₂⟩
  simp only [single_pair_qkron]
  exact h p₁ p₂ a₁ a₂ b₁ b₂

/-- `eprN_meas_case` lifted into `qm.Take`: preparing `eprN n` into `(qA, qWire)` and measuring
`qA` in basis `θ` produces `sample x => prepBB84 x θ` on `qWire`. -/
private theorem eprTake_measA {n : ℕ} {Z : QSys} (θ : Bits n)
    (k : Bits n → (Qubits n ⟶ Z)) :
    eprTakeQ n ≫
      (Qubits n ◁ AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
        ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
        (fun x => (λ_ (Qubits n)).hom ≫ k x)) =
    ACLang.sample (Bits n) fun x =>
      ((λ_ (Qubits n ⊗ Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
        (prepBB84 x θ ▷ Qubits n)) ≫ (Qubits n ◁ k x) := by
  let post : (AC.reg QSys (Bits n) ⊗ Qubits n) ⊗ Qubits n ⟶ Qubits n ⊗ Z :=
    AC.Register.case (L := 𝟙_ QSys) (R := Qubits n ⊗ Qubits n)
      ((α_ (AC.reg QSys (Bits n)) (Qubits n) (Qubits n)).hom ≫ (λ_ _).inv)
      (fun x => (λ_ (Qubits n ⊗ Qubits n)).hom ≫ (Qubits n ◁ k x))
  have hpoint : ∀ x : Bits n,
      (((λ_ (Qubits n)).inv ≫ (AC.Register.point x ▷ Qubits n)) ▷ Qubits n) ≫ post = Qubits n ◁ k x := by
    intro x
    dsimp only [post]
    rw [AC.Register.comp_case]
    have hpre :
        (((λ_ (Qubits n)).inv ≫ (AC.Register.point x ▷ Qubits n)) ▷ Qubits n) ≫
          (α_ (AC.reg QSys (Bits n)) (Qubits n) (Qubits n)).hom ≫ (λ_ _).inv =
        (λ_ (Qubits n ⊗ Qubits n)).inv ≫
          (𝟙_ QSys ◁ ((λ_ (Qubits n ⊗ Qubits n)).inv ≫
            (AC.Register.point x ▷ (Qubits n ⊗ Qubits n)))) := by
      refine hom_ext_pair fun a₁ a₂ b₁ b₂ => ?_; qroute_simp
    rw [hpre, ← AC.Register.comp_case, AC.Register.case_point]
    simp only [Iso.inv_hom_id_assoc]
  have hL :
      eprTakeQ n ≫
        (Qubits n ◁ AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
          ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
          (fun x => (λ_ (Qubits n)).hom ≫ k x)) =
      (λ_ (Qubits n ⊗ Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫
        ((eprN n ≫ AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
          ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
          (fun x => (λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (AC.Register.point x ▷ Qubits n))) ▷
            Qubits n) ≫ post := by
    rw [eprTakeQ]
    simp only [Category.assoc, comp_whiskerRight]
    congr 1; congr 1; congr 1
    rw [AC.Register.whiskerLeft_case, AC.Register.comp_case, AC.Register.comp_case,
      case_move_left_to_right, AC.Register.case_whiskerRight, AC.Register.case_comp]
    refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := (ρ_ (Qubits n)).hom ▷ Qubits n) ?_ ?_
    · refine hom_ext_triple_l fun a₁ a₂ b₁ b₂ c₁ c₂ => ?_; qroute_simp
    · intro x
      simp only [Iso.hom_inv_id_assoc]
      have h2 : (α_ (𝟙_ QSys) (Qubits n) (Qubits n)).inv ≫ ((λ_ (Qubits n)).hom ▷ Qubits n) =
          (λ_ (Qubits n ⊗ Qubits n)).hom := by
        refine hom_ext_pair fun ⟨⟩ ⟨⟩ p₁ p₂ => ?_
        rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
        simp only [single_pair_qkron, single_unit_eq_unitMat]; qroute_simp
      have h3 : (α_ (𝟙_ QSys) (Qubits n) (Qubits n)).inv ≫
          (((AC.Register.point x ▷ Qubits n) ▷ Qubits n) ≫ post) =
          (λ_ (Qubits n ⊗ Qubits n)).hom ≫ (Qubits n ◁ k x) := by
        have hp' : ((AC.Register.point x ▷ Qubits n) ▷ Qubits n) ≫ post =
            ((λ_ (Qubits n)).hom ▷ Qubits n) ≫ (Qubits n ◁ k x) := by
          rw [← hpoint x, ← Category.assoc, ← comp_whiskerRight, ← Category.assoc, Iso.hom_inv_id,
            Category.id_comp]
        rw [hp', ← Category.assoc, h2]
      rw [Category.assoc ((α_ (𝟙_ QSys) (Qubits n) (Qubits n)).inv), h3]
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (α_ _ _ _).hom]
      have htri : (α_ (Qubits n) (𝟙_ QSys) (Qubits n)).hom ≫ (Qubits n ◁ (λ_ (Qubits n)).hom) =
          (ρ_ (Qubits n)).hom ▷ Qubits n := by monoidal
      rw [htri, MonoidalCategory.id_tensorHom, ← Category.assoc, ← leftUnitor_naturality,
        Category.assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftUnitor_naturality]
  rw [hL, eprN_meas_case θ (fun x => (λ_ (Qubits n)).inv ≫ (AC.Register.point x ▷ Qubits n)),
    sample_whiskerRight, sample_comp_hom, comp_sample_hom, comp_sample_hom]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x => ?_)
  simp only [comp_whiskerRight, Category.assoc]
  congr 1; congr 1; congr 1
  rw [← comp_whiskerRight_assoc, hpoint x]

/-- `eprN_meas_case` lifted into `qm.Pass`. -/
private theorem eprPass_measA {n : ℕ} {Z : QSys} (θ : Bits n)
    (k : Bits n → (Qubits n ⟶ Z)) :
    eprPassQ n ≫
      (𝟙_ QSys ◁ AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
        ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
        (fun x => (λ_ (Qubits n)).hom ≫ k x)) =
    ACLang.sample (Bits n) fun x =>
      𝟙_ QSys ◁ (AC.Affine.discard (Qubits n ⊗ Qubits n) ≫ prepBB84 x θ ≫ k x) := by
  rw [eprPassQ, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, eprN_meas_case θ k,
    comp_sample_hom, sample_whiskerLeft]

/-! ## Hop 1: `EPRRunFull mode ⟶ RUN mode.toRunMode` -/

section Hop1

variable (mode : EPRMode) (n m k ℓ t : ℕ)

/-- State map `EPRRunFull mode ⟶ RUN mode.toRunMode`:
* If `s.measured`: discard `qA`, keep `qInbox` and `s`.
* If `!s.measured ∧ s.taken`: draw `(θ, π, pa, au, θ', kIdeal)` and measure `qA` in `θ` → `x`.
* If `!s.measured ∧ !s.taken`: draw `(x, θ, π, pa, au, θ', kIdeal)` and discard `qA`. -/
def mapEPRFullH (s : RunState n m k ℓ t) :
    Qubits n ⊗ Qubits n ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n :=
  if s.measured then
    (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom ≫ writeP s (Qubits n)
  else if s.taken then
    ACLang.sample (Bits n) fun θ =>
    ACLang.sample (TestSet m k) fun π =>
    ACLang.sample (Seed m ℓ) fun pa =>
    ACLang.sample (Seed m t) fun au =>
    ACLang.sample (Bits n) fun θ' =>
    ACLang.sample (Bits ℓ) fun kIdeal =>
      AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
        ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
        (fun x => (λ_ (Qubits n)).hom ≫
          writeP { s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal } (Qubits n))
  else
    ACLang.sample (Bits n) fun x =>
    ACLang.sample (Bits n) fun θ =>
    ACLang.sample (TestSet m k) fun π =>
    ACLang.sample (Seed m ℓ) fun pa =>
    ACLang.sample (Seed m t) fun au =>
    ACLang.sample (Bits n) fun θ' =>
    ACLang.sample (Bits ℓ) fun kIdeal =>
      (AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom ≫
        writeP { s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal } (Qubits n)

private theorem eprFull_norm_idem (s : RunState n m k ℓ t) : normRun (normRun s) = normRun s := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_aliceSent (s : RunState n m k ℓ t) :
    normRun { normRun s with aliceSent := true } = { normRun s with aliceSent := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_answered (s : RunState n m k ℓ t)
    (h : (normRun s).aliceSent = true ∧ (normRun s).baDelivered = true) :
    normRun { normRun s with answered := true } = { normRun s with answered := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_measured (s : RunState n m k ℓ t)
    (x' θ0 : Bits n) (π' : TestSet m k) (pa' : Seed m ℓ) (au' : Seed m t)
    (θ'' y' : Bits n) (kI' : Bits ℓ) (h : (normRun s).ready = true) :
    normRun { normRun s with
              x := x', θ := θ0, π := π', pa := pa', au := au', θ' := θ'',
              y := y', kIdeal := kI', measured := true } =
    { normRun s with
      x := x', θ := θ0, π := π', pa := pa', au := au', θ' := θ'',
      y := y', kIdeal := kI', measured := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_judged (s : RunState n m k ℓ t)
    (h : (normRun s).measured = true ∧ (normRun s).abDelivered = true) :
    normRun { normRun s with judged := true } = { normRun s with judged := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_taken (s : RunState n m k ℓ t) :
    normRun { normRun s with taken := true } = { normRun s with taken := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_ready (s : RunState n m k ℓ t) :
    normRun { normRun s with ready := true } = { normRun s with ready := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_taken_ready (s : RunState n m k ℓ t) :
    normRun { normRun s with taken := true, ready := true } =
      { normRun s with taken := true, ready := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_abDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } =
      { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_baDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } =
      { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_norm_vbDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } =
      { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem eprFull_initN :
    (EPRRunFull mode n m k ℓ t).init.eval (fun s => writeP (normRun s) (EPRRunFull mode n m k ℓ t).Q) =
      (EPRRunFull mode n m k ℓ t).initM := by
  dsimp only [EPRRunFull, HSystem.initM]
  simp only [HProg.eval, defaultRunState, normRun, Bool.and_false]

private theorem eprFull_stepN (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA j
    ((EPRRunFull mode n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (normRun r.2) (EPRRunFull mode n m k ℓ t).Q) =
    ((EPRRunFull mode n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (EPRRunFull mode n m k ℓ t).Q) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA j
  rcases j with (a | b) | (e | e | e | e)
  · cases a
    · simp only [EPRRunFull, HProg.eval, eprFull_norm_aliceSent]; rfl
    · dsimp only [EPRRunFull]
      split_ifs with h
      · simp only [HProg.eval, eprFull_norm_answered n m k ℓ t s (Bool.and_eq_true _ _ |>.mp h)]; rfl
      · simp only [HProg.eval, eprFull_norm_idem]; rfl
  · cases b
    · dsimp only [EPRRunFull]
      split_ifs with h1 h2
      · have hrd := (Bool.and_eq_true _ _ |>.mp h1).1
        simp only [HProg.eval, eprFull_norm_measured n m k ℓ t s _ _ _ _ _ _ _ _ hrd]; rfl
      · have hrd := (Bool.and_eq_true _ _ |>.mp h1).1
        simp only [HProg.eval, eprFull_norm_measured n m k ℓ t s _ _ _ _ _ _ _ _ hrd]; rfl
      · simp only [HProg.eval, eprFull_norm_idem]; rfl
    · dsimp only [EPRRunFull]
      split_ifs with h
      · simp only [HProg.eval, eprFull_norm_judged n m k ℓ t s (Bool.and_eq_true _ _ |>.mp h)]; rfl
      · simp only [HProg.eval, eprFull_norm_idem]; rfl
  · cases e
    · dsimp only [EPRRunFull]; split_ifs <;> (simp only [HProg.eval, eprFull_norm_taken, eprFull_norm_idem]; rfl)
    · dsimp only [EPRRunFull]; split_ifs <;> (simp only [HProg.eval, eprFull_norm_ready, eprFull_norm_idem]; rfl)
    · dsimp only [EPRRunFull]; split_ifs <;> (simp only [HProg.eval, eprFull_norm_taken_ready, eprFull_norm_idem]; rfl)
  · cases e
    · simp only [EPRRunFull, HProg.eval, eprFull_norm_idem]; rfl
    · simp only [EPRRunFull, HProg.eval, eprFull_norm_abDelivered]; rfl
  · cases e
    · simp only [EPRRunFull, HProg.eval, eprFull_norm_idem]; rfl
    · simp only [EPRRunFull, HProg.eval, eprFull_norm_baDelivered]; rfl
  · cases e
    · simp only [EPRRunFull, HProg.eval, eprFull_norm_idem]; rfl
    · simp only [EPRRunFull, HProg.eval, eprFull_norm_vbDelivered]; rfl

local macro "epr_dsimp" : tactic =>
  `(tactic| dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH, eprMeasAQ, eprMeasBQ, eprDiscardAMeasBQ,
      eprResetQ, eprTakeQ, eprTakeLateQ, eprTakeVacQ, eprPutQ, eprPutDropQ, eprPassQ,
      QIface.qInObj, QIface.qOutObj, QIface.sum, QIface.ofCIface, qObj,
      KeyH, KeyA, KeyB, KeyE, KEY_ABORT.H, KEY_ABORT.A, KEY_ABORT.B, KEY_ABORT.E,
      QMEAS.H, QMEAS.A, QMEAS.B, QMEAS.E,
      AUTH1.H, AUTH1.A, AUTH1.B, AUTH1.E, AUTH1_BA.H, AUTH1_BA.A, AUTH1_BA.B, AUTH1_BA.E,
      QMEAS.O, EPost, PostI, cod])

local macro "epr_route_u" : tactic =>
  `(tactic| ((try epr_dsimp); (try repeat rw [eqToHom_refl]); refine hom_ext_u_qq fun a₁ a₂ b₁ b₂ => ?_; qroute_simp; first | done | exact smul_comm _ _ _ | (repeat erw [eqToHom_refl]; qroute_simp; try exact smul_comm _ _ _)))

local macro "epr_route_q" : tactic =>
  `(tactic| ((try epr_dsimp); (try repeat rw [eqToHom_refl]); refine hom_ext_q_qq fun p₁ p₂ a₁ a₂ b₁ b₂ => ?_; qroute_simp; first | done | exact smul_comm _ _ _ | (repeat erw [eqToHom_refl]; qroute_simp; try exact smul_comm _ _ _)))

private theorem eprFull_init :
    (EPRRunFull mode n m k ℓ t).init.eval (mapEPRFullH n m k ℓ t) =
      (RUN mode.toRunMode n m k ℓ t).initM := by
  dsimp only [EPRRunFull, RUN, runInit, HSystem.initM, defaultRunState]
  simp only [HProg.eval, mapEPRFullH, Bool.false_eq_true, ↓reduceIte,
    comp_sample_hom]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x =>
    congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ =>
      congrArg (ACLang.sample (C := QSys) (TestSet m k)) (funext fun π =>
        congrArg (ACLang.sample (C := QSys) (Seed m ℓ)) (funext fun pa =>
          congrArg (ACLang.sample (C := QSys) (Seed m t)) (funext fun au =>
            congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ' =>
              congrArg (ACLang.sample (C := QSys) (Bits ℓ)) (funext fun kIdeal => ?_)))))))
  refine hom_ext_unit ?_; qroute_simp

private theorem mapEPRFullH_rhs_meas (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) (hms : s.measured = true) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapEPRFullH n m k ℓ t s) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM j =
      (((PostI n m k ℓ t).qInObj j) ◁ ((AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom)) ≫
        ((RUN mode.toRunMode n m k ℓ t).handle j q s).eval
          (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n)) := by
  dsimp only [mapEPRFullH]
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  simp only [hms, ↓reduceIte]
  rw [← Category.id_comp (writeQ q _), ← Category.assoc,
    ← tensorHom_comp_tensorHom, Category.assoc,
    RUN_step_written mode.toRunMode n m k ℓ t j q s, MonoidalCategory.id_tensorHom]

private theorem mapEPRFullH_rhs_taken (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) (hms : s.measured = false) (htk : s.taken = true) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapEPRFullH n m k ℓ t s) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM j =
      ACLang.sample (Bits n) fun θ =>
      ACLang.sample (TestSet m k) fun π =>
      ACLang.sample (Seed m ℓ) fun pa =>
      ACLang.sample (Seed m t) fun au =>
      ACLang.sample (Bits n) fun θ' =>
      ACLang.sample (Bits ℓ) fun kIdeal =>
        AC.Register.case (L := (PostI n m k ℓ t).qInObj j) (R := Qubits n)
          (((PostI n m k ℓ t).qInObj j ◁ (measBB84 θ ▷ Qubits n)))
          (fun x =>
            ((RUN mode.toRunMode n m k ℓ t).handle j q
              { s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal }).eval
              (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n))) := by
  dsimp only [mapEPRFullH]
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  simp only [hms, htk, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right, sample_comp_hom]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ =>
    congrArg (ACLang.sample (C := QSys) (TestSet m k)) (funext fun π =>
      congrArg (ACLang.sample (C := QSys) (Seed m ℓ)) (funext fun pa =>
        congrArg (ACLang.sample (C := QSys) (Seed m t)) (funext fun au =>
          congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ' =>
            congrArg (ACLang.sample (C := QSys) (Bits ℓ)) (funext fun kIdeal => ?_))))))
  rw [tensorHom_def', Category.assoc]
  rw [AC.Register.whiskerLeft_case, AC.Register.case_comp]
  refine case_eq_of_factor (p := (ρ_ ((PostI n m k ℓ t).qInObj j)).hom) (q := 𝟙 (Qubits n)) ?_ ?_
  · refine hom_ext_pair fun l₁ l₂ p₁ p₂ => ?_
    rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
    simp only [single_pair_qkron]; qroute_simp
  · intro x
    let s' : RunState n m k ℓ t :=
      { s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := true, measured := false }
    have hstep := RUN_step_written mode.toRunMode n m k ℓ t j q s'
    have hpre :
        (α_ ((PostI n m k ℓ t).qInObj j) (𝟙_ QSys) (Qubits n)).hom ≫
          ((PostI n m k ℓ t).qInObj j ◁ ((λ_ (Qubits n)).hom ≫
            writeP s' (Qubits n))) ≫
          (writeQ q ((PostI n m k ℓ t).qIn j) ▷ (AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n)) =
        ((ρ_ ((PostI n m k ℓ t).qInObj j)).hom ⊗ₘ 𝟙 (Qubits n)) ≫
          (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ writeP s' (Qubits n)) := by
      refine hom_ext_pair fun l₁ l₂ b₁ b₂ => ?_
      rcases l₁ with ⟨u₁, ⟨⟩⟩; rcases l₂ with ⟨u₂, ⟨⟩⟩
      rw [single_pair_qkron ((PostI n m k ℓ t).qInObj j) (𝟙_ QSys), single_unit_eq_unitMat]
      qroute_simp
    rw [← hstep, ← Category.assoc, ← hpre]
    simp only [Category.assoc]
    rfl

private theorem mapEPRFullH_rhs_untaken (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) (hms : s.measured = false) (htk : s.taken = false) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapEPRFullH n m k ℓ t s) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM j =
      ACLang.sample (Bits n) fun x =>
      ACLang.sample (Bits n) fun θ =>
      ACLang.sample (TestSet m k) fun π =>
      ACLang.sample (Seed m ℓ) fun pa =>
      ACLang.sample (Seed m t) fun au =>
      ACLang.sample (Bits n) fun θ' =>
      ACLang.sample (Bits ℓ) fun kIdeal =>
        (((PostI n m k ℓ t).qInObj j) ◁ ((AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom)) ≫
          ((RUN mode.toRunMode n m k ℓ t).handle j q
            { s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal }).eval
            (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n)) := by
  dsimp only [mapEPRFullH]
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  simp only [hms, htk, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right, sample_comp_hom]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x =>
    congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ =>
      congrArg (ACLang.sample (C := QSys) (TestSet m k)) (funext fun π =>
        congrArg (ACLang.sample (C := QSys) (Seed m ℓ)) (funext fun pa =>
          congrArg (ACLang.sample (C := QSys) (Seed m t)) (funext fun au =>
            congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ' =>
              congrArg (ACLang.sample (C := QSys) (Bits ℓ)) (funext fun kIdeal => ?_)))))))
  have hstep := RUN_step_written mode.toRunMode n m k ℓ t j q
    { s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := false, measured := false }
  rw [← Category.id_comp (writeQ q _), ← Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc,
    hstep, MonoidalCategory.id_tensorHom]

private theorem eprFull_port_A_Start (q : (PostI n m k ℓ t).Q (.inl (.inl .Start)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Start))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Start))
    ((EPRRunFull mode n m k ℓ t).handle (.inl (.inl .Start)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Start))) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Start))) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM (.inl (.inl .Start)) := by
  set sn := normRun s
  cases hms : sn.measured
  · cases htk : sn.taken
    · refine Eq.trans ?_ (mapEPRFullH_rhs_untaken mode n m k ℓ t (.inl (.inl .Start)) q sn hms htk).symm
      dsimp only [EPRRunFull, RUN, runHandle, HProg.eval, mapEPRFullH]
      simp only [hms, htk, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right]
      refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
        congrArg (ACLang.sample (Bits n)) (funext fun θ =>
          congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
            congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
              congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                  congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
      epr_route_u
    · refine Eq.trans ?_ (mapEPRFullH_rhs_taken mode n m k ℓ t (.inl (.inl .Start)) q sn hms htk).symm
      dsimp only [EPRRunFull, RUN, runHandle, HProg.eval, mapEPRFullH]
      simp only [hms, htk, Bool.false_eq_true, ↓reduceIte, tensorHom_sample_right]
      refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
        congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
          congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
            congrArg (ACLang.sample (Seed m t)) (funext fun au =>
              congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
      rw [tensorHom_def', AC.Register.whiskerLeft_case, AC.Register.case_comp]
      epr_dsimp
      refine case_eq_of_factor (p := (ρ_ (𝟙_ QSys)).hom) (q := 𝟙 (Qubits n)) ?_ ?_
      · epr_route_u
      · intro x; refine hom_ext_triple_l fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ b₁ b₂ => ?_; qroute_simp
  · refine Eq.trans ?_ (mapEPRFullH_rhs_meas mode n m k ℓ t (.inl (.inl .Start)) q sn hms).symm
    dsimp only [EPRRunFull, RUN, runHandle, HProg.eval, mapEPRFullH]
    simp only [hms, ↓reduceIte]
    epr_route_u

private theorem eprFull_port_B_Start (q : (PostI n m k ℓ t).Q (.inl (.inr .Start)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr .Start))
    letI := (PostI n m k ℓ t).canA (.inl (.inr .Start))
    ((EPRRunFull mode n m k ℓ t).handle (.inl (.inr .Start)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inr .Start))) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inr .Start))) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM (.inl (.inr .Start)) := by
  set sn := normRun s
  cases hms : sn.measured
  · cases hrd : sn.ready
    · -- `measured = false, ready = false`: pure no-op!
      cases htk : sn.taken
      · refine Eq.trans ?_ (mapEPRFullH_rhs_untaken mode n m k ℓ t (.inl (.inr .Start)) q sn hms htk).symm
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, hrd, htk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval,
          tensorHom_sample_right]
        refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
          congrArg (ACLang.sample (Bits n)) (funext fun θ =>
            congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
                congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                  congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                    congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
        epr_route_u
      · refine Eq.trans ?_ (mapEPRFullH_rhs_taken mode n m k ℓ t (.inl (.inr .Start)) q sn hms htk).symm
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, hrd, htk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval,
          tensorHom_sample_right]
        refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
          congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
            congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
              congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                  congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
        rw [tensorHom_def', AC.Register.whiskerLeft_case, AC.Register.case_comp]
        epr_dsimp
        refine case_eq_of_factor (p := (ρ_ (𝟙_ QSys)).hom) (q := 𝟙 (Qubits n)) ?_ ?_
        · epr_route_u
        · intro x; refine hom_ext_triple_l fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ b₁ b₂ => ?_; qroute_simp
    · -- `measured = false, ready = true`: THE SWITCH!
      cases htk : sn.taken
      · refine Eq.trans ?_ (mapEPRFullH_rhs_untaken mode n m k ℓ t (.inl (.inr .Start)) q sn hms htk).symm
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, hrd, htk, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
          HProg.eval, eval_draw_eq, AC.Register.comp_case]
        refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
          congrArg (ACLang.sample (Bits n)) (funext fun θ =>
            congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
                congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                  congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                    congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
        epr_dsimp
        refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := vacuum n) ?_ ?_
        · epr_route_u
        · intro y; refine hom_ext_pair fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ => ?_; qroute_simp
      · refine Eq.trans ?_ (mapEPRFullH_rhs_taken mode n m k ℓ t (.inl (.inr .Start)) q sn hms htk).symm
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, hrd, htk, Bool.not_false, Bool.and_true, ↓reduceIte,
          HProg.eval, eval_draw_eq, AC.Register.comp_case]
        refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
          congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
            congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
              congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                  congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
        epr_dsimp
        refine case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := 𝟙 (Qubits n)) ?_ ?_
        · epr_route_u
        · intro x
          rw [tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
          refine (case_eq_of_factor (p := 𝟙 (𝟙_ QSys)) (q := vacuum n) ?_ ?_).symm
          · refine hom_ext_pair fun ⟨⟩ ⟨⟩ b₁ b₂ => ?_; qroute_simp
          · intro y; refine hom_ext_pair fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ => ?_; qroute_simp
  · refine Eq.trans ?_ (mapEPRFullH_rhs_meas mode n m k ℓ t (.inl (.inr .Start)) q sn hms).symm
    dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
    simp only [hms, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval]
    epr_route_u

private theorem eprFull_port_qm_Take (q : (PostI n m k ℓ t).Q (.inr (.inl .Take)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl .Take))
    letI := (PostI n m k ℓ t).canA (.inr (.inl .Take))
    ((EPRRunFull mode n m k ℓ t).handle (.inr (.inl .Take)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl .Take))) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inl .Take))) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM (.inr (.inl .Take)) := by
  set sn := normRun s
  cases hms : sn.measured
  · cases htk : sn.taken
    · refine Eq.trans ?_ (mapEPRFullH_rhs_untaken mode n m k ℓ t (.inr (.inl .Take)) q sn hms htk).symm
      cases haS : sn.aliceSent
      · dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, haS, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval,
          tensorHom_sample_right, comp_sample_hom]
        refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
          congrArg (ACLang.sample (Bits n)) (funext fun θ =>
            congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
                congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                  congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                    congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
        epr_route_u
      · -- THE EPR STEP ON `qm.Take`: `aliceSent = true, taken = false, measured = false`!
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, haS, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
          HProg.eval, tensorHom_sample_right, comp_sample_hom]
        -- On LHS: `sample θ, π, pa, au, θ', kIdeal => eprTakeQ ≫ (writeQ true ⊗ₘ case (measA θ))`!
        -- First apply `eprTake_measA` inside the 6 samples, producing `sample x` inside `θ..kIdeal`,
        -- then commute `sample x` to the front!
        have hstep : ∀ (θ : Bits n) (s' : Bits n → RunState n m k ℓ t),
            eprTakeQ n ≫
              (writeQ true (some (Qubits n)) ⊗ₘ
                AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
                  ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
                  (fun x => (λ_ (Qubits n)).hom ≫ writeP (s' x) (Qubits n))) =
            ACLang.sample (Bits n) fun x =>
              (𝟙_ QSys ◁ ((AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom)) ≫
              (((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (prepBB84 x θ ▷ Qubits n)) ≫
                (writeQ true (some (Qubits n)) ⊗ₘ writeP (s' x) (Qubits n))) := by
          intro θ s'
          rw [tensorHom_def', ← Category.assoc, eprTake_measA θ, sample_comp_hom]
          refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x => ?_)
          epr_route_u
        dsimp only [PostI, EPost, QIface.sum, QMEAS.E, QMEAS.O, QIface.qInObj, QIface.qOutObj, qObj]
        simp_rw [hstep]
        -- Commute `sample (Bits n)` (`x`) past `kIdeal, θ', au, pa, π, θ` to the front!
        simp_rw [sample_comm (X := Bits ℓ) (Y := Bits n)]
        conv_lhs => enter [2, θ, 2, π, 2, pa, 2, au]; rw [sample_comm (X := Bits n) (Y := Bits n)]
        simp_rw [sample_comm (X := Seed m t) (Y := Bits n)]
        simp_rw [sample_comm (X := Seed m ℓ) (Y := Bits n)]
        simp_rw [sample_comm (X := TestSet m k) (Y := Bits n)]
        rw [sample_comm (X := Bits n) (Y := Bits n)]
    · refine Eq.trans ?_ (mapEPRFullH_rhs_taken mode n m k ℓ t (.inr (.inl .Take)) q sn hms htk).symm
      dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
      simp only [hms, htk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        HProg.eval, tensorHom_sample_right, comp_sample_hom]
      refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
        congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
          congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
            congrArg (ACLang.sample (Seed m t)) (funext fun au =>
              congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
      rw [tensorHom_def', AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp]
      epr_dsimp
      refine (case_eq_of_factor (p := vacuum n ≫ (ρ_ (Qubits n)).inv) (q := 𝟙 (Qubits n)) ?_ ?_).symm
      · epr_route_u
      · intro x; refine hom_ext_pair fun ⟨⟩ ⟨⟩ b₁ b₂ => ?_; qroute_simp
  · refine Eq.trans ?_ (mapEPRFullH_rhs_meas mode n m k ℓ t (.inr (.inl .Take)) q sn hms).symm
    dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
    cases sn.aliceSent <;> cases sn.taken <;>
      (simp only [hms, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, HProg.eval]; epr_route_u)

private theorem eprFull_port_qm_Put (q : (PostI n m k ℓ t).Q (.inr (.inl .Put)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl .Put))
    letI := (PostI n m k ℓ t).canA (.inr (.inl .Put))
    ((EPRRunFull mode n m k ℓ t).handle (.inr (.inl .Put)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl .Put))) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inl .Put))) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM (.inr (.inl .Put)) := by
  set sn := normRun s
  cases hms : sn.measured
  · cases htk : sn.taken
    · refine Eq.trans ?_ (mapEPRFullH_rhs_untaken mode n m k ℓ t (.inr (.inl .Put)) q sn hms htk).symm
      cases hrd : sn.ready
      all_goals
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, hrd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          HProg.eval, tensorHom_sample_right, comp_sample_hom]
        refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
          congrArg (ACLang.sample (Bits n)) (funext fun θ =>
            congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
                congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                  congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                    congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
        epr_route_q
    · refine Eq.trans ?_ (mapEPRFullH_rhs_taken mode n m k ℓ t (.inr (.inl .Put)) q sn hms htk).symm
      cases hrd : sn.ready
      · dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, hrd, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          HProg.eval, tensorHom_sample_right, comp_sample_hom]
        refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
          congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
            congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
              congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                  congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
        rw [tensorHom_def', AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp]
        epr_dsimp
        conv_lhs => rw [case_move_left_to_right]
        conv_rhs => rw [case_move_left_to_right]
        refine (case_eq_of_factor (p := 𝟙 (𝟙_ QSys))
          (q := (Qubits n ◁ AC.Affine.discard (Qubits n)) ≫ (ρ_ (Qubits n)).hom ≫
            (λ_ (Qubits n)).inv ≫ ((λ_ (𝟙_ QSys)).inv ▷ Qubits n)) ?_ ?_).symm
        · epr_route_q; rw [qkron_smul]
        · intro x
          refine hom_ext_pair fun ⟨⟩ ⟨⟩ p₁ p₂ => ?_
          rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
          simp only [single_pair_qkron, single_unit_eq_unitMat]; qroute_simp
      · dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          HProg.eval, tensorHom_sample_right, comp_sample_hom]
        refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
          congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
            congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
              congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                  congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
        rw [tensorHom_def', AC.Register.whiskerLeft_case, ← Category.assoc, AC.Register.comp_case, AC.Register.case_comp]
        epr_dsimp
        refine (case_eq_of_factor
          (p := AC.Affine.discard (Qubits n) ≫ (ρ_ (𝟙_ QSys)).inv) (q := 𝟙 (Qubits n)) ?_ ?_).symm
        · epr_route_q
        · intro x; refine hom_ext_pair fun p₁ p₂ b₁ b₂ => ?_; qroute_simp
  · refine Eq.trans ?_ (mapEPRFullH_rhs_meas mode n m k ℓ t (.inr (.inl .Put)) q sn hms).symm
    dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
    cases sn.ready <;>
      (simp only [hms, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.eval];
        epr_route_q)

private theorem eprFull_port_qm_Pass (q : (PostI n m k ℓ t).Q (.inr (.inl .Pass)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl .Pass))
    letI := (PostI n m k ℓ t).canA (.inr (.inl .Pass))
    ((EPRRunFull mode n m k ℓ t).handle (.inr (.inl .Pass)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl .Pass))) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inl .Pass))) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM (.inr (.inl .Pass)) := by
  set sn := normRun s
  have hms_of_rd : sn.ready = false → sn.measured = false := by
    intro h; simp only [sn, normRun] at h ⊢; simp [h]
  cases hms : sn.measured
  · cases htk : sn.taken
    · refine Eq.trans ?_ (mapEPRFullH_rhs_untaken mode n m k ℓ t (.inr (.inl .Pass)) q sn hms htk).symm
      cases haS : sn.aliceSent <;> cases hrd : sn.ready
      · -- `aliceSent = false, ready = false`: no-op
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, haS, hrd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval,
          tensorHom_sample_right]
        refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
          congrArg (ACLang.sample (Bits n)) (funext fun θ =>
            congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
                congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                  congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                    congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
        epr_route_u
      · -- `aliceSent = false, ready = true`: no-op
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, haS, hrd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval,
          tensorHom_sample_right]
        refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
          congrArg (ACLang.sample (Bits n)) (funext fun θ =>
            congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
                congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                  congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                    congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
        epr_route_u
      · -- THE EPR STEP ON `qm.Pass`: `aliceSent = true, taken = false, ready = false, measured = false`!
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, haS, hrd, Bool.not_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, HProg.eval, tensorHom_sample_right, comp_sample_hom]
        have hstep : ∀ (θ : Bits n) (s' : Bits n → RunState n m k ℓ t),
            eprPassQ n ≫
              (writeQ () none ⊗ₘ
                AC.Register.case (L := 𝟙_ QSys) (R := Qubits n)
                  ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
                  (fun x => (λ_ (Qubits n)).hom ≫ writeP (s' x) (Qubits n))) =
            ACLang.sample (Bits n) fun x =>
              (𝟙_ QSys ◁ ((AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom)) ≫
              (((λ_ (Qubits n)).hom ≫ AC.Affine.discard (Qubits n) ≫ prepBB84 x θ ≫
                  (λ_ (Qubits n)).inv) ≫
                (writeQ () none ⊗ₘ writeP (s' x) (Qubits n))) := by
          intro θ s'
          rw [tensorHom_def', ← Category.assoc, eprPass_measA θ, sample_comp_hom]
          refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x => ?_)
          have htr : ∀ a b : (Qubits n).carrier,
              (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := fun a b => by
            by_cases h : a = b <;> simp [h, Matrix.trace]
          refine hom_ext_u_qq fun a₁ a₂ b₁ b₂ => ?_
          qroute_simp
          simp only [htr]
        dsimp only [PostI, EPost, QIface.sum, QMEAS.E, QMEAS.O, QIface.qInObj, QIface.qOutObj, qObj]
        simp_rw [hstep]
        simp_rw [sample_comm (X := Bits ℓ) (Y := Bits n)]
        conv_lhs => enter [2, θ, 2, π, 2, pa, 2, au]; rw [sample_comm (X := Bits n) (Y := Bits n)]
        simp_rw [sample_comm (X := Seed m t) (Y := Bits n)]
        simp_rw [sample_comm (X := Seed m ℓ) (Y := Bits n)]
        simp_rw [sample_comm (X := TestSet m k) (Y := Bits n)]
        rw [sample_comm (X := Bits n) (Y := Bits n)]
      · -- `aliceSent = true, ready = true`: no-op
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        simp only [hms, htk, haS, hrd, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          HProg.eval, tensorHom_sample_right]
        refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
          congrArg (ACLang.sample (Bits n)) (funext fun θ =>
            congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
              congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
                congrArg (ACLang.sample (Seed m t)) (funext fun au =>
                  congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                    congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
        epr_route_u
    · refine Eq.trans ?_ (mapEPRFullH_rhs_taken mode n m k ℓ t (.inr (.inl .Pass)) q sn hms htk).symm
      dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
      simp only [hms, htk, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, HProg.eval, tensorHom_sample_right]
      refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
        congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
          congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
            congrArg (ACLang.sample (Seed m t)) (funext fun au =>
              congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
      rw [tensorHom_def', AC.Register.whiskerLeft_case, AC.Register.case_comp]
      epr_dsimp
      refine case_eq_of_factor (p := (ρ_ (𝟙_ QSys)).hom) (q := 𝟙 (Qubits n)) ?_ ?_
      · epr_route_u
      · intro x; refine hom_ext_triple_l fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ b₁ b₂ => ?_; qroute_simp
  · have hrdT : sn.ready = true := by
      cases hr : sn.ready with
      | true => rfl
      | false => exact absurd (hms.symm.trans (hms_of_rd hr)) (by decide)
    refine Eq.trans ?_ (mapEPRFullH_rhs_meas mode n m k ℓ t (.inr (.inl .Pass)) q sn hms).symm
    dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
    simp only [hms, hrdT, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval]
    epr_route_u

/-- Helper for purely classical no-op ports when `sn.measured = false`. -/
private theorem noop_unmeas_untaken_eq {QIn QOut Z₁ Z₂ Z₃ Z₄ : QSys}
    (hEq : QIn = QOut) (w : QOut ⟶ Z₁) (d : Z₂ ⟶ Z₃) (wp : Z₃ ⟶ Z₄)
    (h1 : QIn ⊗ Z₂ = QOut ⊗ Z₂) (h2 : QIn ⊗ Z₃ = QOut ⊗ Z₃) :
    eqToHom h1 ≫ (w ⊗ₘ (d ≫ wp)) = (QIn ◁ d) ≫ eqToHom h2 ≫ (w ⊗ₘ wp) := by
  subst hEq
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.id_comp w, ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom]
  simp only [Category.id_comp]

private theorem noop_unmeas_taken_eq {n : ℕ} {QIn QOut Z₁ Z₂ : QSys}
    (hIn : QIn = 𝟙_ QSys) (hOut : QOut = 𝟙_ QSys)
    (w : QOut ⟶ Z₁) (θ : Bits n) (wp : Bits n → (Qubits n ⟶ Z₂))
    (h1 : QIn ⊗ (Qubits n ⊗ Qubits n) = QOut ⊗ (Qubits n ⊗ Qubits n))
    (h2 : QIn ⊗ Qubits n = QOut ⊗ Qubits n) :
    eqToHom h1 ≫
        (w ⊗ₘ AC.Register.case (X := Bits n) (L := 𝟙_ QSys) (R := Qubits n)
          ((measBB84 θ ▷ Qubits n) ≫ (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv)
          (fun x => (λ_ (Qubits n)).hom ≫ wp x)) =
      AC.Register.case (X := Bits n) (L := QIn) (R := Qubits n)
        (QIn ◁ (measBB84 θ ▷ Qubits n))
        (fun x => eqToHom h2 ≫ (w ⊗ₘ wp x)) := by
  subst hIn; subst hOut
  simp only [eqToHom_refl, Category.id_comp]
  rw [tensorHom_def', AC.Register.whiskerLeft_case, AC.Register.case_comp]
  refine case_eq_of_factor (p := (ρ_ (𝟙_ QSys)).hom) (q := 𝟙 (Qubits n)) ?_ ?_
  · refine hom_ext_u_qq fun a₁ a₂ b₁ b₂ => ?_; qroute_simp
  · intro x
    refine hom_ext_pair fun p₁ p₂ b₁ b₂ => ?_
    rcases p₁ with ⟨⟨⟩, ⟨⟩⟩; rcases p₂ with ⟨⟨⟩, ⟨⟩⟩
    rw [single_pair_qkron (𝟙_ QSys) (𝟙_ QSys), single_unit_eq_unitMat]
    qroute_simp

private theorem eprFull_port_noop_unmeas (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) (hqIn : (PostI n m k ℓ t).qIn j = none)
    (hqOut : (PostI n m k ℓ t).qOut j = none)
    (hms : (normRun s).measured = false)
    (a : (PostI n m k ℓ t).A j)
    (hL :
      letI := (PostI n m k ℓ t).canA j
      ((EPRRunFull mode n m k ℓ t).handle j q (normRun s)).eval
        (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
      eqToHom (show (PostI n m k ℓ t).qInObj j ⊗ (Qubits n ⊗ Qubits n) =
          (PostI n m k ℓ t).qOutObj j ⊗ (Qubits n ⊗ Qubits n) from by
        change qObj ((PostI n m k ℓ t).qIn j) ⊗ (Qubits n ⊗ Qubits n) =
          qObj ((PostI n m k ℓ t).qOut j) ⊗ (Qubits n ⊗ Qubits n)
        rw [hqIn, hqOut]) ≫
        (writeQ a ((PostI n m k ℓ t).qOut j) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)))
    (hR : ∀ x θ π pa au θ' kIdeal,
      letI := (PostI n m k ℓ t).canA j
      ((RUN mode.toRunMode n m k ℓ t).handle j q
        { normRun s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal }).eval
        (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n)) =
      eqToHom (show (PostI n m k ℓ t).qInObj j ⊗ Qubits n =
          (PostI n m k ℓ t).qOutObj j ⊗ Qubits n from by
        change qObj ((PostI n m k ℓ t).qIn j) ⊗ Qubits n =
          qObj ((PostI n m k ℓ t).qOut j) ⊗ Qubits n
        rw [hqIn, hqOut]) ≫
        (writeQ a ((PostI n m k ℓ t).qOut j) ⊗ₘ
          writeP (X := RunState n m k ℓ t) { normRun s with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal } (Qubits n))) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    ((EPRRunFull mode n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM j := by
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  set sn := normRun s
  cases htk : sn.taken
  · refine Eq.trans ?_ (mapEPRFullH_rhs_untaken mode n m k ℓ t j q sn hms htk).symm
    rw [hL]
    have hR' : ∀ x θ π pa au θ' kIdeal,
        (runHandle mode.toRunMode n m k ℓ t j q
          { sn with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := false, measured := false }).eval
          (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n)) =
        eqToHom (show (PostI n m k ℓ t).qInObj j ⊗ Qubits n =
            (PostI n m k ℓ t).qOutObj j ⊗ Qubits n from by
          change qObj ((PostI n m k ℓ t).qIn j) ⊗ Qubits n =
            qObj ((PostI n m k ℓ t).qOut j) ⊗ Qubits n
          rw [hqIn, hqOut]) ≫
          (writeQ a ((PostI n m k ℓ t).qOut j) ⊗ₘ
            writeP (X := RunState n m k ℓ t)
              { sn with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := false, measured := false } (Qubits n)) := by
      intro x θ π pa au θ' kIdeal
      have := hR x θ π pa au θ' kIdeal
      simpa only [sn, hms, htk] using this
    simp only [hR', mapEPRFullH, hms, htk, Bool.false_eq_true, ↓reduceIte,
      tensorHom_sample_right, comp_sample_hom]
    refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
      congrArg (ACLang.sample (Bits n)) (funext fun θ =>
        congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
          congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
            congrArg (ACLang.sample (Seed m t)) (funext fun au =>
              congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
                congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_)))))))
    exact noop_unmeas_untaken_eq
      (show (PostI n m k ℓ t).qInObj j = (PostI n m k ℓ t).qOutObj j from by
        change qObj ((PostI n m k ℓ t).qIn j) = qObj ((PostI n m k ℓ t).qOut j); rw [hqIn, hqOut])
      (writeQ a ((PostI n m k ℓ t).qOut j))
      ((AC.Affine.discard (Qubits n) ▷ Qubits n) ≫ (λ_ (Qubits n)).hom)
      (writeP (X := RunState n m k ℓ t)
        { sn with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := false, measured := false } (Qubits n))
      _ _
  · refine Eq.trans ?_ (mapEPRFullH_rhs_taken mode n m k ℓ t j q sn hms htk).symm
    rw [hL]
    have hR' : ∀ x θ π pa au θ' kIdeal,
        (runHandle mode.toRunMode n m k ℓ t j q
          { sn with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := true, measured := false }).eval
          (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n)) =
        eqToHom (show (PostI n m k ℓ t).qInObj j ⊗ Qubits n =
            (PostI n m k ℓ t).qOutObj j ⊗ Qubits n from by
          change qObj ((PostI n m k ℓ t).qIn j) ⊗ Qubits n =
            qObj ((PostI n m k ℓ t).qOut j) ⊗ Qubits n
          rw [hqIn, hqOut]) ≫
          (writeQ a ((PostI n m k ℓ t).qOut j) ⊗ₘ
            writeP (X := RunState n m k ℓ t)
              { sn with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := true, measured := false } (Qubits n)) := by
      intro x θ π pa au θ' kIdeal
      have := hR x θ π pa au θ' kIdeal
      simpa only [sn, hms, htk] using this
    simp only [hR', mapEPRFullH, hms, htk, Bool.false_eq_true, ↓reduceIte,
      tensorHom_sample_right, comp_sample_hom]
    refine congrArg (ACLang.sample (Bits n)) (funext fun θ =>
      congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
        congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
          congrArg (ACLang.sample (Seed m t)) (funext fun au =>
            congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
              congrArg (ACLang.sample (Bits ℓ)) (funext fun kIdeal => ?_))))))
    have hIn : (PostI n m k ℓ t).qInObj j = 𝟙_ QSys := by
      change qObj ((PostI n m k ℓ t).qIn j) = 𝟙_ QSys; rw [hqIn]
    have hOut : (PostI n m k ℓ t).qOutObj j = 𝟙_ QSys := by
      change qObj ((PostI n m k ℓ t).qOut j) = 𝟙_ QSys; rw [hqOut]
    exact noop_unmeas_taken_eq (n := n)
      (QIn := (PostI n m k ℓ t).qInObj j) (QOut := (PostI n m k ℓ t).qOutObj j)
      (Z₁ := (PostI n m k ℓ t).iface.Out j) (Z₂ := AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n)
      hIn hOut
      (writeQ a ((PostI n m k ℓ t).qOut j)) θ
      (fun x => writeP (X := RunState n m k ℓ t)
        { sn with x, θ, π, pa, au, θ', y := fun _ => false, kIdeal, taken := true, measured := false } (Qubits n))
      (by rw [hIn, hOut]) (by rw [hIn, hOut])

private theorem eprFull_port_classical (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t)
    (hj : match j with
      | .inl (.inl .Get) | .inl (.inr .Get) | .inr (.inr _) => True
      | _ => False) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    ((EPRRunFull mode n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ mapEPRFullH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapEPRFullH n m k ℓ t (normRun s)) ≫
      (RUN mode.toRunMode n m k ℓ t).stepM j := by
  cases hms : (normRun s).measured
  · have hba : (normRun s).baDelivered = false := by simp only [normRun] at hms ⊢; simp [hms]
    have han : (normRun s).answered = false := by simp only [normRun] at hba ⊢; simp [hba]
    have hjd : (normRun s).judged = false := by simp only [normRun] at hms ⊢; simp [hms]
    have hab_eq : { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } = normRun s := by
      rw [han, Bool.or_false]
    have hba_eq : { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } = normRun s := by
      rw [hms, Bool.or_false]
    have hvb_eq : { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } = normRun s := by
      rw [hjd, Bool.or_false]
    rcases j with (a | b) | (e | e | e | e)
    · cases a with
      | Start => exact False.elim hj
      | Get =>
        exact eprFull_port_noop_unmeas mode n m k ℓ t (.inl (.inl .Get)) q s rfl rfl hms none
          (by simp only [EPRRunFull, hba, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, hba, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
    · cases b with
      | Start => exact False.elim hj
      | Get =>
        exact eprFull_port_noop_unmeas mode n m k ℓ t (.inl (.inr .Get)) q s rfl rfl hms none
          (by simp only [EPRRunFull, hms, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, hms, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
    · exact False.elim hj
    · cases e
      · exact eprFull_port_noop_unmeas mode n m k ℓ t (.inr (.inr (.inl .Read))) q s rfl rfl hms none
          (by simp only [EPRRunFull, han, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, han, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
      · exact eprFull_port_noop_unmeas mode n m k ℓ t (.inr (.inr (.inl .Deliver))) q s rfl rfl hms ()
          (by simp only [EPRRunFull, HProg.eval_pure]; rw [hab_eq, eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, HProg.eval_pure, han, Bool.or_false, eqToHom_refl, Category.id_comp])
    · cases e
      · exact eprFull_port_noop_unmeas mode n m k ℓ t (.inr (.inr (.inr (.inl .Read)))) q s rfl rfl hms none
          (by simp only [EPRRunFull, hms, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, hms, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
      · exact eprFull_port_noop_unmeas mode n m k ℓ t (.inr (.inr (.inr (.inl .Deliver)))) q s rfl rfl hms ()
          (by simp only [EPRRunFull, HProg.eval_pure]; rw [hba_eq, eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, HProg.eval_pure, hms, Bool.or_false, eqToHom_refl, Category.id_comp])
    · cases e
      · exact eprFull_port_noop_unmeas mode n m k ℓ t (.inr (.inr (.inr (.inr .Read)))) q s rfl rfl hms none
          (by simp only [EPRRunFull, hjd, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, hjd, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]; rw [eqToHom_refl, Category.id_comp])
      · exact eprFull_port_noop_unmeas mode n m k ℓ t (.inr (.inr (.inr (.inr .Deliver)))) q s rfl rfl hms ()
          (by simp only [EPRRunFull, HProg.eval_pure]; rw [hvb_eq, eqToHom_refl, Category.id_comp])
          (fun _ _ _ _ _ _ _ => by simp only [RUN, runHandle, HProg.eval_pure, hjd, Bool.or_false, eqToHom_refl, Category.id_comp])
  · refine Eq.trans ?_ (mapEPRFullH_rhs_meas mode n m k ℓ t j q (normRun s) hms).symm
    rcases j with (a | b) | (e | e | e | e)
    · cases a with
      | Start => exact False.elim hj
      | Get =>
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        split_ifs <;> (simp only [hms, ↓reduceIte, HProg.eval]; epr_route_u)
    · cases b with
      | Start => exact False.elim hj
      | Get =>
        dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]
        split_ifs <;> (simp only [hms, ↓reduceIte, HProg.eval]; epr_route_u)
    · exact False.elim hj
    · cases e <;> (dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]; simp only [hms, ↓reduceIte, HProg.eval]; epr_route_u)
    · cases e <;> (dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]; simp only [hms, ↓reduceIte, HProg.eval]; epr_route_u)
    · cases e <;> (dsimp only [EPRRunFull, RUN, runHandle, mapEPRFullH]; simp only [hms, ↓reduceIte, HProg.eval]; epr_route_u)

/-- **Hop 1**: exact `0`-error simulation `EPRRunFull mode ⟶ RUN mode.toRunMode`. -/
def eprFullToRunHomOn :
    AC.Resource.HomOn (EPRRunFull mode n m k ℓ t).res (RUN mode.toRunMode n m k ℓ t).res :=
  HSystem.homOn_of_ports (EPRRunFull mode n m k ℓ t) (RUN mode.toRunMode n m k ℓ t)
    normRun (mapEPRFullH n m k ℓ t) (eprFull_initN mode n m k ℓ t) (eprFull_stepN mode n m k ℓ t)
    (eprFull_init mode n m k ℓ t) fun j q s => by
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · exact eprFull_port_A_Start mode n m k ℓ t q s
        · exact eprFull_port_classical mode n m k ℓ t (.inl (.inl .Get)) q s trivial
      · cases b
        · exact eprFull_port_B_Start mode n m k ℓ t q s
        · exact eprFull_port_classical mode n m k ℓ t (.inl (.inr .Get)) q s trivial
      · cases e
        · exact eprFull_port_qm_Take mode n m k ℓ t q s
        · exact eprFull_port_qm_Put mode n m k ℓ t q s
        · exact eprFull_port_qm_Pass mode n m k ℓ t q s
      · exact eprFull_port_classical mode n m k ℓ t (.inr (.inr (.inl e))) q s trivial
      · exact eprFull_port_classical mode n m k ℓ t (.inr (.inr (.inr (.inl e)))) q s trivial
      · exact eprFull_port_classical mode n m k ℓ t (.inr (.inr (.inr (.inr e)))) q s trivial

end Hop1

/-! ## Hop 2: `EPRRunFull mode ⟶ EPRRun mode` (pure classical state quotient) -/

section Hop2

variable (mode : EPRMode) (n m k ℓ t : ℕ)

/-- Purely classical projection from `RunState` to `EPRState`: forgets `(x, y, kIdeal)` after
`measured = true`, keeping only `(pubMsg, bobBases, pass, keyOut, lateX, lateθ)` and the flags. -/
def toEPRState (s : RunState n m k ℓ t) : EPRState n m k ℓ t :=
  if s.measured then
    { pubMsg := s.msg
      bobBases := s.θ'
      pass := s.pass
      keyOut := if s.pass then
          match mode with
          | .mid => aliceKey s.x s.θ s.π s.pa s.θ'
          | .ideal => some s.kIdeal
        else none
      lateX := if s.taken then fun _ => false else s.x
      lateθ := if s.taken then fun _ => false else s.θ
      aliceSent := s.aliceSent, taken := s.taken, ready := s.ready, measured := true,
      baDelivered := s.baDelivered, answered := s.answered, abDelivered := s.abDelivered,
      judged := s.judged, vbDelivered := s.vbDelivered }
  else
    { defaultEPRState n m k ℓ t with
      aliceSent := s.aliceSent, taken := s.taken, ready := s.ready, measured := false,
      baDelivered := s.baDelivered, answered := s.answered, abDelivered := s.abDelivered,
      judged := s.judged, vbDelivered := s.vbDelivered }

/-- State map `EPRRunFull mode ⟶ EPRRun mode`: identity on `Qubits n ⊗ Qubits n`. -/
def mapToEPRH (s : RunState n m k ℓ t) :
    Qubits n ⊗ Qubits n ⟶ AC.reg QSys (EPRState n m k ℓ t) ⊗ (Qubits n ⊗ Qubits n) :=
  writeP (toEPRState mode n m k ℓ t s) (Qubits n ⊗ Qubits n)

private theorem toEPR_init :
    (EPRRunFull mode n m k ℓ t).init.eval (mapToEPRH mode n m k ℓ t) =
      (EPRRun mode n m k ℓ t).initM := by
  dsimp only [EPRRunFull, EPRRun, eprRunInit, HSystem.initM, HProg.eval, mapToEPRH, toEPRState,
    defaultRunState, defaultEPRState]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem toEPRState_upd_flags (s s' : RunState n m k ℓ t)
    (hx : s'.x = s.x) (hθ : s'.θ = s.θ) (hπ : s'.π = s.π) (hpa : s'.pa = s.pa)
    (hau : s'.au = s.au) (hθ' : s'.θ' = s.θ') (hy : s'.y = s.y) (hkI : s'.kIdeal = s.kIdeal)
    (hms : s.measured = true) (hms' : s'.measured = true) :
    toEPRState mode n m k ℓ t s' =
      { toEPRState mode n m k ℓ t s with
        lateX := if s'.taken then fun _ => false else s.x,
        lateθ := if s'.taken then fun _ => false else s.θ,
        aliceSent := s'.aliceSent, taken := s'.taken, ready := s'.ready, measured := true,
        baDelivered := s'.baDelivered, answered := s'.answered, abDelivered := s'.abDelivered,
        judged := s'.judged, vbDelivered := s'.vbDelivered } := by
  simp only [toEPRState, hms, hms', ↓reduceIte, EPRState.mk.injEq, and_true]
  refine ⟨?_, hθ', ?_, ?_, by rw [hx], by rw [hθ]⟩
  · simp only [RunState.msg, hx, hθ, hπ, hpa, hau, hθ']
  · simp only [RunState.pass, RunState.finish, RunState.msg, hx, hθ, hπ, hpa, hau, hθ', hy]
  · have hpass : s'.pass = s.pass := by
      simp only [RunState.pass, RunState.finish, RunState.msg, hx, hθ, hπ, hpa, hau, hθ', hy]
    rw [hpass, hx, hθ, hπ, hpa, hθ', hkI]

private theorem toEPR_port (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    ((EPRRunFull mode n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ mapToEPRH mode n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapToEPRH mode n m k ℓ t (normRun s)) ≫
      (EPRRun mode n m k ℓ t).stepM j := by
  set sn := normRun s
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  dsimp only [mapToEPRH]
  rw [EPRRun_step_written mode n m k ℓ t j q (toEPRState mode n m k ℓ t sn)]
  have hba_ms : sn.baDelivered = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  have han_ms : sn.answered = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; intro h; exact h.2.2
  have hjd_ms : sn.judged = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; intro h; exact h.1.2
  rcases j with (a | b) | (e | e | e | e)
  · cases a
    · -- A.Start
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · simp only [HProg.eval_pure]
        rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with aliceSent := true }
          rfl rfl rfl rfl rfl rfl rfl rfl hms hms]
        simp only [toEPRState, hms, ↓reduceIte]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        simp only [HProg.eval_pure, toEPRState, hmsF, Bool.false_eq_true, ↓reduceIte]
    · -- A.Get
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · have hcond_eq : ((toEPRState mode n m k ℓ t sn).aliceSent && (toEPRState mode n m k ℓ t sn).baDelivered) =
            (sn.aliceSent && sn.baDelivered) := by simp only [toEPRState, hms, ↓reduceIte]
        rw [hcond_eq]
        cases hcond : (sn.aliceSent && sn.baDelivered)
        · simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
        · simp only [↓reduceIte, HProg.eval_pure]
          rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with answered := true }
            rfl rfl rfl rfl rfl rfl rfl rfl hms hms]
          refine congrArg₂ (· ⊗ₘ ·) (congrArg (fun a => writeQ a none) ?_) (congrArg (fun x => writeP x _) ?_)
          · simp only [toEPRState, hms, ↓reduceIte, RunState.aKey, EPRMode.toRunMode]
            cases sn.vbDelivered <;> cases sn.pass <;> cases mode <;>
              simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          · simp only [toEPRState, hms, ↓reduceIte]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        have hbaF : sn.baDelivered = false := by
          cases hb : sn.baDelivered with
          | false => rfl
          | true => exact absurd (hmsF.symm.trans (hba_ms hb)) Bool.false_ne_true
        simp only [toEPRState, hmsF, hbaF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
  · cases b
    · -- B.Start
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      cases hms : sn.measured
      · cases hrd : sn.ready
        · simp only [toEPRState, hms, hrd, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
        · cases htk : sn.taken <;>
            (simp only [toEPRState, hms, hrd, htk, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
              HProg.eval, finishEPRState, defaultEPRState]; rfl)
      · simp only [toEPRState, hms, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
    · -- B.Get
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · have hab_eq : ((toEPRState mode n m k ℓ t sn).measured && (toEPRState mode n m k ℓ t sn).abDelivered) =
            sn.abDelivered := by simp only [toEPRState, hms, Bool.true_and, ↓reduceIte]
        rw [hms, Bool.true_and, hab_eq]
        cases hab : sn.abDelivered
        · simp only [Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
        · simp only [↓reduceIte, HProg.eval_pure]
          rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with measured := true, abDelivered := true, judged := true }
            rfl rfl rfl rfl rfl rfl rfl rfl hms rfl]
          refine congrArg₂ (· ⊗ₘ ·) (congrArg (fun a => writeQ a none) ?_) (congrArg (fun x => writeP x _) ?_)
          · simp only [toEPRState, hms, ↓reduceIte, RunState.bKey, EPRMode.toRunMode]
            cases sn.pass <;> cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [toEPRState, hms, hab, ↓reduceIte]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        simp only [toEPRState, hmsF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
  · cases e
    · -- qm.Take
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · by_cases hG : (sn.aliceSent && !sn.taken) = true
        · have htk : sn.taken = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hG).2
          have hGe : ((toEPRState mode n m k ℓ t sn).aliceSent && !(toEPRState mode n m k ℓ t sn).taken) = true := by
            simp only [toEPRState, hms, ↓reduceIte]; exact hG
          have hM : (toEPRState mode n m k ℓ t sn).measured = true := by simp only [toEPRState, hms, ↓reduceIte]
          simp only [hG, hGe, hms, hM, ↓reduceIte, HProg.eval_map, HProg.eval_pure]
          rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with taken := true, measured := true }
            rfl rfl rfl rfl rfl rfl rfl rfl hms rfl]
          simp only [toEPRState, hms, htk, Bool.false_eq_true, ↓reduceIte]
        · have hGF : (sn.aliceSent && !sn.taken) = false := Bool.eq_false_iff.mpr hG
          have hGeF : ((toEPRState mode n m k ℓ t sn).aliceSent && !(toEPRState mode n m k ℓ t sn).taken) = false := by
            simp only [toEPRState, hms, ↓reduceIte]; exact hGF
          simp only [hGF, hGeF, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        cases haS : sn.aliceSent <;> cases htk : sn.taken <;>
          simp only [toEPRState, hmsF, haS, htk, Bool.not_false, Bool.not_true, Bool.and_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure]
    · -- qm.Put
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · by_cases hrd : (!sn.ready) = true
        · have hRe : (!(toEPRState mode n m k ℓ t sn).ready) = true := by
            simp only [toEPRState, hms, ↓reduceIte]; exact hrd
          simp only [hrd, hRe, ↓reduceIte, HProg.eval_map, HProg.eval_pure]
          rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with ready := true }
            rfl rfl rfl rfl rfl rfl rfl rfl hms hms]
          simp only [toEPRState, hms, ↓reduceIte]
        · have hrdF : (!sn.ready) = false := Bool.eq_false_iff.mpr hrd
          have hReF : (!(toEPRState mode n m k ℓ t sn).ready) = false := by
            simp only [toEPRState, hms, ↓reduceIte]; exact hrdF
          simp only [hrdF, hReF, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        cases hrd : sn.ready <;>
          simp only [toEPRState, hmsF, hrd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_map, HProg.eval_pure]
    · -- qm.Pass
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      cases hms : sn.measured
      · cases haS : sn.aliceSent <;> cases htk : sn.taken <;> cases hrd : sn.ready <;>
          simp only [toEPRState, hms, haS, htk, hrd, Bool.not_false, Bool.not_true, Bool.and_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure]
      · have hrdT : sn.ready = true := by
          simp only [sn, normRun] at hms ⊢
          exact (Bool.and_eq_true _ _ |>.mp hms).2
        simp only [toEPRState, hms, hrdT, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          HProg.eval_pure]
  · cases e
    · -- ab.Read
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      cases hms : sn.measured
      · have hanF : sn.answered = false := by
          cases ha : sn.answered with
          | false => rfl
          | true => exact absurd (hms.symm.trans (han_ms ha)) Bool.false_ne_true
        simp only [toEPRState, hms, hanF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
      · simp only [toEPRState, hms, ↓reduceIte, HProg.eval_pure]
    · -- ab.Deliver
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · simp only [HProg.eval_pure]
        rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with abDelivered := sn.abDelivered || sn.answered }
          rfl rfl rfl rfl rfl rfl rfl rfl hms hms]
        simp only [toEPRState, hms, ↓reduceIte]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        simp only [toEPRState, hmsF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
  · cases e
    · -- ba.Read
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      cases hms : sn.measured <;>
        simp only [toEPRState, hms, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
    · -- ba.Deliver
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · simp only [HProg.eval_pure]
        rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with baDelivered := sn.baDelivered || sn.measured }
          rfl rfl rfl rfl rfl rfl rfl rfl hms hms]
        simp only [toEPRState, hms, ↓reduceIte]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        simp only [toEPRState, hmsF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
  · cases e
    · -- vb.Read
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      cases hms : sn.measured
      · have hjdF : sn.judged = false := by
          cases hj : sn.judged with
          | false => rfl
          | true => exact absurd (hms.symm.trans (hjd_ms hj)) Bool.false_ne_true
        simp only [toEPRState, hms, hjdF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
      · simp only [toEPRState, hms, ↓reduceIte, HProg.eval_pure]
    · -- vb.Deliver
      dsimp only [EPRRunFull, EPRRun, eprRunHandle]
      by_cases hms : sn.measured = true
      · simp only [HProg.eval_pure]
        rw [toEPRState_upd_flags mode n m k ℓ t sn { sn with vbDelivered := sn.vbDelivered || sn.judged }
          rfl rfl rfl rfl rfl rfl rfl rfl hms hms]
        simp only [toEPRState, hms, ↓reduceIte]
      · have hmsF : sn.measured = false := Bool.eq_false_iff.mpr hms
        simp only [toEPRState, hmsF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]

/-- **Hop 2**: exact `0`-error purely classical quotient `EPRRunFull mode ⟶ EPRRun mode`. -/
def eprFullToEPRHomOn :
    AC.Resource.HomOn (EPRRunFull mode n m k ℓ t).res (EPRRun mode n m k ℓ t).res :=
  HSystem.homOn_of_ports (EPRRunFull mode n m k ℓ t) (EPRRun mode n m k ℓ t)
    normRun (mapToEPRH mode n m k ℓ t) (eprFull_initN mode n m k ℓ t) (eprFull_stepN mode n m k ℓ t)
    (toEPR_init mode n m k ℓ t) (toEPR_port mode n m k ℓ t)

/-- **Stage S3a**: for `mode ∈ {.mid, .ideal}`, every distinguisher observes the exact same
probability on `RUN mode.toRunMode` and on `EPRRun mode`. -/
theorem obs_run_eq_epr (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    (AC.attach D ((RUN mode.toRunMode n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((EPRRun mode n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
  let h1 := (eprFullToRunHomOn mode n m k ℓ t).restrict (postRel n m k ℓ t)
  let h2 := (eprFullToEPRHomOn mode n m k ℓ t).restrict (postRel n m k ℓ t)
  have eq1 : (AC.attach D ((EPRRunFull mode n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((RUN mode.toRunMode n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    (h1.normalSelf.under D).obs_eq.symm.trans (h1.normalHom.under D).obs_eq
  have eq2 : (AC.attach D ((EPRRunFull mode n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((EPRRun mode n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    (h2.normalSelf.under D).obs_eq.symm.trans (h2.normalHom.under D).obs_eq
  exact eq1.symm.trans eq2

end Hop2

end

end ACBB84.PostEPR

