/-
# Stage S2: Correctness (`RUN .real ≈[2^{-t}] RUN .mid`)

Proves that every adaptive quantum distinguisher has advantage at most `2^{-t}` between `RUN .real`
(where Bob outputs `bobFinish`'s own key `hash pa (rawKey y p π)`) and `RUN .mid` (where Bob
outputs Alice's key `aliceKey x θ π pa θ'` whenever `bobFinish` accepts), using the shared
`ACQKD.PostEngine` supermartingale machinery.
-/
import ACBB84.Proofs.PostRun
import ACQKD.PostEngine

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD ACQKD.PostEngine
  ACBB84.Proofs ACBB84.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACBB84.PostCorrect

noncomputable section

export ACQuantum.Route (hsys_atState_stepM expectV_case_hsys_le expectV_branch_pure resToConv)

/-! ## `RUN_defer`: defers drawing `au : Seed m t` to `A.Get` -/

/-- Initial program of `RUN_defer`. -/
def runDeferInit (n m k ℓ t : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n) (RunState n m k ℓ t) :=
  .draw (Bits n) inferInstance inferInstance inferInstance fun x =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
  .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
  .map (vacuum n) <|
  .pure { x, θ, π, pa, au := Classical.ofNonempty, θ', y := fun _ => false, kIdeal,
          aliceSent := false, taken := false, ready := false, measured := false,
          baDelivered := false, answered := false, abDelivered := false,
          judged := false, vbDelivered := false }

/-- Step handler of `RUN_defer`. -/
def runDeferHandle (mode : RunMode) (n m k ℓ t : ℕ) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ Qubits n)
      ((PostI n m k ℓ t).qOutObj j ⊗ Qubits n)
      ((PostI n m k ℓ t).A j × RunState n m k ℓ t)
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then
        if !s.answered then
          .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
          let s' := { s with au, answered := true }
          .pure (s'.aKey mode, s')
        else
          .pure (s.aKey mode, s)
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.ready && !s.measured && !s.answered then
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (vacuum n ▷ Qubits n)) <|
        .meas (Bits n) inferInstance
          ((β_ (Qubits n) (Qubits n)).hom ≫ (measBB84 s.θ' ▷ Qubits n) ≫
            (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv) fun y =>
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv) <|
          .pure ((), { s with y := y, measured := true })
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered && s.answered then
        .pure (s.bKey mode, { s with judged := true })
      else
        .pure (none, s)
  | j, q, s => runHandle mode n m k ℓ t j q s

/-- `RUN` with `au : Seed m t` deferred from `init` to `A.Get`. -/
abbrev RUN_defer (mode : RunMode) (n m k ℓ t : ℕ) : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n
  init := runDeferInit n m k ℓ t
  handle := runDeferHandle mode n m k ℓ t

/-! ## Step 1: Exact simulation `RUN_defer mode ⟶ RUN mode` up to `normRun` -/

section Stage2
variable (n m k ℓ t : ℕ)

/-- State map from `RUN_defer mode` to `RUN mode`: draws `au` uniformly if `¬ s.answered`. -/
def mapDeferH (s : RunState n m k ℓ t) :
    Qubits n ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n :=
  if s.answered then writeP s (Qubits n)
  else ACLang.sample (Seed m t) (fun au => writeP { s with au } (Qubits n))

private theorem normRun_defer_answered (s : RunState n m k ℓ t) (au' : Seed m t)
    (h : (normRun s).aliceSent = true ∧ (normRun s).baDelivered = true) :
    normRun { normRun s with au := au', answered := true } =
      { normRun s with au := au', answered := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_not_answered_deps (s : RunState n m k ℓ t)
    (h : (normRun s).answered = false) :
    (normRun s).abDelivered = false ∧ (normRun s).judged = false ∧ (normRun s).vbDelivered = false := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_not_measured_not_answered (s : RunState n m k ℓ t)
    (h : (normRun s).measured = false) : (normRun s).answered = false := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_step_eq (s : RunState n m k ℓ t) :
    normRun (normRun s) = normRun s ∧
    normRun { normRun s with aliceSent := true } = { normRun s with aliceSent := true } ∧
    normRun { normRun s with taken := true } = { normRun s with taken := true } ∧
    normRun { normRun s with ready := true } = { normRun s with ready := true } ∧
    normRun { normRun s with taken := true, ready := true } = { normRun s with taken := true, ready := true } ∧
    normRun { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } =
      { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } ∧
    normRun { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } =
      { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } ∧
    normRun { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } =
      { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals (revert aS rd ms baD an abD jd vbD; decide)

private theorem normRun_defer_measured (s : RunState n m k ℓ t) (y' : Bits n)
    (h : (normRun s).ready = true) :
    normRun { normRun s with y := y', measured := true } = { normRun s with y := y', measured := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_defer_judged (s : RunState n m k ℓ t)
    (h : (normRun s).measured = true ∧ (normRun s).abDelivered = true) :
    normRun { normRun s with judged := true } = { normRun s with judged := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

/-- Exact `0`-error simulation `RUN_defer mode ⟶ RUN mode` up to `normRun`. -/
def deferSimHomOn (mode : RunMode) :
    AC.Resource.HomOn (RUN_defer mode n m k ℓ t).res (RUN mode n m k ℓ t).res := by
  refine HSystem.homOn_of_ports (RUN_defer mode n m k ℓ t) (RUN mode n m k ℓ t)
    normRun (mapDeferH n m k ℓ t)
    (by dsimp only [RUN_defer, runDeferInit, HSystem.initM]; simp only [HProg.eval, normRun, Bool.and_false])
    (fun j q s => by
      dsimp only
      let _ := (PostI n m k ℓ t).canA j
      have ⟨hId, hAS, hTk, hRd, hTR, hAB, hBA, hVB⟩ := normRun_step_eq n m k ℓ t s
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · simp only [runDeferHandle, runHandle, HProg.eval, hAS]
        · dsimp only [runDeferHandle]
          split_ifs with h1 h2
          · simp only [HProg.eval, normRun_defer_answered n m k ℓ t s _ (Bool.and_eq_true _ _ |>.mp h1)]
          · simp only [HProg.eval, hId]
          · simp only [HProg.eval, hId]
      · cases b
        · dsimp only [runDeferHandle]
          split_ifs with h
          · simp only [HProg.eval, normRun_defer_measured n m k ℓ t s _
              (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1]
          · simp only [HProg.eval, hId]
        · dsimp only [runDeferHandle]
          split_ifs with h
          · simp only [HProg.eval, normRun_defer_judged n m k ℓ t s
              (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1)]
          · simp only [HProg.eval, hId]
      · cases e
        · dsimp only [runDeferHandle, runHandle]; split_ifs <;> simp only [HProg.eval, hTk, hId]
        · dsimp only [runDeferHandle, runHandle]; split_ifs <;> simp only [HProg.eval, hRd, hId]
        · dsimp only [runDeferHandle, runHandle]; split_ifs <;> simp only [HProg.eval, hTR, hId]
      · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval, hId, hAB]
      · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval, hId, hBA]
      · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval, hId, hVB])
    (by
      dsimp only [RUN_defer, runDeferInit, RUN, runInit, HSystem.initM]
      simp only [HProg.eval_map, HProg.eval_pure, eval_draw_eq, mapDeferH, Bool.false_eq_true, ↓reduceIte,
        comp_sample_hom]
      refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
        congrArg (ACLang.sample (Bits n)) (funext fun θ =>
          congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
            congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa => ?_))))
      simp_rw [sample_comm (X := Bits ℓ) (Y := Seed m t)]
      rw [sample_comm (X := Bits n) (Y := Seed m t)])
    (fun j q s => by
      let _ := (PostI n m k ℓ t).canQ j
      let _ := (PostI n m k ℓ t).canA j
      set sn := normRun s
      cases han : sn.answered
      · obtain ⟨habF, hjdF, hvbF⟩ := normRun_not_answered_deps n m k ℓ t s han
        have habF : sn.abDelivered = false := habF
        have hjdF : sn.judged = false := hjdF
        have hvbF : sn.vbDelivered = false := hvbF
        dsimp only [mapDeferH]
        simp only [han, Bool.false_eq_true, ↓reduceIte]
        rw [tensorHom_sample_right, sample_comp_hom]
        simp_rw [RUN_step_written mode n m k ℓ t j q]
        rcases j with (a | b) | (e | e | e | e)
        · cases a
          · simp only [runDeferHandle, runHandle, HProg.eval_pure, han, Bool.false_eq_true, ↓reduceIte,
              tensorHom_sample_right]
          · dsimp only [runDeferHandle, runHandle]
            by_cases hG : (sn.aliceSent && sn.baDelivered) = true
            · simp only [hG, han, hvbF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                eval_draw_eq, HProg.eval_pure, RunState.aKey]
            · simp only [hG, han, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, tensorHom_sample_right]
        · cases b
          · dsimp only [runDeferHandle, runHandle]
            simp only [han, Bool.not_false, Bool.and_true]
            by_cases hM : (sn.ready && !sn.measured) = true
            · simp only [hM, ↓reduceIte, HProg.eval_meas, HProg.eval_map, HProg.eval_pure,
                Bool.false_eq_true, tensorHom_sample_right, comp_sample_hom, case_sample]
            · simp only [hM, ↓reduceIte, HProg.eval_pure, han, Bool.false_eq_true, tensorHom_sample_right]
          · simp only [runDeferHandle, runHandle, habF, han, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, tensorHom_sample_right]
        · cases e <;> dsimp only [runDeferHandle, runHandle] <;>
            split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, han, Bool.false_eq_true, ↓reduceIte,
              tensorHom_sample_right, comp_sample_hom]
        · cases e <;> simp only [runDeferHandle, runHandle, han, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_pure, tensorHom_sample_right]
        · cases e <;> simp only [runDeferHandle, runHandle, han, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_pure, tensorHom_sample_right]
        · cases e <;> simp only [runDeferHandle, runHandle, hjdF, han, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte, HProg.eval_pure, tensorHom_sample_right]
      · have hms : sn.measured = true := by
          cases h : sn.measured
          · exact Bool.noConfusion ((normRun_not_measured_not_answered n m k ℓ t s h).symm.trans han)
          · rfl
        dsimp only [mapDeferH]
        simp only [han, ↓reduceIte]
        rw [RUN_step_written mode n m k ℓ t j q sn]
        rcases j with (a | b) | (e | e | e | e)
        · cases a
          · simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte]
          · dsimp only [runDeferHandle, runHandle]
            simp only [han, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hsn : { sn with answered := true } = sn := by
              generalize sn = sn' at han ⊢; cases sn'; simp_all
            split_ifs <;> simp only [HProg.eval_pure, hsn, han, ↓reduceIte]
        · cases b
          · simp only [runDeferHandle, runHandle, han, hms, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, HProg.eval_pure]
          · dsimp only [runDeferHandle, runHandle]
            simp only [han, Bool.and_true]
            split_ifs <;> simp only [HProg.eval_pure, han, ↓reduceIte]
        · cases e <;> dsimp only [runDeferHandle, runHandle] <;>
            split_ifs <;> simp only [HProg.eval_map, HProg.eval_pure, han, ↓reduceIte]
        · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte]
        · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte]
        · cases e <;> simp only [runDeferHandle, runHandle, HProg.eval_pure, han, ↓reduceIte])

/-! ## Step 2: Bad-event supermartingale bound `RUN_defer .real ≈[2^{-t}] RUN_defer .mid` -/

/-- Authentication hash collision bad event. -/
def Bad (s : RunState n m k ℓ t) : Prop :=
  s.answered = true ∧
    ∃ p, sift m k s.θ s.θ' = some p ∧
      rawKey s.y p s.π ≠ rawKey s.x p s.π ∧
      hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)

open scoped Classical in
/-- Supermartingale potential: `2^{-t}` before `au` is drawn, `1` if `Bad`, `0` otherwise. -/
def V (s : RunState n m k ℓ t) : ℝ :=
  if s.answered then (if Bad n m k ℓ t s then 1 else 0) else (2 : ℝ) ^ (-(t : ℤ))

private theorem bKey_real_eq_mid_of_not_bad {s : RunState n m k ℓ t}
    (han : s.answered = true) (hnb : ¬ Bad n m k ℓ t s) :
    s.bKey .real = s.bKey .mid := by
  cases hs : sift m k s.θ s.θ' with
  | none =>
    simp [RunState.bKey, RunState.pass, RunState.finish, RunState.msg, bobFinish, aliceMsg, hs]
  | some p =>
    simp only [RunState.bKey, RunState.pass, RunState.finish, RunState.msg, bobFinish, aliceMsg, aliceKey, hs]
    by_cases h : testBits s.y p s.π = testBits s.x p s.π ∧
        hash s.au (rawKey s.y p s.π) = hash s.au (rawKey s.x p s.π)
    · have heq : rawKey s.y p s.π = rawKey s.x p s.π := by
        by_contra hne; exact hnb ⟨han, p, hs, hne, h.2⟩
      simp [h, heq]
    · simp [h]

private theorem card_bad_au_le (s : RunState n m k ℓ t) :
    letI := Classical.decPred (fun au : Seed m t => Bad n m k ℓ t { s with au, answered := true })
    ((Finset.univ.filter fun au : Seed m t =>
        Bad n m k ℓ t { s with au, answered := true }).card : ℝ) ≤
      (2 : ℝ) ^ (-(t : ℤ)) * (Fintype.card (Seed m t) : ℝ) := by
  classical
  cases hs : sift m k s.θ s.θ' with
  | none =>
    have hempty : (Finset.univ.filter fun au : Seed m t =>
        Bad n m k ℓ t { s with au, answered := true }) = ∅ := by ext au; simp [Bad, hs]
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  | some p =>
    by_cases hne : rawKey s.y p s.π = rawKey s.x p s.π
    · have hempty : (Finset.univ.filter fun au : Seed m t =>
          Bad n m k ℓ t { s with au, answered := true }) = ∅ := by ext au; simp [Bad, hs, hne]
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · have hfilt : (Finset.univ.filter fun au : Seed m t =>
          Bad n m k ℓ t { s with au, answered := true }) =
        Finset.univ.filter fun au : Seed m t =>
          hash au (rawKey s.y p s.π) = hash au (rawKey s.x p s.π) := by ext au; simp [Bad, hs, hne]
      rw [hfilt]
      exact card_hash_collision_le (rawKey s.x p s.π) (rawKey s.y p s.π) hne

private theorem dist_run_defer_real_mid (D : AC.Distinguisher (PostI n m k ℓ t).iface) :
    |((AC.attach D (RUN_defer .real n m k ℓ t).res).obs) -
     ((AC.attach D (RUN_defer .mid n m k ℓ t).res).obs)| ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
  classical
  refine dist_hsys_le_of_bad_switch (RUN_defer .real n m k ℓ t) (RUN_defer .mid n m k ℓ t)
    rfl rfl HEq.rfl HEq.rfl (Bad n m k ℓ t) (V n m k ℓ t) ((2 : ℝ) ^ (-(t : ℤ)))
    (fun s => by dsimp only [V]; split_ifs <;> positivity)
    (fun s hb => by simp only [V, hb.1, hb, ↓reduceIte]; exact le_rfl)
    (fun j q s hnb => heq_of_eq <| by
      simp only [cast_eq]
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · rfl
        · dsimp only [RUN_defer, runDeferHandle]; split_ifs <;> simp only [RunState.aKey]
      · cases b
        · rfl
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs with h1
          · rw [bKey_real_eq_mid_of_not_bad n m k ℓ t (Bool.and_eq_true _ _ |>.mp h1).2 hnb]
          · rfl
      · cases e <;> rfl
      · cases e <;> rfl
      · cases e <;> rfl
      · cases e <;> rfl)
    (by
      dsimp only [RUN_defer, runDeferInit]
      repeat refine HProg.ExpBound.draw_const fun _ => ?_
      simp [HProg.ExpBound, V])
    (fun j q s _ => by
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · dsimp only [RUN_defer, runDeferHandle, runHandle, HProg.ExpBound, Function.comp_apply, V, Bad]
          exact le_rfl
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs with h1 h2
          · have hanF : s.answered = false := Bool.not_eq_true' _ |>.mp h2
            refine ⟨fun au => if Bad n m k ℓ t { s with au, answered := true } then 1 else 0,
              fun au => by
                dsimp only [HProg.ExpBound, Function.comp_apply, V]
                simp only [↓reduceIte]
                split_ifs <;> exact le_rfl, ?_⟩
            simpa [V, hanF] using avg_bad_au_le _ (card_bad_au_le n m k ℓ t s)
          · exact le_rfl
          · exact le_rfl
      · cases b
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs with h1
          · have hanF : s.answered = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp h1).2
            intro y; simp [HProg.ExpBound, V, hanF]
          · exact le_rfl
        · dsimp only [RUN_defer, runDeferHandle]
          split_ifs <;> dsimp only [HProg.ExpBound, Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases e <;> dsimp only [RUN_defer, runDeferHandle, runHandle] <;>
          split_ifs <;> dsimp only [HProg.ExpBound, Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases e <;> dsimp only [RUN_defer, runDeferHandle, runHandle, HProg.ExpBound,
          Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases e <;> dsimp only [RUN_defer, runDeferHandle, runHandle, HProg.ExpBound,
          Function.comp_apply, V, Bad] <;> exact le_rfl
      · cases e <;> dsimp only [RUN_defer, runDeferHandle, runHandle, HProg.ExpBound,
          Function.comp_apply, V, Bad] <;> exact le_rfl)
    D

/-- **Stage S2**: every distinguisher has advantage `≤ 2^{-t}` between `RUN .real` and `RUN .mid`. -/
theorem dist_run_real_mid (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    |((AC.attach D ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs) -
     ((AC.attach D ((RUN .mid n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs)| ≤
      (2 : ℝ) ^ (-(t : ℤ)) :=
  dist_restrict_of_homOn (postRel n m k ℓ t)
    (deferSimHomOn n m k ℓ t .real) (deferSimHomOn n m k ℓ t .mid)
    (dist_run_defer_real_mid n m k ℓ t) D

end Stage2

end

end ACBB84.PostCorrect
