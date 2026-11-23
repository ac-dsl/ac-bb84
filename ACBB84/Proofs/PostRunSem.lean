/-
# `post_secure`, S1: what Alice's and Bob's steps do, on the real world fused

Each handler run against the copies from their fields written, as a value (`aliceStart_run`, `aliceGet_run`), and
the step of the fused layer it gives (`aliceStart_known`, `aliceGet_known`).
-/
import ACBB84.Proofs.PostRunKnown

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable {n m k ℓ t : ℕ}

/-- Alice's fields after she starts. -/
abbrev aStart (y : Vals (post.alice.Fields n m k ℓ t)) : Vals (post.alice.Fields n m k ℓ t) :=
  match y with
  | (x, θ, π, pa, au, _, an, ()) => (x, θ, π, pa, au, true, an, ())

theorem aliceStart_run (y : Vals (post.alice.Fields n m k ℓ t)) (vv vb va vq) :
    (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts
        (xsF n m k ℓ t vv vb va vq)) ≫
      run (Xa n m k ℓ t).left.res (((aliceY n m k ℓ t).handle .Start ⟨⟩ y).toProg fun r =>
        .ret (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Start) r.1 r.2)) =
    (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts
        (xsF n m k ℓ t vv vb va (if y.2.2.2.2.2.1 then vq else prepQ n (y.1, y.2.1) vq))) ≫
      (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Start) ⟨⟩ (aStart y) ▷ _) := by
  obtain ⟨x, θ, π, pa, au, aS, an, ⟨⟩⟩ := y
  show _ ≫ run _ ((QCode.rename _ (post.alice.handle_A_Start n m k ℓ t ⟨⟩ _)).toProg _) = _
  unfold post.alice.handle_A_Start
  cases aS
  · simp only [Bool.false_eq_true, ite_false, QCode.rename]
    exact (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (prep_stepXa vv vb va vq (x, θ))).trans rfl
  · simp only [ite_true, QCode.rename, QCode.toProg, run_ret]
    rfl

/-- Bob's bases, as Alice's `Get` hears them: once she started, the delivered message. -/
abbrev aGetθ (y : Vals (post.alice.Fields n m k ℓ t)) (vb : Vals (AUTHR.Fields (BobMsg n))) : Option (BobMsg n) :=
  if y.2.2.2.2.2.1 then recvV vb else none

abbrev aGetY (y : Vals (post.alice.Fields n m k ℓ t)) (vb : Vals (AUTHR.Fields (BobMsg n))) :
    Vals (post.alice.Fields n m k ℓ t) :=
  match y with
  | (x, θ, π, pa, au, aS, an, ()) => (x, θ, π, pa, au, aS, an || (aGetθ (x, θ, π, pa, au, aS, an, ()) vb).isSome, ())

abbrev aGetVa (y : Vals (post.alice.Fields n m k ℓ t)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) : Vals (AUTH.Fields (AliceMsg n m k ℓ t)) :=
  match y, aGetθ y vb with
  | (x, θ, π, pa, au, _, an, ()), some θb => if an then va else sendV (aliceMsg x θ π pa au θb) va
  | _, none => va

abbrev aGetOut (y : Vals (post.alice.Fields n m k ℓ t)) (vv : Vals (AUTHR.Fields Bool))
    (vb : Vals (AUTHR.Fields (BobMsg n))) : Option (BB84.Bits ℓ) :=
  match y, aGetθ y vb, recvV vv with
  | (x, θ, π, pa, _, _, _, ()), some θb, some true => aliceKey x θ π pa θb
  | _, _, _ => none

set_option maxRecDepth 20000 in
theorem aliceGet_run (y : Vals (post.alice.Fields n m k ℓ t)) (vv vb va vq) :
    (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts
        (xsF n m k ℓ t vv vb va vq)) ≫
      run (Xa n m k ℓ t).left.res (((aliceY n m k ℓ t).handle .Get ⟨⟩ y).toProg fun r =>
        .ret (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Get) r.1 r.2)) =
    (ctx ([] ++ᶜ (aliceY n m k ℓ t).qf) ◁ writeAll [] (Xa n m k ℓ t).qf (Xa n m k ℓ t).Ts
        (xsF n m k ℓ t vv vb (aGetVa y vb va) vq)) ≫
      (QCode.finishH [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts ((KEY.A ℓ).A .Get) (aGetOut y vv vb, ())
        (aGetY y vb) ▷ _) := by
  obtain ⟨x, θ, π, pa, au, aS, an, ⟨⟩⟩ := y
  show _ ≫ run _ ((QCode.rename _ (post.alice.handle_A_Get n m k ℓ t ⟨⟩ _)).toProg _) = _
  unfold post.alice.handle_A_Get
  cases aS
  · simp only [Bool.not_false, ite_true, QCode.rename, QCode.toProg, run_ret, aGetVa, aGetY, aGetOut, aGetθ,
      Bool.false_eq_true, ite_false, Option.isSome_none, Bool.or_false]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, QCode.rename]
    refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (baRecv_stepXa vv vb va vq)).trans ?_
    obtain ⟨sb, db, ⟨⟩⟩ := vb
    cases db
    · simp only [recvV, Bool.false_eq_true, ite_false, QCode.rename, QCode.toProg, run_ret, aGetVa, aGetY,
        aGetOut, aGetθ, ite_true, Option.isSome_none, Bool.or_false]
      rfl
    · cases sb with
      | none =>
        simp only [recvV, ite_true, QCode.rename, QCode.toProg, run_ret, aGetVa, aGetY, aGetOut, aGetθ,
          Option.isSome_none, Bool.or_false]
        rfl
      | some θb =>
        simp only [recvV, ite_true]
        cases an
        · simp only [Bool.not_false, ite_true, QCode.rename]
          refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
            (abSend_stepXa vv _ va vq (aliceMsg x θ π pa au θb))).trans ?_
          refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
            (vbRecv_stepXa vv _ _ vq)).trans ?_
          obtain ⟨sv, dv, ⟨⟩⟩ := vv
          rcases dv with _ | _ <;> rcases sv with _ | (_ | _) <;>
          · simp only [recvV, ite_true, Bool.false_eq_true, ite_false, QCode.rename, QCode.toProg, aGetVa, aGetY,
              aGetOut, aGetθ, Option.isSome_some, Bool.or_true, Bool.not_true, Bool.not_false]
            rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, QCode.rename]
          refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
            (vbRecv_stepXa vv _ va vq)).trans ?_
          obtain ⟨sv, dv, ⟨⟩⟩ := vv
          rcases dv with _ | _ <;> rcases sv with _ | (_ | _) <;>
          · simp only [recvV, ite_true, Bool.false_eq_true, ite_false, QCode.rename, QCode.toProg, aGetVa, aGetY,
              aGetOut, aGetθ, Option.isSome_some, Bool.or_true, Bool.not_true, Bool.not_false]
            rfl

theorem aliceStart_known (y : Vals (post.alice.Fields n m k ℓ t)) (vv vb va vq) :
    Known (Fa n m k ℓ t).res (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts
        (Vals.append (aliceY n m k ℓ t).Ts _ y (xsF n m k ℓ t vv vb va vq))) (.inl .Start)
      (writeAll [] [] [] PUnit.unit) (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts
        (Vals.append (aliceY n m k ℓ t).Ts _ (aStart y)
          (xsF n m k ℓ t vv vb va (if y.2.2.2.2.2.1 then vq else prepQ n (y.1, y.2.1) vq))))
      (writeAll [] [] ((KEY.A ℓ).A .Start) ⟨⟩) :=
  fa_known_Start _ _ _ _ _ (aliceStart_run y vv vb va vq)

theorem aliceGet_known (y : Vals (post.alice.Fields n m k ℓ t)) (vv vb va vq) :
    Known (Fa n m k ℓ t).res (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts
        (Vals.append (aliceY n m k ℓ t).Ts _ y (xsF n m k ℓ t vv vb va vq))) (.inl .Get)
      (writeAll [] [] [] PUnit.unit) (writeAll [] (Fa n m k ℓ t).qf (Fa n m k ℓ t).Ts
        (Vals.append (aliceY n m k ℓ t).Ts _ (aGetY y vb) (xsF n m k ℓ t vv vb (aGetVa y vb va) vq)))
      (writeAll [] [] ((KEY.A ℓ).A .Get) (aGetOut y vv vb, ())) :=
  fa_known_Get _ _ _ _ _ (aliceGet_run y vv vb va vq)

/-! ### Alice on the top layer -/

theorem aliceStart_knownF (b : Vals (bobY n m k ℓ t).Ts) (y : Vals (post.alice.Fields n m k ℓ t)) (vv vb va vq) :
    Known (Fb n m k ℓ t).res (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts
        (Vals.append (bobY n m k ℓ t).Ts _ b (Vals.append (aliceY n m k ℓ t).Ts _ y (xsF n m k ℓ t vv vb va vq))))
      (.inr (.inl .Start)) (writeAll [] [] [] PUnit.unit) (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts
        (Vals.append (bobY n m k ℓ t).Ts _ b (Vals.append (aliceY n m k ℓ t).Ts _ (aStart y)
          (xsF n m k ℓ t vv vb va (if y.2.2.2.2.2.1 then vq else prepQ n (y.1, y.2.1) vq)))))
      (writeAll [] [] ((KEY.A ℓ).A .Start) ⟨⟩) := by
  refine Known.besideW_inr _ _ _ _ (Hb n m k ℓ t) rfl b ?_
  change Known ((Fa n m k ℓ t).res.restrict (ρb n m k ℓ t).toRelabel) _ (.inr (.inl .Start)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  exact aliceStart_known y vv vb va vq

theorem aliceGet_knownF (b : Vals (bobY n m k ℓ t).Ts) (y : Vals (post.alice.Fields n m k ℓ t)) (vv vb va vq) :
    Known (Fb n m k ℓ t).res (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts
        (Vals.append (bobY n m k ℓ t).Ts _ b (Vals.append (aliceY n m k ℓ t).Ts _ y (xsF n m k ℓ t vv vb va vq))))
      (.inr (.inl .Get)) (writeAll [] [] [] PUnit.unit) (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts
        (Vals.append (bobY n m k ℓ t).Ts _ b (Vals.append (aliceY n m k ℓ t).Ts _ (aGetY y vb)
          (xsF n m k ℓ t vv vb (aGetVa y vb va) vq))))
      (writeAll [] [] ((KEY.A ℓ).A .Get) (aGetOut y vv vb, ())) := by
  refine Known.besideW_inr _ _ _ _ (Hb n m k ℓ t) rfl b ?_
  change Known ((Fa n m k ℓ t).res.restrict (ρb n m k ℓ t).toRelabel) _ (.inr (.inl .Get)) _ _ _
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  exact aliceGet_known y vv vb va vq

/-! ### Bob's `Get` -/

/-- Alice's answer, as Bob's `Get` hears it: once he measured, the delivered message. -/
abbrev bHeard (b : Vals (post.bob.Fields n)) (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) :
    Option (AliceMsg n m k ℓ t) :=
  if b.2.2.1 then recvV va else none

abbrev bGetB (b : Vals (post.bob.Fields n)) (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) : Vals (post.bob.Fields n) :=
  match b with
  | (θ', y, ms, jd, ()) => (θ', y, ms, jd || (bHeard (θ', y, ms, jd, ()) va).isSome, ())

abbrev bGetVv (b : Vals (post.bob.Fields n)) (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t)))
    (vv : Vals (AUTHR.Fields Bool)) : Vals (AUTHR.Fields Bool) :=
  match b, bHeard b va with
  | (θ', y, _, jd, ()), some msg => if jd then vv else sendV (bobFinish (ℓ := ℓ) y θ' msg).1 vv
  | _, none => vv

abbrev bGetOut (b : Vals (post.bob.Fields n)) (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) : Option (BB84.Bits ℓ) :=
  match b, bHeard b va with
  | (θ', y, _, _, ()), some msg => (bobFinish (ℓ := ℓ) y θ' msg).2
  | _, none => none

set_option maxRecDepth 20000 in
theorem bobGet_run (b : Vals (post.bob.Fields n)) (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) :
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq))) ≫
      run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Get ⟨⟩ b).toProg fun r =>
        .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Get) r.1 r.2)) =
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t (bGetVv b va vv) vb va vq))) ≫
      (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Get) (bGetOut b va, ())
        (bGetB b va) ▷ _) := by
  obtain ⟨θ', yb, ms, jd, ⟨⟩⟩ := b
  show _ ≫ run _ ((QCode.rename _ (post.bob.handle_B_Get n m k ℓ t ⟨⟩ _)).toProg _) = _
  unfold post.bob.handle_B_Get
  cases ms
  · simp only [Bool.not_false, ite_true, QCode.rename, QCode.toProg, bGetVv, bGetB, bGetOut, bHeard,
      Bool.false_eq_true, ite_false, Option.isSome_none, Bool.or_false]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, QCode.rename]
    refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (abRecv_stepXb y vv vb va vq)).trans ?_
    obtain ⟨sa, da, ⟨⟩⟩ := va
    cases da
    · simp only [recvV, Bool.false_eq_true, ite_false, QCode.rename, QCode.toProg, bGetVv, bGetB, bGetOut,
        bHeard, ite_true, Option.isSome_none, Bool.or_false]
      rfl
    · cases sa with
      | none =>
        simp only [recvV, ite_true, QCode.rename, QCode.toProg, bGetVv, bGetB, bGetOut, bHeard,
          Option.isSome_none, Bool.or_false]
        rfl
      | some msg =>
        simp only [recvV, ite_true]
        cases jd
        · simp only [Bool.not_false, ite_true, QCode.rename]
          refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
            (vbSend_stepXb y vv vb _ vq (bobFinish (ℓ := ℓ) yb θ' msg).1)).trans ?_
          simp only [QCode.rename, QCode.toProg, bGetVv, bGetB, bGetOut, bHeard, ite_true, Option.isSome_some,
            Bool.or_true, Bool.false_eq_true, ite_false]
          rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, QCode.rename, QCode.toProg, bGetVv, bGetB,
            bGetOut, bHeard, ite_true, Option.isSome_some, Bool.or_true]
          rfl

theorem bobGet_known (b : Vals (post.bob.Fields n)) (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) :
    Known (Fb n m k ℓ t).res (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts
        (Vals.append (bobY n m k ℓ t).Ts _ b (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq)))) (.inl .Get)
      (writeAll [] [] [] PUnit.unit) (writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts
        (Vals.append (bobY n m k ℓ t).Ts _ (bGetB b va) (Vals.append _ _ y (xsF n m k ℓ t (bGetVv b va vv) vb va vq))))
      (writeAll [] [] ((KEY.B ℓ).A .Get) (bGetOut b va, ())) :=
  fb_known_Get _ _ _ _ _ (bobGet_run b y vv vb va vq)

/-! ### Bob's measurement, on his layer -/

theorem pcXb_meas : (pcXb n m k ℓ t).left (.inl .Measure) =
    carryCode (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf
      (carryCode (F2 n m k ℓ t).Ts (F2 n m k ℓ t).qf ((QMEAS.hres n).pc (.inl (.inr .Measure)))) := rfl

variable (n m k ℓ t) in
/-- **Bob's measurement, on his layer**: the question read and the inbox measured. -/
noncomputable def measCb (y : Vals (aliceY n m k ℓ t).Ts) : QCode (Interface.empty (C := QSys))
    (regs ((IB n m k ℓ t).Q (.inl .Measure)) ++ᶜ ((IB n m k ℓ t).QIn (.inl .Measure) ++ᶜ (Xb n m k ℓ t).qf))
    ((IB n m k ℓ t).QOut (.inl .Measure) ++ᶜ (Xb n m k ℓ t).qf) (BB84.Bits n) :=
  ((pcXb n m k ℓ t).left (.inl .Measure) (Vals.append (aliceY n m k ℓ t).Ts _ y
    (xsF n m k ℓ t (none, false, ()) (none, false, ()) (none, false, ()) (none, false, true, false, ())))).bind
      fun r => .done (r.1.1.getD fun _ => false)

theorem meas_codeXb (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va pr tk) :
    (pcXb n m k ℓ t).left (.inl .Measure) (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, false, ()))) =
      (measCb n m k ℓ t y).bind fun y' =>
        .done ((some y', ()), Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, true, ()))) := by
  simp only [measCb, QCode.bind_assoc]
  rw [pcXb_meas]
  simp only [carryCode, Vals.split_append, HRes.pc, fullCode, wholeCode, QMEAS.hres]
  rw [QMEAS.handle_B_Measure_eq]
  simp only [readV, ownV, mergeV, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, QCode.bind,
    QCode.readC, QCode.place, QCode.extend, QCode.reindex, Option.getD_some]

variable (n m k ℓ t) in
/-- Bob's bases written as the question, in front of his layer's quantum fields. -/
noncomputable abbrev PreB (θ' : BB84.Bits n) : 𝟙_ QSys ⊗ ctx (Xb n m k ℓ t).qf ⟶
    ctx (regs ((IB n m k ℓ t).Q (.inl .Measure)) ++ᶜ ((IB n m k ℓ t).QIn (.inl .Measure) ++ᶜ (Xb n m k ℓ t).qf)) :=
  ((writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ())) ▷ ctx (Xb n m k ℓ t).qf) ≫
    (assocJoin (regs ((IB n m k ℓ t).Q (.inl .Measure))) ((IB n m k ℓ t).QIn (.inl .Measure))
      (Xb n m k ℓ t).qf).hom

/-- **Bob measures on his layer**, something being there to measure: the measuring code, then in each branch the
fields with `measured` set and the outcome answered. -/
theorem meas_stepXb (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va pr tk) (θ' : BB84.Bits n) :
    ((writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ())) ▷ ctx (Xb n m k ℓ t).qf) ≫
      ((IB n m k ℓ t).iface.In (.inl .Measure) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, false, ())))) ≫
      (Xb n m k ℓ t).left.res.step (.inl .Measure) =
    PreB n m k ℓ t θ' ≫ ((measCb n m k ℓ t y).toProg fun y' => .ret (((join [] (Xb n m k ℓ t).qf).inv ≫
        (λ_ _).hom ≫ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
          (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, true, ())))) ≫
        (λ_ (Xb n m k ℓ t).left.res.State).inv ≫
        ((writeAll [] [] [RegTy.of (Option (BB84.Bits n))] (some y', ())) ▷ (Xb n m k ℓ t).left.res.State))).eval := by
  have h := WRes.stepIs_left _ _ (Xb_stepIs n m k ℓ t) (.inl .Measure)
    (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, false, ())))
  rw [h, show (pcXb n m k ℓ t).left (.inl .Measure)
    (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, false, ()))) = _ from meas_codeXb y vv vb va pr tk]
  rw [QCode.toProg_bind, Category.assoc]
  refine congrArg (fun z => _ ≫ _ ≫ z) (eval_toProg_congr _ fun y' => ?_)
  simp only [Category.assoc]
  exact (Iso.eq_inv_comp _).mpr (finishH_known _ _ _ _ _)

set_option maxRecDepth 20000 in
/-- **Bob starts, something being there to measure**: the measuring code, then in each branch his bases sent and the
outcome kept. -/
theorem bobStart_run_meas (θ' yb : BB84.Bits n) (jd : Bool) (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va pr tk) :
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, false, ())))) ≫
      run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ (θ', yb, false, jd, ())).toProg fun r =>
        .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) r.1 r.2)) =
    PreB n m k ℓ t θ' ≫ ((measCb n m k ℓ t y).toProg fun y' => .ret ((λ_ _).inv ≫
      (ctx ([] ++ᶜ []) ◁ ((join [] (Xb n m k ℓ t).qf).inv ≫ (λ_ _).hom ≫ writeAll [] (Xb n m k ℓ t).qf
        (Xb n m k ℓ t).Ts (Vals.append _ _ y (xsF n m k ℓ t vv (sendV θ' vb) va (pr, tk, true, true, ()))))) ≫
      (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) ⟨⟩ (θ', y', true, jd, ()) ▷ _))).eval := by
  show _ ≫ run _ ((QCode.rename _ (post.bob.handle_B_Start n m k ℓ t ⟨⟩ _)).toProg _) = _
  unfold post.bob.handle_B_Start
  simp only [Bool.false_eq_true, ite_false, QCode.rename]
  refine (run_askQ_branch' (R := (Xb n m k ℓ t).left.res) (i := .inl .Measure)
    (w := writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
      (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, false, ()))))
    (c := measCb n m k ℓ t y) (Pre := PreB n m k ℓ t θ')
    (G := fun _ => (join [] (Xb n m k ℓ t).qf).inv ≫ (λ_ _).hom ≫ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
      (Vals.append _ _ y (xsF n m k ℓ t vv vb va (pr, tk, true, true, ())))) (a := fun y' => (some y', ()))
    (qi := (writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ()) : 𝟙_ QSys ⟶ (IB n m k ℓ t).iface.In (.inl .Measure)))
    (ao := fun y' => (writeAll [] [] [RegTy.of (Option (BB84.Bits n))] (some y', ()) :
      𝟙_ QSys ⟶ (IB n m k ℓ t).iface.Out (.inl .Measure))) (Xs := _) (Us := _) (q := _) (eIn := _)
    (eOut := _) (k := _) (κ := _) (hq := by rename_cast) (ha := fun _ => by rename_cast)
    (hstep := meas_stepXb y vv vb va pr tk θ')).trans ?_
  refine congrArg (_ ≫ ·) (eval_toProg_congr _ fun y' => ?_)
  simp only [QCode.rename]
  refine congrArg (_ ≫ ·) ?_
  exact (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
    (Known.precomp _ ((join [] (Xb n m k ℓ t).qf).inv ≫ (λ_ _).hom)
      (baSend_stepXb y vv vb va (pr, tk, true, true, ()) θ'))).trans rfl

set_option maxRecDepth 20000 in
/-- **Bob starts, already measured**: nothing happens. -/
theorem bobStart_run_done (θ' yb : BB84.Bits n) (jd : Bool) (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq) :
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq))) ≫
      run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ (θ', yb, true, jd, ())).toProg fun r =>
        .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) r.1 r.2)) =
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq))) ≫
      (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) ⟨⟩ (θ', yb, true, jd, ()) ▷ _) := by
  show _ ≫ run _ ((QCode.rename _ (post.bob.handle_B_Start n m k ℓ t ⟨⟩ _)).toProg _) = _
  unfold post.bob.handle_B_Start
  simp only [ite_true, QCode.rename, QCode.toProg]
  rfl

set_option maxRecDepth 20000 in
/-- **Bob starts with nothing to measure**: the answer `none`, nothing changes. -/
theorem bobStart_run_none (θ' yb : BB84.Bits n) (jd : Bool) (y : Vals (aliceY n m k ℓ t).Ts) (vv vb va vq)
    (hv : (!vq.2.2.1 || vq.2.2.2.1) = true) :
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq))) ≫
      run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ (θ', yb, false, jd, ())).toProg fun r =>
        .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) r.1 r.2)) =
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts
        (Vals.append _ _ y (xsF n m k ℓ t vv vb va vq))) ≫
      (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts ((KEY.B ℓ).A .Start) ⟨⟩ (θ', yb, false, jd, ()) ▷ _) := by
  show _ ≫ run _ ((QCode.rename _ (post.bob.handle_B_Start n m k ℓ t ⟨⟩ _)).toProg _) = _
  unfold post.bob.handle_B_Start
  simp only [Bool.false_eq_true, ite_false, QCode.rename]
  refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ (none, ()) ?_ ?_ (measNone_stepXb y vv vb va vq θ' hv)).trans ?_
  · simp only [QCode.toProg]
    rfl
  · rename_cast
  · rename_cast

end ACBB84
