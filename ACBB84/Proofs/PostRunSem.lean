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

end ACBB84
