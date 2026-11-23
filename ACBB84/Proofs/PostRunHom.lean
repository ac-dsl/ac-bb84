/-
# `post_secure`, S1: the eager run is the real protocol's shape with the ideal key

The eager run's fields hold the simulator's mirror of Alice's and Bob's, KEY's, and the copies'; the run with the
ideal key source holds Alice's, Bob's, the copies' and the key. The map between them keeps what both hold
(`projRun`); the rest is, on the states a run reaches, what the kept fields say (the normaliser).
-/
import ACBB84.Proofs.PostRunSem

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable (n m k ℓ t : ℕ)

/-- **The fields kept**: the key, Bob's and Alice's fields from the simulator's, the copies. -/
noncomputable def projRun (u : Vals (Fs n m k ℓ t).Ts) : Vals (KT ℓ :: (Fb n m k ℓ t).Ts) :=
  match (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).1 with
  | (x, θ, π, pa, au, θ', y, aS, ms, _, an, _, jd, _, _, ()) =>
    ((Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).2).2.1,
      Vals.append (bobY n m k ℓ t).Ts _ (θ', y, ms, jd, ())
        (Vals.append (aliceY n m k ℓ t).Ts _ (x, θ, π, pa, au, aS, an, ())
          (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).2).1))

/-- **The map of states.** -/
noncomputable def hRun : ctx (regs (Fs n m k ℓ t).Ts ++ᶜ (Fs n m k ℓ t).qf) ⟶
    (RUN n m k ℓ t (κIdeal n m k ℓ t)).res.State :=
  readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u =>
    writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t u)

/-- **The normaliser on the eager run's fields**: the progress flags in order, the channels' messages and QMEAS's
preparation as the flags say, the mirrors and KEY's fields as the channels and flags say. -/
noncomputable def NRun (u : Vals (Fs n m k ℓ t).Ts) : Vals (Fs n m k ℓ t).Ts :=
  match (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).1,
    (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).2).2,
    (Vals.split (F2 n m k ℓ t).Ts (XQ n).Ts
      (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).2).1) with
  | (x, θ, π, pa, au, θ', y, aS, ms, _, an, _, jd, _, _, ()), (key, _, sB, _, _, _, _, _, _, ()), (rest, (_, tk, rd, _, ())) =>
    match (Vals.split (F3 n).Ts (XA n m k ℓ t).Ts rest) with
    | (r3, (_, da, ())) =>
      match (Vals.split XV.Ts (XB n).Ts r3) with
      | ((_, dv, ()), (_, db, ())) =>
        let db' := db && ms
        let an' := an && db'
        let da' := da && an'
        let jd' := jd && da'
        let dv' := dv && jd'
        let ok := (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1
        Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts
          (x, θ, π, pa, au, θ', y, aS, ms, db', an', da', jd', dv', da', ())
          (xsOf n m k ℓ t (if jd' then some ok else none, dv', ()) (if ms then some θ' else none, db', ())
            (if an' then some (aliceMsg x θ π pa au θ') else none, da', ())
            (if aS then some (x, θ) else none, tk, rd, ms, ())
            (key, aS, sB || ms, if dv' then some ok else none, if da' then some ok else none,
              false, false, false, false, ()))

/-- The eager run's ports, read on the run's: Bob's, Alice's, Eve's. -/
noncomputable def rIF : Relabel ((KEY.H ℓ).sum (IE n m k ℓ t)).iface (IF n m k ℓ t).iface where
  f
    | .inl b => .inl (.inr b)
    | .inr (.inl a) => .inl (.inl a)
    | .inr (.inr e) => .inr e
  hIn j := by rcases j with _ | _ | _ <;> rfl
  hOut j := by rcases j with _ | _ | _ <;> rfl

/-- **The eager run, as a system on the run's ports with its fields written out.** -/
noncomputable def RUNeW : WRes (IF n m k ℓ t) :=
  ⟨(Fs n m k ℓ t).Ts, (Fs n m k ℓ t).qf, (RUNe n m k ℓ t).init,
    ((RUNe n m k ℓ t).restrict (rIF n m k ℓ t)).step⟩

end ACBB84
