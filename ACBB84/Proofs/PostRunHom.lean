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

end ACBB84
