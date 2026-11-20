/-
# `post_secure`, S1: the eager run

The fused ideal system, its simulator catching up lazily, is simulated by the eager run (`RUNe`): the simulator without
its catch-up, the catch-up done after every step. From fields whose progress flags are in run order (`NF`), every step
keeps them so and commutes with the catch-up (`eagerHom`), so no distinguisher tells the two apart (`eager_obs`).
-/
import ACBB84.Proofs.PostEager
import ACBB84.Proofs.PostPut

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable {n m k ℓ t : ℕ}

/-! ### The flags kept in order at `qm.Put` -/

theorem closed_lookBlocks (Θ : List QSys) (v : SF n m k ℓ t) : Closed (lookBlocks n m k ℓ t Θ (normV v)) := by
  unfold Closed lookBlocks
  simp only [QCode.bind]
  congr 1
  funext a
  obtain ⟨⟨sA, gA, sB, gB⟩, ⟨⟩⟩ := a
  refine Closed.bind (closed_blkA _ _ _) fun v => Closed.bind (closed_blkB _ _ _) fun v =>
    Closed.bind (closed_blkGA _ _ _) fun v => ?_
  rw [QCode.bind_done]
  exact closed_blkGB _ _ _

theorem ClosedP.of_bind {P : AC.Interface QSys} {Γ Δ Θ : List QSys} {A : Type} {c : QCode P Γ Δ (SF n m k ℓ t)}
    (hc : Closed c) {f : SF n m k ℓ t → QCode P Δ Θ (A × SF n m k ℓ t)} (hf : ∀ v, ClosedP (f (normV v))) :
    ClosedP (c.bind f) := by
  unfold ClosedP Closed at *
  have e : c.bind f = c.bind fun v => f (normV v) := by
    conv_lhs => rw [hc]
    rw [QCode.bind_assoc]; rfl
  rw [e, QCode.bind_assoc]
  congr 1; funext v; exact hf v

theorem closed_qmPut (q : Vals ((IE n m k ℓ t).Q (.inl .Put))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inl .Put) q (normV v)) := by
  simp only [ClosedP, simAct, QCode.bind, normV_normV]

theorem stepI_qmPut (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inl .Put)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inl .Put)) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inl .Put)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inl .Put)) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inl .Put) q (normV v) =
      ((lookBlocks n m k ℓ t [BB84.Qubits n] (normV v)).bind (simAct n m k ℓ t (.inl .Put) q)).rename
        (σSI n m k ℓ t) := by
    show QCode.rename _ (post_secure.sim.handle__part_qm_E_Put n m k ℓ t q (normV v)) = _
    rw [put_handler]
  rw [hY]
  exact ClosedP.rename _ (ClosedP.of_bind (closed_lookBlocks _ v) (closed_qmPut q))

/-! ### The eager run

Its state is written out (`ctx (regs Fs.Ts ++ᶜ Fs.qf)`), not `Fs.res.State`: the kernel compares `Fs'.res.State` with
`Fs.res.State` by unfolding both systems (a deterministic timeout). -/

variable (n m k ℓ t) in
/-- **The eager run**: the simulator without its catch-up, the catch-up done at the start and after every step. -/
noncomputable def RUNe : Resource ((KEY.H ℓ).sum (IE n m k ℓ t)).iface where
  State := ctx (regs (Fs n m k ℓ t).Ts ++ᶜ (Fs n m k ℓ t).qf)
  init := (Fs n m k ℓ t).init ≫ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)
  step j := (Fs' n m k ℓ t).res.step j ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t))

theorem hstep_eve (j : (IE n m k ℓ t).Port) (hE : EveWritten n m k ℓ t j) (u : Vals (Fs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr j) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts u) ≫
      (Fs n m k ℓ t).res.step (.inr j) ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr j) ◁ kC n m k ℓ t u) ≫ (RUNe n m k ℓ t).step (.inr j) := by
  rw [← Category.assoc, hE u, Category.assoc]
  rfl

end ACBB84
