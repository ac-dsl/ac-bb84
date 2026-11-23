/-
# `post_secure`, S1: the eager run

The fused ideal system, its simulator catching up lazily, is simulated by the eager run (`RUNe`): the simulator without
its catch-up, the catch-up done after every step. From fields whose progress flags are in run order (`NF`), every step
keeps them so and commutes with the catch-up (`eagerHom`), so no distinguisher tells the two apart (`eager_obs`).
-/
import ACBB84.Proofs.PostEager
import ACBB84.Proofs.PostPut

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACLang

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]

/-- **Two systems' draws, the second's normal**: the initial state is normal. -/
theorem codeInit_fuse_normal {qf qf' : List C} {Ts Ts' : List (RegTy C)}
    (c : QCode (Interface.empty (C := C)) [] [] (Vals Ts)) (Q : Vals Ts → (𝟙_ C ⟶ ctx qf))
    (c' : QCode (Interface.empty (C := C)) [] [] (Vals Ts')) (Q' : Vals Ts' → (𝟙_ C ⟶ ctx qf'))
    (N' : Vals Ts' → Vals Ts') (hc' : c' = c'.bind fun w => .done (N' w)) (hQ' : ∀ w, Q' (N' w) = Q' w) :
    codeInit (fuseDraws c c') (fusePrep Q Q') ≫ readE (qf' ++ᶜ qf) (Ts' ++ Ts)
      (fun u => writeAll [] (qf' ++ᶜ qf) (Ts' ++ Ts) (Vals.append Ts' Ts (N' (Vals.split Ts' Ts u).1)
        (Vals.split Ts' Ts u).2)) = codeInit (fuseDraws c c') (fusePrep Q Q') := by
  have hc : fuseDraws c c' = (fuseDraws c c').bind fun u =>
      .done (Vals.append Ts' Ts (N' (Vals.split Ts' Ts u).1) (Vals.split Ts' Ts u).2) := by
    simp only [fuseDraws, QCode.bind_assoc]
    congr 1; funext v
    conv_lhs => rw [hc']
    simp only [QCode.bind_assoc, QCode.bind, Vals.split_append]
  unfold codeInit
  rw [eval_toProg_comp]
  simp only [AC.Prog.eval_ret, Category.assoc, writeAll_readE]
  conv_rhs => rw [hc, QCode.toProg_bind]
  simp only [QCode.toProg]
  refine eval_toProg_congr _ fun u => ?_
  simp only [fusePrep, Vals.split_append, hQ']

end ACLang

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
/-- **The eager run**: the simulator without its catch-up, the catch-up done at the start and after every step (KEY's
honest ports are the fused system's: the simulator does not see them). -/
noncomputable def RUNe : Resource ((KEY.H ℓ).sum (IE n m k ℓ t)).iface where
  State := ctx (regs (Fs n m k ℓ t).Ts ++ᶜ (Fs n m k ℓ t).qf)
  init := (Fs n m k ℓ t).init ≫ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)
  step
    | .inl a => (Fs n m k ℓ t).res.step (.inl a) ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t))
    | .inr j => (Fs' n m k ℓ t).res.step (.inr j) ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t))

theorem hstep_eve (j : (IE n m k ℓ t).Port) (hE : EveWritten n m k ℓ t j) (u : Vals (Fs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr j) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts u) ≫
      (Fs n m k ℓ t).res.step (.inr j) ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr j) ◁ kC n m k ℓ t u) ≫ (RUNe n m k ℓ t).step (.inr j) := by
  rw [← Category.assoc, hE u, Category.assoc]
  rfl

theorem normV_verdict (v : SF n m k ℓ t) : VerdictAfterMeas (normV v) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  cases ms <;> cases aD <;> simp [VerdictAfterMeas, normV]

/-- **At KEY's honest ports, from normal fields written, the step commutes with the catch-up.** -/
theorem hstep_honest (a : (KEY.H ℓ).Port) (u : Vals (Fs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inl a) ◁
        writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NF n m k ℓ t u)) ≫
      (Fs n m k ℓ t).res.step (.inl a) ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inl a) ◁ kC n m k ℓ t (NF n m k ℓ t u)) ≫
      (RUNe n m k ℓ t).step (.inl a) := by
  obtain ⟨c, K, hx⟩ : ∃ c K, (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).2 = xsC n m k ℓ t c K :=
    ⟨(_, _, _, _), _, (xsOf_split _).symm⟩
  have hN : NF n m k ℓ t u = Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).1)
      (xsC n m k ℓ t c K) := by
    unfold NF; rw [hx]
  rw [hN]
  generalize (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).1 = v
  rcases a with a | a <;> cases a
  · have h := honest_startA (normV v) c K
    rw [writeAll_nil, id_whiskerRight, Category.id_comp, Category.id_comp] at h
    exact h
  · have h := honest_getA (normV v) c K
    rw [writeAll_nil, id_whiskerRight, Category.id_comp, Category.id_comp] at h
    exact h
  · have h := honest_startB (normV v) c K (normV_verdict v)
    rw [writeAll_nil, id_whiskerRight, Category.id_comp, Category.id_comp] at h
    exact h
  · have h := honest_getB (normV v) c K
    rw [writeAll_nil, id_whiskerRight, Category.id_comp, Category.id_comp] at h
    exact h

theorem hstepI_all (j : ((KEY.H ℓ).sum (IE n m k ℓ t)).Port) (u : Vals (Fs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In j ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NF n m k ℓ t u)) ≫
      (Fs n m k ℓ t).res.step j ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        fun u => writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In j ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NF n m k ℓ t u)) ≫
      (Fs n m k ℓ t).res.step j := by
  rcases j with a | ((_ | _ | _) | (_ | _) | (_ | _) | (_ | _))
  · exact stepI_honest a _ _
  · exact stepI_qmTake _ _
  · exact stepI_qmPut _ _
  · exact stepI_qmPass _ _
  · exact stepI_abRead _ _
  · exact stepI_abDeliver _ _
  · exact stepI_baRead _ _
  · exact stepI_baDeliver _ _
  · exact stepI_vbRead _ _
  · exact stepI_vbDeliver _ _

theorem hstep_all (j : ((KEY.H ℓ).sum (IE n m k ℓ t)).Port) (u : Vals (Fs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In j ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NF n m k ℓ t u)) ≫
      (Fs n m k ℓ t).res.step j ≫ (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In j ◁ kC n m k ℓ t (NF n m k ℓ t u)) ≫ (RUNe n m k ℓ t).step j := by
  rcases j with a | ((_ | _ | _) | (_ | _) | (_ | _) | (_ | _))
  · exact hstep_honest a u
  · exact hstep_eve _ (eve_qmTake n m k ℓ t) _
  · exact hstep_eve _ eve_qmPut _
  · exact hstep_eve _ (eve_qmPass n m k ℓ t) _
  · exact hstep_eve _ (eve_abRead n m k ℓ t) _
  · exact hstep_eve _ (eve_abDeliver n m k ℓ t) _
  · exact hstep_eve _ (eve_baRead n m k ℓ t) _
  · exact hstep_eve _ (eve_baDeliver n m k ℓ t) _
  · exact hstep_eve _ (eve_vbRead n m k ℓ t) _
  · exact hstep_eve _ (eve_vbDeliver n m k ℓ t) _

theorem cSim_normal : cSim n m k ℓ t = (cSim n m k ℓ t).bind fun w => .done (normV w) := by
  simp only [cSim, QCode.bind, normV, Bool.false_and]

set_option maxRecDepth 20000 in
/-- The initial fields are normal: no flag is set. -/
theorem hinitI : (Fs n m k ℓ t).init ≫ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
    (fun u => writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NF n m k ℓ t u)) = (Fs n m k ℓ t).init :=
  codeInit_fuse_normal (qf := (Xs n m k ℓ t).qf) (qf' := (simY n m k ℓ t).qf) (Ts := (Xs n m k ℓ t).Ts)
    (Ts' := (simY n m k ℓ t).Ts) (cPK n m k ℓ t) (QPK n m k ℓ t) (cSim n m k ℓ t) (fun _ => 𝟙 _) normV
    cSim_normal fun _ => rfl

variable (n m k ℓ t) in
/-- **The fused ideal system is simulated by the eager run**, from fields whose flags are in run order. -/
noncomputable def eagerHom : Resource.HomOn (Fs n m k ℓ t).res (RUNe n m k ℓ t) :=
  homOn_of_written (Fs n m k ℓ t) (RUNe n m k ℓ t) (NF n m k ℓ t) (kC n m k ℓ t) hinitI hstepI_all rfl hstep_all

/-- **No distinguisher tells the fused ideal system from the eager run.** -/
theorem eager_obs (D : Converter ((KEY.H ℓ).sum (IE n m k ℓ t)).iface Interface.verdict) :
    (attach D (Fs n m k ℓ t).res).obs = (attach D (RUNe n m k ℓ t)).obs :=
  (eagerHom n m k ℓ t).obs_eq D

/-- **The ideal world and the eager run, seen through the world's ports, are indistinguishable.** -/
theorem ideal_eager_obs (D : Converter
      ((KEY.H ℓ).iface ⊕ᵢ ER n m k ℓ t) Interface.verdict) :
    (attach D ((KEY ℓ).comp (Converter.parR (KEY.H ℓ).iface (σS n m k ℓ t))).toRes).obs =
      (attach D (((RUNe n m k ℓ t).restrict (μs n m k ℓ t)).restrict
        ((Relabel.id (KEY.H ℓ).iface).sum (eR n m k ℓ t)))).obs :=
  ((idealHom n m k ℓ t).under D).obs_eq.symm.trans
    ((((eagerHom n m k ℓ t).restrict (μs n m k ℓ t)).restrict _).obs_eq D)

end ACBB84
