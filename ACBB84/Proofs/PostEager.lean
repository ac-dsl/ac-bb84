/-
# `post_secure`, S1: the eager run simulates the fused ideal system, up to an invariant

`homOn_of_written`: a system given by code is simulated, up to a normaliser that rewrites its fields (`N`), as soon as
its steps from normal fields written keep them normal and commute with the map. The normaliser here forces the
simulator's progress flags into the order a run reaches them (`norm`).
-/
import ACBB84.Proofs.PostHonest
import ACHelpers.Core.HomOn

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]

/-- **A system given by code, simulated up to a normaliser of its fields**, from its steps at normal fields written. -/
noncomputable def homOn_of_written {I : QIface C} (R₁ : WRes I) (S : Resource I.iface) (N : Vals R₁.Ts → Vals R₁.Ts)
    (k : Vals R₁.Ts → (ctx R₁.qf ⟶ S.State))
    (hinitI : R₁.init ≫ readE R₁.qf R₁.Ts (fun u => writeAll [] R₁.qf R₁.Ts (N u)) = R₁.init)
    (hstepI : ∀ j u, (I.iface.In j ◁ writeAll [] R₁.qf R₁.Ts (N u)) ≫ R₁.res.step j ≫
      (I.iface.Out j ◁ readE R₁.qf R₁.Ts (fun u => writeAll [] R₁.qf R₁.Ts (N u))) =
      (I.iface.In j ◁ writeAll [] R₁.qf R₁.Ts (N u)) ≫ R₁.res.step j)
    (hinit : R₁.init ≫ readE R₁.qf R₁.Ts k = S.init)
    (hstep : ∀ j u, (I.iface.In j ◁ writeAll [] R₁.qf R₁.Ts (N u)) ≫ R₁.res.step j ≫
      (I.iface.Out j ◁ readE R₁.qf R₁.Ts k) = (I.iface.In j ◁ k (N u)) ≫ S.step j) :
    Resource.HomOn R₁.res S where
  I := readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)
  h := readE R₁.qf R₁.Ts k
  init_I := hinitI
  init := hinit
  step_I j := by
    have e : ∀ {D : C} (A : I.iface.In j ⊗ R₁.res.State ⟶ D),
        (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A =
          (I.iface.In j ◁ pinS R₁.qf (allOf R₁.Ts) R₁.Ts) ≫
            (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A := fun A => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinS_readE]
    rw [e, e (R₁.res.step j)]
    refine pinS_ext _ _ _ _ _ fun u => ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, writeAll_readE, hstepI, ← MonoidalCategory.whiskerLeft_comp_assoc,
      writeAll_readE]
  step j := by
    have e : ∀ {D : C} (A : I.iface.In j ⊗ R₁.res.State ⟶ D),
        (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A =
          (I.iface.In j ◁ pinS R₁.qf (allOf R₁.Ts) R₁.Ts) ≫
            (I.iface.In j ◁ readE R₁.qf R₁.Ts fun u => writeAll [] R₁.qf R₁.Ts (N u)) ≫ A := fun A => by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, pinS_readE]
    rw [e, MonoidalCategory.whiskerLeft_comp, Category.assoc, e (_ ≫ S.step j)]
    refine pinS_ext _ _ _ _ _ fun u => ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, writeAll_readE, hstep, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, writeAll_readE, writeAll_readE]

/-- **A step whose code keeps a normal form keeps it**: from fields written, normalising after is nothing. -/
theorem stepI_of_code {I : QIface C} (R : WRes I) (pc : PortCode I R.Ts R.qf) (hR : R.StepIs pc)
    (N : Vals R.Ts → Vals R.Ts) (j : I.Port) (u : Vals R.Ts)
    (hc : pc j u = (pc j u).bind fun r => .done (r.1, N r.2)) :
    (I.iface.In j ◁ writeAll [] R.qf R.Ts u) ≫ R.res.step j ≫
      (I.iface.Out j ◁ readE R.qf R.Ts fun u => writeAll [] R.qf R.Ts (N u)) =
      (I.iface.In j ◁ writeAll [] R.qf R.Ts u) ≫ R.res.step j := by
  rw [reassoc_of% (hR j u), hR j u, eval_toProg_comp]
  conv_rhs => rw [hc, QCode.toProg_bind]
  simp only [AC.Prog.eval_ret, QCode.toProg]
  congr 1
  refine eval_toProg_congr _ fun r => ?_
  rw [finishH_eq, finishH_eq, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, writeAll_readE]

/-- **A converter beside, its handler keeping a normal form of its fields**: the fused code keeps it too. -/
theorem besideRPC_closed {A J : QIface C} (X : WRes (A.sum I)) (pc : PortCode (A.sum I) X.Ts X.qf) (Y : HConv I J)
    (NY : Vals Y.Ts → Vals Y.Ts) (j : J.Port) (v : Vals Y.Ts) (w : Vals X.Ts)
    (hY : ∀ q, Y.handle j q v = (Y.handle j q v).bind fun r => .done (r.1, NY r.2)) :
    besideRPC X pc Y (.inr j) (Vals.append _ _ v w) = (besideRPC X pc Y (.inr j) (Vals.append _ _ v w)).bind
      fun r => .done (r.1, Vals.append _ _ (NY (Vals.split Y.Ts X.Ts r.2).1) (Vals.split Y.Ts X.Ts r.2).2) := by
  simp only [besideRPC, stackHandle, QCode.readC_bind, QCode.reindex, QCode.reindexOut, Vals.split_append]
  congr 1
  funext q
  conv_lhs => rw [hY q]
  simp only [QCode.bind, QCode.interpW_bind, QCode.bind_assoc, QCode.interpW, Vals.split_append]

/-- **A system's code with a converter's fields carried keeps them**: a normal form of them is kept. -/
theorem carryCode_closed (Ts' : List (RegTy C)) (qf' : List C) {L QIn QOut qf : List C} {As Ts : List (RegTy C)}
    (c : Vals Ts → QCode (Interface.empty (C := C)) (L ++ᶜ (QIn ++ᶜ qf)) (QOut ++ᶜ qf) (Vals As × Vals Ts))
    (NY : Vals Ts' → Vals Ts') (v : Vals Ts') (w : Vals Ts) (hv : NY v = v) :
    carryCode Ts' qf' c (Vals.append Ts' Ts v w) = (carryCode Ts' qf' c (Vals.append Ts' Ts v w)).bind
      fun r => .done (r.1, Vals.append Ts' Ts (NY (Vals.split Ts' Ts r.2).1) (Vals.split Ts' Ts r.2).2) := by
  simp only [carryCode, QCode.bind, QCode.bind_assoc, Vals.split_append, hv]

end ACLang

namespace ACBB84

variable {n m k ℓ t : ℕ}

/-- **The simulator's flags, in the order a run sets them**: Bob's bases delivered only once he measured, Alice's
answer only once his bases came, her answer delivered only once she answered. -/
def normV (v : SF n m k ℓ t) : SF n m k ℓ t :=
  match v with
  | (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) =>
    (x, θ, π, pa, au, θ', y, aS, ms, bD && ms, an && (bD && ms), aD && (an && (bD && ms)), jd, tA, tB, ())

theorem normV_normV (v : SF n m k ℓ t) : normV (normV v) = normV v := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  cases ms <;> cases bD <;> cases an <;> cases aD <;> rfl

/-- Code returning the simulator's fields keeps them normal. -/
def Closed {P : AC.Interface QSys} {Γ Δ : List QSys} (c : QCode P Γ Δ (SF n m k ℓ t)) : Prop :=
  c = c.bind fun v => .done (normV v)

theorem Closed.bind {P : AC.Interface QSys} {Γ Δ Θ : List QSys} {c : QCode P Γ Δ (SF n m k ℓ t)} (hc : Closed c)
    {f : SF n m k ℓ t → QCode P Δ Θ (SF n m k ℓ t)} (hf : ∀ v, Closed (f (normV v))) : Closed (c.bind f) := by
  unfold Closed at *
  have e : c.bind f = c.bind fun v => f (normV v) := by
    conv_lhs => rw [hc]
    rw [QCode.bind_assoc]; rfl
  rw [e, QCode.bind_assoc]
  congr 1; funext v; exact hf v

set_option hygiene false in
macro "closed_block" : tactic => `(tactic| (
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [Closed, normV, blkA, blkB, blkGA, blkGB]
  split_ifs <;> simp_all [QCode.bind, QCode_ite_bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]))

theorem closed_blkA (f : Bool) (v : SF n m k ℓ t) : Closed (blkA n m k ℓ t post_secure.sim.QFields f (normV v)) := by closed_block
theorem closed_blkGA (f : Bool) (v : SF n m k ℓ t) : Closed (blkGA n m k ℓ t post_secure.sim.QFields f (normV v)) := by closed_block
theorem closed_blkGB (f : Bool) (v : SF n m k ℓ t) : Closed (blkGB n m k ℓ t post_secure.sim.QFields f (normV v)) := by closed_block
theorem closed_blkB (f : Bool) (v : SF n m k ℓ t) : Closed (blkB n m k ℓ t post_secure.sim.QFields f (normV v)) := by closed_block

theorem closed_catch (sA gA sB gB : Bool) (v : SF n m k ℓ t) :
    Closed (catchK n m k ℓ t sA gA sB gB (normV v) .done) := by
  rw [catchK_blocks]
  refine Closed.bind (closed_blkA _ _) fun v => Closed.bind (closed_blkB _ _) fun v =>
    Closed.bind (closed_blkGA _ _) fun v => ?_
  rw [QCode.bind_done]
  exact closed_blkGB _ _

theorem closed_lookCatch (v : SF n m k ℓ t) : Closed (lookCatch n m k ℓ t (normV v)) := by
  unfold Closed lookCatch
  simp only [QCode.bind]
  congr 1
  funext a
  exact closed_catch _ _ _ _ v

/-- Code returning an answer and the simulator's fields keeps the fields normal. -/
def ClosedP {P : AC.Interface QSys} {Γ Δ : List QSys} {A : Type} (c : QCode P Γ Δ (A × SF n m k ℓ t)) : Prop :=
  c = c.bind fun r => .done (r.1, normV r.2)

theorem closedP_of_lookCatch {Δ : List QSys} {A : Type} (v : SF n m k ℓ t)
    (f : SF n m k ℓ t → QCode (SIc n m k ℓ t) Γs Δ (A × SF n m k ℓ t)) (hf : ∀ v, ClosedP (f (normV v))) :
    ClosedP ((lookCatch n m k ℓ t (normV v)).bind f) := by
  unfold ClosedP at *
  have e : (lookCatch n m k ℓ t (normV v)).bind f = (lookCatch n m k ℓ t (normV v)).bind fun v => f (normV v) := by
    conv_lhs => rw [closed_lookCatch v]
    rw [QCode.bind_assoc]; rfl
  rw [e, QCode.bind_assoc]
  congr 1; funext v; exact hf v


/-! ### The simulator's actions keep its flags in order (every adversary port but `qm.Put`) -/

theorem closed_qmTake (q : Vals ((IE n m k ℓ t).Q (.inl .Take))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inl .Take) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem closed_qmPass (q : Vals ((IE n m k ℓ t).Q (.inl .Pass))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inl .Pass) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem closed_abRead (q : Vals ((IE n m k ℓ t).Q (.inr (.inl .Read)))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inr (.inl .Read)) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem closed_abDeliver (q : Vals ((IE n m k ℓ t).Q (.inr (.inl .Deliver)))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inr (.inl .Deliver)) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  cases ms <;> cases bD <;> cases an <;> cases aD <;> cases tB <;> simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem closed_baRead (q : Vals ((IE n m k ℓ t).Q (.inr (.inr (.inl .Read))))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inr (.inr (.inl .Read))) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem closed_baDeliver (q : Vals ((IE n m k ℓ t).Q (.inr (.inr (.inl .Deliver))))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inr (.inr (.inl .Deliver))) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  cases ms <;> cases bD <;> cases an <;> cases aD <;> simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem closed_vbRead (q : Vals ((IE n m k ℓ t).Q (.inr (.inr (.inr .Read))))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inr (.inr (.inr .Read))) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem closed_vbDeliver (q : Vals ((IE n m k ℓ t).Q (.inr (.inr (.inr .Deliver))))) (v : SF n m k ℓ t) :
    ClosedP (simAct n m k ℓ t (.inr (.inr (.inr .Deliver))) q (normV v)) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [ClosedP, normV, simAct, QCode.bind]
  congr 1; funext r
  cases jd <;> cases tA <;> simp [QCode.bind, normV, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem ClosedP.rename {P Q : AC.Interface QSys} (σ : AC.Relabel P Q) {Γ Δ : List QSys} {A : Type}
    {c : QCode Q Γ Δ (A × SF n m k ℓ t)} (hc : ClosedP c) :
    c.rename σ = (c.rename σ).bind fun r => .done (r.1, normV r.2) := by
  conv_lhs => rw [hc]
  rw [QCode.rename_bind]
  rfl

variable (n m k ℓ t) in
/-- The fused fields, the simulator's normalised. -/
noncomputable def NF (u : Vals (Fs n m k ℓ t).Ts) : Vals (Fs n m k ℓ t).Ts :=
  Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).1)
    (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).2

/-! ### At the adversary ports, the fused step keeps the simulator's flags in order -/

theorem stepI_qmTake (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inl .Take)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inl .Take)) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inl .Take)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inl .Take)) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inl .Take) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inl .Take) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part_qm_E_Take n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part_qm_E_Take
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_qmTake q))

theorem stepI_qmPass (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inl .Pass)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inl .Pass)) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inl .Pass)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inl .Pass)) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inl .Pass) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inl .Pass) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part_qm_E_Pass n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part_qm_E_Pass
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_qmPass q))

theorem stepI_abRead (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inl .Read))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inl .Read))) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inl .Read))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inl .Read))) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inr (.inl .Read)) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inr (.inl .Read)) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part__part_ab_E_Read n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part__part_ab_E_Read
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_abRead q))

theorem stepI_abDeliver (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inl .Deliver))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inl .Deliver))) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inl .Deliver))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inl .Deliver))) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inr (.inl .Deliver)) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inr (.inl .Deliver)) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part__part_ab_E_Deliver n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part__part_ab_E_Deliver
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_abDeliver q))

theorem stepI_baRead (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inl .Read)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inl .Read)))) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inl .Read)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inl .Read)))) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inr (.inr (.inl .Read))) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inr (.inr (.inl .Read))) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part__part__part_ba_E_Read n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part__part__part_ba_E_Read
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_baRead q))

theorem stepI_baDeliver (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inl .Deliver)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inl .Deliver)))) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inl .Deliver)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inl .Deliver)))) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inr (.inr (.inl .Deliver))) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inr (.inr (.inl .Deliver))) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part__part__part_ba_E_Deliver n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part__part__part_ba_E_Deliver
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_baDeliver q))

theorem stepI_vbRead (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inr .Read)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inr .Read)))) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inr .Read)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inr .Read)))) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inr (.inr (.inr .Read))) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inr (.inr (.inr .Read))) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part__part__part_vb_E_Read n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part__part__part_vb_E_Read
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_vbRead q))

theorem stepI_vbDeliver (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inr .Deliver)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inr .Deliver)))) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inr (.inr (.inr (.inr .Deliver)))) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inr (.inr (.inr (.inr .Deliver)))) := by
  refine stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _ ?_
  refine besideRPC_closed (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) normV _ (normV v) xs fun q => ?_
  have hY : (simY n m k ℓ t).handle (.inr (.inr (.inr .Deliver))) q (normV v) =
      ((lookCatch n m k ℓ t (normV v)).bind (simAct n m k ℓ t (.inr (.inr (.inr .Deliver))) q)).rename (σSI n m k ℓ t) := by
    rw [lookCatch_bind]
    show QCode.rename _ (post_secure.sim.handle__part__part__part_vb_E_Deliver n m k ℓ t q (normV v)) = _
    unfold post_secure.sim.handle__part__part__part_vb_E_Deliver
    rfl
  rw [hY]
  exact ClosedP.rename _ (closedP_of_lookCatch v _ (closed_vbDeliver q))

/-- **At KEY's honest ports, the fused step keeps the simulator's flags in order**: it leaves them as they are. -/
theorem stepI_honest (a : (KEY.H ℓ).Port) (v : SF n m k ℓ t) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inl a) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inl a) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts fun u => writeAll [] _ _ (NF n m k ℓ t u)) =
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (.inl a) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (normV v) xs)) ≫ (Fs n m k ℓ t).res.step (.inl a) :=
  stepI_of_code (Fs n m k ℓ t) _ (WRes.ofCode_stepIs _ _ _ _) (NF n m k ℓ t) _ _
    (carryCode_closed _ _ _ normV _ xs (normV_normV v))

end ACBB84
