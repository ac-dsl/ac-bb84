/-
# The quantum layer of BB84 is secure (`qlayer_secure_holds`)

Fuses the real world (`qlayer` on `QCHAN`) and the ideal world (`qlayer_secure.sim` on `QMEAS`)
into unit-free flat `HSystem`s via `fuse_hsys`, then proves exact `0`-error security and
availability via `HSystem.hom_of_ports` + `hprog_simp` + `qroute`.
-/
import ACBB84.Proofs.Helpers

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD ACBB84.Proofs
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACBB84.QLayer

noncomputable section

variable (n : ℕ)

/-- The real channel's wire, reconstructed from `QMEAS`'s `prepared` and `taken`. -/
def wire : Option (Bits n × Bits n) → Bool → (𝟙_ QSys ⟶ Qubits n)
  | some (x, θ), false => prepBB84 x θ
  | _, _ => vacuum n

/-- Classical state map from `QMEAS.State n` to `QCHAN.State n`. -/
def mapState (s : QMEAS.State n) : QCHAN.State n :=
  ⟨s.prepared.isSome || s.taken, s.taken, s.ready, s.measured⟩

private abbrev idE : AC.Relabel (QCHAN.E n).iface (QCHAN.E n).iface where
  f := id
  hIn _ := rfl
  hOut _ := rfl

private def simQ (s : QMEAS.State n) : Qubits n ⟶ Qubits n ⊗ Qubits n :=
  (λ_ (Qubits n)).inv ≫ (wire n s.prepared s.taken ▷ Qubits n)

local macro "qlayer_qroute" : tactic =>
  `(tactic| (
    dsimp only [QMEAS.QState, QCHAN.QState, qlayer.alice.QState, qlayer.bob.QState,
      qlayer_secure.sim.QState, forward.QState, forwardM.QState,
      QIface.qInObj, QIface.qOutObj, QIface.sum, QIface.ofCIface, qObj,
      QMEAS.H, QMEAS.A, QMEAS.B, QMEAS.E, QCHAN.A, QCHAN.B, QCHAN.E,
      forward.out, forwardM.out, cod]
    qroute [simQ, wire]))

set_option maxHeartbeats 400000 in
/-- The real world (`qlayer` on `QCHAN`) and ideal world (`sim` on `QMEAS`) are indistinguishable. -/
theorem qlayer_secure_dist :
    AC.Secure Set.univ (QCHAN n) (qlayer n) (QMEAS n)
      ((qlayer_secure.sim n).comp (AC.Converter.relay (idE n)))
      (fun _ => 0) := by
  intro D _
  suffices hq :
      ((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface
        ((qlayer_secure.sim n).comp (AC.Converter.relay (idE n))))).q =
      ((QCHAN n).comp ((qlayer n).parL (QCHAN.E n).iface)).q by
    rw [AC.dist_q hq rfl, AC.dist_self]
  apply Eq.trans; · fuse_hsys [QMEAS, qlayer_secure]
  symm; apply Eq.trans; · fuse_hsys [QCHAN, qlayer]
  symm
  refine congrArg (· ≫ _) (ACLang.hom_toConv_q ?_)
  refine HSystem.hom_of_ports _ _
    (fun s => simQ n s ≫ writeP (C := QSys) (mapState n s) (Qubits n ⊗ Qubits n)) ?_ ?_
  · hprog_simp [simQ, wire, mapState]; qlayer_qroute
  · intro j q s
    rcases s with ⟨prep, taken, ready, measured⟩
    rcases j with (a | b) | e
    · cases a; rcases q with ⟨x, θ⟩
      cases prep <;> cases taken
      all_goals hprog_simp [simQ, wire, mapState]; qlayer_qroute
    · cases b
      cases ready <;> cases measured
      · hprog_simp [simQ, wire, mapState]; qlayer_qroute
      · hprog_simp [simQ, wire, mapState]; qlayer_qroute
      · hprog_simp [simQ, wire, mapState]
        simp only [← Category.assoc, AC.Register.comp_case]
        refine case_eq_of_factor (p := (λ_ (𝟙_ QSys)).hom)
          (q := simQ n ⟨prep, taken, true, false⟩ ≫ (λ_ (Qubits n ⊗ Qubits n)).inv) ?_ ?_
        · qlayer_qroute
        · intro y; qlayer_qroute
      · hprog_simp [simQ, wire, mapState]; qlayer_qroute
    · cases e
      · cases prep <;> cases taken
        all_goals hprog_simp [simQ, wire, mapState]; qlayer_qroute
      · cases ready
        all_goals hprog_simp [simQ, wire, mapState]; qlayer_qroute
      · cases prep <;> cases taken <;> cases ready
        all_goals hprog_simp [simQ, wire, mapState]; qlayer_qroute

/-- Availability: with honest forwarding on `E`, `qlayer` on `QCHAN` behaves identically to `forwardM` on `QMEAS`. -/
theorem qlayer_available :
    AC.Available Set.univ (QCHAN n) (qlayer n) (QMEAS n)
      ((forward n).comp (qlayer_secure.zeta n)) (forwardM n) (fun _ => 0) := by
  have h := (qlayer_secure_dist n).available (𝒟a := Set.univ)
    (βR := (forward n).comp (qlayer_secure.zeta n)) (βF := forwardM n) (δ := fun _ => 0) ?_
  · simpa only [add_zero] using h
  · intro D _
    suffices hq :
        ((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface
          (((qlayer_secure.sim n).comp (AC.Converter.relay (idE n))).comp
            ((forward n).comp (qlayer_secure.zeta n))))).q =
        ((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface (forwardM n))).q by
      rw [AC.dist_q hq rfl, AC.dist_self]
    apply Eq.trans; · fuse_hsys [QMEAS, qlayer_secure, forward]
    symm; apply Eq.trans; · fuse_hsys [QMEAS, forwardM]
    symm
    refine congrArg (· ≫ _) (ACLang.hom_toConv_q ?_)
    refine HSystem.hom_of_ports _ _
      (fun s => writeP (C := QSys) s (Qubits n)) ?_ ?_
    · hprog_simp; qlayer_qroute
    · intro j q s
      rcases s with ⟨prep, taken, ready, measured⟩
      rcases j with (a | b) | f
      · cases a; cases prep
        all_goals hprog_simp; qlayer_qroute
      · cases b
        cases ready <;> cases measured
        · hprog_simp; qlayer_qroute
        · hprog_simp; qlayer_qroute
        · hprog_simp
          simp only [← Category.assoc, AC.Register.comp_case]
          refine case_eq_of_factor (p := (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).hom) (q := 𝟙 (Qubits n)) ?_ ?_
          · qlayer_qroute
          · intro y; qlayer_qroute
        · hprog_simp; qlayer_qroute
      · cases f
        cases prep <;> cases taken <;> cases ready
        all_goals hprog_simp; qlayer_qroute

theorem qlayer_secure_holds : qlayer_secure.statement n :=
  ⟨qlayer_available n, qlayer_secure_dist n⟩

end

end ACBB84.QLayer
