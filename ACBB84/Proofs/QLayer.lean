/-
# The quantum layer of BB84 is secure (`qlayer_secure_holds`)

Fuses the real world (`qlayer` on `QCHAN`) and the ideal world (`qlayer_secure.sim` on `QMEAS`) into
two flat `HSystem`s via `HSystem.besideL` / `HSystem.besideR` / `HSystem.relabel`, then proves exact
simulation via ONE `HSystem.hom_of_ports` on plain `QMEAS.State` / `QCHAN.State` structures:
  `F s := ⟨s.prepared.isSome || s.taken, s.taken, s.ready, s.measured⟩`,
with quantum map preparing `wire s.prepared s.taken` (Alice's BB84 qubits if prepared and not yet taken,
vacuum otherwise) in front of `inbox`.

Availability (`qlayer_available`) follows from `qlayer_secure_dist` plus a 3-port `HSystem.hom_of_ports`
equating `forwardM` on `QMEAS` with `forward ∘ zeta` on `idealSys` (`sim` on `QMEAS`).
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

/-! ## Fusing the real world (`qlayer` on `QCHAN`) into one flat `HSystem` -/

private abbrev qmAssocIn : QRelabel (QCHAN.O n) ((QCHAN.A n).sum ((QCHAN.B n).sum (QCHAN.E n))) where
  f | .inl a => .inl (.inl a) | .inr (.inl b) => .inl (.inr b) | .inr (.inr e) => .inr e
  hQ j := by rcases j with a | b | e <;> rfl
  hqIn j := by rcases j with a | b | e <;> rfl
  hA j := by rcases j with a | b | e <;> rfl
  hqOut j := by rcases j with a | b | e <;> rfl

private abbrev qmMidSwap :
    QRelabel ((QMEAS.A n).sum ((QCHAN.B n).sum (QCHAN.E n)))
      ((QCHAN.B n).sum ((QMEAS.A n).sum (QCHAN.E n))) where
  f | .inl b => .inr (.inl b) | .inr (.inl a) => .inl a | .inr (.inr e) => .inr (.inr e)
  hQ j := by rcases j with b | a | e <;> rfl
  hqIn j := by rcases j with b | a | e <;> rfl
  hA j := by rcases j with b | a | e <;> rfl
  hqOut j := by rcases j with b | a | e <;> rfl

private abbrev qmOut :
    QRelabel ((QMEAS.B n).sum ((QMEAS.A n).sum (QCHAN.E n))) ((QMEAS.H n).sum (QCHAN.E n)) where
  f | .inl (.inl a) => .inr (.inl a) | .inl (.inr b) => .inl b | .inr e => .inr (.inr e)
  hQ j := by rcases j with (a | b) | e <;> rfl
  hqIn j := by rcases j with (a | b) | e <;> rfl
  hA j := by rcases j with (a | b) | e <;> rfl
  hqOut j := by rcases j with (a | b) | e <;> rfl

/-- The real world fused: `QCHAN`, with `qlayer.alice` on `A` and `qlayer.bob` on `B`. -/
abbrev realSys : HSystem (QIface.empty (C := QSys)) ((QMEAS.H n).sum (QCHAN.E n)) :=
  ((HSystem.besideL (qlayer.bob.hsys n)
      ((HSystem.besideL (qlayer.alice.hsys n) ((QCHAN.hsys n).relabel (qmAssocIn n))).relabel
        (qmMidSwap n))).relabel (qmOut n))

/-- The ideal world fused: `QMEAS`, with `qlayer_secure.sim` on `E`. -/
abbrev idealSys : HSystem (QIface.empty (C := QSys)) ((QMEAS.H n).sum (QCHAN.E n)) :=
  HSystem.besideR (qlayer_secure.sim.hsys n) (QMEAS.hsys n)

/-! ## Bridging the fused `HSystem`s to the categorical real and ideal worlds -/

private def realFusedHom :
    AC.Resource.Hom ((realSys n).res.restrict (QIface.sumRelabel (QMEAS.H n) (QCHAN.E n)))
      (AC.attach ((qlayer n).parL (QCHAN.E n).iface) (QCHAN n).toRes) := by
  let ρin : AC.Relabel (QCHAN.H n).iface ((QCHAN.A n).iface ⊕ᵢ (QCHAN.B n).iface) :=
    { f := fun | .inl a => .inl a | .inr b => .inr b,
      hIn := fun x => by cases x <;> rfl, hOut := fun x => by cases x <;> rfl }
  let ρout : AC.Relabel ((QMEAS.A n).iface ⊕ᵢ (QMEAS.B n).iface) (QMEAS.H n).iface :=
    { f := id, hIn := fun x => by cases x <;> rfl, hOut := fun x => by cases x <;> rfl }
  have hql : qlayer n =
      (AC.Converter.relay ρin).comp
      ((((qlayer.alice n).parL (QCHAN.B n).iface).comp
        (AC.Converter.parR (QMEAS.A n).iface (qlayer.bob n))).comp
        (AC.Converter.relay ρout)) := by
    rw [qlayer]; rfl
  rw [hql]
  let R0 := (QCHAN.hsys n).relabel (qmAssocIn n)
  let R1 := HSystem.besideL (qlayer.alice.hsys n) R0
  let R2 := R1.relabel (qmMidSwap n)
  let R3 := HSystem.besideL (qlayer.bob.hsys n) R2
  let Z0 := (QCHAN n).toRes.restrict (AC.Relabel.sum ρin (AC.Relabel.id (QCHAN.E n).iface))
  let h0 : AC.Resource.Iso
      (R0.res.restrict (QIface.sumRelabel (QCHAN.A n) ((QCHAN.B n).sum (QCHAN.E n))))
      ((Z0.restrict (AC.Relabel.assoc (QCHAN.A n).iface (QCHAN.B n).iface (QCHAN.E n).iface)).restrict
        (AC.Relabel.sum (AC.Relabel.id _) (QIface.sumRelabel' (QCHAN.B n) (QCHAN.E n)))) :=
    (((HSystem.relabelIso (QCHAN.hsys n) (qmAssocIn n)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
    (((AC.restrictCongrIso _ _ (fun j => by rcases j with a | b | e <;> rfl) _).trans
      ((AC.restrictRestrictIso _ _ _).symm)).trans
    ((((unsumIso (QCHAN.res n)).restrict _).trans
      ((AC.restrictRestrictIso _ _ _).symm)).trans
      ((AC.restrictRestrictIso _ _ _).symm)))
  let h1 : AC.Resource.Hom
      (R1.res.restrict (QIface.sumRelabel (QMEAS.A n) ((QCHAN.B n).sum (QCHAN.E n))))
      (AC.attach ((qlayer.alice n).parL ((QCHAN.B n).sum (QCHAN.E n)).iface)
        ((Z0.restrict (AC.Relabel.assoc (QCHAN.A n).iface (QCHAN.B n).iface (QCHAN.E n).iface)).restrict
          (AC.Relabel.sum (AC.Relabel.id _) (QIface.sumRelabel' (QCHAN.B n) (QCHAN.E n))))) :=
    (HSystem.besideLHom (qlayer.alice.hsys n) R0).comp (AC.Resource.Iso.under _ h0).toHom
  let hpass := AC.parLPassIso (qlayer.alice n) (QIface.sumRelabel' (QCHAN.B n) (QCHAN.E n))
    (Z0.restrict (AC.Relabel.assoc (QCHAN.A n).iface (QCHAN.B n).iface (QCHAN.E n).iface))
  let hpar := AC.parLParLIso (qlayer.alice n) (QCHAN.B n).iface (QCHAN.E n).iface Z0
  let mMid : AC.Relabel ((QMEAS.A n).iface ⊕ᵢ ((QCHAN.B n).sum (QCHAN.E n)).iface)
      ((QCHAN.B n).iface ⊕ᵢ ((QMEAS.A n).sum (QCHAN.E n)).iface) :=
    { f := fun | .inl b => .inr (.inl b) | .inr (.inl a) => .inl a | .inr (.inr e) => .inr (.inr e),
      hIn := fun j => by rcases j with b | a | e <;> rfl,
      hOut := fun j => by rcases j with b | a | e <;> rfl }
  let h1' : AC.Resource.Hom
      (R2.res.restrict (QIface.sumRelabel (QCHAN.B n) ((QMEAS.A n).sum (QCHAN.E n))))
      (((AC.attach (((qlayer.alice n).parL (QCHAN.B n).iface).parL (QCHAN.E n).iface) Z0).restrict
          (AC.Relabel.midSwap (QMEAS.A n).iface (QCHAN.B n).iface (QCHAN.E n).iface)).restrict
        (AC.Relabel.sum (AC.Relabel.id _) (QIface.sumRelabel' (QMEAS.A n) (QCHAN.E n)))) :=
    ((((HSystem.relabelIso R1 (qmMidSwap n)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _ ((QIface.sumRelabel (QMEAS.A n) ((QCHAN.B n).sum (QCHAN.E n))).comp mMid)
          (fun j => by rcases j with b | a | e <;> rfl) _).trans
        (AC.restrictRestrictIso _ _ _).symm)).toHom.comp
    (((h1.comp hpass.toHom).restrict mMid).comp
      (((AC.restrictRestrictIso _ _ _).trans
        ((AC.restrictCongrIso _
            ((AC.Relabel.assocInv (QMEAS.A n).iface (QCHAN.B n).iface (QCHAN.E n).iface).comp
              ((AC.Relabel.midSwap (QMEAS.A n).iface (QCHAN.B n).iface (QCHAN.E n).iface).comp
                (AC.Relabel.sum (AC.Relabel.id _) (QIface.sumRelabel' (QMEAS.A n) (QCHAN.E n)))))
            (fun j => by rcases j with b | a | e <;> rfl) _).trans
          ((AC.restrictRestrictIso _ _ _).symm))).trans
        ((hpar.symm.restrict _).trans
          (AC.restrictRestrictIso _ _ _).symm)).toHom)
  let h2 := (HSystem.besideLHom (qlayer.bob.hsys n) R2).comp (AC.Resource.Hom.under _ h1')
  let hpass2 := AC.parLPassIso (qlayer.bob n) (QIface.sumRelabel' (QMEAS.A n) (QCHAN.E n))
    ((AC.attach (((qlayer.alice n).parL (QCHAN.B n).iface).parL (QCHAN.E n).iface) Z0).restrict
      (AC.Relabel.midSwap (QMEAS.A n).iface (QCHAN.B n).iface (QCHAN.E n).iface))
  let hpar2 := AC.parRParLIso (qlayer.bob n) (QMEAS.A n).iface (QCHAN.E n).iface
    (AC.attach (((qlayer.alice n).parL (QCHAN.B n).iface).parL (QCHAN.E n).iface) Z0)
  let mEnd : AC.Relabel ((QMEAS.B n).iface ⊕ᵢ ((QMEAS.A n).sum (QCHAN.E n)).iface)
      ((QMEAS.H n).iface ⊕ᵢ (QCHAN.E n).iface) :=
    { f := fun | .inl (.inl a) => .inr (.inl a) | .inl (.inr b) => .inl b | .inr e => .inr (.inr e),
      hIn := fun j => by rcases j with (a | b) | e <;> rfl,
      hOut := fun j => by rcases j with (a | b) | e <;> rfl }
  let hmid : AC.Resource.Hom
      ((realSys n).res.restrict (QIface.sumRelabel (QMEAS.H n) (QCHAN.E n)))
      ((AC.attach ((AC.Converter.parR (QMEAS.A n).iface (qlayer.bob n)).parL (QCHAN.E n).iface)
        (AC.attach (((qlayer.alice n).parL (QCHAN.B n).iface).parL (QCHAN.E n).iface) Z0)).restrict
        (AC.Relabel.sum ρout (AC.Relabel.id (QCHAN.E n).iface))) :=
    ((((HSystem.relabelIso R3 (qmOut n)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _ ((QIface.sumRelabel (QMEAS.B n) ((QMEAS.A n).sum (QCHAN.E n))).comp mEnd)
          (fun j => by rcases j with (a | b) | e <;> rfl) _).trans
        (AC.restrictRestrictIso _ _ _).symm)).toHom.comp
    (((h2.comp hpass2.toHom).restrict mEnd).comp
      (((AC.restrictRestrictIso _ _ _).trans
        ((AC.restrictCongrIso _
            ((AC.Relabel.midSwapInv (QMEAS.A n).iface (QMEAS.B n).iface (QCHAN.E n).iface).comp
              (AC.Relabel.sum ρout (AC.Relabel.id (QCHAN.E n).iface)))
            (fun j => by rcases j with (a | b) | e <;> rfl) _).trans
          ((AC.restrictRestrictIso _ _ _).symm))).trans
        (hpar2.symm.restrict _)).toHom)
  let hcomp1 := AC.compParLIso (AC.Converter.relay ρin)
    ((((qlayer.alice n).parL (QCHAN.B n).iface).comp
      (AC.Converter.parR (QMEAS.A n).iface (qlayer.bob n))).comp (AC.Converter.relay ρout))
    (QCHAN.E n).iface (QCHAN n).toRes
  let hrel1 := AC.relayParLIso ρin (QCHAN.E n).iface (QCHAN n).toRes
  let hcomp2 := AC.compParLIso
    (((qlayer.alice n).parL (QCHAN.B n).iface).comp (AC.Converter.parR (QMEAS.A n).iface (qlayer.bob n)))
    (AC.Converter.relay ρout) (QCHAN.E n).iface Z0
  let hcomp3 := AC.compParLIso ((qlayer.alice n).parL (QCHAN.B n).iface)
    (AC.Converter.parR (QMEAS.A n).iface (qlayer.bob n)) (QCHAN.E n).iface Z0
  let hrel2 := AC.relayParLIso ρout (QCHAN.E n).iface
    (AC.attach ((AC.Converter.parR (QMEAS.A n).iface (qlayer.bob n)).parL (QCHAN.E n).iface)
      (AC.attach (((qlayer.alice n).parL (QCHAN.B n).iface).parL (QCHAN.E n).iface) Z0))
  exact hmid.comp (hrel2.symm.toHom.comp ((AC.Resource.Iso.under _ hcomp3.symm).toHom.comp
    (hcomp2.symm.toHom.comp ((AC.Resource.Iso.under _ hrel1.symm).toHom.comp hcomp1.symm.toHom))))

private def idealFusedHom :
    AC.Resource.Hom ((idealSys n).res.restrict (QIface.sumRelabel (QMEAS.H n) (QCHAN.E n)))
      (AC.attach (AC.Converter.parR (QMEAS.H n).iface
        ((qlayer_secure.sim n).comp (AC.Converter.relay { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl })))
        (QMEAS n).toRes) := by
  let idRel : AC.Relabel (QCHAN.E n).iface (QCHAN.E n).iface :=
    { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl }
  let h0 := HSystem.besideRHom (qlayer_secure.sim.hsys n) (QMEAS.hsys n)
  let h1 := (AC.Resource.Iso.under (AC.Converter.parR (QMEAS.H n).iface (qlayer_secure.sim n))
    (unsumIso (QMEAS.res n))).toHom
  let h2 := (AC.restrictIdIso (AC.Relabel.sum (AC.Relabel.id (QMEAS.H n).iface) idRel)
    (fun j => by rcases j with h | e <;> rfl)
    (AC.attach (AC.Converter.parR (QMEAS.H n).iface (qlayer_secure.sim n)) (QMEAS n).toRes)).symm.toHom
  let h3 := (AC.relayParRIso idRel (QMEAS.H n).iface
    (AC.attach (AC.Converter.parR (QMEAS.H n).iface (qlayer_secure.sim n)) (QMEAS n).toRes)).symm.toHom
  let h4 := (AC.compParRIso (qlayer_secure.sim n) (AC.Converter.relay idRel) (QMEAS.H n).iface
    (QMEAS n).toRes).symm.toHom
  exact h0.comp (h1.comp (h2.comp (h3.comp h4)))

/-! ## The single `HSystem.hom_of_ports` simulation (`idealSys ⟶ realSys`) -/

/-- Pure quantum part of the state map: prepares `wire s.prepared s.taken` beside `inbox`. -/
private def simQ (s : QMEAS.State n) : (idealSys n).Q ⟶ (realSys n).Q :=
  (wire n s.prepared s.taken ▷ Qubits n) ≫
    (λ_ (Qubits n ⊗ Qubits n)).inv ≫ (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).inv

/-- State map from `idealSys` (`Unit × QMEAS.State n`) to `realSys` (`Unit × (Unit × QCHAN.State n)`). -/
private def simH : (idealSys n).S → ((idealSys n).Q ⟶ AC.reg QSys (realSys n).S ⊗ (realSys n).Q) :=
  letI := (realSys n).canS
  fun ⟨_, s⟩ => simQ n s ≫ writeP ((), ((), mapState n s)) (realSys n).Q

private theorem simH_rhs (j : ((QMEAS.H n).sum (QCHAN.E n)).Port)
    (q : ((QMEAS.H n).sum (QCHAN.E n)).Q j) (s : QMEAS.State n) :
    letI := ((QMEAS.H n).sum (QCHAN.E n)).canQ j
    letI := ((QMEAS.H n).sum (QCHAN.E n)).canA j
    letI := (realSys n).canS
    (writeQ q (((QMEAS.H n).sum (QCHAN.E n)).qIn j) ⊗ₘ simH n ((), s)) ≫ (realSys n).stepM j =
      ((((QMEAS.H n).sum (QCHAN.E n)).qInObj j) ◁ simQ n s) ≫
        ((realSys n).handle j q ((), ((), mapState n s))).eval
          (fun r => writeQ r.1 (((QMEAS.H n).sum (QCHAN.E n)).qOut j) ⊗ₘ writeP r.2 (realSys n).Q) := by
  dsimp only
  let _ := ((QMEAS.H n).sum (QCHAN.E n)).canQ j
  let _ := ((QMEAS.H n).sum (QCHAN.E n)).canA j
  let _ := (realSys n).canS
  rw [simH, ← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom, Category.assoc,
    (realSys n).step_written j q ((), ((), mapState n s)), MonoidalCategory.id_tensorHom]

/-- Unfold all `QState` / `qInObj` / `qOutObj` aliases in `QLayer` before running `hom_ext_*` + `qroute_simp`. -/
local macro "qlayer_dsimp" : tactic =>
  `(tactic| dsimp only [QMEAS.QState, QCHAN.QState, qlayer.alice.QState, qlayer.bob.QState,
      qlayer_secure.sim.QState, forward.QState, forwardM.QState,
      QIface.qInObj, QIface.qOutObj, QIface.sum, QIface.ofCIface, qObj,
      QMEAS.H, QMEAS.A, QMEAS.B, QMEAS.E, QCHAN.A, QCHAN.B, QCHAN.E,
      forward.out, forwardM.out, cod, wire])

local macro "qlayer_qroute_unit" : tactic =>
  `(tactic| ((try qlayer_dsimp); refine hom_ext_unit ?_; qroute_simp))

local macro "qlayer_qroute_u" : tactic =>
  `(tactic| ((try qlayer_dsimp); refine hom_ext_triple fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ q₁ q₂ => ?_; qroute_simp))

local macro "qlayer_qroute_q" : tactic =>
  `(tactic| ((try qlayer_dsimp); refine hom_ext_triple fun p₁ p₂ ⟨⟩ ⟨⟩ q₁ q₂ => ?_; qroute_simp))

local macro "qlayer_qroute_l" : tactic =>
  `(tactic| ((try qlayer_dsimp); refine hom_ext_triple_l fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ q₁ q₂ => ?_; qroute_simp))

private theorem simHom_init :
    (idealSys n).init.eval (simH n) = (realSys n).initM := by
  dsimp only [idealSys, realSys, HSystem.besideR, HSystem.besideL, HSystem.relabel, HSystem.initM]
  rw [QMEAS.init, QCHAN.init, qlayer.alice.init, qlayer.bob.init, qlayer_secure.sim.init]
  simp only [HProg.bind, HProg.whiskerR, HProg.whiskerL,
    HProg.eval_map, HProg.eval_pure,
    simH, simQ, wire, mapState, Option.isSome_none, Bool.or_false]
  qlayer_qroute_unit

private def simHom : AC.Resource.Hom (idealSys n).res (realSys n).res := by
  refine HSystem.hom_of_ports (idealSys n) (realSys n) (simH n) (simHom_init n) ?port
  case port =>
    intro j q ⟨⟨⟩, s⟩
    rw [simH_rhs]
    rcases s with ⟨prep, taken, ready, measured⟩
    rcases j with (a | b) | e
    · -- A.Prepare (x, θ)
      cases a
      rcases q with ⟨x, θ⟩
      dsimp only [idealSys, realSys, HSystem.besideR, HSystem.besideL, HSystem.relabel,
        QMEAS.hsys, QCHAN.hsys, qlayer.alice.hsys, qlayer.bob.hsys, qlayer_secure.sim.hsys,
        qmOut, qmMidSwap, qmAssocIn]
      rw [QMEAS.handle_A_Prepare.eq_def, qlayer.alice.handle_A_Prepare.eq_def]
      simp only [HProg.interp, HProg.whiskerL, HProg.bind,
        HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [QCHAN.handle_A_Send.eq_def]
      cases prep <;> cases taken
      all_goals
        simp only [Option.isNone_none, Option.isNone_some, Option.isSome_none, Option.isSome_some,
          Bool.or_false, Bool.or_true, Bool.false_eq_true,
          Bool.not_false, Bool.not_true, ↓reduceIte,
          HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          simH, simQ, wire, mapState]
        qlayer_qroute_u
    · -- B.Measure θ'
      cases b
      dsimp only [idealSys, realSys, HSystem.besideR, HSystem.besideL, HSystem.relabel,
        QMEAS.hsys, QCHAN.hsys, qlayer.alice.hsys, qlayer.bob.hsys, qlayer_secure.sim.hsys,
        qmOut, qmMidSwap, qmAssocIn]
      rw [QMEAS.handle_B_Measure.eq_def, qlayer.bob.handle_B_Measure.eq_def]
      simp only [HProg.interp, HProg.whiskerL, HProg.bind,
        HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [QCHAN.handle_B_Receive.eq_def]
      cases ready <;> cases measured
      · -- ready = false, measured = false
        simp only [Bool.not_false, Bool.true_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          simH, simQ, wire, mapState]
        qlayer_qroute_u
      · -- ready = false, measured = true
        simp only [Bool.not_false, Bool.true_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          simH, simQ, wire, mapState]
        qlayer_qroute_u
      · -- ready = true, measured = false (both sides run `measBB84 q` on `inbox`)
        simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.and_self, Bool.false_eq_true,
          ↓reduceIte, HProg.interp, HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          HProg.eval_meas, simH, simQ, wire, mapState, ← Category.assoc, AC.Register.comp_case]
        qlayer_dsimp
        let _ := (realSys n).canS
        refine case_eq_of_factor
          (p := (λ_ (𝟙_ QSys)).hom)
          (q := (λ_ (Qubits n)).inv ≫ (wire n prep taken ▷ Qubits n) ≫
            (λ_ (Qubits n ⊗ Qubits n)).inv ≫ (λ_ (𝟙_ QSys ⊗ (Qubits n ⊗ Qubits n))).inv)
          ?_ ?_
        · qlayer_qroute_u
        · intro y; qlayer_qroute_l
      · -- ready = true, measured = true
        simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, HProg.interp, HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          simH, simQ, wire, mapState]
        qlayer_qroute_u
    · -- E.{Take, Put, Pass}
      cases e
      · -- E.Take
        dsimp only [idealSys, realSys, HSystem.besideR, HSystem.besideL, HSystem.relabel,
          QMEAS.hsys, QCHAN.hsys, qlayer.alice.hsys, qlayer.bob.hsys, qlayer_secure.sim.hsys,
          qmOut, qmMidSwap, qmAssocIn]
        rw [qlayer_secure.sim.handle_qc_E_Take.eq_def]
        simp only [HProg.interp, HProg.whiskerL, HProg.bind,
          HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        rw [QMEAS.handle_E_Take.eq_def, QCHAN.handle_E_Take.eq_def]
        cases prep <;> cases taken
        all_goals
          simp only [Option.isSome_none, Option.isSome_some,
            Bool.or_false, Bool.or_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
            Bool.not_false, Bool.not_true, ↓reduceIte,
            HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
            simH, simQ, wire, mapState]
          qlayer_qroute_u
      · -- E.Put
        dsimp only [idealSys, realSys, HSystem.besideR, HSystem.besideL, HSystem.relabel,
          QMEAS.hsys, QCHAN.hsys, qlayer.alice.hsys, qlayer.bob.hsys, qlayer_secure.sim.hsys,
          qmOut, qmMidSwap, qmAssocIn]
        rw [qlayer_secure.sim.handle_qc_E_Put.eq_def]
        simp only [HProg.interp, HProg.whiskerL, HProg.bind,
          HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        rw [QMEAS.handle_E_Put.eq_def, QCHAN.handle_E_Put.eq_def]
        cases ready
        all_goals
          simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
            simH, simQ, wire, mapState]
          qlayer_qroute_q
      · -- E.Pass
        dsimp only [idealSys, realSys, HSystem.besideR, HSystem.besideL, HSystem.relabel,
          QMEAS.hsys, QCHAN.hsys, qlayer.alice.hsys, qlayer.bob.hsys, qlayer_secure.sim.hsys,
          qmOut, qmMidSwap, qmAssocIn]
        rw [qlayer_secure.sim.handle_qc_E_Pass.eq_def]
        simp only [HProg.interp, HProg.whiskerL, HProg.bind,
          HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
        rw [QMEAS.handle_E_Pass.eq_def, QCHAN.handle_E_Pass.eq_def]
        cases prep <;> cases taken <;> cases ready
        all_goals
          simp only [Option.isSome_none, Option.isSome_some,
            Bool.or_false, Bool.or_true, Bool.false_and, Bool.true_and, Bool.and_false,
            Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
            HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
            simH, simQ, wire, mapState]
          qlayer_qroute_u

/-! ## Availability: `forwardM` on `QMEAS` equals `forward ∘ zeta` on `idealSys` (`sim` on `QMEAS`) -/

private abbrev availIdeal :
    HSystem (QIface.empty (C := QSys)) ((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))) :=
  HSystem.besideR (forwardM.hsys n) (QMEAS.hsys n)

private abbrev availReal :
    HSystem (QIface.empty (C := QSys)) ((QMEAS.H n).sum (QIface.ofCIface (forward.out n))) :=
  HSystem.besideR (forward.hsys n) (idealSys n)

private abbrev flushRel :
    QRelabel ((QMEAS.H n).sum (QIface.ofCIface (forward.out n)))
      ((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))) where
  f | .inl h => .inl h | .inr .Flush => .inr .Flush
  hQ j := by rcases j with h | ⟨⟩ <;> rfl
  hqIn j := by rcases j with h | ⟨⟩ <;> rfl
  hA j := by rcases j with h | ⟨⟩ <;> rfl
  hqOut j := by rcases j with h | ⟨⟩ <;> rfl

private abbrev availReal' :
    HSystem (QIface.empty (C := QSys)) ((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))) :=
  (availReal n).relabel (flushRel n)

private def availQ : (availIdeal n).Q ⟶ (availReal' n).Q :=
  (λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (λ_ (𝟙_ QSys ⊗ Qubits n)).inv

private def availH : (availIdeal n).S →
    ((availIdeal n).Q ⟶ AC.reg QSys (availReal' n).S ⊗ (availReal' n).Q) :=
  letI := (availReal' n).canS
  fun ⟨_, s⟩ => availQ n ≫ writeP ((), ((), s)) (availReal' n).Q

private theorem availHom_init :
    (availIdeal n).init.eval (availH n) = (availReal' n).initM := by
  dsimp only [availIdeal, availReal', availReal, idealSys, HSystem.besideR, HSystem.relabel,
    HSystem.initM]
  rw [QMEAS.init, forwardM.init, forward.init, qlayer_secure.sim.init]
  simp only [HProg.bind, HProg.whiskerR, HProg.whiskerL,
    HProg.eval_map, HProg.eval_pure, availH, availQ]
  qlayer_qroute_unit

private def availHom : AC.Resource.Hom (availIdeal n).res (availReal' n).res := by
  refine HSystem.hom_of_ports (availIdeal n) (availReal' n) (availH n) (availHom_init n) ?port
  case port =>
    intro j q ⟨⟨⟩, s⟩
    let _ := ((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))).canQ j
    let _ := ((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))).canA j
    let _ := (availReal' n).canS
    have hrhs :
        (writeQ q (((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))).qIn j) ⊗ₘ availH n ((), s)) ≫
          (availReal' n).stepM j =
        ((((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))).qInObj j) ◁ availQ n) ≫
          ((availReal' n).handle j q ((), ((), s))).eval
            (fun r => writeQ r.1 (((QMEAS.H n).sum (QIface.ofCIface (forwardM.out n))).qOut j) ⊗ₘ
              writeP r.2 (availReal' n).Q) := by
      rw [availH, ← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom, Category.assoc,
        (availReal' n).step_written j q ((), ((), s)), MonoidalCategory.id_tensorHom]
    rw [hrhs]
    rcases j with (a | b) | f
    · -- A.Prepare
      cases a
      dsimp only [availIdeal, availReal', availReal, idealSys, HSystem.besideR, HSystem.relabel,
        QMEAS.hsys, forwardM.hsys, forward.hsys, qlayer_secure.sim.hsys, flushRel]
      rw [QMEAS.handle_A_Prepare.eq_def]
      rcases s with ⟨prep, taken, ready, measured⟩
      cases prep
      all_goals
        simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          availH, availQ]
        qlayer_qroute_u
    · -- B.Measure
      cases b
      dsimp only [availIdeal, availReal', availReal, idealSys, HSystem.besideR, HSystem.relabel,
        QMEAS.hsys, forwardM.hsys, forward.hsys, qlayer_secure.sim.hsys, flushRel]
      rw [QMEAS.handle_B_Measure.eq_def]
      rcases s with ⟨prep, taken, ready, measured⟩
      cases ready <;> cases measured
      · simp only [Bool.not_false, Bool.true_or, ↓reduceIte,
          HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          availH, availQ]
        qlayer_qroute_u
      · simp only [Bool.not_false, Bool.true_or, ↓reduceIte,
          HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          availH, availQ]
        qlayer_qroute_u
      · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          HProg.eval_meas, availH, availQ, ← Category.assoc, AC.Register.comp_case]
        qlayer_dsimp
        let _ := (availReal' n).canS
        refine case_eq_of_factor
          (p := (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).inv)
          (q := 𝟙 (Qubits n))
          ?_ ?_
        · qlayer_qroute_u
        · intro y; qlayer_qroute_l
      · simp only [Bool.not_true, Bool.or_true, ↓reduceIte,
          HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
          availH, availQ]
        qlayer_qroute_u
    · -- out.Flush
      cases f
      dsimp only [availIdeal, availReal', availReal, idealSys, HSystem.besideR, HSystem.relabel,
        QMEAS.hsys, forwardM.hsys, forward.hsys, qlayer_secure.sim.hsys, flushRel]
      rw [forwardM.handle_out_Flush.eq_def, forward.handle_out_Flush.eq_def]
      simp only [HProg.interp, HProg.whiskerL, HProg.bind,
        HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [qlayer_secure.sim.handle_qc_E_Pass.eq_def]
      simp only [HProg.interp, HProg.whiskerL, HProg.bind, HProg.eval_map]
      rw [QMEAS.handle_E_Pass.eq_def]
      rcases s with ⟨prep, taken, ready, measured⟩
      cases prep <;> cases taken <;> cases ready
      all_goals
        simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
          ↓reduceIte, HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure, availH, availQ]
        qlayer_qroute_u

/-! ## Security and availability (`qlayer_secure_holds`) -/

/-- The real world (`qlayer` on `QCHAN`) and ideal world (`sim` on `QMEAS`) are indistinguishable. -/
theorem qlayer_secure_dist :
    AC.Secure Set.univ (QCHAN n) (qlayer n) (QMEAS n)
      ((qlayer_secure.sim n).comp (AC.Converter.relay { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl }))
      (fun _ => 0) := by
  intro D _
  have hobs : AC.obs (((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface
      ((qlayer_secure.sim n).comp (AC.Converter.relay { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl })))).comp D) =
      AC.obs (((QCHAN n).comp ((qlayer n).parL (QCHAN.E n).iface)).comp D) := by
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp, AC.toRes_comp]
    exact ((idealFusedHom n).under D).obs_eq.symm.trans
      ((((simHom n).restrict _).under D).obs_eq.trans ((realFusedHom n).under D).obs_eq)
  simp [AC.dist, hobs]

/-- Availability: with honest forwarding on `E`, `qlayer` on `QCHAN` behaves identically to `forwardM` on `QMEAS`. -/
theorem qlayer_available :
    AC.Available Set.univ (QCHAN n) (qlayer n) (QMEAS n)
      ((forward n).comp (qlayer_secure.zeta n)) (forwardM n) (fun _ => 0) := by
  intro D _
  let idE : AC.Relabel (QCHAN.E n).iface (QCHAN.E n).iface :=
    { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl }
  let idF : AC.Relabel (forward.out n).iface (forward.out n).iface :=
    { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl }
  let rFlush : AC.Relabel (forward.out n).iface (forwardM.out n).iface :=
    { f := fun | .Flush => .Flush,
      hIn := fun x => by cases x; rfl,
      hOut := fun x => by cases x; rfl }
  have hzeta : qlayer_secure.zeta n = (AC.Converter.relay idF).comp (AC.Converter.relay rFlush) := by
    rw [qlayer_secure.zeta.eq_def, qlayer_secure.adapter.eq_def]
  -- Step 1: `qlayer` on `QCHAN` + `forward ∘ zeta` = `sim` on `QMEAS` + `forward ∘ zeta`
  have h1 : AC.obs ((((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface
        ((qlayer_secure.sim n).comp (AC.Converter.relay idE)))).comp
        (AC.Converter.parR (QMEAS.H n).iface ((forward n).comp (qlayer_secure.zeta n)))).comp D) =
      AC.obs ((((QCHAN n).comp ((qlayer n).parL (QCHAN.E n).iface)).comp
        (AC.Converter.parR (QMEAS.H n).iface ((forward n).comp (qlayer_secure.zeta n)))).comp D) := by
    let D' : AC.Distinguisher ((QMEAS.H n).iface ⊕ᵢ (QCHAN.E n).iface) :=
      (AC.Converter.parR (QMEAS.H n).iface ((forward n).comp (qlayer_secure.zeta n))).comp D
    have hd := qlayer_secure_dist n D' trivial
    have h0 : AC.dist D'
        ((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface
          ((qlayer_secure.sim n).comp (AC.Converter.relay idE))))
        ((QCHAN n).comp ((qlayer n).parL (QCHAN.E n).iface)) = 0 :=
      le_antisymm hd (abs_nonneg _)
    have heq := sub_eq_zero.mp (abs_eq_zero.mp h0)
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp, AC.toRes_comp] at heq
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp, AC.toRes_comp, AC.toRes_comp, AC.toRes_comp]
    exact (AC.attachCompIso _ D _).toHom.obs_eq.symm.trans
      (heq.trans (AC.attachCompIso _ D _).toHom.obs_eq)
  -- Step 2: `forwardM` on `QMEAS` = `forward ∘ zeta` on `(sim on QMEAS)` (from `availHom`)
  let hIdeal : AC.Resource.Hom
      ((availIdeal n).res.restrict (QIface.sumRelabel (QMEAS.H n) (QIface.ofCIface (forwardM.out n))))
      (AC.attach (AC.Converter.parR (QMEAS.H n).iface (forwardM n)) (QMEAS n).toRes) :=
    (HSystem.besideRHom (forwardM.hsys n) (QMEAS.hsys n)).comp
      (AC.Resource.Iso.under _ (unsumIso (QMEAS.res n))).toHom
  let hReal : AC.Resource.Hom
      ((availReal' n).res.restrict (QIface.sumRelabel (QMEAS.H n) (QIface.ofCIface (forwardM.out n))))
      (AC.attach (AC.Converter.parR (QMEAS.H n).iface ((forward n).comp (qlayer_secure.zeta n)))
        (AC.attach (AC.Converter.parR (QMEAS.H n).iface
          ((qlayer_secure.sim n).comp (AC.Converter.relay idE))) (QMEAS n).toRes)) := by
    rw [hzeta]
    let Z := AC.attach (AC.Converter.parR (QMEAS.H n).iface
      ((qlayer_secure.sim n).comp (AC.Converter.relay idE))) (QMEAS n).toRes
    let h0 := (HSystem.besideRHom (forward.hsys n) (idealSys n)).comp
      (AC.Resource.Hom.under _ (idealFusedHom n))
    let ha := ((HSystem.relabelIso (availReal n) (flushRel n)).restrict
      (QIface.sumRelabel (QMEAS.H n) (QIface.ofCIface (forwardM.out n)))).trans
      (AC.restrictRestrictIso _ _ _)
    let hb := AC.restrictCongrIso
      ((flushRel n).toRelabel.comp (QIface.sumRelabel (QMEAS.H n) (QIface.ofCIface (forwardM.out n))))
      ((QIface.sumRelabel (QMEAS.H n) (QIface.ofCIface (forward.out n))).comp
        (AC.Relabel.sum (AC.Relabel.id (QMEAS.H n).iface) rFlush))
      (fun j => by rcases j with h | ⟨⟩ <;> rfl) (availReal n).res
    let hc := (AC.restrictRestrictIso
      (QIface.sumRelabel (QMEAS.H n) (QIface.ofCIface (forward.out n)))
      (AC.Relabel.sum (AC.Relabel.id (QMEAS.H n).iface) rFlush)
      (availReal n).res).symm
    let hid := (AC.restrictIdIso (AC.Relabel.sum (AC.Relabel.id (QMEAS.H n).iface) idF)
      (fun j => by rcases j with h | ⟨⟩ <;> rfl)
      (AC.attach (AC.Converter.parR (QMEAS.H n).iface (forward n)) Z)).symm
    let hr1 := (AC.relayParRIso idF (QMEAS.H n).iface
      (AC.attach (AC.Converter.parR (QMEAS.H n).iface (forward n)) Z)).symm
    let hr2 := (AC.relayParRIso rFlush (QMEAS.H n).iface
      (AC.attach (AC.Converter.parR (QMEAS.H n).iface (AC.Converter.relay idF))
        (AC.attach (AC.Converter.parR (QMEAS.H n).iface (forward n)) Z))).symm
    let hc1 := (AC.compParRIso (AC.Converter.relay idF) (AC.Converter.relay rFlush)
      (QMEAS.H n).iface (AC.attach (AC.Converter.parR (QMEAS.H n).iface (forward n)) Z)).symm
    let hc2 := (AC.compParRIso (forward n)
      ((AC.Converter.relay idF).comp (AC.Converter.relay rFlush)) (QMEAS.H n).iface Z).symm
    exact (ha.trans (hb.trans hc)).toHom.comp
      ((h0.restrict _).comp
        (((hid.trans hr1).restrict _).toHom.comp (hr2.toHom.comp (hc1.toHom.comp hc2.toHom))))
  have h2 : AC.obs (((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface (forwardM n))).comp D) =
      AC.obs ((((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface
        ((qlayer_secure.sim n).comp (AC.Converter.relay idE)))).comp
        (AC.Converter.parR (QMEAS.H n).iface ((forward n).comp (qlayer_secure.zeta n)))).comp D) := by
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp, AC.toRes_comp, AC.toRes_comp]
    exact (hIdeal.under D).obs_eq.symm.trans
      ((((availHom n).restrict _).under D).obs_eq.trans (hReal.under D).obs_eq)
  have hobs : AC.obs ((((QCHAN n).comp ((qlayer n).parL (QCHAN.E n).iface)).comp
        (AC.Converter.parR (QMEAS.H n).iface ((forward n).comp (qlayer_secure.zeta n)))).comp D) =
      AC.obs (((QMEAS n).comp (AC.Converter.parR (QMEAS.H n).iface (forwardM n))).comp D) :=
    h1.symm.trans h2.symm
  simp [AC.dist, hobs]

theorem qlayer_secure_holds : qlayer_secure.statement n :=
  ⟨qlayer_available n, qlayer_secure_dist n⟩

end

end ACBB84.QLayer
