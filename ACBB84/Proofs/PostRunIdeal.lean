/-
# Stage S1b: Ideal world fusion and exact simulation `idealSys ⟶ RUN .ideal`

Fuses the ideal world (`post_secure.sim` using `[QMEAS, [AUTH, [AUTHR, AUTHR]]]` on `KEY ℓ`)
into one flat `HSystem` (`idealSys`), and proves exact simulation `idealSys ⟶ RUN .ideal` up to
`normIdeal` via `HSystem.homOn_of_ports`:
* **`obs_ideal_eq_run`**: every distinguisher observes the exact same probability on the ideal
  world of `post_secure` and on `RUN .ideal`.
-/
import ACBB84.Proofs.PostRun

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACBB84.Proofs ACBB84.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACBB84.PostRunIdeal

noncomputable section

variable (n m k ℓ t : ℕ)

/-! ## Generic `HProg.interp` bind lemma -/

private theorem interp_bind {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    {Q₁ Q₂ Q₃ : QSys} {α β : Type} (c : HProg I Q₁ Q₂ α) (k : α → HProg I Q₂ Q₃ β) (sr : R.S) :
    (c.bind k).interp R sr = (c.interp R sr).bind fun r => (k r.1).interp R r.2 := by
  induction c generalizing sr with
  | pure a => rfl
  | map f m ih => simp only [HProg.bind, HProg.interp, ih]
  | meas X hX f m ih =>
    simp only [HProg.bind, HProg.interp]
    congr 1; funext x; rw [ih x k sr]
  | draw X fX nX hX m ih =>
    simp only [HProg.bind, HProg.interp]
    congr 1; funext x; exact ih x k sr
  | ask j q pre m ih =>
    simp only [HProg.bind, HProg.interp]
    congr 1
    rw [HProg.bind_assoc]
    congr 1; funext r
    simp only [HProg.bind, ih]

/-! ## Fusing the ideal world (`post_secure.sim` on `KEY ℓ` + `assumpSys`) -/

/-- The honest assumed interface as `post_secure.sim` sees it (`A ⊕ᵢ B` per resource). -/
abbrev SimHAssumpIface : AC.Interface QSys :=
  ((QMEAS.A n).iface ⊕ᵢ (QMEAS.B n).iface) ⊕ᵢ
    (((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ (AUTH.B (AliceMsg n m k ℓ t)).iface) ⊕ᵢ
      (((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.B (BobMsg n)).iface) ⊕ᵢ
        ((AUTHR.A Bool).iface ⊕ᵢ (AUTHR.B Bool).iface)))

/-- Exact input relay into `post_secure.sim` (matching `claim post_secure`). -/
abbrev mSimInRel :
    AC.Relabel ((KEY.E ℓ).iface ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      ((KEY.E ℓ).iface ⊕ᵢ (SimHAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)) :=
  { f := id,
    hIn := fun j => by rcases j with e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl,
    hOut := fun j => by rcases j with e | (((a | b) | (a | b) | (a | b) | (a | b)) | (e | e | e | e)) <;> rfl }

/-- Exact output relay out of `post_secure.sim` (matching `claim post_secure`). -/
abbrev mSimOutRel : AC.Relabel (EPostIface n m k ℓ t) (EPostIface n m k ℓ t) :=
  { f := id,
    hIn := fun j => by rcases j with e | e | e | e <;> rfl,
    hOut := fun j => by rcases j with e | e | e | e <;> rfl }

/-- Exact simulator converter in `post_secure.statement`. -/
abbrev idealSimConv : AC.Converter (KEY.E ℓ).iface (EPostIface n m k ℓ t) :=
  ((AC.Converter.relay (AC.Relabel.rightUnitorInv (KEY.E ℓ).iface)).comp
    ((AC.Converter.parR (KEY.E ℓ).iface (assumpRes n m k ℓ t)).comp
      ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp
        (post_secure.sim n m k ℓ t)))).comp
    (AC.Converter.relay (mSimOutRel n m k ℓ t))

private abbrev idealBaseRel :
    QRelabel (((KEY.H ℓ).sum (KEY.E ℓ)).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))
      ((KEY.H ℓ).sum ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))) where
  f | .inl h => .inl (.inl h)
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr p) => .inr p
  hQ j := by rcases j with h | e | p <;> rfl
  hqIn j := by rcases j with h | e | p <;> rfl
  hA j := by rcases j with h | e | p <;> rfl
  hqOut j := by rcases j with h | e | p <;> rfl

/-- `KEY ℓ` side by side with `assumpSys`, grouped as `KEY.H ⊕ (KEY.E ⊕ (HAssump ⊕ EPost))`. -/
abbrev idealBase : HSystem (QIface.empty (C := QSys))
    ((KEY.H ℓ).sum ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))) :=
  (HSystem.par (KEY.hsys ℓ) (assumpSys n m k ℓ t)).relabel (idealBaseRel n m k ℓ t)

/-- The ideal world fused: `post_secure.sim` attached to `idealBase`'s right face. -/
abbrev idealSys : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) :=
  HSystem.besideR (post_secure.sim.hsys n m k ℓ t) (idealBase n m k ℓ t)

private def keyUnsumHom :
    AC.Resource.Hom
      ((KEY.hsys ℓ).res.restrict (sumFlatRel (AC.Relabel.id (KEY.H ℓ).iface) (AC.Relabel.id (KEY.E ℓ).iface)))
      (KEY ℓ).toRes :=
  ((AC.restrictCongrIso _ (QIface.sumRelabel (KEY.H ℓ) (KEY.E ℓ))
    (fun j => by rcases j with h | e <;> rfl) (KEY.hsys ℓ).res).trans
    (unsumIso (KEY.hsys ℓ).res)).toHom

private abbrev idealZpar : AC.Resource (((KEY.H ℓ).iface ⊕ᵢ (KEY.E ℓ).iface) ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)) :=
  AC.Resource.par (KEY ℓ).toRes (assumpRes n m k ℓ t).toRes

private abbrev idealZassoc :
    AC.Resource ((KEY.H ℓ).iface ⊕ᵢ ((KEY.E ℓ).iface ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))) :=
  (idealZpar n m k ℓ t).restrict
    (AC.Relabel.assoc (KEY.H ℓ).iface (KEY.E ℓ).iface (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))

private def mSimInFlat :
    AC.Relabel ((KEY.E ℓ).iface ⊕ᵢ (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))).iface :=
  { f := fun
      | .inl e => .inl e
      | .inr (.inl h) => .inr (.inl ((hAssumpRel n m k ℓ t).f h))
      | .inr (.inr e) => .inr (.inr ((ePostRel n m k ℓ t).f e)),
    hIn := fun j => by rcases j with e | ((h | h | h | h) | (e | e | e | e)) <;> rfl,
    hOut := fun j => by rcases j with e | ((h | h | h | h) | (e | e | e | e)) <;> rfl }

private def idealBaseHom :
    AC.Resource.Hom
      ((idealBase n m k ℓ t).res.restrict
        (QIface.sumRelabel (KEY.H ℓ) ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))))
      ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInFlat n m k ℓ t))) := by
  let mAssump := sumFlatRel (hAssumpRel n m k ℓ t) (ePostRel n m k ℓ t)
  let mKey := sumFlatRel (AC.Relabel.id (KEY.H ℓ).iface) (AC.Relabel.id (KEY.E ℓ).iface)
  let hPar : AC.Resource.Hom
      (((HSystem.par (KEY.hsys ℓ) (assumpSys n m k ℓ t)).res.restrict
          (QIface.sumRelabel ((KEY.H ℓ).sum (KEY.E ℓ)) ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))).restrict
        (AC.Relabel.sum mKey mAssump))
      (idealZpar n m k ℓ t) :=
    ((HSystem.parHom (KEY.hsys ℓ) (assumpSys n m k ℓ t)).restrict _).comp
      ((parRestrictIso (KEY.hsys ℓ).res (assumpSys n m k ℓ t).res mKey mAssump).toHom.comp
        ((AC.Resource.Hom.parL (keyUnsumHom ℓ) _).comp
          (AC.Resource.Hom.parR _ (assumpFusedHom n m k ℓ t))))
  let P := (HSystem.par (KEY.hsys ℓ) (assumpSys n m k ℓ t)).res
  let r0 := QIface.sumRelabel ((KEY.H ℓ).sum (KEY.E ℓ)) ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))
  let r1 := AC.Relabel.sum mKey mAssump
  let r2 := (AC.Relabel.assoc (KEY.H ℓ).iface (KEY.E ℓ).iface (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)).comp
      (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInFlat n m k ℓ t))
  let rSrc := (idealBaseRel n m k ℓ t).toRelabel.comp
      (QIface.sumRelabel (KEY.H ℓ) ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))))
  let rTarget := r0.comp (r1.comp r2)
  let h1a := (HSystem.relabelIso (HSystem.par (KEY.hsys ℓ) (assumpSys n m k ℓ t)) (idealBaseRel n m k ℓ t)).restrict
      (QIface.sumRelabel (KEY.H ℓ) ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))))
  let h1b := AC.restrictRestrictIso (idealBaseRel n m k ℓ t).toRelabel
      (QIface.sumRelabel (KEY.H ℓ) ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))) P
  let h1c := AC.restrictCongrIso rSrc rTarget
      (fun j => by rcases j with h | (e | ((a | a | a | a) | (e | e | e | e))) <;> rfl) P
  let h1d := (AC.restrictRestrictIso r0 (r1.comp r2) P).symm
  let h1e := (AC.restrictRestrictIso r1 r2 (P.restrict r0)).symm
  let h1 := h1a.trans (h1b.trans (h1c.trans (h1d.trans h1e)))
  let h2 := AC.restrictRestrictIso
      (AC.Relabel.assoc (KEY.H ℓ).iface (KEY.E ℓ).iface (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInFlat n m k ℓ t)) (idealZpar n m k ℓ t)
  exact h1.toHom.comp ((hPar.restrict r2).comp h2.symm.toHom)

private def idealSimAttachHom :
    AC.Resource.Hom
      ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (post_secure.sim n m k ℓ t))
        ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInRel n m k ℓ t)))) := by
  let h1a : AC.Resource.Hom
      ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      ((AC.attach (AC.Converter.parR (KEY.H ℓ).iface (post_secure.sim.hsys n m k ℓ t).conv)
          ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInFlat n m k ℓ t)))).restrict
        (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (ePostRel n m k ℓ t))) :=
    ((AC.restrictRestrictIso (QIface.sumRelabel (KEY.H ℓ) (EPost n m k ℓ t))
        (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (ePostRel n m k ℓ t))
        (idealSys n m k ℓ t).res).symm.toHom).comp
      (((HSystem.besideRHom (post_secure.sim.hsys n m k ℓ t) (idealBase n m k ℓ t)).comp
        (AC.Resource.Hom.under _ (idealBaseHom n m k ℓ t))).restrict _)
  let mSimI_raw : AC.Relabel ((KEY.E ℓ).iface ⊕ᵢ (SimHAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t))
      ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))).iface :=
    { f := id, hIn := by ports_rfl, hOut := by ports_rfl }
  let mSimO_raw : AC.Relabel (EPost n m k ℓ t).iface (EPostIface n m k ℓ t) :=
    { f := id, hIn := by ports_rfl, hOut := by ports_rfl }
  have hsim : post_secure.sim n m k ℓ t = (post_secure.sim.hsys n m k ℓ t).convOn mSimI_raw mSimO_raw := rfl
  let Z1 := (idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInRel n m k ℓ t))
  let hZ : AC.Resource.Iso
      ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInFlat n m k ℓ t)))
      (Z1.restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) mSimI_raw)) :=
    (AC.restrictCongrIso _
        ((AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInRel n m k ℓ t)).comp
          (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) mSimI_raw))
        (fun j => by rcases j with h | (e | ((a | a | a | a) | (e | e | e | e))) <;> rfl) _).trans
      (AC.restrictRestrictIso _ _ _).symm
  let h1b : AC.Resource.Iso
      ((AC.attach (AC.Converter.parR (KEY.H ℓ).iface (post_secure.sim.hsys n m k ℓ t).conv)
          ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInFlat n m k ℓ t)))).restrict
        (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (ePostRel n m k ℓ t)))
      (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (post_secure.sim n m k ℓ t)) Z1) :=
    ((AC.restrictCongrIso (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (ePostRel n m k ℓ t))
        (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) mSimO_raw)
        (fun j => by rcases j with h | (e | e | e | e) <;> rfl) _).trans
      ((AC.Resource.Iso.under _ hZ).restrict _)).trans
      (hsim ▸ (convOn_parR_iso (post_secure.sim.hsys n m k ℓ t) mSimI_raw mSimO_raw Z1).symm)
  exact h1a.comp h1b.toHom

/-- Bridge from `idealSys` to `AC.attach (parR KEY.H idealSimConv) (KEY ℓ).toRes`. -/
def idealFusedHom :
    AC.Resource.Hom ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (idealSimConv n m k ℓ t)) (KEY ℓ).toRes) := by
  let Zkey := (KEY ℓ).toRes
  let ZkeyR := Zkey.restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (AC.Relabel.rightUnitorInv (KEY.E ℓ).iface))
  let hRight : AC.Resource.Iso (idealZassoc n m k ℓ t)
      (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (AC.Converter.parR (KEY.E ℓ).iface (assumpRes n m k ℓ t))) ZkeyR) := by
    let h1 := AC.parRParRIso (assumpRes n m k ℓ t) (KEY.H ℓ).iface (KEY.E ℓ).iface ZkeyR
    let h2 := AC.parRIso (ZkeyR.restrict (AC.Relabel.assocInv (KEY.H ℓ).iface (KEY.E ℓ).iface _))
      (assumpRes n m k ℓ t)
    let hL : AC.Resource.Iso
        ((ZkeyR.restrict (AC.Relabel.assocInv (KEY.H ℓ).iface (KEY.E ℓ).iface _)).restrictL) Zkey :=
      (AC.restrictLIso _).trans
        ((AC.restrictRestrictIso _ _ _).trans
          ((AC.restrictRestrictIso _ _ _).trans
            (AC.restrictIdIso _ (fun j => by rcases j with h | e <;> rfl) Zkey)))
    exact (h1.trans ((h2.trans (hL.parL (assumpRes n m k ℓ t).toRes)).restrict _)).symm
  let Zpar := AC.attach (AC.Converter.parR (KEY.H ℓ).iface (AC.Converter.parR (KEY.E ℓ).iface (assumpRes n m k ℓ t))) ZkeyR
  let hSimInIso : AC.Resource.Iso
      ((idealZassoc n m k ℓ t).restrict (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimInRel n m k ℓ t)))
      (AC.attach (AC.Converter.parR (KEY.H ℓ).iface (AC.Converter.relay (mSimInRel n m k ℓ t))) Zpar) :=
    (hRight.restrict _).trans (AC.relayParRIso (mSimInRel n m k ℓ t) (KEY.H ℓ).iface Zpar).symm
  let h2 := (idealSimAttachHom n m k ℓ t).comp (AC.Resource.Iso.under _ hSimInIso).toHom
  let h3 := (AC.compParRIso (AC.Converter.relay (mSimInRel n m k ℓ t)) (post_secure.sim n m k ℓ t) (KEY.H ℓ).iface Zpar).symm
  let h4 := (AC.compParRIso (AC.Converter.parR (KEY.E ℓ).iface (assumpRes n m k ℓ t))
    ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp (post_secure.sim n m k ℓ t)) (KEY.H ℓ).iface ZkeyR).symm
  let h5 := (AC.relayParRIso (AC.Relabel.rightUnitorInv (KEY.E ℓ).iface) (KEY.H ℓ).iface Zkey).symm
  let Cinner := (AC.Converter.relay (AC.Relabel.rightUnitorInv (KEY.E ℓ).iface)).comp
    ((AC.Converter.parR (KEY.E ℓ).iface (assumpRes n m k ℓ t)).comp
      ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp (post_secure.sim n m k ℓ t)))
  let h6 := (AC.compParRIso (AC.Converter.relay (AC.Relabel.rightUnitorInv (KEY.E ℓ).iface))
    ((AC.Converter.parR (KEY.E ℓ).iface (assumpRes n m k ℓ t)).comp
      ((AC.Converter.relay (mSimInRel n m k ℓ t)).comp (post_secure.sim n m k ℓ t))) (KEY.H ℓ).iface Zkey).symm
  let Zinner := AC.attach (AC.Converter.parR (KEY.H ℓ).iface Cinner) Zkey
  let h7 := (AC.restrictIdIso (AC.Relabel.sum (AC.Relabel.id (KEY.H ℓ).iface) (mSimOutRel n m k ℓ t))
    (fun j => by rcases j with h | (e | e | e | e) <;> rfl) Zinner).symm.trans
    ((AC.relayParRIso (mSimOutRel n m k ℓ t) (KEY.H ℓ).iface Zinner).symm.trans
      (AC.compParRIso Cinner (AC.Converter.relay (mSimOutRel n m k ℓ t)) (KEY.H ℓ).iface Zkey).symm)
  exact h2.comp (h3.toHom.comp (h4.toHom.comp ((AC.Resource.Iso.under _ h5).toHom.comp
    (h6.toHom.comp h7.toHom))))

/-! ## Reachability normaliser `normIdeal`, `mapIdealH`, and routing helpers -/

/-- Plain tuple alias for `(idealBase n m k ℓ t).S` (avoids unfolding `HSystem.par`/`relabel` in `whnf`). -/
abbrev IdealBaseState (n m k ℓ t : ℕ) :=
  (((AUTHR.State Bool × AUTHR.State (BobMsg n)) × AUTH.State (AliceMsg n m k ℓ t)) × QMEAS.State n) ×
    KEY.State ℓ

/-- Plain tuple alias for `IdealState n m k ℓ t` (avoids unfolding `post_secure.sim.hsys` in `whnf`). -/
abbrev IdealState (n m k ℓ t : ℕ) :=
  post_secure.sim.State n m k ℓ t × IdealBaseState n m k ℓ t

/-- Plain tensor alias for `IdealBaseQ n`. -/
abbrev IdealBaseQ (n : ℕ) : QSys :=
  ((((𝟙_ QSys ⊗ 𝟙_ QSys) ⊗ 𝟙_ QSys) ⊗ Qubits n) ⊗ 𝟙_ QSys)

/-- Plain tensor alias for `IdealQ n`. -/
abbrev IdealQ (n : ℕ) : QSys :=
  𝟙_ QSys ⊗ IdealBaseQ n

local instance instCanHoldIdealState (n m k ℓ t : ℕ) : CanHold QSys (IdealState n m k ℓ t) :=
  (idealSys n m k ℓ t).canS

/-- Reachability normaliser on `IdealState n m k ℓ t`. -/
def normIdeal (s : IdealState n m k ℓ t) : IdealState n m k ℓ t :=
  let sim := s.1
  let qm := s.2.1.2
  let key := s.2.2
  let measured := sim.measured && qm.ready
  let baDone := sim.baDone && measured
  let answered := sim.answered && sim.aliceSent && baDone
  let abDone := sim.abDone && answered
  let toBob := abDone
  let judged := sim.judged && measured && abDone
  let toAlice := sim.toAlice && judged
  let startedA := sim.aliceSent || key.newStartA
  let startedB := measured || key.newStartB || key.startedB
  let newGetA := key.newGetA && startedA
  let newGetB := key.newGetB && startedB
  let msg := aliceMsg sim.x sim.θ sim.π sim.pa sim.au sim.θ'
  let pass := (bobFinish (ℓ := ℓ) sim.y sim.θ' msg).1
  ( { sim with measured, baDone, answered, abDone, judged, toAlice, toBob },
    ( ( ( ⟨if judged then some pass else none, toAlice⟩,
          ⟨if measured then some sim.θ' else none, baDone⟩ ),
        ⟨if answered then some msg else none, abDone⟩ ),
      ⟨if sim.aliceSent then some (sim.x, sim.θ) else none, qm.taken, qm.ready, measured⟩ ),
    { key with
        startedA, startedB,
        forA := if toAlice then some pass else none,
        forB := if abDone then some pass else none,
        newGetA, newGetB } )

/-- Caught-up `RunState` extracted from `IdealState n m k ℓ t` with measurement outcome `(y', ms')`. -/
def mapIdealState (s : IdealState n m k ℓ t) (y' : Bits n) (ms' : Bool) : RunState n m k ℓ t :=
  let sim := s.1
  let qm := s.2.1.2
  let key := s.2.2
  { x := sim.x, θ := sim.θ, π := sim.π, pa := sim.pa, au := sim.au,
    θ' := sim.θ', y := y', kIdeal := key.key,
    aliceSent := sim.aliceSent || key.newStartA,
    taken := qm.taken, ready := qm.ready, measured := ms',
    baDelivered := sim.baDone,
    answered := sim.answered || (key.newGetA && sim.baDone),
    abDelivered := sim.abDone,
    judged := sim.judged || (key.newGetB && sim.abDone),
    vbDelivered := sim.toAlice }

/-- Strip all `𝟙_ QSys` factors from `IdealQ n` to `Qubits n`. -/
def mapIdealQ : IdealQ n ⟶ Qubits n :=
  (λ_ _).hom ≫ (ρ_ _).hom ≫
  (((λ_ (𝟙_ QSys)).hom ▷ 𝟙_ QSys) ▷ Qubits n) ≫
  ((λ_ (𝟙_ QSys)).hom ▷ Qubits n) ≫
  (λ_ (Qubits n)).hom

/-- Re-insert the `𝟙_ QSys` factors from `Qubits n` back into `IdealQ n`. -/
def unmapIdealQ : Qubits n ⟶ IdealQ n :=
  (λ_ (Qubits n)).inv ≫
  ((λ_ (𝟙_ QSys)).inv ▷ Qubits n) ≫
  (((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ▷ Qubits n) ≫
  (ρ_ _).inv ≫ (λ_ _).inv

/-- State map `idealSys ⟶ RUN .ideal`: executes the deferred `B.Start` measurement eagerly when
`key.newStartB && qm.ready && !sim.measured`. -/
def mapIdealH (s : IdealState n m k ℓ t) :
    IdealQ n ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n :=
  if s.2.2.newStartB && s.2.1.2.ready && !s.1.measured then
    mapIdealQ n ≫
      AC.Register.case (X := Bits n) (L := 𝟙_ QSys) (R := 𝟙_ QSys)
        ((λ_ _).inv ≫ (𝟙_ QSys ◁ (measBB84 s.1.θ' ≫ (ρ_ _).inv)))
        (fun y' => (λ_ _).hom ≫ vacuum n ≫ writeP (mapIdealState n m k ℓ t s y' true) (Qubits n))
  else
    mapIdealQ n ≫ writeP (mapIdealState n m k ℓ t s s.1.y s.1.measured) (Qubits n)

local macro "ideal_dsimp" : tactic =>
  `(tactic| dsimp only [RUN, runHandle, idealSys, idealBase, assumpSys, abBaVbSys, baVbSys,
      HSystem.besideR, HSystem.besideL, HSystem.relabel, HSystem.par,
      QMEAS.hsys, AUTH.hsys, AUTHR.hsys, KEY.hsys, post_secure.sim.hsys,
      idealBaseRel, qMid, mapIdealQ, unmapIdealQ, IdealQ, IdealBaseQ,
      QMEAS.QState, AUTH.QState, AUTHR.QState, KEY.QState, post_secure.sim.QState,
      QMEAS.O, AUTH.O, AUTHR.O, KEY.O,
      QIface.qInObj, QIface.qOutObj, QIface.sum, QIface.ofCIface, qObj,
      KEY.H, KEY.A, KEY.B, KEY.E, QMEAS.H, QMEAS.A, QMEAS.B, QMEAS.E,
      AUTH.H, AUTH.A, AUTH.B, AUTH.E, AUTHR.H, AUTHR.A, AUTHR.B, AUTHR.E,
      EPost, HAssump, PostI, cod,
      RunState.msg, RunState.finish, RunState.pass, RunState.aKey, RunState.bKey])

/-- Extensionality for `L ⊗ IdealQ n ⟶ Z` (arbitrary bystander `L : QSys`). -/
private theorem hom_ext_L_idealQ {L Z : QSys} {f g : L ⊗ IdealQ n ⟶ Z}
    (h : ∀ (l₁ l₂ : L) (q₁ q₂ : Qubits n),
      mm f (qkron (Matrix.single l₁ l₂ (1 : ℂ)) (qkron unitMat (qkron (qkron (qkron (qkron unitMat unitMat) unitMat)
          (Matrix.single q₁ q₂ (1 : ℂ))) unitMat))) =
      mm g (qkron (Matrix.single l₁ l₂ (1 : ℂ)) (qkron unitMat (qkron (qkron (qkron (qkron unitMat unitMat) unitMat)
          (Matrix.single q₁ q₂ (1 : ℂ))) unitMat)))) : f = g := by
  ideal_dsimp
  refine hom_ext_pair fun l₁ l₂ a₁ a₂ => ?_
  rcases a₁ with ⟨⟨⟩, ⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩, q₁⟩, ⟨⟩⟩⟩
  rcases a₂ with ⟨⟨⟩, ⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩, q₂⟩, ⟨⟩⟩⟩
  have hsingle :
      (Matrix.single (PUnit.unit, ((((PUnit.unit, PUnit.unit), PUnit.unit), q₁), PUnit.unit))
        (PUnit.unit, ((((PUnit.unit, PUnit.unit), PUnit.unit), q₂), PUnit.unit)) (1 : ℂ) :
        Matrix ((IdealQ n)).carrier ((IdealQ n)).carrier ℂ) =
      qkron unitMat (qkron (qkron (qkron (qkron unitMat unitMat) unitMat)
        (Matrix.single q₁ q₂ (1 : ℂ))) unitMat) := by
    ext ⟨⟨⟩, ⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩, a⟩, ⟨⟩⟩⟩ ⟨⟨⟩, ⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩, b⟩, ⟨⟩⟩⟩
    by_cases h1 : q₁ = a <;> by_cases h2 : q₂ = b <;>
      simp [qkron, unitMat, Matrix.kroneckerMap_apply, Matrix.single_apply, h1, h2] <;>
      rintro ⟨⟩ <;> contradiction
  rw [hsingle]
  exact h l₁ l₂ q₁ q₂

/-- Extensionality for `𝟙_ QSys ⊗ IdealQ n ⟶ Z`. -/
private theorem hom_ext_u_idealQ {Z : QSys} {f g : 𝟙_ QSys ⊗ IdealQ n ⟶ Z}
    (h : ∀ (q₁ q₂ : Qubits n),
      mm f (qkron unitMat (qkron unitMat (qkron (qkron (qkron (qkron unitMat unitMat) unitMat)
          (Matrix.single q₁ q₂ (1 : ℂ))) unitMat))) =
      mm g (qkron unitMat (qkron unitMat (qkron (qkron (qkron (qkron unitMat unitMat) unitMat)
          (Matrix.single q₁ q₂ (1 : ℂ))) unitMat)))) : f = g :=
  hom_ext_L_idealQ n fun ⟨⟩ ⟨⟩ q₁ q₂ => by
    simp only [single_unit_eq_unitMat]; exact h q₁ q₂

local macro "ideal_qroute_unit" : tactic =>
  `(tactic| ((try ideal_dsimp); (try repeat rw [eqToHom_refl]); refine hom_ext_unit ?_; qroute_simp; first | done | (repeat erw [eqToHom_refl]; qroute_simp)))

local macro "ideal_route_L" : tactic =>
  `(tactic| ((try ideal_dsimp); (try simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or]); (try repeat rw [eqToHom_refl]); refine hom_ext_L_idealQ _ fun l₁ l₂ q₁ q₂ => ?_; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done) | (repeat erw [eqToHom_refl]; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done))))

local macro "ideal_route_u" : tactic =>
  `(tactic| ((try ideal_dsimp); (try simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or]); (try repeat rw [eqToHom_refl]); refine hom_ext_u_idealQ _ fun q₁ q₂ => ?_; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done) | (repeat erw [eqToHom_refl]; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done))))

local macro "ideal_route_L_u" : tactic =>
  `(tactic| ((try ideal_dsimp); (try simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or]); (try repeat rw [eqToHom_refl]); refine hom_ext_pair fun l₁ l₂ ⟨⟩ ⟨⟩ => ?_; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done) | (repeat erw [eqToHom_refl]; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done))))

local macro "ideal_route_u_u" : tactic =>
  `(tactic| ((try ideal_dsimp); (try simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or]); (try repeat rw [eqToHom_refl]); refine hom_ext_pair fun ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ => ?_; simp only [single_unit_eq_unitMat]; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done) | (repeat erw [eqToHom_refl]; qroute_simp; first | done | (convert rfl; all_goals exact ite_congr rfl (fun _ => rfl) (fun _ => rfl); done))))

local macro "ideal_route_uu" : tactic =>
  `(tactic| ((try ideal_dsimp); (try simp only [Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or]); (try repeat rw [eqToHom_refl]); refine hom_ext_pair fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ ⟨⟩ ⟨⟩ => ?_; simp only [single_pair_qkron (𝟙_ QSys) (𝟙_ QSys), single_pair_qkron, single_unit_eq_unitMat]; qroute_simp; first | done | (repeat erw [eqToHom_refl]; qroute_simp)))

private theorem mapIdealH_rhs_false (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : IdealState n m k ℓ t)
    (h : (s.2.2.newStartB && s.2.1.2.ready && !s.1.measured) = false) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapIdealH n m k ℓ t s) ≫ (RUN .ideal n m k ℓ t).stepM j =
      (((PostI n m k ℓ t).qInObj j) ◁ mapIdealQ n) ≫
        ((RUN .ideal n m k ℓ t).handle j q (mapIdealState n m k ℓ t s s.1.y s.1.measured)).eval
          (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n)) := by
  dsimp only [mapIdealH]
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rw [← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom,
    Category.assoc, RUN_step_written .ideal n m k ℓ t j q (mapIdealState n m k ℓ t s s.1.y s.1.measured),
    MonoidalCategory.id_tensorHom]

private theorem comp_of_eq_id {X Y : QSys} {f : X ⟶ X} {g : X ⟶ Y} (h : f = 𝟙 X) : f ≫ g = g := by
  rw [h, Category.id_comp]

private theorem mapIdealH_rhs_true_m1 (Q₀ A B : QSys) (f : A ⟶ B) :
    (Q₀ ◁ ((λ_ A).inv ≫ (𝟙_ QSys ◁ f))) ≫ (α_ Q₀ (𝟙_ QSys) B).inv ≫ ((ρ_ Q₀).hom ▷ B) =
      Q₀ ◁ f := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h1 : (Q₀ ◁ (𝟙_ QSys ◁ f)) ≫ (α_ Q₀ (𝟙_ QSys) B).inv =
      (α_ Q₀ (𝟙_ QSys) A).inv ≫ ((Q₀ ⊗ 𝟙_ QSys) ◁ f) := by
    rw [associator_inv_naturality_right]
  rw [reassoc_of% h1, whisker_exchange, ← Category.assoc]
  have h2 : (Q₀ ◁ (λ_ A).inv) ≫ (α_ Q₀ (𝟙_ QSys) A).inv ≫ ((ρ_ Q₀).hom ▷ A) = 𝟙 (Q₀ ⊗ A) := by
    monoidal
  rw [Category.assoc, reassoc_of% h2]

private theorem mapIdealH_rhs_true_m2 (Q₀ A : QSys) (v : 𝟙_ QSys ⟶ A) :
    (α_ Q₀ (𝟙_ QSys) (𝟙_ QSys)).hom ≫ (Q₀ ◁ (λ_ (𝟙_ QSys)).hom) ≫ (Q₀ ◁ v) =
      ((ρ_ Q₀).hom ▷ 𝟙_ QSys) ≫ (ρ_ Q₀).hom ≫ (ρ_ Q₀).inv ≫ (Q₀ ◁ v) := by
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1; monoidal

private theorem mapIdealH_rhs_true (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : IdealState n m k ℓ t)
    (h : (s.2.2.newStartB && s.2.1.2.ready && !s.1.measured) = true) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapIdealH n m k ℓ t s) ≫ (RUN .ideal n m k ℓ t).stepM j =
      (((PostI n m k ℓ t).qInObj j) ◁ mapIdealQ n) ≫
        AC.Register.case (X := Bits n) (L := (PostI n m k ℓ t).qInObj j) (R := 𝟙_ QSys)
          ((PostI n m k ℓ t).qInObj j ◁ (measBB84 s.1.θ' ≫ (ρ_ _).inv))
          (fun y' =>
            ((ρ_ ((PostI n m k ℓ t).qInObj j)).hom ≫ (ρ_ _).inv ≫ ((PostI n m k ℓ t).qInObj j ◁ vacuum n)) ≫
              ((RUN .ideal n m k ℓ t).handle j q (mapIdealState n m k ℓ t s y' true)).eval
                (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n))) := by
  dsimp only [mapIdealH]
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  simp only [h, ↓reduceIte]
  rw [← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom, Category.assoc]
  rw [MonoidalCategory.id_tensorHom, tensorHom_def', Category.assoc]
  rw [AC.Register.whiskerLeft_case, AC.Register.case_comp]
  refine congrArg (((PostI n m k ℓ t).qInObj j ◁ mapIdealQ n) ≫ ·) ?_
  refine case_eq_of_factor (p := (ρ_ ((PostI n m k ℓ t).qInObj j)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ fun y' => ?_
  · simp only [MonoidalCategory.whiskerLeft_id, tensorHom_id, Category.assoc]
    exact (mapIdealH_rhs_true_m1 ((PostI n m k ℓ t).qInObj j) (Qubits n)
      (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys) (measBB84 s.1.θ' ≫ (ρ_ _).inv)).symm
  · have hstep := RUN_step_written .ideal n m k ℓ t j q (mapIdealState n m k ℓ t s y' true)
    have h1 := mapIdealH_rhs_true_m2 ((PostI n m k ℓ t).qInObj j) (Qubits n) (vacuum n)
    symm
    simp only [tensorHom_id, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% h1]
    congr 1; congr 1; congr 1; congr 1
    rw [← Category.assoc ((PostI n m k ℓ t).qInObj j ◁ writeP _ _), ← tensorHom_def', hstep]

/-! ## Init and `decide` preservation lemmas for `normIdeal` -/

private theorem idealSim_initN :
    (idealSys n m k ℓ t).init.eval (fun s => writeP (normIdeal n m k ℓ t s) (IdealQ n)) =
      (idealSys n m k ℓ t).initM := by
  rw [HSystem.initM]
  dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel, HSystem.par,
    post_secure.sim.hsys, KEY.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys]
  rw [post_secure.sim.init, KEY.init, QMEAS.init, AUTH.init, AUTHR.init, AUTHR.init]
  simp only [HProg.bind, HProg.whiskerR, HProg.whiskerL, HProg.eval_map, HProg.eval_pure, eval_draw_eq,
    normIdeal, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private theorem idealSim_init :
    (idealSys n m k ℓ t).init.eval (mapIdealH n m k ℓ t) = (RUN .ideal n m k ℓ t).initM := by
  rw [HSystem.initM]
  dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel, HSystem.par,
    post_secure.sim.hsys, KEY.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys, RUN, runInit]
  rw [post_secure.sim.init, KEY.init, QMEAS.init, AUTH.init, AUTHR.init, AUTHR.init]
  simp only [HProg.bind, HProg.whiskerR, HProg.whiskerL, HProg.eval_map, HProg.eval_pure, eval_draw_eq,
    mapIdealH, mapIdealState, mapIdealQ, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp only [comp_sample_hom]
  refine congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun x =>
    congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ =>
      congrArg (ACLang.sample (C := QSys) (TestSet m k)) (funext fun π =>
        congrArg (ACLang.sample (C := QSys) (Seed m ℓ)) (funext fun pa =>
          congrArg (ACLang.sample (C := QSys) (Seed m t)) (funext fun au =>
            congrArg (ACLang.sample (C := QSys) (Bits n)) (funext fun θ' =>
              congrArg (ACLang.sample (C := QSys) (Bits ℓ)) (funext fun kIdeal => ?_)))))))
  ideal_qroute_unit

private theorem ite_eq_ite_of_eq {α : Type*} {b₁ b₂ : Bool} {x y : α} (h : b₁ = b₂) :
    (if b₁ = true then x else y) = (if b₂ = true then x else y) := by rw [h]

private theorem ite_eq_left_of_true {α : Type*} {b : Bool} {x y : α} (h : b = true) :
    (if b = true then x else y) = x := by simp [h]

local macro "norm_ideal_split" : tactic =>
  `(tactic| (
    repeat' apply And.intro
    all_goals
      (try apply ite_eq_ite_of_eq)
      (try apply ite_eq_left_of_true)))

private theorem normIdeal_idem (s : IdealState n m k ℓ t) :
    normIdeal n m k ℓ t (normIdeal n m k ℓ t s) = normIdeal n m k ℓ t s := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_startA (s : IdealState n m k ℓ t) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t (sn.1, sn.2.1, { sn.2.2 with startedA := true, newStartA := true }) =
      (sn.1, sn.2.1, { sn.2.2 with startedA := true, newStartA := true }) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_getA (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).2.2.startedA = true) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t (sn.1, sn.2.1, { sn.2.2 with newGetA := true }) =
      (sn.1, sn.2.1, { sn.2.2 with newGetA := true }) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and] at h ⊢
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_startB (s : IdealState n m k ℓ t) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t (sn.1, sn.2.1, { sn.2.2 with startedB := true, newStartB := true }) =
      (sn.1, sn.2.1, { sn.2.2 with startedB := true, newStartB := true }) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_getB (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).2.2.startedB = true) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t (sn.1, sn.2.1, { sn.2.2 with newGetB := true }) =
      (sn.1, sn.2.1, { sn.2.2 with newGetB := true }) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and] at h ⊢
  norm_ideal_split
  all_goals first | rfl | decide +revert

/-- Post-`catchup` state of `idealSys` on a normalized state `sn`, given measurement outcome `y'`
(used only when `nSB && rd && !ms = true`). -/
def catchupState (s : IdealState n m k ℓ t) (y' : Bits n) : IdealState n m k ℓ t :=
  let sim := s.1
  let qm := s.2.1.2
  let key := s.2.2
  let aS' := sim.aliceSent || key.newStartA
  let didMeas := key.newStartB && qm.ready && !sim.measured
  let y'' := if didMeas then y' else sim.y
  let ms' := sim.measured || didMeas
  let an' := sim.answered || (key.newGetA && sim.baDone)
  let jd' := sim.judged || (key.newGetB && sim.abDone)
  let msg := aliceMsg sim.x sim.θ sim.π sim.pa sim.au sim.θ'
  let pass := (bobFinish (ℓ := ℓ) y'' sim.θ' msg).1
  ( { sim with y := y'', aliceSent := aS', measured := ms', answered := an', judged := jd' },
    ( ( ( ⟨if jd' then some pass else none, sim.toAlice⟩,
          ⟨if ms' then some sim.θ' else none, sim.baDone⟩ ),
        ⟨if an' then some msg else none, sim.abDone⟩ ),
      ⟨if aS' then some (sim.x, sim.θ) else none, qm.taken, qm.ready, ms'⟩ ),
    { key with
        newStartA := false, newGetA := false, newStartB := false, newGetB := false } )

private theorem normIdeal_catchup (s : IdealState n m k ℓ t) (y' : Bits n) :
    normIdeal n m k ℓ t (catchupState n m k ℓ t (normIdeal n m k ℓ t s) y') =
      catchupState n m k ℓ t (normIdeal n m k ℓ t s) y' := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  by_cases hM : (nSB && rd && !(ms && rd)) = true
  · have hmsF : (ms && rd) = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hM; exact hM.2
    have hrd : rd = true := by simp only [Bool.and_eq_true] at hM; exact hM.1.2
    subst hrd
    simp only [Bool.and_true] at hmsF
    subst hmsF
    simp only [normIdeal, catchupState, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, post_secure.sim.State.mk.injEq,
      AUTHR.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
    norm_ideal_split
    all_goals first | rfl | decide +revert
  · have hMF : (nSB && rd && !(ms && rd)) = false := Bool.eq_false_iff.mpr hM
    simp only [normIdeal, catchupState, hMF, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
      AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
    norm_ideal_split
    all_goals first | rfl | decide +revert

private theorem normIdeal_taken (s : IdealState n m k ℓ t) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t (sn.1, ((sn.2.1.1, { sn.2.1.2 with taken := true }), sn.2.2)) =
      (sn.1, ((sn.2.1.1, { sn.2.1.2 with taken := true }), sn.2.2)) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_ready (s : IdealState n m k ℓ t) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t (sn.1, ((sn.2.1.1, { sn.2.1.2 with ready := true }), sn.2.2)) =
      (sn.1, ((sn.2.1.1, { sn.2.1.2 with ready := true }), sn.2.2)) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_taken_ready (s : IdealState n m k ℓ t) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t (sn.1, ((sn.2.1.1, { sn.2.1.2 with taken := true, ready := true }), sn.2.2)) =
      (sn.1, ((sn.2.1.1, { sn.2.1.2 with taken := true, ready := true }), sn.2.2)) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and]
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_baDeliver (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.measured = true) :
    let sn := normIdeal n m k ℓ t s
    normIdeal n m k ℓ t
        ({ sn.1 with baDone := true },
         ((((sn.2.1.1.1.1, { sn.2.1.1.1.2 with delivered := true }), sn.2.1.1.2), sn.2.1.2), sn.2.2)) =
      ({ sn.1 with baDone := true },
       ((((sn.2.1.1.1.1, { sn.2.1.1.1.2 with delivered := true }), sn.2.1.1.2), sn.2.1.2), sn.2.2)) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and] at h ⊢
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_abDeliver (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.answered = true) :
    let sn := normIdeal n m k ℓ t s
    let pass := (bobFinish (ℓ := ℓ) sn.1.y sn.1.θ' (aliceMsg sn.1.x sn.1.θ sn.1.π sn.1.pa sn.1.au sn.1.θ')).1
    normIdeal n m k ℓ t
        ({ sn.1 with abDone := true, toBob := true },
         ((((sn.2.1.1.1, { sn.2.1.1.2 with delivered := true }), sn.2.1.2),
           { sn.2.2 with forB := some pass }))) =
      ({ sn.1 with abDone := true, toBob := true },
       ((((sn.2.1.1.1, { sn.2.1.1.2 with delivered := true }), sn.2.1.2),
         { sn.2.2 with forB := some pass }))) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and] at h ⊢
  norm_ideal_split
  all_goals first | rfl | decide +revert

private theorem normIdeal_vbDeliver (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.judged = true) :
    let sn := normIdeal n m k ℓ t s
    let pass := (bobFinish (ℓ := ℓ) sn.1.y sn.1.θ' (aliceMsg sn.1.x sn.1.θ sn.1.π sn.1.pa sn.1.au sn.1.θ')).1
    normIdeal n m k ℓ t
        ({ sn.1 with toAlice := true },
         ((((({ sn.2.1.1.1.1 with delivered := true }, sn.2.1.1.1.2), sn.2.1.1.2), sn.2.1.2),
           { sn.2.2 with forA := some pass }))) =
      ({ sn.1 with toAlice := true },
       ((((({ sn.2.1.1.1.1 with delivered := true }, sn.2.1.1.1.2), sn.2.1.1.2), sn.2.1.2),
         { sn.2.2 with forA := some pass }))) := by
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  simp only [normIdeal, Prod.mk.injEq, post_secure.sim.State.mk.injEq, AUTHR.State.mk.injEq,
    AUTH.State.mk.injEq, QMEAS.State.mk.injEq, KEY.State.mk.injEq, true_and] at h ⊢
  norm_ideal_split
  all_goals first | rfl | decide +revert

/-! ## Fast projection helpers for `normIdeal` (avoid unfolding `normIdeal` in `simp`) -/

private theorem normIdeal_baDone_of_msF (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.measured = false) :
    (normIdeal n m k ℓ t s).1.baDone = false := by
  dsimp only [normIdeal] at h ⊢; simp [h]

private theorem normIdeal_answered_of_baF (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.baDone = false) :
    (normIdeal n m k ℓ t s).1.answered = false := by
  dsimp only [normIdeal] at h ⊢; simp [h]

private theorem normIdeal_abDone_of_anF (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.answered = false) :
    (normIdeal n m k ℓ t s).1.abDone = false := by
  dsimp only [normIdeal] at h ⊢; simp [h]

private theorem normIdeal_judged_of_abF (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.abDone = false) :
    (normIdeal n m k ℓ t s).1.judged = false := by
  dsimp only [normIdeal] at h ⊢; simp [h]

private theorem normIdeal_toAlice_of_jdF (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.judged = false) :
    (normIdeal n m k ℓ t s).1.toAlice = false := by
  dsimp only [normIdeal] at h ⊢; simp [h]

private theorem normIdeal_toBob_eq_abDone (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).1.toBob = (normIdeal n m k ℓ t s).1.abDone := rfl

private theorem normIdeal_startedA_eq (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.2.startedA =
      ((normIdeal n m k ℓ t s).1.aliceSent || (normIdeal n m k ℓ t s).2.2.newStartA) := rfl

private theorem normIdeal_startedB_of_msT (s : IdealState n m k ℓ t)
    (h : (normIdeal n m k ℓ t s).1.measured = true) :
    (normIdeal n m k ℓ t s).2.2.startedB = true := by
  dsimp only [normIdeal] at h ⊢; simp [h]

private theorem normIdeal_forA_eq (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.2.forA =
      if (normIdeal n m k ℓ t s).1.toAlice then
        some (bobFinish (ℓ := ℓ) (normIdeal n m k ℓ t s).1.y (normIdeal n m k ℓ t s).1.θ'
          (aliceMsg (normIdeal n m k ℓ t s).1.x (normIdeal n m k ℓ t s).1.θ
            (normIdeal n m k ℓ t s).1.π (normIdeal n m k ℓ t s).1.pa
            (normIdeal n m k ℓ t s).1.au (normIdeal n m k ℓ t s).1.θ')).1
      else none := rfl

private theorem normIdeal_forB_eq (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.2.forB =
      if (normIdeal n m k ℓ t s).1.abDone then
        some (bobFinish (ℓ := ℓ) (normIdeal n m k ℓ t s).1.y (normIdeal n m k ℓ t s).1.θ'
          (aliceMsg (normIdeal n m k ℓ t s).1.x (normIdeal n m k ℓ t s).1.θ
            (normIdeal n m k ℓ t s).1.π (normIdeal n m k ℓ t s).1.pa
            (normIdeal n m k ℓ t s).1.au (normIdeal n m k ℓ t s).1.θ')).1
      else none := rfl

private theorem normIdeal_ab_sent_isSome (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.1.1.2.sent.isSome = (normIdeal n m k ℓ t s).1.answered := by
  dsimp only [normIdeal]; cases (s.1.answered && s.1.aliceSent && (s.1.baDone && (s.1.measured && s.2.1.2.ready))) <;> rfl

private theorem normIdeal_ab_delivered (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.1.1.2.delivered = (normIdeal n m k ℓ t s).1.abDone := rfl

private theorem normIdeal_ba_sent_isSome (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.1.1.1.2.sent.isSome = (normIdeal n m k ℓ t s).1.measured := by
  dsimp only [normIdeal]; cases (s.1.measured && s.2.1.2.ready) <;> rfl

private theorem normIdeal_ba_delivered (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.1.1.1.2.delivered = (normIdeal n m k ℓ t s).1.baDone := rfl

private theorem normIdeal_vb_sent_isSome (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.1.1.1.1.sent.isSome = (normIdeal n m k ℓ t s).1.judged := by
  dsimp only [normIdeal]
  cases (s.1.judged && (s.1.measured && s.2.1.2.ready) &&
    (s.1.abDone && (s.1.answered && s.1.aliceSent && (s.1.baDone && (s.1.measured && s.2.1.2.ready))))) <;> rfl

private theorem normIdeal_vb_delivered (s : IdealState n m k ℓ t) :
    (normIdeal n m k ℓ t s).2.1.1.1.1.delivered = (normIdeal n m k ℓ t s).1.toAlice := rfl

/-! ## Evaluating `post_secure.sim.catchup` with an arbitrary left bystander `L : QSys` -/

private theorem whiskerL_iso_eval {L₁ L₂ Q₁ Q₂ D : QSys} {α : Type}
    (e : L₁ ≅ L₂) (p : HProg (QIface.empty (C := QSys)) Q₁ Q₂ α)
    (g : α → (L₂ ⊗ Q₂ ⟶ D)) :
    (e.hom ▷ Q₁) ≫ (p.whiskerL L₂).eval g =
      (p.whiskerL L₁).eval (fun a => (e.hom ▷ Q₂) ≫ g a) := by
  induction p with
  | pure a => rfl
  | map m k ih =>
    simp only [HProg.whiskerL, HProg.eval_map]
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, ih]
  | draw X fX nX hX k ih =>
    have := fX; have := nX; have := hX
    simp only [HProg.whiskerL, HProg.eval_draw, comp_sample_hom]
    congr 1; funext x; exact ih x g
  | meas X hX f k ih =>
    have := hX
    simp only [HProg.whiskerL, HProg.eval_meas, AC.Register.comp_case]
    refine (case_eq_of_factor (p := e.hom ▷ _) (q := 𝟙 _) ?_ fun x => ?_).symm
    · simp only [MonoidalCategory.whiskerLeft_id, tensorHom_id, Category.assoc]
      rw [← whisker_exchange_assoc, associator_inv_naturality_left]
    · simp only [HProg.eval_map, tensorHom_id, ← ih x g]
      rw [← associator_naturality_left_assoc]
  | ask j => exact j.elim

private theorem interp_eval_from_whiskerL_unit {I : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) I)
    {Q₁ Q₂ D : QSys} {α : Type} (c : HProg I Q₁ Q₂ α) (sr : R.S)
    (K : α × R.S → (Q₂ ⊗ R.Q ⟶ D)) :
    (λ_ (Q₁ ⊗ R.Q)).hom ≫ (c.interp R sr).eval K =
      (α_ (𝟙_ QSys) Q₁ R.Q).inv ≫
        ((c.whiskerL (𝟙_ QSys)).interp R sr).eval
          (fun r => (α_ (𝟙_ QSys) Q₂ R.Q).hom ≫ (λ_ (Q₂ ⊗ R.Q)).hom ≫ K r) := by
  induction c generalizing sr with
  | pure a => simp [HProg.whiskerL, HProg.interp]
  | map f k ih =>
    simp only [HProg.whiskerL, HProg.interp, HProg.eval_map]
    rw [← Category.assoc, ← leftUnitor_naturality, Category.assoc, ih,
      ← associator_inv_naturality_middle_assoc]
  | draw X fX nX hX k ih =>
    have := fX; have := nX; have := hX
    simp only [HProg.whiskerL, HProg.interp, HProg.eval_draw, comp_sample_hom]
    congr 1; funext x; exact ih x sr K
  | meas X hX f k ih =>
    have := hX
    simp only [HProg.whiskerL, HProg.interp, HProg.eval_meas, AC.Register.comp_case]
    refine case_eq_of_factor (p := (λ_ _).inv) (q := 𝟙 _) ?_ fun x => ?_
    · simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_id, tensorHom_id]
      rw [← associator_inv_naturality_middle_assoc, ← leftUnitor_naturality_assoc]
      congr 1; monoidal
    · have hih := congrArg ((α_ (𝟙_ QSys) _ R.Q).hom ≫ ·) (ih x sr K)
      simp only [Iso.hom_inv_id_assoc] at hih
      simp only [HProg.eval_map, tensorHom_id, ← hih]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1; monoidal
  | ask j q pre k ih =>
    rename_i Q₁' Q₂' Q₃' α'
    simp only [HProg.whiskerL, HProg.interp, HProg.eval_map, HProg.eval_bind]
    have he := whiskerL_iso_eval (λ_ Q₂') (R.handle j q sr)
      (fun r => (α_ Q₂' (I.qOutObj j) R.Q).inv ≫ ((k r.1).interp R r.2).eval K)
    have hpre :
        (λ_ (_ ⊗ R.Q)).hom ≫ (pre ▷ R.Q) ≫ (α_ Q₂' (I.qInObj j) R.Q).hom =
          (α_ (𝟙_ QSys) _ R.Q).inv ≫ ((((𝟙_ QSys ◁ pre) ≫ (α_ (𝟙_ QSys) Q₂' (I.qInObj j)).inv) ▷ R.Q) ≫
            (α_ (𝟙_ QSys ⊗ Q₂') (I.qInObj j) R.Q).hom) ≫ ((λ_ Q₂').hom ▷ (I.qInObj j ⊗ R.Q)) := by
      simp only [comp_whiskerRight, Category.assoc]
      have h1 : (λ_ (_ ⊗ R.Q)).hom ≫ (pre ▷ R.Q) = (𝟙_ QSys ◁ (pre ▷ R.Q)) ≫ (λ_ _).hom := by
        rw [leftUnitor_naturality]
      rw [← Category.assoc ((λ_ _).hom), h1, Category.assoc]
      have h2 : (α_ (𝟙_ QSys) _ R.Q).inv ≫ ((𝟙_ QSys ◁ pre) ▷ R.Q) =
          (𝟙_ QSys ◁ (pre ▷ R.Q)) ≫ (α_ (𝟙_ QSys) _ R.Q).inv := by
        rw [associator_inv_naturality_middle]
      rw [← Category.assoc ((α_ _ _ _).inv), h2, Category.assoc]
      congr 1; monoidal
    rw [Category.assoc, Category.assoc, reassoc_of% hpre, he]
    congr 1; congr 1; congr 1; congr 1; funext r
    have hih := ih r.1 r.2 K
    have hm :
        (λ_ Q₂').hom ▷ (I.qOutObj j ⊗ R.Q) ≫ (α_ Q₂' (I.qOutObj j) R.Q).inv =
          (α_ (𝟙_ QSys ⊗ Q₂') (I.qOutObj j) R.Q).inv ≫ ((α_ (𝟙_ QSys) Q₂' (I.qOutObj j)).hom ▷ R.Q) ≫
            (α_ (𝟙_ QSys) (Q₂' ⊗ I.qOutObj j) R.Q).hom ≫
            (λ_ ((Q₂' ⊗ I.qOutObj j) ⊗ R.Q)).hom := by
      monoidal
    rw [reassoc_of% hm, hih, Iso.hom_inv_id_assoc]

private theorem catchup_eval_L_meas_branch (L : QSys) {D : QSys} (s : IdealState n m k ℓ t)
    (K : IdealState n m k ℓ t → (L ⊗ IdealQ n ⟶ D))
    (hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true)
    (bP : Bool) (hP : (!(normIdeal n m k ℓ t s).1.aliceSent && (normIdeal n m k ℓ t s).2.2.newStartA) = bP) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ L post_secure.sim.QState (IdealBaseQ n)).inv ≫
      (((post_secure.sim.catchup n m k ℓ t sn.1).whiskerL L).interp R sn.2).eval
        (fun r => (α_ L post_secure.sim.QState (IdealBaseQ n)).hom ≫ K r) =
      (L ◁ mapIdealQ n) ≫
        AC.Register.case (X := Bits n) (L := L) (R := 𝟙_ QSys)
          (L ◁ (measBB84 sn.1.θ' ≫ (ρ_ _).inv))
          (fun y' =>
            ((ρ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ (vacuum n ≫ unmapIdealQ n))) ≫
              K (catchupState n m k ℓ t sn y')) := by
  intro sn R
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only [sn, normIdeal] at hM hP ⊢
  set ms₀ := ms && rd
  set baD₀ := baD && ms₀
  set an₀ := an && aS && baD₀
  set abD₀ := abD && an₀
  set jd₀ := jd && ms₀ && abD₀
  set toA₀ := toA && jd₀
  have hnSB : nSB = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).1).1
  have hrd : rd = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).1).2
  have hms₀ : ms₀ = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).2
  have hbaD₀ : baD₀ = false := by simp [baD₀, hms₀]
  have han₀ : an₀ = false := by simp [an₀, hbaD₀]
  have habD₀ : abD₀ = false := by simp [abD₀, han₀]
  have hjd₀ : jd₀ = false := by simp [jd₀, hms₀]
  have htoA₀ : toA₀ = false := by simp [toA₀, hjd₀]
  rw [post_secure.sim.catchup.eq_def]
  dsimp only
  rw [HProg.whiskerL, HProg.interp, HProg.eval_map, HProg.eval_bind]
  dsimp only [R, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
    KEY.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys, idealBaseRel, qMid]
  rw [KEY.handle_E_Look.eq_def]
  dsimp only
  simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
  simp only [hnSB, hrd, hms₀, hbaD₀, han₀, habD₀, hjd₀, htoA₀,
    Bool.not_false, Bool.and_false, Bool.true_and, Bool.and_true,
    Bool.false_or, Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
    catchupState]
  cases bP
  · have haS_eq : (aS || nSA) = aS := by cases aS <;> cases nSA <;> simp_all
    have hP' : (nSA && !aS) = false := by cases aS <;> cases nSA <;> simp_all
    simp only [hP', haS_eq, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_B_Measure.eq_def]
    simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, Option.isSome_some, Option.getD_some,
      ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
      HProg.eval_bind, HProg.eval_pure, HProg.eval_meas, ← Category.assoc, AC.Register.comp_case]
    dsimp only [QMEAS.QState, AUTH.QState, AUTHR.QState, KEY.QState, post_secure.sim.QState,
      IdealBaseQ, IdealQ]
    refine (case_eq_of_factor (X := Bits n)
      (p := (ρ_ L).inv ≫ (ρ_ (L ⊗ 𝟙_ QSys)).inv ≫
        ((L ⊗ 𝟙_ QSys) ◁ ((λ_ (𝟙_ QSys)).inv ≫ ((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ≫
          (((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ▷ 𝟙_ QSys))))
      (q := (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ▷ 𝟙_ QSys)) ?_ ?_).symm
    · ideal_route_L
    · intro y'
      rw [AUTHR.handle_B_Send.eq_def]
      simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
        HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure, ← Category.assoc]
      refine congrArg (· ≫ K _) ?_
      ideal_route_L_u
  · have haSF : aS = false := by cases aS <;> simp_all
    have hnSAT : nSA = true := by cases nSA <;> simp_all
    subst haSF; subst hnSAT
    simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind,
      HProg.eval_pure]
    rw [QMEAS.handle_A_Prepare.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_B_Measure.eq_def]
    simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, Option.isSome_some, Option.getD_some,
      ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
      HProg.eval_bind, HProg.eval_pure, HProg.eval_meas, ← Category.assoc, AC.Register.comp_case]
    dsimp only [QMEAS.QState, AUTH.QState, AUTHR.QState, KEY.QState, post_secure.sim.QState,
      IdealBaseQ, IdealQ]
    refine (case_eq_of_factor (X := Bits n)
      (p := (ρ_ L).inv ≫ (ρ_ (L ⊗ 𝟙_ QSys)).inv ≫
        ((L ⊗ 𝟙_ QSys) ◁ ((λ_ (𝟙_ QSys)).inv ≫ ((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ≫
          (((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ▷ 𝟙_ QSys))))
      (q := (λ_ (𝟙_ QSys)).inv ≫ (vacuum n ▷ 𝟙_ QSys)) ?_ ?_).symm
    · ideal_route_L
    · intro y'
      rw [AUTHR.handle_B_Send.eq_def]
      simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
        HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure, ← Category.assoc]
      refine congrArg (· ≫ K _) ?_
      ideal_route_L_u

private theorem catchup_eval_L_nomeas_B (L : QSys) {D : QSys} (s : IdealState n m k ℓ t)
    (K : IdealState n m k ℓ t → (L ⊗ IdealQ n ⟶ D))
    (hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = false)
    (hB : ((normIdeal n m k ℓ t s).2.2.newStartB && !(normIdeal n m k ℓ t s).1.measured) = true) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ L post_secure.sim.QState (IdealBaseQ n)).inv ≫
      (((post_secure.sim.catchup n m k ℓ t sn.1).whiskerL L).interp R sn.2).eval
        (fun r => (α_ L post_secure.sim.QState (IdealBaseQ n)).hom ≫ K r) =
      K (catchupState n m k ℓ t sn sn.1.y) := by
  intro sn R
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only [sn, normIdeal] at hMF hB ⊢
  set ms₀ := ms && rd
  set baD₀ := baD && ms₀
  set an₀ := an && aS && baD₀
  set abD₀ := abD && an₀
  set jd₀ := jd && ms₀ && abD₀
  set toA₀ := toA && jd₀
  have hnSB : nSB = true := (Bool.and_eq_true _ _ |>.mp hB).1
  have hms₀ : ms₀ = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hB).2
  have hrd : rd = false := by
    cases rd with | false => rfl | true => exfalso; simp [hnSB, hms₀] at hMF
  have hbaD₀ : baD₀ = false := by simp [baD₀, hms₀]
  have han₀ : an₀ = false := by simp [an₀, hbaD₀]
  have habD₀ : abD₀ = false := by simp [abD₀, han₀]
  have hjd₀ : jd₀ = false := by simp [jd₀, hms₀]
  have htoA₀ : toA₀ = false := by simp [toA₀, hjd₀]
  rw [post_secure.sim.catchup.eq_def]
  dsimp only
  rw [HProg.whiskerL, HProg.interp, HProg.eval_map, HProg.eval_bind]
  dsimp only [R, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
    KEY.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys, idealBaseRel, qMid]
  rw [KEY.handle_E_Look.eq_def]
  dsimp only
  simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
  simp only [hnSB, hrd, hms₀, hbaD₀, han₀, habD₀, hjd₀, htoA₀,
    Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.true_and,
    Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, catchupState]
  by_cases hP : (nSA && !aS) = true
  · have haSF : aS = false := by cases aS <;> simp_all
    have hnSAT : nSA = true := by cases nSA <;> simp_all
    subst haSF; subst hnSAT
    simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind,
      HProg.eval_pure]
    rw [QMEAS.handle_A_Prepare.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_B_Measure.eq_def]
    simp only [Option.isSome_none, Bool.not_false, Bool.true_or, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
      HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L
  · have hPF : (nSA && !aS) = false := Bool.eq_false_iff.mpr hP
    have haS_eq : (aS || nSA) = aS := by cases aS <;> cases nSA <;> simp_all
    simp only [hPF, haS_eq, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_B_Measure.eq_def]
    simp only [Option.isSome_none, Bool.not_false, Bool.true_or, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
      HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L

private theorem catchup_eval_L_nomeas_G3 (L : QSys) {D : QSys} (s : IdealState n m k ℓ t)
    (K : IdealState n m k ℓ t → (L ⊗ IdealQ n ⟶ D))
    (hBF : ((normIdeal n m k ℓ t s).2.2.newStartB && !(normIdeal n m k ℓ t s).1.measured) = false)
    (hG3 : ((normIdeal n m k ℓ t s).2.2.newGetA && (normIdeal n m k ℓ t s).1.baDone &&
      !(normIdeal n m k ℓ t s).1.answered) = true) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ L post_secure.sim.QState (IdealBaseQ n)).inv ≫
      (((post_secure.sim.catchup n m k ℓ t sn.1).whiskerL L).interp R sn.2).eval
        (fun r => (α_ L post_secure.sim.QState (IdealBaseQ n)).hom ≫ K r) =
      K (catchupState n m k ℓ t sn sn.1.y) := by
  intro sn R
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only [sn, normIdeal] at hBF hG3 ⊢
  set ms₀ := ms && rd
  set baD₀ := baD && ms₀
  set an₀ := an && aS && baD₀
  set abD₀ := abD && an₀
  set jd₀ := jd && ms₀ && abD₀
  set toA₀ := toA && jd₀
  set nGA₀ := nGA && (aS || nSA)
  have hMF : (nSB && rd && !ms₀) = false := by cases nSB <;> cases ms <;> cases rd <;> simp_all [ms₀]
  have han₀ : an₀ = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hG3).2
  have habD₀ : abD₀ = false := by simp [abD₀, han₀]
  have hjd₀ : jd₀ = false := by simp [jd₀, habD₀]
  have htoA₀ : toA₀ = false := by simp [toA₀, hjd₀]
  have hG3a : (nGA₀ && baD₀) = true := (Bool.and_eq_true _ _ |>.mp hG3).1
  have hnGA₀ : nGA₀ = true := (Bool.and_eq_true _ _ |>.mp hG3a).1
  have hbaD₀ : baD₀ = true := (Bool.and_eq_true _ _ |>.mp hG3a).2
  rw [post_secure.sim.catchup.eq_def]
  dsimp only
  rw [HProg.whiskerL, HProg.interp, HProg.eval_map, HProg.eval_bind]
  dsimp only [R, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
    KEY.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys, idealBaseRel, qMid]
  rw [KEY.handle_E_Look.eq_def]
  dsimp only
  simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
  simp only [hBF, hMF, hnGA₀, hbaD₀, han₀, habD₀, hjd₀, htoA₀, Bool.not_false, Bool.and_false,
    Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte, catchupState]
  by_cases hP : (nSA && !aS) = true
  · have haSF : aS = false := by cases aS <;> simp_all
    have hnSAT : nSA = true := by cases nSA <;> simp_all
    subst haSF; subst hnSAT
    simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind,
      HProg.eval_pure]
    rw [QMEAS.handle_A_Prepare.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [AUTH.handle_A_Send.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L
  · have hPF : (nSA && !aS) = false := Bool.eq_false_iff.mpr hP
    have haS_eq : (aS || nSA) = aS := by cases aS <;> cases nSA <;> simp_all
    simp only [hPF, haS_eq, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [AUTH.handle_A_Send.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L

private theorem catchup_eval_L_nomeas_G4 (L : QSys) {D : QSys} (s : IdealState n m k ℓ t)
    (K : IdealState n m k ℓ t → (L ⊗ IdealQ n ⟶ D))
    (hBF : ((normIdeal n m k ℓ t s).2.2.newStartB && !(normIdeal n m k ℓ t s).1.measured) = false)
    (hG3F : ((normIdeal n m k ℓ t s).2.2.newGetA && (normIdeal n m k ℓ t s).1.baDone &&
      !(normIdeal n m k ℓ t s).1.answered) = false)
    (hG4 : ((normIdeal n m k ℓ t s).2.2.newGetB && (normIdeal n m k ℓ t s).1.abDone &&
      !(normIdeal n m k ℓ t s).1.judged) = true) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ L post_secure.sim.QState (IdealBaseQ n)).inv ≫
      (((post_secure.sim.catchup n m k ℓ t sn.1).whiskerL L).interp R sn.2).eval
        (fun r => (α_ L post_secure.sim.QState (IdealBaseQ n)).hom ≫ K r) =
      K (catchupState n m k ℓ t sn sn.1.y) := by
  intro sn R
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only [sn, normIdeal] at hBF hG3F hG4 ⊢
  set ms₀ := ms && rd
  set baD₀ := baD && ms₀
  set an₀ := an && aS && baD₀
  set abD₀ := abD && an₀
  set jd₀ := jd && ms₀ && abD₀
  set toA₀ := toA && jd₀
  set nGA₀ := nGA && (aS || nSA)
  set nGB₀ := nGB && (ms₀ || nSB || stB)
  have hMF : (nSB && rd && !ms₀) = false := by cases nSB <;> cases ms <;> cases rd <;> simp_all [ms₀]
  have hanEq : (an₀ || (nGA₀ && baD₀)) = an₀ := by cases h : an₀ <;> simp_all
  have hjd₀ : jd₀ = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hG4).2
  have hG4a : (nGB₀ && abD₀) = true := (Bool.and_eq_true _ _ |>.mp hG4).1
  have hnGB₀ : nGB₀ = true := (Bool.and_eq_true _ _ |>.mp hG4a).1
  have habD₀ : abD₀ = true := (Bool.and_eq_true _ _ |>.mp hG4a).2
  have hG3F' : (nGA₀ && (baD₀ && !an₀)) = false := by rw [← Bool.and_assoc]; exact hG3F
  rw [post_secure.sim.catchup.eq_def]
  dsimp only
  rw [HProg.whiskerL, HProg.interp, HProg.eval_map, HProg.eval_bind]
  dsimp only [R, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
    KEY.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys, idealBaseRel, qMid]
  rw [KEY.handle_E_Look.eq_def]
  dsimp only
  simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
  simp only [hBF, hMF, hG3F, hG3F', hanEq, hnGB₀, habD₀, hjd₀, Bool.not_false, Bool.true_and,
    Bool.and_true, Bool.false_or, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
    catchupState]
  by_cases hP : (nSA && !aS) = true
  · have haSF : aS = false := by cases aS <;> simp_all
    have hnSAT : nSA = true := by cases nSA <;> simp_all
    subst haSF; subst hnSAT
    simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind,
      HProg.eval_pure]
    rw [QMEAS.handle_A_Prepare.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [AUTHR.handle_B_Send.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L
  · have hPF : (nSA && !aS) = false := Bool.eq_false_iff.mpr hP
    have haS_eq : (aS || nSA) = aS := by cases aS <;> cases nSA <;> simp_all
    simp only [hPF, haS_eq, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [AUTHR.handle_B_Send.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L

private theorem catchup_eval_L_nomeas_noop (L : QSys) {D : QSys} (s : IdealState n m k ℓ t)
    (K : IdealState n m k ℓ t → (L ⊗ IdealQ n ⟶ D))
    (hBF : ((normIdeal n m k ℓ t s).2.2.newStartB && !(normIdeal n m k ℓ t s).1.measured) = false)
    (hG3F : ((normIdeal n m k ℓ t s).2.2.newGetA && (normIdeal n m k ℓ t s).1.baDone &&
      !(normIdeal n m k ℓ t s).1.answered) = false)
    (hG4F : ((normIdeal n m k ℓ t s).2.2.newGetB && (normIdeal n m k ℓ t s).1.abDone &&
      !(normIdeal n m k ℓ t s).1.judged) = false) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ L post_secure.sim.QState (IdealBaseQ n)).inv ≫
      (((post_secure.sim.catchup n m k ℓ t sn.1).whiskerL L).interp R sn.2).eval
        (fun r => (α_ L post_secure.sim.QState (IdealBaseQ n)).hom ≫ K r) =
      K (catchupState n m k ℓ t sn sn.1.y) := by
  intro sn R
  rcases s with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD, an, abD, jd, toA, toB⟩,
    ⟨⟨⟨⟨vbS, vbD⟩, ⟨baS, baD'⟩⟩, ⟨abS, abD'⟩⟩, ⟨qmP, tk, rd, qmM⟩⟩,
    ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only [sn, normIdeal] at hBF hG3F hG4F ⊢
  set ms₀ := ms && rd
  set baD₀ := baD && ms₀
  set an₀ := an && aS && baD₀
  set abD₀ := abD && an₀
  set jd₀ := jd && ms₀ && abD₀
  set nGA₀ := nGA && (aS || nSA)
  set nGB₀ := nGB && (ms₀ || nSB || stB)
  have hMF : (nSB && rd && !ms₀) = false := by cases nSB <;> cases ms <;> cases rd <;> simp_all [ms₀]
  have hanEq : (an₀ || (nGA₀ && baD₀)) = an₀ := by cases h : an₀ <;> simp_all
  have hjdEq : (jd₀ || (nGB₀ && abD₀)) = jd₀ := by cases h : jd₀ <;> simp_all
  have hG3F' : (nGA₀ && (baD₀ && !an₀)) = false := by rw [← Bool.and_assoc]; exact hG3F
  have hG4F' : (nGB₀ && (abD₀ && !jd₀)) = false := by rw [← Bool.and_assoc]; exact hG4F
  rw [post_secure.sim.catchup.eq_def]
  dsimp only
  rw [HProg.whiskerL, HProg.interp, HProg.eval_map, HProg.eval_bind]
  dsimp only [R, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
    KEY.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys, idealBaseRel, qMid]
  rw [KEY.handle_E_Look.eq_def]
  dsimp only
  simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
  simp only [hBF, hMF, hG3F, hG3F', hanEq, hG4F, hG4F', hjdEq, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, catchupState]
  by_cases hP : (nSA && !aS) = true
  · have haSF : aS = false := by cases aS <;> simp_all
    have hnSAT : nSA = true := by cases nSA <;> simp_all
    subst haSF; subst hnSAT
    simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind,
      HProg.eval_pure]
    rw [QMEAS.handle_A_Prepare.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L
  · have hPF : (nSA && !aS) = false := Bool.eq_false_iff.mpr hP
    have haS_eq : (aS || nSA) = aS := by cases aS <;> cases nSA <;> simp_all
    simp only [hPF, haS_eq, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
      HProg.whiskerR, HProg.eval_map, HProg.eval_pure, ← Category.assoc]
    refine comp_of_eq_id ?_; ideal_route_L

/-- Exact evaluation of `(post_secure.sim.catchup sn.1).whiskerL L` interpreted on `idealBase.relabel .inr`
from any normalized state `sn = normIdeal s`, working simultaneously for `L = 𝟙_ QSys` and `L = Qubits n`! -/
private theorem catchup_eval_L (L : QSys) {D : QSys} (s : IdealState n m k ℓ t)
    (K : IdealState n m k ℓ t → (L ⊗ IdealQ n ⟶ D)) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ L post_secure.sim.QState (IdealBaseQ n)).inv ≫
      (((post_secure.sim.catchup n m k ℓ t sn.1).whiskerL L).interp R sn.2).eval
        (fun r => (α_ L post_secure.sim.QState (IdealBaseQ n)).hom ≫ K r) =
      if sn.2.2.newStartB && sn.2.1.2.ready && !sn.1.measured then
        (L ◁ mapIdealQ n) ≫
          AC.Register.case (X := Bits n) (L := L) (R := 𝟙_ QSys)
            (L ◁ (measBB84 sn.1.θ' ≫ (ρ_ _).inv))
            (fun y' =>
              ((ρ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ (vacuum n ≫ unmapIdealQ n))) ≫
                K (catchupState n m k ℓ t sn y'))
      else
        K (catchupState n m k ℓ t sn sn.1.y) := by
  intro sn R
  by_cases hM : (sn.2.2.newStartB && sn.2.1.2.ready && !sn.1.measured) = true
  · simp only [hM, ↓reduceIte]
    exact catchup_eval_L_meas_branch n m k ℓ t L s K hM _ rfl
  · have hMF := Bool.eq_false_iff.mpr hM
    simp only [hMF, Bool.false_eq_true, ↓reduceIte]
    by_cases hB : (sn.2.2.newStartB && !sn.1.measured) = true
    · exact catchup_eval_L_nomeas_B n m k ℓ t L s K hMF hB
    · have hBF := Bool.eq_false_iff.mpr hB
      by_cases hG3 : (sn.2.2.newGetA && sn.1.baDone && !sn.1.answered) = true
      · exact catchup_eval_L_nomeas_G3 n m k ℓ t L s K hBF hG3
      · have hG3F := Bool.eq_false_iff.mpr hG3
        by_cases hG4 : (sn.2.2.newGetB && sn.1.abDone && !sn.1.judged) = true
        · exact catchup_eval_L_nomeas_G4 n m k ℓ t L s K hBF hG3F hG4
        · exact catchup_eval_L_nomeas_noop n m k ℓ t L s K hBF hG3F (Bool.eq_false_iff.mpr hG4)

/-- Helper: apply `catchup_eval_L` to any unit-input E-port handler of `post_secure.sim`
(`HProg.map (λ_ (𝟙_ QSys)).hom ((catchup sn.1).bind rest)`). -/
private theorem besideR_catchup_eval_unit {Qout D : QSys} {A : Type}
    (s : IdealState n m k ℓ t) (st : post_secure.sim.State n m k ℓ t)
    (hst : st = (normIdeal n m k ℓ t s).1)
    (rest : post_secure.sim.State n m k ℓ t →
      HProg ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))
        (𝟙_ QSys) (Qout ⊗ post_secure.sim.QState) (A × post_secure.sim.State n m k ℓ t))
    (G : (A × post_secure.sim.State n m k ℓ t) × IdealBaseState n m k ℓ t →
      (Qout ⊗ (post_secure.sim.QState ⊗ (idealBase n m k ℓ t).Q) ⟶ D)) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ (𝟙_ QSys) post_secure.sim.QState (idealBase n m k ℓ t).Q).inv ≫
      ((HProg.map (λ_ (𝟙_ QSys)).hom ((post_secure.sim.catchup n m k ℓ t st).bind rest)).interp R sn.2).eval
        (fun r => (α_ Qout post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r) =
      if sn.2.2.newStartB && sn.2.1.2.ready && !sn.1.measured then
        (𝟙_ QSys ◁ mapIdealQ n) ≫
          AC.Register.case (X := Bits n) (L := 𝟙_ QSys) (R := 𝟙_ QSys)
            (𝟙_ QSys ◁ (measBB84 sn.1.θ' ≫ (ρ_ _).inv))
            (fun y' =>
              ((ρ_ (𝟙_ QSys)).hom ≫ (ρ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ (vacuum n ≫ unmapIdealQ n))) ≫
                (λ_ (IdealQ n)).hom ≫
                ((rest (catchupState n m k ℓ t sn y').1).interp R (catchupState n m k ℓ t sn y').2).eval
                  (fun r => (α_ Qout post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r))
      else
        (λ_ (IdealQ n)).hom ≫
          ((rest (catchupState n m k ℓ t sn sn.1.y).1).interp R (catchupState n m k ℓ t sn sn.1.y).2).eval
            (fun r => (α_ Qout post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r) := by
  subst hst
  intro sn R
  simp only [HProg.interp, HProg.eval_map]
  rw [← Category.assoc]
  have htri : (α_ (𝟙_ QSys) post_secure.sim.QState (idealBase n m k ℓ t).Q).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ (idealBase n m k ℓ t).Q) = (λ_ (IdealQ n)).hom := by
    dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys, post_secure.sim.QState,
      idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
      QMEAS.hsys, AUTH.hsys, AUTHR.hsys, KEY.hsys,
      QMEAS.QState, AUTH.QState, AUTHR.QState, KEY.QState]
    monoidal
  rw [htri, interp_bind, HProg.eval_bind]
  rw [interp_eval_from_whiskerL_unit R (post_secure.sim.catchup n m k ℓ t sn.1) sn.2]
  exact catchup_eval_L n m k ℓ t (𝟙_ QSys) s
    (fun r => (λ_ (IdealQ n)).hom ≫
      ((rest r.1).interp R r.2).eval (fun r' =>
        (α_ Qout post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r'))

/-- Helper: apply `catchup_eval_L` to the `Qubits n`-input `qm.Put` handler of `post_secure.sim`. -/
private theorem besideR_catchup_eval_put {D : QSys}
    (s : IdealState n m k ℓ t) (st : post_secure.sim.State n m k ℓ t)
    (hst : st = (normIdeal n m k ℓ t s).1)
    (rest : post_secure.sim.State n m k ℓ t →
      HProg ((KEY.E ℓ).sum ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)))
        (Qubits n ⊗ post_secure.sim.QState) (𝟙_ QSys ⊗ post_secure.sim.QState)
        (Unit × post_secure.sim.State n m k ℓ t))
    (G : (Unit × post_secure.sim.State n m k ℓ t) × IdealBaseState n m k ℓ t →
      (𝟙_ QSys ⊗ (post_secure.sim.QState ⊗ (idealBase n m k ℓ t).Q) ⟶ D)) :
    let sn := normIdeal n m k ℓ t s
    let R := (idealBase n m k ℓ t).relabel ⟨Sum.inr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    (α_ (Qubits n) post_secure.sim.QState (idealBase n m k ℓ t).Q).inv ≫
      ((HProg.map (ρ_ (Qubits n)).hom
        (HProg.map (ρ_ (Qubits n)).inv
          ((HProg.whiskerL (Qubits n) (post_secure.sim.catchup n m k ℓ t st)).bind rest))).interp R sn.2).eval
        (fun r => (α_ (𝟙_ QSys) post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r) =
      if sn.2.2.newStartB && sn.2.1.2.ready && !sn.1.measured then
        (Qubits n ◁ mapIdealQ n) ≫
          AC.Register.case (X := Bits n) (L := Qubits n) (R := 𝟙_ QSys)
            (Qubits n ◁ (measBB84 sn.1.θ' ≫ (ρ_ _).inv))
            (fun y' =>
              ((ρ_ (Qubits n)).hom ≫ (ρ_ (Qubits n)).inv ≫ (Qubits n ◁ (vacuum n ≫ unmapIdealQ n))) ≫
                (α_ (Qubits n) post_secure.sim.QState (idealBase n m k ℓ t).Q).inv ≫
                ((rest (catchupState n m k ℓ t sn y').1).interp R (catchupState n m k ℓ t sn y').2).eval
                  (fun r => (α_ (𝟙_ QSys) post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r))
      else
        (α_ (Qubits n) post_secure.sim.QState (idealBase n m k ℓ t).Q).inv ≫
          ((rest (catchupState n m k ℓ t sn sn.1.y).1).interp R (catchupState n m k ℓ t sn sn.1.y).2).eval
            (fun r => (α_ (𝟙_ QSys) post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r) := by
  subst hst
  intro sn R
  simp only [HProg.interp, HProg.eval_map]
  rw [← Category.assoc ((ρ_ (Qubits n)).hom ▷ _), ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp]
  rw [interp_bind, HProg.eval_bind]
  have hc := catchup_eval_L n m k ℓ t (Qubits n) s
    (fun r => (α_ (Qubits n) post_secure.sim.QState (idealBase n m k ℓ t).Q).inv ≫
      ((rest r.1).interp R r.2).eval (fun r' =>
        (α_ (𝟙_ QSys) post_secure.sim.QState (idealBase n m k ℓ t).Q).hom ≫ G r'))
  simpa only [Iso.hom_inv_id_assoc] using hc

/-! ## `normIdeal` step preservation (split per face so each proof stays tiny) -/

private theorem idealSim_stepN_H (h : (KEY.H ℓ).Port) (q : (PostI n m k ℓ t).Q (.inl h))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA (.inl h)
    ((idealSys n m k ℓ t).handle (.inl h) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl h)) ⊗ₘ writeP (normIdeal n m k ℓ t r.2) (IdealQ n)) =
    ((idealSys n m k ℓ t).handle (.inl h) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl h)) ⊗ₘ writeP r.2 (IdealQ n)) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA (.inl h)
  have hIdem : normIdeal n m k ℓ t (normIdeal n m k ℓ t s) = normIdeal n m k ℓ t s :=
    normIdeal_idem n m k ℓ t s
  rcases h with a | b
  · cases a
    · dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
        HSystem.par, KEY.hsys, idealBaseRel, qMid]
      rw [KEY.handle_A_Start.eq_def]
      simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
      have h := normIdeal_startA n m k ℓ t s; dsimp only at h; simp only [h]
    · dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
        HSystem.par, KEY.hsys, idealBaseRel, qMid]
      have hget := normIdeal_getA n m k ℓ t s
      generalize normIdeal n m k ℓ t s = sn' at hIdem hget ⊢
      rcases sn' with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      dsimp only at hIdem hget ⊢
      rw [KEY.handle_A_Get.eq_def]
      dsimp only
      cases stA
      · simp only [Bool.not_false, ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
        simp only [hIdem]
      · specialize hget rfl
        cases fA with
        | none =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
            HProg.eval_map, HProg.eval_pure]
          simp only [hget]
        | some v =>
          cases v <;>
            (simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
              HProg.eval_map, HProg.eval_pure]; simp only [hget])
  · cases b
    · dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
        HSystem.par, KEY.hsys, idealBaseRel, qMid]
      rw [KEY.handle_B_Start.eq_def]
      simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
      have h := normIdeal_startB n m k ℓ t s; dsimp only at h; simp only [h]
    · dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
        HSystem.par, KEY.hsys, idealBaseRel, qMid]
      have hget := normIdeal_getB n m k ℓ t s
      generalize normIdeal n m k ℓ t s = sn' at hIdem hget ⊢
      rcases sn' with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      dsimp only at hIdem hget ⊢
      rw [KEY.handle_B_Get.eq_def]
      dsimp only
      cases stB
      · simp only [Bool.not_false, ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure]
        simp only [hIdem]
      · specialize hget rfl
        cases fB with
        | none =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
            HProg.eval_map, HProg.eval_pure]
          simp only [hget]
        | some v =>
          cases v <;>
            (simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
              HProg.eval_map, HProg.eval_pure]; simp only [hget])

private theorem idealSim_stepN_qm (e : (QMEAS.E n).Port) (q : (PostI n m k ℓ t).Q (.inr (.inl e)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA (.inr (.inl e))
    ((idealSys n m k ℓ t).handle (.inr (.inl e)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl e))) ⊗ₘ writeP (normIdeal n m k ℓ t r.2) (IdealQ n)) =
    ((idealSys n m k ℓ t).handle (.inr (.inl e)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl e))) ⊗ₘ writeP r.2 (IdealQ n)) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA (.inr (.inl e))
  cases e
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Take.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    split_ifs
    · refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) y' = sc at hcs ⊢
      have ht := normIdeal_taken n m k ℓ t sc; rw [hcs] at ht
      rcases sc with ⟨sim, ⟨⟨⟨vb, ba⟩, ab⟩, ⟨p, tk, rd, ms⟩⟩, key⟩
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        QMEAS.hsys, idealBaseRel, qMid] at hcs ht ⊢
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_E_Take.eq_def]
      cases tk <;> cases p <;>
        simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
          HProg.eval_pure, ht, hcs]
    · have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) (normIdeal n m k ℓ t s).1.y = sc at hcs ⊢
      have ht := normIdeal_taken n m k ℓ t sc; rw [hcs] at ht
      rcases sc with ⟨sim, ⟨⟨⟨vb, ba⟩, ab⟩, ⟨p, tk, rd, ms⟩⟩, key⟩
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        QMEAS.hsys, idealBaseRel, qMid] at hcs ht ⊢
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_E_Take.eq_def]
      cases tk <;> cases p <;>
        simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
          HProg.eval_pure, ht, hcs]
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Put.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_put n m k ℓ t s _ rfl, besideR_catchup_eval_put n m k ℓ t s _ rfl]
    split_ifs
    · refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) y' = sc at hcs ⊢
      have hr := normIdeal_ready n m k ℓ t sc; rw [hcs] at hr
      rcases sc with ⟨sim, ⟨⟨⟨vb, ba⟩, ab⟩, ⟨p, tk, rd, ms⟩⟩, key⟩
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        QMEAS.hsys, idealBaseRel, qMid] at hcs hr ⊢
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_E_Put.eq_def]
      cases rd <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
          HProg.eval_pure, hr, hcs]
    · have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) (normIdeal n m k ℓ t s).1.y = sc at hcs ⊢
      have hr := normIdeal_ready n m k ℓ t sc; rw [hcs] at hr
      rcases sc with ⟨sim, ⟨⟨⟨vb, ba⟩, ab⟩, ⟨p, tk, rd, ms⟩⟩, key⟩
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        QMEAS.hsys, idealBaseRel, qMid] at hcs hr ⊢
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_E_Put.eq_def]
      cases rd <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
          HProg.eval_pure, hr, hcs]
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Pass.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    split_ifs
    · refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) y' = sc at hcs ⊢
      have htr := normIdeal_taken_ready n m k ℓ t sc; rw [hcs] at htr
      rcases sc with ⟨sim, ⟨⟨⟨vb, ba⟩, ab⟩, ⟨p, tk, rd, ms⟩⟩, key⟩
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        QMEAS.hsys, idealBaseRel, qMid] at hcs htr ⊢
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_E_Pass.eq_def]
      cases tk <;> cases rd <;> cases p <;>
        simp only [Option.isNone_none, Option.isNone_some, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
          HProg.eval_pure, htr, hcs]
    · have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) (normIdeal n m k ℓ t s).1.y = sc at hcs ⊢
      have htr := normIdeal_taken_ready n m k ℓ t sc; rw [hcs] at htr
      rcases sc with ⟨sim, ⟨⟨⟨vb, ba⟩, ab⟩, ⟨p, tk, rd, ms⟩⟩, key⟩
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        QMEAS.hsys, idealBaseRel, qMid] at hcs htr ⊢
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_E_Pass.eq_def]
      cases tk <;> cases rd <;> cases p <;>
        simp only [Option.isNone_none, Option.isNone_some, Bool.not_false, Bool.not_true,
          Bool.and_false, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
          HProg.eval_pure, htr, hcs]

private theorem idealSim_stepN_ab (e : (AUTH.E (AliceMsg n m k ℓ t)).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inl e)))) (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inl e)))
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inl e))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inl e)))) ⊗ₘ writeP (normIdeal n m k ℓ t r.2) (IdealQ n)) =
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inl e))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inl e)))) ⊗ₘ writeP r.2 (IdealQ n)) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA (.inr (.inr (.inl e)))
  cases e
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part__part_ab_E_Read.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    split_ifs
    · refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, hcs]
    · have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, hcs]
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part__part_ab_E_Deliver.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) y' = sc at hcs ⊢
      have hsent : sc.2.1.1.2.sent.isSome = sc.1.answered := by
        have := normIdeal_ab_sent_isSome n m k ℓ t sc; rwa [hcs] at this
      have hdel : sc.2.1.1.2.delivered = sc.1.abDone := by
        have := normIdeal_ab_delivered n m k ℓ t sc; rwa [hcs] at this
      have htbEq : sc.1.toBob = sc.1.abDone := by
        have := normIdeal_toBob_eq_abDone n m k ℓ t sc; rwa [hcs] at this
      have hfBEq := normIdeal_forB_eq n m k ℓ t sc; rw [hcs] at hfBEq
      have hdelN := normIdeal_abDeliver n m k ℓ t sc; rw [hcs] at hdelN
      have habOfAn := normIdeal_abDone_of_anF n m k ℓ t sc; rw [hcs] at habOfAn
      rcases sc with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD', an, abD', jd, toA, toB⟩,
        ⟨⟨⟨vb, ba⟩, ⟨abS, abD⟩⟩, qm⟩, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      dsimp only at hcs hsent hdel htbEq hfBEq hdelN habOfAn ⊢
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, KEY.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Deliver.eq_def]
      dsimp only
      cases an
      · have habF : abD' = false := habOfAn rfl
        have hdelF : abD = false := hdel.trans habF
        subst habF; subst hdelF
        simp only [hsent, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hcs]
      · cases toB
        · have habF : abD' = false := htbEq.symm
          have hfB : fB = none := by rw [hfBEq, habF]; rfl
          subst habF; subst hfB
          simp only [hsent, Bool.not_false, Bool.and_true, ↓reduceIte, HProg.interp,
            HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
          rw [KEY.handle_E_ToBob.eq_def]
          dsimp only
          simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
            HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hdelN rfl]
        · have habT : abD' = true := htbEq.symm
          have hdelT : abD = true := hdel.trans habT
          subst habT; subst hdelT
          simp only [hsent, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
            HProg.eval_pure, hcs]
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
          !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) (normIdeal n m k ℓ t s).1.y = sc at hcs ⊢
      have hsent : sc.2.1.1.2.sent.isSome = sc.1.answered := by
        have := normIdeal_ab_sent_isSome n m k ℓ t sc; rwa [hcs] at this
      have hdel : sc.2.1.1.2.delivered = sc.1.abDone := by
        have := normIdeal_ab_delivered n m k ℓ t sc; rwa [hcs] at this
      have htbEq : sc.1.toBob = sc.1.abDone := by
        have := normIdeal_toBob_eq_abDone n m k ℓ t sc; rwa [hcs] at this
      have hfBEq := normIdeal_forB_eq n m k ℓ t sc; rw [hcs] at hfBEq
      have hdelN := normIdeal_abDeliver n m k ℓ t sc; rw [hcs] at hdelN
      have habOfAn := normIdeal_abDone_of_anF n m k ℓ t sc; rw [hcs] at habOfAn
      rcases sc with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD', an, abD', jd, toA, toB⟩,
        ⟨⟨⟨vb, ba⟩, ⟨abS, abD⟩⟩, qm⟩, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      dsimp only at hcs hsent hdel htbEq hfBEq hdelN habOfAn ⊢
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, KEY.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Deliver.eq_def]
      dsimp only
      cases an
      · have habF : abD' = false := habOfAn rfl
        have hdelF : abD = false := hdel.trans habF
        subst habF; subst hdelF
        simp only [hsent, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hcs]
      · cases toB
        · have habF : abD' = false := htbEq.symm
          have hfB : fB = none := by rw [hfBEq, habF]; rfl
          subst habF; subst hfB
          simp only [hsent, Bool.not_false, Bool.and_true, ↓reduceIte, HProg.interp,
            HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
          rw [KEY.handle_E_ToBob.eq_def]
          dsimp only
          simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
            HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hdelN rfl]
        · have habT : abD' = true := htbEq.symm
          have hdelT : abD = true := hdel.trans habT
          subst habT; subst hdelT
          simp only [hsent, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
            HProg.eval_pure, hcs]

private theorem idealSim_stepN_ba (e : (AUTHR.E (BobMsg n)).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inr (.inl e))))) (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inl e))))
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inr (.inl e)))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inl e))))) ⊗ₘ writeP (normIdeal n m k ℓ t r.2) (IdealQ n)) =
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inr (.inl e)))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inl e))))) ⊗ₘ writeP r.2 (IdealQ n)) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inl e))))
  cases e
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part__part__part_ba_E_Read.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    split_ifs
    · refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, hcs]
    · have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, hcs]
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part__part__part_ba_E_Deliver.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) y' = sc at hcs ⊢
      have hsent : sc.2.1.1.1.2.sent.isSome = sc.1.measured := by
        have := normIdeal_ba_sent_isSome n m k ℓ t sc; rwa [hcs] at this
      have hdel : sc.2.1.1.1.2.delivered = sc.1.baDone := by
        have := normIdeal_ba_delivered n m k ℓ t sc; rwa [hcs] at this
      have hdelN := normIdeal_baDeliver n m k ℓ t sc; rw [hcs] at hdelN
      have hbaOfMs := normIdeal_baDone_of_msF n m k ℓ t sc; rw [hcs] at hbaOfMs
      rcases sc with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD', an, abD', jd, toA, toB⟩,
        ⟨⟨⟨vb, ⟨baS, baD⟩⟩, ab⟩, qm⟩, key⟩
      dsimp only at hcs hsent hdel hdelN hbaOfMs ⊢
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      dsimp only
      cases ms
      · have hbaF : baD' = false := hbaOfMs rfl
        have hdelF : baD = false := hdel.trans hbaF
        subst hbaF; subst hdelF
        simp only [hsent, Bool.false_eq_true, ↓reduceIte, HProg.interp,
          HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hcs]
      · simp only [hsent, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
          HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hdelN rfl]
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
          !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) (normIdeal n m k ℓ t s).1.y = sc at hcs ⊢
      have hsent : sc.2.1.1.1.2.sent.isSome = sc.1.measured := by
        have := normIdeal_ba_sent_isSome n m k ℓ t sc; rwa [hcs] at this
      have hdel : sc.2.1.1.1.2.delivered = sc.1.baDone := by
        have := normIdeal_ba_delivered n m k ℓ t sc; rwa [hcs] at this
      have hdelN := normIdeal_baDeliver n m k ℓ t sc; rw [hcs] at hdelN
      have hbaOfMs := normIdeal_baDone_of_msF n m k ℓ t sc; rw [hcs] at hbaOfMs
      rcases sc with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD', an, abD', jd, toA, toB⟩,
        ⟨⟨⟨vb, ⟨baS, baD⟩⟩, ab⟩, qm⟩, key⟩
      dsimp only at hcs hsent hdel hdelN hbaOfMs ⊢
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      dsimp only
      cases ms
      · have hbaF : baD' = false := hbaOfMs rfl
        have hdelF : baD = false := hdel.trans hbaF
        subst hbaF; subst hdelF
        simp only [hsent, Bool.false_eq_true, ↓reduceIte, HProg.interp,
          HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hcs]
      · simp only [hsent, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
          HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hdelN rfl]

private theorem idealSim_stepN_vb (e : (AUTHR.E Bool).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inr (.inr e))))) (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inr e))))
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inr (.inr e)))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inr e))))) ⊗ₘ writeP (normIdeal n m k ℓ t r.2) (IdealQ n)) =
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inr (.inr e)))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inr e))))) ⊗ₘ writeP r.2 (IdealQ n)) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inr e))))
  cases e
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part__part__part_vb_E_Read.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    split_ifs
    · refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, hcs]
    · have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, hcs]
  · dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part__part__part_vb_E_Deliver.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl, besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      have hcs := normIdeal_catchup n m k ℓ t s y'
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) y' = sc at hcs ⊢
      have hsent : sc.2.1.1.1.1.sent.isSome = sc.1.judged := by
        have := normIdeal_vb_sent_isSome n m k ℓ t sc; rwa [hcs] at this
      have hdel : sc.2.1.1.1.1.delivered = sc.1.toAlice := by
        have := normIdeal_vb_delivered n m k ℓ t sc; rwa [hcs] at this
      have hfAEq := normIdeal_forA_eq n m k ℓ t sc; rw [hcs] at hfAEq
      have hdelN := normIdeal_vbDeliver n m k ℓ t sc; rw [hcs] at hdelN
      have htaOfJd := normIdeal_toAlice_of_jdF n m k ℓ t sc; rw [hcs] at htaOfJd
      rcases sc with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD', an, abD', jd, toA, toB⟩,
        ⟨⟨⟨⟨vbS, vbD⟩, ba⟩, ab⟩, qm⟩, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      dsimp only at hcs hsent hdel hfAEq hdelN htaOfJd ⊢
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, KEY.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      dsimp only
      cases jd
      · have htaF : toA = false := htaOfJd rfl
        have hdelF : vbD = false := hdel.trans htaF
        subst htaF; subst hdelF
        simp only [hsent, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hcs]
      · cases toA
        · have hfA : fA = none := by rw [hfAEq]; rfl
          subst hfA
          simp only [hsent, Bool.not_false, Bool.and_true, ↓reduceIte, HProg.interp,
            HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
          rw [KEY.handle_E_ToAlice.eq_def]
          dsimp only
          simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
            HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hdelN rfl]
        · have hdelT : vbD = true := hdel
          subst hdelT
          simp only [hsent, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
            HProg.eval_pure, hcs]
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
          !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      have hcs := normIdeal_catchup n m k ℓ t s (normIdeal n m k ℓ t s).1.y
      generalize catchupState n m k ℓ t (normIdeal n m k ℓ t s) (normIdeal n m k ℓ t s).1.y = sc at hcs ⊢
      have hsent : sc.2.1.1.1.1.sent.isSome = sc.1.judged := by
        have := normIdeal_vb_sent_isSome n m k ℓ t sc; rwa [hcs] at this
      have hdel : sc.2.1.1.1.1.delivered = sc.1.toAlice := by
        have := normIdeal_vb_delivered n m k ℓ t sc; rwa [hcs] at this
      have hfAEq := normIdeal_forA_eq n m k ℓ t sc; rw [hcs] at hfAEq
      have hdelN := normIdeal_vbDeliver n m k ℓ t sc; rw [hcs] at hdelN
      have htaOfJd := normIdeal_toAlice_of_jdF n m k ℓ t sc; rw [hcs] at htaOfJd
      rcases sc with ⟨⟨x, θ, π, pa, au, θ', y, aS, ms, baD', an, abD', jd, toA, toB⟩,
        ⟨⟨⟨⟨vbS, vbD⟩, ba⟩, ab⟩, qm⟩, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      dsimp only at hcs hsent hdel hfAEq hdelN htaOfJd ⊢
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, KEY.hsys, idealBaseRel, qMid]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      dsimp only
      cases jd
      · have htaF : toA = false := htaOfJd rfl
        have hdelF : vbD = false := hdel.trans htaF
        subst htaF; subst hdelF
        simp only [hsent, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hcs]
      · cases toA
        · have hfA : fA = none := by rw [hfAEq]; rfl
          subst hfA
          simp only [hsent, Bool.not_false, Bool.and_true, ↓reduceIte, HProg.interp,
            HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
          rw [KEY.handle_E_ToAlice.eq_def]
          dsimp only
          simp only [Option.isNone_none, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
            HProg.whiskerR, HProg.eval_map, HProg.eval_pure, hdelN rfl]
        · have hdelT : vbD = true := hdel
          subst hdelT
          simp only [hsent, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
            HProg.eval_pure, hcs]

private theorem idealSim_stepN (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA j
    ((idealSys n m k ℓ t).handle j q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (normIdeal n m k ℓ t r.2) (IdealQ n)) =
    ((idealSys n m k ℓ t).handle j q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (IdealQ n)) := by
  rcases j with h | (e | e | e | e)
  · exact idealSim_stepN_H n m k ℓ t h q s
  · exact idealSim_stepN_qm n m k ℓ t e q s
  · exact idealSim_stepN_ab n m k ℓ t e q s
  · exact idealSim_stepN_ba n m k ℓ t e q s
  · exact idealSim_stepN_vb n m k ℓ t e q s

/-! ## Per-face port proofs for `idealSimHomOn : idealSys ⟶ RUN .ideal` -/

private theorem idealSim_port_A_Start (q : (PostI n m k ℓ t).Q (.inl (.inl .Start)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Start))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Start))
    ((idealSys n m k ℓ t).handle (.inl (.inl .Start)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Start))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Start))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inl .Start)) := by
  generalize normIdeal n m k ℓ t s = sn
  rcases sn with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  by_cases hM : (nSB && base.2.ready && !sim.measured) = true
  · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inl (.inl .Start)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hM).symm
    dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
      HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
    rw [KEY.handle_A_Start.eq_def]
    simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure,
      mapIdealH, hM, ↓reduceIte, mapIdealState, Bool.or_true]
    rw [tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case, ← Category.assoc,
      AC.Register.comp_case, AC.Register.case_comp]
    ideal_dsimp
    refine case_eq_of_factor (X := Bits n) (p := (λ_ (𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
    · ideal_route_u
    · intro y'; ideal_route_uu
  · have hMF : (nSB && base.2.ready && !sim.measured) = false := Bool.eq_false_iff.mpr hM
    refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inl (.inl .Start)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hMF).symm
    dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
      HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
    rw [KEY.handle_A_Start.eq_def]
    simp only [HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure,
      mapIdealH, hMF, Bool.false_eq_true, ↓reduceIte, mapIdealState, Bool.or_true]
    ideal_route_u

private theorem idealSim_port_A_Get_meas (q : (PostI n m k ℓ t).Q (.inl (.inl .Get)))
    (s : IdealState n m k ℓ t)
    (hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Get))
    ((idealSys n m k ℓ t).handle (.inl (.inl .Get)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Get))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Get))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inl .Get)) := by
  have hmsF : (normIdeal n m k ℓ t s).1.measured = false :=
    Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).2
  have hbaF := normIdeal_baDone_of_msF n m k ℓ t s hmsF
  have hanF := normIdeal_answered_of_baF n m k ℓ t s hbaF
  have habF := normIdeal_abDone_of_anF n m k ℓ t s hanF
  have hjdF := normIdeal_judged_of_abF n m k ℓ t s habF
  have htoAF := normIdeal_toAlice_of_jdF n m k ℓ t s hjdF
  have hfA : (normIdeal n m k ℓ t s).2.2.forA = none := by
    rw [normIdeal_forA_eq, htoAF]; rfl
  clear hmsF hanF habF hjdF
  generalize normIdeal n m k ℓ t s = sn at hM hbaF htoAF hfA ⊢
  rcases sn with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only at hM hbaF htoAF hfA ⊢
  subst hfA
  refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inl (.inl .Get)) q (sim, base, ⟨kI, stA, stB, none, fB, nSA, nGA, nSB, nGB⟩) hM).symm
  dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
    HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
  rw [KEY.handle_A_Get.eq_def]
  dsimp only
  cases stA
  · simp only [hbaF, htoAF, Bool.not_false, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
      HProg.eval_map, HProg.eval_pure, mapIdealH, hM, mapIdealState]
    rw [tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case, ← Category.assoc,
      AC.Register.comp_case, AC.Register.case_comp]
    ideal_dsimp
    refine case_eq_of_factor (X := Bits n) (p := (λ_ (𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
    · ideal_route_u
    · intro y'; ideal_route_uu
  · simp only [hbaF, htoAF, Bool.not_true, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
      HProg.eval_map, HProg.eval_pure, mapIdealH, hM, mapIdealState]
    rw [tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case, ← Category.assoc,
      AC.Register.comp_case, AC.Register.case_comp]
    ideal_dsimp
    refine case_eq_of_factor (X := Bits n) (p := (λ_ (𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
    · ideal_route_u
    · intro y'; ideal_route_uu

private theorem idealSim_port_A_Get_nomeas (q : (PostI n m k ℓ t).Q (.inl (.inl .Get)))
    (s : IdealState n m k ℓ t)
    (hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = false) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Get))
    ((idealSys n m k ℓ t).handle (.inl (.inl .Get)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Get))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Get))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inl .Get)) := by
  have hstA := normIdeal_startedA_eq n m k ℓ t s
  have hfAEq := normIdeal_forA_eq n m k ℓ t s
  have hbaImp : (normIdeal n m k ℓ t s).1.baDone = false → (normIdeal n m k ℓ t s).1.toAlice = false :=
    fun h => normIdeal_toAlice_of_jdF n m k ℓ t s (normIdeal_judged_of_abF n m k ℓ t s
      (normIdeal_abDone_of_anF n m k ℓ t s (normIdeal_answered_of_baF n m k ℓ t s h)))
  generalize normIdeal n m k ℓ t s = sn at hMF hstA hfAEq hbaImp ⊢
  rcases sn with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only at hMF hstA hfAEq hbaImp ⊢
  refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inl (.inl .Get)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hMF).symm
  dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
    HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
  rw [KEY.handle_A_Get.eq_def]
  dsimp only
  by_cases hsA : (sim.aliceSent || nSA) = true
  · have hstAT : stA = true := hstA.trans hsA
    subst hstAT
    by_cases hba : sim.baDone = true
    · by_cases hta : sim.toAlice = true
      · have hfA : fA = some (bobFinish (ℓ := ℓ) sim.y sim.θ'
            (aliceMsg sim.x sim.θ sim.π sim.pa sim.au sim.θ')).1 := by
          rw [hfAEq, hta]; rfl
        subst hfA
        cases hpass : (bobFinish (ℓ := ℓ) sim.y sim.θ'
            (aliceMsg sim.x sim.θ sim.π sim.pa sim.au sim.θ')).1 <;>
        · simp only [hsA, hba, hta, hpass, Bool.not_true, Bool.and_true, Bool.or_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
            HProg.eval_map, HProg.eval_pure, mapIdealH, hMF,
            mapIdealState, RunState.aKey, RunState.pass, RunState.finish, RunState.msg]
          ideal_route_u
      · have htaF : sim.toAlice = false := Bool.eq_false_iff.mpr hta
        have hfA : fA = none := by rw [hfAEq, htaF]; rfl
        subst hfA
        simp only [hsA, hba, htaF, Bool.not_true, Bool.and_true, Bool.or_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.bind,
          HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealH, hMF,
          mapIdealState, RunState.aKey]
        ideal_route_u
    · have hbaF : sim.baDone = false := Bool.eq_false_iff.mpr hba
      have hfA : fA = none := by rw [hfAEq, hbaImp hbaF]; rfl
      subst hfA
      simp only [hsA, hbaF, Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map,
        HProg.eval_pure, mapIdealH, hMF, mapIdealState]
      ideal_route_u
  · have hsAF : (sim.aliceSent || nSA) = false := Bool.eq_false_iff.mpr hsA
    have hstAF : stA = false := hstA.trans hsAF
    subst hstAF
    simp only [hsAF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.bind,
      HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealH, hMF, mapIdealState]
    ideal_route_u

private theorem idealSim_port_A_Get (q : (PostI n m k ℓ t).Q (.inl (.inl .Get)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Get))
    ((idealSys n m k ℓ t).handle (.inl (.inl .Get)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Get))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Get))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inl .Get)) := by
  by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true
  · exact idealSim_port_A_Get_meas n m k ℓ t q s hM
  · exact idealSim_port_A_Get_nomeas n m k ℓ t q s (Bool.eq_false_iff.mpr hM)

private theorem idealSim_port_B_Start (q : (PostI n m k ℓ t).Q (.inl (.inr .Start)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr .Start))
    letI := (PostI n m k ℓ t).canA (.inl (.inr .Start))
    ((idealSys n m k ℓ t).handle (.inl (.inr .Start)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inr .Start))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inr .Start))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inr .Start)) := by
  generalize normIdeal n m k ℓ t s = sn
  rcases sn with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  by_cases hms : sim.measured = true
  · have hMF : (nSB && base.2.ready && !sim.measured) = false := by simp [hms]
    refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inl (.inr .Start)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hMF).symm
    dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
      HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
    rw [KEY.handle_B_Start.eq_def]
    simp only [hms, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure,
      mapIdealH, mapIdealState]
    ideal_route_u
  · have hmsF : sim.measured = false := Bool.eq_false_iff.mpr hms
    by_cases hrd : base.2.ready = true
    · by_cases hnSB : nSB = true
      · have hMT : (nSB && base.2.ready && !sim.measured) = true := by simp [hnSB, hrd, hmsF]
        refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inl (.inr .Start)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hMT).symm
        dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
          HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
        rw [KEY.handle_B_Start.eq_def]
        simp only [hnSB, hrd, hmsF, Bool.not_false, Bool.not_true, Bool.true_and,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
          HProg.eval_map, HProg.eval_pure, mapIdealH, mapIdealState]
        rw [tensorHom_def']
        simp only [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case, ← Category.assoc,
          AC.Register.comp_case, AC.Register.case_comp]
        ideal_dsimp
        refine case_eq_of_factor (X := Bits n) (p := (λ_ (𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
        · ideal_route_u
        · intro y'; ideal_route_uu
      · have hnSBF : nSB = false := Bool.eq_false_iff.mpr hnSB
        have hMF : (nSB && base.2.ready && !sim.measured) = false := by simp [hnSBF]
        refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inl (.inr .Start)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hMF).symm
        dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
          HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
        rw [KEY.handle_B_Start.eq_def]
        simp only [hrd, hmsF, Bool.not_false, Bool.true_and, ↓reduceIte,
          HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure,
          HProg.eval_meas, mapIdealH, mapIdealState]
        rw [tensorHom_def']
        simp only [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case, ← Category.assoc,
          AC.Register.comp_case, AC.Register.case_comp]
        ideal_dsimp
        refine case_eq_of_factor (X := Bits n) (p := (λ_ (𝟙_ QSys)).hom) (q := vacuum n) ?_ ?_
        · ideal_route_u
        · intro y'; ideal_route_uu
    · have hrdF : base.2.ready = false := Bool.eq_false_iff.mpr hrd
      have hMF : (nSB && base.2.ready && !sim.measured) = false := by simp [hrdF]
      refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inl (.inr .Start)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hMF).symm
      dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
        HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
      rw [KEY.handle_B_Start.eq_def]
      simp only [hrdF, hmsF, Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure,
        mapIdealH, mapIdealState]
      ideal_route_u

private theorem idealSim_port_B_Get_meas (q : (PostI n m k ℓ t).Q (.inl (.inr .Get)))
    (s : IdealState n m k ℓ t)
    (hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inr .Get))
    ((idealSys n m k ℓ t).handle (.inl (.inr .Get)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inr .Get))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inr .Get))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inr .Get)) := by
  have hmsF : (normIdeal n m k ℓ t s).1.measured = false :=
    Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).2
  have habF := normIdeal_abDone_of_anF n m k ℓ t s
    (normIdeal_answered_of_baF n m k ℓ t s (normIdeal_baDone_of_msF n m k ℓ t s hmsF))
  have hfB : (normIdeal n m k ℓ t s).2.2.forB = none := by
    rw [normIdeal_forB_eq, habF]; rfl
  clear hmsF
  generalize normIdeal n m k ℓ t s = sn at hM habF hfB ⊢
  rcases sn with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only at hM habF hfB ⊢
  subst hfB
  refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inl (.inr .Get)) q (sim, base, ⟨kI, stA, stB, fA, none, nSA, nGA, nSB, nGB⟩) hM).symm
  dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
    HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
  rw [KEY.handle_B_Get.eq_def]
  dsimp only
  cases stB
  · simp only [habF, Bool.not_false, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, HProg.bind, HProg.whiskerL, HProg.eval_map, HProg.eval_pure,
      mapIdealH, hM, mapIdealState]
    rw [tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case, ← Category.assoc,
      AC.Register.comp_case, AC.Register.case_comp]
    ideal_dsimp
    refine case_eq_of_factor (X := Bits n) (p := (λ_ (𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
    · ideal_route_u
    · intro y'; ideal_route_uu
  · simp only [habF, Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, HProg.bind, HProg.whiskerL,
      HProg.eval_map, HProg.eval_pure, mapIdealH, hM, mapIdealState]
    rw [tensorHom_def']
    simp only [MonoidalCategory.whiskerLeft_comp, AC.Register.whiskerLeft_case, ← Category.assoc,
      AC.Register.comp_case, AC.Register.case_comp]
    ideal_dsimp
    refine case_eq_of_factor (X := Bits n) (p := (λ_ (𝟙_ QSys)).hom) (q := 𝟙 (𝟙_ QSys)) ?_ ?_
    · ideal_route_u
    · intro y'; ideal_route_uu

private theorem idealSim_port_B_Get_nomeas (q : (PostI n m k ℓ t).Q (.inl (.inr .Get)))
    (s : IdealState n m k ℓ t)
    (hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = false) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inr .Get))
    ((idealSys n m k ℓ t).handle (.inl (.inr .Get)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inr .Get))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inr .Get))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inr .Get)) := by
  have hstBImp : (normIdeal n m k ℓ t s).1.measured = true → (normIdeal n m k ℓ t s).2.2.startedB = true :=
    normIdeal_startedB_of_msT n m k ℓ t s
  have hmsFImp : (normIdeal n m k ℓ t s).1.measured = false → (normIdeal n m k ℓ t s).1.abDone = false :=
    fun h => normIdeal_abDone_of_anF n m k ℓ t s
      (normIdeal_answered_of_baF n m k ℓ t s (normIdeal_baDone_of_msF n m k ℓ t s h))
  have hfBEq := normIdeal_forB_eq n m k ℓ t s
  generalize normIdeal n m k ℓ t s = sn at hMF hstBImp hmsFImp hfBEq ⊢
  rcases sn with ⟨sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
  dsimp only at hMF hstBImp hmsFImp hfBEq ⊢
  refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inl (.inr .Get)) q (sim, base, ⟨kI, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩) hMF).symm
  dsimp only [idealSys, idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.besideR, HSystem.relabel,
    HSystem.par, KEY.hsys, idealBaseRel, qMid, RUN, runHandle]
  rw [KEY.handle_B_Get.eq_def]
  dsimp only
  by_cases hms : sim.measured = true
  · have hsB : stB = true := hstBImp hms
    subst hsB
    by_cases hab : sim.abDone = true
    · have hfB : fB = some (bobFinish (ℓ := ℓ) sim.y sim.θ'
          (aliceMsg sim.x sim.θ sim.π sim.pa sim.au sim.θ')).1 := by
        rw [hfBEq, hab]; rfl
      subst hfB
      cases hpass : (bobFinish (ℓ := ℓ) sim.y sim.θ'
          (aliceMsg sim.x sim.θ sim.π sim.pa sim.au sim.θ')).1 <;>
      · simp only [hms, hab, hpass, Bool.not_true, Bool.true_and, Bool.and_true, Bool.and_false,
          Bool.or_true, Bool.false_eq_true, ↓reduceIte, HProg.bind,
          HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealH,
          mapIdealState, RunState.bKey, RunState.pass, RunState.finish, RunState.msg]
        ideal_route_u
    · have habF : sim.abDone = false := Bool.eq_false_iff.mpr hab
      have hfB : fB = none := by rw [hfBEq, habF]; rfl
      subst hfB
      simp only [hms, habF, Bool.not_true, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
        HProg.eval_map, HProg.eval_pure, mapIdealH, mapIdealState]
      ideal_route_u
  · have hmsF : sim.measured = false := Bool.eq_false_iff.mpr hms
    have habF : sim.abDone = false := hmsFImp hmsF
    have hfB : fB = none := by rw [hfBEq, habF]; rfl
    subst hfB
    simp only [hmsF, Bool.not_false, Bool.and_true] at hMF
    cases stB
    · simp only [hmsF, habF, Bool.not_false, Bool.and_true, hMF, Bool.false_and, Bool.and_false,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.bind, HProg.whiskerL,
        HProg.eval_map, HProg.eval_pure, mapIdealH, mapIdealState]
      ideal_route_u
    · simp only [hmsF, habF, Bool.not_true, Bool.not_false, Bool.and_true, hMF,
        Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.bind,
        HProg.whiskerL, HProg.eval_map, HProg.eval_pure, mapIdealH,
        mapIdealState]
      ideal_route_u

private theorem idealSim_port_B_Get (q : (PostI n m k ℓ t).Q (.inl (.inr .Get)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inr .Get))
    ((idealSys n m k ℓ t).handle (.inl (.inr .Get)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inr .Get))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inr .Get))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inl (.inr .Get)) := by
  by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true
  · exact idealSim_port_B_Get_meas n m k ℓ t q s hM
  · exact idealSim_port_B_Get_nomeas n m k ℓ t q s (Bool.eq_false_iff.mpr hM)

private theorem idealSim_port_qm_Take (q : (PostI n m k ℓ t).Q (.inr (.inl .Take)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl .Take))
    letI := (PostI n m k ℓ t).canA (.inr (.inl .Take))
    ((idealSys n m k ℓ t).handle (.inr (.inl .Take)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl .Take))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inl .Take))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inr (.inl .Take)) := by
  by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true
  · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inl .Take)) q (normIdeal n m k ℓ t s) hM).symm
    dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Take.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    set sn := normIdeal n m k ℓ t s
    simp only [hM, ↓reduceIte]
    refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
    dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
      QMEAS.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
    simp only [hM, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR,
      HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_E_Take.eq_def]
    by_cases haS : (sn.1.aliceSent || sn.2.2.newStartA) = true <;> by_cases htk : sn.2.1.2.taken = true
    all_goals
      simp only [haS, htk, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, Option.isNone_none, Option.isNone_some,
        ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState]
      ideal_route_u_u
  · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
    refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inl .Take)) q (normIdeal n m k ℓ t s) hMF).symm
    dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Take.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    set sn := normIdeal n m k ℓ t s
    simp only [hMF, Bool.false_eq_true, ↓reduceIte]
    dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
      QMEAS.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
    simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
      HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_E_Take.eq_def]
    by_cases haS : (sn.1.aliceSent || sn.2.2.newStartA) = true <;> by_cases htk : sn.2.1.2.taken = true
    all_goals
      simp only [haS, htk, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, Option.isNone_none, Option.isNone_some,
        ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState]
      ideal_route_u

private theorem idealSim_port_qm_Put (q : (PostI n m k ℓ t).Q (.inr (.inl .Put)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl .Put))
    letI := (PostI n m k ℓ t).canA (.inr (.inl .Put))
    ((idealSys n m k ℓ t).handle (.inr (.inl .Put)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl .Put))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inl .Put))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inr (.inl .Put)) := by
  by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true
  · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inl .Put)) q (normIdeal n m k ℓ t s) hM).symm
    dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Put.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_put n m k ℓ t s _ rfl]
    set sn := normIdeal n m k ℓ t s
    have hrd : sn.2.1.2.ready = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).1).2
    simp only [hM, ↓reduceIte]
    refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
    dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
      QMEAS.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
    simp only [hM, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR,
      HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_E_Put.eq_def]
    simp only [hrd, Bool.not_true, Bool.or_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte,
      HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure,
      mapIdealH, mapIdealState]
    ideal_route_L_u
  · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
    refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inl .Put)) q (normIdeal n m k ℓ t s) hMF).symm
    dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Put.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_put n m k ℓ t s _ rfl]
    set sn := normIdeal n m k ℓ t s
    simp only [hMF, Bool.false_eq_true, ↓reduceIte]
    dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
      QMEAS.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
    simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
      HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_E_Put.eq_def]
    by_cases hrd : sn.2.1.2.ready = true
    all_goals
      simp only [hrd, Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure,
        mapIdealH, mapIdealState]
      ideal_route_L

private theorem idealSim_port_qm_Pass (q : (PostI n m k ℓ t).Q (.inr (.inl .Pass)))
    (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl .Pass))
    letI := (PostI n m k ℓ t).canA (.inr (.inl .Pass))
    ((idealSys n m k ℓ t).handle (.inr (.inl .Pass)) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl .Pass))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inl .Pass))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inr (.inl .Pass)) := by
  by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = true
  · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inl .Pass)) q (normIdeal n m k ℓ t s) hM).symm
    dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Pass.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    set sn := normIdeal n m k ℓ t s
    have hrd : sn.2.1.2.ready = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).1).2
    simp only [hM, ↓reduceIte]
    refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
    dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
      QMEAS.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
    simp only [hM, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR,
      HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_E_Pass.eq_def]
    simp only [hrd, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure,
      mapIdealH, mapIdealState]
    ideal_route_u_u
  · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
      !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
    refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inl .Pass)) q (normIdeal n m k ℓ t s) hMF).symm
    dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
    rw [post_secure.sim.handle__part_qm_E_Pass.eq_def]
    simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
    set sn := normIdeal n m k ℓ t s
    simp only [hMF, Bool.false_eq_true, ↓reduceIte]
    dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
      QMEAS.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
    simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
      HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_E_Pass.eq_def]
    by_cases haS : (sn.1.aliceSent || sn.2.2.newStartA) = true <;>
      by_cases htk : sn.2.1.2.taken = true <;> by_cases hrd : sn.2.1.2.ready = true
    all_goals
      simp only [haS, htk, hrd, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, Option.isNone_none, Option.isNone_some,
        ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState]
      ideal_route_u

private theorem idealSim_port_ab (e : (AUTH.E (AliceMsg n m k ℓ t)).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inl e)))) (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr (.inl e)))
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inl e)))
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inl e))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inl e)))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inr (.inl e)))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inr (.inr (.inl e))) := by
  cases e
  · by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inr (.inl .Read))) q (normIdeal n m k ℓ t s) hM).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part_ab_E_Read.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hM, Bool.or_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR,
        HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        RunState.msg]
      ideal_route_u_u
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inr (.inl .Read))) q (normIdeal n m k ℓ t s) hMF).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part_ab_E_Read.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
        HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        RunState.msg]
      ideal_route_u
  · by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · have hmsF : (normIdeal n m k ℓ t s).1.measured = false :=
        Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).2
      have hbaF := normIdeal_baDone_of_msF n m k ℓ t s hmsF
      have hanF := normIdeal_answered_of_baF n m k ℓ t s hbaF
      have habF := normIdeal_abDone_of_anF n m k ℓ t s hanF
      clear hmsF
      refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inr (.inl .Deliver))) q (normIdeal n m k ℓ t s) hM).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part_ab_E_Deliver.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hM, hbaF, hanF, habF, Bool.and_false, Bool.false_or, Bool.or_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR,
        HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Deliver.eq_def]
      simp only [hbaF, hanF, habF, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, HProg.interp,
        HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, mapIdealH,
        mapIdealState]
      ideal_route_u_u
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      have htbEq := normIdeal_toBob_eq_abDone n m k ℓ t s
      have hfBEq := normIdeal_forB_eq n m k ℓ t s
      have hanFImp := normIdeal_abDone_of_anF n m k ℓ t s
      refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inr (.inl .Deliver))) q (normIdeal n m k ℓ t s) hMF).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part_ab_E_Deliver.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTH.hsys, KEY.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
        HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_E_Deliver.eq_def]
      by_cases han' : (sn.1.answered || (sn.2.2.newGetA && sn.1.baDone)) = true
      · by_cases hab : sn.1.abDone = true
        · rw [htbEq, hab]
          simp only [han', hab, Bool.not_true, Bool.and_false, Bool.or_true, Bool.false_and,
            Bool.false_eq_true, Option.isSome_some, ↓reduceIte, HProg.interp, HProg.bind,
            HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, mapIdealH,
            mapIdealState]
          ideal_route_u
        · have habF : sn.1.abDone = false := Bool.eq_false_iff.mpr hab
          have hfB : sn.2.2.forB = none := by rw [hfBEq, habF]; rfl
          rw [htbEq, habF]
          simp only [han', Bool.not_false, Bool.and_true, Bool.or_true, Bool.false_and,
            Option.isSome_some, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
            HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
          rw [KEY.handle_E_ToBob.eq_def]
          simp only [han', habF, hfB, Option.isNone_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
            HProg.eval_pure, mapIdealH, mapIdealState]
          ideal_route_u
      · have han'F : (sn.1.answered || (sn.2.2.newGetA && sn.1.baDone)) = false := Bool.eq_false_iff.mpr han'
        have habF : sn.1.abDone = false := hanFImp (Bool.or_eq_false_iff.mp han'F).1
        simp only [han'F, habF, Option.isSome_none, Bool.false_and, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
          HProg.whiskerR, HProg.eval_map, HProg.eval_pure, mapIdealH, mapIdealState]
        ideal_route_u

private theorem idealSim_port_ba (e : (AUTHR.E (BobMsg n)).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inr (.inl e))))) (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr (.inr (.inl e))))
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inl e))))
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inr (.inl e)))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inl e))))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inr (.inr (.inl e))))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inr (.inr (.inr (.inl e)))) := by
  cases e
  · by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inr (.inr (.inl .Read)))) q (normIdeal n m k ℓ t s) hM).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_ba_E_Read.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hM, Bool.or_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
        HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      ideal_route_u_u
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inr (.inr (.inl .Read)))) q (normIdeal n m k ℓ t s) hMF).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_ba_E_Read.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
        HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      ideal_route_u
  · by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inr (.inr (.inl .Deliver)))) q (normIdeal n m k ℓ t s) hM).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_ba_E_Deliver.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hM, Bool.or_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
        HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      simp only [Option.isSome_some, Bool.false_and, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
        HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure,
        mapIdealH, mapIdealState]
      ideal_route_u_u
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      have hmsFImp := normIdeal_baDone_of_msF n m k ℓ t s
      refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inr (.inr (.inl .Deliver)))) q (normIdeal n m k ℓ t s) hMF).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_ba_E_Deliver.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
        HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      by_cases hms : sn.1.measured = true
      · simp only [hms, Option.isSome_some, Bool.false_and, Bool.or_true, Bool.false_eq_true,
          ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
          HProg.eval_pure, mapIdealH, mapIdealState]
        ideal_route_u
      · have hmsF : sn.1.measured = false := Bool.eq_false_iff.mpr hms
        have hbaF : sn.1.baDone = false := hmsFImp hmsF
        simp only [hmsF, hbaF, Option.isSome_none, Bool.false_and, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
          HProg.whiskerR, HProg.eval_map, HProg.eval_pure, mapIdealH, mapIdealState]
        ideal_route_u

private theorem idealSim_port_vb (e : (AUTHR.E Bool).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inr (.inr e))))) (s : IdealState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr (.inr (.inr e))))
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inr e))))
    ((idealSys n m k ℓ t).handle (.inr (.inr (.inr (.inr e)))) q (normIdeal n m k ℓ t s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inr e))))) ⊗ₘ mapIdealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inr (.inr (.inr e))))) ⊗ₘ mapIdealH n m k ℓ t (normIdeal n m k ℓ t s)) ≫
      (RUN .ideal n m k ℓ t).stepM (.inr (.inr (.inr (.inr e)))) := by
  cases e
  · by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inr (.inr (.inr .Read)))) q (normIdeal n m k ℓ t s) hM).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_vb_E_Read.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hM, Bool.or_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR,
        HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        RunState.pass, RunState.finish, RunState.msg]
      ideal_route_u_u
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inr (.inr (.inr .Read)))) q (normIdeal n m k ℓ t s) hMF).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_vb_E_Read.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
        HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Read.eq_def]
      simp only [HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
        HProg.eval_pure, mapIdealH, mapIdealState, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        RunState.pass, RunState.finish, RunState.msg]
      ideal_route_u
  · by_cases hM : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = true
    · have hmsF : (normIdeal n m k ℓ t s).1.measured = false :=
        Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hM).2
      have habF := normIdeal_abDone_of_anF n m k ℓ t s
        (normIdeal_answered_of_baF n m k ℓ t s (normIdeal_baDone_of_msF n m k ℓ t s hmsF))
      have hjdF := normIdeal_judged_of_abF n m k ℓ t s habF
      have htaF := normIdeal_toAlice_of_jdF n m k ℓ t s hjdF
      clear hmsF
      refine Eq.trans ?_ (mapIdealH_rhs_true n m k ℓ t (.inr (.inr (.inr (.inr .Deliver)))) q (normIdeal n m k ℓ t s) hM).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_vb_E_Deliver.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hM, ↓reduceIte]
      refine congrArg (_ ≫ ·) (congrArg (AC.Register.case _) (funext fun y' => ?_))
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hM, habF, hjdF, htaF, Bool.and_false, Bool.false_or, Bool.or_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR,
        HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      simp only [habF, hjdF, htaF, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, HProg.interp,
        HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, mapIdealH,
        mapIdealState]
      ideal_route_u_u
    · have hMF : ((normIdeal n m k ℓ t s).2.2.newStartB && (normIdeal n m k ℓ t s).2.1.2.ready &&
        !(normIdeal n m k ℓ t s).1.measured) = false := Bool.eq_false_iff.mpr hM
      have hfAEq := normIdeal_forA_eq n m k ℓ t s
      have hjdFImp := normIdeal_toAlice_of_jdF n m k ℓ t s
      refine Eq.trans ?_ (mapIdealH_rhs_false n m k ℓ t (.inr (.inr (.inr (.inr .Deliver)))) q (normIdeal n m k ℓ t s) hMF).symm
      dsimp only [idealSys, HSystem.besideR, post_secure.sim.hsys]
      rw [post_secure.sim.handle__part__part__part_vb_E_Deliver.eq_def]
      simp only [HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [besideR_catchup_eval_unit n m k ℓ t s _ rfl]
      set sn := normIdeal n m k ℓ t s
      simp only [hMF, Bool.false_eq_true, ↓reduceIte]
      dsimp only [idealBase, assumpSys, abBaVbSys, baVbSys, HSystem.relabel, HSystem.par,
        AUTHR.hsys, KEY.hsys, idealBaseRel, qMid, RUN, runHandle, catchupState]
      simp only [hMF, Bool.or_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind,
        HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_E_Deliver.eq_def]
      by_cases hjd' : (sn.1.judged || (sn.2.2.newGetB && sn.1.abDone)) = true
      · by_cases hta : sn.1.toAlice = true
        · simp only [hjd', hta, Bool.not_true, Bool.and_false, Bool.or_true, Bool.false_and,
            Bool.false_eq_true, Option.isSome_some, ↓reduceIte, HProg.interp, HProg.bind,
            HProg.whiskerL, HProg.whiskerR, HProg.eval_map, HProg.eval_pure, mapIdealH,
            mapIdealState]
          ideal_route_u
        · have htaF : sn.1.toAlice = false := Bool.eq_false_iff.mpr hta
          have hfA : sn.2.2.forA = none := by rw [hfAEq, htaF]; rfl
          simp only [hjd', htaF, Bool.not_false, Bool.and_true, Bool.or_true, Bool.false_and,
            Option.isSome_some, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
            HProg.whiskerR, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
          rw [KEY.handle_E_ToAlice.eq_def]
          simp only [hjd', htaF, hfA, Option.isNone_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            HProg.interp, HProg.bind, HProg.whiskerL, HProg.whiskerR, HProg.eval_map,
            HProg.eval_pure, mapIdealH, mapIdealState]
          ideal_route_u
      · have hjd'F : (sn.1.judged || (sn.2.2.newGetB && sn.1.abDone)) = false := Bool.eq_false_iff.mpr hjd'
        have htaF : sn.1.toAlice = false := hjdFImp (Bool.or_eq_false_iff.mp hjd'F).1
        simp only [hjd'F, htaF, Option.isSome_none, Bool.false_and, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.bind, HProg.whiskerL,
          HProg.whiskerR, HProg.eval_map, HProg.eval_pure, mapIdealH, mapIdealState]
        ideal_route_u

/-- **Stage S1b**: `idealSys` simulates `RUN .ideal` up to `normIdeal`. -/
def idealSimHomOn : AC.Resource.HomOn (idealSys n m k ℓ t).res (RUN .ideal n m k ℓ t).res :=
  HSystem.homOn_of_ports (idealSys n m k ℓ t) (RUN .ideal n m k ℓ t)
    (normIdeal n m k ℓ t) (mapIdealH n m k ℓ t) (idealSim_initN n m k ℓ t) (idealSim_stepN n m k ℓ t)
    (idealSim_init n m k ℓ t) fun j q s => by
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · exact idealSim_port_A_Start n m k ℓ t q s
        · exact idealSim_port_A_Get n m k ℓ t q s
      · cases b
        · exact idealSim_port_B_Start n m k ℓ t q s
        · exact idealSim_port_B_Get n m k ℓ t q s
      · cases e
        · exact idealSim_port_qm_Take n m k ℓ t q s
        · exact idealSim_port_qm_Put n m k ℓ t q s
        · exact idealSim_port_qm_Pass n m k ℓ t q s
      · exact idealSim_port_ab n m k ℓ t e q s
      · exact idealSim_port_ba n m k ℓ t e q s
      · exact idealSim_port_vb n m k ℓ t e q s

/-- **Stage S1b**: every distinguisher observes the exact same probability on the ideal world
(`post_secure.sim` on `KEY ℓ`) and on `RUN .ideal`. -/
theorem obs_ideal_eq_run (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    AC.obs (((KEY ℓ).comp (AC.Converter.parR (KEY.H ℓ).iface (idealSimConv n m k ℓ t))).comp D) =
      (AC.attach D ((RUN .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
  rw [AC.obs_comp, AC.toRes_comp]
  let h1 := ((idealSimHomOn n m k ℓ t).restrict (postRel n m k ℓ t))
  have h1eq : (AC.attach D ((idealSys n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((RUN .ideal n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    (h1.normalSelf.under D).obs_eq.symm.trans (h1.normalHom.under D).obs_eq
  exact ((idealFusedHom n m k ℓ t).under D).obs_eq.symm.trans h1eq

end

end ACBB84.PostRunIdeal
