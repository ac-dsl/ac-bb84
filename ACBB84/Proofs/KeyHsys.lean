/-
# Flat `HSystem` bridges for `ACStd.KEY_ABORT`, `ACStd.releaseKey`, `ACStd.deliver1`, and `ACStd.deliver1BA`

Connects the model-generic classical resources/blockers in `ACStd` to the flat `HSystem` proof
infrastructure in `PostRunIdeal` and `PostAvail`:

* `KeyAbortState` + `keyAbortFlatHsys` + `keyAbortFlatHsysHom`: flat 9-field state matching
  `KEY_ABORT`, proved equivalent to `ACStd.KEY_ABORT` via `keyAbortHsysHom`.
* `deliver1_equiv_relay` and `deliver1BA_equiv_relay`: collapses `ACStd.deliver1` and
  `ACStd.deliver1BA` to stateless relays.
* `IdealAvailSys` + `obs_idealAvail_eq`: fuses `ACStd.KEY_ABORT (Bits ℓ)` with
  `ACStd.releaseKey (Bits ℓ)` into a single flat `HSystem` on `ReleaseState × KeyAbortState (Bits ℓ)`.
-/
import ACBB84.Proofs.PostRun
import ACClassical

open AcSpec ACLang ACStd ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route ACQKD
  ACBB84.Proofs ACBB84.PostRun
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACBB84.KeyHsys

noncomputable section

/-! ## `KeyAbortState` and `keyAbortFlatHsys` -/

/-- Flat 9-field state of `KEY_ABORT K`, isomorphic to `K × KeyFlags`. -/
structure KeyAbortState (K : Type) where
  key       : K
  startedA  : Bool
  startedB  : Bool
  forA      : Option Bool
  forB      : Option Bool
  newStartA : Bool
  newGetA   : Bool
  newStartB : Bool
  newGetB   : Bool
  deriving DecidableEq

def KeyAbortState.toFlags {K : Type} (s : KeyAbortState K) : KeyFlags :=
  { startedA := s.startedA, startedB := s.startedB, forA := s.forA, forB := s.forB,
    newStartA := s.newStartA, newGetA := s.newGetA, newStartB := s.newStartB, newGetB := s.newGetB }

def KeyAbortState.ofPair {K : Type} (k : K) (f : KeyFlags) : KeyAbortState K :=
  { key := k, startedA := f.startedA, startedB := f.startedB, forA := f.forA, forB := f.forB,
    newStartA := f.newStartA, newGetA := f.newGetA, newStartB := f.newStartB, newGetB := f.newGetB }

def KeyAbortState.equivPair (K : Type) : KeyAbortState K ≃ K × KeyFlags where
  toFun s := (s.key, s.toFlags)
  invFun p := KeyAbortState.ofPair p.1 p.2
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, ⟨_, _, _, _, _, _, _, _⟩⟩; rfl

local instance : Fintype KeyFlags := Fintype.ofEquiv _ KeyFlags.equivTuple.symm

instance {K : Type} [Fintype K] : Fintype (KeyAbortState K) :=
  Fintype.ofEquiv _ (KeyAbortState.equivPair K).symm

instance {K : Type} [Nonempty K] : Nonempty (KeyAbortState K) :=
  ⟨KeyAbortState.ofPair (Classical.arbitrary K) {}⟩

instance {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    CanHold QSys (KeyAbortState K) :=
  CanHold.ofEquiv (KeyAbortState.equivPair K).symm

/-- Zero-overhead flat `HSystem` for `ACStd.KEY_ABORT K` with 9-field `KeyAbortState K`. -/
abbrev keyAbortFlatHsys (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    HSystem (QIface.empty (C := QSys))
      ((QIface.ofCIface (KEY_ABORT.H (C := QSys) K)).sum (QIface.ofCIface (KEY_ABORT.E (C := QSys) K))) where
  S := KeyAbortState K
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .draw K inferInstance inferInstance inferInstance fun k =>
    .pure { key := k, startedA := false, startedB := false, forA := none, forB := none,
            newStartA := false, newGetA := false, newStartB := false, newGetB := false }
  handle
    | .inl (.inl .Start), _, s => .pure ((), { s with startedA := true, newStartA := true })
    | .inl (.inl .Get), _, s =>
      if !s.startedA then .pure (none, s)
      else .pure (match s.forA with | some true => some s.key | _ => none, { s with newGetA := true })
    | .inl (.inr .Start), _, s => .pure ((), { s with startedB := true, newStartB := true })
    | .inl (.inr .Get), _, s =>
      if !s.startedB then .pure (none, s)
      else .pure (match s.forB with | some true => some s.key | _ => none, { s with newGetB := true })
    | .inr .Look, _, s =>
      .pure ((s.newStartA, s.newGetA, s.newStartB, s.newGetB),
        { s with newStartA := false, newGetA := false, newStartB := false, newGetB := false })
    | .inr .ToAlice, ok, s => .pure ((), { s with forA := s.forA.or (some ok) })
    | .inr .ToBob, ok, s => .pure ((), { s with forB := s.forB.or (some ok) })

def keyAbortFlatToPair (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom (keyAbortFlatHsys K).res (keyAbortHsys K).res :=
  HSystem.hom_of_ports (keyAbortFlatHsys K) (keyAbortHsys K)
    (fun s => writeP (C := QSys) (s.key, s.toFlags) (𝟙_ QSys))
    (by
      simp [keyAbortFlatHsys, keyAbortHsys, HSystem.initM, KeyAbortState.toFlags])
    (by
      intro j q s
      rcases s with ⟨k, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩
      rcases j with (a | b) | e
      · cases a
        · rw [(keyAbortHsys K).step_written (.inl (.inl .Start)) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.startA]
        · rw [(keyAbortHsys K).step_written (.inl (.inl .Get)) q (k, _)]
          cases stA
          · simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getA]
          · cases fA with
            | none => simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getA]
            | some b => cases b <;> simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getA]
      · cases b
        · rw [(keyAbortHsys K).step_written (.inl (.inr .Start)) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.startB]
        · rw [(keyAbortHsys K).step_written (.inl (.inr .Get)) q (k, _)]
          cases stB
          · simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getB]
          · cases fB with
            | none => simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getB]
            | some b => cases b <;> simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.getB]
      · cases e
        · rw [(keyAbortHsys K).step_written (.inr .Look) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.look]
        · rw [(keyAbortHsys K).step_written (.inr .ToAlice) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.toAlice]
        · rw [(keyAbortHsys K).step_written (.inr .ToBob) q (k, _)]
          simp [keyAbortFlatHsys, keyAbortHsys, KeyAbortState.toFlags, KeyFlags.toBob])

def keyAbortFlatHsysHom (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] [CanHold QSys K] :
    AC.Resource.Hom
      ((keyAbortFlatHsys K).res.restrict
        (sumFlatRel (AC.Relabel.id (KEY_ABORT.H (C := QSys) K).iface)
          (AC.Relabel.id (KEY_ABORT.E (C := QSys) K).iface)))
      (KEY_ABORT (C := QSys) K).toRes :=
  ((keyAbortFlatToPair K).restrict _).comp (keyAbortHsysHom K)

/-! ## Collapsing `ACStd.deliver1` and `ACStd.deliver1BA` to stateless relays -/

/-- Relabelling for `deliver1 M`: `.Flush ↦ .Deliver`. -/
noncomputable def deliver1Rel (M : Type) [CanHold QSys M] :
    AC.Relabel (AUTH1.E (C := QSys) M).iface (deliver1.out (C := QSys) M).iface where
  f | .Flush => .Deliver
  hIn | .Flush => rfl
  hOut | .Flush => rfl

/-- Relabelling for `deliver1BA M`: `.Flush ↦ .Deliver`. -/
noncomputable def deliver1BARel (M : Type) [CanHold QSys M] :
    AC.Relabel (AUTH1_BA.E (C := QSys) M).iface (deliver1BA.out (C := QSys) M).iface where
  f | .Flush => .Deliver
  hIn | .Flush => rfl
  hOut | .Flush => rfl

private theorem unit_to_unit_eq {A B : QSys} (eB : B ≅ 𝟙_ QSys)
    (f g : A ⟶ B) : f = g :=
  (cancel_mono eB.hom).mp ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)

private theorem run_classical_unit_ask {I : CIface QSys} (i₀ : I.Port)
    (hQ : I.Q i₀ = Unit) (hA : I.A i₀ = Unit)
    (R : AC.Resource I.iface) :
    AC.run R
      (readVals (C := QSys) (P := I.iface) [RegTy.of (C := QSys) Unit]
        (fun _ => (Eff.ask (I := I) i₀ (cast hQ.symm ())
          (fun _ => Eff.pure ((), ()))).toProg (Γ := [])
            (fun y => AC.Prog.ret (writeVals [RegTy.of (C := QSys) Unit] (y.1, y.2))))) =
    AC.run R
      (AC.Prog.call (P := I.iface) i₀ (𝟙_ QSys)
        ((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom (reg_congr hQ.symm) ≫ (λ_ (I.iface.In i₀)).inv)
        (AC.Prog.ret ((λ_ (I.iface.Out i₀)).hom ≫ eqToHom (reg_congr hA) ≫ (ρ_ (AC.reg QSys Unit)).inv))) := by
  simp only [readVals, Eff.toProg, callAt, caseAt, AC.run, AC.run_precomp, writeVals]
  rw [case_unit]
  simp only [Category.assoc]
  have heIn : 𝟙_ QSys ⊗ I.iface.In i₀ ≅ 𝟙_ QSys := (λ_ _).trans ((eqToIso (reg_congr hQ)).trans regUnitIso)
  have heU : AC.reg QSys Unit ⊗ 𝟙_ QSys ≅ 𝟙_ QSys := (ρ_ _).trans regUnitIso
  have hpre :
      ((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ▷ R.State ≫
        (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys) R.State).hom ≫
        𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) (𝟙_ QSys) R.State).hom) ≫
      (𝟙_ QSys ◁ (regUnitIso.hom ▷ (𝟙_ QSys ⊗ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
      (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ R.State) ≫
      (intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ▷ R.State) ≫
      ((β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom ▷ R.State) =
      (((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom (reg_congr hQ.symm) ≫ (λ_ (I.iface.In i₀)).inv) ▷ R.State) := by
    have hL :
        ((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
          (𝟙_ QSys ◁ (regUnitIso.hom ▷ 𝟙_ QSys ≫ (λ_ (𝟙_ QSys)).hom)) ≫
          (λ_ (𝟙_ QSys)).hom ≫
          intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ≫
          (β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom) =
        ((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom (reg_congr hQ.symm) ≫ (λ_ (I.iface.In i₀)).inv) :=
      unit_to_unit_eq heIn _ _
    have h1 :
        ((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ▷ R.State ≫
          (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys) R.State).hom ≫
          𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) (𝟙_ QSys) R.State).hom) ≫
        (𝟙_ QSys ◁ (regUnitIso.hom ▷ (𝟙_ QSys ⊗ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ R.State) ≫
        (intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ▷ R.State) ≫
        ((β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom ▷ R.State) =
        (((λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
          (𝟙_ QSys ◁ (regUnitIso.hom ▷ 𝟙_ QSys ≫ (λ_ (𝟙_ QSys)).hom)) ≫
          (λ_ (𝟙_ QSys)).hom ≫
          intro (C := QSys) [] [] (AC.Register.point (cast hQ.symm ())) ≫
          (β_ (I.iface.In i₀) (ctx (C := QSys) [])).hom) ▷ R.State) := by
      simp only [ctx, comp_whiskerRight, Category.assoc]
      monoidal
    rw [h1, hL]
  have hpost :
      ((β_ (ctx (C := QSys) []) (I.iface.Out i₀)).hom ▷ R.State) ≫
      AC.Register.case (X := I.A i₀) (L := ctx (C := QSys) []) (R := ctx (C := QSys) [] ⊗ R.State)
        ((split (C := QSys) [] (I.iface.Out i₀) []).hom ▷ R.State ≫
          (α_ (ctx (C := QSys) []) (I.iface.Out i₀ ⊗ ctx (C := QSys) []) R.State).hom ≫
          ctx (C := QSys) [] ◁ (α_ (I.iface.Out i₀) (ctx (C := QSys) []) R.State).hom)
        (fun _ =>
          (α_ (ctx (C := QSys) []) (ctx (C := QSys) []) R.State).inv ≫
          ((join (C := QSys) [] []).hom ▷ R.State) ≫
          (((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ⊗ₘ 𝟙 (𝟙_ QSys))) ▷ R.State)) =
      (((λ_ (I.iface.Out i₀)).hom ≫ eqToHom (reg_congr hA) ≫ (ρ_ (AC.reg QSys Unit)).inv) ▷ R.State) := by
    have hcase :
        ∀ (X : Type) [CanHold QSys X] (hX : X = Unit),
          AC.Register.case (X := X) (L := ctx (C := QSys) []) (R := ctx (C := QSys) [] ⊗ R.State)
            ((split (C := QSys) [] (AC.reg QSys X) []).hom ▷ R.State ≫
              (α_ (ctx (C := QSys) []) (AC.reg QSys X ⊗ ctx (C := QSys) []) R.State).hom ≫
              ctx (C := QSys) [] ◁ (α_ (AC.reg QSys X) (ctx (C := QSys) []) R.State).hom)
            (fun _ =>
              (α_ (ctx (C := QSys) []) (ctx (C := QSys) []) R.State).inv ≫
              ((join (C := QSys) [] []).hom ▷ R.State) ≫
              (((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ⊗ₘ 𝟙 (𝟙_ QSys))) ▷ R.State)) =
          (((AC.Affine.discard (ctx (C := QSys) [AC.reg QSys X])) ≫
            (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ⊗ₘ 𝟙 (𝟙_ QSys))) ▷ R.State) := by
      intro X _ hX; subst hX
      rw [case_unit]
      have hD : (split (C := QSys) [] (AC.reg QSys Unit) []).hom ≫
          (ctx (C := QSys) [] ◁ (regUnitIso.hom ▷ ctx (C := QSys) [] ≫ (λ_ (ctx (C := QSys) [])).hom)) ≫
          (join (C := QSys) [] []).hom =
          AC.Affine.discard (ctx (C := QSys) [AC.reg QSys Unit]) :=
        (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
      simp only [ctx, comp_whiskerRight, Category.assoc] at hD ⊢
      have h3 :
          ((split (C := QSys) [] (AC.reg QSys Unit) []).hom ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) (𝟙_ QSys) R.State).hom) ≫
          (𝟙_ QSys ◁ (regUnitIso.hom ▷ (𝟙_ QSys ⊗ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
          (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
          ((join (C := QSys) [] []).hom ▷ R.State) =
          (((split (C := QSys) [] (AC.reg QSys Unit) []).hom ≫
            (𝟙_ QSys ◁ (regUnitIso.hom ▷ 𝟙_ QSys ≫ (λ_ (𝟙_ QSys)).hom)) ≫
            (join (C := QSys) [] []).hom) ▷ R.State) := by
        simp only [comp_whiskerRight]; monoidal
      rw [reassoc_of% h3, hD]
    rw [hcase (I.A i₀) hA]
    rw [← comp_whiskerRight]
    exact congrArg (· ▷ R.State) (unit_to_unit_eq heU _ _)
  simp only [Category.assoc] at hpre hpost ⊢
  rw [reassoc_of% hpre, hpost]

theorem deliver1_equiv_relay (M : Type) [CanHold QSys M] :
    AC.Converter.relay (deliver1Rel M) ≈ deliver1 (C := QSys) M := by
  rw [deliver1.eq_def]
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (deliver1Rel M))
    (β := CIface.Handler.conv (deliver1.init (C := QSys) M) (deliver1.handler (C := QSys) M))
    (h := 𝟙 (𝟙_ QSys))
    (init := by
      rw [deliver1.init.eq_def]
      simp [CIface.Handler.conv, AC.Converter.relay, writeVals])
    (answer := fun R j => by
      cases j
      dsimp only [CIface.Handler.conv, CIface.Handler.answer, AC.Converter.relay, deliver1Rel]
      simp only [deliver1.handler.eq_def, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Category.comp_id, Bind.bind, Pure.pure]
      exact (run_classical_unit_ask (I := AUTH1.E (C := QSys) M) .Deliver rfl rfl R).symm)).equiv

theorem deliver1BA_equiv_relay (M : Type) [CanHold QSys M] :
    AC.Converter.relay (deliver1BARel M) ≈ deliver1BA (C := QSys) M := by
  rw [deliver1BA.eq_def]
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (deliver1BARel M))
    (β := CIface.Handler.conv (deliver1BA.init (C := QSys) M) (deliver1BA.handler (C := QSys) M))
    (h := 𝟙 (𝟙_ QSys))
    (init := by
      rw [deliver1BA.init.eq_def]
      simp [CIface.Handler.conv, AC.Converter.relay, writeVals])
    (answer := fun R j => by
      cases j
      dsimp only [CIface.Handler.conv, CIface.Handler.answer, AC.Converter.relay, deliver1BARel]
      simp only [deliver1BA.handler.eq_def, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
        Category.id_comp, Category.comp_id, Bind.bind, Pure.pure]
      exact (run_classical_unit_ask (I := AUTH1_BA.E (C := QSys) M) .Deliver rfl rfl R).symm)).equiv

/-! ## Fused ideal benign system (`IdealAvailSys ℓ` ≈ `KEY_ABORT (Bits ℓ) ; (id ‖ releaseKey)`) -/

/-- Benign 5-port interface `(KeyH ℓ).sum (QIface.ofCIface (releaseKey.out (C := QSys) (Bits ℓ)))`. -/
abbrev AvailI (ℓ : ℕ) : QIface QSys :=
  (KeyH ℓ).sum (QIface.ofCIface (releaseKey.out (C := QSys) (Bits ℓ)))

/-- Target availability core interface `(KeyH ℓ).iface ⊕ᵢ (releaseKey.out (C := QSys) (Bits ℓ)).iface`. -/
abbrev AvailIface (ℓ : ℕ) : AC.Interface QSys :=
  (KeyH ℓ).iface ⊕ᵢ (releaseKey.out (C := QSys) (Bits ℓ)).iface

/-- Relabelling from `(AvailI ℓ).iface` to `AvailIface ℓ`. -/
abbrev availRel (ℓ : ℕ) : AC.Relabel (AvailI ℓ).iface (AvailIface ℓ) :=
  QIface.sumRelabel (KeyH ℓ) (QIface.ofCIface (releaseKey.out (C := QSys) (Bits ℓ)))

/-- State of `IdealAvailSys ℓ`: `ReleaseState × KeyAbortState (Bits ℓ)`. -/
abbrev IdealAvailState (ℓ : ℕ) : Type := ReleaseState × KeyAbortState (Bits ℓ)

/-- Advance `ReleaseState × KeyAbortState` on one benign `Flush`. -/
def flushIdealAvail (s : IdealAvailState ℓ) : IdealAvailState ℓ :=
  let (seen, fLook) := s.2.toFlags.look
  let (st', fireBob, fireAlice) := releaseStep s.1 seen
  let f1 := if fireBob then fLook.toBob true else fLook
  let f2 := if fireAlice then f1.toAlice true else f1
  (st', KeyAbortState.ofPair s.2.key f2)

/-- Flat ideal benign system: `KEY_ABORT (Bits ℓ)` with `releaseKey (Bits ℓ)` fused on `E`. -/
abbrev IdealAvailSys (ℓ : ℕ) : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := IdealAvailState ℓ
  canS := inferInstance
  Q := 𝟙_ QSys
  init := .draw (Bits ℓ) inferInstance inferInstance inferInstance fun k =>
    .pure ({}, KeyAbortState.ofPair k {})
  handle
    | .inl (.inl .Start), _, (st, ks) => .pure ((), (st, { ks with startedA := true, newStartA := true }))
    | .inl (.inl .Get), _, (st, ks) =>
      if !ks.startedA then .pure (none, (st, ks))
      else .pure (match ks.forA with | some true => some ks.key | _ => none, (st, { ks with newGetA := true }))
    | .inl (.inr .Start), _, (st, ks) => .pure ((), (st, { ks with startedB := true, newStartB := true }))
    | .inl (.inr .Get), _, (st, ks) =>
      if !ks.startedB then .pure (none, (st, ks))
      else .pure (match ks.forB with | some true => some ks.key | _ => none, (st, { ks with newGetB := true }))
    | .inr .Flush, _, s => .pure ((), flushIdealAvail s)

private def idealAvailCInit (ℓ : ℕ) :
    Eff (CIface.empty (C := QSys))
      (Vals [RegTy.of (C := QSys) ReleaseState, RegTy.of (C := QSys) (Bits ℓ), RegTy.of (C := QSys) KeyFlags]) :=
  Eff.draw (Bits ℓ) fun k => Eff.pure ({}, k, {}, ())

private def idealAvailCHandler (ℓ : ℕ) :
    CIface.Handler (CIface.empty (C := QSys))
      ((KEY_ABORT.H (C := QSys) (Bits ℓ)).sum (releaseKey.out (C := QSys) (Bits ℓ)))
      [RegTy.of (C := QSys) ReleaseState, RegTy.of (C := QSys) (Bits ℓ), RegTy.of (C := QSys) KeyFlags]
  | .inl (.inl .Start), _, (st, k, f, ()) => Eff.pure ((), (st, k, f.startA, ()))
  | .inl (.inl .Get), _, (st, k, f, ()) =>
    let (ok, f') := f.getA
    Eff.pure (if ok then some k else none, (st, k, f', ()))
  | .inl (.inr .Start), _, (st, k, f, ()) => Eff.pure ((), (st, k, f.startB, ()))
  | .inl (.inr .Get), _, (st, k, f, ()) =>
    let (ok, f') := f.getB
    Eff.pure (if ok then some k else none, (st, k, f', ()))
  | .inr .Flush, _, (st, k, f, ()) =>
    let (seen, fLook) := f.look
    let (st', fireBob, fireAlice) := releaseStep st seen
    let f1 := if fireBob then fLook.toBob true else fLook
    let f2 := if fireAlice then f1.toAlice true else f1
    Eff.pure ((), (st', k, f2, ()))

private theorem idealAvailC_q_eq (ℓ : ℕ) :
    ((KEY_ABORT (C := QSys) (Bits ℓ)).comp
      (AC.Converter.parR (KEY_ABORT.H (C := QSys) (Bits ℓ)).iface
        (releaseKey (C := QSys) (Bits ℓ)))).q =
    (CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))).toConv.q := by
  apply Eq.trans; · fuse_q [KEY_ABORT, releaseKey]
  rw [ACLang.fuse_unsum_q]
  have hRelEq :
      ((KEY_ABORT.H (C := QSys) (Bits ℓ)).sumRelabel (releaseKey.out (C := QSys) (Bits ℓ))).comp
        ((AC.Relabel.id (KEY_ABORT.H (C := QSys) (Bits ℓ)).iface).sum
          (AC.Relabel.id (releaseKey.out (C := QSys) (Bits ℓ)).iface)) =
      (KEY_ABORT.H (C := QSys) (Bits ℓ)).sumRelabel (releaseKey.out (C := QSys) (Bits ℓ)) := by
    dsimp only [AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id]
    congr 1; funext j; rcases j with h | f <;> rfl
  rw [hRelEq]
  apply congrArg (· ≫ _)
  rw [AC.Converter.q_eq_q]
  refine (_root_.ACClassical.res_equiv_of_coupling _ _ _ _
    (fun v => PMF.pure v) (fun v => PMF.pure v) ?_ ?_ ?_ ?_).symm
  · simp [idealAvailCInit]
  · intro j q v
    rcases v with ⟨st, k, f, ⟨⟩⟩
    split_port j <;>
      fused_simp [idealAvailCHandler, KEY_ABORT.handler.eq_def, releaseKey.handler.eq_def]
  · simp [idealAvailCInit, Eff.stackInit, Vals.append, KEY_ABORT.init, releaseKey.init, PMF.map,
      Function.comp_def]
  · intro j q v
    rcases v with ⟨st, k, f, ⟨⟩⟩
    split_port j <;>
      fused_simp [idealAvailCHandler, KEY_ABORT.handler.eq_def, releaseKey.handler.eq_def]
    · rcases hl : f.look with ⟨seen, fLook⟩
      rcases hs : releaseStep st seen with ⟨st', b, a⟩
      cases b <;> cases a <;>
        fused_simp [KEY_ABORT.handler.eq_def, hl, hs]

private def idealAvailToClassical (ℓ : ℕ) :
    AC.Resource.Hom (IdealAvailSys ℓ).res
      ((HSystem.ofClassical (idealAvailCInit ℓ) (idealAvailCHandler ℓ)).relabel
        (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) (Bits ℓ))
          (releaseKey.out (C := QSys) (Bits ℓ)))).res :=
  let R₂ := (HSystem.ofClassical (idealAvailCInit ℓ) (idealAvailCHandler ℓ)).relabel
      (qRelabelOfCIfaceSum (KEY_ABORT.H (C := QSys) (Bits ℓ))
        (releaseKey.out (C := QSys) (Bits ℓ)))
  letI := R₂.canS
  HSystem.hom_of_ports (IdealAvailSys ℓ) R₂
    (fun s => writeP (C := QSys) (s.1, s.2.key, s.2.toFlags, ()) (𝟙_ QSys))
    (by
      simp [IdealAvailSys, R₂, idealAvailCInit, HSystem.initM, HSystem.relabel,
        HSystem.ofClassical, KeyAbortState.ofPair, KeyAbortState.toFlags, HProg.ofEffEmpty,
        -Eff.pure_eq])
    (by
      intro j q s
      rcases s with ⟨st, ⟨k, stA, stB, fA, fB, nSA, nGA, nSB, nGB⟩⟩
      rcases j with (a | b) | f
      · cases a
        · rw [R₂.step_written (.inl (.inl .Start)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.startA, HProg.ofEffEmpty,
            HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inl .Get)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          cases stA
          · simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getA, HProg.ofEffEmpty,
              HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
          · cases fA with
            | none =>
              simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getA, HProg.ofEffEmpty,
                HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
            | some b =>
              cases b <;>
                simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getA, HProg.ofEffEmpty,
                  HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
      · cases b
        · rw [R₂.step_written (.inl (.inr .Start)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.startB, HProg.ofEffEmpty,
            HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
        · rw [R₂.step_written (.inl (.inr .Get)) q (st, k, _, ())]
          dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum]
          cases stB
          · simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getB, HProg.ofEffEmpty,
              HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
          · cases fB with
            | none =>
              simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getB, HProg.ofEffEmpty,
                HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
            | some b =>
              cases b <;>
                simp [idealAvailCHandler, KeyAbortState.toFlags, KeyFlags.getB, HProg.ofEffEmpty,
                  HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq]
      · cases f
        rw [R₂.step_written (.inr .Flush) q (st, k, _, ())]
        dsimp only [IdealAvailSys, R₂, HSystem.relabel, HSystem.ofClassical, qRelabelOfCIfaceSum,
          flushIdealAvail]
        simp [idealAvailCHandler, KeyAbortState.ofPair, KeyAbortState.toFlags, HProg.ofEffEmpty,
          HProg.bind, HProg.eval_map, HProg.eval_pure, eqToHom_refl, -Eff.pure_eq])

/-- Exact observation equality between the categorical ideal benign world
`KEY_ABORT (Bits ℓ) ; (id ‖ releaseKey (Bits ℓ))` and the flat `HSystem` `IdealAvailSys ℓ`. -/
theorem obs_idealAvail_eq (ℓ : ℕ) (D : AC.Distinguisher (AvailIface ℓ)) :
    AC.obs (((KEY_ABORT (C := QSys) (Bits ℓ)).comp
        (AC.Converter.parR (KeyH ℓ).iface (releaseKey (C := QSys) (Bits ℓ)))).comp D) =
      (AC.attach D ((IdealAvailSys ℓ).res.restrict (availRel ℓ))).obs := by
  have heq : ((KEY_ABORT (C := QSys) (Bits ℓ)).comp
        (AC.Converter.parR (KeyH ℓ).iface (releaseKey (C := QSys) (Bits ℓ)))) ≈
      (CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))).toConv :=
    AC.Converter.q_eq_q.mp (idealAvailC_q_eq ℓ)
  have hobs1 : AC.obs (((KEY_ABORT (C := QSys) (Bits ℓ)).comp
        (AC.Converter.parR (KeyH ℓ).iface (releaseKey (C := QSys) (Bits ℓ)))).comp D) =
      AC.obs ((CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))).toConv.comp D) :=
    AC.resource_equiv_iff.mp heq D
  rw [hobs1, AC.obs_comp]
  let hFlat : AC.Resource.Hom ((IdealAvailSys ℓ).res.restrict (availRel ℓ))
      (CIface.unsum ((idealAvailCHandler ℓ).res (idealAvailCInit ℓ))) :=
    ((AC.restrictCongrIso _ (sumFlatRel (AC.Relabel.id _) (AC.Relabel.id _))
        (fun j => by rcases j with h | f <;> rfl) _).toHom).comp
      (((idealAvailToClassical ℓ).restrict _).comp
        (ofClassicalHEHom (idealAvailCInit ℓ) (idealAvailCHandler ℓ)))
  exact (hFlat.under D).obs_eq.symm

end

end ACBB84.KeyHsys
