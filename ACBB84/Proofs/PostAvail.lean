/-
# Stage S4: Availability within `honestAbort n m k` (`post_available`)

Proves the availability half of `post_secure.statement`: when nobody attacks (the assumed
resources are blocked by `forwardM`, `deliver`, `deliverR` + `post_secure.adapter`, and `KEY ℓ`
is blocked by `release ℓ`), the real and ideal worlds are within `honestAbort n m k` for every
quantum distinguisher:

1. **Relay collapse of benign blockers**: `forwardM`, `deliver`, `deliverR` are single-port `Unit`
   relays (`unitRelay_equiv`), so `βR ≈ (relay allFlushRel).comp post_secure.adapter`.
2. **Fusion onto `RUN .real`**: `PostRun.obs_real_eq_run` + `post_secure.adapter` reduces the real
   benign world to the 5-port flat system `AvailReal` (`A.{Start,Get}, B.{Start,Get}, Flush`).
3. **Bridge 4a (`AvailMid false ⟶ AvailReal`, 0 error)**: classical `AvailMid` (`Q = 𝟙_ QSys`)
   simulates `AvailReal` via `HSystem.homOn_of_ports`, using `prepBB84_measBB84_case`,
   `hash_offset_injective` (`solveOffset`), `honest_keys_agree`, and `honest_abort_iff`.
4. **Bridge 4b (`AvailMid false ≈[honestAbort n m k] AvailMid true`)**: `dist_le_of_bad_switch`
   with `Bad s := (agree s.θ s.θ').length < m + k` and constant `V s := if Bad s then 1 else 0`.
5. **Bridge 4c (`besideR (release.hsys ℓ) (KEY.hsys ℓ) ⟶ AvailMid true`, 0 error)**: exact
   classical simulation via `HSystem.homOn_of_ports`.
-/
import ACBB84.Proofs.PostRun
import ACBB84.Proofs.PostCorrect
import ACBB84.Proofs.KeyHsys

open AcSpec ACLang ACStd ACQKD ACQuantum ACQuantum.BB84 ACQuantum.QSys ACQuantum.Route
open ACBB84.Proofs ACBB84.PostRun ACBB84.PostCorrect ACBB84.KeyHsys
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap
open scoped ComplexOrder

namespace ACBB84.PostAvail

noncomputable section

local instance instDecEqBits (n : ℕ) : DecidableEq (Bits n) :=
  fun a b => Fintype.decidablePiFintype a b

/-! ## Honest BB84 measurement (re-exported from `ACQuantum.BB84`) -/

export ACQuantum.BB84 (prepBB84_measBB84_case)

/-! ## Step 1: Collapse `forwardM`, `deliver`, `deliverR` to relays -/

section BlockerRelays

private theorem reg_eq_of_eq {X Y : Type} [CanHold QSys X] [CanHold QSys Y] (h : X = Y) :
    AC.reg QSys X = AC.reg QSys Y := by
  subst h; rfl

private theorem packQ_eq_reg_unit {X : Type} [CanHold QSys X] {q : Option QSys}
    (hX : X = Unit) (hq : q = none) :
    AC.reg QSys Unit = packQ (C := QSys) X q := by
  subst hX; subst hq; rfl

private theorem case_eq_unit {X : Type} [CanHold QSys X] (hX : X = Unit)
    {A L Rc D : QSys} (f : A ⟶ L ⊗ (AC.reg QSys X ⊗ Rc)) (k : X → (L ⊗ Rc ⟶ D)) :
    AC.Register.case f k =
      f ≫ (L ◁ (((eqToHom (reg_eq_of_eq hX) ≫ regUnitIso.hom) ▷ Rc) ≫ (λ_ Rc).hom)) ≫
        k (cast hX.symm ()) := by
  subst hX
  simpa only [eqToHom_refl, Category.id_comp, cast_eq] using case_unit f k

private theorem point_cast_unit {X : Type} [CanHold QSys X] (hX : X = Unit) :
    AC.Register.point (C := QSys) (cast hX.symm ()) =
      AC.Register.point (C := QSys) () ≫ eqToHom (reg_eq_of_eq hX.symm) := by
  subst hX; simp

/-- Collapse of a single-ask `Unit ↦ Unit` `HProg` body run against any resource `R`. -/
private theorem run_unit_single_ask {I : QIface QSys}
    (i₀ : I.Port) (hIQ : I.Q i₀ = Unit) (hIqIn : I.qIn i₀ = none)
    (hIA : I.A i₀ = Unit) (hIqOut : I.qOut i₀ = none)
    (pre₀ : 𝟙_ QSys ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys)
    (pre : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ I.qInObj i₀)
    (post₁ : 𝟙_ QSys ⊗ I.qOutObj i₀ ⟶ 𝟙_ QSys)
    (post₂ : 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ 𝟙_ QSys)
    (R : AC.Resource I.iface) :
    letI := I.canQ i₀
    letI := I.canA i₀
    let hIn : AC.reg QSys Unit = I.iface.In i₀ := packQ_eq_reg_unit hIQ hIqIn
    let hOut : AC.reg QSys Unit = I.iface.Out i₀ := packQ_eq_reg_unit hIA hIqOut
    let p : HProg I (𝟙_ QSys ⊗ 𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) (Unit × Unit) :=
      HProg.map pre₀ <|
        HProg.ask (Q₂ := 𝟙_ QSys) i₀ (cast hIQ.symm ()) pre
          (fun _ => HProg.map post₁ (HProg.map post₂ (HProg.pure ((), ()))))
    (AC.reg QSys Unit ◁ writeP (C := QSys) () (𝟙_ QSys)) ▷ R.State ≫
      AC.run R (AC.Prog.case Unit (𝟙_ QSys) (𝟙_ QSys ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys))
        (((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv)
        (fun _ => AC.Prog.case Unit (𝟙_ QSys) (𝟙_ QSys) (λ_ _).hom
          (fun _ => p.toProg (fun r => writeQ r.1 none ⊗ₘ writeP r.2 (𝟙_ QSys))))) =
    AC.run R (.call i₀ (𝟙_ QSys) ((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom hIn ≫ (λ_ _).inv)
      (.ret ((λ_ _).hom ≫ eqToHom hOut.symm ≫ (ρ_ (AC.reg QSys Unit)).inv))) ≫
      (AC.reg QSys Unit ◁ writeP (C := QSys) () (𝟙_ QSys)) ▷ R.State := by
  let _ := I.canQ i₀
  let _ := I.canA i₀
  intro hIn hOut p
  -- Every `AC.Prog.case Unit` collapses via `case_unit`, leaving just `R.step i₀` conjugated by
  -- `Unit` isomorphisms (`regUnitIso`, `writePUnitIso`) which cancel identically!
  simp only [AC.run, HProg.toProg, HProg.toProgK, AC.Prog.precomp, p, writeQ_none, writeP,
    case_unit, Category.assoc]
  have hpre :
      ((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ▷ R.State) ≫
        ((((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
        (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
        (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
        (α_ (𝟙_ QSys) _ R.State).inv ≫ ((λ_ _).hom ▷ R.State) ≫
        (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
        (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
        (α_ (𝟙_ QSys) _ R.State).inv ≫
        ((pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) ≫
        (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom =
      (((ρ_ (AC.reg QSys Unit)).hom ≫ eqToHom hIn ≫ (λ_ (I.iface.In i₀)).inv) ▷ R.State) ≫
        (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom := by
    have hunit : ∀ (f g : AC.reg QSys Unit ⊗ 𝟙_ QSys ⟶ 𝟙_ QSys ⊗ I.iface.In i₀),
        f ▷ R.State ≫ (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom =
          g ▷ R.State ≫ (α_ (𝟙_ QSys) (I.iface.In i₀) R.State).hom := by
      intro f g
      have hfg : f = g := by
        let eCod : 𝟙_ QSys ⊗ I.iface.In i₀ ≅ 𝟙_ QSys :=
          (λ_ (I.iface.In i₀)).trans ((eqToIso hIn.symm).trans regUnitIso)
        have h1 : f ≫ eCod.hom = g ≫ eCod.hom :=
          (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
        exact (cancel_mono eCod.hom).mp h1
      rw [hfg]
    have hL :
        ((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ▷ R.State) ≫
          ((((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
            (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv) ▷ R.State) ≫
          (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          (α_ (𝟙_ QSys) _ R.State).inv ≫ ((λ_ _).hom ▷ R.State) ≫
          (α_ (𝟙_ QSys) _ R.State).hom ≫ (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) _ R.State).hom) ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          (α_ (𝟙_ QSys) _ R.State).inv ≫
          ((pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) =
        (((AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys))) ≫
          ((packQIso Unit none).hom ▷ (AC.reg QSys Unit ⊗ 𝟙_ QSys)) ≫
          (α_ (AC.reg QSys Unit) (𝟙_ QSys) (AC.reg QSys Unit ⊗ 𝟙_ QSys)).hom ≫ (λ_ _).inv ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫ (λ_ _).hom ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ _) ≫ (λ_ _).hom)) ≫
          pre₀ ≫ pre ≫ (𝟙_ QSys ◁ writeQ (cast hIQ.symm ()) (I.qIn i₀))) ▷ R.State) := by
      have hmid : ∀ (X : QSys),
          (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ X) R.State).hom ≫
            (𝟙_ QSys ◁ (α_ (AC.reg QSys Unit) X R.State).hom) ≫
            (𝟙_ QSys ◁ ((regUnitIso.hom ▷ (X ⊗ R.State)) ≫ (λ_ (X ⊗ R.State)).hom)) ≫
            (α_ (𝟙_ QSys) X R.State).inv =
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ X) ≫ (λ_ X).hom)) ▷ R.State := by
        intro X
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (α_ (AC.reg QSys Unit) X R.State).hom,
          ← associator_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc]
        have h1 : (α_ (𝟙_ QSys) (AC.reg QSys Unit ⊗ X) R.State).hom ≫
            (𝟙_ QSys ◁ (regUnitIso.hom ▷ X ▷ R.State)) =
            ((𝟙_ QSys ◁ (regUnitIso.hom ▷ X)) ▷ R.State) ≫ (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ X) R.State).hom := by
          rw [associator_naturality_middle]
        rw [reassoc_of% h1]
        congr 1; monoidal
      rw [reassoc_of% (hmid _), reassoc_of% (hmid _)]
      simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% hL]
    exact hunit _ _
  have hpost :
      (α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom)) ≫
        (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State) ≫
          (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv ≫
        ((post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) =
      (α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫
        (((λ_ (I.iface.Out i₀)).hom ≫ eqToHom hOut.symm ≫ (ρ_ (AC.reg QSys Unit)).inv ≫
          (AC.reg QSys Unit ◁ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) := by
    have hR :
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ▷ R.State) ≫
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
          (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom)) ≫
        (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State) ≫
          (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv ≫
        ((post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) =
        (((𝟙_ QSys ◁ (packQIso (I.A i₀) (I.qOut i₀)).hom) ≫
          (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀) ≫ (λ_ (I.qOutObj i₀)).hom)) ≫
          post₁ ≫ post₂ ≫
          (AC.Register.point () ⊗ₘ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys)))) ▷ R.State) := by
      have hmid :
          (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
            (𝟙_ QSys ◁ (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom) ≫
            (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ (I.qOutObj i₀ ⊗ R.State)) ≫
              (λ_ (I.qOutObj i₀ ⊗ R.State)).hom)) ≫
            (α_ (𝟙_ QSys) (I.qOutObj i₀) R.State).inv =
          (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀) ≫
            (λ_ (I.qOutObj i₀)).hom)) ▷ R.State := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (α_ (AC.reg QSys (I.A i₀)) (I.qOutObj i₀) R.State).hom,
          ← associator_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc]
        have h1 : (α_ (𝟙_ QSys) (AC.reg QSys (I.A i₀) ⊗ I.qOutObj i₀) R.State).hom ≫
            (𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀ ▷ R.State)) =
            ((𝟙_ QSys ◁ ((eqToHom (reg_eq_of_eq hIA) ≫ regUnitIso.hom) ▷ I.qOutObj i₀)) ▷ R.State) ≫
            (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ I.qOutObj i₀) R.State).hom := by
          rw [associator_naturality_middle]
        rw [reassoc_of% h1, comp_whiskerRight]
        monoidal
      simp only [Category.assoc]
      rw [reassoc_of% hmid]
      simp only [comp_whiskerRight, Category.assoc]
    have hunit2 : ∀ (f g : 𝟙_ QSys ⊗ I.iface.Out i₀ ⟶ AC.reg QSys Unit ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys)),
        f = g := by
      intro f g
      let eCod : AC.reg QSys Unit ⊗ (AC.reg QSys Unit ⊗ 𝟙_ QSys) ≅ 𝟙_ QSys :=
        (AC.reg QSys Unit ◁ᵢ ((ρ_ (AC.reg QSys Unit)).trans regUnitIso)).trans
          ((ρ_ (AC.reg QSys Unit)).trans regUnitIso)
      exact (cancel_mono eCod.hom).mp
        ((AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm)
    simp only [Category.assoc] at hR ⊢
    rw [hR]
    exact congrArg ((α_ (𝟙_ QSys) (I.iface.Out i₀) R.State).inv ≫ ·)
      (congrArg (· ▷ R.State) (hunit2 _ _))
  rw [case_eq_unit hIA]
  simp only [Category.assoc]
  rw [reassoc_of% hpre]
  simp only [comp_whiskerRight, Category.assoc] at hpost ⊢
  rw [hpost]

/-- Relabelling for `forwardM n`: `.Flush ↦ .Pass`. -/
noncomputable def forwardMRel (n : ℕ) : AC.Relabel (QMEAS.E n).iface (forwardM.out n).iface where
  f | .Flush => .Pass
  hIn | .Flush => rfl
  hOut | .Flush => rfl

theorem forwardM_equiv_relay (n : ℕ) :
    AC.Converter.relay (forwardMRel n) ≈ forwardM n := by
  refine (AC.Converter.Hom.mk (α := AC.Converter.relay (forwardMRel n)) (β := forwardM n)
    (h := (forwardM.hsys n).initM) (init := Category.id_comp _) (answer := fun R j => ?_)).equiv
  cases j
  have hInit : (forwardM.hsys n).initM = writeP (C := QSys) () (𝟙_ QSys) := by
    simp only [HSystem.initM, forwardM.hsys, forwardM.init_eq, HProg.eval_pure]
  rw [hInit]
  dsimp only [forwardM, HSystem.conv, HSystem.answer, forwardM.hsys, AC.Converter.relay, forwardMRel]
  rw [forwardM.handle_out_Flush_eq]
  exact (run_unit_single_ask (I := QMEAS.E n) .Pass rfl rfl rfl rfl _ _ _ _ R).symm

end BlockerRelays

/-! ## Step 2: `AvailReal` and `AvailMid` flat systems -/

section Systems

variable (n m k ℓ t : ℕ)

/-- Real benign system: `RUN .real` with Eve's ports replaced by a single `Flush` calling
`qm.Pass`, `ab.Deliver`, `ba.Deliver`, `vb.Deliver` in sequence. -/
def availRealHandle (n m k ℓ t : ℕ) :
    (j : (AvailI ℓ).Port) → (AvailI ℓ).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((AvailI ℓ).qInObj j ⊗ Qubits n)
      ((AvailI ℓ).qOutObj j ⊗ Qubits n)
      ((AvailI ℓ).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), q, s => runHandle .real n m k ℓ t (.inl (.inl .Start)) q s
  | .inl (.inl .Get), q, s => runHandle .real n m k ℓ t (.inl (.inl .Get)) q s
  | .inl (.inr .Start), q, s => runHandle .real n m k ℓ t (.inl (.inr .Start)) q s
  | .inl (.inr .Get), q, s => runHandle .real n m k ℓ t (.inl (.inr .Get)) q s
  | .inr releaseKey.out.Tag.Flush, _, s =>
      if s.aliceSent && !s.taken && !s.ready then
        .map (𝟙_ QSys ◁ (AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ)) <|
          .pure ((), { s with
            taken := true, ready := true,
            abDelivered := s.abDelivered || s.answered,
            baDelivered := s.baDelivered || s.measured,
            vbDelivered := s.vbDelivered || s.judged })
      else
        .pure ((), { s with
          abDelivered := s.abDelivered || s.answered,
          baDelivered := s.baDelivered || s.measured,
          vbDelivered := s.vbDelivered || s.judged })

abbrev AvailReal (n m k ℓ t : ℕ) : HSystem (QIface.empty (C := QSys)) (AvailI ℓ) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n
  init := runInit n m k ℓ t
  handle := availRealHandle n m k ℓ t

end Systems

/-! ## Step 3: Real benign world equals `AvailReal` (`obs_avail_real`) -/

section RealToAvailReal

variable (n m k ℓ t : ℕ)

/-- Combined real blocking converter `βR` in `post_secure.statement`. -/
abbrev postBetaR : AC.Converter (EPostIface n m k ℓ t) (releaseKey.out (C := QSys) (Bits ℓ)).iface :=
  ((forwardM n).par ((deliver1 (C := QSys) (AliceMsg n m k ℓ t)).par
    ((deliver1BA (C := QSys) (BobMsg n)).par (deliver1BA (C := QSys) Bool)))).comp (post_secure.zeta n m k ℓ t)

/-- The 4-port relabelling from `EPostIface` to the adapter's inside interface, sending the 4
`Flush` ports to `qm.Pass`, `ab.Deliver`, `ba.Deliver`, `vb.Deliver`. -/
def allFlushRel : AC.Relabel (EPostIface n m k ℓ t)
    ((forwardM.out n).iface ⊕ᵢ ((deliver1.out (C := QSys) (AliceMsg n m k ℓ t)).iface ⊕ᵢ
      ((deliver1BA.out (C := QSys) (BobMsg n)).iface ⊕ᵢ (deliver1BA.out (C := QSys) Bool).iface))) :=
  (forwardMRel n).sum ((deliver1Rel (AliceMsg n m k ℓ t)).sum
    ((deliver1BARel (BobMsg n)).sum (deliver1BARel Bool)))

theorem postBetaR_equiv :
    postBetaR n m k ℓ t ≈
      (AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t) := by
  have hpar_relay : ∀ {P₁ Q₁ P₂ Q₂ : AC.Interface QSys} (m₁ : AC.Relabel P₁ Q₁) (m₂ : AC.Relabel P₂ Q₂),
      AC.Converter.relay (m₁.sum m₂) ≈ (AC.Converter.relay m₁).par (AC.Converter.relay m₂) := by
    intro P₁ Q₁ P₂ Q₂ m₁ m₂
    refine AC.Converter.q_eq_q.mp ?_
    rw [AC.Converter.q_par, MonoidalCategory.tensorHom_def, AC.q_parL_relay, AC.q_parR_relay, AC.q_relay_comp]
    exact AC.q_relay_congr fun j => by cases j <;> rfl
  have h1 : AC.Converter.relay (allFlushRel n m k ℓ t) ≈
      (AC.Converter.relay (forwardMRel n)).par
        ((AC.Converter.relay (deliver1Rel (AliceMsg n m k ℓ t))).par
          ((AC.Converter.relay (deliver1BARel (BobMsg n))).par
            (AC.Converter.relay (deliver1BARel Bool)))) :=
    (hpar_relay _ _).trans
      ((AC.Converter.Equiv.refl _).par
        ((hpar_relay _ _).trans
          ((AC.Converter.Equiv.refl _).par (hpar_relay _ _))))
  have hpar : (AC.Converter.relay (forwardMRel n)).par
        ((AC.Converter.relay (deliver1Rel (AliceMsg n m k ℓ t))).par
          ((AC.Converter.relay (deliver1BARel (BobMsg n))).par
            (AC.Converter.relay (deliver1BARel Bool)))) ≈
      (forwardM n).par ((deliver1 (C := QSys) (AliceMsg n m k ℓ t)).par
        ((deliver1BA (C := QSys) (BobMsg n)).par (deliver1BA (C := QSys) Bool))) :=
    (forwardM_equiv_relay n).par
      ((deliver1_equiv_relay (AliceMsg n m k ℓ t)).par
        ((deliver1BA_equiv_relay (BobMsg n)).par (deliver1BA_equiv_relay Bool)))
  exact (h1.trans hpar).symm.comp_left (post_secure.zeta n m k ℓ t)

/-- Stepping `RUN .real` sequentially through `qm.Pass`, `ab.Deliver`, `ba.Deliver`, `vb.Deliver`
equals `AvailReal`'s `Flush` step. -/
private theorem run_four_flushes_eq_availReal :
    let R := (RUN .real n m k ℓ t).res
    let S := R.State
    let passS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inl .Pass)) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let abS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inr (.inl .Deliver))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let baS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inr (.inr (.inl .Deliver)))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    let vbS : S ⟶ S := (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
      R.step (.inr (.inr (.inr (.inr .Deliver)))) ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom
    ((regUnitIso.hom ▷ S) ≫ (λ_ S).hom ≫ passS ≫ abS ≫ baS ≫ vbS ≫
      (λ_ S).inv ≫ (AC.Register.point () ▷ S)) =
      (AvailReal n m k ℓ t).stepM (.inr releaseKey.out.Tag.Flush) := by
  intro R S passS abS baS vbS
  refine step_written_ext (C := QSys) (q := none) (Qubits n) _ _ _ ?_ ?_ ?_ ?_ fun q s => ?_
  · have hpin : pinQ (C := QSys) Unit none = 𝟙 (AC.reg QSys Unit) := by
      unfold pinQ pinReg readP packQIso
      rw [case_unit]
      simp only [Iso.symm_hom, Iso.symm_inv, writeP, Category.assoc]
      have h1 : (ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
          (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
          (λ_ (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫
          (ρ_ (AC.reg QSys Unit)).hom = regUnitIso.hom ≫ regUnitIso.inv := by
        have e : regUnitIso.hom ≫ regUnitIso.inv = 𝟙 (AC.reg QSys Unit) := regUnitIso.hom_inv_id
        have hdisc : ∀ f g : AC.reg QSys Unit ⟶ 𝟙_ QSys, f = g := fun _ _ =>
          (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm
        calc _ = ((ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
              (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
              (λ_ (𝟙_ QSys)).hom) ≫
              ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom) := by
                simp only [Category.assoc]
          _ = regUnitIso.hom ≫ ((λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom) := by
                rw [hdisc ((ρ_ (AC.reg QSys Unit)).inv ≫ (λ_ (AC.reg QSys Unit ⊗ 𝟙_ QSys)).inv ≫
                  (𝟙_ QSys ◁ ((regUnitIso.hom ▷ 𝟙_ QSys) ≫ (λ_ (𝟙_ QSys)).hom)) ≫
                  (λ_ (𝟙_ QSys)).hom) regUnitIso.hom]
          _ = regUnitIso.hom ≫ regUnitIso.inv := by
                congr 1
                have h2 : (λ_ (𝟙_ QSys)).inv ≫ (AC.Register.point () ▷ 𝟙_ QSys) ≫ (ρ_ (AC.reg QSys Unit)).hom =
                    AC.Register.point () := by
                  rw [rightUnitor_naturality, ← MonoidalCategory.unitors_equal]; simp
                exact h2
      rw [h1, regUnitIso.hom_inv_id]
    rw [hpin, id_whiskerRight, Category.id_comp]
  · exact (AvailReal n m k ℓ t).pin_in_step (.inr .Flush)
  · dsimp only [packQ]
    have hp : pinReg (RunState n m k ℓ t) (Qubits n) ≫ passS = passS := by
      dsimp only [passS, S, R, HSystem.res]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        reassoc_of% ((RUN .real n m k ℓ t).pin_step (.inr (.inl .Pass)))]
    have hcomp : ((AC.reg QSys Unit ◁ pinReg (RunState n m k ℓ t) (Qubits n)) ≫
        (regUnitIso.hom ▷ S)) = (regUnitIso.hom ▷ S) ≫ (𝟙_ QSys ◁ pinReg _ _) := by
      rw [whisker_exchange]
    rw [reassoc_of% hcomp, leftUnitor_naturality_assoc, reassoc_of% hp]
  · exact (AvailReal n m k ℓ t).pin_step (.inr .Flush)
  · cases q
    rw [(AvailReal n m k ℓ t).step_written (.inr .Flush) () s]
    have hstep1 : ∀ (step : AC.reg QSys Unit ⊗ S ⟶ AC.reg QSys Unit ⊗ S)
        (s₀ : RunState n m k ℓ t) (f : Qubits n ⟶ Qubits n) (s₁ : RunState n m k ℓ t),
        (writeQ (C := QSys) () none ⊗ₘ writeP s₀ (Qubits n)) ≫ step =
          ((𝟙_ QSys ◁ f) ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₁ (Qubits n))) →
        writeP s₀ (Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) ≫
          step ≫ (regUnitIso.hom ▷ S) ≫ (λ_ S).hom =
          f ≫ writeP s₁ (Qubits n) := by
      intro step s₀ f s₁ heq
      have hl : writeP s₀ (Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) =
          (λ_ (Qubits n)).inv ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₀ (Qubits n)) := by
        dsimp only [S, R, HSystem.res]
        simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
      rw [reassoc_of% hl, reassoc_of% heq]
      simp only [writeQ_none, MonoidalCategory.tensorHom_def, Category.assoc]
      have hr : (AC.Register.point () ▷ Qubits n) ≫ (AC.reg QSys Unit ◁ writeP s₁ (Qubits n)) ≫
          (regUnitIso.hom ▷ S) ≫ (λ_ S).hom = (λ_ (Qubits n)).hom ≫ writeP s₁ (Qubits n) := by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
        change (𝟙_ QSys ◁ writeP s₁ (Qubits n)) ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ S) ≫
          (λ_ S).hom = _
        rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, leftUnitor_naturality]
      dsimp only [packQ]
      rw [hr, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    have hpass : writeP s (Qubits n) ≫ passS =
        if s.aliceSent && !s.taken && !s.ready then
          (AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ) ≫
            writeP { s with taken := true, ready := true } (Qubits n)
        else writeP s (Qubits n) := by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inl .Pass)) () s
      dsimp only [RUN, runHandle] at h
      split_ifs with hc
      · simp only [hc, ↓reduceIte, HProg.eval_map, HProg.eval_pure] at h
        have hf : (λ_ (Qubits n)).hom ≫ AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ ≫
            (λ_ (Qubits n)).inv = 𝟙_ QSys ◁ (AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ) := by
          rw [← Category.assoc (AC.Affine.discard _), ← leftUnitor_naturality_assoc,
            Iso.hom_inv_id, Category.comp_id]
        rw [hf] at h
        exact hstep1 (R.step (.inr (.inl .Pass))) s _ _ h
      · simp only [hc] at h
        have h' := hstep1 (R.step (.inr (.inl .Pass))) s (𝟙 _) s (by
          rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
        rwa [Category.id_comp] at h'
    have hab : ∀ s₀, writeP s₀ (Qubits n) ≫ abS =
        writeP { s₀ with abDelivered := s₀.abDelivered || s₀.answered } (Qubits n) := fun s₀ => by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inr (.inl .Deliver))) () s₀
      dsimp only [RUN, runHandle] at h
      simp only [HProg.eval_pure] at h
      have h' := hstep1 (R.step (.inr (.inr (.inl .Deliver)))) s₀ (𝟙 _) _ (by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
      rwa [Category.id_comp] at h'
    have hba : ∀ s₀, writeP s₀ (Qubits n) ≫ baS =
        writeP { s₀ with baDelivered := s₀.baDelivered || s₀.measured } (Qubits n) := fun s₀ => by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inr (.inr (.inl .Deliver)))) () s₀
      dsimp only [RUN, runHandle] at h
      simp only [HProg.eval_pure] at h
      have h' := hstep1 (R.step (.inr (.inr (.inr (.inl .Deliver))))) s₀ (𝟙 _) _ (by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
      rwa [Category.id_comp] at h'
    have hvb : ∀ s₀, writeP s₀ (Qubits n) ≫ vbS =
        writeP { s₀ with vbDelivered := s₀.vbDelivered || s₀.judged } (Qubits n) := fun s₀ => by
      have h := (RUN .real n m k ℓ t).step_written (.inr (.inr (.inr (.inr .Deliver)))) () s₀
      dsimp only [RUN, runHandle] at h
      simp only [HProg.eval_pure] at h
      have h' := hstep1 (R.step (.inr (.inr (.inr (.inr .Deliver))))) s₀ (𝟙 _) _ (by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; exact h)
      rwa [Category.id_comp] at h'
    have hpreW : (writeQ (C := QSys) () none ⊗ₘ writeP s (Qubits n)) ≫
        (regUnitIso.hom ▷ S) ≫ (λ_ S).hom = (λ_ (Qubits n)).hom ≫ writeP s (Qubits n) := by
      dsimp only [S, R, HSystem.res]
      simp only [writeQ_none, MonoidalCategory.tensorHom_def, Category.assoc]
      rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
      change (𝟙_ QSys ◁ writeP s (Qubits n)) ≫ ((regUnitIso.inv ≫ regUnitIso.hom) ▷ S) ≫
        (λ_ _).hom = _
      rw [regUnitIso.inv_hom_id, id_whiskerRight, Category.id_comp, leftUnitor_naturality]
    have hpostW : ∀ s₁, writeP s₁ (Qubits n) ≫ (λ_ S).inv ≫ (AC.Register.point () ▷ S) =
        (λ_ (Qubits n)).inv ≫ (writeQ (C := QSys) () none ⊗ₘ writeP s₁ (Qubits n)) := fun s₁ => by
      dsimp only [S, R, HSystem.res]
      simp only [writeQ_none, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
    simp only
    rw [reassoc_of% hpreW, reassoc_of% hpass]
    dsimp only [AvailReal, availRealHandle]
    split_ifs with hc
    · simp only [Category.assoc, reassoc_of% (hab _), reassoc_of% (hba _), reassoc_of% (hvb _),
        hpostW, HProg.eval_map, HProg.eval_pure]
      rw [← leftUnitor_naturality_assoc, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
    · simp only [reassoc_of% (hab _), reassoc_of% (hba _), reassoc_of% (hvb _),
        hpostW, HProg.eval_pure]
      rw [Iso.hom_inv_id_assoc]

/-- Running a single `Eff.ask i ()` step of a `Unit ↦ Unit` classical program against `R`. -/
private theorem run_eff_ask_unit {I : CIface QSys} (R : AC.Resource I.iface)
    (i : I.Port) (hQ : I.Q i = Unit) (hA : I.A i = Unit)
    {α : Type} (c : I.A i → ACLang.Eff I α) {B : QSys}
    (k : α → AC.Prog I.iface (𝟙_ QSys) B) :
    letI := I.canQ i
    letI := I.canA i
    AC.run R ((ACLang.Eff.ask i (cast hQ.symm ()) c).toProg (Γ := []) k) =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫ R.step i ≫
        (eqToHom (reg_eq_of_eq hA) ▷ R.State) ≫
        (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv ≫
        AC.run R ((c (cast hA.symm ())).toProg (Γ := []) k) := by
  let _ := I.canQ i
  let _ := I.canA i
  simp only [ACLang.Eff.toProg, ACLang.callAt, ACLang.caseAt, ACLang.intro, ACLang.split,
    ACLang.join, ACLang.appendIso, ACLang.ctx, Iso.symm_symm_eq, Iso.symm_hom, Iso.symm_inv,
    AC.run_precomp, AC.run, case_eq_unit hA, Category.assoc]
  -- Simplify the pre-step and post-step monoidal bookkeeping around `R.step i`.
  have hpre :
      (((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫
        (AC.Register.point (cast hQ.symm ()) ▷ 𝟙_ QSys))) ≫ (λ_ _).hom) ▷ R.State) ≫
      ((β_ (I.iface.In i) (𝟙_ QSys)).hom ▷ R.State) ≫
      (α_ (𝟙_ QSys) (I.iface.In i) R.State).hom =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫
        (λ_ (I.iface.In i ⊗ R.State)).inv := by
    rw [point_cast_unit hQ]
    have h1 : ∀ (X : QSys) (p : 𝟙_ QSys ⟶ X),
        ((λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (p ▷ 𝟙_ QSys))) ≫
          (λ_ (X ⊗ 𝟙_ QSys)).hom ≫ (β_ X (𝟙_ QSys)).hom) ▷ R.State ≫
          (α_ (𝟙_ QSys) X R.State).hom =
        (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (p ▷ R.State) ≫ (λ_ (X ⊗ R.State)).inv := by
      intro X p
      have hp : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ (p ▷ 𝟙_ QSys))) ≫
          (λ_ (X ⊗ 𝟙_ QSys)).hom ≫ (β_ X (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ p) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftUnitor_naturality_assoc,
          BraidedCategory.braiding_naturality_left]
        have hβ : (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv) ≫
            (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).hom ≫ (β_ (𝟙_ QSys) (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).inv := by
          rw [braiding_tensorUnit_right]; monoidal
        rw [reassoc_of% hβ]
      rw [hp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, associator_naturality_middle]
      have hl : (λ_ (𝟙_ QSys)).inv ▷ R.State ≫ (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).hom =
          (λ_ (𝟙_ QSys ⊗ R.State)).inv := by monoidal
      rw [reassoc_of% hl, ← leftUnitor_inv_naturality]
    have h1' := h1 (I.iface.In i) (AC.Register.point () ≫ eqToHom (reg_eq_of_eq hQ.symm))
    simp only [comp_whiskerRight, Category.assoc] at h1' ⊢
    exact h1'
  have hpost :
      (α_ (𝟙_ QSys) (I.iface.Out i) R.State).inv ≫
      ((β_ (𝟙_ QSys) (I.iface.Out i)).hom ▷ R.State) ≫
      ((λ_ (I.iface.Out i ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
      (α_ (𝟙_ QSys) (I.iface.Out i ⊗ 𝟙_ QSys) R.State).hom ≫
      (𝟙_ QSys ◁ (α_ (I.iface.Out i) (𝟙_ QSys) R.State).hom) ≫
      (𝟙_ QSys ◁ (((eqToHom (reg_eq_of_eq hA) ≫ regUnitIso.hom) ▷ (𝟙_ QSys ⊗ R.State)) ≫
        (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
      (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
      ((λ_ (𝟙_ QSys)).hom ▷ R.State) =
      (λ_ (I.iface.Out i ⊗ R.State)).hom ≫
        (eqToHom (reg_eq_of_eq hA) ▷ R.State) ≫
        (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv := by
    have h2 : ∀ (X : QSys) (d : X ⟶ 𝟙_ QSys),
        (α_ (𝟙_ QSys) X R.State).inv ≫
        ((β_ (𝟙_ QSys) X).hom ▷ R.State) ≫
        ((λ_ (X ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
        (α_ (𝟙_ QSys) (X ⊗ 𝟙_ QSys) R.State).hom ≫
        (𝟙_ QSys ◁ (α_ X (𝟙_ QSys) R.State).hom) ≫
        (𝟙_ QSys ◁ ((d ▷ (𝟙_ QSys ⊗ R.State)) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).hom)) ≫
        (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv ≫
        ((λ_ (𝟙_ QSys)).hom ▷ R.State) =
        (λ_ (X ⊗ R.State)).hom ≫ (d ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv := by
      intro X d
      rw [MonoidalCategory.whiskerLeft_comp (𝟙_ QSys) (d ▷ (𝟙_ QSys ⊗ R.State)), Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_left,
        MonoidalCategory.whiskerLeft_comp_assoc]
      have hpull : (α_ (𝟙_ QSys) (X ⊗ 𝟙_ QSys) R.State).hom ≫
          (𝟙_ QSys ◁ (d ▷ 𝟙_ QSys ▷ R.State)) =
          ((𝟙_ QSys ◁ (d ▷ 𝟙_ QSys)) ▷ R.State) ≫ (α_ (𝟙_ QSys) (𝟙_ QSys ⊗ 𝟙_ QSys) R.State).hom := by
        rw [associator_naturality_middle]
      rw [reassoc_of% hpull]
      have hpull2 : ((β_ (𝟙_ QSys) X).hom ▷ R.State) ≫ ((λ_ (X ⊗ 𝟙_ QSys)).inv ▷ R.State) ≫
          ((𝟙_ QSys ◁ (d ▷ 𝟙_ QSys)) ▷ R.State) =
          (((𝟙_ QSys ◁ d) ≫ (β_ (𝟙_ QSys) (𝟙_ QSys)).hom ≫ (λ_ (𝟙_ QSys ⊗ 𝟙_ QSys)).inv) ▷ R.State) := by
        simp only [← comp_whiskerRight]
        congr 1
        rw [← leftUnitor_inv_naturality, ← BraidedCategory.braiding_naturality_right_assoc]
      rw [reassoc_of% hpull2, comp_whiskerRight_assoc]
      have hleft : (α_ (𝟙_ QSys) X R.State).inv ≫ ((𝟙_ QSys ◁ d) ▷ R.State) =
          (λ_ (X ⊗ R.State)).hom ≫ (d ▷ R.State) ≫ (λ_ (𝟙_ QSys ⊗ R.State)).inv ≫
            (α_ (𝟙_ QSys) (𝟙_ QSys) R.State).inv := by
        rw [← associator_inv_naturality_middle, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% hleft]
      congr 1; congr 1
      simp only [braiding_tensorUnit_left, comp_whiskerRight, Category.assoc]
      monoidal
    have h2' := h2 (I.iface.Out i) (eqToHom (reg_eq_of_eq hA) ≫ regUnitIso.hom)
    simp only [comp_whiskerRight, Category.assoc] at h2' ⊢
    exact h2'
  rw [reassoc_of% hpre, ← leftUnitor_inv_naturality_assoc, reassoc_of% hpost, Iso.inv_hom_id_assoc]

private theorem run_eff_ask_unit' {I : CIface QSys} (R : AC.Resource I.iface)
    (i : I.Port) (hQ : I.Q i = Unit) (hA : I.A i = Unit)
    {α : Type} (c : I.A i → ACLang.Eff I α) {B : QSys}
    (k : α → AC.Prog I.iface (𝟙_ QSys) B)
    (f : AC.reg QSys Unit ⊗ R.State ⟶ AC.reg QSys Unit ⊗ R.State)
    (hf : (eqToHom (reg_eq_of_eq hQ.symm) ▷ R.State) ≫ R.step i ≫
      (eqToHom (reg_eq_of_eq hA) ▷ R.State) = f) :
    letI := I.canQ i
    letI := I.canA i
    AC.run R ((ACLang.Eff.ask i (cast hQ.symm ()) c).toProg (Γ := []) k) =
      (λ_ R.State).hom ≫ (λ_ R.State).inv ≫ (AC.Register.point () ▷ R.State) ≫
        f ≫ (regUnitIso.hom ▷ R.State) ≫ (λ_ R.State).hom ≫ (λ_ R.State).inv ≫
        AC.run R ((c (cast hA.symm ())).toProg (Γ := []) k) := by
  let _ := I.canQ i; let _ := I.canA i
  rw [run_eff_ask_unit R i hQ hA c k, ← hf]
  simp only [Category.assoc]

/-- Exact simulation from `AvailReal` to `AC.attach (parR (KeyH ℓ) ((relay allFlushRel).comp zeta)) ((RUN .real).res.restrict postRel)`. -/
def availRealHom :
    AC.Resource.Hom
      ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))
      (AC.attach
        (AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))
        ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))) where
  h := (λ_ _).inv ≫
    (((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)).init ▷ _)
  init := by
    simp only [AC.Resource.restrict, HSystem.res, AC.attach, AC.Converter.parR,
      AvailReal, RUN, HSystem.initM]
    monoidal
  step j := by
    rcases j with h | f
    · -- Honest ports `A.Start, A.Get, B.Start, B.Get`: `parR` passes straight through!
      have hst : (AvailReal n m k ℓ t).stepM (.inl h) = (RUN .real n m k ℓ t).stepM (.inl h) := by
        rcases h with a | b
        · cases a <;> (unfold HSystem.stepM; rfl)
        · cases b <;> (unfold HSystem.stepM; rfl)
      have heq_step : ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t)).step (.inl h) =
          (AvailReal n m k ℓ t).stepM (.inl h) := by
        rcases h with a | b
        · cases a <;>
            (dsimp only [AC.Resource.restrict, HSystem.res, postRel, sumFlatRel,
              QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim,
              Function.comp, _root_.id];
             simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, hst])
        · cases b <;>
            (dsimp only [AC.Resource.restrict, HSystem.res, postRel, sumFlatRel,
              QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim,
              Function.comp, _root_.id];
             simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, hst])
      dsimp only [AC.attach, AC.Converter.parR]
      rw [AC.run_pass, heq_step]
      dsimp only [AC.Resource.restrict, HSystem.res, availRel, QIface.sumRelabel]
      set Cinit := ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)).init
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
      have hb : ∀ {A B S T : QSys} (f : A ⊗ S ⟶ B ⊗ S) (c : 𝟙_ QSys ⟶ T),
          (A ◁ ((λ_ S).inv ≫ (c ▷ S))) ≫ (α_ A T S).inv ≫ ((β_ A T).hom ▷ S) ≫
            (α_ T A S).hom ≫ (T ◁ f) ≫ (α_ T B S).inv ≫ ((β_ B T).inv ▷ S) ≫ (α_ B T S).hom =
          f ≫ (B ◁ ((λ_ S).inv ≫ (c ▷ S))) := by
        intro A B S T f c
        have h1 : (A ◁ ((λ_ S).inv ≫ (c ▷ S))) ≫ (α_ A T S).inv ≫ ((β_ A T).hom ▷ S) ≫
            (α_ T A S).hom = (λ_ (A ⊗ S)).inv ≫ (c ▷ (A ⊗ S)) := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
            ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
            comp_whiskerRight_assoc, associator_naturality_left]
          have hc : (A ◁ (λ_ S).inv) ≫ (α_ A (𝟙_ QSys) S).inv ≫ ((β_ A (𝟙_ QSys)).hom ▷ S) ≫
              (α_ (𝟙_ QSys) A S).hom = (λ_ (A ⊗ S)).inv := by
            rw [braiding_tensorUnit_right, comp_whiskerRight_assoc]; monoidal
          rw [reassoc_of% hc]
        have h2 : (c ▷ (B ⊗ S)) ≫ (α_ T B S).inv ≫ ((β_ B T).inv ▷ S) ≫ (α_ B T S).hom =
            (λ_ (B ⊗ S)).hom ≫ (B ◁ ((λ_ S).inv ≫ (c ▷ S))) := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
            BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight_assoc,
            associator_naturality_middle]
          have hc : (α_ (𝟙_ QSys) B S).inv ≫ ((β_ B (𝟙_ QSys)).inv ▷ S) ≫ (α_ B (𝟙_ QSys) S).hom =
              (λ_ (B ⊗ S)).hom ≫ (B ◁ (λ_ S).inv) := by
            rw [braiding_inv_tensorUnit_right, comp_whiskerRight_assoc]; monoidal
          rw [reassoc_of% hc, ← MonoidalCategory.whiskerLeft_comp]
        rw [reassoc_of% h1, ← whisker_exchange_assoc, h2, ← leftUnitor_inv_naturality_assoc,
          Iso.inv_hom_id_assoc]
      exact (hb _ Cinit).symm
    · -- `Flush` port: unfold `post_secure.adapter` via 4× `run_eff_ask_unit` and close with `run_four_flushes_eq_availReal`!
      cases f
      have hR := run_four_flushes_eq_availReal n m k ℓ t
      have hL_step : ((AvailReal n m k ℓ t).res.restrict (availRel ℓ)).step (.inr .Flush) =
          (AvailReal n m k ℓ t).stepM (.inr .Flush) := by
        dsimp only [AC.Resource.restrict, HSystem.res, availRel, QIface.sumRelabel, _root_.id]
        simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
      have hparR : (AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))).answer
          (.inr .Flush) =
          (((AC.Converter.relay (allFlushRel n m k ℓ t)).comp
            (post_secure.zeta n m k ℓ t)).answer .Flush).embedR := rfl
      rw [hL_step, AC.attach_step, hparR, AC.run_embedR, AC.run_comp_answer]
      rw [post_secure.zeta.eq_def, AC.run_comp_answer]
      rw [AC.run_iso' (AC.attachRelayIso _ _), AC.run_iso' ((AC.attachRelayIso _ _).restrict _)]
      rw [post_secure.adapter.eq_def]
      dsimp only [ACLang.CIface.Handler.conv, ACLang.CIface.Handler.answer,
        ACLang.readVals, ACLang.writeVals, ACLang.Eff.query]
      simp only [AC.run_precomp, AC.run, case_unit, Bind.bind, Pure.pure,
        ACLang.Eff.bind, Category.assoc]
      have hcl : ∀ {P : AC.Interface QSys} [IsEmpty P.Port] (p : AC.Prog P (𝟙_ QSys) (𝟙_ QSys)),
          p.close = 𝟙 (𝟙_ QSys) := fun p =>
        (AC.Affine.discard_unique p.close).trans (AC.Affine.discard_unique _).symm
      rw [run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inl .Pass)))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inr (.inl .Deliver))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inr (.inr (.inl .Deliver)))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id]),
          run_eff_ask_unit' _ _ rfl rfl _ _ ((RUN .real n m k ℓ t).stepM (.inr (.inr (.inr (.inr .Deliver)))))
            (by dsimp only [AC.Resource.restrictR, AC.Resource.restrict, HSystem.res, allFlushRel,
                  forwardMRel, deliver1Rel, deliver1BARel, postRel, ePostRel, sumFlatRel,
                  QIface.sumRelabel, AC.Relabel.comp, AC.Relabel.sum, AC.Relabel.id, Sum.map,
                  Sum.elim, Function.comp, _root_.id]
                repeat erw [eqToHom_refl]
                simp only [id_whiskerRight, Category.id_comp, Category.comp_id])]
      rw [← hR]
      simp only [AC.Resource.Iso.restrict, AC.attachRelayIso,
        AC.attach, AC.Resource.restrictR, AC.Resource.restrict,
        HSystem.res, AC.Converter.relay, allFlushRel, forwardMRel, deliver1Rel,
        deliver1BARel, postRel, ePostRel, sumFlatRel, QIface.sumRelabel, AC.Relabel.comp,
        AC.Relabel.sum, AC.Relabel.id, Sum.map, Sum.elim, Function.comp, _root_.id,
        ACLang.Eff.toProg, AC.run, hcl, packQ, MonoidalCategory.tensorHom_def,
        id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      monoidal

/-- Real benign world observations equal `AvailReal` observations. -/
theorem obs_avail_real (D : AC.Distinguisher (AvailIface ℓ)) :
    AC.obs ((((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
      (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t))).comp D) =
      (AC.attach D ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))).obs := by
  -- 1. Move `parR _ postBetaR` onto `D`, then apply `PostRun.obs_real_eq_run`.
  have h1 :
      AC.obs ((((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
        (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t))).comp D) =
      AC.obs (((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp
        ((AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)).comp D)) := by
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp]
    exact (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)) D
      ((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).toRes).obs_eq.symm
  rw [h1, PostRun.obs_real_eq_run n m k ℓ t]
  -- 2. Replace `postBetaR` by `(relay allFlushRel).comp zeta` using `postBetaR_equiv`!
  have h2 :
      (AC.attach ((AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)).comp D)
        ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach ((AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))).comp D)
        ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
    have heq : AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t) ≈
        AC.Converter.parR (KeyH ℓ).iface
          ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)) :=
      AC.Converter.q_eq_q.mp (by
        simp only [AC.Converter.q_parR, AC.Converter.q_eq_q.mpr (postBetaR_equiv n m k ℓ t)])
    have hconv : ((resToConv ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).comp
        (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t))) ≈
        ((resToConv ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).comp
          (AC.Converter.parR (KeyH ℓ).iface
            ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))) :=
      AC.Converter.Equiv.comp_right _ heq
    have hobs := AC.obs_congr (hconv.comp_left D)
    rw [AC.obs_comp, AC.obs_comp, AC.toRes_comp, AC.toRes_comp] at hobs
    have hobs' :
        (AC.attach D (AC.attach (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t))
          ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t)))).obs =
        (AC.attach D (AC.attach (AC.Converter.parR (KeyH ℓ).iface
            ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t)))
          ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t)))).obs := hobs
    have ha1 := (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface (postBetaR n m k ℓ t)) D
      ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
    have ha2 := (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface
      ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))) D
      ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
    exact ha1.trans (hobs'.trans ha2.symm)
  rw [h2]
  have ha := (AC.attachCompIso (AC.Converter.parR (KeyH ℓ).iface
      ((AC.Converter.relay (allFlushRel n m k ℓ t)).comp (post_secure.zeta n m k ℓ t))) D
      ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs_eq
  rw [ha]
  exact ((availRealHom n m k ℓ t).under D).obs_eq.symm

end RealToAvailReal

/-! ## Step 4: Bridge 4a (`AvailMid false ⟶ AvailReal`, 0 error) -/

section Bridge4a

variable (n m k ℓ t : ℕ)

private theorem normAvailMid_idem {n ℓ : ℕ} (s : AvailMidState n ℓ) :
    normAvailMid (normAvailMid s) = normAvailMid s := by
  dsimp only [normAvailMid]
  have h : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have h2 : ∀ a b c : Bool, ((a && b) && (c && b)) = ((a && b) && c) := by decide
  simp only [h]

private theorem normAvailMid_step_aS {n ℓ : ℕ} (s : AvailMidState n ℓ) :
    let sn := normAvailMid s
    normAvailMid { sn with aliceSent := true } = { sn with aliceSent := true } := by
  dsimp only [normAvailMid]
  have h : ∀ a b : Bool, ((a && b) && b) = (a && b) := by decide
  have ht : ∀ a : Bool, (a && true) = a := Bool.and_true
  simp only [ht, h]

private theorem normAvailMid_step_an {n ℓ : ℕ} (s : AvailMidState n ℓ)
    (hba : (normAvailMid s).baDone = true) :
    let sn := normAvailMid s
    normAvailMid { sn with answered := true } = { sn with answered := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at hba ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_bm {n ℓ : ℕ} (s : AvailMidState n ℓ)
    (har : (normAvailMid s).arrived = true) :
    let sn := normAvailMid s
    normAvailMid { sn with bobMeasured := true } = { sn with bobMeasured := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at har ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_jd {n ℓ : ℕ} (s : AvailMidState n ℓ)
    (hab : (normAvailMid s).abDone = true) :
    let sn := normAvailMid s
    normAvailMid { sn with judged := true } = { sn with judged := true } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid] at hab ⊢
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

private theorem normAvailMid_step_flush {n ℓ : ℕ} (s : AvailMidState n ℓ) :
    let sn := normAvailMid s
    normAvailMid { sn with
      arrived := sn.arrived || sn.aliceSent,
      baDone := sn.baDone || sn.bobMeasured,
      abDone := sn.abDone || sn.answered,
      vbDone := sn.vbDone || sn.judged } =
    { sn with
      arrived := sn.arrived || sn.aliceSent,
      baDone := sn.baDone || sn.bobMeasured,
      abDone := sn.abDone || sn.answered,
      vbDone := sn.vbDone || sn.judged } := by
  rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
  dsimp only [normAvailMid]
  simp only [AvailMidState.mk.injEq, true_and]
  repeat' apply And.intro
  all_goals first | rfl | decide +revert

/-- State-and-qubit lifting map from `AvailMidState n ℓ` (on `𝟙_ QSys`) into `AvailReal`
(on `reg RunState ⊗ Qubits n`). -/
def mapMidToReal (s : AvailMidState n ℓ) :
    𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n :=
  ACLang.sample (Bits n) fun x =>
  ACLang.sample (TestSet m k) fun π =>
  ACLang.sample (Fin ℓ → Fin m → Bool) fun A =>
  ACLang.sample (Seed m t) fun au =>
  ACLang.sample (Bits ℓ) fun kIdeal =>
  ACLang.sample (Bits n) fun r =>
    let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ s.θ s.θ' x π A s.key)
    let y : Bits n := if s.bobMeasured then (fun i => if s.θ i == s.θ' i then x i else r i)
                      else fun _ => false
    let rs : RunState n m k ℓ t :=
      { x, θ := s.θ, π, pa, au, θ' := s.θ', y, kIdeal,
        aliceSent := s.aliceSent, taken := s.arrived, ready := s.arrived,
        measured := s.bobMeasured, baDelivered := s.baDone, answered := s.answered,
        abDelivered := s.abDone, judged := s.judged, vbDelivered := s.vbDone }
    (if s.arrived && !s.bobMeasured then prepBB84 x s.θ else vacuum n) ≫ writeP rs (Qubits n)

private theorem sample_equiv {X Y : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [Nonempty Y] [CanHold QSys Y] {A D : QSys}
    (e : X ≃ Y) (g : Y → (A ⟶ D)) :
    ACLang.sample (C := QSys) X (fun x => g (e x)) = ACLang.sample (C := QSys) Y g := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply]
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr e
  have hinv : invCard X = invCard Y := by simp [invCard, hcard]
  rw [hinv]
  congr 1
  exact e.sum_comp fun y => mm (g y) M

private theorem sample_prod_eq {X Y : Type} [Fintype X] [Nonempty X] [CanHold QSys X]
    [Fintype Y] [Nonempty Y] [CanHold QSys Y] {A D : QSys}
    (g : X × Y → (A ⟶ D)) :
    ACLang.sample (C := QSys) X (fun x => ACLang.sample (C := QSys) Y fun y => g (x, y)) =
      ACLang.sample (C := QSys) (X × Y) g := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum, smul_smul]
  have hinv : invCard X * invCard Y = invCard (X × Y) := by
    simp [invCard, Fintype.card_prod, _root_.mul_inv_rev, mul_comm]
  rw [hinv]
  congr 1
  exact (Fintype.sum_prod_type (fun p => mm (g p) M)).symm

private theorem sample_init_reorder {Z : QSys}
    {TKey TΘ TΘ' TX TPi TA TAu TK : Type}
    [Fintype TKey] [Fintype TΘ] [Fintype TΘ'] [Fintype TX]
    [Fintype TPi] [Fintype TA] [Fintype TAu] [Fintype TK]
    [Nonempty TKey] [Nonempty TΘ] [Nonempty TΘ'] [Nonempty TX]
    [Nonempty TPi] [Nonempty TA] [Nonempty TAu] [Nonempty TK]
    (e : TΘ → TΘ' → TX → TPi → TA → (TKey ≃ TKey))
    (F : TX → TΘ → TΘ' → TPi → TA → TKey → TAu → TK → (𝟙_ QSys ⟶ Z)) :
    (ACLang.sample (C := QSys) TKey fun key =>
     ACLang.sample TΘ fun θ =>
     ACLang.sample TΘ' fun θ' =>
     ACLang.sample TX fun x =>
     ACLang.sample TPi fun π =>
     ACLang.sample TA fun A =>
     ACLang.sample TAu fun au =>
     ACLang.sample TK fun kIdeal =>
       F x θ θ' π A (e θ θ' x π A key) au kIdeal) =
    (ACLang.sample (C := QSys) TX fun x =>
     ACLang.sample TΘ fun θ =>
     ACLang.sample TPi fun π =>
     ACLang.sample TA fun A =>
     ACLang.sample TKey fun b =>
     ACLang.sample TAu fun au =>
     ACLang.sample TΘ' fun θ' =>
     ACLang.sample TK fun kIdeal =>
       F x θ θ' π A b au kIdeal) := by
  apply QSys.hom_ext
  change mm _ = mm _
  refine LinearMap.ext fun M => ?_
  simp only [mm_sample, LinearMap.smul_apply, LinearMap.sum_apply, ← Finset.smul_sum, smul_smul]
  congr 1
  · ring
  · -- Move `x`, `θ`, `π`, `A` out, reindex `key` via `e`, then move `θ'` inside `(b, au)`.
    rw [Finset.sum_comm]
    have h1 : ∀ θ : TΘ,
        (∑ key : TKey, ∑ θ' : TΘ', ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ au : TAu, ∑ kIdeal : TK,
          mm (F x θ θ' π A (e θ θ' x π A key) au kIdeal) M) =
        ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ b : TKey, ∑ au : TAu, ∑ θ' : TΘ', ∑ kIdeal : TK,
          mm (F x θ θ' π A b au kIdeal) M := fun θ => by
      rw [Finset.sum_comm]
      have h2 : ∀ θ' : TΘ',
          (∑ key : TKey, ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ au : TAu, ∑ kIdeal : TK,
            mm (F x θ θ' π A (e θ θ' x π A key) au kIdeal) M) =
          ∑ x : TX, ∑ π : TPi, ∑ A : TA, ∑ b : TKey, ∑ au : TAu, ∑ kIdeal : TK,
            mm (F x θ θ' π A b au kIdeal) M := fun θ' => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        exact Fintype.sum_equiv (e θ θ' x π A) _ _ (fun _ => rfl)
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm

private theorem availMidToReal_init :
    (AvailMid false n m k ℓ).init.eval (mapMidToReal n m k ℓ t) = (AvailReal n m k ℓ t).initM := by
  -- `offsetEquiv` turns `(A, key)` into uniform `pa : Seed m ℓ`, matching `runInit`!
  dsimp only [AvailMid, AvailReal, availMidInit, runInit, HSystem.initM]
  simp only [eval_draw_eq, HProg.eval_map, HProg.eval_pure, mapMidToReal,
    Bool.false_eq_true, Bool.false_and, Bool.not_false, ↓reduceIte,
    sample_const]
  -- On RHS, split `pa : Seed m ℓ = (Fin ℓ → Fin m → Bool) × Bits ℓ` via `sample_prod_eq`!
  let F : Bits n → Bits n → Bits n → TestSet m k → (Fin ℓ → Fin m → Bool) → Bits ℓ → Seed m t → Bits ℓ →
      (𝟙_ QSys ⟶ AC.reg QSys (RunState n m k ℓ t) ⊗ Qubits n) :=
    fun x θ θ' π A b au kIdeal =>
      vacuum n ≫ writeP (X := RunState n m k ℓ t)
        { x, θ, π, au, θ', kIdeal, pa := (A, b), y := (fun _ => false),
          aliceSent := false, taken := false, ready := false, measured := false,
          baDelivered := false, answered := false, abDelivered := false,
          judged := false, vbDelivered := false } (Qubits n)
  have hpa : ∀ (x θ : Bits n) (π : TestSet m k),
      (ACLang.sample (C := QSys) (Seed m ℓ) fun pa =>
       ACLang.sample (Seed m t) fun au =>
       ACLang.sample (Bits n) fun θ' =>
       ACLang.sample (Bits ℓ) fun kIdeal =>
         F x θ θ' π pa.1 pa.2 au kIdeal) =
      (ACLang.sample (C := QSys) (Fin ℓ → Fin m → Bool) fun A =>
       ACLang.sample (Bits ℓ) fun b =>
       ACLang.sample (Seed m t) fun au =>
       ACLang.sample (Bits n) fun θ' =>
       ACLang.sample (Bits ℓ) fun kIdeal =>
         F x θ θ' π A b au kIdeal) :=
    fun x θ π => (sample_prod_eq (X := Fin ℓ → Fin m → Bool) (Y := Bits ℓ) _).symm
  refine (sample_init_reorder (offsetEquiv n m k ℓ) F).trans ?_
  refine congrArg (ACLang.sample (Bits n)) (funext fun x =>
    congrArg (ACLang.sample (Bits n)) (funext fun θ =>
    congrArg (ACLang.sample (TestSet m k)) (funext fun π => (hpa x θ π).symm)))

private theorem case_whisker_right {A L R₁ R₂ D : QSys} {X : Type} [CanHold QSys X]
    (f : A ⟶ L ⊗ (AC.reg QSys X ⊗ R₁)) (h : R₁ ⟶ R₂) (k : X → (L ⊗ R₂ ⟶ D)) :
    AC.Register.case (f ≫ (L ◁ (AC.reg QSys X ◁ h))) k =
      AC.Register.case f (fun x => (L ◁ h) ≫ k x) := by
  apply QSys.hom_ext
  change mm _ = mm _
  rw [register_case, register_case]
  refine LinearMap.ext fun M => ?_
  simp only [mm_case, caseMap, LinearMap.sum_apply, LinearMap.comp_apply, mm_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hsel : select (L := L) (R := R₂) x ∘ₗ mm (L ◁ (AC.reg QSys X ◁ h)) =
      mm (L ◁ h) ∘ₗ select (L := L) (R := R₁) x := by
    let _ := (AC.reg QSys X).decEq
    refine mm_ext fun ⟨l₁, x₁, r₁⟩ ⟨l₂, x₂, r₂⟩ => ?_
    have h1 : (Matrix.single (l₁, (x₁, r₁)) (l₂, (x₂, r₂)) (1 : ℂ) :
          Matrix (L ⊗ (AC.reg QSys X ⊗ R₁) : QSys) (L ⊗ (AC.reg QSys X ⊗ R₁) : QSys) ℂ) =
        (Matrix.single l₁ l₂ (1 : ℂ) : Matrix L L ℂ) ⊗ₖ
          ((Matrix.single x₁ x₂ (1 : ℂ) : Matrix (AC.reg QSys X) (AC.reg QSys X) ℂ) ⊗ₖ
           (Matrix.single r₁ r₂ (1 : ℂ) : Matrix R₁ R₁ ℂ)) := by
      rw [single_pair, single_pair]
    have hsel_kron : ∀ {R : QSys} (P : Matrix L L ℂ) (Q : Matrix R R ℂ),
        select (L := L) (R := R) x (P ⊗ₖ (Matrix.single x₁ x₂ (1 : ℂ) ⊗ₖ Q)) =
          if x₁ = x ∧ x₂ = x then P ⊗ₖ Q else 0 := by
      intro R P Q
      ext ⟨a, c⟩ ⟨a', c'⟩
      by_cases hx1 : x₁ = x <;> by_cases hx2 : x₂ = x <;>
        simp [select, Matrix.kroneckerMap_apply, hx1, hx2]
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    erw [h1]
    rw [mm_whiskerLeft, mm_whiskerLeft,
      MatrixMap.kron_map_of_kron_state, MatrixMap.kron_map_of_kron_state]
    simp only [MatrixMap.id, LinearMap.id_apply]
    rw [hsel_kron, hsel_kron]
    split_ifs
    · rw [mm_whiskerLeft, MatrixMap.kron_map_of_kron_state]; rfl
    · simp
  exact congrArg (fun g => g (mm f M)) hsel

/-- **Bridge 4a**: exact `0`-error simulation `AvailMid false ⟶ AvailReal`. -/
def availMidToRealHomOn :
    AC.Resource.HomOn (AvailMid false n m k ℓ).res (AvailReal n m k ℓ t).res :=
  HSystem.homOn_of_ports (AvailMid false n m k ℓ) (AvailReal n m k ℓ t)
    normAvailMid (mapMidToReal n m k ℓ t)
    (by
      dsimp only [AvailMid, availMidInit, HSystem.initM]
      simp only [eval_draw_eq, HProg.eval_pure]
      rfl)
    (by
      intro j q s
      rcases j with (a | b) | f
      · cases a
        · dsimp only [AvailMid, availMidHandle]
          simp only [HProg.eval_pure, normAvailMid_step_aS]
        · dsimp only [AvailMid, availMidHandle]
          by_cases hcond : ((normAvailMid s).aliceSent && (normAvailMid s).baDone) = true
          · have hba : (normAvailMid s).baDone = true := (Bool.and_eq_true _ _).mp hcond |>.2
            simp only [hcond, ↓reduceIte, HProg.eval_pure, normAvailMid_step_an s hba]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, normAvailMid_idem]
      · cases b
        · dsimp only [AvailMid, availMidHandle]
          by_cases hcond : ((normAvailMid s).arrived && !(normAvailMid s).bobMeasured) = true
          · have har : (normAvailMid s).arrived = true := (Bool.and_eq_true _ _).mp hcond |>.1
            simp only [hcond, ↓reduceIte, HProg.eval_pure, normAvailMid_step_bm s har]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, normAvailMid_idem]
        · dsimp only [AvailMid, availMidHandle]
          by_cases hcond : ((normAvailMid s).bobMeasured && (normAvailMid s).abDone) = true
          · have hab : (normAvailMid s).abDone = true := (Bool.and_eq_true _ _).mp hcond |>.2
            simp only [hcond, ↓reduceIte, HProg.eval_pure, normAvailMid_step_jd s hab]
          · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
              HProg.eval_pure, normAvailMid_idem]
      · cases f
        dsimp only [AvailMid, availMidHandle]
        simp only [HProg.eval_pure, normAvailMid_step_flush])
    (availMidToReal_init n m k ℓ t)
    (by
      intro j q s
      let _ := (AvailI ℓ).canQ j
      let _ := (AvailI ℓ).canA j
      set sn := normAvailMid s
      have hmono_ba_bm : sn.baDone = true → sn.bobMeasured = true := by
        rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
        cases aS <;> cases ar <;> cases bm <;> cases ba <;> simp [sn, normAvailMid]
      have hhonest : ∀ (x r : Bits n),
          Honest x (fun i => if sn.θ i == sn.θ' i then x i else r i) sn.θ sn.θ' := by
        intro x r i hi; simp [hi]
      have hsift_ok : decide (m + k ≤ (agree sn.θ sn.θ').length) =
          (sift m k sn.θ sn.θ').isSome := by
        unfold sift; dsimp only; split_ifs with h <;> simp [h]
      have hkey_agree : ∀ (x r : Bits n) (π : TestSet m k) (A : Fin ℓ → Fin m → Bool)
          (au : Seed m t),
          let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key)
          let y : Bits n := fun i => if sn.θ i == sn.θ' i then x i else r i
          let ok : Bool := decide (m + k ≤ (agree sn.θ sn.θ').length)
          (bobFinish (ℓ := ℓ) y sn.θ' (aliceMsg x sn.θ π pa au sn.θ')).1 = ok ∧
          (bobFinish (ℓ := ℓ) y sn.θ' (aliceMsg x sn.θ π pa au sn.θ')).2 =
            (if ok then some sn.key else none) ∧
          (if (bobFinish (ℓ := ℓ) y sn.θ' (aliceMsg x sn.θ π pa au sn.θ')).1 then
            aliceKey x sn.θ π pa sn.θ' else none) = (if ok then some sn.key else none) := by
        intro x r π A au pa y ok
        have hh := hhonest x r
        cases hs : sift m k sn.θ sn.θ' with
        | none =>
          have hok : ok = false := by dsimp only [ok]; rw [hsift_ok, hs]; rfl
          have hab := (honest_abort_iff (ℓ := ℓ) hh π pa au).mpr hs
          simp [hok, aliceMsg, bobFinish, hs]
        | some p =>
          have hok : ok = true := by dsimp only [ok]; rw [hsift_ok, hs]; rfl
          have hka := honest_keys_agree hh π pa au hs
          have hhash : hash pa (rawKey x p π) = sn.key := by
            simp only [pa, offsetEquiv, Equiv.coe_fn_mk, hs, hash_solveOffset]
          rw [hhash] at hka
          simp only [y, hok, hka.1, hka.2, ↓reduceIte, and_self]
      -- Push `mapMidToReal` past `stepM` on RHS via `sample` naturality + `(AvailReal).step_written`!
      have hrhs_pull :
          (writeQ q ((AvailI ℓ).qIn j) ⊗ₘ mapMidToReal n m k ℓ t sn) ≫
            (AvailReal n m k ℓ t).stepM j =
          ACLang.sample (Bits n) fun x =>
          ACLang.sample (TestSet m k) fun π =>
          ACLang.sample (Fin ℓ → Fin m → Bool) fun A =>
          ACLang.sample (Seed m t) fun au =>
          ACLang.sample (Bits ℓ) fun kIdeal =>
          ACLang.sample (Bits n) fun r =>
            let pa : Seed m ℓ := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key)
            let y : Bits n := if sn.bobMeasured then
                (fun i => if sn.θ i == sn.θ' i then x i else r i) else (fun _ => false : Bits n)
            let rs : RunState n m k ℓ t :=
              { x, θ := sn.θ, π, pa, au, θ' := sn.θ', y, kIdeal,
                aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := sn.bobMeasured, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            ((AvailI ℓ).qInObj j ◁ (if sn.arrived && !sn.bobMeasured then prepBB84 x sn.θ else vacuum n)) ≫
              ((availRealHandle n m k ℓ t j q rs).eval
                fun out => writeQ out.1 ((AvailI ℓ).qOut j) ⊗ₘ writeP out.2 (Qubits n)) := by
        conv_lhs =>
          simp only [mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom,
            comp_sample_hom, sample_comp_hom]
        refine congrArg (ACLang.sample _) (funext fun x =>
          congrArg (ACLang.sample _) (funext fun π =>
          congrArg (ACLang.sample _) (funext fun A =>
          congrArg (ACLang.sample _) (funext fun au =>
          congrArg (ACLang.sample _) (funext fun kIdeal =>
          congrArg (ACLang.sample _) (funext fun r => ?_))))))
        rw [← MonoidalCategory.tensorHom_def, ← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom,
          Category.assoc, (AvailReal n m k ℓ t).step_written j q _, id_tensorHom]
      rw [hrhs_pull]
      -- Dispatch the 5 ports of `AvailI ℓ`!
      rcases j with (a | b) | f
      · cases a
        · -- `A.Start`
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          simp only [HProg.eval_pure, mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom,
            comp_sample_hom]
          refine congrArg (ACLang.sample _) (funext fun x =>
            congrArg (ACLang.sample _) (funext fun π =>
            congrArg (ACLang.sample _) (funext fun A =>
            congrArg (ACLang.sample _) (funext fun au =>
            congrArg (ACLang.sample _) (funext fun kIdeal =>
            congrArg (ACLang.sample _) (funext fun r => ?_))))))
          rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
        · -- `A.Get`
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          by_cases hcond : (sn.aliceSent && sn.baDone) = true
          · have hbaT : sn.baDone = true := (Bool.and_eq_true _ _).mp hcond |>.2
            have hbmT : sn.bobMeasured = true := hmono_ba_bm hbaT
            simp only [hcond, ↓reduceIte, Bool.false_or, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            have hka := (hkey_agree x r π A au).2.2
            let rs : RunState n m k ℓ t :=
              { x := x, θ := sn.θ, π := π,
                pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                au := au, θ' := sn.θ',
                y := if sn.bobMeasured then (fun i => if sn.θ i == sn.θ' i then x i else r i)
                     else (fun _ => false : Bits n),
                kIdeal := kIdeal, aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := sn.bobMeasured, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            have haKey : RunState.aKey .real rs =
                if sn.vbDone && decide (m + k ≤ (agree sn.θ sn.θ').length) then some sn.key else none := by
              simp only [rs, RunState.aKey, RunState.pass, RunState.finish, RunState.msg, hbmT, ↓reduceIte]
              cases hvb : sn.vbDone
              · simp
              · simpa using hka
            change writeQ _ none ▷ 𝟙_ QSys ≫ packQ _ none ◁ _ =
              _ ≫ writeQ (RunState.aKey .real rs) none ▷ Qubits n ≫ packQ _ none ◁ _
            rw [haKey, MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
          · have hcondF := Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
      · cases b
        · -- `B.Start`: the ONE quantum port (`prepBB84_measBB84_case`)!
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          by_cases hcond : (sn.arrived && !sn.bobMeasured) = true
          · simp only [hcond, ↓reduceIte, HProg.eval_pure, HProg.eval_meas, HProg.eval_map,
              mapMidToReal, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom, sample_const]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal => ?_)))))
            simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp]
            rw [AC.Register.comp_case, AC.Register.comp_case]
            have hpre :
                (𝟙_ QSys ◁ prepBB84 x sn.θ) ≫ (vacuum n ▷ Qubits n) ≫
                  (β_ (Qubits n) (Qubits n)).hom ≫ (measBB84 sn.θ' ▷ Qubits n) ≫
                  (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv =
                (λ_ (𝟙_ QSys)).hom ≫
                  ((prepBB84 x sn.θ ≫ measBB84 sn.θ') ≫ (λ_ (AC.reg QSys (Bits n))).inv ≫
                    (𝟙_ QSys ◁ (ρ_ (AC.reg QSys (Bits n))).inv)) ≫
                  (𝟙_ QSys ◁ (AC.reg QSys (Bits n) ◁ vacuum n)) := by
              rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
                BraidedCategory.braiding_naturality_left_assoc]
              have hbu : (β_ (𝟙_ QSys) (𝟙_ QSys)).hom = 𝟙 (𝟙_ QSys ⊗ 𝟙_ QSys) := by
                rw [braiding_tensorUnit_left]; exact Iso.hom_inv_id (λ_ (𝟙_ QSys))
              rw [hbu, Category.id_comp, ← comp_whiskerRight_assoc, whisker_exchange_assoc,
                leftUnitor_inv_naturality, ← Category.assoc _ (λ_ _).inv]
              have hleft :
                  (prepBB84 x sn.θ ≫ measBB84 sn.θ') ▷ 𝟙_ QSys ≫
                    (λ_ (AC.reg QSys (Bits n) ⊗ 𝟙_ QSys)).inv =
                  (λ_ (𝟙_ QSys)).hom ≫
                    ((prepBB84 x sn.θ ≫ measBB84 sn.θ') ≫ (λ_ (AC.reg QSys (Bits n))).inv ≫
                      𝟙_ QSys ◁ (ρ_ (AC.reg QSys (Bits n))).inv) := by
                set g := prepBB84 x sn.θ ≫ measBB84 sn.θ'
                have hg : g ▷ 𝟙_ QSys = (ρ_ (𝟙_ QSys)).hom ≫ g ≫ (ρ_ (AC.reg QSys (Bits n))).inv := by
                  rw [rightUnitor_inv_naturality, Iso.hom_inv_id_assoc]
                have hrl : (ρ_ (𝟙_ QSys)).hom = (λ_ (𝟙_ QSys)).hom := by monoidal
                rw [hg, hrl, Category.assoc, Category.assoc, leftUnitor_inv_naturality]
              rw [hleft, Category.assoc]
            rw [hpre, ← AC.Register.comp_case, case_whisker_right]
            let rs_of (y : Bits n) : RunState n m k ℓ t :=
              { x := x, θ := sn.θ, π := π,
                pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                au := au, θ' := sn.θ', y := y, kIdeal := kIdeal,
                aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := true, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            have hcase := prepBB84_measBB84_case x sn.θ sn.θ' (fun y =>
              (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ vacuum n) ≫
                writeQ () none ▷ Qubits n ≫ packQ Unit none ◁ writeP (rs_of y) (Qubits n))
            have hcase' := congrArg ((λ_ (𝟙_ QSys)).hom ≫ ·) hcase
            simp only [Iso.hom_inv_id_assoc] at hcase'
            dsimp only [rs_of] at hcase'
            rw [hcase', comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun r => ?_)
            simp only [Iso.hom_inv_id_assoc]
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
          · have hcondF := Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
        · -- `B.Get`
          cases q
          dsimp only [AvailMid, availMidHandle, availRealHandle, runHandle]
          by_cases hcond : (sn.bobMeasured && sn.abDone) = true
          · have hbmT : sn.bobMeasured = true := (Bool.and_eq_true _ _).mp hcond |>.1
            simp only [hcond, ↓reduceIte, Bool.false_or, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            let rs : RunState n m k ℓ t :=
              { x := x, θ := sn.θ, π := π,
                pa := (A, offsetEquiv n m k ℓ sn.θ sn.θ' x π A sn.key),
                au := au, θ' := sn.θ',
                y := if sn.bobMeasured then (fun i => if sn.θ i == sn.θ' i then x i else r i)
                     else (fun _ => false : Bits n),
                kIdeal := kIdeal, aliceSent := sn.aliceSent, taken := sn.arrived, ready := sn.arrived,
                measured := sn.bobMeasured, baDelivered := sn.baDone, answered := sn.answered,
                abDelivered := sn.abDone, judged := sn.judged, vbDelivered := sn.vbDone }
            have hbKey : RunState.bKey .real rs =
                if decide (m + k ≤ (agree sn.θ sn.θ').length) then some sn.key else none := by
              simp only [rs, RunState.bKey, RunState.finish, RunState.msg, hbmT, ↓reduceIte]
              exact (hkey_agree x r π A au).2.1
            change writeQ _ none ▷ 𝟙_ QSys ≫ packQ _ none ◁ _ =
              _ ≫ writeQ (RunState.bKey .real rs) none ▷ Qubits n ≫ packQ _ none ◁ _
            rw [hbKey, MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
          · have hcondF := Bool.eq_false_iff.mpr hcond
            simp only [hcondF, Bool.false_eq_true, ↓reduceIte, HProg.eval_pure, mapMidToReal,
              MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
            refine congrArg (ACLang.sample _) (funext fun x =>
              congrArg (ACLang.sample _) (funext fun π =>
              congrArg (ACLang.sample _) (funext fun A =>
              congrArg (ACLang.sample _) (funext fun au =>
              congrArg (ACLang.sample _) (funext fun kIdeal =>
              congrArg (ACLang.sample _) (funext fun r => ?_))))))
            rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
      · -- `Flush`
        cases f; cases q
        dsimp only [AvailMid, availMidHandle, availRealHandle]
        by_cases hcond : (sn.aliceSent && !sn.arrived) = true
        · have haS : sn.aliceSent = true := (Bool.and_eq_true _ _).mp hcond |>.1
          have harF : sn.arrived = false := by
            have := (Bool.and_eq_true _ _).mp hcond |>.2
            simpa using this
          have hbmF : sn.bobMeasured = false := by
            rcases s with ⟨key, θ, θ', aS, ar, bm, ba, an, ab, jd, vb⟩
            cases aS <;> cases ar <;> cases bm <;> simp_all [sn, normAvailMid]
          simp only [haS, harF, hbmF, Bool.not_false, Bool.and_self, Bool.or_true,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.eval_map, HProg.eval_pure,
            mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom, comp_sample_hom]
          refine congrArg (ACLang.sample _) (funext fun x =>
            congrArg (ACLang.sample _) (funext fun π =>
            congrArg (ACLang.sample _) (funext fun A =>
            congrArg (ACLang.sample _) (funext fun au =>
            congrArg (ACLang.sample _) (funext fun kIdeal =>
            congrArg (ACLang.sample _) (funext fun r => ?_))))))
          rw [← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ QSys) (vacuum n),
            ← Category.assoc (vacuum n),
            show vacuum n ≫ AC.Affine.discard (Qubits n) = 𝟙 (𝟙_ QSys) from
              (AC.Affine.discard_unique _).trans (AC.Affine.discard_unique _).symm,
            Category.id_comp, MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc]
        · have hcondF : (sn.aliceSent && !sn.arrived) = false := Bool.eq_false_iff.mpr hcond
          have hcond2 : (sn.aliceSent && !sn.arrived && !sn.arrived) = false := by
            cases haS : sn.aliceSent <;> cases har : sn.arrived <;> simp_all
          have hor : (sn.arrived || sn.aliceSent) = sn.arrived := by
            cases haS : sn.aliceSent <;> cases har : sn.arrived <;> simp_all
          simp only [hcondF, hor, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            HProg.eval_pure, mapMidToReal, MonoidalCategory.tensorHom_def, whiskerLeft_sample_hom,
            comp_sample_hom]
          refine congrArg (ACLang.sample _) (funext fun x =>
            congrArg (ACLang.sample _) (funext fun π =>
            congrArg (ACLang.sample _) (funext fun A =>
            congrArg (ACLang.sample _) (funext fun au =>
            congrArg (ACLang.sample _) (funext fun kIdeal =>
            congrArg (ACLang.sample _) (funext fun r => ?_))))))
          rw [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc])

theorem obs_avail_mid_false_eq_real (D : AC.Distinguisher (AvailIface ℓ)) :
    (AC.attach D ((AvailMid false n m k ℓ).res.restrict (availRel ℓ))).obs =
      (AC.attach D ((AvailReal n m k ℓ t).res.restrict (availRel ℓ))).obs := by
  let h := (availMidToRealHomOn n m k ℓ t).restrict (availRel ℓ)
  exact (h.normalSelf.under D).obs_eq.symm.trans (h.normalHom.under D).obs_eq

end Bridge4a

/-! ## Assembly: `post_available` -/

/-- **Stage S4**: `post` constructs `KEY_ABORT (Bits ℓ)` with availability error at most `honestAbort n m k`. -/
theorem post_available (n m k ℓ t : ℕ) :
    AC.Available Set.univ
      (assumpRes n m k ℓ t)
      (post n m k ℓ t)
      (KEY_ABORT (C := QSys) (Bits ℓ))
      (postBetaR n m k ℓ t)
      (releaseKey (C := QSys) (Bits ℓ))
      (fun _ => honestAbort n m k) := by
  intro D _
  rw [AC.dist, obs_avail_real n m k ℓ t D, obs_avail_ideal n m k ℓ D,
    ← obs_avail_mid_false_eq_real n m k ℓ t D]
  exact dist_avail_mid n m k ℓ D

end

end ACBB84.PostAvail
