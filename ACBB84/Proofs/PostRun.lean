/-
# Stage S1: Unified flat `RUN` system and exact simulations (`s1a`, `s1b`)

Defines the flat hybrid system `RUN mode` (`mode ∈ {real, mid, ideal}`) on plain `RunState n m k ℓ t`
and a single quantum register `Qubits n` (`inbox`), and proves:
* **S1a (`obs_real_eq_run`)**: the real world (`post` on `[QMEAS, [AUTH, [AUTHR, AUTHR]]]`) has the
  exact same observations as `RUN .real` (via `HSystem.homOn_of_ports` from `RUN .real` to `realSys`).
* **S1b (`obs_ideal_eq_run`)**: the ideal world (`post_secure.sim` on `KEY`) has the exact same
  observations as `RUN .ideal` (via `HSystem.homOn_of_ports` from `idealSys` to `RUN .ideal`).
-/
import ACBB84.Proofs.Helpers

open AcSpec ACLang ACQuantum ACQuantum.BB84 ACQuantum.QSys ACBB84.Proofs
open CategoryTheory MonoidalCategory Matrix Kronecker MatrixMap

namespace ACBB84.PostRun

noncomputable section

/-! ## Generic `pair` and `convOn` fusion helpers -/

/-- Hybrid `mid` relabelling: puts honest ports left and adversarial ports right. -/
def qMid (H₁ E₁ H₂ E₂ : QIface QSys) :
    QRelabel ((H₁.sum E₁).sum (H₂.sum E₂)) ((H₁.sum H₂).sum (E₁.sum E₂)) where
  f | .inl (.inl h) => .inl (.inl h)
    | .inl (.inr h) => .inr (.inl h)
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr e) => .inr (.inr e)
  hQ j := by rcases j with (h | h) | (e | e) <;> rfl
  hqIn j := by rcases j with (h | h) | (e | e) <;> rfl
  hA j := by rcases j with (h | h) | (e | e) <;> rfl
  hqOut j := by rcases j with (h | h) | (e | e) <;> rfl

/-- Flatten `((I₁.sum I₂)).iface` into `J₁ ⊕ᵢ J₂` given relabellings on each summand. -/
def sumFlatRel {I₁ I₂ : QIface QSys} {J₁ J₂ : AC.Interface QSys}
    (m₁ : AC.Relabel I₁.iface J₁) (m₂ : AC.Relabel I₂.iface J₂) :
    AC.Relabel (I₁.sum I₂).iface (J₁ ⊕ᵢ J₂) :=
  (QIface.sumRelabel I₁ I₂).comp (AC.Relabel.sum m₁ m₂)

private theorem restrict_par_inl {P₁ P₂ Q₁ Q₂ : AC.Interface QSys}
    (R₁ : AC.Resource P₁) (R₂ : AC.Resource P₂)
    (m₁ : AC.Relabel P₁ Q₁) (m₂ : AC.Relabel P₂ Q₂) (i : Q₁.Port) :
    ((AC.Resource.par R₁ R₂).restrict (AC.Relabel.sum m₁ m₂)).step (.inl i) =
      (eqToHom (m₁.hIn i) ▷ (R₂.State ⊗ R₁.State)) ≫
        ((α_ (P₁.In (m₁.f i)) R₂.State R₁.State).inv ≫
          (β_ (P₁.In (m₁.f i)) R₂.State).hom ▷ R₁.State ≫
          (α_ R₂.State (P₁.In (m₁.f i)) R₁.State).hom ≫
          R₂.State ◁ R₁.step (m₁.f i) ≫
          (α_ R₂.State (P₁.Out (m₁.f i)) R₁.State).inv ≫
          (β_ (P₁.Out (m₁.f i)) R₂.State).inv ▷ R₁.State ≫
          (α_ (P₁.Out (m₁.f i)) R₂.State R₁.State).hom) ≫
        (eqToHom (m₁.hOut i).symm ▷ (R₂.State ⊗ R₁.State)) := rfl

private theorem restrict_par_inr {P₁ P₂ Q₁ Q₂ : AC.Interface QSys}
    (R₁ : AC.Resource P₁) (R₂ : AC.Resource P₂)
    (m₁ : AC.Relabel P₁ Q₁) (m₂ : AC.Relabel P₂ Q₂) (j : Q₂.Port) :
    ((AC.Resource.par R₁ R₂).restrict (AC.Relabel.sum m₁ m₂)).step (.inr j) =
      (eqToHom (m₂.hIn j) ▷ (R₂.State ⊗ R₁.State)) ≫
        ((α_ (P₂.In (m₂.f j)) R₂.State R₁.State).inv ≫
          R₂.step (m₂.f j) ▷ R₁.State ≫
          (α_ (P₂.Out (m₂.f j)) R₂.State R₁.State).hom) ≫
        (eqToHom (m₂.hOut j).symm ▷ (R₂.State ⊗ R₁.State)) := rfl

/-- Restricting a `Resource.par` along `m₁ ⊕ m₂` commutes with `par`. -/
def parRestrictIso {P₁ P₂ Q₁ Q₂ : AC.Interface QSys}
    (R₁ : AC.Resource P₁) (R₂ : AC.Resource P₂)
    (m₁ : AC.Relabel P₁ Q₁) (m₂ : AC.Relabel P₂ Q₂) :
    AC.Resource.Iso
      ((AC.Resource.par R₁ R₂).restrict (AC.Relabel.sum m₁ m₂))
      (AC.Resource.par (R₁.restrict m₁) (R₂.restrict m₂)) where
  e := Iso.refl _
  init := by simp [AC.Resource.restrict, AC.Resource.par]
  step j := by
    rcases j with i | j
    · rw [restrict_par_inl]
      simp only [AC.Resource.par, AC.Resource.restrict_step, AC.Resource.restrict_State,
        Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← associator_naturality_left, ← comp_whiskerRight_assoc,
        ← BraidedCategory.braiding_inv_naturality_right, comp_whiskerRight_assoc,
        ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Category.assoc]
    · rw [restrict_par_inr]
      simp only [AC.Resource.par, AC.Resource.restrict_step, AC.Resource.restrict_State,
        Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        ← associator_naturality_left, ← comp_whiskerRight_assoc, Category.assoc]

/-- Fuse two `HSystem`s side by side to simulate `W₁.pair W₂`. -/
def pairFusedHom {H₁ E₁ H₂ E₂ : QIface QSys}
    {R₁ : HSystem (QIface.empty (C := QSys)) (H₁.sum E₁)}
    {R₂ : HSystem (QIface.empty (C := QSys)) (H₂.sum E₂)}
    {H₁' E₁' H₂' E₂' : AC.Interface QSys}
    {mH₁ : AC.Relabel H₁.iface H₁'} {mE₁ : AC.Relabel E₁.iface E₁'}
    {mH₂ : AC.Relabel H₂.iface H₂'} {mE₂ : AC.Relabel E₂.iface E₂'}
    {W₁ : AC.Converter (AC.Interface.empty (C := QSys)) (H₁' ⊕ᵢ E₁')}
    {W₂ : AC.Converter (AC.Interface.empty (C := QSys)) (H₂' ⊕ᵢ E₂')}
    (h₁ : AC.Resource.Hom (R₁.res.restrict (sumFlatRel mH₁ mE₁)) W₁.toRes)
    (h₂ : AC.Resource.Hom (R₂.res.restrict (sumFlatRel mH₂ mE₂)) W₂.toRes) :
    AC.Resource.Hom
      (((HSystem.par R₁ R₂).relabel (qMid H₁ E₁ H₂ E₂)).res.restrict
        (sumFlatRel (sumFlatRel mH₁ mH₂) (sumFlatRel mE₁ mE₂)))
      (W₁.pair W₂).toRes := by
  let mTarget : AC.Relabel ((H₁.sum E₁).sum (H₂.sum E₂)).iface ((H₁' ⊕ᵢ H₂') ⊕ᵢ (E₁' ⊕ᵢ E₂')) :=
    (QIface.sumRelabel (H₁.sum E₁) (H₂.sum E₂)).comp
      ((AC.Relabel.sum (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂)).comp
        (AC.Relabel.mid H₁' E₁' H₂' E₂'))
  let hRe := ((HSystem.relabelIso (HSystem.par R₁ R₂) (qMid H₁ E₁ H₂ E₂)).restrict
      (sumFlatRel (sumFlatRel mH₁ mH₂) (sumFlatRel mE₁ mE₂))).trans
    ((AC.restrictRestrictIso (qMid H₁ E₁ H₂ E₂).toRelabel
        (sumFlatRel (sumFlatRel mH₁ mH₂) (sumFlatRel mE₁ mE₂)) (HSystem.par R₁ R₂).res).trans
      (AC.restrictCongrIso _ mTarget (fun j => by rcases j with (h | h) | (e | e) <;> rfl)
        (HSystem.par R₁ R₂).res))
  let hSplit := (AC.restrictRestrictIso (QIface.sumRelabel (H₁.sum E₁) (H₂.sum E₂)) _
      (HSystem.par R₁ R₂).res).symm.trans
    ((AC.restrictRestrictIso (AC.Relabel.sum (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂))
      (AC.Relabel.mid H₁' E₁' H₂' E₂') _).symm)
  let hPar : AC.Resource.Hom
      (((HSystem.par R₁ R₂).res.restrict (QIface.sumRelabel (H₁.sum E₁) (H₂.sum E₂))).restrict
        (AC.Relabel.sum (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂)))
      (AC.Resource.par W₁.toRes W₂.toRes) :=
    ((HSystem.parHom R₁ R₂).restrict _).comp
      ((parRestrictIso R₁.res R₂.res (sumFlatRel mH₁ mE₁) (sumFlatRel mH₂ mE₂)).toHom.comp
        ((AC.Resource.Hom.parL h₁ _).comp (AC.Resource.Hom.parR _ h₂)))
  exact (hRe.trans hSplit).toHom.comp ((hPar.restrict _).comp (AC.pairIso W₁ W₂).symm.toHom)

private theorem embedL_precomp {P K : AC.Interface QSys} {A A' B : QSys}
    (f : A' ⟶ A) (p : AC.Prog P A B) :
    (p.precomp f).embedL (P' := K) = p.embedL.precomp f := by
  cases p <;> rfl

private theorem embedR_precomp {P K : AC.Interface QSys} {A A' B : QSys}
    (f : A' ⟶ A) (p : AC.Prog P A B) :
    (p.precomp f).embedR (P := K) = p.embedR.precomp f := by
  cases p <;> rfl

private theorem embedL_comp {P K : AC.Interface QSys} {A B D : QSys}
    (p : AC.Prog P A B) (q : AC.Prog P B D) :
    (p.comp q).embedL (P' := K) = p.embedL.comp q.embedL := by
  induction p with
  | ret f => exact embedL_precomp f q
  | call i X pre k ih => simp only [AC.Prog.comp, AC.Prog.embedL, ih]
  | case X L Rc f k ih => simp only [AC.Prog.comp, AC.Prog.embedL]; congr 1; funext x; exact ih x q

private theorem embedR_comp {P K : AC.Interface QSys} {A B D : QSys}
    (p : AC.Prog P A B) (q : AC.Prog P B D) :
    (p.comp q).embedR (P := K) = p.embedR.comp q.embedR := by
  induction p with
  | ret f => exact embedR_precomp f q
  | call i X pre k ih => simp only [AC.Prog.comp, AC.Prog.embedR, ih]
  | case X L Rc f k ih => simp only [AC.Prog.comp, AC.Prog.embedR]; congr 1; funext x; exact ih x q

private theorem run_embedL_rename {I I₀ K : AC.Interface QSys} (mI : AC.Relabel I₀ I)
    (R : AC.Resource (I₀ ⊕ᵢ K)) {A B : QSys} (p : AC.Prog I A B) :
    AC.run R (p.rename mI).embedL =
      AC.run (R.restrict (AC.Relabel.sum mI (AC.Relabel.id K))) p.embedL := by
  induction p with
  | ret f => rfl
  | call i X pre k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedL, embedL_precomp, AC.run, AC.run_precomp, ih,
      AC.Resource.restrict_step, AC.Resource.restrict_State, AC.Relabel.sum, Sum.map_inl]
    monoidal
  | case X L Rc f k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedL, AC.run, ih, AC.Resource.restrict_State]

private theorem run_embedR_rename {I I₀ K : AC.Interface QSys} (mI : AC.Relabel I₀ I)
    (R : AC.Resource (K ⊕ᵢ I₀)) {A B : QSys} (p : AC.Prog I A B) :
    AC.run R (p.rename mI).embedR =
      AC.run (R.restrict (AC.Relabel.sum (AC.Relabel.id K) mI)) p.embedR := by
  induction p with
  | ret f => rfl
  | call i X pre k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedR, embedR_precomp, AC.run, AC.run_precomp, ih,
      AC.Resource.restrict_step, AC.Resource.restrict_State, AC.Relabel.sum, Sum.map_inr]
    monoidal
  | case X L Rc f k ih =>
    simp only [AC.Prog.rename, AC.Prog.embedR, AC.run, ih, AC.Resource.restrict_State]

private theorem restrict_sum_id_inr {P Q K : AC.Interface QSys} (m : AC.Relabel P Q)
    (R : AC.Resource (P ⊕ᵢ K)) (k : K.Port) :
    (R.restrict (AC.Relabel.sum m (AC.Relabel.id K))).step (.inr k) =
      (eqToHom (rfl : K.In k = K.In k) ▷ R.State) ≫ R.step (.inr k) ≫
        (eqToHom (rfl : K.Out k = K.Out k) ▷ R.State) := rfl

private theorem restrict_sum_id_inl {P Q K : AC.Interface QSys} (m : AC.Relabel P Q)
    (R : AC.Resource (K ⊕ᵢ P)) (k : K.Port) :
    (R.restrict (AC.Relabel.sum (AC.Relabel.id K) m)).step (.inl k) =
      (eqToHom (rfl : K.In k = K.In k) ▷ R.State) ≫ R.step (.inl k) ≫
        (eqToHom (rfl : K.Out k = K.Out k) ▷ R.State) := rfl

/-- Attaching `(sys.convOn mI mJ).parL K` to `R` equals attaching `sys.conv.parL K` to `R.restrict (mI ⊕ id)`
and restricting the outside by `mJ ⊕ id`. -/
def convOn_parL_iso {I J : QIface QSys} {I₀ J₀ K : AC.Interface QSys}
    (sys : HSystem I J) (mI : AC.Relabel I₀ I.iface) (mJ : AC.Relabel J.iface J₀)
    (R : AC.Resource (I₀ ⊕ᵢ K)) :
    AC.Resource.Iso
      (AC.attach ((sys.convOn mI mJ).parL K) R)
      ((AC.attach (sys.conv.parL K) (R.restrict (AC.Relabel.sum mI (AC.Relabel.id K)))).restrict
        (AC.Relabel.sum mJ (AC.Relabel.id K))) where
  e := Iso.refl _
  init := by simp [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parL, AC.Resource.restrict]
  step j := by
    rcases j with j | k
    · simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parL, AC.Resource.restrict,
        AC.Relabel.sum, Sum.map_inl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id, embedL_comp, embedL_precomp, AC.run_comp,
        AC.run_precomp, AC.Prog.embedL, AC.run, run_embedL_rename, Category.assoc]
      rw [associator_inv_naturality_left_assoc, associator_naturality_left]
    · rw [restrict_sum_id_inr]
      simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parL,
        AC.Resource.restrict_State, AC.run_pass, eqToHom_refl, id_whiskerRight, Iso.refl_hom,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [restrict_sum_id_inr]
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Attaching `AC.Converter.parR K (sys.convOn mI mJ)` to `R` equals attaching `parR K sys.conv`
to `R.restrict (id ⊕ mI)` and restricting the outside by `id ⊕ mJ`. -/
def convOn_parR_iso {I J : QIface QSys} {I₀ J₀ K : AC.Interface QSys}
    (sys : HSystem I J) (mI : AC.Relabel I₀ I.iface) (mJ : AC.Relabel J.iface J₀)
    (R : AC.Resource (K ⊕ᵢ I₀)) :
    AC.Resource.Iso
      (AC.attach (AC.Converter.parR K (sys.convOn mI mJ)) R)
      ((AC.attach (AC.Converter.parR K sys.conv) (R.restrict (AC.Relabel.sum (AC.Relabel.id K) mI))).restrict
        (AC.Relabel.sum (AC.Relabel.id K) mJ)) where
  e := Iso.refl _
  init := by simp [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parR, AC.Resource.restrict]
  step j := by
    rcases j with k | j
    · rw [restrict_sum_id_inl]
      simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parR,
        AC.Resource.restrict_State, AC.run_pass, eqToHom_refl, id_whiskerRight, Iso.refl_hom,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
      rw [restrict_sum_id_inl]
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
    · simp only [AC.attach, HSystem.convOn, HSystem.conv, AC.Converter.parR, AC.Resource.restrict,
        AC.Relabel.sum, Sum.map_inr, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id, embedR_comp, embedR_precomp, AC.run_comp,
        AC.run_precomp, AC.Prog.embedR, AC.run, run_embedR_rename, Category.assoc]
      rw [associator_inv_naturality_left_assoc, associator_naturality_left]

/-! ## Interfaces and relabellings for `post_secure` -/

section Interfaces

variable (n m k ℓ t : ℕ)

/-- The 4 adversarial interfaces of `post`'s assumed resources, as one `QIface`. -/
abbrev EPost : QIface QSys :=
  (QMEAS.E n).sum ((AUTH.E (AliceMsg n m k ℓ t)).sum ((AUTHR.E (BobMsg n)).sum (AUTHR.E Bool)))

/-- The 4 honest interfaces of `post`'s assumed resources, as one `QIface`. -/
abbrev HAssump : QIface QSys :=
  (QMEAS.H n).sum ((AUTH.H (AliceMsg n m k ℓ t)).sum ((AUTHR.H (BobMsg n)).sum (AUTHR.H Bool)))

/-- The 4 Alice interfaces of `post`'s assumed resources. -/
abbrev AAssump : QIface QSys :=
  (QMEAS.A n).sum ((AUTH.A (AliceMsg n m k ℓ t)).sum ((AUTHR.A (BobMsg n)).sum (AUTHR.A Bool)))

/-- The 4 Bob interfaces of `post`'s assumed resources. -/
abbrev BAssump : QIface QSys :=
  (QMEAS.B n).sum ((AUTH.B (AliceMsg n m k ℓ t)).sum ((AUTHR.B (BobMsg n)).sum (AUTHR.B Bool)))

/-- The combined outer interface of `post_secure`, as one `QIface`. -/
abbrev PostI : QIface QSys := (KEY.H ℓ).sum (EPost n m k ℓ t)

/-- The categorical adversarial interface of `post_secure` (nested `⊕ᵢ`). -/
abbrev EPostIface : AC.Interface QSys :=
  (QMEAS.E n).iface ⊕ᵢ ((AUTH.E (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTHR.E (BobMsg n)).iface ⊕ᵢ (AUTHR.E Bool).iface))

/-- The categorical honest interface of `post`'s assumed resources (nested `⊕ᵢ`). -/
abbrev HAssumpIface : AC.Interface QSys :=
  (QMEAS.H n).iface ⊕ᵢ ((AUTH.H (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTHR.H (BobMsg n)).iface ⊕ᵢ (AUTHR.H Bool).iface))

/-- The categorical Alice interface of `post.alice` (nested `⊕ᵢ`). -/
abbrev AAssumpIface : AC.Interface QSys :=
  (QMEAS.A n).iface ⊕ᵢ ((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.A Bool).iface))

/-- The categorical Bob interface of `post.bob` (nested `⊕ᵢ`). -/
abbrev BAssumpIface : AC.Interface QSys :=
  (QMEAS.B n).iface ⊕ᵢ ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ
    ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface))

/-- The categorical outer interface of `post_secure`. -/
abbrev PostIface : AC.Interface QSys := (KEY.H ℓ).iface ⊕ᵢ EPostIface n m k ℓ t

/-- Flatten `(EPost).iface` to `EPostIface`. -/
def ePostRel : AC.Relabel (EPost n m k ℓ t).iface (EPostIface n m k ℓ t) :=
  sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (AC.Relabel.id _)))

/-- Flatten `(HAssump).iface` to `HAssumpIface`. -/
def hAssumpRel : AC.Relabel (HAssump n m k ℓ t).iface (HAssumpIface n m k ℓ t) :=
  sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (sumFlatRel (AC.Relabel.id _) (AC.Relabel.id _)))

/-- Flatten `(PostI).iface` to `PostIface`. -/
def postRel : AC.Relabel (PostI n m k ℓ t).iface (PostIface n m k ℓ t) :=
  sumFlatRel (AC.Relabel.id _) (ePostRel n m k ℓ t)

end Interfaces

/-! ## The unified `RUN` hybrid system -/

/-- Which key `RUN` outputs on `A.Get` and `B.Get`. -/
inductive RunMode
  | real
  | mid
  | ideal
  deriving DecidableEq

/-- Plain Lean state of `RUN`: all classical randomness, Bob's outcome, and the 9 protocol flags. -/
structure RunState (n m k ℓ t : ℕ) where
  x : Bits n
  θ : Bits n
  π : TestSet m k
  pa : Seed m ℓ
  au : Seed m t
  θ' : Bits n
  y : Bits n
  kIdeal : Bits ℓ
  aliceSent : Bool
  taken : Bool
  ready : Bool
  measured : Bool
  baDelivered : Bool
  answered : Bool
  abDelivered : Bool
  judged : Bool
  vbDelivered : Bool
  deriving DecidableEq

/-- Tuple representation of `RunState` for `Fintype` / `CanHold`. -/
def RunState.equivTuple (n m k ℓ t : ℕ) : RunState n m k ℓ t ≃
    (((Bits n × Bits n) × (TestSet m k × Seed m ℓ)) ×
     ((Seed m t × Bits n) × (Bits n × Bits ℓ))) ×
    (((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × (Bool × Bool)))) where
  toFun s :=
    ((((s.x, s.θ), (s.π, s.pa)), ((s.au, s.θ'), (s.y, s.kIdeal))),
     (((s.aliceSent, s.taken), (s.ready, s.measured)),
      ((s.baDelivered, s.answered), (s.abDelivered, (s.judged, s.vbDelivered)))))
  invFun p :=
    { x := p.1.1.1.1, θ := p.1.1.1.2, π := p.1.1.2.1, pa := p.1.1.2.2,
      au := p.1.2.1.1, θ' := p.1.2.1.2, y := p.1.2.2.1, kIdeal := p.1.2.2.2,
      aliceSent := p.2.1.1.1, taken := p.2.1.1.2, ready := p.2.1.2.1, measured := p.2.1.2.2,
      baDelivered := p.2.2.1.1, answered := p.2.2.1.2, abDelivered := p.2.2.2.1,
      judged := p.2.2.2.2.1, vbDelivered := p.2.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by
    rcases p with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩⟩⟩
    rfl

instance (n m k ℓ t : ℕ) : Fintype (RunState n m k ℓ t) :=
  Fintype.ofEquiv _ (RunState.equivTuple n m k ℓ t).symm

instance (n m k ℓ t : ℕ) : Nonempty (RunState n m k ℓ t) :=
  ⟨(RunState.equivTuple n m k ℓ t).symm
    ((((fun _ => false, fun _ => false), (Classical.ofNonempty, Classical.ofNonempty)),
      ((Classical.ofNonempty, fun _ => false), (fun _ => false, fun _ => false))),
     (((false, false), (false, false)), ((false, false), (false, (false, false)))))⟩

instance (n m k ℓ t : ℕ) : CanHold QSys (RunState n m k ℓ t) := inferInstance

section RunOps

variable {n m k ℓ t : ℕ}

/-- Alice's post-processing message computed from `s`. -/
def RunState.msg (s : RunState n m k ℓ t) : AliceMsg n m k ℓ t :=
  aliceMsg s.x s.θ s.π s.pa s.au s.θ'

/-- Bob's `(verdict, key)` computed from `s`. -/
def RunState.finish (s : RunState n m k ℓ t) : Bool × Option (Bits ℓ) :=
  bobFinish (ℓ := ℓ) s.y s.θ' s.msg

/-- Whether Bob accepts. -/
def RunState.pass (s : RunState n m k ℓ t) : Bool := s.finish.1

/-- Key output on `A.Get` (when `s.aliceSent && s.baDelivered`). -/
def RunState.aKey (mode : RunMode) (s : RunState n m k ℓ t) : Option (Bits ℓ) :=
  if s.vbDelivered && s.pass then
    match mode with
    | .ideal => some s.kIdeal
    | _ => aliceKey s.x s.θ s.π s.pa s.θ'
  else none

/-- Key output on `B.Get` (when `s.measured && s.abDelivered`). -/
def RunState.bKey (mode : RunMode) (s : RunState n m k ℓ t) : Option (Bits ℓ) :=
  match mode with
  | .real => s.finish.2
  | .mid => if s.pass then aliceKey s.x s.θ s.π s.pa s.θ' else none
  | .ideal => if s.pass then some s.kIdeal else none

/-- Reachability normaliser on `RunState`: enforces the implication chain among the 9 flags. -/
def normRun (s : RunState n m k ℓ t) : RunState n m k ℓ t :=
  let measured := s.measured && s.ready
  let baDelivered := s.baDelivered && measured
  let answered := s.answered && s.aliceSent && baDelivered
  let abDelivered := s.abDelivered && answered
  let judged := s.judged && measured && abDelivered
  let vbDelivered := s.vbDelivered && judged
  { s with measured, baDelivered, answered, abDelivered, judged, vbDelivered }

private theorem normRun_idem (s : RunState n m k ℓ t) : normRun (normRun s) = normRun s := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_aliceSent (s : RunState n m k ℓ t) :
    normRun { normRun s with aliceSent := true } = { normRun s with aliceSent := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_answered (s : RunState n m k ℓ t)
    (h : (normRun s).aliceSent = true ∧ (normRun s).baDelivered = true) :
    normRun { normRun s with answered := true } = { normRun s with answered := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_measured (s : RunState n m k ℓ t) (y' : Bits n)
    (h : (normRun s).ready = true) :
    normRun { normRun s with y := y', measured := true } = { normRun s with y := y', measured := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_judged (s : RunState n m k ℓ t)
    (h : (normRun s).measured = true ∧ (normRun s).abDelivered = true) :
    normRun { normRun s with judged := true } = { normRun s with judged := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and] at h ⊢
  revert h; revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_taken (s : RunState n m k ℓ t) :
    normRun { normRun s with taken := true } = { normRun s with taken := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_ready (s : RunState n m k ℓ t) :
    normRun { normRun s with ready := true } = { normRun s with ready := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_taken_ready (s : RunState n m k ℓ t) :
    normRun { normRun s with taken := true, ready := true } =
      { normRun s with taken := true, ready := true } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_abDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } =
      { normRun s with abDelivered := (normRun s).abDelivered || (normRun s).answered } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_baDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } =
      { normRun s with baDelivered := (normRun s).baDelivered || (normRun s).measured } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

private theorem normRun_vbDelivered (s : RunState n m k ℓ t) :
    normRun { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } =
      { normRun s with vbDelivered := (normRun s).vbDelivered || (normRun s).judged } := by
  rcases s with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  simp only [normRun, RunState.mk.injEq, true_and]
  revert aS rd ms baD an abD jd vbD; decide

end RunOps

/-- Initial program of `RUN`. -/
def runInit (n m k ℓ t : ℕ) :
    HProg (QIface.empty (C := QSys)) (𝟙_ QSys) (Qubits n) (RunState n m k ℓ t) :=
  .draw (Bits n) inferInstance inferInstance inferInstance fun x =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ =>
  .draw (TestSet m k) inferInstance inferInstance inferInstance fun π =>
  .draw (Seed m ℓ) inferInstance inferInstance inferInstance fun pa =>
  .draw (Seed m t) inferInstance inferInstance inferInstance fun au =>
  .draw (Bits n) inferInstance inferInstance inferInstance fun θ' =>
  .draw (Bits ℓ) inferInstance inferInstance inferInstance fun kIdeal =>
  .map (vacuum n) <|
    .pure
      { x, θ, π, pa, au, θ', y := fun _ => false, kIdeal,
        aliceSent := false, taken := false, ready := false, measured := false,
        baDelivered := false, answered := false, abDelivered := false,
        judged := false, vbDelivered := false }

/-- Step handler of `RUN`. -/
def runHandle (mode : RunMode) (n m k ℓ t : ℕ) :
    (j : (PostI n m k ℓ t).Port) → (PostI n m k ℓ t).Q j → RunState n m k ℓ t →
    HProg (QIface.empty (C := QSys))
      ((PostI n m k ℓ t).qInObj j ⊗ Qubits n)
      ((PostI n m k ℓ t).qOutObj j ⊗ Qubits n)
      ((PostI n m k ℓ t).A j × RunState n m k ℓ t)
  | .inl (.inl .Start), _, s =>
      .pure ((), { s with aliceSent := true })
  | .inl (.inl .Get), _, s =>
      if s.aliceSent && s.baDelivered then
        .pure (s.aKey mode, { s with answered := true })
      else
        .pure (none, s)
  | .inl (.inr .Start), _, s =>
      if s.ready && !s.measured then
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (vacuum n ▷ Qubits n)) <|
        .meas (Bits n) inferInstance
          ((β_ (Qubits n) (Qubits n)).hom ≫ (measBB84 s.θ' ▷ Qubits n) ≫
            (λ_ (AC.reg QSys (Bits n) ⊗ Qubits n)).inv) fun y =>
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv) <|
          .pure ((), { s with y := y, measured := true })
      else
        .pure ((), s)
  | .inl (.inr .Get), _, s =>
      if s.measured && s.abDelivered then
        .pure (s.bKey mode, { s with judged := true })
      else
        .pure (none, s)
  | .inr (.inl .Take), _, s =>
      if s.aliceSent && !s.taken then
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (prepBB84 s.x s.θ ▷ Qubits n)) <|
          .pure (true, { s with taken := true })
      else
        .map ((λ_ (Qubits n)).hom ≫ (λ_ (Qubits n)).inv ≫ (vacuum n ▷ Qubits n)) <|
          .pure (false, s)
  | .inr (.inl .Put), _, s =>
      if !s.ready then
        .map ((β_ (Qubits n) (Qubits n)).hom ≫ (AC.Affine.discard (Qubits n) ▷ Qubits n)) <|
          .pure ((), { s with ready := true })
      else
        .map (AC.Affine.discard (Qubits n) ▷ Qubits n) <|
          .pure ((), s)
  | .inr (.inl .Pass), _, s =>
      if s.aliceSent && !s.taken && !s.ready then
        .map ((λ_ (Qubits n)).hom ≫ AC.Affine.discard (Qubits n) ≫ prepBB84 s.x s.θ ≫
            (λ_ (Qubits n)).inv) <|
          .pure ((), { s with taken := true, ready := true })
      else
        .pure ((), s)
  | .inr (.inr (.inl .Read)), _, s =>
      .pure (if s.answered then some s.msg else none, s)
  | .inr (.inr (.inl .Deliver)), _, s =>
      .pure ((), { s with abDelivered := s.abDelivered || s.answered })
  | .inr (.inr (.inr (.inl .Read))), _, s =>
      .pure (if s.measured then some s.θ' else none, s)
  | .inr (.inr (.inr (.inl .Deliver))), _, s =>
      .pure ((), { s with baDelivered := s.baDelivered || s.measured })
  | .inr (.inr (.inr (.inr .Read))), _, s =>
      .pure (if s.judged then some s.pass else none, s)
  | .inr (.inr (.inr (.inr .Deliver))), _, s =>
      .pure ((), { s with vbDelivered := s.vbDelivered || s.judged })

/-- **The unified flat hybrid BB84 run** (`mode ∈ {.real, .mid, .ideal}`).
Defined as an `abbrev` with opaque `runInit`/`runHandle` so `(RUN ...).S` and `(RUN ...).Q`
reduce cleanly at `reducible`/`implicit` transparency. -/
abbrev RUN (mode : RunMode) (n m k ℓ t : ℕ) : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) where
  S := RunState n m k ℓ t
  canS := inferInstance
  Q := Qubits n
  init := runInit n m k ℓ t
  handle := runHandle mode n m k ℓ t

/-- `RUN.step_written` stated directly on `RunState n m k ℓ t` and `Qubits n` so downstream `rw`s
stay type-correct under `implicit` transparency. -/
theorem RUN_step_written (mode : RunMode) (n m k ℓ t : ℕ)
    (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j) (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ writeP (X := RunState n m k ℓ t) s (Qubits n)) ≫
      (RUN mode n m k ℓ t).stepM j =
    ((RUN mode n m k ℓ t).handle j q s).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (X := RunState n m k ℓ t) r.2 (Qubits n)) :=
  (RUN mode n m k ℓ t).step_written j q s

/-! ## Fusing the 4 assumed resources `[QMEAS, [AUTH, [AUTHR, AUTHR]]]` -/

section RealWorld

variable (n m k ℓ t : ℕ)

/-- Categorical assumed resource of `post_secure`. -/
abbrev assumpRes : AC.Converter (AC.Interface.empty (C := QSys))
    (HAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t) :=
  (QMEAS n).pair ((AUTH (AliceMsg n m k ℓ t)).pair ((AUTHR (BobMsg n)).pair (AUTHR Bool)))

/-- Step 1: `[ba, vb]`. -/
abbrev baVbSys : HSystem (QIface.empty (C := QSys))
    (((AUTHR.H (BobMsg n)).sum (AUTHR.H Bool)).sum ((AUTHR.E (BobMsg n)).sum (AUTHR.E Bool))) :=
  (HSystem.par (AUTHR.hsys (BobMsg n)) (AUTHR.hsys Bool)).relabel (qMid _ _ _ _)

/-- Step 2: `[ab, [ba, vb]]`. -/
abbrev abBaVbSys : HSystem (QIface.empty (C := QSys))
    (((AUTH.H (AliceMsg n m k ℓ t)).sum ((AUTHR.H (BobMsg n)).sum (AUTHR.H Bool))).sum
      ((AUTH.E (AliceMsg n m k ℓ t)).sum ((AUTHR.E (BobMsg n)).sum (AUTHR.E Bool)))) :=
  (HSystem.par (AUTH.hsys (AliceMsg n m k ℓ t)) (baVbSys n)).relabel (qMid _ _ _ _)

/-- Step 3: `[qm, [ab, [ba, vb]]]` fused into one flat `HSystem` over `HAssump.sum EPost`. -/
abbrev assumpSys : HSystem (QIface.empty (C := QSys)) ((HAssump n m k ℓ t).sum (EPost n m k ℓ t)) :=
  (HSystem.par (QMEAS.hsys n) (abBaVbSys n m k ℓ t)).relabel (qMid _ _ _ _)

private def baseUnsumHom {H E : QIface QSys} (R : HSystem (QIface.empty (C := QSys)) (H.sum E)) :
    AC.Resource.Hom (R.res.restrict (sumFlatRel (AC.Relabel.id H.iface) (AC.Relabel.id E.iface)))
      (QIface.unsum R.res) :=
  ((AC.restrictCongrIso _ (QIface.sumRelabel H E)
    (fun j => by rcases j with h | e <;> rfl) R.res).trans (unsumIso R.res)).toHom

/-- Bridge from `assumpSys` to `assumpRes.toRes` (3 fast applications of `pairFusedHom`). -/
def assumpFusedHom :
    AC.Resource.Hom
      ((assumpSys n m k ℓ t).res.restrict (sumFlatRel (hAssumpRel n m k ℓ t) (ePostRel n m k ℓ t)))
      (assumpRes n m k ℓ t).toRes :=
  pairFusedHom (baseUnsumHom (QMEAS.hsys n))
    (pairFusedHom (baseUnsumHom (AUTH.hsys (AliceMsg n m k ℓ t)))
      (pairFusedHom (baseUnsumHom (AUTHR.hsys (BobMsg n))) (baseUnsumHom (AUTHR.hsys Bool))))

/-! ## Fusing the real world (`post` on `assumpSys`) -/

private abbrev postAssocIn :
    QRelabel ((HAssump n m k ℓ t).sum (EPost n m k ℓ t))
      ((AAssump n m k ℓ t).sum ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))) where
  f | .inl (.inl a) => .inl (.inl (.inl a))
    | .inl (.inr (.inl a)) => .inl (.inr (.inl (.inl a)))
    | .inl (.inr (.inr (.inl a))) => .inl (.inr (.inr (.inl (.inl a))))
    | .inl (.inr (.inr (.inr a))) => .inl (.inr (.inr (.inr (.inl a))))
    | .inr (.inl (.inl b)) => .inl (.inl (.inr b))
    | .inr (.inl (.inr (.inl b))) => .inl (.inr (.inl (.inr b)))
    | .inr (.inl (.inr (.inr (.inl b)))) => .inl (.inr (.inr (.inl (.inr b))))
    | .inr (.inl (.inr (.inr (.inr b)))) => .inl (.inr (.inr (.inr (.inr b))))
    | .inr (.inr e) => .inr e
  hQ j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl
  hqIn j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl
  hA j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl
  hqOut j := by rcases j with (a | a | a | a) | ((b | b | b | b) | e) <;> rfl

private abbrev postMidSwap :
    QRelabel ((KEY.A ℓ).sum ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)))
      ((BAssump n m k ℓ t).sum ((KEY.A ℓ).sum (EPost n m k ℓ t))) where
  f | .inl b => .inr (.inl b) | .inr (.inl a) => .inl a | .inr (.inr e) => .inr (.inr e)
  hQ j := by rcases j with b | a | e <;> rfl
  hqIn j := by rcases j with b | a | e <;> rfl
  hA j := by rcases j with b | a | e <;> rfl
  hqOut j := by rcases j with b | a | e <;> rfl

private abbrev postOut :
    QRelabel ((KEY.B ℓ).sum ((KEY.A ℓ).sum (EPost n m k ℓ t))) (PostI n m k ℓ t) where
  f | .inl (.inl a) => .inr (.inl a) | .inl (.inr b) => .inl b | .inr e => .inr (.inr e)
  hQ j := by rcases j with (a | b) | e <;> rfl
  hqIn j := by rcases j with (a | b) | e <;> rfl
  hA j := by rcases j with (a | b) | e <;> rfl
  hqOut j := by rcases j with (a | b) | e <;> rfl

/-- The real world fused: `assumpSys` with `post.alice` on `A` and `post.bob` on `B`. -/
abbrev realSys : HSystem (QIface.empty (C := QSys)) (PostI n m k ℓ t) :=
  ((HSystem.besideL (post.bob.hsys n m k ℓ t)
      ((HSystem.besideL (post.alice.hsys n m k ℓ t)
          ((assumpSys n m k ℓ t).relabel (postAssocIn n m k ℓ t))).relabel
        (postMidSwap n m k ℓ t))).relabel (postOut n m k ℓ t))

/-- Bridge from `realSys` to `AC.attach ((post n m k ℓ t).parL (EPostIface ...)) (assumpRes ...).toRes`. -/
def realFusedHom :
    AC.Resource.Hom ((realSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      (AC.attach ((post n m k ℓ t).parL (EPostIface n m k ℓ t)) (assumpRes n m k ℓ t).toRes) := by
  let ρin : AC.Relabel (HAssumpIface n m k ℓ t) (AAssumpIface n m k ℓ t ⊕ᵢ BAssumpIface n m k ℓ t) :=
    { f := fun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr (.inl a)) => .inr (.inl (.inl a))
        | .inl (.inr (.inr (.inl a))) => .inr (.inr (.inl (.inl a)))
        | .inl (.inr (.inr (.inr a))) => .inr (.inr (.inr (.inl a)))
        | .inr (.inl b) => .inl (.inr b)
        | .inr (.inr (.inl b)) => .inr (.inl (.inr b))
        | .inr (.inr (.inr (.inl b))) => .inr (.inr (.inl (.inr b)))
        | .inr (.inr (.inr (.inr b))) => .inr (.inr (.inr (.inr b))),
      hIn := fun x => by rcases x with (a | a | a | a) | (b | b | b | b) <;> rfl,
      hOut := fun x => by rcases x with (a | a | a | a) | (b | b | b | b) <;> rfl }
  let ρout : AC.Relabel ((KEY.A ℓ).iface ⊕ᵢ (KEY.B ℓ).iface) (KEY.H ℓ).iface :=
    { f := id, hIn := fun x => by cases x <;> rfl, hOut := fun x => by cases x <;> rfl }
  have hpost : post n m k ℓ t =
      (AC.Converter.relay ρin).comp
      ((((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).comp
        (AC.Converter.parR (KEY.A ℓ).iface (post.bob n m k ℓ t))).comp
        (AC.Converter.relay ρout)) := by
    rw [post.eq_def]; rfl
  rw [hpost]
  let mA : AC.Relabel (AAssumpIface n m k ℓ t) (AAssump n m k ℓ t).iface :=
    { f := id, hIn := fun j => by rcases j with a | a | a | a <;> rfl,
      hOut := fun j => by rcases j with a | a | a | a <;> rfl }
  let mB : AC.Relabel (BAssumpIface n m k ℓ t) (BAssump n m k ℓ t).iface :=
    { f := id, hIn := fun j => by rcases j with b | b | b | b <;> rfl,
      hOut := fun j => by rcases j with b | b | b | b <;> rfl }
  let idA : AC.Relabel (KEY.A ℓ).iface (KEY.A ℓ).iface :=
    { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl }
  let idB : AC.Relabel (KEY.B ℓ).iface (KEY.B ℓ).iface :=
    { f := id, hIn := fun _ => rfl, hOut := fun _ => rfl }
  let R0 := (assumpSys n m k ℓ t).relabel (postAssocIn n m k ℓ t)
  let R1 := HSystem.besideL (post.alice.hsys n m k ℓ t) R0
  let R2 := R1.relabel (postMidSwap n m k ℓ t)
  let R3 := HSystem.besideL (post.bob.hsys n m k ℓ t) R2
  let Z0 := (assumpRes n m k ℓ t).toRes.restrict (AC.Relabel.sum ρin (AC.Relabel.id (EPostIface n m k ℓ t)))
  let eSum : AC.Relabel (BAssumpIface n m k ℓ t ⊕ᵢ EPostIface n m k ℓ t)
      ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface :=
    { f := id, hIn := fun j => by rcases j with (b | b | b | b) | (e | e | e | e) <;> rfl,
      hOut := fun j => by rcases j with (b | b | b | b) | (e | e | e | e) <;> rfl }
  let eSumA : AC.Relabel ((KEY.A ℓ).iface ⊕ᵢ EPostIface n m k ℓ t)
      ((KEY.A ℓ).sum (EPost n m k ℓ t)).iface :=
    { f := id, hIn := fun j => by rcases j with a | (e | e | e | e) <;> rfl,
      hOut := fun j => by rcases j with a | (e | e | e | e) <;> rfl }
  -- Step A: `R0.res.restrict sumRelabel ⟶ ((Z0.restrict assoc).restrict (mA ⊕ eSum))`
  let h0 : AC.Resource.Hom
      (R0.res.restrict (QIface.sumRelabel (AAssump n m k ℓ t) ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))))
      ((Z0.restrict (AC.Relabel.assoc (AAssumpIface n m k ℓ t) (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t))).restrict
        (AC.Relabel.sum mA eSum)) :=
    ((((HSystem.relabelIso (assumpSys n m k ℓ t) (postAssocIn n m k ℓ t)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _
          ((sumFlatRel (hAssumpRel n m k ℓ t) (ePostRel n m k ℓ t)).comp
            ((AC.Relabel.sum ρin (AC.Relabel.id (EPostIface n m k ℓ t))).comp
              ((AC.Relabel.assoc (AAssumpIface n m k ℓ t) (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t)).comp
                (AC.Relabel.sum mA eSum))))
          (fun j => by rcases j with (a | a | a | a) | ((b | b | b | b) | (e | e | e | e)) <;> rfl) _).trans
        ((AC.restrictRestrictIso _ _ _).symm))).toHom.comp
      (((assumpFusedHom n m k ℓ t).restrict _).comp
        (((AC.restrictRestrictIso _ _ _).symm.trans
          (AC.restrictRestrictIso _ _ _).symm)).toHom)
  -- Step B: attach `alice.hsys` via `besideLHom`, convert to `post.alice` via `convOn_parL_iso`
  let Z0assoc := Z0.restrict (AC.Relabel.assoc (AAssumpIface n m k ℓ t) (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t))
  let h1a : AC.Resource.Hom
      (R1.res.restrict (QIface.sumRelabel (KEY.A ℓ) ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))))
      (AC.attach ((post.alice.hsys n m k ℓ t).conv.parL ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
        ((Z0assoc.restrict (AC.Relabel.sum (AC.Relabel.id _) eSum)).restrict
          (AC.Relabel.sum mA (AC.Relabel.id _)))) :=
    (HSystem.besideLHom (post.alice.hsys n m k ℓ t) R0).comp
      (AC.Resource.Hom.under _ (h0.comp
        ((AC.restrictCongrIso (AC.Relabel.sum mA eSum)
            ((AC.Relabel.sum (AC.Relabel.id _) eSum).comp (AC.Relabel.sum mA (AC.Relabel.id _)))
            (fun j => by rcases j with (a | a | a | a) | ((b | b | b | b) | (e | e | e | e)) <;> rfl)
            Z0assoc).trans
          (AC.restrictRestrictIso _ _ _).symm).toHom))
  let h1b : AC.Resource.Iso
      (AC.attach ((post.alice.hsys n m k ℓ t).conv.parL ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
        ((Z0assoc.restrict (AC.Relabel.sum (AC.Relabel.id _) eSum)).restrict
          (AC.Relabel.sum mA (AC.Relabel.id _))))
      (AC.attach ((post.alice n m k ℓ t).parL ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
        (Z0assoc.restrict (AC.Relabel.sum (AC.Relabel.id _) eSum))) :=
    (AC.restrictIdIso (AC.Relabel.sum idA (AC.Relabel.id _))
      (fun j => by rcases j with a | b <;> rfl) _).symm.trans
      (convOn_parL_iso (post.alice.hsys n m k ℓ t) mA idA _).symm
  let h1 := h1a.comp h1b.toHom
  let hpass := AC.parLPassIso (post.alice n m k ℓ t) eSum Z0assoc
  let hpar := AC.parLParLIso (post.alice n m k ℓ t) (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t) Z0
  let mMid : AC.Relabel ((KEY.A ℓ).iface ⊕ᵢ ((BAssump n m k ℓ t).sum (EPost n m k ℓ t)).iface)
      ((BAssump n m k ℓ t).iface ⊕ᵢ ((KEY.A ℓ).sum (EPost n m k ℓ t)).iface) :=
    { f := fun | .inl b => .inr (.inl b) | .inr (.inl a) => .inl a | .inr (.inr e) => .inr (.inr e),
      hIn := fun j => by rcases j with b | a | e <;> rfl,
      hOut := fun j => by rcases j with b | a | e <;> rfl }
  let Z1 := AC.attach (((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).parL (EPostIface n m k ℓ t)) Z0
  let Z1swap := Z1.restrict (AC.Relabel.midSwap (KEY.A ℓ).iface (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t))
  let h1' : AC.Resource.Hom
      (R2.res.restrict (QIface.sumRelabel (BAssump n m k ℓ t) ((KEY.A ℓ).sum (EPost n m k ℓ t))))
      ((Z1swap.restrict (AC.Relabel.sum (AC.Relabel.id _) eSumA)).restrict
        (AC.Relabel.sum mB (AC.Relabel.id _))) :=
    ((((HSystem.relabelIso R1 (postMidSwap n m k ℓ t)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _ ((QIface.sumRelabel (KEY.A ℓ) ((BAssump n m k ℓ t).sum (EPost n m k ℓ t))).comp mMid)
          (fun j => by rcases j with b | a | e <;> rfl) _).trans
        (AC.restrictRestrictIso _ _ _).symm)).toHom.comp
    (((h1.comp hpass.toHom).restrict mMid).comp
      (((AC.restrictRestrictIso _ _ _).trans
        ((AC.restrictCongrIso _
            ((AC.Relabel.assocInv (KEY.A ℓ).iface (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t)).comp
              ((AC.Relabel.midSwap (KEY.A ℓ).iface (BAssumpIface n m k ℓ t) (EPostIface n m k ℓ t)).comp
                ((AC.Relabel.sum (AC.Relabel.id _) eSumA).comp (AC.Relabel.sum mB (AC.Relabel.id _)))))
            (fun j => by rcases j with (b | b | b | b) | (a | (e | e | e | e)) <;> rfl) _).trans
          ((AC.restrictRestrictIso _ _ _).symm))).trans
        (((hpar.symm.restrict _).trans
          ((AC.restrictRestrictIso _ _ _).symm)).trans
          (AC.restrictRestrictIso _ _ _).symm)).toHom)
  -- Step C: attach `bob.hsys` via `besideLHom`, convert to `post.bob` via `convOn_parL_iso`
  let h2a := (HSystem.besideLHom (post.bob.hsys n m k ℓ t) R2).comp (AC.Resource.Hom.under _ h1')
  let h2b : AC.Resource.Iso
      (AC.attach ((post.bob.hsys n m k ℓ t).conv.parL ((KEY.A ℓ).sum (EPost n m k ℓ t)).iface)
        ((Z1swap.restrict (AC.Relabel.sum (AC.Relabel.id _) eSumA)).restrict
          (AC.Relabel.sum mB (AC.Relabel.id _))))
      (AC.attach ((post.bob n m k ℓ t).parL ((KEY.A ℓ).sum (EPost n m k ℓ t)).iface)
        (Z1swap.restrict (AC.Relabel.sum (AC.Relabel.id _) eSumA))) :=
    (AC.restrictIdIso (AC.Relabel.sum idB (AC.Relabel.id _))
      (fun j => by rcases j with b | a <;> rfl) _).symm.trans
      (convOn_parL_iso (post.bob.hsys n m k ℓ t) mB idB _).symm
  let h2 := h2a.comp h2b.toHom
  let hpass2 := AC.parLPassIso (post.bob n m k ℓ t) eSumA Z1swap
  let hpar2 := AC.parRParLIso (post.bob n m k ℓ t) (KEY.A ℓ).iface (EPostIface n m k ℓ t) Z1
  let mEnd : AC.Relabel ((KEY.B ℓ).iface ⊕ᵢ ((KEY.A ℓ).sum (EPost n m k ℓ t)).iface)
      (PostIface n m k ℓ t) :=
    { f := fun | .inl (.inl a) => .inr (.inl a) | .inl (.inr b) => .inl b | .inr e => .inr (.inr ((ePostRel n m k ℓ t).f e)),
      hIn := fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl,
      hOut := fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl }
  let hmid : AC.Resource.Hom
      ((realSys n m k ℓ t).res.restrict (postRel n m k ℓ t))
      ((AC.attach ((AC.Converter.parR (KEY.A ℓ).iface (post.bob n m k ℓ t)).parL (EPostIface n m k ℓ t)) Z1).restrict
        (AC.Relabel.sum ρout (AC.Relabel.id (EPostIface n m k ℓ t)))) :=
    ((((HSystem.relabelIso R3 (postOut n m k ℓ t)).restrict _).trans
      (AC.restrictRestrictIso _ _ _)).trans
      ((AC.restrictCongrIso _ ((QIface.sumRelabel (KEY.B ℓ) ((KEY.A ℓ).sum (EPost n m k ℓ t))).comp mEnd)
          (fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl) _).trans
        (AC.restrictRestrictIso _ _ _).symm)).toHom.comp
    (((h2.comp hpass2.toHom).restrict mEnd).comp
      (((AC.restrictRestrictIso _ _ _).trans
        ((AC.restrictCongrIso _
            ((AC.Relabel.midSwapInv (KEY.A ℓ).iface (KEY.B ℓ).iface (EPostIface n m k ℓ t)).comp
              (AC.Relabel.sum ρout (AC.Relabel.id (EPostIface n m k ℓ t))))
            (fun j => by rcases j with (a | b) | (e | e | e | e) <;> rfl) _).trans
          ((AC.restrictRestrictIso _ _ _).symm))).trans
        (hpar2.symm.restrict _)).toHom)
  let hcomp1 := AC.compParLIso (AC.Converter.relay ρin)
    ((((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).comp
      (AC.Converter.parR (KEY.A ℓ).iface (post.bob n m k ℓ t))).comp (AC.Converter.relay ρout))
    (EPostIface n m k ℓ t) (assumpRes n m k ℓ t).toRes
  let hrel1 := AC.relayParLIso ρin (EPostIface n m k ℓ t) (assumpRes n m k ℓ t).toRes
  let hcomp2 := AC.compParLIso
    (((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t)).comp
      (AC.Converter.parR (KEY.A ℓ).iface (post.bob n m k ℓ t)))
    (AC.Converter.relay ρout) (EPostIface n m k ℓ t) Z0
  let hcomp3 := AC.compParLIso ((post.alice n m k ℓ t).parL (BAssumpIface n m k ℓ t))
    (AC.Converter.parR (KEY.A ℓ).iface (post.bob n m k ℓ t)) (EPostIface n m k ℓ t) Z0
  let hrel2 := AC.relayParLIso ρout (EPostIface n m k ℓ t)
    (AC.attach ((AC.Converter.parR (KEY.A ℓ).iface (post.bob n m k ℓ t)).parL (EPostIface n m k ℓ t)) Z1)
  exact hmid.comp (hrel2.symm.toHom.comp ((AC.Resource.Iso.under _ hcomp3.symm).toHom.comp
    (hcomp2.symm.toHom.comp ((AC.Resource.Iso.under _ hrel1.symm).toHom.comp hcomp1.symm.toHom))))

/-! ## Stage S1a: Exact simulation `RUN .real ⟶ realSys` up to `normRun` -/

/-- Reconstruct `realSys.S` deterministically from `RunState`. -/
def mapRealState (s : RunState n m k ℓ t) : (realSys n m k ℓ t).S :=
  ( ⟨s.θ', s.y, s.measured, s.judged⟩,
    ⟨s.x, s.θ, s.π, s.pa, s.au, s.aliceSent, s.answered⟩,
    ( ( ⟨if s.judged then some (bobFinish (ℓ := ℓ) s.y s.θ' (aliceMsg s.x s.θ s.π s.pa s.au s.θ')).1 else none,
          s.vbDelivered⟩,
        ⟨if s.measured then some s.θ' else none, s.baDelivered⟩ ),
      ⟨if s.answered then some (aliceMsg s.x s.θ s.π s.pa s.au s.θ') else none, s.abDelivered⟩ ),
    ⟨if s.aliceSent then some (s.x, s.θ) else none, s.taken, s.ready, s.measured⟩ )

/-- Pure quantum map from `Qubits n` to `realSys.Q` (`𝟙 ⊗ (𝟙 ⊗ (((𝟙 ⊗ 𝟙) ⊗ 𝟙) ⊗ Qubits n))`). -/
def mapRealQ : Qubits n ⟶ (realSys n m k ℓ t).Q :=
  (λ_ (Qubits n)).inv ≫
  ((λ_ (𝟙_ QSys)).inv ▷ Qubits n) ≫
  (((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ▷ Qubits n) ≫
  (λ_ _).inv ≫ (λ_ _).inv

/-- State map from `RUN .real` to `realSys`. -/
def mapRealH (s : RunState n m k ℓ t) :
    Qubits n ⟶
      @AC.reg QSys _ _ (realSys n m k ℓ t).S (realSys n m k ℓ t).canS.register ⊗ (realSys n m k ℓ t).Q :=
  letI := (realSys n m k ℓ t).canS
  mapRealQ n m k ℓ t ≫ writeP (mapRealState n m k ℓ t s) (realSys n m k ℓ t).Q

local macro "post_dsimp" : tactic =>
  `(tactic| dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, mapRealQ,
      HSystem.besideL, HSystem.besideR, HSystem.relabel, HSystem.par,
      QMEAS.hsys, AUTH.hsys, AUTHR.hsys, post.alice.hsys, post.bob.hsys,
      postOut, postMidSwap, postAssocIn, qMid,
      QMEAS.QState, AUTH.QState, AUTHR.QState, KEY.QState,
      post.alice.QState, post.bob.QState, post_secure.sim.QState,
      QMEAS.O, AUTH.O, AUTHR.O, KEY.O,
      QIface.qInObj, QIface.qOutObj, QIface.sum, QIface.ofCIface, qObj,
      KEY.H, KEY.A, KEY.B, KEY.E, QMEAS.H, QMEAS.A, QMEAS.B, QMEAS.E,
      AUTH.H, AUTH.A, AUTH.B, AUTH.E, AUTHR.H, AUTHR.A, AUTHR.B, AUTHR.E,
      EPost, HAssump, AAssump, BAssump, PostI, cod,
      RunState.msg, RunState.finish, RunState.pass])

local macro "post_qroute_unit" : tactic =>
  `(tactic| ((try post_dsimp); (try repeat rw [eqToHom_refl]); refine hom_ext_unit ?_; qroute_simp; first | done | (repeat erw [eqToHom_refl]; qroute_simp)))

local macro "post_qroute_u" : tactic =>
  `(tactic| ((try post_dsimp); (try repeat rw [eqToHom_refl]); refine hom_ext_pair fun ⟨⟩ ⟨⟩ q₁ q₂ => ?_; qroute_simp; first | done | (repeat erw [eqToHom_refl]; qroute_simp)))

local macro "post_qroute_q" : tactic =>
  `(tactic| ((try post_dsimp); (try repeat rw [eqToHom_refl]); refine hom_ext_pair fun p₁ p₂ q₁ q₂ => ?_; qroute_simp; first | done | (repeat erw [eqToHom_refl]; qroute_simp)))

private theorem realSim_initN :
    (RUN .real n m k ℓ t).init.eval (fun s => writeP (normRun s) (RUN .real n m k ℓ t).Q) =
      (RUN .real n m k ℓ t).initM := by
  dsimp only [RUN, runInit, HSystem.initM]
  simp only [HProg.eval, normRun, Bool.and_false]

private theorem realSim_stepN (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canA j
    ((RUN .real n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP (normRun r.2) (RUN .real n m k ℓ t).Q) =
    ((RUN .real n m k ℓ t).handle j q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (RUN .real n m k ℓ t).Q) := by
  dsimp only
  let _ := (PostI n m k ℓ t).canA j
  rcases j with (a | b) | (e | e | e | e)
  · cases a
    · simp only [runHandle, HProg.eval, normRun_aliceSent]
    · dsimp only [runHandle]
      split_ifs with h
      · simp only [HProg.eval, normRun_answered s (Bool.and_eq_true _ _ |>.mp h)]
      · simp only [HProg.eval, normRun_idem]
  · cases b
    · dsimp only [runHandle]
      split_ifs with h
      · simp only [HProg.eval, normRun_measured s _ (Bool.and_eq_true _ _ |>.mp h).1]
      · simp only [HProg.eval, normRun_idem]
    · dsimp only [runHandle]
      split_ifs with h
      · simp only [HProg.eval, normRun_judged s (Bool.and_eq_true _ _ |>.mp h)]
      · simp only [HProg.eval, normRun_idem]
  · cases e
    · dsimp only [runHandle]; split_ifs <;> simp only [HProg.eval, normRun_taken, normRun_idem]
    · dsimp only [runHandle]; split_ifs <;> simp only [HProg.eval, normRun_ready, normRun_idem]
    · dsimp only [runHandle]; split_ifs <;> simp only [HProg.eval, normRun_taken_ready, normRun_idem]
  · cases e
    · simp only [runHandle, HProg.eval, normRun_idem]
    · simp only [runHandle, HProg.eval, normRun_abDelivered]
  · cases e
    · simp only [runHandle, HProg.eval, normRun_idem]
    · simp only [runHandle, HProg.eval, normRun_baDelivered]
  · cases e
    · simp only [runHandle, HProg.eval, normRun_idem]
    · simp only [runHandle, HProg.eval, normRun_vbDelivered]

private theorem realSim_init :
    (RUN .real n m k ℓ t).init.eval (mapRealH n m k ℓ t) = (realSys n m k ℓ t).initM := by
  rw [HSystem.initM]
  conv_lhs =>
    dsimp only [RUN, runInit]
  conv_rhs =>
    arg 1
    dsimp only [realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel, HSystem.par,
      post.bob.hsys, post.alice.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys]
    rw [post.bob.init, post.alice.init, QMEAS.init, AUTH.init, AUTHR.init, AUTHR.init]
  simp only [HProg.bind, HProg.whiskerR, HProg.whiskerL,
    HProg.eval_map, HProg.eval_pure, eval_draw_eq, mapRealH, mapRealState, mapRealQ,
    Bool.false_eq_true, ↓reduceIte]
  simp only [comp_sample_hom, sample_const]
  -- Move `θ'` (6th draw on LHS) to the front (matching `post.bob.init` on RHS).
  simp_rw [sample_comm (X := Seed m t) (Y := Bits n)]
  simp_rw [sample_comm (X := Seed m ℓ) (Y := Bits n)]
  simp_rw [sample_comm (X := TestSet m k) (Y := Bits n)]
  conv_lhs =>
    arg 2; ext x
    rw [sample_comm (X := Bits n) (Y := Bits n)]
  rw [sample_comm (X := Bits n) (Y := Bits n)]
  refine congrArg (ACLang.sample (Bits n)) (funext fun θ' =>
    congrArg (ACLang.sample (Bits n)) (funext fun x =>
      congrArg (ACLang.sample (Bits n)) (funext fun θ =>
        congrArg (ACLang.sample (TestSet m k)) (funext fun π =>
          congrArg (ACLang.sample (Seed m ℓ)) (funext fun pa =>
            congrArg (ACLang.sample (Seed m t)) (funext fun au => ?_))))))
  post_qroute_unit

private theorem mapRealH_rhs (j : (PostI n m k ℓ t).Port) (q : (PostI n m k ℓ t).Q j)
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ j
    letI := (PostI n m k ℓ t).canA j
    letI := (realSys n m k ℓ t).canS
    (writeQ q ((PostI n m k ℓ t).qIn j) ⊗ₘ mapRealH n m k ℓ t s) ≫ (realSys n m k ℓ t).stepM j =
      (((PostI n m k ℓ t).qInObj j) ◁ mapRealQ n m k ℓ t) ≫
        ((realSys n m k ℓ t).handle j q (mapRealState n m k ℓ t s)).eval
          (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut j) ⊗ₘ writeP r.2 (realSys n m k ℓ t).Q) := by
  dsimp only [mapRealH]
  let _ := (PostI n m k ℓ t).canQ j
  let _ := (PostI n m k ℓ t).canA j
  let _ := (realSys n m k ℓ t).canS
  rw [← Category.id_comp (writeQ q _), ← tensorHom_comp_tensorHom, Category.assoc,
    (realSys n m k ℓ t).step_written j q (mapRealState n m k ℓ t s), MonoidalCategory.id_tensorHom]

private theorem realSim_port_A_Start (q : (PostI n m k ℓ t).Q (.inl (.inl .Start)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Start))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Start))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inl (.inl .Start)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Start))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Start))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inl (.inl .Start)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inl (.inl .Start)) q (normRun s)).symm
  set sn := normRun s
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
    HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
    postOut, postMidSwap, postAssocIn, qMid, mapRealState]
  rw [post.alice.handle_A_Start.eq_def]
  cases aS
  · simp only [Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.whiskerL, HProg.whiskerR,
      HProg.bind, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
    rw [QMEAS.handle_A_Prepare.eq_def]
    simp only [Option.isNone_none, ↓reduceIte, HProg.whiskerL,
      HProg.bind, HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
    post_qroute_u
  · simp only [↓reduceIte, HProg.interp, HProg.whiskerL, HProg.whiskerR,
      HProg.bind, HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
    post_qroute_u

private theorem realSim_port_A_Get_anF (q : (PostI n m k ℓ t).Q (.inl (.inl .Get)))
    (s : RunState n m k ℓ t) (hanF : (normRun s).answered = false) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Get))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inl (.inl .Get)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inl (.inl .Get)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inl (.inl .Get)) q (normRun s)).symm
  set sn := normRun s
  have hba : sn.baDelivered = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  have hab : sn.abDelivered = true → sn.answered = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  have hjd : sn.judged = true → sn.measured = true ∧ sn.abDelivered = true := by
    simp only [sn, normRun, Bool.and_eq_true]; intro h; exact ⟨h.1.2, h.2⟩
  have hvb : sn.vbDelivered = true → sn.judged = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  dsimp only at hanF hba hab hjd hvb
  subst hanF
  dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
    HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
    postOut, postMidSwap, postAssocIn, qMid, mapRealState]
  rw [post.alice.handle_A_Get.eq_def]
  cases aS
  · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.interp,
      HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
      mapRealH, mapRealState, mapRealQ]
    post_qroute_u
  · cases baD
    · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_bind,
        HProg.eval_pure]
      rw [AUTHR.handle_A_Receive.eq_def]
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, HProg.interp, HProg.whiskerL,
        HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
      post_qroute_u
    · have hmsT : ms = true := hba rfl
      subst hmsT
      simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, HProg.interp,
        HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTHR.handle_A_Receive.eq_def]
      cases vbD
      · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map]
        rw [AUTH.handle_A_Send.eq_def]
        simp only [Option.isNone_none, ↓reduceIte, HProg.whiskerL, HProg.whiskerR,
          HProg.bind, HProg.eval_map]
        rw [AUTHR.handle_A_Receive.eq_def]
        simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          RunState.aKey, HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map,
          HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
        post_qroute_u
      · exact False.elim (Bool.noConfusion (hab (hjd (hvb rfl)).2))

private theorem realSim_port_A_Get_anT_vbF (q : (PostI n m k ℓ t).Q (.inl (.inl .Get)))
    (s : RunState n m k ℓ t) (hanT : (normRun s).answered = true)
    (hvbF : (normRun s).vbDelivered = false) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Get))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inl (.inl .Get)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inl (.inl .Get)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inl (.inl .Get)) q (normRun s)).symm
  set sn := normRun s
  have hba : sn.baDelivered = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  have han : sn.answered = true → sn.aliceSent = true ∧ sn.baDelivered = true := by
    simp only [sn, normRun, Bool.and_eq_true]; intro h; exact ⟨h.1.2, h.2⟩
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  dsimp only at hanT hvbF hba han
  subst hanT; subst hvbF
  have ⟨haST, hbaT⟩ := han rfl
  subst haST; subst hbaT
  have hmsT : ms = true := hba rfl
  subst hmsT
  dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
    HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
    postOut, postMidSwap, postAssocIn, qMid, mapRealState]
  rw [post.alice.handle_A_Get.eq_def]
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, HProg.interp,
    HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
  rw [AUTHR.handle_A_Receive.eq_def]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.interp,
    HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map]
  rw [AUTHR.handle_A_Receive.eq_def]
  simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    RunState.aKey, HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map,
    HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
  post_qroute_u

private theorem realSim_port_A_Get_anT_vbT_false (q : (PostI n m k ℓ t).Q (.inl (.inl .Get)))
    (s : RunState n m k ℓ t) (hanT : (normRun s).answered = true)
    (hvbT : (normRun s).vbDelivered = true)
    (hb : (bobFinish (ℓ := ℓ) (normRun s).y (normRun s).θ'
      (aliceMsg (normRun s).x (normRun s).θ (normRun s).π (normRun s).pa (normRun s).au (normRun s).θ')).1 = false) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Get))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inl (.inl .Get)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inl (.inl .Get)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inl (.inl .Get)) q (normRun s)).symm
  set sn := normRun s
  have hba : sn.baDelivered = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  have han : sn.answered = true → sn.aliceSent = true ∧ sn.baDelivered = true := by
    simp only [sn, normRun, Bool.and_eq_true]; intro h; exact ⟨h.1.2, h.2⟩
  have hvb : sn.vbDelivered = true → sn.judged = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  dsimp only at hanT hvbT hb hba han hvb
  subst hanT; subst hvbT
  have ⟨haST, hbaT⟩ := han rfl
  subst haST; subst hbaT
  have hmsT : ms = true := hba rfl
  subst hmsT
  have hjdT : jd = true := hvb rfl
  subst hjdT
  dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
    HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
    postOut, postMidSwap, postAssocIn, qMid, mapRealState]
  rw [post.alice.handle_A_Get.eq_def]
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, HProg.interp,
    HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
  rw [AUTHR.handle_A_Receive.eq_def]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.interp,
    HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map]
  rw [AUTHR.handle_A_Receive.eq_def]
  simp only [hb, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    RunState.aKey, RunState.pass, RunState.finish, RunState.msg,
    HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
    mapRealH, mapRealState, mapRealQ]
  post_qroute_u

private theorem realSim_port_A_Get_anT_vbT_true (q : (PostI n m k ℓ t).Q (.inl (.inl .Get)))
    (s : RunState n m k ℓ t) (hanT : (normRun s).answered = true)
    (hvbT : (normRun s).vbDelivered = true)
    (hb : (bobFinish (ℓ := ℓ) (normRun s).y (normRun s).θ'
      (aliceMsg (normRun s).x (normRun s).θ (normRun s).π (normRun s).pa (normRun s).au (normRun s).θ')).1 = true) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inl .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inl .Get))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inl (.inl .Get)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inl .Get))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inl (.inl .Get)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inl (.inl .Get)) q (normRun s)).symm
  set sn := normRun s
  have hba : sn.baDelivered = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  have han : sn.answered = true → sn.aliceSent = true ∧ sn.baDelivered = true := by
    simp only [sn, normRun, Bool.and_eq_true]; intro h; exact ⟨h.1.2, h.2⟩
  have hvb : sn.vbDelivered = true → sn.judged = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  dsimp only at hanT hvbT hb hba han hvb
  subst hanT; subst hvbT
  have ⟨haST, hbaT⟩ := han rfl
  subst haST; subst hbaT
  have hmsT : ms = true := hba rfl
  subst hmsT
  have hjdT : jd = true := hvb rfl
  subst hjdT
  dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
    HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
    postOut, postMidSwap, postAssocIn, qMid, mapRealState]
  rw [post.alice.handle_A_Get.eq_def]
  simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, HProg.interp,
    HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
  rw [AUTHR.handle_A_Receive.eq_def]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, HProg.interp,
    HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map]
  rw [AUTHR.handle_A_Receive.eq_def]
  simp only [hb, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    RunState.aKey, RunState.pass, RunState.finish, RunState.msg,
    HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
    mapRealH, mapRealState, mapRealQ]
  post_qroute_u

private theorem realSim_port_B_Start (q : (PostI n m k ℓ t).Q (.inl (.inr .Start)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr .Start))
    letI := (PostI n m k ℓ t).canA (.inl (.inr .Start))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inl (.inr .Start)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inr .Start))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inr .Start))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inl (.inr .Start)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inl (.inr .Start)) q (normRun s)).symm
  set sn := normRun s
  have hjd : sn.judged = true → sn.measured = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact fun h => h.1.2
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  dsimp only at hjd
  dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
    HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
    postOut, postMidSwap, postAssocIn, qMid, mapRealState]
  rw [post.bob.handle_B_Start.eq_def]
  cases ms
  · have hjdF : jd = false := by
      cases jd with
      | false => rfl
      | true => exact absurd (hjd rfl) Bool.false_ne_true
    subst hjdF
    cases rd
    · simp only [Bool.false_and, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
        HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_B_Measure.eq_def]
      simp only [Bool.not_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
        HProg.interp, HProg.whiskerL, HProg.bind, HProg.eval_map,
        HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
      post_qroute_u
    · simp only [Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
        HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [QMEAS.handle_B_Measure.eq_def]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure, HProg.eval_meas, ← Category.assoc,
        AC.Register.comp_case]
      post_dsimp
      let _ := (realSys n m k ℓ t).canS
      refine case_eq_of_factor
        (p := (λ_ (𝟙_ QSys)).inv ≫ (𝟙_ QSys ◁ (λ_ (𝟙_ QSys)).inv) ≫
          (𝟙_ QSys ◁ (𝟙_ QSys ◁ ((λ_ (𝟙_ QSys)).inv ≫ ((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ≫
            (((λ_ (𝟙_ QSys)).inv ▷ 𝟙_ QSys) ▷ 𝟙_ QSys)))))
        (q := 𝟙 (Qubits n))
        ?_ ?_
      · post_qroute_u
      · intro y'
        rw [AUTHR.handle_B_Send.eq_def]
        simp only [Option.isNone_none, Bool.false_eq_true, ↓reduceIte, HProg.whiskerL,
          HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
          mapRealH, mapRealState, mapRealQ]
        post_qroute_u
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, HProg.interp,
      HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
      mapRealH, mapRealState, mapRealQ]
    post_qroute_u

private theorem realSim_port_B_Get (q : (PostI n m k ℓ t).Q (.inl (.inr .Get)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inl (.inr .Get))
    letI := (PostI n m k ℓ t).canA (.inl (.inr .Get))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inl (.inr .Get)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inl (.inr .Get))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inl (.inr .Get))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inl (.inr .Get)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inl (.inr .Get)) q (normRun s)).symm
  set sn := normRun s
  have hab : sn.abDelivered = true → sn.answered = true := by
    simp only [sn, normRun, Bool.and_eq_true]; exact And.right
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  dsimp only at hab
  dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
    HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
    postOut, postMidSwap, postAssocIn, qMid, mapRealState]
  rw [post.bob.handle_B_Get.eq_def]
  cases ms
  · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HProg.interp,
      HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
      mapRealH, mapRealState, mapRealQ]
    post_qroute_u
  · cases abD
    · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map,
        HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_B_Receive.eq_def]
      simp only [Bool.not_false, ↓reduceIte, HProg.interp, HProg.whiskerL,
        HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
      post_qroute_u
    · have hanT : an = true := hab rfl
      subst hanT
      simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, HProg.interp,
        HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_bind, HProg.eval_pure]
      rw [AUTH.handle_B_Receive.eq_def]
      cases jd
      · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          HProg.interp, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_bind,
          HProg.eval_pure]
        rw [AUTHR.handle_B_Send.eq_def]
        simp only [Option.isNone_none, ↓reduceIte, RunState.bKey, RunState.finish,
          RunState.msg, HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map,
          HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
        post_qroute_u
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, RunState.bKey,
          RunState.finish, RunState.msg, HProg.interp, HProg.whiskerL, HProg.whiskerR,
          HProg.bind, HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]
        post_qroute_u

private theorem realSim_port_qm (e : (QMEAS.E n).Port) (q : (PostI n m k ℓ t).Q (.inr (.inl e)))
    (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inl e))
    letI := (PostI n m k ℓ t).canA (.inr (.inl e))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inr (.inl e)) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inl e))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inl e))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inr (.inl e)) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inr (.inl e)) q (normRun s)).symm
  set sn := normRun s
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  cases e
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [QMEAS.handle_E_Take.eq_def]
    cases aS <;> cases tk
    all_goals
      simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
        mapRealH, mapRealState, mapRealQ]
      post_qroute_u
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [QMEAS.handle_E_Put.eq_def]
    cases rd
    all_goals
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
        mapRealH, mapRealState, mapRealQ]
      post_qroute_q
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [QMEAS.handle_E_Pass.eq_def]
    cases aS <;> cases tk <;> cases rd
    all_goals
      simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, HProg.whiskerL, HProg.bind, HProg.eval_map, HProg.eval_pure,
        mapRealH, mapRealState, mapRealQ]
      post_qroute_u

private theorem realSim_port_ab (e : (AUTH.E (AliceMsg n m k ℓ t)).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inl e)))) (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr (.inl e)))
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inl e)))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inr (.inr (.inl e))) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inl e)))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inr (.inl e)))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inr (.inr (.inl e))) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inr (.inr (.inl e))) q (normRun s)).symm
  set sn := normRun s
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  cases e
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [AUTH.handle_E_Read.eq_def]
    cases an <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, HProg.whiskerL, HProg.whiskerR, HProg.bind,
        HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]; post_qroute_u)
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [AUTH.handle_E_Deliver.eq_def]
    cases an <;> cases abD <;>
      (simp only [Bool.false_eq_true, Bool.or_false, Bool.or_true,
        Option.isSome_none, Option.isSome_some, ↓reduceIte,
        HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
        mapRealH, mapRealState, mapRealQ]; post_qroute_u)

private theorem realSim_port_ba (e : (AUTHR.E (BobMsg n)).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inr (.inl e))))) (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr (.inr (.inl e))))
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inl e))))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inr (.inr (.inr (.inl e)))) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inl e))))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inr (.inr (.inl e))))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inr (.inr (.inr (.inl e)))) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inr (.inr (.inr (.inl e)))) q (normRun s)).symm
  set sn := normRun s
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  cases e
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [AUTHR.handle_E_Read.eq_def]
    cases ms <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, HProg.whiskerL, HProg.whiskerR, HProg.bind,
        HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]; post_qroute_u)
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [AUTHR.handle_E_Deliver.eq_def]
    cases ms <;> cases baD <;>
      (simp only [Bool.false_eq_true, Bool.or_false, Bool.or_true,
        Option.isSome_none, Option.isSome_some, ↓reduceIte,
        HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
        mapRealH, mapRealState, mapRealQ]; post_qroute_u)

private theorem realSim_port_vb (e : (AUTHR.E Bool).Port)
    (q : (PostI n m k ℓ t).Q (.inr (.inr (.inr (.inr e))))) (s : RunState n m k ℓ t) :
    letI := (PostI n m k ℓ t).canQ (.inr (.inr (.inr (.inr e))))
    letI := (PostI n m k ℓ t).canA (.inr (.inr (.inr (.inr e))))
    letI := (realSys n m k ℓ t).canS
    ((RUN .real n m k ℓ t).handle (.inr (.inr (.inr (.inr e)))) q (normRun s)).eval
      (fun r => writeQ r.1 ((PostI n m k ℓ t).qOut (.inr (.inr (.inr (.inr e))))) ⊗ₘ mapRealH n m k ℓ t r.2) =
    (writeQ q ((PostI n m k ℓ t).qIn (.inr (.inr (.inr (.inr e))))) ⊗ₘ mapRealH n m k ℓ t (normRun s)) ≫
      (realSys n m k ℓ t).stepM (.inr (.inr (.inr (.inr e)))) := by
  refine Eq.trans ?_ (mapRealH_rhs n m k ℓ t (.inr (.inr (.inr (.inr e)))) q (normRun s)).symm
  set sn := normRun s
  rcases sn with ⟨x, θ, π, pa, au, θ', y, kIdeal, aS, tk, rd, ms, baD, an, abD, jd, vbD⟩
  cases e
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [AUTHR.handle_E_Read.eq_def]
    cases jd <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, HProg.whiskerL, HProg.whiskerR, HProg.bind,
        HProg.eval_map, HProg.eval_pure, mapRealH, mapRealState, mapRealQ]; post_qroute_u)
  · dsimp only [RUN, runHandle, realSys, assumpSys, abBaVbSys, baVbSys, HSystem.besideL, HSystem.relabel,
      HSystem.par, post.alice.hsys, post.bob.hsys, QMEAS.hsys, AUTH.hsys, AUTHR.hsys,
      postOut, postMidSwap, postAssocIn, qMid, mapRealState]
    rw [AUTHR.handle_E_Deliver.eq_def]
    cases jd <;> cases vbD <;>
      (simp only [Bool.false_eq_true, Bool.or_false, Bool.or_true,
        Option.isSome_none, Option.isSome_some, ↓reduceIte,
        HProg.whiskerL, HProg.whiskerR, HProg.bind, HProg.eval_map, HProg.eval_pure,
        mapRealH, mapRealState, mapRealQ]; post_qroute_u)

/-- **Stage S1a**: `RUN .real` simulates `realSys` up to `normRun`. -/
def realSimHomOn : AC.Resource.HomOn (RUN .real n m k ℓ t).res (realSys n m k ℓ t).res :=
  HSystem.homOn_of_ports (RUN .real n m k ℓ t) (realSys n m k ℓ t)
    normRun (mapRealH n m k ℓ t) (realSim_initN n m k ℓ t) (realSim_stepN n m k ℓ t)
    (realSim_init n m k ℓ t) fun j q (s : RunState n m k ℓ t) => by
      rcases j with (a | b) | (e | e | e | e)
      · cases a
        · exact realSim_port_A_Start n m k ℓ t q s
        · cases h : (normRun s).answered
          · exact realSim_port_A_Get_anF n m k ℓ t q s h
          · cases hv : (normRun s).vbDelivered
            · exact realSim_port_A_Get_anT_vbF n m k ℓ t q s h hv
            · cases hb : (bobFinish (ℓ := ℓ) (normRun s).y (normRun s).θ'
                (aliceMsg (normRun s).x (normRun s).θ (normRun s).π (normRun s).pa (normRun s).au (normRun s).θ')).1
              · exact realSim_port_A_Get_anT_vbT_false n m k ℓ t q s h hv hb
              · exact realSim_port_A_Get_anT_vbT_true n m k ℓ t q s h hv hb
      · cases b
        · exact realSim_port_B_Start n m k ℓ t q s
        · exact realSim_port_B_Get n m k ℓ t q s
      · exact realSim_port_qm n m k ℓ t e q s
      · exact realSim_port_ab n m k ℓ t e q s
      · exact realSim_port_ba n m k ℓ t e q s
      · exact realSim_port_vb n m k ℓ t e q s

/-- **Stage S1a**: every distinguisher observes the exact same probability on the real world
(`post` on `[QMEAS, [AUTH, [AUTHR, AUTHR]]]`) and on `RUN .real`. -/
theorem obs_real_eq_run (D : AC.Distinguisher (PostIface n m k ℓ t)) :
    AC.obs (((assumpRes n m k ℓ t).comp ((post n m k ℓ t).parL (EPostIface n m k ℓ t))).comp D) =
      (AC.attach D ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs := by
  rw [AC.obs_comp, AC.toRes_comp]
  let h1 := ((realSimHomOn n m k ℓ t).restrict (postRel n m k ℓ t))
  have h1eq : (AC.attach D ((RUN .real n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs =
      (AC.attach D ((realSys n m k ℓ t).res.restrict (postRel n m k ℓ t))).obs :=
    (h1.normalSelf.under D).obs_eq.symm.trans (h1.normalHom.under D).obs_eq
  exact ((realFusedHom n m k ℓ t).under D).obs_eq.symm.trans h1eq.symm

end RealWorld

end

end ACBB84.PostRun
