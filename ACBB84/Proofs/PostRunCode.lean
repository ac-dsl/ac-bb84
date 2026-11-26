/-
# `post_secure`, S1: the eager run and the real protocol's shape, as code against the copies

Both systems' steps are code run against the same copies (`F1`), with state that does not take part: KEY's fields on
the eager run's side, Alice's converter on the real one's. Running through a converter that only passes a port on is
running against the system beneath, its state carried alongside (`run_carry`), so each port of the comparison
is an equation of code (the simulator's block against the party's handler).
-/
import ACBB84.Proofs.PostRunHom

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {P : Interface C}

/-- The right half's ports. -/
@[reducible] def inrR (P P' : Interface C) : Relabel (P ⊕ᵢ P') P' := ⟨Sum.inr, fun _ => rfl, fun _ => rfl⟩

/-- **Two resources side by side, seen on the right one's ports**: the right one, the left one's state beside. -/
def parInrIso (R : Resource P) {P' : Interface C} (R' : Resource P') :
    Resource.Iso ((AC.Resource.par R R').restrict (inrR P P')) (R'.withRight R.State R.init) where
  e := Iso.refl _
  init := by
    simp only [Resource.restrict_init, Resource.par, Resource.withRight, Iso.refl_hom, tensorHom_def']
    exact Category.comp_id (obj := C) _
  step j := by
    simp only [Resource.restrict_step, Resource.par, Resource.withRight, Iso.refl_hom, eqToHom_refl, id_whiskerRight,
      Category.id_comp]
    simp

/-- **A bystander beside a resource, restricted**: the restricted resource, the bystander beside. -/
def withRightRestrictIso (R : Resource P) (E : C) (e : 𝟙_ C ⟶ E) {Q : Interface C} (m : Relabel P Q) :
    Resource.Iso ((R.withRight E e).restrict m) ((R.restrict m).withRight E e) where
  e := Iso.refl _
  init := by simp
  step j := by
    simp only [Resource.restrict_step, Resource.withRight, Iso.refl_hom, Category.assoc]
    erw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    rw [associator_inv_naturality_left_assoc, ← associator_naturality_left]
    erw [comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc]
    rfl

/-- A system on a sum, seen on its right ports, is the system restricted to them. -/
def rightIso [Model C] [Classical C] {A I : QIface C} (X : WRes (A.sum I)) :
    Resource.Iso X.right.res (X.res.restrict (P := (A.sum I).iface) ⟨Sum.inr, fun _ => rfl, fun _ => rfl⟩) where
  e := Iso.refl _
  init := by simp
  step j := by simp

/-- A relabelled system is the system restricted. -/
def relabelIso [Model C] [Classical C] {I J : QIface C} (X : WRes I) (m : QRelabel I J) :
    Resource.Iso (X.relabel m).res (X.res.restrict m.toRelabel) where
  e := Iso.refl _
  init := by simp
  step j := by simp

/-- A system on a sum, seen on its left ports, is the system restricted to them. -/
def leftIso [Model C] [Classical C] {A I : QIface C} (X : WRes (A.sum I)) :
    Resource.Iso X.left.res (X.res.restrict (P := (A.sum I).iface) ⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩) where
  e := Iso.refl _
  init := by simp
  step j := by simp

/-- The right half, as a restriction. -/
def restrictRIso {P' : Interface C} (R : Resource (P ⊕ᵢ P')) : Resource.Iso (R.restrict (inrR P P')) R.restrictR where
  e := Iso.refl _
  init := by simp
  step j := by simp

/-- **A bystander beside isomorphic resources.** -/
def withRightIso {R S : Resource P} (h : Resource.Iso R S) (E : C) (e : 𝟙_ C ⟶ E) :
    Resource.Iso (R.withRight E e) (S.withRight E e) where
  e := whiskerRightIso h.e E
  init := by
    simp only [Resource.withRight, whiskerRightIso_hom, Category.assoc, ← comp_whiskerRight, h.init]
  step j := by
    simp only [Resource.withRight, whiskerRightIso_hom, Category.assoc]
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, h.step, comp_whiskerRight_assoc,
      associator_inv_naturality_middle_assoc]

/-- **A renamed code, run**: the code run against the resource restricted. -/
theorem run_toProg_rename [Model C] [Classical C] {Q : Interface C} (R : Resource P) (m : Relabel P Q)
    {Γ Δ : List C} {α : Type} {B : C} (c : QCode Q Γ Δ α) (f : α → (ctx Δ ⟶ B)) :
    run R ((c.rename m).toProg fun a => .ret (f a)) = run (R.restrict m) (c.toProg fun a => .ret (f a)) := by
  rw [show (fun a => Prog.ret (P := P) (f a)) = fun a => (Prog.ret (P := Q) (f a)).rename m from rfl,
    QCode.toProg_rename, run_rename]

/-- **Maps that absorb a pinch of every field are equal if equal on every value of the fields written.** -/
theorem ext_written [Model C] [Classical C] (qf : List C) (X : C) {D : C} (Ts : List (RegTy C))
    (A B : X ⊗ ctx (regs Ts ++ᶜ qf) ⟶ D) (hA : (X ◁ pinS qf (allOf Ts) Ts) ≫ A = A)
    (hB : (X ◁ pinS qf (allOf Ts) Ts) ≫ B = B)
    (h : ∀ v, (X ◁ writeAll [] qf Ts v) ≫ A = (X ◁ writeAll [] qf Ts v) ≫ B) : A = B := by
  rw [← hA, ← hB]
  exact pinS_ext qf X Ts A B h

/-- **A continuation's results, written into registers**: the run writing them, then the continuation read off. -/
theorem run_toProg_enc [Model C] [Classical C] (R : Resource P) {Γ Δ : List C} {α : Type} {B : C}
    (As : List (RegTy C)) (c : QCode P Γ Δ α) (e : α → Vals As) (F : Vals As → (ctx Δ ⟶ B)) :
    run R (c.toProg fun a => .ret (F (e a))) =
      run R (c.toProg fun a => .ret (writeAll [] Δ As (e a))) ≫ (readE Δ As F ▷ R.State) := by
  have h : (fun a => Prog.ret (P := P) (F (e a))) =
      fun a => (Prog.ret (writeAll [] Δ As (e a))).comp (Prog.ret (readE Δ As F)) := by
    funext a
    simp only [Prog.comp, Prog.precomp, writeAll_readE]
  rw [h, QCode.toProg_comp, run_comp]
  rfl

/-- **A run against a resource simulated by another with a bystander written**: the run against the other, the
bystander's value put back after, then a left inverse of the simulation's map, which the map after absorbs. -/
theorem run_bystander {R F : Resource P} {E : C} {e : 𝟙_ C ⟶ E} (H : Resource.Hom R (F.withRight E e))
    {X X' : C} (w : X ⟶ R.State) (wF : X' ⟶ F.State) (wE : 𝟙_ C ⟶ E) (jX : X ⟶ X' ⊗ 𝟙_ C)
    (hw : w ≫ H.h = jX ≫ (wF ⊗ₘ wE)) (g : F.State ⊗ E ⟶ R.State) {A B D : C} (post : B ⊗ R.State ⟶ D)
    (hpost : (B ◁ (H.h ≫ g)) ≫ post = post) (p : Prog P A B) :
    (A ◁ w) ≫ run R p ≫ post =
      (A ◁ jX) ≫ (α_ A X' (𝟙_ C)).inv ≫ (((A ◁ wF) ≫ run F p) ▷ 𝟙_ C) ≫ (α_ B F.State (𝟙_ C)).hom ≫
        (B ◁ (F.State ◁ wE)) ≫ (B ◁ g) ≫ post := by
  have key : (A ◁ (wF ⊗ₘ wE)) ≫ (α_ A F.State E).inv ≫ (run F p ▷ E) ≫ (α_ B F.State E).hom =
      (α_ A X' (𝟙_ C)).inv ≫ (((A ◁ wF) ≫ run F p) ▷ 𝟙_ C) ≫ (α_ B F.State (𝟙_ C)).hom ≫
        (B ◁ (F.State ◁ wE)) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
      associator_naturality_right, comp_whiskerRight]
    simp only [Category.assoc]
  conv_lhs => rw [← hpost]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% (run_hom H p),
    ← MonoidalCategory.whiskerLeft_comp_assoc, hw, run_withRight, MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc] at key ⊢
  rw [reassoc_of% key]

/-- **The run of a code against `F`, from `wF` written, with a unit beside**: what does not depend on the bystander. -/
noncomputable def bystandedCore (F : Resource P) {A B : C} (p : Prog P A B) {X' : C} (wF : X' ⟶ F.State) :
    A ⊗ (X' ⊗ 𝟙_ C) ⟶ B ⊗ (F.State ⊗ 𝟙_ C) :=
  (α_ A X' (𝟙_ C)).inv ≫ (((A ◁ wF) ≫ run F p) ▷ 𝟙_ C) ≫ (α_ B F.State (𝟙_ C)).hom

/-- **A run with a bystander written**: the run against `F` from `wF` written, the bystander's value `wE` put
back beside. -/
noncomputable def bystanded (F : Resource P) {A B : C} (p : Prog P A B) {X' E : C} (wF : X' ⟶ F.State)
    (wE : 𝟙_ C ⟶ E) : A ⊗ (X' ⊗ 𝟙_ C) ⟶ B ⊗ (F.State ⊗ E) :=
  bystandedCore F p wF ≫ (B ◁ (F.State ◁ wE))

omit [SymmetricCategory C] in
/-- **A run, pushed through a simulation onto a resource with a bystander, from the state written**: the run of the
same code against the resource beneath, `bystanded`. (`run_bystander` without the map back.) -/
theorem run_hom_bystander {R F : Resource P} {E : C} {e : 𝟙_ C ⟶ E} (H : Resource.Hom R (F.withRight E e))
    {X X' : C} (w : X ⟶ R.State) (wF : X' ⟶ F.State) (wE : 𝟙_ C ⟶ E) (jX : X ⟶ X' ⊗ 𝟙_ C)
    (hw : w ≫ H.h = jX ≫ (wF ⊗ₘ wE)) {A B : C} (p : Prog P A B) :
    (A ◁ w) ≫ run R p ≫ (B ◁ H.h) = (A ◁ jX) ≫ bystanded F p wF wE := by
  have key : (A ◁ (wF ⊗ₘ wE)) ≫ (α_ A F.State E).inv ≫ (run F p ▷ E) ≫ (α_ B F.State E).hom =
      bystanded F p wF wE := by
    rw [bystanded, bystandedCore, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
      associator_naturality_right, comp_whiskerRight]
    simp only [Category.assoc]
  rw [run_hom H p, ← MonoidalCategory.whiskerLeft_comp_assoc, hw, run_withRight,
    MonoidalCategory.whiskerLeft_comp_assoc, ← key]

end ACLang

namespace ACBB84

variable {n m k ℓ t : ℕ}

variable (n m k ℓ t) in
/-- Bob's faces, among the simulator's ports. -/
noncomputable def bobInSIc : Relabel (SIc n m k ℓ t) ((QMEAS.B n).iface ⊕ᵢ
    ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface))) where
  f
    | .inl q => .inr (.inl (.inl (.inr q)))
    | .inr (.inl r) => .inr (.inl (.inr (.inl (.inr r))))
    | .inr (.inr (.inl s)) => .inr (.inl (.inr (.inr (.inl (.inr s)))))
    | .inr (.inr (.inr s)) => .inr (.inl (.inr (.inr (.inr (.inr s)))))
  hIn j := by rcases j with _ | _ | _ | _ <;> rfl
  hOut j := by rcases j with _ | _ | _ | _ <;> rfl

variable (n m k ℓ t) in
/-- Bob's faces, among the copies' ports. -/
noncomputable def bobInF1 : Relabel (OR n m k ℓ t).iface ((QMEAS.B n).iface ⊕ᵢ
    ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface))) where
  f
    | .inl q => .inl (.inl (.inr q))
    | .inr (.inl r) => .inr (.inl (.inl (.inr r)))
    | .inr (.inr (.inl s)) => .inr (.inr (.inl (.inl (.inr s))))
    | .inr (.inr (.inr s)) => .inr (.inr (.inr (.inl (.inr s))))
  hIn j := by rcases j with _ | _ | _ | _ <;> rfl
  hOut j := by rcases j with _ | _ | _ | _ <;> rfl

variable (n m k ℓ t) in
/-- KEY's and the copies' fields, split: the copies' state, KEY's beside. -/
noncomputable def hK : ctx (regs (PK n m k ℓ t).Ts ++ᶜ (PK n m k ℓ t).qf) ⟶
    ctx (regs (F1 n m k ℓ t).Ts ++ᶜ (F1 n m k ℓ t).qf) ⊗ ctx (regs (XK ℓ).Ts ++ᶜ (XK ℓ).qf) :=
  (HK n m k ℓ t).h

/-- **On Bob's ports, the simulator's copies are the copies, KEY's state beside.** -/
noncomputable def homE_bob : Resource.Hom (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict
      (bobInSIc n m k ℓ t))
    (((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)).withRight (XK ℓ).res.State (XK ℓ).res.init) := by
  let mS := (σSI n m k ℓ t).comp (bobInSIc n m k ℓ t)
  let inr' : Relabel ((KEY.H ℓ).sum (SIq n m k ℓ t)).iface (SIq n m k ℓ t).iface := ⟨Sum.inr, fun _ => rfl, fun _ => rfl⟩
  let mE := (ρs n m k ℓ t).toRelabel.comp (inr'.comp mS)
  let mU := (QIface.unsumRelabel (KEY.O ℓ) (OR n m k ℓ t)).comp mE
  have hE : ∀ j, mU.f j = ((inrR _ _).comp (bobInF1 n m k ℓ t)).f j := by
    intro j; rcases j with _ | _ | _ | _ <;> rfl
  let h1 := (restrictRestrictIso (σSI n m k ℓ t) (bobInSIc n m k ℓ t) (Xs n m k ℓ t).right.res).toHom
  let h2 := ((rightIso (Xs n m k ℓ t)).restrict mS).toHom
  let h3 := (restrictRestrictIso inr' mS (Xs n m k ℓ t).res).toHom
  let h4 := ((relabelIso (PK n m k ℓ t) (ρs n m k ℓ t)).restrict (inr'.comp mS)).toHom
  let h5 := (restrictRestrictIso (ρs n m k ℓ t).toRelabel (inr'.comp mS) (PK n m k ℓ t).res).toHom
  let h6 := (HK n m k ℓ t).restrict mE
  let h6' := (restrictRestrictIso (QIface.unsumRelabel (KEY.O ℓ) (OR n m k ℓ t)) mE
    (AC.Resource.par (XK ℓ).res (F1 n m k ℓ t).res)).toHom
  let h7 := (restrictCongrIso mU ((inrR _ _).comp (bobInF1 n m k ℓ t)) hE
    (AC.Resource.par (XK ℓ).res (F1 n m k ℓ t).res)).toHom
  let h8 := (restrictRestrictIso (inrR _ _) (bobInF1 n m k ℓ t)
    (AC.Resource.par (XK ℓ).res (F1 n m k ℓ t).res)).symm.toHom
  let h9 := ((parInrIso (XK ℓ).res (F1 n m k ℓ t).res).restrict (bobInF1 n m k ℓ t)).toHom
  let h10 := (withRightRestrictIso (F1 n m k ℓ t).res (XK ℓ).res.State (XK ℓ).res.init (bobInF1 n m k ℓ t)).toHom
  exact h1.comp (h2.comp (h3.comp (h4.comp (h5.comp (h6.comp (h6'.comp (h7.comp (h8.comp (h9.comp h10)))))))))

variable (n m k ℓ t) in
/-- Bob's faces, among Alice's bystanders. -/
@[reducible] noncomputable def bobInA := (QIface.sumRelabel (IB n m k ℓ t) (IE n m k ℓ t)).comp
  ((⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩ : Relabel ((IB n m k ℓ t).iface ⊕ᵢ (IE n m k ℓ t).iface) (IB n m k ℓ t).iface).comp
    (sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool)))

/-- **On Bob's ports, the real world's copies are the copies, Alice's state beside.** -/
noncomputable def homR_bob : Resource.Hom ((Xb n m k ℓ t).left.res.restrict
      (sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool)))
    (((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)).withRight (aliceY n m k ℓ t).conv.State
      (aliceY n m k ℓ t).conv.init) := by
  let s4 := sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool)
  let inl' : Relabel ((IB n m k ℓ t).sum ((KEY.A ℓ).sum (IE n m k ℓ t))).iface (IB n m k ℓ t).iface :=
    ⟨Sum.inl, fun _ => rfl, fun _ => rfl⟩
  let mR := (ρb n m k ℓ t).toRelabel.comp (inl'.comp s4)
  let A := (IB n m k ℓ t).sum (IE n m k ℓ t)
  let X' := (Xa n m k ℓ t).res.restrict (QIface.sumRelabel (IA n m k ℓ t) A)
  let α := (aliceY n m k ℓ t).conv
  let mU := (QIface.unsumRelabel (KEY.A ℓ) A).comp mR
  have hU : ∀ j, mU.f j = ((inrR _ _).comp (bobInA n m k ℓ t)).f j := by
    intro j; rcases j with _ | _ | _ | _ <;> rfl
  let mF := (ρa n m k ℓ t).toRelabel.comp ((QIface.sumRelabel (IA n m k ℓ t) A).comp
    ((inrR _ _).comp (bobInA n m k ℓ t)))
  have hF : ∀ j, mF.f j = (bobInF1 n m k ℓ t).f j := by
    intro j; rcases j with _ | _ | _ | _ <;> rfl
  -- the copies, on Bob's ports
  let iF : Resource.Iso (X'.restrictR.restrict (bobInA n m k ℓ t)) ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) :=
    ((restrictRIso X').symm.restrict _).trans ((restrictRestrictIso _ _ _).trans
      ((restrictRestrictIso _ _ _).trans (((relabelIso (F1 n m k ℓ t) (ρa n m k ℓ t)).restrict _).trans
        ((restrictRestrictIso _ _ _).trans (restrictCongrIso mF _ hF _)))))
  let h1 := ((leftIso (Xb n m k ℓ t)).restrict s4).toHom
  let h2 := (restrictRestrictIso inl' s4 (Xb n m k ℓ t).res).toHom
  let h3 := ((relabelIso (Fa n m k ℓ t) (ρb n m k ℓ t)).restrict (inl'.comp s4)).toHom
  let h4 := (restrictRestrictIso (ρb n m k ℓ t).toRelabel (inl'.comp s4) (Fa n m k ℓ t).res).toHom
  let h5 := (Ha n m k ℓ t).restrict mR
  let h6 := (restrictRestrictIso (QIface.unsumRelabel (KEY.A ℓ) A) mR (attach (α.parL A.iface) X')).toHom
  let h7 := (restrictCongrIso mU ((inrR _ _).comp (bobInA n m k ℓ t)) hU (attach (α.parL A.iface) X')).toHom
  let h8 := (restrictRestrictIso (inrR _ _) (bobInA n m k ℓ t) (attach (α.parL A.iface) X')).symm.toHom
  let h9 := ((restrictRIso (attach (α.parL A.iface) X')).restrict (bobInA n m k ℓ t)).toHom
  let h10 := ((parLRestrictR (α := α) X').restrict (bobInA n m k ℓ t)).toHom
  let h11 := ((carryIso X'.restrictR α.State α.init).restrict (bobInA n m k ℓ t)).toHom
  let h12 := (withRightRestrictIso X'.restrictR α.State α.init (bobInA n m k ℓ t)).toHom
  let h13 := (withRightIso iF α.State α.init).toHom
  exact h1.comp (h2.comp (h3.comp (h4.comp (h5.comp (h6.comp (h7.comp (h8.comp (h9.comp (h10.comp
    (h11.comp (h12.comp h13)))))))))))

/-- Bob's fields written into the simulator's mirror. -/
def setB (v : SF n m k ℓ t) (b : Vals (post.bob.Fields n)) : SF n m k ℓ t :=
  match v, b with
  | (x, θ, π, pa, au, _, _, aS, _, bD, an, aD, _, tA, tB, ()), (θ', y, ms, jd, ()) =>
    (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())

/-- **Bob's `Start`, as code, is the simulator's block `blkB`**, his fields read off the mirror and written back. -/
theorem blkB_handle (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms bD an aD jd tA tB : Bool) :
    blkB n m k ℓ t post_secure.sim.QFields true (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) =
      ((post.bob.handle_B_Start n m k ℓ t ⟨⟩ (θ', y, ms, jd, ())).rename (bobInSIc n m k ℓ t)).bind
        fun r => .done (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) r.2) := by
  unfold post.bob.handle_B_Start
  cases ms
  · simp only [blkB, Bool.not_false, Bool.and_self, ite_true]
    congr 1
    funext ⟨o, _⟩
    cases o <;> rfl
  · rfl

/-- **The ideal run of `blkB`** is Bob's `Start` handler run against the simulator's copies on his ports. -/
theorem runE_blkB {B : QSys} (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t)
    (θ' y : BB84.Bits n) (aS ms bD an aD jd tA tB : Bool) (f : SF n m k ℓ t → (ctx ([] ++ᶜ post_secure.sim.QFields) ⟶ B)) :
    run (Xs n m k ℓ t).right.res
        (((blkB n m k ℓ t post_secure.sim.QFields true (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())).rename
          (σSI n m k ℓ t)).toProg fun v' => .ret (f v')) =
      run (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict (bobInSIc n m k ℓ t))
        ((post.bob.handle_B_Start n m k ℓ t ⟨⟩ (θ', y, ms, jd, ())).toProg fun r =>
          .ret (f (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) r.2))) := by
  rw [blkB_handle, QCode.rename_bind, QCode.toProg_bind]
  exact (run_toProg_rename _ _ _ _).trans (run_toProg_rename _ _ _ _)

/-- With only Bob's flag shown, the catch-up is `blkB`. -/
theorem catchK_startB (v : SF n m k ℓ t) :
    catchK n m k ℓ t false false true false v .done = blkB n m k ℓ t post_secure.sim.QFields true v := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  rw [catchK_blocks]
  simp only [blkA, Bool.false_and, Bool.false_eq_true, ite_false, QCode.bind]
  cases ms
  · simp only [blkB, Bool.not_false, Bool.and_self, ite_true, QCode.bind]
    congr 1
    funext ⟨o, _⟩
    cases o <;> rfl
  · rfl

set_option maxRecDepth 20000 in
/-- **The catch-up after Bob's `Start`** (KEY shows only his flag): his handler run against the simulator's copies on
his ports, the mirror updated. -/
theorem kC_startB (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms bD an aD jd tA tB : Bool) (vv vb va vq) (key : BB84.Bits ℓ) (sA sB : Bool) (fA fB) :
    kC n m k ℓ t (Vals.append (post_secure.sim.Fields n m k ℓ t) (Xs n m k ℓ t).Ts
        (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())
        (xsOf n m k ℓ t vv vb va vq (key, sA, sB, fA, fB, false, false, true, false, ()))) =
      (join Γs (Xs n m k ℓ t).qf).inv ≫
        ((ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq (lookOut ℓ (key, sA, sB, fA, fB, false, false, true, false, ())).2)) ≫
          run (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict (bobInSIc n m k ℓ t))
            ((post.bob.handle_B_Start n m k ℓ t ⟨⟩ (θ', y, ms, jd, ())).toProg fun r =>
              .ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t)
                (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) r.2)))) ≫
        gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf := by
  show (((((lookCatch n m k ℓ t (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())).rename (σSI n m k ℓ t)).interpW (Xs n m k ℓ t).right.Ts (Xs n m k ℓ t).right.qf
    (pcXs n m k ℓ t).right (xsOf n m k ℓ t vv vb va vq (key, sA, sB, fA, fB, false, false, true, false, ()))).bind fun r =>
      .done (Vals.append (post_secure.sim.Fields n m k ℓ t) (Xs n m k ℓ t).Ts r.1 r.2)).toProg
        fun u' => .ret (writeAll [] (post_secure.sim.QFields ++ᶜ (Xs n m k ℓ t).qf)
          (post_secure.sim.Fields n m k ℓ t ++ (Xs n m k ℓ t).Ts) u')).eval = _
  rw [eval_interpW_run]
  refine congrArg (fun z => _ ≫ z ≫ _) ?_
  rw [lookCatch_rename]
  refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
    (look_stepX vv vb va vq _)).trans ?_
  show _ ≫ run _ (((catchK n m k ℓ t false false true false (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())
    .done).rename (σSI n m k ℓ t)).toProg _) = _
  rw [catchK_startB, runE_blkB]
  rfl

set_option maxRecDepth 20000 in
/-- **The run's step at Bob's `Start`, from its fields written**: his handler run against the real world's copies
and Alice on his ports, the fields joined, the key put back in front. -/
theorem runR_startB (K : BB84.Bits ℓ) (b : Vals (bobY n m k ℓ t).Ts) (w : Vals (Xb n m k ℓ t).Ts) :
    ((IF n m k ℓ t).iface.In (.inl .Start) ◁ writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts)
        (K, Vals.append _ _ b w)) ≫ (RUN n m k ℓ t (κIdeal n m k ℓ t)).res.step (.inl .Start) =
      (assocJoin (regs []) [] (Fb n m k ℓ t).qf).hom ≫
        eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).symm) ≫
        (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
        ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts w) ≫
          run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ b).toProg fun r =>
              .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts [] r.1 r.2))) ≫
        (α_ _ _ _).hom ≫ (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫
        (_ ◁ ins K _) := by
  refine (WRes.ofCode_stepIs _ _ _ _ _ _).trans ?_
  simp only [PortCode.withField, QCode.toProg_bind, QCode.toProg]
  refine congrArg (_ ≫ ·) ?_
  have hK : ∀ a : Vals [] × Vals (Fb n m k ℓ t).Ts,
      QCode.finishH [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) []
        (κIdeal n m k ℓ t (.inl .Start) K a.2 a.1) (K, a.2) =
      (Prog.ret (P := Interface.empty (C := QSys)) (QCode.finishH [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts [] a.1 a.2)).eval ≫
        (_ ◁ ins K _) := fun a => by
    rw [AC.Prog.eval_ret, finishH_eq, finishH_eq]
    erw [writeAll_cons_ins]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  simp only [hK]
  rw [← eval_toProg_comp]
  change ((stackHandle (Xb n m k ℓ t).left (pcXb n m k ℓ t).left (bobY n m k ℓ t) .Start ⟨⟩
    (Vals.append _ _ b w)).toProg _).eval ≫ _ = _
  refine (congrArg (· ≫ _) (eval_stackHandle_run (Xb n m k ℓ t).left (pcXb n m k ℓ t).left
    (WRes.stepIs_left _ _ (Xb_stepIs n m k ℓ t)) (bobY n m k ℓ t) .Start ⟨⟩ b w)).trans ?_
  simp only [Category.assoc]

/-- Bob's handler, as the fused converter's, run on the real world's copies: his own, on his ports. -/
theorem runR_bob {B : QSys} (q : Vals ((KEY.B ℓ).Q .Start)) (b : Vals (bobY n m k ℓ t).Ts)
    (f : Vals [] × Vals (bobY n m k ℓ t).Ts → (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ⟶ B)) :
    run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start q b).toProg fun r => .ret (f r)) =
      run ((Xb n m k ℓ t).left.res.restrict
          (sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool)))
        ((post.bob.handle_B_Start n m k ℓ t q b).toProg fun r => .ret (f r)) :=
  run_toProg_rename _ _ _ _

variable (n m k ℓ t) in
/-- Bob's faces, as the simulations' targets show them. -/
noncomputable abbrev bobIface : Interface QSys := (QMEAS.B n).iface ⊕ᵢ
    ((AUTH.B (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.B (BobMsg n)).iface ⊕ᵢ (AUTHR.B Bool).iface))

/-- The simulation `homE_bob` moves the state by `HK`'s map. -/
theorem homE_bob_h : (@homE_bob n m k ℓ t).h = (HK n m k ℓ t).h := by
  simp [homE_bob, Resource.Hom.comp, Resource.Iso.toHom, Resource.Hom.restrict, Resource.Iso.restrict,
    parInrIso, withRightRestrictIso, restrictRestrictIso, restrictCongrIso, relabelIso, rightIso,
    Resource.Iso.symm]
  exact Category.comp_id _

/-- The simulation `homR_bob` moves the state by `Ha`'s map, Alice's state braided to the right. -/
theorem homR_bob_h : (@homR_bob n m k ℓ t).h = (Ha n m k ℓ t).h ≫ (β_ _ _).inv := by
  unfold homR_bob
  simp only [Resource.Hom.comp, Resource.Iso.toHom, Resource.Hom.restrict, Resource.Iso.restrict,
    withRightRestrictIso, restrictRestrictIso, restrictCongrIso, relabelIso, leftIso, restrictRIso, parLRestrictR,
    carryIso, withRightIso, Resource.Iso.trans, Resource.Iso.symm, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom]
  simp only [Resource.restrict_State, Category.id_comp, Category.comp_id, id_whiskerRight, Iso.refl_symm,
    Iso.refl_trans, Iso.refl_hom]

/-- **The ideal run's side**, any code on Bob's ports, from the copies' fields `u` and KEY's `kv` written: the code
run against the copies on his ports, KEY's fields beside. -/
theorem push_bobE (u : Vals (F1 n m k ℓ t).Ts) (kv : Vals (XK ℓ).Ts) {A B : QSys} (p : Prog (bobIface n m k ℓ t) A B) :
    (A ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (Vals.append _ _ u kv)) ≫
        run (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict (bobInSIc n m k ℓ t)) p ≫
          (B ◁ (@homE_bob n m k ℓ t).h) =
      (A ◁ (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv) ≫
        bystanded ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) p (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u)
          (writeAll [] (XK ℓ).qf (XK ℓ).Ts kv) :=
  run_hom_bystander (@homE_bob n m k ℓ t) _ (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u)
    (writeAll [] (XK ℓ).qf (XK ℓ).Ts kv) (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv (by
    rw [homE_bob_h]
    exact (writeAll_readE _ _ _ _).trans (by simp [Vals.split_append])) p

/-- **The real world's side**, any code on Bob's ports, from Alice's fields `av` and the copies' `u` written: the code
run against the copies on his ports, Alice's fields beside. -/
theorem push_bobR (av : Vals (aliceY n m k ℓ t).Ts) (u : Vals (F1 n m k ℓ t).Ts) {A B : QSys}
    (p : Prog (bobIface n m k ℓ t) A B) :
    (A ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ av u)) ≫
        run ((Xb n m k ℓ t).left.res.restrict
          (sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool))) p ≫
          (B ◁ (@homR_bob n m k ℓ t).h) =
      (A ◁ ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom)) ≫
        bystanded ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) p (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u)
          (writeAll [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts av) :=
  run_hom_bystander (@homR_bob n m k ℓ t) _ (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u)
    (writeAll [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts av)
    ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom) (by
    rw [homR_bob_h]
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [writeAll_readE]
    simp only [Vals.split_append, Category.id_comp]
    erw [Category.assoc, Category.assoc]
    congr 1
    erw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
    exact BraidedCategory.braiding_naturality _ _) p

/-- **Bob's `Start`, on both sides, is one run of one code against the copies.** For the same copies' fields `u`, the
same fields of Bob's `b`, the same continuation `f`: the ideal run's side (KEY's fields `kv` beside) and the real
world's (Alice's `av` beside), each pushed through its simulation, are `bystandedCore` of the same code, the
bystander's value put back after. -/
theorem startB_runs_eq (u : Vals (F1 n m k ℓ t).Ts) (kv : Vals (XK ℓ).Ts) (av : Vals (aliceY n m k ℓ t).Ts)
    (q : Vals ((KEY.B ℓ).Q .Start)) (b : Vals (bobY n m k ℓ t).Ts) {B : QSys}
    (f : Vals [] × Vals (bobY n m k ℓ t).Ts → (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ⟶ B)) :
    let c := bystandedCore ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t))
      ((post.bob.handle_B_Start n m k ℓ t q b).toProg fun r => .ret (f r))
      (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u)
    ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (Vals.append _ _ u kv)) ≫
        run (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict (bobInSIc n m k ℓ t))
          ((post.bob.handle_B_Start n m k ℓ t q b).toProg fun r => .ret (f r)) ≫
          (B ◁ (@homE_bob n m k ℓ t).h) =
      (_ ◁ (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv) ≫ c ≫ (B ◁ ((F1 n m k ℓ t).res.State ◁ writeAll [] (XK ℓ).qf (XK ℓ).Ts kv))) ∧
    ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ av u)) ≫
        run ((Xb n m k ℓ t).left.res.restrict
          (sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool)))
          ((post.bob.handle_B_Start n m k ℓ t q b).toProg fun r => .ret (f r)) ≫
          (B ◁ (@homR_bob n m k ℓ t).h) =
      (_ ◁ ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom)) ≫ c ≫
        (B ◁ ((F1 n m k ℓ t).res.State ◁ writeAll [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts av))) :=
  ⟨push_bobE u kv _, push_bobR av u _⟩

end ACBB84
