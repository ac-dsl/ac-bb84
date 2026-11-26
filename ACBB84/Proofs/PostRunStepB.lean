/-
# `post_secure`, S1: Bob's `Start`, from normal written fields, as one step of the run

The eager run's step at Bob's `Start` and the run's (with the ideal key source) are compared on written fields. Both are
runs of the same code, `pBob` (Bob's handler, his fields written at the end), against the copies on his ports, with a
bystander beside (KEY's fields on the eager run's side, Alice's converter on the real one's): `ideal_run`, `real_run`.
-/
import ACBB84.Proofs.PostRunCode

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Joining with nothing on the right is the right unitor.** -/
theorem join_nil_right_inv (Γ : List C) :
    (join Γ []).inv = eqToHom (congrArg ctx (capp_nil_right Γ)) ≫ (ρ_ (ctx Γ)).inv := by
  induction Γ with
  | nil => 
    simp only [join, appendIso, Iso.symm_inv, Iso.symm_hom, eqToHom_refl, Category.id_comp]
    exact (unitors_inv_equal (C := C))
  | cons A Γ ih =>
    have e : ∀ {Γ' Γ'' : List C} (h : Γ' = Γ''), eqToHom (congrArg ctx (congrArg (A :: ·) h)) =
        A ◁ eqToHom (congrArg ctx h) := by
      intro Γ' Γ'' h; subst h; simp
    have h1 : (join (A :: Γ) []).inv = (A ◁ (join Γ []).inv) ≫ (α_ A (ctx Γ) (ctx [])).inv := rfl
    have e2 : eqToHom (congrArg ctx (capp_nil_right (A :: Γ))) = A ◁ eqToHom (congrArg ctx (capp_nil_right Γ)) := e (capp_nil_right Γ)
    rw [h1, ih, e2, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact congrArg _ (rightUnitor_tensor_inv A (ctx Γ)).symm

variable [SymmetricCategory C] [Model C] [Classical C]

/-- **`ext_written`, the fields on the left.** -/
theorem ext_written_left (qf : List C) (Y : C) {D : C} (Ts : List (RegTy C))
    (A B : ctx (regs Ts ++ᶜ qf) ⊗ Y ⟶ D) (hA : (pinS qf (allOf Ts) Ts ▷ Y) ≫ A = A)
    (hB : (pinS qf (allOf Ts) Ts ▷ Y) ≫ B = B)
    (h : ∀ v, (writeAll [] qf Ts v ▷ Y) ≫ A = (writeAll [] qf Ts v ▷ Y) ≫ B) : A = B := by
  have key := ext_written qf Y Ts ((β_ _ _).hom ≫ A) ((β_ _ _).hom ≫ B) (by
      rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, hA]) (by
      rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, hB]) (fun v => by
      rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, h v,
        ← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc])
  exact (cancel_epi _).1 key

/-- **A map out of the fields, through a split of them and back, is the same map**, if the fields are only read. -/
theorem factor_through (qf : List C) (Ts : List (RegTy C)) {S : C} (h : ctx (regs Ts ++ᶜ qf) ⟶ S)
    (hh : pinS qf (allOf Ts) Ts ≫ h = h) (g : S ⟶ ctx (regs Ts ++ᶜ qf))
    (hg : ∀ v, writeAll [] qf Ts v ≫ h ≫ g = writeAll [] qf Ts v) {B D : C} (Z : B ⊗ ctx (regs Ts ++ᶜ qf) ⟶ D)
    (hZ : (B ◁ pinS qf (allOf Ts) Ts) ≫ Z = Z) : (B ◁ (h ≫ g)) ≫ Z = Z := by
  refine ext_written qf B Ts _ _ ?_ hZ fun v => ?_
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc, hh]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, hg]
omit [SymmetricCategory C] [Model C] [Classical C] in
/-- **`join` with nothing, and the right unitor back.** -/
@[reassoc]
theorem rightUnitor_inv_join (Γ : List C) :
    (ρ_ (ctx Γ)).inv ≫ (join Γ []).hom = eqToHom (congrArg ctx (capp_nil_right Γ)).symm := by
  have h := join_nil_right_inv Γ
  have h2 : eqToHom (congrArg ctx (capp_nil_right Γ)) ≫ ((ρ_ (ctx Γ)).inv ≫ (join Γ []).hom) = 𝟙 _ := by
    rw [← Category.assoc, ← h]; exact (join Γ []).inv_hom_id
  have h3 := congrArg (eqToHom (congrArg ctx (capp_nil_right Γ)).symm ≫ ·) h2
  simpa using h3

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: a rewritten middle. -/
theorem congr_mid {A B B' D E : C} (L : A ⟶ B) (X X' : B ⟶ B') (R : B' ⟶ D) (L2 : D ⟶ E) (h : X = X') :
    L ≫ (X ≫ R) ≫ L2 = L ≫ (X' ≫ R) ≫ L2 := by rw [h]

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: a rewritten inner part. -/
theorem congr_mid2 {A B B' B'' D : C} (L : A ⟶ B) (J : B ⟶ B') (X X' : B' ⟶ B'') (L2 : B'' ⟶ D) (h : X = X') :
    L ≫ J ≫ X ≫ L2 = L ≫ J ≫ X' ≫ L2 := by rw [h]

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: a rewritten last part. -/
theorem congr_last {A B B' B'' D : C} (L : A ⟶ B) (e : B ⟶ B') (J : B' ⟶ B'') (X X' : B'' ⟶ D) (h : X = X') :
    L ≫ e ≫ J ≫ X = L ≫ e ≫ J ≫ X' := by rw [h]

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: the ideal side's pieces, reassociated. -/
theorem reassoc_I {A B B' D E F G H : C} (L : A ⟶ B) (J : B ⟶ B') (Aw : B' ⟶ D) (Rn : D ⟶ E) (Gj : E ⟶ F) (RE : F ⟶ G)
    (L2 : G ⟶ H) : L ≫ ((J ≫ (Aw ≫ Rn) ≫ Gj) ≫ RE) ≫ L2 = L ≫ J ≫ (Aw ≫ Rn ≫ Gj ≫ RE) ≫ L2 := by
  simp

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: the real side's pieces, reassociated. -/
theorem reassoc_R {A B B' B'' D E G : C} (L : A ⟶ B) (e : B ⟶ B') (J : B' ⟶ B'') (Aw : B'' ⟶ D) (Rn : D ⟶ E) (T : E ⟶ G) :
    L ≫ e ≫ J ≫ (Aw ≫ Rn) ≫ T = L ≫ e ≫ J ≫ (Aw ≫ Rn ≫ T) := by
  simp

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: the ideal side, prefix and tail grouped. -/
theorem reassoc_fin {A B B' B'' D E F G H : C} (L : A ⟶ B) (J : B ⟶ B') (M : B' ⟶ B'') (core : B'' ⟶ D) (r : D ⟶ E)
    (Q : E ⟶ F) (Z : F ⟶ G) (L2 : G ⟶ H) :
    L ≫ J ≫ (M ≫ core ≫ r ≫ Q ≫ Z) ≫ L2 = (L ≫ J ≫ M) ≫ core ≫ r ≫ (Q ≫ Z ≫ L2) := by
  simp

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: the real side, prefix and tail grouped. -/
theorem reassoc_fin' {A B B' B'' D E F G H : C} (L : A ⟶ B) (e : B ⟶ B') (J : B' ⟶ B'') (M : B'' ⟶ D) (core : D ⟶ E)
    (r : E ⟶ F) (Q : F ⟶ G) (Z : G ⟶ H) :
    L ≫ e ≫ J ≫ (M ≫ core ≫ r ≫ Q ≫ Z) = (L ≫ e ≫ J ≫ M) ≫ core ≫ r ≫ (Q ≫ Z) := by
  simp

omit [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C] in
/-- Bookkeeping: equal prefixes and equal tails. -/
theorem assemble {A1 A2 A3 A4 A5 : C} (P : A1 ⟶ A2) (P' : A1 ⟶ A2) (core : A2 ⟶ A3) (r : A3 ⟶ A4)
    (T T' : A4 ⟶ A5) (hP : P = P') (hT : T = T') : P ≫ core ≫ r ≫ T = P' ≫ core ≫ r ≫ T' := by
  rw [hP, hT]

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- **A bystander put beside, with the unitor to cancel.** -/
theorem tail_rho {X Y E G W : C} (wE : 𝟙_ C ⟶ E) (g : Y ⊗ E ⟶ G) (post : X ⊗ G ⟶ W) :
    (X ◁ (ρ_ Y).hom) ≫ (X ◁ ((ρ_ Y).inv ≫ (Y ◁ wE) ≫ g)) ≫ post = (X ◁ (Y ◁ wE)) ≫ (X ◁ g) ≫ post := by
  simp

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- **A unit put in front, then joined: the unit put behind, after.** -/
theorem tail_unit {A A' B B' D E : C} (f : A ⟶ A') (g : B ⟶ B') (G : A' ⊗ B' ⟶ D) (I : D ⟶ E) :
    ((f ≫ (λ_ A').inv) ⊗ₘ g) ≫ (α_ (𝟙_ C) A' B').hom ≫ (𝟙_ C ◁ G) ≫ (𝟙_ C ◁ I) =
      (f ⊗ₘ g) ≫ G ≫ I ≫ (λ_ E).inv := by
  have h : ((f ≫ (λ_ A').inv) ⊗ₘ g) = (f ⊗ₘ g) ≫ ((λ_ A').inv ▷ B') := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h, Category.assoc, ← leftUnitor_tensor_inv_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← leftUnitor_inv_naturality]
  simp

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- **The right unitor, then the braiding, is the left unitor.** -/
@[reassoc]
theorem rightUnitor_inv_braiding' [BraidedCategory C] (X : C) : (ρ_ X).inv ≫ (β_ X (𝟙_ C)).hom = (λ_ X).inv := by
  refine (cancel_mono (λ_ X).hom).1 ?_
  rw [Category.assoc, braiding_leftUnitor]; simp

omit [SymmetricCategory C] [Model C] [Classical C] in
/-- **The left unitor, then the braiding, is the right unitor, inverted.** -/
theorem leftUnitor_inv_braiding' [BraidedCategory C] (X : C) : (λ_ X).inv ≫ (β_ (𝟙_ C) X).hom = (ρ_ X).inv := by
  refine (cancel_mono (ρ_ X).hom).1 ?_
  rw [Category.assoc, braiding_rightUnitor]; simp

end ACLang

namespace ACBB84
variable {n m k ℓ t : ℕ}
theorem hpost_E {B D : QSys} (Z : B ⊗ (Xs n m k ℓ t).res.State ⟶ D)
    (hZ : (B ◁ pinS (Xs n m k ℓ t).qf (allOf (Xs n m k ℓ t).Ts) (Xs n m k ℓ t).Ts) ≫ Z = Z) :
    (B ◁ ((@homE_bob n m k ℓ t).h ≫ gJoin (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf (XK ℓ).Ts (XK ℓ).qf)) ≫ Z = Z := by
  rw [homE_bob_h]
  have hh : pinS (Xs n m k ℓ t).qf (allOf (Xs n m k ℓ t).Ts) (Xs n m k ℓ t).Ts ≫ (HK n m k ℓ t).h = (HK n m k ℓ t).h :=
    pinS_readE _ _ _ _
  have hg : ∀ v, writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts v ≫ (HK n m k ℓ t).h ≫
      gJoin (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf (XK ℓ).Ts (XK ℓ).qf = writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts v := fun v => by
    have e : (HK n m k ℓ t).h = readE (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (fun u => 𝟙 _ ≫ (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv ≫
      (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts u).1 ⊗ₘ writeAll [] (XK ℓ).qf (XK ℓ).Ts (Vals.split (F1 n m k ℓ t).Ts (XK ℓ).Ts u).2)) := rfl
    rw [e]
    erw [writeAll_readE_assoc]
    exact gJoin_written _ _ _ _ v
  exact factor_through (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts _ hh _ hg Z hZ


theorem hpost_R {B D : QSys} (Z : B ⊗ (Xb n m k ℓ t).res.State ⟶ D)
    (hZ : (B ◁ pinS (Xb n m k ℓ t).qf (allOf (Xb n m k ℓ t).Ts) (Xb n m k ℓ t).Ts) ≫ Z = Z) :
    (B ◁ ((@homR_bob n m k ℓ t).h ≫ ((β_ _ _).hom ≫
      gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf))) ≫ Z = Z := by
  rw [homR_bob_h]
  have hh : pinS (Xb n m k ℓ t).qf (allOf (Xb n m k ℓ t).Ts) (Xb n m k ℓ t).Ts ≫ (Ha n m k ℓ t).h = (Ha n m k ℓ t).h :=
    pinS_readE _ _ _ _
  have hg : ∀ v, writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts v ≫ (Ha n m k ℓ t).h ≫
      gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf = writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts v := fun v => by
    have e : (Ha n m k ℓ t).h = readE (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (fun u => 𝟙 _ ≫ (join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫
      (writeAll [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts (Vals.split (aliceY n m k ℓ t).Ts (F1 n m k ℓ t).Ts u).1 ⊗ₘ writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts (Vals.split (aliceY n m k ℓ t).Ts (F1 n m k ℓ t).Ts u).2)) := rfl
    rw [e]
    erw [writeAll_readE_assoc]
    exact gJoin_written _ _ _ _ v
  refine Eq.trans (congrArg (fun f => (B ◁ f) ≫ Z) ?_) (factor_through (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts _ hh _ hg Z hZ)
  show _ = (Ha n m k ℓ t).h ≫ gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf
  erw [Category.assoc, Iso.inv_hom_id_assoc]

@[reassoc]
theorem pin_gJoin (Ts' : List (RegTy QSys)) (qf' : List QSys) (Ts : List (RegTy QSys)) (qf : List QSys) :
    (ctx (regs Ts' ++ᶜ qf') ◁ pinS qf (allOf Ts) Ts) ≫ gJoin Ts' qf' Ts qf = gJoin Ts' qf' Ts qf :=
  pinS_readEL qf _ _ _

theorem absorb_ZI {B : QSys} (f : B ⟶ ctx (regs (post_secure.sim.Fields n m k ℓ t) ++ᶜ post_secure.sim.QFields)) {D : QSys}
    (M : ctx (regs ((post_secure.sim.Fields n m k ℓ t) ++ (Xs n m k ℓ t).Ts) ++ᶜ (post_secure.sim.QFields ++ᶜ (Xs n m k ℓ t).qf)) ⟶ D) :
    (B ◁ pinS (Xs n m k ℓ t).qf (allOf (Xs n m k ℓ t).Ts) (Xs n m k ℓ t).Ts) ≫ (f ▷ _) ≫
      gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ≫ M =
    (f ▷ _) ≫ gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ≫ M := by
  rw [whisker_exchange_assoc, pin_gJoin_assoc]

variable (n m k ℓ t) in
/-- The common code: Bob's handler, his fields written at the end. -/
noncomputable abbrev pBob (b : Vals (bobY n m k ℓ t).Ts) :
    Prog (bobIface n m k ℓ t) (ctx ([] ++ᶜ (bobY n m k ℓ t).qf)) (ctx (regs (bobY n m k ℓ t).Ts ++ᶜ (bobY n m k ℓ t).qf)) :=
  (post.bob.handle_B_Start n m k ℓ t ⟨⟩ b).toProg fun r => .ret (writeAll [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts r.2)

set_option maxRecDepth 20000 in
theorem ideal_run (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms bD an aD jd tA tB : Bool) (u : Vals (F1 n m k ℓ t).Ts) (kv : Vals (XK ℓ).Ts) {D : QSys}
    (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    ((ctx Γs) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (Vals.append _ _ u kv)) ≫
      run (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict (bobInSIc n m k ℓ t))
        ((post.bob.handle_B_Start n m k ℓ t ⟨⟩ (θ', y, ms, jd, ())).toProg fun r =>
          .ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t)
                (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) r.2))) ≫
      gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ≫
        readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk = 
    (ctx Γs ◁ (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv) ≫
      bystandedCore ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) (pBob n m k ℓ t (θ', y, ms, jd, ()))
        (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) ≫
      (_ ◁ ((F1 n m k ℓ t).res.State ◁ writeAll [] (XK ℓ).qf (XK ℓ).Ts kv)) ≫
      (_ ◁ gJoin (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf (XK ℓ).Ts (XK ℓ).qf) ≫
      (readE (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts (fun b => writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t)
                (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) b)) ▷ _) ≫
      gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ≫
        readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk := by
  have enc := run_toProg_enc (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict (bobInSIc n m k ℓ t))
    (bobY n m k ℓ t).Ts (post.bob.handle_B_Start n m k ℓ t ⟨⟩ (θ', y, ms, jd, ())) (fun r => r.2)
    (fun b => writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t)
                (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) b))
  have key := run_bystander (@homE_bob n m k ℓ t) (writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (Vals.append _ _ u kv))
    (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) (writeAll [] (XK ℓ).qf (XK ℓ).Ts kv)
    (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv (by
      rw [homE_bob_h]
      exact (writeAll_readE _ _ _ _).trans (by simp [Vals.split_append]))
    (gJoin (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf (XK ℓ).Ts (XK ℓ).qf)
    ((readE (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts (fun b => writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t)
                (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) b)) ▷ _) ≫
      gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ≫
        readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk)
    (hpost_E _ (absorb_ZI _ _)) (pBob n m k ℓ t (θ', y, ms, jd, ()))
  rw [enc]
  exact key

@[reassoc]
theorem absorb_ZR {B X1 : QSys} (f : B ⟶ X1 ⊗ ctx (regs (bobY n m k ℓ t).Ts ++ᶜ (bobY n m k ℓ t).qf)) {D : QSys}
    (M : X1 ⊗ ctx (regs ((bobY n m k ℓ t).Ts ++ (Xb n m k ℓ t).Ts) ++ᶜ ((bobY n m k ℓ t).qf ++ᶜ (Xb n m k ℓ t).qf)) ⟶ D) :
    (B ◁ pinS (Xb n m k ℓ t).qf (allOf (Xb n m k ℓ t).Ts) (Xb n m k ℓ t).Ts) ≫ (f ▷ _) ≫ (α_ _ _ _).hom ≫
      (X1 ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫ M =
    (f ▷ _) ≫ (α_ _ _ _).hom ≫ (X1 ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫ M := by
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    pin_gJoin]

set_option maxRecDepth 20000 in
theorem real_run (K : BB84.Bits ℓ) (b : Vals (bobY n m k ℓ t).Ts) (av : Vals (aliceY n m k ℓ t).Ts) (u : Vals (F1 n m k ℓ t).Ts) :
    ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf)) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ av u)) ≫
      run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ b).toProg fun r =>
              .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts [] r.1 r.2)) ≫
      (α_ _ _ _).hom ≫ (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫
        (_ ◁ ins K _) =
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom)) ≫
      bystandedCore ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) (pBob n m k ℓ t b)
        (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) ≫
      (_ ◁ ((F1 n m k ℓ t).res.State ◁ writeAll [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts av)) ≫
      (_ ◁ ((β_ _ _).hom ≫ gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf)) ≫
      (readE (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts
        (fun b => QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts [] ⟨⟩ b) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫ (_ ◁ ins K _) := by
  rw [runR_bob]
  have enc := run_toProg_enc ((Xb n m k ℓ t).left.res.restrict
          (sum4Relabel (QMEAS.B n) (AUTH.B (AliceMsg n m k ℓ t)) (AUTHR.B (BobMsg n)) (AUTHR.B Bool)))
    (bobY n m k ℓ t).Ts (post.bob.handle_B_Start n m k ℓ t ⟨⟩ b) (fun r => r.2)
    (fun b => QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts [] ⟨⟩ b)
  have key := run_bystander (@homR_bob n m k ℓ t) (writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ av u))
    (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) (writeAll [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts av)
    ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom) (by
      rw [homR_bob_h]
      refine (Category.assoc _ _ _).symm.trans ?_
      erw [writeAll_readE]
      simp only [Vals.split_append, Category.id_comp]
      erw [Category.assoc, Category.assoc]
      congr 1
      erw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
      exact BraidedCategory.braiding_naturality _ _)
    ((β_ _ _).hom ≫ gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf)
    ((readE (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts
        (fun b => QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts [] ⟨⟩ b) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫ (_ ◁ ins K _))
    (hpost_R _ (absorb_ZR _ _)) (pBob n m k ℓ t b)
  erw [enc]
  exact key

@[reassoc]
theorem gJoin_written_hom (Ts' : List (RegTy QSys)) (qf' : List QSys) (Ts : List (RegTy QSys)) (qf : List QSys)
    (v₁ : Vals Ts') (v₂ : Vals Ts) :
    (writeAll [] qf' Ts' v₁ ⊗ₘ writeAll [] qf Ts v₂) ≫ gJoin Ts' qf' Ts qf =
      (join qf' qf).hom ≫ writeAll [] (qf' ++ᶜ qf) (Ts' ++ Ts) (Vals.append _ _ v₁ v₂) := by
  have h := gJoin_written Ts' qf' Ts qf (Vals.append _ _ v₁ v₂)
  simp only [Vals.split_append, Category.id_comp] at h
  rw [← h]
  simp

variable (n m k ℓ t) in
/-- KEY's fields, written, from nothing. -/
noncomputable def wKv (kv : Vals (XK ℓ).Ts) : 𝟙_ QSys ⟶ ctx (regs (XK ℓ).Ts ++ᶜ (XK ℓ).qf) :=
  writeAll [] (XK ℓ).qf (XK ℓ).Ts kv

theorem gJoin_wKv (u : Vals (F1 n m k ℓ t).Ts) (kv : Vals (XK ℓ).Ts) :
    (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u ⊗ₘ wKv ℓ kv) ≫
      gJoin (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf (XK ℓ).Ts (XK ℓ).qf =
    (join (F1 n m k ℓ t).qf (XK ℓ).qf).hom ≫ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (Vals.append _ _ u kv) :=
  gJoin_written_hom _ _ _ _ u kv

theorem wKv_readEL {L D : QSys} (kv : Vals (XK ℓ).Ts) (kk : Vals (XK ℓ).Ts → (L ⊗ ctx (XK ℓ).qf ⟶ D)) :
    (L ◁ wKv ℓ kv) ≫ readEL (XK ℓ).qf (XK ℓ).Ts kk = kk kv :=
  writeAll_readEL _ _ kv kk

variable (n m k ℓ t) in
/-- **The copies' fields beside KEY's, from the copies' alone**: KEY's fields `kv` put beside, then joined. -/
noncomputable def QI (kv : Vals (XK ℓ).Ts) : (F1 n m k ℓ t).res.State ⟶ (Xs n m k ℓ t).res.State :=
  (ρ_ _).inv ≫ ((F1 n m k ℓ t).res.State ◁ wKv ℓ kv) ≫
    gJoin (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf (XK ℓ).Ts (XK ℓ).qf

theorem QI_written (u : Vals (F1 n m k ℓ t).Ts) (kv : Vals (XK ℓ).Ts) :
    writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u ≫ QI n m k ℓ t kv =
      writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (Vals.append _ _ u kv) := by
  unfold QI
  rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← reassoc_of% MonoidalCategory.tensorHom_def,
    gJoin_wKv]
  erw [rightUnitor_inv_join_assoc]
  simp

/-- **The copies' fields beside KEY's absorb a pinch of the copies'**: they are read. -/
theorem QI_pin (kv : Vals (XK ℓ).Ts) :
    pinS (F1 n m k ℓ t).qf (allOf (F1 n m k ℓ t).Ts) (F1 n m k ℓ t).Ts ≫ QI n m k ℓ t kv = QI n m k ℓ t kv := by
  unfold QI gJoin
  rw [← Category.assoc, ← Category.assoc, rightUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [wKv_readEL]
  rw [← comp_whiskerRight_assoc, pinS_readE]

variable (n m k ℓ t) in
/-- **The ideal side's post-map**: Bob's fields written into the simulator's mirror, joined with the copies' and KEY's. -/
noncomputable def ZI (v : SF n m k ℓ t) {D : QSys} (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    ctx (regs (bobY n m k ℓ t).Ts ++ᶜ (bobY n m k ℓ t).qf) ⊗ (Xs n m k ℓ t).res.State ⟶ D :=
  (readE (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts (fun b => writeAll [] post_secure.sim.QFields
      (post_secure.sim.Fields n m k ℓ t) (setB v b)) ▷ _) ≫
    gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ≫
      readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk

theorem ZI_written (v : SF n m k ℓ t) {D : QSys} (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D))
    (b : Vals (bobY n m k ℓ t).Ts) (xs : Vals (Xs n m k ℓ t).Ts) :
    (writeAll [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts b ⊗ₘ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts xs) ≫
      ZI n m k ℓ t v kk =
    (join (bobY n m k ℓ t).qf (Xs n m k ℓ t).qf).hom ≫ kk (Vals.append _ _ (setB v b) xs) := by
  unfold ZI
  rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc]
  erw [writeAll_readE]
  generalize setB v b = sv
  rw [Category.comp_id]
  erw [gJoin_written_hom_assoc, writeAll_readE]
  rfl


variable (n m k ℓ t) in
/-- Alice's converter's fields, written, from nothing. -/
noncomputable def wA (av : Vals (aliceY n m k ℓ t).Ts) : 𝟙_ QSys ⟶ ctx (regs (aliceY n m k ℓ t).Ts ++ᶜ (aliceY n m k ℓ t).qf) :=
  writeAll [] (aliceY n m k ℓ t).qf (aliceY n m k ℓ t).Ts av

theorem gJoin_wA (av : Vals (aliceY n m k ℓ t).Ts) (u : Vals (F1 n m k ℓ t).Ts) :
    (wA n m k ℓ t av ⊗ₘ writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) ≫
      gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf =
    (λ_ (ctx (F1 n m k ℓ t).qf)).hom ≫ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ av u) :=
  gJoin_written_hom _ _ _ _ av u

variable (n m k ℓ t) in
/-- **The copies' fields beside Alice's, from the copies' alone**: Alice's fields `av` put beside, then joined. -/
noncomputable def QR (av : Vals (aliceY n m k ℓ t).Ts) : (F1 n m k ℓ t).res.State ⟶ (Xb n m k ℓ t).res.State :=
  (ρ_ _).inv ≫ ((F1 n m k ℓ t).res.State ◁ wA n m k ℓ t av) ≫ (β_ _ _).hom ≫
    gJoin (aliceY n m k ℓ t).Ts (aliceY n m k ℓ t).qf (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf

theorem QR_written (u : Vals (F1 n m k ℓ t).Ts) (av : Vals (aliceY n m k ℓ t).Ts) :
    writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u ≫ QR n m k ℓ t av =
      writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ av u) := by
  unfold QR
  rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← reassoc_of% MonoidalCategory.tensorHom_def,
    BraidedCategory.braiding_naturality_assoc, gJoin_wA, rightUnitor_inv_braiding'_assoc]
  erw [Iso.inv_hom_id_assoc]


/-- **A body's end with nothing in the answer** is the fields written, the unit put in front. -/
theorem finishH_nil (qf : List QSys) (Ts : List (RegTy QSys)) (vs : Vals Ts) :
    QCode.finishH [] qf Ts [] ⟨⟩ vs = writeAll [] qf Ts vs ≫ (λ_ _).inv := by
  rw [finishH_eq, writeAll_nil, Category.id_comp]
  have h : (assocJoin (regs []) [] qf) = (λ_ (ctx qf)) :=
    Iso.ext ((assocJoin_nil_left_hom (C := QSys) [] qf).trans (join_nil_hom qf))
  rw [h]
  exact (leftUnitor_inv_naturality _).symm

variable (n m k ℓ t) in
/-- **The real side's post-map**: Bob's fields and his answer written, joined with Alice's and the copies', the key put
in front. -/
noncomputable def ZR (K : BB84.Bits ℓ) : ctx (regs (bobY n m k ℓ t).Ts ++ᶜ (bobY n m k ℓ t).qf) ⊗ (Xb n m k ℓ t).res.State ⟶
    ctx (regs [] ++ᶜ []) ⊗ ctx (regs (KT ℓ :: (Fb n m k ℓ t).Ts) ++ᶜ (Fb n m k ℓ t).qf) :=
  (readE (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts
        (fun b => QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts [] ⟨⟩ b) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫ (_ ◁ ins K _)

set_option maxRecDepth 20000 in
theorem ZR_written (K : BB84.Bits ℓ) (b : Vals (bobY n m k ℓ t).Ts) (xb : Vals (Xb n m k ℓ t).Ts) :
    (writeAll [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts b ⊗ₘ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts xb) ≫
      ZR n m k ℓ t K =
    (join (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).hom ≫
      writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (K, Vals.append _ _ b xb) ≫ (λ_ _).inv := by
  unfold ZR
  rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc]
  erw [writeAll_readE]
  rw [Category.comp_id]
  simp only [finishH_nil]
  refine (tail_unit (C := QSys) _ _ _ _).trans ?_
  erw [gJoin_written_hom_assoc]
  rw [writeAll_cons_ins (Fb n m k ℓ t).qf (KT ℓ) (Fb n m k ℓ t).Ts K (Vals.append _ _ b xb)]
  simp only [Category.assoc]


/-- **The copies' fields beside Alice's absorb a pinch of the copies'**: they are read. -/
theorem QR_pin (av : Vals (aliceY n m k ℓ t).Ts) :
    pinS (F1 n m k ℓ t).qf (allOf (F1 n m k ℓ t).Ts) (F1 n m k ℓ t).Ts ≫ QR n m k ℓ t av = QR n m k ℓ t av := by
  unfold QR
  rw [← Category.assoc, ← Category.assoc, rightUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left_assoc, pin_gJoin]


@[reassoc]
theorem evalI (v : SF n m k ℓ t) {D : QSys} (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D))
    (kv : Vals (XK ℓ).Ts) (b : Vals (bobY n m k ℓ t).Ts) (u : Vals (F1 n m k ℓ t).Ts) :
    (writeAll [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts b ⊗ₘ writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) ≫
      (_ ◁ QI n m k ℓ t kv) ≫ ZI n m k ℓ t v kk =
    (join (bobY n m k ℓ t).qf (Xs n m k ℓ t).qf).hom ≫ kk (Vals.append _ _ (setB v b) (Vals.append _ _ u kv)) := by
  rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, QI_written]
  exact ZI_written v kk b _

theorem evalR (K : BB84.Bits ℓ) (av : Vals (aliceY n m k ℓ t).Ts) (b : Vals (bobY n m k ℓ t).Ts)
    (u : Vals (F1 n m k ℓ t).Ts) :
    (writeAll [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts b ⊗ₘ writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) ≫
      (_ ◁ QR n m k ℓ t av) ≫ ZR n m k ℓ t K =
    (join (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).hom ≫
      writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (K, Vals.append _ _ b (Vals.append _ _ av u)) ≫ (λ_ _).inv := by
  rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, QR_written]
  exact ZR_written K b _


@[reassoc]
theorem ZI_pin (v : SF n m k ℓ t) {D : QSys} (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    (pinS (bobY n m k ℓ t).qf (allOf (bobY n m k ℓ t).Ts) (bobY n m k ℓ t).Ts ▷ (Xs n m k ℓ t).res.State) ≫
      ZI n m k ℓ t v kk = ZI n m k ℓ t v kk := by
  unfold ZI
  rw [← comp_whiskerRight_assoc]
  erw [pinS_readE]

theorem ZR_pin (K : BB84.Bits ℓ) :
    (pinS (bobY n m k ℓ t).qf (allOf (bobY n m k ℓ t).Ts) (bobY n m k ℓ t).Ts ▷ (Xb n m k ℓ t).res.State) ≫
      ZR n m k ℓ t K = ZR n m k ℓ t K := by
  unfold ZR
  rw [← comp_whiskerRight_assoc]
  erw [pinS_readE]

set_option maxRecDepth 20000 in
/-- **The two tails are one.** After Bob's run, the ideal side's post-map (his fields into the mirror, KEY's beside the
copies) and the real side's (his fields and Alice's beside the copies, the key in front) agree, if the fields they keep
agree. -/
theorem tails_eq (v : SF n m k ℓ t) (kv : Vals (XK ℓ).Ts) (av : Vals (aliceY n m k ℓ t).Ts) (K : BB84.Bits ℓ)
    (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ ctx (regs (KT ℓ :: (Fb n m k ℓ t).Ts) ++ᶜ (Fb n m k ℓ t).qf)))
    (hkk : ∀ (b : Vals (bobY n m k ℓ t).Ts) (u : Vals (F1 n m k ℓ t).Ts),
      kk (Vals.append _ _ (setB v b) (Vals.append _ _ u kv)) =
        writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (K, Vals.append _ _ b (Vals.append _ _ av u))) :
    ((ctx (regs (bobY n m k ℓ t).Ts ++ᶜ (bobY n m k ℓ t).qf) ◁ QI n m k ℓ t kv) ≫ ZI n m k ℓ t v kk ≫ (λ_ _).inv) =
      (ctx (regs (bobY n m k ℓ t).Ts ++ᶜ (bobY n m k ℓ t).qf) ◁ QR n m k ℓ t av) ≫ ZR n m k ℓ t K := by
  refine ext_written_left (bobY n m k ℓ t).qf (F1 n m k ℓ t).res.State (bobY n m k ℓ t).Ts _ _ ?_ ?_ fun b => ?_
  · rw [← whisker_exchange_assoc, ZI_pin_assoc]
  · rw [← whisker_exchange_assoc, ZR_pin]
  · refine ext_written (F1 n m k ℓ t).qf (ctx (bobY n m k ℓ t).qf) (F1 n m k ℓ t).Ts _ _ ?_ ?_ fun u => ?_
    · rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, QI_pin]
    · rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, QR_pin]
    · rw [← MonoidalCategory.tensorHom_def'_assoc, ← MonoidalCategory.tensorHom_def'_assoc]
      rw [evalI_assoc, evalR, hkk]
      rfl


theorem NRun_shape (u : Vals (Fs n m k ℓ t).Ts) :
    ∃ (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
      (aS ms bD an aD jd tA tB : Bool) (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
      (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) (key : BB84.Bits ℓ)
      (sA sB : Bool) (fA fB : Option Bool),
      NRun n m k ℓ t u = Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts
        (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())
        (xsOf n m k ℓ t vv vb va vq (key, sA, sB, fA, fB, false, false, false, false, ())) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts a b :=
    ⟨_, _, (Vals.append_split _ _ _).symm⟩
  obtain ⟨vv, vb, va, vq, kf, rfl⟩ : ∃ vv vb va vq kf, b = xsOf n m k ℓ t vv vb va vq kf :=
    ⟨_, _, _, _, _, (xsOf_split _).symm⟩
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := a
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := kf
  unfold NRun
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩


/-- The eager run's step at Bob's `Start`: the fused system's, then the catch-up. -/
theorem runeW_step_startB : (RUNeW n m k ℓ t).res.step (.inl .Start) =
    (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Start)) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)) := by
  change ((RUNe n m k ℓ t).restrict (rIF n m k ℓ t)).step (.inl .Start) = _
  rw [Resource.restrict_step]
  show (eqToHom (Eq.refl (𝟙_ QSys)) ▷ _) ≫ (RUNe n m k ℓ t).step (.inl (.inr .Start)) ≫ (eqToHom (Eq.refl (𝟙_ QSys)) ▷ _) = _
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

theorem calc_aux {C : Type u} [Category C] {A B X Y Z : C} (w : A ⟶ B) (S : B ⟶ X) (P : A ⟶ X) (U : X ⟶ Y) (V : Y ⟶ Z)
    (h : w ≫ S = P) : w ≫ (S ≫ U) ≫ V = P ≫ U ≫ V := by rw [← h]; simp
theorem unit_aux2 {C : Type u} [Category C] [MonoidalCategory C] {X Y Z W : C} (w' : X ⟶ Y) (f : Y ⟶ Z) (g : Z ⟶ W) :
    (λ_ X).hom ≫ w' ≫ (λ_ Y).inv ≫ ((𝟙_ C ◁ f) ≫ (𝟙_ C ◁ g)) = (λ_ X).hom ≫ (w' ≫ f ≫ g) ≫ (λ_ W).inv := by
  rw [← MonoidalCategory.whiskerLeft_comp, leftUnitor_inv_naturality]; simp

/-- **The eager run's step at Bob's `Start`, mapped by `readE kk`**, from fields written. -/
theorem lhsB' (v : Vals (post_secure.sim.Fields n m k ℓ t)) (vv vb va vq kf) {D : QSys} (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (hP n m k ℓ t (.inr .Start)) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq kf))) ≫
      ((Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Start)) ≫
      (_ ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t))) ≫
      (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.Out (hP n m k ℓ t (.inr .Start)) ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk) =
    (λ_ _).hom ≫ (kC n m k ℓ t (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (startB ℓ kf))) ≫ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk) ≫ (λ_ _).inv := by
  have h := startB_stepF v vv vb va vq kf
  unfold Known at h
  rw [writeAll_nil, id_whiskerRight, Category.id_comp, id_whiskerRight, Category.comp_id] at h
  generalize (Fs n m k ℓ t).res.step (hP n m k ℓ t (.inr .Start)) = S at h ⊢
  simp only [Category.assoc]
  rw [← Category.assoc _ S, h]
  rw [← writeAll_readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts _ (kC n m k ℓ t)]
  generalize writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (startB ℓ kf))) = W
  generalize readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t) = RC
  generalize readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk = RK
  show ((λ_ _).hom ≫ W ≫ (λ_ _).inv) ≫ (𝟙_ QSys ◁ RC) ≫ (𝟙_ QSys ◁ RK) = _
  rw [← MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality]
  simp only [Category.assoc]

/-- The same, at the run's ports. -/
theorem lhsB (v : Vals (post_secure.sim.Fields n m k ℓ t)) (vv vb va vq kf) {D : QSys} (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    ((IF n m k ℓ t).iface.In (.inl .Start) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq kf))) ≫
      (RUNeW n m k ℓ t).res.step (.inl .Start) ≫
      ((IF n m k ℓ t).iface.Out (.inl .Start) ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk) =
    (λ_ _).hom ≫ (kC n m k ℓ t (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq (startB ℓ kf))) ≫ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk) ≫ (λ_ _).inv := by
  rw [runeW_step_startB]
  exact lhsB' v vv vb va vq kf kk

/-- The same, with the state after the step given. -/
theorem lhsB_gen (v : Vals (post_secure.sim.Fields n m k ℓ t)) (vv vb va vq kf kf') (hk : startB ℓ kf = kf') {D : QSys}
    (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    ((IF n m k ℓ t).iface.In (.inl .Start) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (Vals.append (post_secure.sim.Fields n m k ℓ t) (Xs n m k ℓ t).Ts v (xsOf n m k ℓ t vv vb va vq kf))) ≫
      (RUNeW n m k ℓ t).res.step (.inl .Start) ≫
      ((IF n m k ℓ t).iface.Out (.inl .Start) ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk) =
    (λ_ _).hom ≫ (kC n m k ℓ t (Vals.append (post_secure.sim.Fields n m k ℓ t) (Xs n m k ℓ t).Ts v (xsOf n m k ℓ t vv vb va vq kf')) ≫ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk) ≫ (λ_ _).inv := by
  subst hk
  exact lhsB v vv vb va vq kf kk


set_option maxRecDepth 20000 in
/-- **`ideal_run`, with the post-map as `QI`, `ZI`.** -/
theorem ideal_run' (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms bD an aD jd tA tB : Bool) (u : Vals (F1 n m k ℓ t).Ts) (kv : Vals (XK ℓ).Ts) {D : QSys}
    (kk : Vals (Fs n m k ℓ t).Ts → (ctx (Fs n m k ℓ t).qf ⟶ D)) :
    ((ctx Γs) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (Vals.append _ _ u kv)) ≫
      run (((Xs n m k ℓ t).right.res.restrict (σSI n m k ℓ t)).restrict (bobInSIc n m k ℓ t))
        ((post.bob.handle_B_Start n m k ℓ t ⟨⟩ (θ', y, ms, jd, ())).toProg fun r =>
          .ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t)
                (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) r.2))) ≫
      gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf ≫
        readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts kk =
    (ctx Γs ◁ (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv) ≫
      bystandedCore ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) (pBob n m k ℓ t (θ', y, ms, jd, ()))
        (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) ≫
      (_ ◁ (ρ_ (F1 n m k ℓ t).res.State).hom) ≫ (_ ◁ QI n m k ℓ t kv) ≫
      ZI n m k ℓ t (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) kk := by
  refine (ideal_run x θ π pa au θ' y aS ms bD an aD jd tA tB u kv kk).trans ?_
  refine congrArg (_ ≫ _ ≫ ·) ?_
  exact (tail_rho _ _ _).symm


set_option maxRecDepth 20000 in
/-- **`real_run`, with the post-map as `QR`, `ZR`.** -/
theorem real_run' (K : BB84.Bits ℓ) (b : Vals (bobY n m k ℓ t).Ts) (av : Vals (aliceY n m k ℓ t).Ts)
    (u : Vals (F1 n m k ℓ t).Ts) :
    ((ctx ([] ++ᶜ (bobY n m k ℓ t).qf)) ◁ writeAll [] (Xb n m k ℓ t).qf (Xb n m k ℓ t).Ts (Vals.append _ _ av u)) ≫
      run (Xb n m k ℓ t).left.res (((bobY n m k ℓ t).handle .Start ⟨⟩ b).toProg fun r =>
              .ret (QCode.finishH [] (bobY n m k ℓ t).qf (bobY n m k ℓ t).Ts [] r.1 r.2)) ≫
      (α_ _ _ _).hom ≫ (_ ◁ gJoin (bobY n m k ℓ t).Ts (bobY n m k ℓ t).qf (Xb n m k ℓ t).Ts (Xb n m k ℓ t).qf) ≫
        (_ ◁ ins K _) =
    (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom)) ≫
      bystandedCore ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) (pBob n m k ℓ t b)
        (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts u) ≫
      (_ ◁ (ρ_ (F1 n m k ℓ t).res.State).hom) ≫ (_ ◁ QR n m k ℓ t av) ≫ ZR n m k ℓ t K := by
  refine (real_run K b av u).trans ?_
  refine congrArg (_ ≫ _ ≫ ·) ?_
  exact (tail_rho _ _ _).symm


/-- **The first split of the quantum fields, on the ideal side**: the copies', then KEY's (none). -/
theorem joinK_inv : (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv = (ρ_ (ctx (F1 n m k ℓ t).qf)).inv :=
  (join_nil_right_inv (F1 n m k ℓ t).qf).trans (Category.id_comp _)

/-- **The first split of the quantum fields, on the real side**: Alice's (none), then the copies', braided. -/
theorem joinA_inv : (join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom =
    (ρ_ (ctx (F1 n m k ℓ t).qf)).inv := by
  have h : (join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv = (λ_ (ctx (F1 n m k ℓ t).qf)).inv := rfl
  rw [h]
  exact leftUnitor_inv_braiding' _


set_option maxRecDepth 20000 in
/-- **Both sides split the quantum fields alike**: the copies' on the right, nothing beside. -/
theorem prefix_eq :
    (λ_ (ctx ([] ++ᶜ (Fs n m k ℓ t).qf))).hom ≫ (join Γs (Xs n m k ℓ t).qf).inv ≫
        (ctx Γs ◁ (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv) =
      (assocJoin (regs []) [] (Fb n m k ℓ t).qf).hom ≫
        eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).symm) ≫
        (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
        (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom)) := by
  rw [joinK_inv, joinA_inv]
  have h : (assocJoin (regs []) [] (Fb n m k ℓ t).qf) = (λ_ (ctx (Fb n m k ℓ t).qf)) :=
    Iso.ext ((assocJoin_nil_left_hom (C := QSys) [] (Fb n m k ℓ t).qf).trans (join_nil_hom _))
  rw [h]
  exact rfl


/-- **The fields kept after Bob's measurement**: his, Alice's mirror, the key, the copies'. -/
theorem projRun_setB (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms bD an aD jd tA tB : Bool) (key : BB84.Bits ℓ) (sA sB : Bool) (fA fB : Option Bool)
    (b : Vals (bobY n m k ℓ t).Ts) (u : Vals (F1 n m k ℓ t).Ts) :
    projRun n m k ℓ t (Vals.append _ _ (setB (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) b)
        (Vals.append _ _ u (key, sA, sB, fA, fB, false, false, false, false, ()))) =
      (key, Vals.append _ _ b (Vals.append _ _ (x, θ, π, pa, au, aS, an, ()) u)) := by
  obtain ⟨θb, yb, msb, jdb, ⟨⟩⟩ := b
  rfl

variable (n m k ℓ t) in
/-- The copies' fields, from the splits of the written ones. -/
noncomputable abbrev U1 (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) : Vals (F1 n m k ℓ t).Ts :=
  Vals.append (F2 n m k ℓ t).Ts (XQ n).Ts (Vals.append (F3 n).Ts (XA n m k ℓ t).Ts (Vals.append XV.Ts (XB n).Ts vv vb) va) vq

set_option maxRecDepth 20000 in
/-- **The eager run's side of Bob's `Start`**, from fields written: the run of `pBob` against the copies, the bystander
(KEY's fields) put back, then the post-map. -/
theorem startB_ideal (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms bD an aD jd tA tB : Bool) (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) (key : BB84.Bits ℓ) (sA sB : Bool)
    (fA fB : Option Bool) :
    ((IF n m k ℓ t).iface.In (.inl .Start) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())
          (xsOf n m k ℓ t vv vb va vq (key, sA, sB, fA, fB, false, false, false, false, ())))) ≫
      (RUNeW n m k ℓ t).res.step (.inl .Start) ≫
      ((IF n m k ℓ t).iface.Out (.inl .Start) ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        fun u => writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t u)) =
    ((λ_ (ctx ([] ++ᶜ (Fs n m k ℓ t).qf))).hom ≫ (join Γs (Xs n m k ℓ t).qf).inv ≫
        (ctx Γs ◁ (join (F1 n m k ℓ t).qf (XK ℓ).qf).inv)) ≫
      bystandedCore ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) (pBob n m k ℓ t (θ', y, ms, jd, ()))
        (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts (U1 n m k ℓ t vv vb va vq)) ≫
      (_ ◁ (ρ_ (F1 n m k ℓ t).res.State).hom) ≫
      ((_ ◁ QI n m k ℓ t (key, sA, true, fA, fB, false, false, false, false, ())) ≫
        ZI n m k ℓ t (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ())
          (fun u => writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t u)) ≫
          (λ_ _).inv) := by
  refine (lhsB_gen (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) vv vb va vq
    (key, sA, sB, fA, fB, false, false, false, false, ()) (key, sA, true, fA, fB, false, false, true, false, ()) rfl _).trans ?_
  refine (congr_mid _ _ _ _ _ (kC_startB x θ π pa au θ' y aS ms bD an aD jd tA tB vv vb va vq key sA true fA fB)).trans ?_
  refine (reassoc_I _ _ _ _ _ _ _).trans ?_
  refine (congr_mid2 _ _ _ _ _ (ideal_run' x θ π pa au θ' y aS ms bD an aD jd tA tB (U1 n m k ℓ t vv vb va vq)
    (key, sA, true, fA, fB, false, false, false, false, ())
    (fun u => writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t u)))).trans ?_
  exact reassoc_fin _ _ _ _ _ _ _ _


set_option maxRecDepth 20000 in
/-- **The real run's side of Bob's `Start`**, from fields written: the run of `pBob` against the copies, the bystander
(Alice's fields) put back, then the post-map. -/
theorem startB_real (x θ : BB84.Bits n) (π : TestSet m k) (pa : Seed m ℓ) (au : Seed m t) (θ' y : BB84.Bits n)
    (aS ms jd an : Bool) (vv : Vals (AUTHR.Fields Bool)) (vb : Vals (AUTHR.Fields (BobMsg n)))
    (va : Vals (AUTH.Fields (AliceMsg n m k ℓ t))) (vq : Vals (QMEAS.Fields n)) (key : BB84.Bits ℓ) :
    ((IF n m k ℓ t).iface.In (.inl .Start) ◁ writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts)
        (key, Vals.append _ _ (θ', y, ms, jd, ()) (Vals.append _ _ (x, θ, π, pa, au, aS, an, ())
          (U1 n m k ℓ t vv vb va vq)))) ≫
      (RUN n m k ℓ t (κIdeal n m k ℓ t)).res.step (.inl .Start) =
    ((assocJoin (regs []) [] (Fb n m k ℓ t).qf).hom ≫
        eqToHom (congrArg ctx (capp_assoc [] (bobY n m k ℓ t).qf (Xb n m k ℓ t).qf).symm) ≫
        (join ([] ++ᶜ (bobY n m k ℓ t).qf) (Xb n m k ℓ t).qf).inv ≫
        (ctx ([] ++ᶜ (bobY n m k ℓ t).qf) ◁ ((join (aliceY n m k ℓ t).qf (F1 n m k ℓ t).qf).inv ≫ (β_ _ _).hom))) ≫
      bystandedCore ((F1 n m k ℓ t).res.restrict (bobInF1 n m k ℓ t)) (pBob n m k ℓ t (θ', y, ms, jd, ()))
        (writeAll [] (F1 n m k ℓ t).qf (F1 n m k ℓ t).Ts (U1 n m k ℓ t vv vb va vq)) ≫
      (_ ◁ (ρ_ (F1 n m k ℓ t).res.State).hom) ≫
      ((_ ◁ QR n m k ℓ t (x, θ, π, pa, au, aS, an, ())) ≫ ZR n m k ℓ t key) := by
  refine (runR_startB key (θ', y, ms, jd, ())
    (Vals.append _ _ (x, θ, π, pa, au, aS, an, ()) (U1 n m k ℓ t vv vb va vq))).trans ?_
  refine (reassoc_R _ _ _ _ _ _).trans ?_
  refine (congr_last _ _ _ _ _ (real_run' key (θ', y, ms, jd, ()) (x, θ, π, pa, au, aS, an, ()) (U1 n m k ℓ t vv vb va vq))).trans ?_
  exact reassoc_fin' _ _ _ _ _ _ _ _


set_option maxRecDepth 20000 in
/-- **Bob's `Start`, from normal written fields**: the eager run's step, then the map of states, is the run's step (with
the ideal key source) from the image of the fields. This is the `hstep` of `homOn_of_written` at this port, for
`R₁ := RUNeW`, `S := (RUN κIdeal).res`, `N := NRun`, `k := fun u => writeAll … (projRun u)`. -/
theorem startB_step_eq (u : Vals (Fs n m k ℓ t).Ts) :
    ((IF n m k ℓ t).iface.In (.inl .Start) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (NRun n m k ℓ t u)) ≫
      (RUNeW n m k ℓ t).res.step (.inl .Start) ≫
      ((IF n m k ℓ t).iface.Out (.inl .Start) ◁ readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts
        fun u => writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t u)) =
    ((IF n m k ℓ t).iface.In (.inl .Start) ◁
        writeAll [] (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts) (projRun n m k ℓ t (NRun n m k ℓ t u))) ≫
      (RUN n m k ℓ t (κIdeal n m k ℓ t)).res.step (.inl .Start) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, vv, vb, va, vq, key, sA, sB, fA, fB, h⟩ :=
    NRun_shape u
  rw [h]
  refine (startB_ideal x θ π pa au θ' y aS ms bD an aD jd tA tB vv vb va vq key sA sB fA fB).trans ?_
  refine Eq.trans ?_ (startB_real x θ π pa au θ' y aS ms jd an vv vb va vq key).symm
  exact assemble _ _ _ _ _ _ prefix_eq (tails_eq _ _ _ _ _ fun b u =>
    congrArg _ (projRun_setB x θ π pa au θ' y aS ms bD an aD jd tA tB key sA true fA fB b u))

end ACBB84
