/-
# `post_secure`, S1: the catch-up at `qm.Put`

Eve's qubits arrive with the question, so the simulator's catch-up runs with them behind (`askQ [] [Qubits n] []`):
its look and blocks over that trailing context (`lookBlocks`), whose effect is the catch-up's (`sem_lookBlocks`), run
beside the qubits (`Interp_frame`).
-/
import ACBB84.Proofs.PostSem

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable {n m k ℓ t : ℕ}

variable (n m k ℓ t) in
/-- KEY looked at, then the four blocks, with `Θ` behind. -/
noncomputable def lookBlocks (Θ : List QSys) (v : SF n m k ℓ t) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ Θ) ([] ++ᶜ Θ) (SF n m k ℓ t) :=
  QCode.askQ [] Θ [] (Sum.inl KEY.E.Tag.Look) [] [RegTy.of (Bool × Bool × Bool × Bool)] PUnit.unit
    (Iso.refl _) (Iso.refl _) fun a => match a.1 with
    | (sA, gA, sB, gB) => (blkA n m k ℓ t Θ sA v).bind fun v => (blkB n m k ℓ t Θ sB v).bind fun v =>
        (blkGA n m k ℓ t Θ gA v).bind fun v => (blkGB n m k ℓ t Θ gB v).bind .done

/-- **The simulator at `qm.Put`**: its look and catch-up with Eve's qubits behind, then the qubits put. -/
theorem put_handler (q : Vals []) (v : SF n m k ℓ t) :
    post_secure.sim.handle__part_qm_E_Put n m k ℓ t q v =
      (lookBlocks n m k ℓ t [BB84.Qubits n] v).bind (simAct n m k ℓ t (.inl .Put) q) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ⟨⟩⟩ := v
  unfold post_secure.sim.handle__part_qm_E_Put
  simp only [lookBlocks, blkA, blkB, blkGA, blkGB, QCode_ite_bind, QCode.bind, simAct]

/-- The look and blocks, renamed: the look asked at KEY, then the blocks renamed. -/
theorem lookBlocks_rename (Θ : List QSys) (v : SF n m k ℓ t) :
    (lookBlocks n m k ℓ t Θ v).rename (σSI n m k ℓ t) =
      QCode.askQ [] Θ [] ((σSI n m k ℓ t).f (Sum.inl KEY.E.Tag.Look)) [] [RegTy.of (Bool × Bool × Bool × Bool)]
        PUnit.unit ((eqToIso ((σSI n m k ℓ t).hIn (Sum.inl KEY.E.Tag.Look))).symm ≪≫
          Iso.refl ((SIc n m k ℓ t).In (Sum.inl KEY.E.Tag.Look)))
        ((eqToIso ((σSI n m k ℓ t).hOut (Sum.inl KEY.E.Tag.Look))).symm ≪≫
          Iso.refl ((SIc n m k ℓ t).Out (Sum.inl KEY.E.Tag.Look))) fun a =>
        ((blkA n m k ℓ t Θ a.1.1 v).bind fun v => (blkB n m k ℓ t Θ a.1.2.2.1 v).bind fun v =>
          (blkGA n m k ℓ t Θ a.1.2.1 v).bind fun v => (blkGB n m k ℓ t Θ a.1.2.2.2 v).bind .done).rename
            (σSI n m k ℓ t) := by
  unfold lookBlocks
  rfl

/-- **The look and catch-up with `Θ` behind, from the copies' and KEY's fields written**: KEY's flags shown and
cleared, then the catch-up's effect. -/
theorem sem_lookBlocks (Θ : List QSys) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) :
    (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res (((lookBlocks n m k ℓ t Θ v).rename (σSI n m k ℓ t)).toProg κ) =
      Interp Θ (lookOut ℓ kf).2 (CU n m k ℓ t (lookOut ℓ kf).1.1.1 (lookOut ℓ kf).1.1.2.1 (lookOut ℓ kf).1.1.2.2.1
        (lookOut ℓ kf).1.1.2.2.2 v (vv, vb, va, vq)) κ := by
  obtain ⟨key, sA', sB', fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := kf
  rw [lookBlocks_rename]
  refine (run_askQ_of_knownΘ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
    (look_stepX vv vb va vq _)).trans ?_
  exact sem_blocks Θ nSA nGA nSB nGB v vv vb va vq _ _

variable (n m k ℓ t) in
/-- **The frame**: `Θ` moved behind the copies' quantum fields. -/
noncomputable abbrev Fr (Θ : List QSys) :
    ctx ([] ++ᶜ Θ) ⊗ ctx (Xs n m k ℓ t).qf ⟶ (ctx Γs ⊗ ctx (Xs n m k ℓ t).qf) ⊗ ctx Θ :=
  (β_ (ctx Θ) (ctx (Xs n m k ℓ t).qf)).hom ≫ ((λ_ _).inv ▷ ctx Θ)

/-- **Bob's measurement with `Θ` behind is the one with nothing behind, beside `Θ`.** -/
theorem Br_frame (Θ : List QSys) (θ' : BB84.Bits n) {Z Z' : QSys}
    (K : BB84.Bits n → (ctx Γs ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z)) (M : Z ⊗ ctx Θ ⟶ Z') :
    Br n m k ℓ t Θ θ' (fun y => Fr n m k ℓ t Θ ≫ (K y ▷ ctx Θ) ≫ M) =
      Fr n m k ℓ t Θ ≫ (Br n m k ℓ t post_secure.sim.QFields θ' K ▷ ctx Θ) ≫ M := by
  rw [Br_nil]
  unfold Br
  have e : ∀ y, (join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
      (((join [] (Xs n m k ℓ t).qf).inv ≫ (λ_ _).hom) ▷ ctx Θ) ≫ (β_ (ctx (Xs n m k ℓ t).qf) (ctx Θ)).hom ≫
        Fr n m k ℓ t Θ ≫ (K y ▷ ctx Θ) ≫ M =
      ((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
        ((Jm n m k ℓ t ≫ K y) ▷ ctx Θ)) ≫ M := fun y => by
    simp only [Fr, Jm, SymmetricCategory.symmetry_assoc, comp_whiskerRight, Category.assoc,
      ← leftUnitor_inv_naturality_assoc]
  have h2 : (((measC n m k ℓ t).extend Θ).toProg fun a => .ret
      ((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
        ((Jm n m k ℓ t ≫ K a) ▷ ctx Θ))).eval ≫ M =
      (((measC n m k ℓ t).extend Θ).toProg fun a => .ret
        (((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) Θ).inv ≫
          ((Jm n m k ℓ t ≫ K a) ▷ ctx Θ)) ≫ M)).eval := by
    rw [eval_toProg_comp]
    simp only [AC.Prog.eval_ret]
  rw [eval_toProg_congr _ e, ← h2, ← Category.assoc (join _ _).hom, eval_extend]
  simp only [Fr, comp_whiskerRight, Category.assoc]

/-- **A result run on with `Θ` behind is the result run on with nothing behind, beside `Θ`**, when its leaves are. -/
theorem Interp_frame (Θ : List QSys) (kf : Vals (KEY.Fields ℓ)) {B B' : QSys}
    (κ' : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B')
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx Γs) B)
    (M : (B ⊗ (Xs n m k ℓ t).right.res.State) ⊗ ctx Θ ⟶ B' ⊗ (Xs n m k ℓ t).right.res.State)
    (H : ∀ v c, (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsC n m k ℓ t c kf)) ≫
        run (Xs n m k ℓ t).right.res (κ' v) =
      Fr n m k ℓ t Θ ≫ (((ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsC n m k ℓ t c kf)) ≫
        run (Xs n m k ℓ t).right.res (κ v)) ▷ ctx Θ) ≫ M) :
    ∀ r : CRes n m k ℓ t, Interp Θ kf r κ' =
      Fr n m k ℓ t Θ ≫ (Interp post_secure.sim.QFields kf r κ ▷ ctx Θ) ≫ M
  | .det v c => H v c
  | .br θ' f => by
    simp only [Interp]
    rw [Br_congr Θ θ' fun y => Interp_frame Θ kf κ' κ M H (f y)]
    exact Br_frame Θ θ' _ M

end ACBB84
