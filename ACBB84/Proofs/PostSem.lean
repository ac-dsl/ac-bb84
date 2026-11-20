/-
# `post_secure`, S1: what the catch-up does

The simulator's catch-up, run against KEY and its copies from their fields written, as a value: the fields after, or
one branch over Bob's outcome (`CRes`, interpreted by `Interp`). It is four blocks (`catchK_blocks`): Alice prepares,
Bob measures and answers, Alice answers, Bob judges; each block's effect is known (`semA`, `semB`, `semGA`, `semGB`),
and blocks compose (`Interp_bind`).
-/
import ACBB84.Proofs.PostKnown

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable (n m k ℓ t : ℕ)

/-- The simulator's fields. -/
abbrev SF := Vals (post_secure.sim.Fields n m k ℓ t)
/-- The context the simulator's code runs in. -/
noncomputable abbrev Γs : List QSys := [] ++ᶜ post_secure.sim.QFields

/-! ### The catch-up, block by block -/

/-- Alice prepares, if she started and has not yet. -/
noncomputable def blkA (Θ : List QSys) (sA : Bool) (v : SF n m k ℓ t) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ Θ) ([] ++ᶜ Θ) (SF n m k ℓ t) :=
  match v with
  | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
    if (sA && !aliceSent) = true then
      QCode.askQ [] Θ [] (Sum.inr (Sum.inl (Sum.inl (Sum.inl QMEAS.A.Tag.Prepare))))
        [RegTy.of (BB84.Bits n × BB84.Bits n)] [] ((x, θ), PUnit.unit) (Iso.refl _) (Iso.refl _) fun _ =>
        .done (x, θ, π, pa, au, θ', y, true, measured, baDone, answered, abDone, judged, toAlice, toBob, ())
    else .done (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ())

/-- Bob measures and sends his bases, if he started and has not measured yet. -/
noncomputable def blkB (Θ : List QSys) (sB : Bool) (v : SF n m k ℓ t) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ Θ) ([] ++ᶜ Θ) (SF n m k ℓ t) :=
  match v with
  | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
    if (sB && !measured) = true then
      QCode.askQ [] Θ [] (Sum.inr (Sum.inl (Sum.inl (Sum.inr QMEAS.B.Tag.Measure)))) [RegTy.of (BB84.Bits n)]
        [RegTy.of (Option (BB84.Bits n))] (θ', PUnit.unit) (Iso.refl _) (Iso.refl _) fun o =>
        if Option.isSome o.1 = true then
          QCode.askQ [] Θ [] (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr AUTHR.B.Tag.Send))))))
            [RegTy.of (BobMsg n)] [] (θ', PUnit.unit) (Iso.refl _) (Iso.refl _) fun _ =>
            .done (x, θ, π, pa, au, θ', Option.getD o.1 y, aliceSent, true, baDone, answered, abDone, judged, toAlice,
              toBob, ())
        else .done (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ())
    else .done (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ())

/-- Alice answers, if she asked for the key, Bob's bases came and she has not answered yet. -/
noncomputable def blkGA (Θ : List QSys) (gA : Bool) (v : SF n m k ℓ t) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ Θ) ([] ++ᶜ Θ) (SF n m k ℓ t) :=
  match v with
  | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
    if (gA && (baDone && !answered)) = true then
      QCode.askQ [] Θ [] (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl AUTH.A.Tag.Send)))))
        [RegTy.of (AliceMsg n m k ℓ t)] [] (aliceMsg x θ π pa au θ', PUnit.unit) (Iso.refl _) (Iso.refl _) fun _ =>
        .done (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, true, abDone, judged, toAlice, toBob, ())
    else .done (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ())

/-- Bob judges, if he asked for the key, Alice's answer came and he has not judged yet. -/
noncomputable def blkGB (Θ : List QSys) (gB : Bool) (v : SF n m k ℓ t) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ Θ) ([] ++ᶜ Θ) (SF n m k ℓ t) :=
  match v with
  | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
    if (gB && (abDone && !judged)) = true then
      QCode.askQ [] Θ [] (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr AUTHR.B.Tag.Send))))))
        [RegTy.of Bool] [] ((bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1, PUnit.unit)
        (Iso.refl _) (Iso.refl _) fun _ =>
        .done (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, true, toAlice, toBob, ())
    else .done (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ())

/-- **The catch-up is its four blocks.** -/
theorem catchK_blocks (sA gA sB gB : Bool) {Δ : List QSys} {α : Type} (v : SF n m k ℓ t)
    (κ : SF n m k ℓ t → QCode (SIc n m k ℓ t) (Γs) Δ α) :
    catchK n m k ℓ t sA gA sB gB v κ = (blkA n m k ℓ t post_secure.sim.QFields sA v).bind fun v =>
      (blkB n m k ℓ t post_secure.sim.QFields sB v).bind fun v =>
        (blkGA n m k ℓ t post_secure.sim.QFields gA v).bind fun v =>
          (blkGB n m k ℓ t post_secure.sim.QFields gB v).bind κ := by
  obtain ⟨x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ⟨⟩⟩ := v
  simp only [catchK, blkA, blkB, blkGA, blkGB, QCode_ite_bind, QCode.bind]

/-! ### What a catch-up does, as a value -/

/-- The four copies' fields: `vb`'s channel (verdict), `ba`'s, `ab`'s, QMEAS. -/
abbrev Cop := Vals (AUTHR.Fields Bool) × Vals (AUTHR.Fields (BobMsg n)) × Vals (AUTH.Fields (AliceMsg n m k ℓ t)) ×
  Vals (QMEAS.Fields n)

/-- **The result of a catch-up**: the simulator's and the copies' fields after it, or one branch over the outcome of Bob
measuring in the bases `θ'`. -/
inductive CRes
  | det (v : SF n m k ℓ t) (c : Cop n m k ℓ t)
  | br (θ' : BB84.Bits n) (f : BB84.Bits n → CRes)

variable {n m k ℓ t}

/-- One result, then another from each of its outcomes. -/
def CRes.bind : CRes n m k ℓ t → (SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) → CRes n m k ℓ t
  | .det v c, g => g v c
  | .br θ' f, g => .br θ' fun y => (f y).bind g

variable (n m k ℓ t)

/-- The copies' and KEY's fields, from the copies' as one. -/
noncomputable abbrev xsC (c : Cop n m k ℓ t) (kf : Vals (KEY.Fields ℓ)) : Vals (Xs n m k ℓ t).Ts :=
  xsOf n m k ℓ t c.1 c.2.1 c.2.2.1 c.2.2.2 kf

variable {n m k ℓ t}

variable (n m k ℓ t) in
/-- **Bob's measurement, with `Θ` behind**: the measuring code run beside `Θ`, then in each branch `K` of the outcome,
from the fields written. -/
noncomputable def Br (Θ : List QSys) (θ' : BB84.Bits n) {Z : QSys}
    (K : BB84.Bits n → (ctx ([] ++ᶜ Θ) ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z)) :
    ctx ([] ++ᶜ Θ) ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z :=
  (β_ (ctx Θ) (ctx (Xs n m k ℓ t).qf)).hom ≫ (((λ_ _).inv ≫ Pre n m k ℓ t θ') ▷ ctx Θ) ≫ (join _ Θ).hom ≫
    (((measC n m k ℓ t).extend Θ).toProg fun y => .ret ((join _ Θ).inv ≫
      (((join [] (Xs n m k ℓ t).qf).inv ≫ (λ_ _).hom) ▷ ctx Θ) ≫ (β_ (ctx (Xs n m k ℓ t).qf) (ctx Θ)).hom ≫ K y)).eval

theorem brNil_aux {A Xq Z : QSys} (J : A ⟶ Xq) (K : 𝟙_ QSys ⊗ Xq ⟶ Z) :
    (J ▷ 𝟙_ QSys) ≫ (β_ Xq (𝟙_ QSys)).hom ≫ K = (((λ_ A).inv ≫ (𝟙_ QSys ◁ J) ≫ K) ▷ 𝟙_ QSys) ≫ (ρ_ Z).hom := by
  rw [braiding_tensorUnit_right]
  simp only [whiskerRight_id, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [← leftUnitor_inv_naturality_assoc]

/-- With nothing behind, Bob's measurement is the measuring code, then the fields. -/
theorem Br_nil (θ' : BB84.Bits n) {Z : QSys}
    (K : BB84.Bits n → (ctx ([] ++ᶜ post_secure.sim.QFields) ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z)) :
    Br n m k ℓ t post_secure.sim.QFields θ' K =
      Pre n m k ℓ t θ' ≫ ((measC n m k ℓ t).toProg fun y => .ret (Jm n m k ℓ t ≫ K y)).eval := by
  have e : ∀ y, (join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) post_secure.sim.QFields).inv ≫
      (((join [] (Xs n m k ℓ t).qf).inv ≫ (λ_ _).hom) ▷ ctx post_secure.sim.QFields) ≫
        (β_ (ctx (Xs n m k ℓ t).qf) (ctx post_secure.sim.QFields)).hom ≫ K y =
      (join _ post_secure.sim.QFields).inv ≫ ((Jm n m k ℓ t ≫ K y) ▷ ctx post_secure.sim.QFields) ≫ (ρ_ Z).hom := by
    intro y
    simp only [Jm, Category.assoc]
    exact congrArg (_ ≫ ·) (brNil_aux _ _)
  unfold Br
  have h2 : (((measC n m k ℓ t).extend post_secure.sim.QFields).toProg fun a => .ret ((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) post_secure.sim.QFields).inv ≫
      ((Jm n m k ℓ t ≫ K a) ▷ ctx post_secure.sim.QFields))).eval ≫ (ρ_ Z).hom =
      (((measC n m k ℓ t).extend post_secure.sim.QFields).toProg fun a => .ret ((join ((SIq n m k ℓ t).QOut (measP n m k ℓ t) ++ᶜ (Xs n m k ℓ t).qf) post_secure.sim.QFields).inv ≫
        ((Jm n m k ℓ t ≫ K a) ▷ ctx post_secure.sim.QFields) ≫ (ρ_ Z).hom)).eval := by
    rw [eval_toProg_comp]
    simp only [AC.Prog.eval_ret, Category.assoc]
  rw [eval_toProg_congr _ e, ← h2, ← Category.assoc (join _ _).hom, eval_extend]
  generalize ((measC n m k ℓ t).toProg fun a => Prog.ret (Jm n m k ℓ t ≫ K a)).eval = E
  generalize Pre n m k ℓ t θ' = Q
  dsimp only [post_secure.sim.QFields, ctx] at Q ⊢
  rw [braiding_tensorUnit_left]
  simp only [whiskerRight_id, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  monoidal

theorem Br_congr (Θ : List QSys) (θ' : BB84.Bits n) {Z : QSys}
    {K K' : BB84.Bits n → (ctx ([] ++ᶜ Θ) ⊗ ctx (Xs n m k ℓ t).qf ⟶ Z)} (h : ∀ y, K y = K' y) :
    Br n m k ℓ t Θ θ' K = Br n m k ℓ t Θ θ' K' := by
  rw [funext h]

/-- **A result, run on**: from the fields after, KEY's `kf` beside, the rest of the simulator's code. -/
noncomputable def Interp (Θ : List QSys) (kf : Vals (KEY.Fields ℓ)) : CRes n m k ℓ t → {B : QSys} →
    (SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) →
      (ctx ([] ++ᶜ Θ) ⊗ ctx (Xs n m k ℓ t).qf ⟶ B ⊗ (Xs n m k ℓ t).right.res.State)
  | .det v c, _, κ => (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsC n m k ℓ t c kf)) ≫
      run (Xs n m k ℓ t).right.res (κ v)
  | .br θ' f, _, κ => Br n m k ℓ t Θ θ' fun y => Interp Θ kf (f y) κ

/-- **Results compose**: a result run on by code whose effect, from every fields, is known. -/
theorem Interp_bind (Θ : List QSys) (kf : Vals (KEY.Fields ℓ)) {B : QSys}
    (g : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t)
    (K : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B)
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B)
    (h : ∀ v c, (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsC n m k ℓ t c kf)) ≫
      run (Xs n m k ℓ t).right.res (K v) = Interp Θ kf (g v c) κ) :
    ∀ r : CRes n m k ℓ t, Interp Θ kf r K = Interp Θ kf (r.bind g) κ
  | .det v c => h v c
  | .br θ' f => by
    simp only [Interp, CRes.bind]
    exact Br_congr Θ θ' fun y => Interp_bind Θ kf g K κ h (f y)

/-! ### Each block's effect -/

variable (n m k ℓ t)

/-- Alice's preparation, as a result. -/
noncomputable def semA (sA : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : CRes n m k ℓ t :=
  match v, c with
  | (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()), (vv, vb, va, vq) =>
    if (sA && !aS) = true then
      .det (x, θ, π, pa, au, θ', y, true, ms, bD, an, aD, jd, tA, tB, ()) (vv, vb, va, prepQ n (x, θ) vq)
    else .det (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) (vv, vb, va, vq)

/-- Bob's measurement and answer, as a result. -/
noncomputable def semB (sB : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : CRes n m k ℓ t :=
  match v, c with
  | (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()), (vv, vb, va, (pr, tk, rd, mq, ())) =>
    if (sB && !ms) = true then
      if (rd && !mq) = true then
        .br θ' fun y' => .det (x, θ, π, pa, au, θ', y', aS, true, bD, an, aD, jd, tA, tB, ())
          (vv, sendV θ' vb, va, (pr, tk, rd, true, ()))
      else .det (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) (vv, vb, va, (pr, tk, rd, mq, ()))
    else .det (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) (vv, vb, va, (pr, tk, rd, mq, ()))

/-- Alice's answer, as a result. -/
noncomputable def semGA (gA : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : CRes n m k ℓ t :=
  match v, c with
  | (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()), (vv, vb, va, vq) =>
    if (gA && (bD && !an)) = true then
      .det (x, θ, π, pa, au, θ', y, aS, ms, bD, true, aD, jd, tA, tB, ())
        (vv, vb, sendV (aliceMsg x θ π pa au θ') va, vq)
    else .det (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) (vv, vb, va, vq)

/-- Bob's verdict, as a result. -/
noncomputable def semGB (gB : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : CRes n m k ℓ t :=
  match v, c with
  | (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()), (vv, vb, va, vq) =>
    if (gB && (aD && !jd)) = true then
      .det (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, true, tA, tB, ())
        (sendV (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1 vv, vb, va, vq)
    else .det (x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ()) (vv, vb, va, vq)

variable {n m k ℓ t}

/-- The casts a renamed question carries, on a question written. -/
macro "rename_cast" : tactic => `(tactic| (
    simp only [Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, eqToIso.hom, Category.id_comp]
    first
      | (erw [eqToHom_refl, Category.comp_id]; done)
      | (erw [eqToHom_refl, Category.comp_id]; rfl)
      | rfl))

theorem sem_blkA (Θ : List QSys) (sA : Bool) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) :
    (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res (((blkA n m k ℓ t Θ sA v).rename (σSI n m k ℓ t)).toProg κ) =
      Interp Θ kf (semA n m k ℓ t sA v (vv, vb, va, vq)) κ := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [blkA, semA]
  split_ifs
  · simp only [QCode.rename]
    exact (run_askQ_of_knownΘ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (prep_stepX vv vb va vq kf (x, θ))).trans rfl
  · rfl

theorem sem_blkGA (Θ : List QSys) (gA : Bool) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) :
    (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res (((blkGA n m k ℓ t Θ gA v).rename (σSI n m k ℓ t)).toProg κ) =
      Interp Θ kf (semGA n m k ℓ t gA v (vv, vb, va, vq)) κ := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [blkGA, semGA]
  split_ifs
  · simp only [QCode.rename]
    exact (run_askQ_of_knownΘ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (abSend_stepX vv vb va vq kf (aliceMsg x θ π pa au θ'))).trans rfl
  · rfl

theorem sem_blkGB (Θ : List QSys) (gB : Bool) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) :
    (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res (((blkGB n m k ℓ t Θ gB v).rename (σSI n m k ℓ t)).toProg κ) =
      Interp Θ kf (semGB n m k ℓ t gB v (vv, vb, va, vq)) κ := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  simp only [blkGB, semGB]
  split_ifs
  · simp only [QCode.rename]
    exact (run_askQ_of_knownΘ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (vbSend_stepX vv vb va vq kf (bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1)).trans rfl
  · rfl

theorem sem_blkB (Θ : List QSys) (sB : Bool) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) :
    (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res (((blkB n m k ℓ t Θ sB v).rename (σSI n m k ℓ t)).toProg κ) =
      Interp Θ kf (semB n m k ℓ t sB v (vv, vb, va, vq)) κ := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨pr, tk, rd, mq, ⟨⟩⟩ := vq
  simp only [blkB, semB]
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ : rd = true ∧ mq = false := by simpa using h2
    simp only [QCode.rename]
    refine (run_askQ_branchΘ' (R := (Xs n m k ℓ t).right.res) (Θ := Θ) (i := measP n m k ℓ t)
      (w := writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va (pr, tk, true, false, ()) kf))
      (c := measC n m k ℓ t) (Pre := Pre n m k ℓ t θ')
      (G := fun _ => (join [] (Xs n m k ℓ t).qf).inv ≫ (λ_ _).hom ≫ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts
        (xsOf n m k ℓ t vv vb va (pr, tk, true, true, ()) kf)) (a := fun y' => (some y', ())) (κ := κ)
      (qi := (writeAll [] [] [RegTy.of (BB84.Bits n)] (θ', ()) : 𝟙_ QSys ⟶ (SIq n m k ℓ t).iface.In (measP n m k ℓ t)))
      (ao := fun y' => (writeAll [] [] [RegTy.of (Option (BB84.Bits n))] (some y', ()) :
        𝟙_ QSys ⟶ (SIq n m k ℓ t).iface.Out (measP n m k ℓ t))) (Xs := _) (Us := _) (q := _) (eIn := _)
      (eOut := _) (k := _) (hq := by rename_cast) (ha := fun _ => by rename_cast)
      (hstep := meas_stepX vv vb va pr tk kf θ')).trans ?_
    simp only [Interp, Br]
    refine congrArg (fun z => _ ≫ _ ≫ _ ≫ z) (eval_toProg_congr _ fun y' => ?_)
    simp only [Option.isSome_some, ite_true, QCode.rename, comp_whiskerRight, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc]
    refine congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ≫ z) ?_
    exact (run_askQ_of_knownΘ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (baSend_stepX vv vb va (pr, tk, true, true, ()) kf θ')).trans rfl
  · have hv : (!(pr, tk, rd, mq, ()).2.2.1 || (pr, tk, rd, mq, ()).2.2.2.1) = true := by
      cases rd <;> cases mq <;> simp_all
    simp only [QCode.rename]
    refine (run_askQ_of_knownΘ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
      (measNone_stepX vv vb va (pr, tk, rd, mq, ()) kf θ' hv)).trans ?_
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, QCode.rename]
    rfl
  · rfl

variable (n m k ℓ t) in
/-- **What the catch-up does**, from what KEY showed: its four blocks' effects, one after the other. -/
noncomputable def CU (sA gA sB gB : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : CRes n m k ℓ t :=
  (semA n m k ℓ t sA v c).bind fun v c => (semB n m k ℓ t sB v c).bind fun v c =>
    (semGA n m k ℓ t gA v c).bind fun v c => semGB n m k ℓ t gB v c

/-- **The four blocks, run from the copies' and KEY's fields written, `Θ` behind, are their effects.** -/
theorem sem_blocks (Θ : List QSys) (sA gA sB gB : Bool) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx ([] ++ᶜ Θ)) B) :
    (ctx ([] ++ᶜ Θ) ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res ((((blkA n m k ℓ t Θ sA v).bind fun v => (blkB n m k ℓ t Θ sB v).bind fun v =>
        (blkGA n m k ℓ t Θ gA v).bind fun v => (blkGB n m k ℓ t Θ gB v).bind .done).rename (σSI n m k ℓ t)).toProg κ) =
      Interp Θ kf (CU n m k ℓ t sA gA sB gB v (vv, vb, va, vq)) κ := by
  simp only [QCode.rename_bind, QCode.toProg_bind, QCode.rename, QCode.toProg]
  rw [sem_blkA, CU, Interp_bind Θ kf (fun v c => (semB n m k ℓ t sB v c).bind fun v c =>
      (semGA n m k ℓ t gA v c).bind fun v c => semGB n m k ℓ t gB v c) _ κ fun v c => by
    obtain ⟨vv, vb, va, vq⟩ := c
    rw [sem_blkB, Interp_bind Θ kf (fun v c => (semGA n m k ℓ t gA v c).bind fun v c => semGB n m k ℓ t gB v c) _ κ
      fun v c => by
        obtain ⟨vv, vb, va, vq⟩ := c
        rw [sem_blkGA, Interp_bind Θ kf (fun v c => semGB n m k ℓ t gB v c) _ κ fun v c => by
          obtain ⟨vv, vb, va, vq⟩ := c
          exact sem_blkGB Θ gB v vv vb va vq kf κ]]]

/-- **The catch-up, run from the copies' and KEY's fields written, is its effect.** -/
theorem sem_catch (sA gA sB gB : Bool) (v : SF n m k ℓ t) (vv vb va vq kf) {B : QSys}
    (κ : SF n m k ℓ t → Prog (SIq n m k ℓ t).iface (ctx Γs) B) :
    (ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (xsOf n m k ℓ t vv vb va vq kf)) ≫
      run (Xs n m k ℓ t).right.res (((catchK n m k ℓ t sA gA sB gB v .done).rename (σSI n m k ℓ t)).toProg κ) =
      Interp post_secure.sim.QFields kf (CU n m k ℓ t sA gA sB gB v (vv, vb, va, vq)) κ := by
  rw [catchK_blocks]
  exact sem_blocks post_secure.sim.QFields sA gA sB gB v vv vb va vq kf κ

/-! ### The catch-up map, on the fused system -/

theorem gJoin_append (Ts' : List (RegTy QSys)) (qf' : List QSys) (Ts : List (RegTy QSys)) (qf : List QSys)
    (v₁ : Vals Ts') (v₂ : Vals Ts) :
    ((join qf' qf).inv ≫ (writeAll [] qf' Ts' v₁ ▷ ctx qf) ≫ (_ ◁ writeAll [] qf Ts v₂)) ≫ gJoin Ts' qf' Ts qf =
      writeAll [] (qf' ++ᶜ qf) (Ts' ++ Ts) (Vals.append _ _ v₁ v₂) := by
  have := gJoin_written Ts' qf' Ts qf (Vals.append _ _ v₁ v₂)
  rw [Vals.split_append, Category.id_comp, MonoidalCategory.tensorHom_def] at this
  exact this

theorem gJoin_append' (Ts' : List (RegTy QSys)) (qf' : List QSys) (Ts : List (RegTy QSys)) (qf : List QSys)
    (v₁ : Vals Ts') (v₂ : Vals Ts) :
    ((join ([] ++ᶜ qf') qf).inv ≫ (writeAll [] qf' Ts' v₁ ▷ ctx qf) ≫ (_ ◁ writeAll [] qf Ts v₂)) ≫
      gJoin Ts' qf' Ts qf = writeAll [] (qf' ++ᶜ qf) (Ts' ++ Ts) (Vals.append _ _ v₁ v₂) :=
  gJoin_append Ts' qf' Ts qf v₁ v₂


/-- The look and catch-up, renamed: the look asked at KEY, then the catch-up renamed. -/
theorem lookCatch_rename (v : SF n m k ℓ t) :
    (lookCatch n m k ℓ t v).rename (σSI n m k ℓ t) =
      QCode.askQ [] [] [] ((σSI n m k ℓ t).f (Sum.inl KEY.E.Tag.Look)) [] [RegTy.of (Bool × Bool × Bool × Bool)]
        PUnit.unit ((eqToIso ((σSI n m k ℓ t).hIn (Sum.inl KEY.E.Tag.Look))).symm ≪≫
          Iso.refl ((SIc n m k ℓ t).In (Sum.inl KEY.E.Tag.Look)))
        ((eqToIso ((σSI n m k ℓ t).hOut (Sum.inl KEY.E.Tag.Look))).symm ≪≫
          Iso.refl ((SIc n m k ℓ t).Out (Sum.inl KEY.E.Tag.Look))) fun a =>
        (catchK n m k ℓ t a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 v .done).rename (σSI n m k ℓ t) := by
  unfold lookCatch
  rfl

/-- **The fused catch-up, run on**: the simulator's code interpreted by KEY and the copies from their fields written, the
fields joined, is the code run against them, the simulator's fields written beside. -/
theorem eval_interpW_run (c : QCode (SIq n m k ℓ t).iface Γs Γs (SF n m k ℓ t)) (xs : Vals (Xs n m k ℓ t).Ts) :
    (((c.interpW (Xs n m k ℓ t).right.Ts (Xs n m k ℓ t).right.qf (pcXs n m k ℓ t).right xs).bind fun r =>
      .done (Vals.append (post_secure.sim.Fields n m k ℓ t) (Xs n m k ℓ t).Ts r.1 r.2)).toProg
        fun u' => .ret (writeAll [] (post_secure.sim.QFields ++ᶜ (Xs n m k ℓ t).qf)
          (post_secure.sim.Fields n m k ℓ t ++ (Xs n m k ℓ t).Ts) u')).eval =
      (join Γs (Xs n m k ℓ t).qf).inv ≫ ((ctx Γs ◁ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts xs) ≫
        run (Xs n m k ℓ t).right.res (c.toProg fun v' =>
          .ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t) v'))) ≫
        gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf := by
  rw [run_toProg_interpW (Xs n m k ℓ t).right (pcXs n m k ℓ t).right (WRes.stepIs_right _ _ (Xs_stepIs n m k ℓ t))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [eval_toProg_comp, QCode.toProg_bind]
  simp only [QCode.toProg, AC.Prog.eval_ret, Category.assoc]
  refine eval_toProg_congr _ fun a => ?_
  have h := gJoin_append' (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts
    (Xs n m k ℓ t).qf a.1 a.2
  simp only [Category.assoc] at h
  exact h.symm

/-- **The catch-up map, from the fields written**: KEY's flags shown and cleared, then the catch-up's effect, the
simulator's fields written back beside. -/
theorem kC_sem (v : SF n m k ℓ t) (vv vb va vq kf) :
    kC n m k ℓ t (Vals.append _ _ v (xsOf n m k ℓ t vv vb va vq kf)) =
      (join Γs (Xs n m k ℓ t).qf).inv ≫
        Interp post_secure.sim.QFields (lookOut ℓ kf).2 (CU n m k ℓ t (lookOut ℓ kf).1.1.1 (lookOut ℓ kf).1.1.2.1 (lookOut ℓ kf).1.1.2.2.1
          (lookOut ℓ kf).1.1.2.2.2 v (vv, vb, va, vq))
          (fun v' => .ret (writeAll [] post_secure.sim.QFields (post_secure.sim.Fields n m k ℓ t) v')) ≫
        gJoin (post_secure.sim.Fields n m k ℓ t) post_secure.sim.QFields (Xs n m k ℓ t).Ts (Xs n m k ℓ t).qf := by
  show (((((lookCatch n m k ℓ t v).rename (σSI n m k ℓ t)).interpW (Xs n m k ℓ t).right.Ts (Xs n m k ℓ t).right.qf
    (pcXs n m k ℓ t).right (xsOf n m k ℓ t vv vb va vq kf)).bind fun r =>
      .done (Vals.append (post_secure.sim.Fields n m k ℓ t) (Xs n m k ℓ t).Ts r.1 r.2)).toProg
        fun u' => .ret (writeAll [] (post_secure.sim.QFields ++ᶜ (Xs n m k ℓ t).qf)
          (post_secure.sim.Fields n m k ℓ t ++ (Xs n m k ℓ t).Ts) u')).eval = _
  rw [eval_interpW_run]
  refine congrArg (fun z => _ ≫ z ≫ _) ?_
  obtain ⟨key, sA', sB', fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := kf
  rw [lookCatch_rename]
  refine (run_askQ_of_known _ _ _ _ _ _ _ _ _ _ _ _ (by rename_cast) (by rename_cast)
    (look_stepX vv vb va vq _)).trans ?_
  exact sem_catch nSA nGA nSB nGB v vv vb va vq _ _

end ACBB84
