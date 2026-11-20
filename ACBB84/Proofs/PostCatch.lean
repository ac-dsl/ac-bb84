/-
# `post_secure`, S1: the catch-up

The ideal world's simulator is lazy: it plays Alice's and Bob's moves on its copies only when Eve acts. The eager
run catches up after every step (`C`, the simulator's own catch-up, compiled as the language compiles it: `catchK`).
The fused ideal system is simulated by the eager run, the map of states the catch-up itself.
-/
import ACBB84.Proofs.PostIdeal

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

namespace ACBB84

variable (n m k ℓ t : ℕ)

/-- The simulator's questions' interface (the core's sum, as generated). -/
noncomputable abbrev SIc := (KEY.E ℓ).iface ⊕ᵢ ((((QMEAS.A n).iface ⊕ᵢ (QMEAS.B n).iface) ⊕ᵢ
      (((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ (AUTH.B (AliceMsg n m k ℓ t)).iface) ⊕ᵢ
        (((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.B (BobMsg n)).iface) ⊕ᵢ
          ((AUTHR.A Bool).iface ⊕ᵢ (AUTHR.B Bool).iface)))) ⊕ᵢ
      ((QMEAS.E n).iface ⊕ᵢ ((AUTH.E (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.E (BobMsg n)).iface ⊕ᵢ (AUTHR.E Bool).iface))))

/-- **The simulator's catch-up**, in the form the language compiles it: from what KEY showed (`sA gA sB gB`) and the
simulator's fields, the moves Alice and Bob made since, run on the copies; then `κ`, on the fields after. -/
noncomputable def catchK (sA gA sB gB : Bool) {α : Type} (v : Vals (post_secure.sim.Fields n m k ℓ t))
    (κ : Vals (post_secure.sim.Fields n m k ℓ t) → QCode (SIc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields)
      ([] ++ᶜ post_secure.sim.QFields) α) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields) ([] ++ᶜ post_secure.sim.QFields) α :=
  match v with
  | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
    have ac_v2777 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
      have ac_v2819 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
        have ac_v2886 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
          have ac_v2912 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
            κ (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ())
          if (gB && (abDone && !judged)) = true then
            have judged := true
            QCode.askQ [] [] [] (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr AUTHR.B.Tag.Send))))))
              [RegTy.of Bool] [] ((bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1, PUnit.unit)
              (Iso.refl _) (Iso.refl _) fun _ =>
              ac_v2912 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
          else ac_v2912 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
        if (gA && (baDone && !answered)) = true then
          have answered := true
          QCode.askQ [] [] [] (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl AUTH.A.Tag.Send)))))
            [RegTy.of (AliceMsg n m k ℓ t)] [] (aliceMsg x θ π pa au θ', PUnit.unit)
            (Iso.refl _) (Iso.refl _) fun _ =>
            ac_v2886 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
        else ac_v2886 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
      if (sB && !measured) = true then
        QCode.askQ [] [] [] (Sum.inr (Sum.inl (Sum.inl (Sum.inr QMEAS.B.Tag.Measure)))) [RegTy.of (BB84.Bits n)]
          [RegTy.of (Option (BB84.Bits n))] (θ', PUnit.unit) (Iso.refl _) (Iso.refl _) fun ac_v2885 =>
          have outcome := ac_v2885.1
          have ac_v2863 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
            ac_v2819 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
          if Option.isSome outcome = true then
            have y := Option.getD outcome y
            have measured := true
            QCode.askQ [] [] [] (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr AUTHR.B.Tag.Send))))))
              [RegTy.of (BobMsg n)] [] (θ', PUnit.unit) (Iso.refl _) (Iso.refl _) fun _ =>
              ac_v2863 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
          else ac_v2863 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
      else ac_v2819 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
    if (sA && !aliceSent) = true then
      have aliceSent := true
      QCode.askQ [] [] [] (Sum.inr (Sum.inl (Sum.inl (Sum.inl QMEAS.A.Tag.Prepare))))
        [RegTy.of (BB84.Bits n × BB84.Bits n)] [] ((x, θ), PUnit.unit) (Iso.refl _) (Iso.refl _) fun _ =>
        ac_v2777 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
    else ac_v2777 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob

/-- The copies' ports, as the simulator asks them (the core's sums). -/
noncomputable abbrev Pc := ((((QMEAS.A n).iface ⊕ᵢ (QMEAS.B n).iface) ⊕ᵢ
      (((AUTH.A (AliceMsg n m k ℓ t)).iface ⊕ᵢ (AUTH.B (AliceMsg n m k ℓ t)).iface) ⊕ᵢ
        (((AUTHR.A (BobMsg n)).iface ⊕ᵢ (AUTHR.B (BobMsg n)).iface) ⊕ᵢ
          ((AUTHR.A Bool).iface ⊕ᵢ (AUTHR.B Bool).iface)))) ⊕ᵢ
      ((QMEAS.E n).iface ⊕ᵢ ((AUTH.E (AliceMsg n m k ℓ t)).iface ⊕ᵢ ((AUTHR.E (BobMsg n)).iface ⊕ᵢ (AUTHR.E Bool).iface))))

/-- **The catch-up on the copies' ports alone**, as the language compiles it: from what KEY showed (`sA gA sB gB`) and the
simulator's fields, the moves Alice and Bob made since, run on the copies; then `κ`, on the fields after. -/
noncomputable def catchC (sA gA sB gB : Bool) {α : Type} (v : Vals (post_secure.sim.Fields n m k ℓ t))
    (κ : Vals (post_secure.sim.Fields n m k ℓ t) → QCode (Pc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields)
      ([] ++ᶜ post_secure.sim.QFields) α) :
    QCode (Pc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields) ([] ++ᶜ post_secure.sim.QFields) α :=
  match v with
  | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
    have ac_v2777 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
      have ac_v2819 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
        have ac_v2886 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
          have ac_v2912 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
            κ (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ())
          if (gB && (abDone && !judged)) = true then
            have judged := true
            QCode.askQ [] [] [] (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr AUTHR.B.Tag.Send)))))
              [RegTy.of Bool] [] ((bobFinish (ℓ := ℓ) y θ' (aliceMsg x θ π pa au θ')).1, PUnit.unit)
              (Iso.refl _) (Iso.refl _) fun _ =>
              ac_v2912 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
          else ac_v2912 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
        if (gA && (baDone && !answered)) = true then
          have answered := true
          QCode.askQ [] [] [] (Sum.inl (Sum.inr (Sum.inl (Sum.inl AUTH.A.Tag.Send))))
            [RegTy.of (AliceMsg n m k ℓ t)] [] (aliceMsg x θ π pa au θ', PUnit.unit)
            (Iso.refl _) (Iso.refl _) fun _ =>
            ac_v2886 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
        else ac_v2886 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
      if (sB && !measured) = true then
        QCode.askQ [] [] [] (Sum.inl (Sum.inl (Sum.inr QMEAS.B.Tag.Measure))) [RegTy.of (BB84.Bits n)]
          [RegTy.of (Option (BB84.Bits n))] (θ', PUnit.unit) (Iso.refl _) (Iso.refl _) fun ac_v2885 =>
          have outcome := ac_v2885.1
          have ac_v2863 := fun x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob =>
            ac_v2819 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
          if Option.isSome outcome = true then
            have y := Option.getD outcome y
            have measured := true
            QCode.askQ [] [] [] (Sum.inl (Sum.inr (Sum.inr (Sum.inl (Sum.inr AUTHR.B.Tag.Send)))))
              [RegTy.of (BobMsg n)] [] (θ', PUnit.unit) (Iso.refl _) (Iso.refl _) fun _ =>
              ac_v2863 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
          else ac_v2863 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
      else ac_v2819 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
    if (sA && !aliceSent) = true then
      have aliceSent := true
      QCode.askQ [] [] [] (Sum.inl (Sum.inl (Sum.inl QMEAS.A.Tag.Prepare)))
        [RegTy.of (BB84.Bits n × BB84.Bits n)] [] ((x, θ), PUnit.unit) (Iso.refl _) (Iso.refl _) fun _ =>
        ac_v2777 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob
    else ac_v2777 x θ π pa au θ' y aliceSent measured baDone answered abDone judged toAlice toBob

theorem QCode_ite_bind {P : Interface QSys} {Γ Δ Θ : List QSys} {α β : Type} (c : Prop) [Decidable c]
    (A B : QCode P Γ Δ α) (f : α → QCode P Δ Θ β) :
    (if c then A else B).bind f = if c then A.bind f else B.bind f := by
  split <;> rfl

theorem QCode_ite_inr {P P' : Interface QSys} {Γ Δ : List QSys} {α : Type} (c : Prop) [Decidable c]
    (A B : QCode P' Γ Δ α) : (if c then A else B).inr (P := P) = if c then A.inr else B.inr := by
  split <;> rfl

theorem catchK_bind (sA gA sB gB : Bool) {α : Type} (v : Vals (post_secure.sim.Fields n m k ℓ t))
    (κ : Vals (post_secure.sim.Fields n m k ℓ t) → QCode (SIc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields)
      ([] ++ᶜ post_secure.sim.QFields) α) :
    catchK n m k ℓ t sA gA sB gB v κ = (catchK n m k ℓ t sA gA sB gB v .done).bind κ := by
  obtain ⟨x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ⟨⟩⟩ := v
  simp only [catchK, QCode_ite_bind, QCode.bind]

theorem catchK_eq (sA gA sB gB : Bool) {α : Type} (v : Vals (post_secure.sim.Fields n m k ℓ t))
    (κ : Vals (post_secure.sim.Fields n m k ℓ t) → QCode (SIc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields)
      ([] ++ᶜ post_secure.sim.QFields) α) :
    catchK n m k ℓ t sA gA sB gB v κ =
      ((catchC n m k ℓ t sA gA sB gB v .done).inr (P := (KEY.E ℓ).iface)).bind κ := by
  rw [catchK_bind]
  obtain ⟨x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ⟨⟩⟩ := v
  simp only [catchK, catchC, QCode_ite_bind, QCode_ite_inr, QCode.inr, QCode.bind]

/-- The simulator at `ba.Deliver`: KEY looked at, the catch-up, then the delivery. -/
theorem sim_baDeliver (q : Vals []) (v : Vals (post_secure.sim.Fields n m k ℓ t)) :
    post_secure.sim.handle__part__part__part_ba_E_Deliver n m k ℓ t q v =
      QCode.askQ [] [] [] (Sum.inl KEY.E.Tag.Look) [] [RegTy.of (Bool × Bool × Bool × Bool)] PUnit.unit
        (Iso.refl _) (Iso.refl _) fun a => match a.1 with
        | (sA, gA, sB, gB) => catchK n m k ℓ t sA gA sB gB v fun v' => match v' with
          | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
            QCode.askQ [] [] [] (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl AUTHR.E.Tag.Deliver))))) [] []
              PUnit.unit (Iso.refl _) (Iso.refl _) fun _ =>
              if measured = true then
                QCode.done ((), x, θ, π, pa, au, θ', y, aliceSent, measured, true, answered, abDone, judged, toAlice,
                  toBob, ())
              else QCode.done ((), x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged,
                toAlice, toBob, ()) := by
  unfold post_secure.sim.handle__part__part__part_ba_E_Deliver
  rfl

/-- KEY's look: what it shows, and its fields after (the four flags cleared). -/
noncomputable abbrev lookOut (ℓ : ℕ) (v : Vals (KEY.Fields ℓ)) :
    Vals ((KEY.O ℓ).A (.inr .Look)) × Vals (KEY.Fields ℓ) :=
  match v with
  | (key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ()) =>
    (((nSA, nGA, nSB, nGB), ()), (key, sA, sB, fA, fB, false, false, false, false, ()))

theorem look_eval (ℓ : ℕ) (v : Vals (KEY.Fields ℓ)) {B : QSys} (κ : _ → Prog (Interface.empty (C := QSys)) _ B) :
    (((KEY.hres ℓ).pc (.inr .Look) v).toProg κ).eval = (κ (lookOut ℓ v)).eval := by
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := v
  simp only [HRes.pc, fullCode, wholeCode, KEY.hres, QCode.readC, QCode.place, QCode.bind,
    QCode.toProg, eval_precomp, Iso.symm_hom]
  rw [KEY.handle_E_Look_eq]
  simp only [QCode.extend, QCode.bind, QCode.toProg, eval_precomp, Iso.hom_inv_id_assoc, readV, ownV, mergeV]
  rw [Iso.symm_hom, Iso.hom_inv_id_assoc]

/-! ### The catch-up, on the fused ideal system -/

/-- KEY looked at, then the catch-up. -/
noncomputable def lookCatch (v : Vals (post_secure.sim.Fields n m k ℓ t)) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields) ([] ++ᶜ post_secure.sim.QFields)
      (Vals (post_secure.sim.Fields n m k ℓ t)) :=
  QCode.askQ [] [] [] (Sum.inl KEY.E.Tag.Look) [] [RegTy.of (Bool × Bool × Bool × Bool)] PUnit.unit
    (Iso.refl _) (Iso.refl _) fun a => match a.1 with
    | (sA, gA, sB, gB) => catchK n m k ℓ t sA gA sB gB v .done

/-- KEY's and the copies' code, at the simulator's questions. -/
noncomputable abbrev pcR := (pcXs n m k ℓ t).right

/-- KEY's part of the copies' and KEY's fields. -/
noncomputable abbrev keyOf (xs : Vals (Xs n m k ℓ t).Ts) : Vals (KEY.Fields ℓ) :=
  (Vals.split (F1 n m k ℓ t).Ts (KEY.Fields ℓ) xs).2

/-- The flags KEY shows. -/
noncomputable abbrev flagsOf (xs : Vals (Xs n m k ℓ t).Ts) : Bool × Bool × Bool × Bool :=
  (lookOut ℓ (keyOf n m k ℓ t xs)).1.1

/-- The copies' and KEY's fields, KEY's flags cleared. -/
noncomputable abbrev cleared (xs : Vals (Xs n m k ℓ t).Ts) : Vals (Xs n m k ℓ t).Ts :=
  Vals.append _ _ (Vals.split (F1 n m k ℓ t).Ts (KEY.Fields ℓ) xs).1 (lookOut ℓ (keyOf n m k ℓ t xs)).2

theorem pcR_look : pcR n m k ℓ t (.inl .Look) =
    carryCode (F1 n m k ℓ t).Ts (F1 n m k ℓ t).qf ((KEY.hres ℓ).pc (.inr .Look)) := rfl

theorem look_code (κv : Vals (KEY.Fields ℓ)) :
    (KEY.hres ℓ).pc (.inr .Look) κv =
      .iso (sepIso [] (KEY.QFields ℓ) []) (.iso (sepIso [] (KEY.QFields ℓ) []).symm
        (.done (lookOut ℓ κv))) := by
  obtain ⟨key, sA, sB, fA, fB, nSA, nGA, nSB, nGB, ⟨⟩⟩ := κv
  simp only [HRes.pc, fullCode, wholeCode, KEY.hres, QCode.readC, QCode.place, QCode.bind]
  rw [KEY.handle_E_Look_eq]
  rfl

/-- The copies' and KEY's system, as the simulator asks it. -/
noncomputable abbrev Rs := ((Xs n m k ℓ t).right.res).restrict (σSI n m k ℓ t)

/-- KEY's code at its look, inside the copies' and KEY's system: the flags shown, the flags cleared. -/
theorem pcR_look_eval (xs : Vals (Xs n m k ℓ t).Ts) {B : QSys} (κ : _ → Prog (Interface.empty (C := QSys)) _ B) :
    ((pcR n m k ℓ t (.inl .Look) xs).toProg κ).eval =
      (κ ((flagsOf n m k ℓ t xs, ()), cleared n m k ℓ t xs)).eval := by
  rw [pcR_look]
  simp only [carryCode]
  rw [look_code]
  simp only [QCode.extend, QCode.bind, QCode.toProg, eval_precomp, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, AC.Prog.eval_ret]
  rw [Iso.inv_hom_id_assoc, MonoidalCategory.hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  dsimp only [regs]
  rw [← Category.assoc, carryIn_carryOut, Category.id_comp]

/-- **KEY's look, as the simulator asks it, is a known step**: from the fields written, the flags shown and the fields
written with them cleared. -/
theorem look_step (xs : Vals (Xs n m k ℓ t).Ts) :
    ((writeAll [] [] [] PUnit.unit ≫ ((eqToIso ((σSI n m k ℓ t).hIn (Sum.inl KEY.E.Tag.Look))).symm ≪≫
        Iso.refl ((SIc n m k ℓ t).In (Sum.inl KEY.E.Tag.Look))).inv) ▷ ctx (Xs n m k ℓ t).qf) ≫
      ((SIq n m k ℓ t).iface.In ((σSI n m k ℓ t).f (Sum.inl KEY.E.Tag.Look)) ◁
        writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts xs) ≫
        (Xs n m k ℓ t).right.res.step ((σSI n m k ℓ t).f (Sum.inl KEY.E.Tag.Look)) =
      (λ_ _).hom ≫ writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts (cleared n m k ℓ t xs) ≫ (λ_ _).inv ≫
        ((writeAll [] [] [RegTy.of (Bool × Bool × Bool × Bool)] (flagsOf n m k ℓ t xs, PUnit.unit) ≫
          ((eqToIso ((σSI n m k ℓ t).hOut (Sum.inl KEY.E.Tag.Look))).symm ≪≫
            Iso.refl ((SIc n m k ℓ t).Out (Sum.inl KEY.E.Tag.Look))).inv) ▷ _) := by
  have h := Xs_stepIs n m k ℓ t (.inr (.inl .Look)) xs
  change ((writeAll [] [] [] PUnit.unit ≫ _) ▷ ctx (Xs n m k ℓ t).qf) ≫
    (((KEY.H ℓ).sum (SIq n m k ℓ t)).iface.In (Sum.inr (Sum.inl KEY.E.Tag.Look)) ◁
      writeAll [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts xs) ≫
      (Xs n m k ℓ t).res.step (Sum.inr (Sum.inl KEY.E.Tag.Look)) = _
  rw [h]
  erw [pcR_look_eval n m k ℓ t xs]
  change ((writeAll [] [] [] PUnit.unit ≫ _) ▷ ctx (Xs n m k ℓ t).qf) ≫ (assocJoin [] [] (Xs n m k ℓ t).qf).hom ≫
    QCode.finishH [] (Xs n m k ℓ t).qf (Xs n m k ℓ t).Ts [RegTy.of (Bool × Bool × Bool × Bool)]
      (flagsOf n m k ℓ t xs, PUnit.unit) (cleared n m k ℓ t xs) = _
  rw [finishH_eq, reassoc_of% writeAll_assocJoin_inv, assocJoin_nil_left_hom]
  simp only [writeAll_nil, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, eqToIso.hom, Category.comp_id,
    Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
  erw [eqToHom_refl, id_whiskerRight, Category.id_comp, eqToHom_refl, Category.comp_id]
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]
  rfl

/-! ### The simulator against KEY and its copies, side by side -/

/-- KEY on its adversary face. -/
noncomputable abbrev RK : Resource (KEY.E ℓ).iface :=
  (XK ℓ).res.restrict ⟨Sum.inr, fun _ => rfl, fun _ => rfl⟩

/-- KEY's fields written. -/
noncomputable abbrev wK (κv : Vals (KEY.Fields ℓ)) : 𝟙_ QSys ⟶ (RK ℓ).State :=
  writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) κv

/-- **KEY's look is a known step**: the flags shown, the flags cleared. -/
theorem look_stepK (κv : Vals (KEY.Fields ℓ)) :
    ((KEY.E ℓ).iface.In .Look ◁ wK ℓ κv) ≫ (RK ℓ).step .Look =
      (λ_ _).hom ≫ wK ℓ (lookOut ℓ κv).2 ≫ (λ_ _).inv ≫
        (writeAll [] [] [RegTy.of (Bool × Bool × Bool × Bool)] (lookOut ℓ κv).1 ▷ (RK ℓ).State) := by
  have h := HRes.stepIs (KEY.hres ℓ) (.inr .Look) κv
  have hr : (RK ℓ).step .Look = (XK ℓ).res.step (.inr .Look) := by
    simp only [RK, Resource.restrict_step]
    erw [eqToHom_refl, eqToHom_refl, id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]
  rw [hr]
  change (((KEY.O ℓ).iface.In (Sum.inr KEY.E.Tag.Look)) ◁ writeAll [] (KEY.QFields ℓ) (KEY.Fields ℓ) κv) ≫
    (XK ℓ).res.step (Sum.inr KEY.E.Tag.Look) = _
  rw [h, look_eval]
  change (assocJoin [] [] (KEY.QFields ℓ)).hom ≫ QCode.finishH [] (KEY.QFields ℓ) (KEY.Fields ℓ)
    [RegTy.of (Bool × Bool × Bool × Bool)] (lookOut ℓ κv).1 (lookOut ℓ κv).2 = _
  rw [finishH_eq, reassoc_of% writeAll_assocJoin_inv, assocJoin_nil_left_hom, Iso.hom_inv_id_assoc,
    ← whisker_exchange, leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]
  rfl

/-- **KEY's look, beside the copies, is a known step.** -/
theorem look_stepP (RC : Resource (Pc n m k ℓ t)) (κv : Vals (KEY.Fields ℓ)) :
    ((writeAll [] [] [] PUnit.unit ≫ (Iso.refl ((SIc n m k ℓ t).In (Sum.inl KEY.E.Tag.Look))).inv) ▷ RC.State) ≫
      ((SIc n m k ℓ t).In (Sum.inl KEY.E.Tag.Look) ◁ ((ρ_ RC.State).inv ≫ (RC.State ◁ wK ℓ κv))) ≫
        (Resource.par (RK ℓ) RC).step (Sum.inl KEY.E.Tag.Look) =
      (λ_ RC.State).hom ≫ ((ρ_ RC.State).inv ≫ (RC.State ◁ wK ℓ (lookOut ℓ κv).2)) ≫ (λ_ _).inv ≫
        ((writeAll [] [] [RegTy.of (Bool × Bool × Bool × Bool)] (lookOut ℓ κv).1 ≫
          (Iso.refl ((SIc n m k ℓ t).Out (Sum.inl KEY.E.Tag.Look))).inv) ▷ _) := by
  have h2 := known_beside RC.State (RK ℓ).State _ (wK ℓ κv) (wK ℓ (lookOut ℓ κv).2) ((RK ℓ).step .Look) _
    (look_stepK ℓ κv)
  generalize lookOut ℓ κv = r at h2 ⊢
  simp only [Resource.par, writeAll_nil, Iso.refl_inv, Category.comp_id, id_whiskerRight, Category.id_comp]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp] at h2 ⊢
  exact h2

/-! ### The eager run: the catch-up after each step (gate P1, `ba.Deliver`) -/

/-- The simulator's delivery at `ba.Deliver`, once caught up. -/
noncomputable def actBD (v' : Vals (post_secure.sim.Fields n m k ℓ t)) :
    QCode (SIc n m k ℓ t) ([] ++ᶜ post_secure.sim.QFields) ([] ++ᶜ post_secure.sim.QFields)
      (Vals ([] : List (RegTy QSys)) × Vals (post_secure.sim.Fields n m k ℓ t)) :=
  match v' with
  | (x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged, toAlice, toBob, ()) =>
    QCode.askQ [] [] [] (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl AUTHR.E.Tag.Deliver))))) [] []
      PUnit.unit (Iso.refl _) (Iso.refl _) fun _ =>
      if measured = true then
        QCode.done ((), x, θ, π, pa, au, θ', y, aliceSent, measured, true, answered, abDone, judged, toAlice,
          toBob, ())
      else QCode.done ((), x, θ, π, pa, au, θ', y, aliceSent, measured, baDone, answered, abDone, judged,
        toAlice, toBob, ())

/-- **The simulator at `ba.Deliver` is its catch-up, then its delivery.** -/
theorem sim_baDeliver_bind (q : Vals []) (v : Vals (post_secure.sim.Fields n m k ℓ t)) :
    post_secure.sim.handle__part__part__part_ba_E_Deliver n m k ℓ t q v =
      (lookCatch n m k ℓ t v).bind (actBD n m k ℓ t) := by
  rw [sim_baDeliver]
  simp only [lookCatch, QCode.bind]
  congr 1
  funext a
  obtain ⟨⟨sA, gA, sB, gB⟩, ⟨⟩⟩ := a
  exact (catchK_bind n m k ℓ t sA gA sB gB v _).trans rfl

/-- The simulator without its catch-up where the eager run has already caught up. -/
noncomputable def simE : HConv (SIq n m k ℓ t) (IE n m k ℓ t) where
  Ts := (simY n m k ℓ t).Ts
  qf := (simY n m k ℓ t).qf
  init := (simY n m k ℓ t).init
  handle j := match j with
    | .inr (.inr (.inl .Deliver)) => fun _ v => (actBD n m k ℓ t v).rename (σSI n m k ℓ t)
    | j => (simY n m k ℓ t).handle j

/-- The fused ideal system, the simulator without its catch-up. -/
noncomputable abbrev Fs' : WRes ((KEY.H ℓ).sum (IE n m k ℓ t)) :=
  WRes.ofCode (Fs n m k ℓ t).Ts (Fs n m k ℓ t).qf (Fs n m k ℓ t).init
    (besideRPC (Xs n m k ℓ t) (pcXs n m k ℓ t) (simE n m k ℓ t))

/-- **The catch-up, fused**: the simulator's look and catch-up, its questions answered by KEY and the copies. -/
noncomputable def ccF (u : Vals (Fs n m k ℓ t).Ts) :
    QCode (Interface.empty (C := QSys)) ([] ++ᶜ (Fs n m k ℓ t).qf) ([] ++ᶜ (Fs n m k ℓ t).qf)
      (Vals (Fs n m k ℓ t).Ts) :=
  (((lookCatch n m k ℓ t (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).1).rename (σSI n m k ℓ t)).interpW
    (Xs n m k ℓ t).right.Ts (Xs n m k ℓ t).right.qf (pcXs n m k ℓ t).right
    (Vals.split (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts u).2).bind fun r =>
      .done (Vals.append (simY n m k ℓ t).Ts (Xs n m k ℓ t).Ts r.1 r.2)

/-- The catch-up from the fields written. -/
noncomputable def kC (u : Vals (Fs n m k ℓ t).Ts) :
    ctx ([] ++ᶜ (Fs n m k ℓ t).qf) ⟶ ctx ([] ++ᶜ (regs (Fs n m k ℓ t).Ts ++ᶜ (Fs n m k ℓ t).qf)) :=
  ((ccF n m k ℓ t u).toProg fun u' => .ret (writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts u')).eval

/-- **The catch-up map.** -/
noncomputable abbrev Cm : (Fs n m k ℓ t).res.State ⟶ (Fs n m k ℓ t).res.State :=
  readE (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts (kC n m k ℓ t)

/-- `ba.Deliver`, on the fused ideal system. -/
abbrev eBD : ((KEY.H ℓ).sum (IE n m k ℓ t)).Port := Sum.inr (Sum.inr (Sum.inr (Sum.inl AUTHR.E.Tag.Deliver)))

private theorem comp_eval_congr {X : QSys} {Γ Δ : List QSys} {α : Type} {B : QSys} (m m' : X ⟶ ctx Γ) (hm : m = m')
    (c : QCode (Interface.empty (C := QSys)) Γ Δ α) {f f' : α → (ctx Δ ⟶ B)} (h : ∀ a, f a = f' a) :
    m ≫ (c.toProg fun a => .ret (f a)).eval = m' ≫ (c.toProg fun a => .ret (f' a)).eval := by
  rw [hm, eval_toProg_congr c h]

/-- **Gate P1: at `ba.Deliver`, the step is the catch-up, then the step without it**, from the fields written. -/
theorem bd_written (u : Vals (Fs n m k ℓ t).Ts) :
    (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (eBD n m k ℓ t) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts u) ≫
        (Fs n m k ℓ t).res.step (eBD n m k ℓ t) =
      (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (eBD n m k ℓ t) ◁ kC n m k ℓ t u) ≫
        (Fs' n m k ℓ t).res.step (eBD n m k ℓ t) := by
  have h1 : (Fs n m k ℓ t).StepIs (besideRPC (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  have h2 : (Fs' n m k ℓ t).StepIs (besideRPC (Xs n m k ℓ t) (pcXs n m k ℓ t) (simE n m k ℓ t)) :=
    WRes.ofCode_stepIs _ _ _ _
  have hIn : ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (eBD n m k ℓ t) = 𝟙_ QSys := rfl
  rw [h1 (eBD n m k ℓ t) u]
  have hw : ((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (eBD n m k ℓ t) ◁ kC n m k ℓ t u =
      (λ_ _).hom ≫ kC n m k ℓ t u ≫ (λ_ _).inv := id_whiskerLeft _
  have hs : ∀ u', writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts u' ≫ (λ_ (Fs n m k ℓ t).res.State).inv ≫
      (Fs' n m k ℓ t).res.step (eBD n m k ℓ t) = (λ_ (ctx (Fs n m k ℓ t).qf)).inv ≫
      (((KEY.H ℓ).sum (IE n m k ℓ t)).iface.In (eBD n m k ℓ t) ◁ writeAll [] (Fs n m k ℓ t).qf (Fs n m k ℓ t).Ts u') ≫
        (Fs' n m k ℓ t).res.step (eBD n m k ℓ t) := fun u' => leftUnitor_inv_naturality_assoc _ _
  rw [hw, Category.assoc, Category.assoc, kC, eval_toProg_comp]
  rw [eval_toProg_congr (ccF n m k ℓ t u) (fun u' => by rw [AC.Prog.eval_ret, hs, h2 (eBD n m k ℓ t) u'])]
  have hY : ∀ q v, (simY n m k ℓ t).handle (.inr (.inr (.inl .Deliver))) q v =
      ((lookCatch n m k ℓ t v).rename (σSI n m k ℓ t)).bind fun v' => (actBD n m k ℓ t v').rename (σSI n m k ℓ t) :=
    fun q v => (congrArg (QCode.rename (σSI n m k ℓ t)) (sim_baDeliver_bind n m k ℓ t q v)).trans
      (QCode.rename_bind _ _ _)
  have hE : ∀ q v, (simE n m k ℓ t).handle (.inr (.inr (.inl .Deliver))) q v =
      (actBD n m k ℓ t v).rename (σSI n m k ℓ t) := fun _ _ => rfl
  have hpc : besideRPC (Xs n m k ℓ t) (pcXs n m k ℓ t) (simY n m k ℓ t) (eBD n m k ℓ t) u =
      stackHandle (Xs n m k ℓ t).right (pcXs n m k ℓ t).right (simY n m k ℓ t) (.inr (.inr (.inl .Deliver))) ⟨⟩ u := rfl
  have hpc' : ∀ a, besideRPC (Xs n m k ℓ t) (pcXs n m k ℓ t) (simE n m k ℓ t) (eBD n m k ℓ t) a =
      stackHandle (Xs n m k ℓ t).right (pcXs n m k ℓ t).right (simE n m k ℓ t) (.inr (.inr (.inl .Deliver))) ⟨⟩ a :=
    fun _ => rfl
  rw [hpc, stackHandle, hY]
  dsimp only [simY]
  rw [QCode.interpW_bind]
  simp only [besideRPC, QCode.readC, stackHandle, hE, ccF, QCode.bind_assoc, QCode.reindexOut, QCode.reindex,
    QCode.toProg_bind, QCode.bind, Vals.split_append, QCode.toProg, eval_precomp]
  dsimp only [simE, simY]
  simp only [QCode.toProg_bind, QCode.toProg, besideRPC, QCode.readC, stackHandle, QCode.bind_assoc,
    QCode.reindexOut, QCode.reindex, QCode.bind, Vals.split_append, eval_precomp]
  erw [assocJoin_nil_left_hom]
  rw [eval_toProg_ret]
  simp only [eqToIso.hom, join, appendIso, Iso.symm_hom, Iso.symm_inv, Iso.inv_hom_id_assoc]
  erase_casts
  change Vals (post_secure.sim.Fields n m k ℓ t ++ (AUTHR.Fields Bool ++ AUTHR.Fields (BobMsg n) ++
    AUTH.Fields (AliceMsg n m k ℓ t) ++ QMEAS.Fields n ++ KEY.Fields ℓ)) at u
  simp only [eqToIso.hom, eqToHom_refl, Prog.precomp, Category.id_comp]
  refine comp_eval_congr _ _ rfl _ fun a => ?_
  erw [eqToIso.hom, eqToHom_refl, Category.id_comp]
  exact eval_toProg_congr _ fun b => (Category.id_comp _).symm

end ACBB84
