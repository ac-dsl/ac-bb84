/-
# `post_secure`, S1: the runs with a key source

`RUN κ`: the real world, fused (`Fb`), with one more field (a key drawn at the start) and Alice's and Bob's answers
post-processed by a key source `κ` (`PortCode.withField`). With the source that changes nothing, it is the real
world again (`withField_drop`).
-/
import ACBB84.Proofs.PostRun

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]
variable {I : QIface C}

/-- **A system's code with one more field in front**, its answers post-processed by `f` from that field's value. -/
def PortCode.withField {Ts : List (RegTy C)} {qf : List C} (pc : PortCode I Ts qf) (T : RegTy C)
    (f : (i : I.Port) → T.X → Vals Ts → Vals (I.A i) → Vals (I.A i)) : PortCode I (T :: Ts) qf :=
  fun i v => (pc i v.2).bind fun r => .done (f i v.1 r.2 r.1, (v.1, r.2))

/-- **A field nobody reads can be dropped**: the system with it is simulated by the system without. -/
noncomputable def withField_drop (R : WRes I) (pc : PortCode I R.Ts R.qf) (hR : R.StepIs pc) (T : RegTy C)
    (init : 𝟙_ C ⟶ ctx (regs (T :: R.Ts) ++ᶜ R.qf))
    (hinit : init ≫ readE R.qf (T :: R.Ts) (fun v => writeAll [] R.qf R.Ts v.2) = R.init) :
    Resource.Hom (WRes.ofCode (T :: R.Ts) R.qf init (pc.withField T fun _ _ _ a => a)).res R.res :=
  hom_of_written _ (WRes.ofCode_pinStep _ _ _ _) R.res (fun v => writeAll [] R.qf R.Ts v.2) hinit fun j u => by
    rw [reassoc_of% (WRes.ofCode_stepIs _ _ _ _ j u), hR j u.2, eval_toProg_comp]
    congr 1
    simp only [PortCode.withField, QCode.toProg_bind, QCode.toProg, AC.Prog.eval_ret]
    refine eval_toProg_congr _ fun r => ?_
    rw [finishH_eq, finishH_eq, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      writeAll_readE]

/-- A field written in front, then all read: the rest read, that field's value known. -/
theorem ins_readE (qf : List C) {D : C} (T : RegTy C) (Ts : List (RegTy C)) (x : T.X)
    (k : Vals (T :: Ts) → (ctx qf ⟶ D)) :
    ins x (ctx (regs Ts ++ᶜ qf)) ≫ readE qf (T :: Ts) k = readE qf Ts fun v => k (x, v) := by
  simp only [readE, readEL]
  rw [leftUnitor_inv_naturality_assoc, ins_lookAt]

/-- Drawn fields, read and written back: unchanged. -/
theorem codeInit_readE {qf : List C} {Ts : List (RegTy C)} (c : QCode (Interface.empty (C := C)) [] [] (Vals Ts))
    (Q : Vals Ts → (𝟙_ C ⟶ ctx qf)) :
    codeInit c Q ≫ readE qf Ts (fun v => writeAll [] qf Ts v) = codeInit c Q := by
  unfold codeInit
  rw [eval_toProg_comp]
  simp only [AC.Prog.eval_ret, Category.assoc, writeAll_readE]

end ACLang

namespace ACBB84

variable (n m k ℓ t : ℕ)

/-- The key source's field. -/
noncomputable abbrev KT : RegTy QSys := RegTy.of (BB84.Bits ℓ)

/-- The real world's fused code. -/
noncomputable abbrev pcFb := besidePC (Xb n m k ℓ t) (pcXb n m k ℓ t) (bobY n m k ℓ t)

/-- The ports of the real world, fused: Bob's, Alice's, Eve's. -/
noncomputable abbrev IF := (KEY.B ℓ).sum ((KEY.A ℓ).sum (IE n m k ℓ t))

/-- **A key source**: what Alice's and Bob's answers become, from the drawn key and the fields. -/
abbrev KSrc := (i : (IF n m k ℓ t).Port) → BB84.Bits ℓ → Vals (Fb n m k ℓ t).Ts → Vals ((IF n m k ℓ t).A i) →
  Vals ((IF n m k ℓ t).A i)

/-- The real source: the answers as they are. -/
noncomputable def κReal : KSrc n m k ℓ t := fun _ _ _ a => a

/-- The ideal source: whoever gets a key gets the drawn one. -/
noncomputable def κIdeal : KSrc n m k ℓ t
  | .inl .Get => fun K _ a => (a.1.map fun _ => K, a.2)
  | .inr (.inl .Get) => fun K _ a => (a.1.map fun _ => K, a.2)
  | _ => fun _ _ a => a

/-- The key drawn, then the real world's fields. -/
noncomputable def initK : 𝟙_ QSys ⟶ ctx (regs (KT ℓ :: (Fb n m k ℓ t).Ts) ++ᶜ (Fb n m k ℓ t).qf) :=
  sample (BB84.Bits ℓ) fun K => (Fb n m k ℓ t).init ≫ ins K _

/-- **The run with key source `κ`.** -/
noncomputable abbrev RUN (κ : KSrc n m k ℓ t) : WRes (IF n m k ℓ t) :=
  WRes.ofCode (KT ℓ :: (Fb n m k ℓ t).Ts) (Fb n m k ℓ t).qf (initK n m k ℓ t)
    ((pcFb n m k ℓ t).withField (KT ℓ) κ)

theorem initK_drop : initK n m k ℓ t ≫ readE (Fb n m k ℓ t).qf (KT ℓ :: (Fb n m k ℓ t).Ts)
    (fun v => writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts v.2) = (Fb n m k ℓ t).init := by
  have h : ∀ K : BB84.Bits ℓ, ((Fb n m k ℓ t).init ≫ ins K _) ≫ readE (Fb n m k ℓ t).qf
      (KT ℓ :: (Fb n m k ℓ t).Ts) (fun v => writeAll [] (Fb n m k ℓ t).qf (Fb n m k ℓ t).Ts v.2) =
      (Fb n m k ℓ t).init := fun K => by
    rw [Category.assoc]
    refine (congrArg ((Fb n m k ℓ t).init ≫ ·)
      (ins_readE (Fb n m k ℓ t).qf (KT ℓ) (Fb n m k ℓ t).Ts K _)).trans ?_
    exact codeInit_readE _ _
  rw [initK, sample_comp]
  simp only [h, sample_const]

/-- **With the real source, the run is the real world, fused.** -/
noncomputable def runRealHom : Resource.Hom (RUN n m k ℓ t (κReal n m k ℓ t)).res (Fb n m k ℓ t).res :=
  withField_drop (Fb n m k ℓ t) (pcFb n m k ℓ t) (WRes.ofCode_stepIs _ _ _ _) (KT ℓ) (initK n m k ℓ t)
    (initK_drop n m k ℓ t)

end ACBB84
