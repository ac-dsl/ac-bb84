/-
# `post_secure`, S1: known steps of the real world, fused

Alice and Bob are converters beside the ports they pass on (`besideW`); a known step of the system beneath at a port
passed on is a known step of the fused one, the converter's fields carried (`Known.besideW_inr`).
-/
import ACBB84.Proofs.PostRunK

open ACLang ACQuantum CategoryTheory MonoidalCategory AC

universe v u

namespace ACLang

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Model C] [Classical C]

/-- **A known step at a port a converter beside passes on**, the converter's fields carried. -/
theorem Known.besideW_inr {A I J : QIface C} (X : WRes (I.sum A)) (pc : PortCode (I.sum A) X.Ts X.qf) (Y : HConv I J)
    (init : 𝟙_ C ⟶ ctx (regs (Y.Ts ++ X.Ts) ++ᶜ (Y.qf ++ᶜ X.qf)))
    (H : Resource.Hom (besideW X pc Y init).res
      ((attach (Y.conv.parL A.iface) (X.res.restrict (QIface.sumRelabel I A))).restrict (QIface.unsumRelabel J A)))
    (hh : H.h = readE _ _ fun u => 𝟙 _ ≫ (join Y.qf X.qf).inv ≫
      (writeAll [] Y.qf Y.Ts (Vals.split Y.Ts X.Ts u).1 ⊗ₘ writeAll [] X.qf X.Ts (Vals.split Y.Ts X.Ts u).2))
    (y : Vals Y.Ts) {a : A.Port} {qi : 𝟙_ C ⟶ A.iface.In a} {ao : 𝟙_ C ⟶ A.iface.Out a} {v v' : Vals X.Ts}
    (h : Known X.res (writeAll [] X.qf X.Ts v) (.inr a) qi (writeAll [] X.qf X.Ts v') ao) :
    Known (besideW X pc Y init).res (writeAll [] (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (Vals.append _ _ y v)) (.inr a) qi
      (writeAll [] (Y.qf ++ᶜ X.qf) (Y.Ts ++ X.Ts) (Vals.append _ _ y v')) ao := by
  refine Known.fused _ _ (WRes.ofCode_stepIs _ _ _ _) H _ hh (gJoin _ _ _ _) (gJoin_written _ _ _ _) ?_
  refine Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) ?_)
  dsimp only [QIface.unsumRelabel, id]
  have hX : Known (X.res.restrict (QIface.sumRelabel I A)) (writeAll [] X.qf X.Ts v) (.inr a) qi
      (writeAll [] X.qf X.Ts v') ao := Known.restrict _ _ (Known.congr _ (by known_cast) (by known_cast) h)
  have h' := Known.precomp _ (𝟙 _ ≫ (join Y.qf X.qf).inv) (show Known (attach (Y.conv.parL A.iface)
      (X.res.restrict (QIface.sumRelabel I A))) (writeAll [] Y.qf Y.Ts y ⊗ₘ writeAll [] X.qf X.Ts v) (.inr a) qi
      (writeAll [] Y.qf Y.Ts y ⊗ₘ writeAll [] X.qf X.Ts v') ao by
    unfold Known at hX ⊢
    simp only [attach, Converter.parL, run_pass, Category.assoc]
    exact known_braided _ _ hX)
  simp only [Vals.split_append, Category.assoc] at h' ⊢
  exact h'

end ACLang
