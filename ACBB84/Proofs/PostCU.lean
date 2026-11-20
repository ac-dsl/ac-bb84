/-
# `post_secure`, S1: the catch-up's blocks commute

The catch-up's effect (`CU`) is four blocks. Each is idempotent, Alice's preparation commutes with every other, Bob's
measurement with Alice's answer, and Alice's answer with Bob's verdict; Bob's measurement and his verdict commute on the
states a run reaches (a verdict needs Alice's answer, which needs Bob's bases, which need his measurement). So catching
up on what is pending, then on one more move, is catching up on both at once (`CU_after`).
-/
import ACBB84.Proofs.PostSem

namespace ACBB84

variable {n m k ℓ t : ℕ}

theorem CRes.bind_assoc (r : CRes n m k ℓ t) (g h : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    (r.bind g).bind h = r.bind fun v c => (g v c).bind h := by
  induction r with
  | det v c => rfl
  | br θ' f ih => simp only [CRes.bind, ih]

@[simp] theorem CRes.det_bind (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (g : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    (CRes.det v c).bind g = g v c := rfl

theorem CRes.bind_det (r : CRes n m k ℓ t) : r.bind CRes.det = r := by
  induction r with
  | det v c => rfl
  | br θ' f ih => simp only [CRes.bind, ih]

/-- What the four blocks look at and change, spelled out. -/
macro "blocks" : tactic => `(tactic| (
  simp only [semA, semB, semGA, semGB, CRes.bind, CRes.det_bind, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Bool.and_self,
    prepQ, sendV] <;> try rfl))

theorem semA_false (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : semA n m k ℓ t false v c = .det v c := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v; rfl

theorem semB_false (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : semB n m k ℓ t false v c = .det v c := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c; rfl

theorem semGA_false (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : semGA n m k ℓ t false v c = .det v c := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v; rfl

theorem semGB_false (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : semGB n m k ℓ t false v c = .det v c := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v; rfl

/-- Alice's preparation and Bob's measurement commute. -/
theorem cA_B (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    ((semA n m k ℓ t f v c).bind fun v c => (semB n m k ℓ t g v c).bind K) =
      ((semB n m k ℓ t g v c).bind fun v c => (semA n m k ℓ t f v c).bind K) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases f <;> cases g <;> cases aS <;> cases ms <;> cases rd <;> cases mq <;> blocks

/-- Alice's preparation and her answer commute. -/
theorem cA_GA (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    ((semA n m k ℓ t f v c).bind fun v c => (semGA n m k ℓ t g v c).bind K) =
      ((semGA n m k ℓ t g v c).bind fun v c => (semA n m k ℓ t f v c).bind K) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases f <;> cases g <;> cases aS <;> cases bD <;> cases an <;> blocks

/-- Alice's preparation and Bob's verdict commute. -/
theorem cA_GB (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    ((semA n m k ℓ t f v c).bind fun v c => (semGB n m k ℓ t g v c).bind K) =
      ((semGB n m k ℓ t g v c).bind fun v c => (semA n m k ℓ t f v c).bind K) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases f <;> cases g <;> cases aS <;> cases aD <;> cases jd <;> blocks

/-- Bob's measurement and Alice's answer commute. -/
theorem cB_GA (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    ((semB n m k ℓ t f v c).bind fun v c => (semGA n m k ℓ t g v c).bind K) =
      ((semGA n m k ℓ t g v c).bind fun v c => (semB n m k ℓ t f v c).bind K) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases f <;> cases g <;> cases ms <;> cases rd <;> cases mq <;> cases bD <;> cases an <;> blocks

/-- Alice's answer and Bob's verdict commute. -/
theorem cGA_GB (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    ((semGA n m k ℓ t f v c).bind fun v c => (semGB n m k ℓ t g v c).bind K) =
      ((semGB n m k ℓ t g v c).bind fun v c => (semGA n m k ℓ t f v c).bind K) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases f <;> cases g <;> cases bD <;> cases an <;> cases aD <;> cases jd <;> blocks

/-- Bob's measurement and his verdict commute once his verdict needs his measurement. -/
theorem cB_GB (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) (h : v.2.2.2.2.2.2.2.2.2.2.2.1 = true → v.2.2.2.2.2.2.2.2.1 = true) :
    ((semB n m k ℓ t f v c).bind fun v c => (semGB n m k ℓ t g v c).bind K) =
      ((semGB n m k ℓ t g v c).bind fun v c => (semB n m k ℓ t f v c).bind K) := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  simp only at h; cases f <;> cases g <;> cases ms <;> cases rd <;> cases mq <;> cases aD <;> cases jd <;> simp_all <;> blocks

/-- The block, twice, is once. -/
theorem idemA (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    (semA n m k ℓ t true v c).bind (fun v c => (semA n m k ℓ t true v c).bind K) =
      (semA n m k ℓ t true v c).bind K := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases aS <;> blocks

/-- The block, twice, is once. -/
theorem idemGA (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    (semGA n m k ℓ t true v c).bind (fun v c => (semGA n m k ℓ t true v c).bind K) =
      (semGA n m k ℓ t true v c).bind K := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases bD <;> cases an <;> blocks

/-- The block, twice, is once. -/
theorem idemGB (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    (semGB n m k ℓ t true v c).bind (fun v c => (semGB n m k ℓ t true v c).bind K) =
      (semGB n m k ℓ t true v c).bind K := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases aD <;> cases jd <;> blocks

/-- The block, twice, is once. -/
theorem idemB (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (K : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t) :
    (semB n m k ℓ t true v c).bind (fun v c => (semB n m k ℓ t true v c).bind K) =
      (semB n m k ℓ t true v c).bind K := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  cases ms <;> cases rd <;> cases mq <;> blocks

theorem cA_B' (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semB n m k ℓ t g v c).bind fun v c => semA n m k ℓ t f v c) =
      (semA n m k ℓ t f v c).bind fun v c => semB n m k ℓ t g v c := by
  simpa only [CRes.bind_det] using (cA_B f g v c CRes.det).symm

theorem cA_GA' (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semGA n m k ℓ t g v c).bind fun v c => semA n m k ℓ t f v c) =
      (semA n m k ℓ t f v c).bind fun v c => semGA n m k ℓ t g v c := by
  simpa only [CRes.bind_det] using (cA_GA f g v c CRes.det).symm

theorem cA_GB' (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semGB n m k ℓ t g v c).bind fun v c => semA n m k ℓ t f v c) =
      (semA n m k ℓ t f v c).bind fun v c => semGB n m k ℓ t g v c := by
  simpa only [CRes.bind_det] using (cA_GB f g v c CRes.det).symm

theorem cGA_GB' (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semGB n m k ℓ t g v c).bind fun v c => semGA n m k ℓ t f v c) =
      (semGA n m k ℓ t f v c).bind fun v c => semGB n m k ℓ t g v c := by
  simpa only [CRes.bind_det] using (cGA_GB f g v c CRes.det).symm

theorem cB_GA' (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semGA n m k ℓ t g v c).bind fun v c => semB n m k ℓ t f v c) =
      (semB n m k ℓ t f v c).bind fun v c => semGA n m k ℓ t g v c := by
  simpa only [CRes.bind_det] using (cB_GA f g v c CRes.det).symm

theorem idemA' (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semA n m k ℓ t true v c).bind fun v c => semA n m k ℓ t true v c) = semA n m k ℓ t true v c := by
  simpa only [CRes.bind_det] using idemA v c CRes.det

theorem idemB' (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semB n m k ℓ t true v c).bind fun v c => semB n m k ℓ t true v c) = semB n m k ℓ t true v c := by
  simpa only [CRes.bind_det] using idemB v c CRes.det

theorem idemGA' (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semGA n m k ℓ t true v c).bind fun v c => semGA n m k ℓ t true v c) = semGA n m k ℓ t true v c := by
  simpa only [CRes.bind_det] using idemGA v c CRes.det

theorem idemGB' (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    ((semGB n m k ℓ t true v c).bind fun v c => semGB n m k ℓ t true v c) = semGB n m k ℓ t true v c := by
  simpa only [CRes.bind_det] using idemGB v c CRes.det

theorem CU_none (v : SF n m k ℓ t) (c : Cop n m k ℓ t) : CU n m k ℓ t false false false false v c = .det v c := by
  simp only [CU, semA_false, semB_false, semGA_false, semGB_false, CRes.det_bind]

/-- The simplification that unfolds a catch-up into its blocks. -/
macro "cu_unfold" : tactic => `(tactic| (unfold CU; simp only [semA_false, semB_false, semGA_false, semGB_false,
  CRes.det_bind, CRes.bind_assoc, CRes.bind_det]))

/-- **Alice started**: catching up on it with the rest is catching up on the rest, then on it. -/
theorem CU_sA (sA gA sB gB : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    CU n m k ℓ t true gA sB gB v c = (CU n m k ℓ t sA gA sB gB v c).bind (CU n m k ℓ t true false false false) := by
  cu_unfold
  simp only [cA_GB', ← cA_GB, ← cA_GA, ← cA_B]
  cases sA
  · simp only [semA_false, CRes.det_bind]
  · simp only [idemA, idemA']

/-- **Alice asked for the key.** -/
theorem CU_gA (sA gA sB gB : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    CU n m k ℓ t sA true sB gB v c = (CU n m k ℓ t sA gA sB gB v c).bind (CU n m k ℓ t false true false false) := by
  cu_unfold
  simp only [cGA_GB', ← cGA_GB]
  cases gA
  · simp only [semGA_false, CRes.det_bind]
  · simp only [idemGA, idemGA']

/-- **Bob asked for the key.** -/
theorem CU_gB (sA gA sB gB : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) :
    CU n m k ℓ t sA gA sB true v c = (CU n m k ℓ t sA gA sB gB v c).bind (CU n m k ℓ t false false false true) := by
  cu_unfold
  cases gB
  · simp only [semGB_false, CRes.det_bind]
  · simp only [idemGB, idemGB']

/-- Bob's verdict needs his measurement: Alice's answer came (`abDone`) only once he measured. -/
abbrev VerdictAfterMeas (v : SF n m k ℓ t) : Prop := v.2.2.2.2.2.2.2.2.2.2.2.1 = true → v.2.2.2.2.2.2.2.2.1 = true

theorem cB_GB' (f g : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (h : VerdictAfterMeas v) :
    ((semGB n m k ℓ t g v c).bind fun v c => semB n m k ℓ t f v c) =
      (semB n m k ℓ t f v c).bind fun v c => semGB n m k ℓ t g v c := by
  simpa only [CRes.bind_det] using (cB_GB f g v c CRes.det h).symm

/-- The block keeps that the verdict needs the measurement. -/
theorem congrA (f : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (h : VerdictAfterMeas v)
    {K K' : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t} (hK : ∀ v c, VerdictAfterMeas v → K v c = K' v c) :
    (semA n m k ℓ t f v c).bind K = (semA n m k ℓ t f v c).bind K' := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  try simp only at h
  cases f <;> cases aS <;> (try simp only [semA, CRes.bind, CRes.det_bind, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]) <;>
    first | rfl | (apply hK; simpa using h) | (congr 1; funext y; exact hK _ _ fun _ => rfl)

/-- The block keeps that the verdict needs the measurement. -/
theorem congrB (f : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (h : VerdictAfterMeas v)
    {K K' : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t} (hK : ∀ v c, VerdictAfterMeas v → K v c = K' v c) :
    (semB n m k ℓ t f v c).bind K = (semB n m k ℓ t f v c).bind K' := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  try simp only at h
  cases f <;> cases ms <;> cases rd <;> cases mq <;> (try simp only [semB, CRes.bind, CRes.det_bind, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]) <;>
    first | rfl | (apply hK; simpa using h) | (congr 1; funext y; exact hK _ _ fun _ => rfl)

/-- The block keeps that the verdict needs the measurement. -/
theorem congrGA (f : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (h : VerdictAfterMeas v)
    {K K' : SF n m k ℓ t → Cop n m k ℓ t → CRes n m k ℓ t} (hK : ∀ v c, VerdictAfterMeas v → K v c = K' v c) :
    (semGA n m k ℓ t f v c).bind K = (semGA n m k ℓ t f v c).bind K' := by
  obtain ⟨x, θ, π, pa, au, θ', y, aS, ms, bD, an, aD, jd, tA, tB, ⟨⟩⟩ := v
  obtain ⟨vv, vb, va, pr, tk, rd, mq, ⟨⟩⟩ := c
  try simp only at h
  cases f <;> cases bD <;> cases an <;> (try simp only [semGA, CRes.bind, CRes.det_bind, Bool.and_true, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]) <;>
    first | rfl | (apply hK; simpa using h) | (congr 1; funext y; exact hK _ _ fun _ => rfl)

/-- **Bob started**: catching up on it with the rest is catching up on the rest, then on it, once his verdict
needs his measurement. -/
theorem CU_sB (sA gA sB gB : Bool) (v : SF n m k ℓ t) (c : Cop n m k ℓ t) (h : VerdictAfterMeas v) :
    CU n m k ℓ t sA gA true gB v c = (CU n m k ℓ t sA gA sB gB v c).bind (CU n m k ℓ t false false true false) := by
  cu_unfold
  rw [congrA sA v c h fun v₁ c₁ h₁ => congrB sB v₁ c₁ h₁ fun v₂ c₂ h₂ => congrGA gA v₂ c₂ h₂ fun v₃ c₃ h₃ =>
    cB_GB' true gB v₃ c₃ h₃]
  simp only [← cB_GA]
  cases sB
  · simp only [semB_false, CRes.det_bind]
  · simp only [idemB]

end ACBB84
