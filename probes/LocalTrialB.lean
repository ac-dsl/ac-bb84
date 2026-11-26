import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace ACBB84.Trial

open Real

noncomputable def εpe (m k : ℕ) (ν : ℝ) : ℝ :=
  2 * exp (-((m : ℝ) * (k : ℝ)^2 * ν^2) / (((m : ℝ) + k) * ((k : ℝ) + 1)))

noncomputable def εpa (m ℓ t : ℕ) (ν : ℝ) : ℝ :=
  (1/2) * √((2:ℝ)^ℓ * (2:ℝ)^t * exp (-((m : ℝ) * (log 2 - binEntropy ν))))

theorem εpe_pos (m k : ℕ) (ν : ℝ) : 0 < εpe m k ν := by
  unfold εpe
  positivity

theorem εpe_le_two (m k : ℕ) (ν : ℝ) : εpe m k ν ≤ 2 := by
  unfold εpe
  have hnum : (0 : ℝ) ≤ (m : ℝ) * (k : ℝ)^2 * ν^2 := by positivity
  have hden : (0 : ℝ) ≤ ((m : ℝ) + k) * ((k : ℝ) + 1) := by positivity
  have hexp : -((m : ℝ) * (k : ℝ)^2 * ν^2) / (((m : ℝ) + k) * ((k : ℝ) + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden
  have he : exp (-((m : ℝ) * (k : ℝ)^2 * ν^2) / (((m : ℝ) + k) * ((k : ℝ) + 1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp
  calc 2 * exp (-((m : ℝ) * (k : ℝ)^2 * ν^2) / (((m : ℝ) + k) * ((k : ℝ) + 1)))
      ≤ 2 * 1 := mul_le_mul_of_nonneg_left he zero_le_two
    _ = 2 := mul_one 2

theorem εpa_nonneg (m ℓ t : ℕ) (ν : ℝ) : 0 ≤ εpa m ℓ t ν := by
  unfold εpa
  positivity

/-- larger ν gives a smaller sampling error -/
theorem εpe_antitone (m k : ℕ) {ν₁ ν₂ : ℝ} (h0 : 0 ≤ ν₁) (h : ν₁ ≤ ν₂) : εpe m k ν₂ ≤ εpe m k ν₁ := by
  unfold εpe
  have hpow : ν₁^2 ≤ ν₂^2 := pow_le_pow_left₀ h0 h 2
  have hC : (0 : ℝ) ≤ (m : ℝ) * (k : ℝ)^2 := by positivity
  have hprod : (m : ℝ) * (k : ℝ)^2 * ν₁^2 ≤ (m : ℝ) * (k : ℝ)^2 * ν₂^2 :=
    mul_le_mul_of_nonneg_left hpow hC
  have hden : (0 : ℝ) ≤ ((m : ℝ) + k) * ((k : ℝ) + 1) := by positivity
  have hexp : -((m : ℝ) * (k : ℝ)^2 * ν₂^2) / (((m : ℝ) + k) * ((k : ℝ) + 1)) ≤
      -((m : ℝ) * (k : ℝ)^2 * ν₁^2) / (((m : ℝ) + k) * ((k : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (neg_le_neg hprod) hden
  have he : exp (-((m : ℝ) * (k : ℝ)^2 * ν₂^2) / (((m : ℝ) + k) * ((k : ℝ) + 1))) ≤
      exp (-((m : ℝ) * (k : ℝ)^2 * ν₁^2) / (((m : ℝ) + k) * ((k : ℝ) + 1))) :=
    Real.exp_le_exp.mpr hexp
  exact mul_le_mul_of_nonneg_left he zero_le_two

end ACBB84.Trial
