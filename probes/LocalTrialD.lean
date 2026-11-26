import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real Finset

namespace ACBB84.Trial

/-- The number of `m`-bit strings with at most `mν` ones is at most `e^{m h(ν)}` (h in nats), for `ν ≤ 1/2`. -/
theorem sum_choose_le_exp_binEntropy (m : ℕ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) :
    (∑ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν), (m.choose j : ℝ)) ≤ exp (m * binEntropy ν) := by
  have hq_pos : 0 < 1 - ν := by linarith
  have hνq : ν ≤ 1 - ν := by linarith
  have hlog : log ν ≤ log (1 - ν) := Real.log_le_log h0 hνq

  -- For `j` in the filter, `ν^j (1-ν)^(m-j) ≥ exp (m * (ν log ν + (1-ν) log (1-ν)))`.
  have hkey : ∀ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν),
      (m.choose j : ℝ) * exp (m * (ν * log ν + (1 - ν) * log (1 - ν)))
        ≤ (m.choose j : ℝ) * (ν ^ j * (1 - ν) ^ (m - j)) := by
    intro j hj
    have hjmem := Finset.mem_filter.mp hj
    have hjν := hjmem.2
    have hjle : j ≤ m := by
      have hlt := Finset.mem_range.mp hjmem.1
      omega
    have hexp_eq : (ν : ℝ) ^ j * (1 - ν) ^ (m - j)
        = exp ((j : ℝ) * log ν + ((m : ℝ) - j) * log (1 - ν)) := by
      have h1 : (ν : ℝ) ^ j = exp ((j : ℝ) * log ν) := by
        rw [← Real.rpow_natCast ν j, Real.rpow_def_of_pos h0]
        congr 1; ring
      have h2 : (1 - ν) ^ (m - j) = exp (((m : ℝ) - (j : ℝ)) * log (1 - ν)) := by
        have hcast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjle
        rw [← Real.rpow_natCast (1 - ν) (m - j), hcast, Real.rpow_def_of_pos hq_pos]
        congr 1; ring
      rw [h1, h2, ← exp_add]
    have heq : (j : ℝ) * log ν + ((m : ℝ) - j) * log (1 - ν) - (m : ℝ) * (ν * log ν + (1 - ν) * log (1 - ν))
        = ((m : ℝ) * ν - (j : ℝ)) * (log (1 - ν) - log ν) := by ring
    have hnonneg : (0 : ℝ) ≤ ((m : ℝ) * ν - (j : ℝ)) * (log (1 - ν) - log ν) := by
      apply mul_nonneg
      · linarith
      · linarith
    have hle : (m : ℝ) * (ν * log ν + (1 - ν) * log (1 - ν))
        ≤ (j : ℝ) * log ν + ((m : ℝ) - j) * log (1 - ν) := by
      linarith [heq, hnonneg]
    rw [hexp_eq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    exact hle

  -- Sum over the filter, bounded by the full `add_pow` sum.
  have hcalc : (∑ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν), (m.choose j : ℝ))
        * exp (m * (ν * log ν + (1 - ν) * log (1 - ν))) ≤ 1 := by
    calc (∑ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν), (m.choose j : ℝ))
          * exp (m * (ν * log ν + (1 - ν) * log (1 - ν)))
        = ∑ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν), (m.choose j : ℝ)
            * exp (m * (ν * log ν + (1 - ν) * log (1 - ν))) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν), (m.choose j : ℝ)
            * (ν ^ j * (1 - ν) ^ (m - j)) := Finset.sum_le_sum hkey
      _ ≤ ∑ j ∈ range (m+1), (m.choose j : ℝ) * (ν ^ j * (1 - ν) ^ (m - j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν) (range (m+1)))
            (fun j _ _ => mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (pow_nonneg h0.le _) (pow_nonneg hq_pos.le _)))
      _ = 1 := by
          have hadd := add_pow ν (1 - ν) m
          rw [add_sub_cancel, one_pow] at hadd
          have heq : ∀ j ∈ range (m+1), (m.choose j : ℝ) * (ν ^ j * (1 - ν) ^ (m - j))
              = ν ^ j * (1 - ν) ^ (m - j) * (m.choose j) := fun j _ => by ring
          calc (∑ j ∈ range (m+1), (m.choose j : ℝ) * (ν ^ j * (1 - ν) ^ (m - j)))
              = ∑ j ∈ range (m+1), ν ^ j * (1 - ν) ^ (m - j) * (m.choose j) :=
                Finset.sum_congr rfl heq
            _ = 1 := hadd.symm

  -- Divide by `exp S > 0` and identify `-S = m * binEntropy ν`.
  have hpos : 0 < exp (m * (ν * log ν + (1 - ν) * log (1 - ν))) := Real.exp_pos _
  have hfinal2 : (∑ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν), (m.choose j : ℝ))
      ≤ (exp (m * (ν * log ν + (1 - ν) * log (1 - ν))))⁻¹ := by
    have hdiv : (∑ j ∈ (range (m+1)).filter (fun (j : ℕ) => (j : ℝ) ≤ (m : ℝ) * ν), (m.choose j : ℝ))
        ≤ 1 / exp (m * (ν * log ν + (1 - ν) * log (1 - ν))) := by
      apply (le_div_iff₀ hpos).mpr
      exact hcalc
    rwa [one_div] at hdiv

  have hnegS : -(m * (ν * log ν + (1 - ν) * log (1 - ν))) = m * binEntropy ν := by
    have h : binEntropy ν = ν * log ν⁻¹ + (1 - ν) * log (1 - ν)⁻¹ := rfl
    rw [h, log_inv, log_inv]
    ring

  have h := hfinal2
  rw [← Real.exp_neg] at h
  rw [hnegS] at h
  exact h

end ACBB84.Trial
