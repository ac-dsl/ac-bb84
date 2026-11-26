import ACBB84.Algorithms

namespace ACBB84

open ACQuantum.BB84 (Bits)

theorem honestAbort_nonneg (n m k : ℕ) : 0 ≤ honestAbort n m k := by
  unfold honestAbort
  positivity

theorem honestAbort_le_one (n m k : ℕ) : honestAbort n m k ≤ 1 := by
  unfold honestAbort
  apply div_le_one_of_le₀
  · have h : (Finset.univ.filter fun p : Bits n × Bits n => (agree p.1 p.2).length < m + k).card ≤
        (Finset.univ : Finset (Bits n × Bits n)).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_univ] at h
    exact_mod_cast h
  · exact Nat.cast_nonneg _

end ACBB84
