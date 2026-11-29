import Mathlib

namespace OMA.ResidualCompletion

/-- The bound for the least unknown component uses t equal to its reciprocal. -/
theorem binomial_bound (k : ℕ) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+t)^k ≤ 1+((2:ℚ)^k-1)*t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htwo : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (1+((2:ℚ)^k-1)*t)*(1+t) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (mul_nonneg ht (sub_nonneg.mpr ht'))]

/-- Error bookkeeping when a common initial segment covers several prime triples. -/
theorem prefix_loss (core P H u : ℚ) (hH : H ≤ 1/32768)
    (hcore : 1/2+1/4096+4*u < core) (hloss : core-4*(H+u) ≤ P) :
    (1+1/8192)/2 < P := by linarith

end OMA.ResidualCompletion
