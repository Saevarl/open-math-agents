import Mathlib

namespace OMA.ResidualRowMatrix

open Matrix

/-- Applying the cofactor weights leaves just the logarithm at the selected
prime. Here A is the vector of logarithms of the fixed factors in each row. -/
theorem eliminate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x A loss : ι → ℝ) (root : ι)
    (h : M *ᵥ x = A-loss) :
    (M.adjugate *ᵥ A) root - M.det * x root = (M.adjugate *ᵥ loss) root := by
  have hh := congrArg (fun y : ι → ℝ => (M.adjugate *ᵥ y) root) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul, mulVec_sub, Pi.sub_apply] at hh
  linarith

/-- The loss in a positive weighted sum is bounded by the total unweighted
loss times the largest allowed integer weight. -/
theorem weighted_loss {ι : Type*} (T : Finset ι) (w : ι → ℕ) (loss : ι → ℝ)
    (cap : ℕ) (hw : ∀ i ∈ T, w i ≤ cap) (hp : ∀ i ∈ T, 0 ≤ loss i) :
    ∑ i ∈ T, (w i : ℝ)*loss i ≤ cap * ∑ i ∈ T, loss i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw i hi) (hp i hi)

end OMA.ResidualRowMatrix
