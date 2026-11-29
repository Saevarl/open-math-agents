import Mathlib

/-! Exact arithmetic used in the two-residual-base classification. -/
namespace OMA.TwoResidualBases

/-- The last two prime powers can be enumerated in increasing order. -/
theorem completion {U V x y : ℤ} (hV : 0 ≤ V) (hx : 1 ≤ x) (hxy : x ≤ y)
    (h : U*x*y = V*(x+1)*(y+1)) :
    (U-V)*x ≤ 3*V ∧ ((U-V)*x-V)*y = V*(x+1) := by
  have hsum : (U-V)*x*y = V*(x+y+1) := by linear_combination h
  have hle : (U-V)*x*y ≤ (3*V)*y := calc
    _ = V*(x+y+1) := hsum
    _ ≤ V*(3*y) := mul_le_mul_of_nonneg_left (by omega) hV
    _ = (3*V)*y := by ring
  exact ⟨le_of_mul_le_mul_right hle (by omega), by linear_combination h⟩

/-- Lower bounds on the reciprocal product in the two possible cases for q. -/
theorem uniform_gap (H T P : ℚ) (hH : H ≤ 1/1024)
    (hT : T*(1-H) ≤ (9/8)*H)
    (hP : (65/128 - H - T ≤ P) ∨ (17/32 - H - T ≤ P)) :
    129/256 < P := by
  by_cases h : 0 ≤ T
  · have hl := mul_le_mul_of_nonneg_left hH h
    rcases hP with hP | hP <;> nlinarith
  · rcases hP with hP | hP <;> linarith

end OMA.TwoResidualBases
