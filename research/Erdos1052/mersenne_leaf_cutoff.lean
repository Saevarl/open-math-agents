import Mathlib

namespace OMA.MersenneLeafCutoff

/-- An upper bound for the total of any finite selection of every other dyadic weight. -/
theorem geometric_budget (s : Finset ℕ) :
    ∑ i ∈ s, (1/4 : ℚ)^i ≤ 4/3 := by
  have finite_sum (n : ℕ) : ∑ i ∈ Finset.range n, (1/4 : ℚ)^i =
      (4/3)*(1-(1/4 : ℚ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  let n := s.sup id + 1
  have sub : s ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1/4 : ℚ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ 4/3 := by rw [finite_sum]; nlinarith [show 0 ≤ (1/4 : ℚ)^n by positivity]

/-- Loss of the clean block for 2^b = Y and 2^(a-b) = Z, a ≥ 3b and b ≥ 2. -/
theorem block_gap {Y Z : ℚ} (hy : 4 ≤ Y) (hz : 16 ≤ Z) :
    2/(3*Y) < (1-1/Z)/(Y+1) ∧ (1-1/Z)/(Y+1) < 1/Y := by
  have small : 1/Z ≤ (1/16 : ℚ) :=
    one_div_le_one_div_of_le (by norm_num) hz
  have pos : 0 < 1/Z := by positivity
  constructor
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ Y by linarith)]
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg pos.le (show 0 ≤ Y by linarith)]

/-- From a finite odd-exponent tail and a clean-block loss, the next
Mersenne exponent cannot be skipped. The forest supplies the tail hypothesis. -/
theorem next_exponent_required {Y Z : ℚ} (hy : 4 ≤ Y) (hz : 16 ≤ Z)
    (tail : Finset ℕ) (present : Prop)
    (skip : ¬present → (1-1/Z)/(Y+1) ≤ (1/(2*Y)) * ∑ i ∈ tail, (1/4 : ℚ)^i) :
    present := by
  by_contra h
  have ub := mul_le_mul_of_nonneg_left (geometric_budget tail)
    (show 0 ≤ 1/(2*Y) by positivity)
  have eq : (1/(2*Y))*(4/3) = 2/(3*Y) := by ring
  rw [eq] at ub
  exact (not_lt_of_ge ((skip h).trans ub)) (block_gap hy hz).1

end OMA.MersenneLeafCutoff
#print axioms OMA.MersenneLeafCutoff.geometric_budget
#print axioms OMA.MersenneLeafCutoff.block_gap
#print axioms OMA.MersenneLeafCutoff.next_exponent_required
