import Mathlib

/-! Finite-support arguments for the residual part of a unitary perfect
number. The logarithm estimate used to obtain the arithmetic input to these
lemmas is stated with its published reference in the accompanying note. -/

namespace OMA.BoundedResidualSupport

/-- If each row draws at least one unit from a set of prime valuations,
there are at most as many rows as the total available valuation. -/
theorem valuation_capacity (rows primes : Finset ℕ) (used : ℕ → ℕ → ℕ)
    (capacity : ℕ → ℕ) (row_min : ∀ x ∈ rows, 1 ≤ ∑ p ∈ primes, used x p)
    (prime_max : ∀ p ∈ primes, ∑ x ∈ rows, used x p ≤ capacity p) :
    rows.card ≤ ∑ p ∈ primes, capacity p := by
  calc
    rows.card = ∑ _x ∈ rows, 1 := by simp
    _ ≤ ∑ x ∈ rows, ∑ p ∈ primes, used x p := Finset.sum_le_sum row_min
    _ = ∑ p ∈ primes, ∑ x ∈ rows, used x p := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum prime_max

/-- An explicit bound after taking the logarithm of E ≤ (G (1+log E))^M. -/
theorem log_exponent_bound {y m g : ℝ} (hy : 0 ≤ y) (hm : 0 ≤ m)
    (h : y ≤ m * (g + Real.log (1 + y))) : y ≤ 2*m*g + 4*m^2 := by
  have hs := Real.sq_sqrt hy
  have hp := Real.sqrt_nonneg y
  have h1 : 0 < 1 + y := by positivity
  have h2 : 0 < 1 + Real.sqrt y := by positivity
  have ht : 1 + y ≤ (1 + Real.sqrt y)^2 := by nlinarith
  have hlog := Real.log_le_log h1 ht
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hu := Real.log_le_sub_one_of_pos h2
  have hl : Real.log (1 + y) ≤ 2 * Real.sqrt y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm, sq_nonneg (Real.sqrt y - 2*m)]

/-- Bounded support size and the forced appearance of another bounded prime
give a uniform bound on the value of every member of a family. -/
theorem bounded_of_forced_prime {α : Type*} (K : ℕ) (support : α → Finset ℕ)
    (value : α → ℕ) (card_cap : ∀ z, (support z).card ≤ K)
    (step : ∀ R : Finset ℕ, ∃ bound : ℕ, ∀ z, R ⊆ support z →
      value z ≤ bound ∨ ∃ p ∈ support z, p ∉ R ∧ p ≤ bound) :
    ∃ bound : ℕ, ∀ z, value z ≤ bound := by
  classical
  have aux (remaining : ℕ) : ∀ R : Finset ℕ, K ≤ R.card + remaining →
      ∃ bound : ℕ, ∀ z, R ⊆ support z → value z ≤ bound := by
    induction remaining with
    | zero =>
      intro R h
      obtain ⟨B, hB⟩ := step R
      refine ⟨B, fun z hz => ?_⟩
      rcases hB z hz with hsmall | ⟨p, hp, hnew, _⟩
      · exact hsmall
      · have hsub : insert p R ⊆ support z := Finset.insert_subset hp hz
        have ht := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnew] at ht
        have := card_cap z
        omega
    | succ r ih =>
      intro R h
      obtain ⟨B, hB⟩ := step R
      have child (p : ℕ) : ∃ bound : ℕ, ∀ z, p ∉ R → insert p R ⊆ support z →
          value z ≤ bound := by
        by_cases hp : p ∈ R
        · exact ⟨0, fun _ hnew => (hnew hp).elim⟩
        · have hc := Finset.card_insert_of_notMem hp
          obtain ⟨b, hb⟩ := ih (insert p R) (by omega)
          exact ⟨b, fun z _ => hb z⟩
      choose b hb using child
      refine ⟨max B ((Finset.range (B+1)).sup b), fun z hz => ?_⟩
      rcases hB z hz with hsmall | ⟨p, hp, hnew, hbound⟩
      · exact le_max_of_le_left hsmall
      · apply le_max_of_le_right
        exact (hb p z hnew (Finset.insert_subset hp hz)).trans
          (Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega)))
  obtain ⟨bound, hb⟩ := aux K ∅ (by simp)
  exact ⟨bound, fun z => hb z (Finset.empty_subset _)⟩

end OMA.BoundedResidualSupport

#print axioms OMA.BoundedResidualSupport.valuation_capacity
#print axioms OMA.BoundedResidualSupport.log_exponent_bound
#print axioms OMA.BoundedResidualSupport.bounded_of_forced_prime
