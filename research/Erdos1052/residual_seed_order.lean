import Mathlib

namespace OMA.ResidualSeedOrder

/-- A binary seed forced by an order with no odd part. Take d = 2^v₂(a). -/
theorem forced_seed {K : Type*} [Field K] (x : K) (d j : ℕ)
    (hfull : x^(d*2) = 1) (hhalf : x^d ≠ 1) :
    x^(d*(2*j+1)) = -1 := by
  have h : (x^d-1)*(x^d+1) = 0 := by
    rw [pow_mul] at hfull
    linear_combination hfull
  have hm : x^d = -1 := by
    rcases mul_eq_zero.mp h with h | h
    · exact (hhalf (sub_eq_zero.mp h)).elim
    · linear_combination h
  rw [pow_mul, hm, pow_succ, pow_mul]
  simp

/-- Any factor already supplied by the binary row needs an extra occurrence
in n to occur among the odd-row factors. -/
theorem extra_occurrence {e b r : ℕ} (h : e = b+r) (hb : 0 < b) (hr : 0 < r) :
    2 ≤ e := by omega

end OMA.ResidualSeedOrder
