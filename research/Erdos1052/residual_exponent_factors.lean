import Mathlib

namespace OMA.ResidualExponentFactors

/-- Multiplying each reciprocal in a tail by the square root of its cutoff
is dominated termwise by the reciprocal square roots. -/
theorem tail_estimate (S : Finset ℕ) (T : ℕ) (hT : 0 < T)
    (hl : ∀ d ∈ S, T ≤ d) :
    Real.sqrt T * (∑ d ∈ S, (1:ℝ)/d) ≤ ∑ d ∈ S, (1:ℝ)/Real.sqrt d := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have h : 0 < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le hT (hl d hd)
  have hs := Real.sqrt_pos.2 h
  have hm : Real.sqrt (T:ℝ) ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hl d hd)
  calc
    _ ≤ Real.sqrt d * (1/(d:ℝ)) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 1/Real.sqrt d := by
      field_simp
      nlinarith [Real.sq_sqrt h.le]

/-- A forced order that does not already divide c contributes a prime to b. -/
theorem new_exponent_prime (order c b : ℕ) (h : order ∣ c*b) (hmiss : ¬order ∣ c) :
    ∃ p, Nat.Prime p ∧ p ∣ order ∧ p ∣ b := by
  apply Nat.Prime.not_coprime_iff_dvd.mp
  intro hcop
  exact hmiss (hcop.dvd_of_dvd_mul_left (mul_comm c b ▸ h))

theorem denominator_step (K j : ℕ) :
    16*(4^(K+1))^2*(2^((2*K+4)*(3^j-1)))^3 =
      (2:ℕ)^((2*K+4)*(3^(j+1)-1)) := by
  have hthree : 1 ≤ 3^j := Nat.one_le_pow _ _ (by decide)
  have h4 : (4:ℕ) = 2^2 := by decide
  change 2^4*(4^(K+1))^2*(2^((2*K+4)*(3^j-1)))^3 = _
  rw [h4]
  simp only [← pow_mul, ← pow_add]
  congr 1
  rw [pow_succ 3 j]
  have hr : 3^j*3-1 = (3^j-1)*3+2 := by omega
  rw [hr]
  ring

/-- The alternating cyclotomic sum gives the layer without division, including
after reduction modulo a prime dividing the denominator. -/
theorem odd_layer {R : Type*} [CommRing R] (x : R) {l : ℕ} (hl : Odd l) :
    (∑ i ∈ Finset.range l, (-x)^i) * (x+1) = x^l+1 := by
  simpa [hl.neg_pow, add_comm] using geom_sum_mul_neg (-x) l

theorem layer_at_minus_one {R : Type*} [CommRing R] {x : R} (hx : x = -1) (l : ℕ) :
    (∑ i ∈ Finset.range l, (-x)^i) = (l : R) := by
  simp [hx]

/-- Extending an exponent by an odd multiplier raises a seed valuation
by exactly its valuation in that multiplier. -/
theorem layer_valuation {p d t : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hseed : p ∣ 2^d+1) (ht : Odd t) :
    padicValNat p (2^(d*t)+1) = padicValNat p (2^d+1) + padicValNat p t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnot : ¬ p ∣ 2^d := by
    intro h
    have hone : p ∣ 1 := by simpa using Nat.dvd_sub hseed h
    exact hp.not_dvd_one hone
  simpa [pow_mul] using padicValNat.pow_add_pow (x:=2^d) (y:=1) hodd hseed hnot ht

/-- A forced layer row must introduce a prime in the exponent or the quotient
if the unlifted successor has a prime outside the reserved support. -/
theorem layer_witness {p d t Q r : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hseed : p ∣ 2^d+1) (ht : Odd t)
    (hw : r ∣ p^(padicValNat p (2^d+1))+1)
    (hrow : r ∣ p^(padicValNat p (2^(d*t)+1) + padicValNat p Q)+1 → r ∣ Q) :
    p ∣ t ∨ p ∣ Q ∨ r ∣ Q := by
  by_cases hpt : p ∣ t
  · exact Or.inl hpt
  by_cases hpq : p ∣ Q
  · exact Or.inr (Or.inl hpq)
  right; right
  apply hrow
  simpa [layer_valuation hp hodd hseed ht, padicValNat.eq_zero_of_not_dvd hpt,
    padicValNat.eq_zero_of_not_dvd hpq] using hw

end OMA.ResidualExponentFactors
