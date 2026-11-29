import Mathlib

namespace OMA.TwoMovingResidual

/-- A single recipient of the alternating quotient has a power congruent to
one at the source prime, even when the base plus one also occurs in the row. -/
theorem recipient_pow_eq_one {q r b e : ℕ} (he : 0 < e)
    (h : (q+1)*r^b = q^e+1) : (r : ZMod q)^b = 1 := by
  have h' := congrArg (fun n : ℕ => (n : ZMod q)) h
  push_cast at h'
  simpa [ZMod.natCast_self, zero_pow he.ne'] using h'

/-- The coefficient of the moving prime in the real logarithmic form is
strictly negative. Both row budgets are upper bounds on actual valuations. -/
theorem strict_deficit {q r b c e f : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (he : 0 < e) (hf : 0 < f) (hb : b ≤ f) (hc : c ≤ e)
    (h : (q+1)*r^b = q^e+1) (hd : q^c ∣ r^f+1) : b*c < f*e := by
  rcases lt_or_eq_of_le hb with hb | rfl
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left b hc) (Nat.mul_lt_mul_of_pos_right hb he)
  apply Nat.mul_lt_mul_of_pos_left _ hf
  apply lt_of_le_of_ne hc
  rintro rfl
  have hpos : 2 ≤ r^b := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    rw [pow_succ]
    simpa using (Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega : 0 < r)) hr)
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  nlinarith only [h, hpos, hle, Nat.mul_le_mul_right (r^b) hq]

end OMA.TwoMovingResidual
