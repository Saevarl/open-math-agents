import Mathlib

namespace OMA.ThreeResidualReturns

/-- A prime power sent back by a recipient divides a number depending only on
the other factor of the source row and the recipient's exponent. -/
theorem return_dvd {q s x e k c g : ℕ} (hk : k ≤ e)
    (h : x*s^c = q^e+1) (hret : q^k ∣ s^g+1) :
    q^k ∣ x^(2*g)-1 := by
  let m := q^k
  have hzero : (q : ZMod m)^e = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (q^e) m).2 (pow_dvd_pow q hk)
  have hneg : (s : ZMod m)^g = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (s^g+1) m).2 hret
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hs : (s : ZMod m)^(2*g) = 1 := by
    rw [mul_comm 2 g, pow_mul, hneg]
    ring
  have hx : (x : ZMod m)*s^c = 1 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod m)) h
    push_cast at hh
    simpa [hzero] using hh
  have heq := congrArg (fun z : ZMod m => z^(2*g)) hx
  have hsc : ((s : ZMod m)^c)^(2*g) = 1 := by
    rw [← pow_mul, mul_comm c (2*g), pow_mul, hs, one_pow]
  rw [mul_pow, hsc] at heq
  have res : (x : ZMod m)^(2*g) = 1 := by simpa using heq
  apply Nat.ModEq.dvd'
  apply (ZMod.natCast_eq_natCast_iff 1 (x^(2*g)) m).mp
  push_cast
  exact res.symm

/-- Strict concavity gives the sign when the first-order terms cancel. -/
theorem scaled_log_loss {y t : ℝ} (hy : 0 < y) (hy' : y < 1)
    (ht : 0 < t) (ht' : t < 1) :
    -Real.log (1-t*y) < t*(-Real.log (1-y)) := by
  have h := strictConcaveOn_log_Ioi.2
    (show (1-y:ℝ) ∈ Set.Ioi 0 by exact sub_pos.mpr hy')
    (show (1:ℝ) ∈ Set.Ioi 0 by exact (zero_lt_one : (0:ℝ)<1))
    (show 1-y ≠ 1 by linarith) ht (sub_pos.mpr ht') (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at h
  rw [show t*(1-y)+(1-t)=1-t*y by ring] at h
  linarith

end OMA.ThreeResidualReturns
