import Mathlib

/-! Eliminate the two exterior primes in a residue ring of a binary row or a seed. -/
namespace OMA.ExteriorElimination

variable {R : Type*} [CommRing R]

theorem binary (x c p q D : R) (j k b l : ℕ)
    (hx : x + 1 = c * p^j * q^k) (hp : p = -1) (hq : q^b + 1 = D * p^l) :
    (x + 1)^b = (-1 : R)^(j*b) * c^b * ((-1 : R)^l * D - 1)^k := by
  subst p
  have h : q^b = (-1 : R)^l * D - 1 := by linear_combination hq
  rw [hx, mul_pow, mul_pow, pow_right_comm q k b, h, pow_mul]
  ac_rfl

theorem commonRecipient (x c p q : R) (j k b d : ℕ)
    (hx : x + 1 = c * p^j * q^k) (hp : p^d = -1) (hq : q^b = -1) :
    (x + 1)^(b*d) = c^(b*d) * (-1 : R)^(j*b + k*d) := by
  have h₁ : (p^j)^(b*d) = (p^d)^(j*b) := by
    simp only [← pow_mul]
    rw [Nat.mul_comm d, Nat.mul_assoc]
  have h₂ : (q^k)^(b*d) = (q^b)^(k*d) := by
    simp only [← pow_mul]
    rw [Nat.mul_left_comm]
  rw [hx, mul_pow, mul_pow, h₁, h₂, hp, hq, pow_add, mul_assoc]

theorem resultantFactor (x c p q T A z : R) (j k d u : ℕ)
    (hx : x + 1 = c * p^j * q^k) (hp : T * p^d = -T - A * z * q^u) :
    T^j * (x + 1)^d = c^d * (-T - A * z * q^u)^j * q^(k*d) := by
  rw [← hp, hx, mul_pow, mul_pow, mul_pow, pow_right_comm p j d, pow_mul]
  ring

/-- A single factor sent back to the first exterior prime. -/
theorem returnToFirst (A p : R) (d : ℕ) (hp : p^d = -1) (hA : A*p = 1) :
    A^d + 1 = 0 := by
  have h := congrArg (fun v : R => v^d) hA
  simp only [mul_pow, one_pow, hp, mul_neg_one] at h
  linear_combination -h

/-- A single factor sent back to the second exterior prime. -/
theorem returnToSecond (x c p q A : R) (d : ℕ) (hx : x+1 = c*p*q)
    (hp : p^d = -1) (hA : A*q = 1) :
    A^d * (x+1)^d + c^d = 0 := by
  have h : A*(x+1) = c*p := by rw [hx, ← mul_assoc, mul_comm A, mul_assoc, hA, mul_one]
  have h' := congrArg (fun v : R => v^d) h
  simp only [mul_pow, hp, mul_neg_one] at h'
  rw [h', neg_add_cancel]

/-- A single factor sent to the seed supplied by the second exterior prime. -/
theorem returnToOtherSeed (x c p q A D t : R) (b d : ℕ)
    (hx : x+1 = c*p*q) (hp : p^d = -1) (hq : q^b+1 = D*t) (hA : A*t = 1) :
    A^d*(x+1)^(b*d) = (-1 : R)^b * c^(b*d) * (D-A)^d := by
  have h₁ : A*q^b = D-A := by
    linear_combination A*hq + D*hA
  have h₂ : A*(x+1)^b = c^b*p^b*(D-A) := by
    rw [hx, mul_pow, mul_pow, ← h₁]
    ring
  have h := congrArg (fun v : R => v^d) h₂
  simp only [mul_pow, pow_right_comm p b d, hp] at h
  rw [pow_mul, pow_mul, h]
  ring

end OMA.ExteriorElimination
