import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Binary returns along chains of divisors of consecutive successors. -/
namespace OMA.Descent

/-- The weight records binary factors in the cofactors of the steps
from a divisor of the binary successor. -/
inductive Chain (a : ℕ) : ℕ → ℕ → Prop where
  | root {p} (hit : p ∣ 2^a+1) : Chain a p 0
  | step {p q W k j} (earlier : Chain a p W) (edge : p+1=k*q)
      (hk : 2 ≤ k) (weight : 2^j ∣ k) : Chain a q (W+j)

private theorem affine {a q W : ℕ} (chain : Chain a q W) :
    ∃ s U V : ℕ, s ∣ 2^a+1 ∧ s+V=U*q ∧ V<U ∧ 2^W ∣ U := by
  induction chain with
  | @root p hp => exact ⟨p,1,0,hp,by simp,by decide,by simp⟩
  | @step p q W k j _ edge hk weight ih =>
    obtain ⟨s,U,V,hs,he,hv,hu⟩ := ih
    refine ⟨s,U*k,V+U,hs,?_,?_,?_⟩
    · calc s+(V+U) = U*(p+1) := by rw [Nat.mul_add,← he]; omega
           _ = U*k*q := by rw [edge,mul_assoc]
    · have := Nat.mul_le_mul_left U hk
      omega
    · rw [pow_add]
      exact Nat.mul_dvd_mul hu weight

/-- If the endpoint returns at least three powers of two, its return
counts twice in the bound on the total path weight. -/
theorem return_bound {a q W w : ℕ} (chain : Chain a q W)
    (hq : 2^w ∣ q+1) (hw : 3 ≤ w) : W+2*w ≤ a+1 := by
  obtain ⟨s,U,V,⟨K,hK⟩,he,hv,hu⟩ := affine chain
  have kpos : 0 < K := by by_contra! h; simp [show K=0 by omega] at hK
  have hbig : 8 ≤ 2^w := Nat.pow_le_pow_right (n:=2) (by decide) hw
  have hq2 := Nat.le_of_dvd (by omega : 0<q+1) hq
  let D := K*(U+V)+1
  have eqn : K*U*(q+1) = 2^a+D := by
    dsimp [D]
    have scaled := congrArg (K * ·) he
    nlinarith only [scaled,hK]
  have small : D ≤ 2*(K*U) := by
    have := Nat.mul_le_mul_left K (show V+1≤U by omega)
    dsimp [D]
    nlinarith only [this,kpos]
  have divprod : 2^(W+w) ∣ K*U*(q+1) := by
    rw [pow_add,mul_assoc]
    exact (Nat.mul_dvd_mul hu hq).trans (dvd_mul_left _ _)
  let b := min a (W+w)
  have both : 2^b ∣ D := by
    have lhs := (pow_dvd_pow 2 (min_le_right a (W+w))).trans divprod
    rw [eqn] at lhs
    exact (Nat.dvd_add_iff_right (pow_dvd_pow 2 (min_le_left a (W+w)))).mpr lhs
  have lower := Nat.le_of_dvd (by dsimp [D]; omega : 0<D) both
  have ub : (2^b)*(q-1) < 2*(2^a+1) := by
    have mult := Nat.mul_le_mul_right (q-1) (lower.trans small)
    have hq' : q-1+1=q := by omega
    have hstrict := Nat.mul_lt_mul_of_pos_left hv kpos
    have scaled := congrArg (K * ·) he
    have rearr : K*U*(q-1)+K*U=K*(U*q) := by
      rw [← Nat.mul_add_one, hq', mul_assoc]
    nlinarith only [mult,hstrict,hK,scaled,rearr]
  have noCap : W+w < a := by
    by_contra! h
    have hb : b=a := min_eq_left h
    rw [hb] at ub
    have times := Nat.mul_le_mul_left (2^a) (show 4≤q-1 by omega)
    have pos := Nat.two_pow_pos a
    omega
  have hb : b=W+w := min_eq_right noCap.le
  rw [hb] at ub
  by_contra! fail
  have far : 2^(a+2) ≤ 2^(W+w)*2^w := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have four : 2^(a+2) = 4*2^a := by rw [pow_add]; ring
  have scaled := Nat.mul_le_mul_left (2^(W+w)) (show 2^w≤(q-1)+2 by omega)
  have eight := Nat.mul_le_mul_left (2^(W+w)) hbig
  have pos : 2 ≤ 2^a := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤a by omega)
  nlinarith only [far,four,scaled,eight,ub,pos]

end OMA.Descent
#print axioms OMA.Descent.return_bound
