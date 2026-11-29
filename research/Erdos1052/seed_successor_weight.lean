import Mathlib

/-! Simultaneous binary returns along prime-successor paths. The product
of the original roots is p and the signed value after replacements is z. -/
namespace OMA.SeedSuccessorWeight

structure Estimate (m N W : ℕ) (p z : ℤ) : Prop where
  positive : 0 < p
  nonzero : z ≠ 0
  congruence : p ≡ z [ZMOD (2:ℤ)^m]
  size : (2:ℤ)^W * |z| ≤ 4^N*p

theorem empty (m : ℕ) : Estimate m 0 0 1 1 := by constructor <;> simp

theorem join {m N W N' W' : ℕ} {p z p' z' : ℤ}
    (h : Estimate m N W p z) (h' : Estimate m N' W' p' z') :
    Estimate m (N+N') (W+W') (p*p') (z*z') := by
  refine ⟨mul_pos h.positive h'.positive,mul_ne_zero h.nonzero h'.nonzero,
    h.congruence.mul h'.congruence,?_⟩
  have h₁ := h.size
  have h₂ := h'.size
  have both := mul_le_mul h₁ h₂ (by positivity) (by have := h.positive; positivity)
  rw [abs_mul,pow_add,pow_add]
  linarith only [both]

/-- Attach a vertex x with x+1=k times the product of the child primes. -/
theorem attach {m N W : ℕ} {p z k x : ℤ} (h : Estimate m N W p z)
    (hk : 2≤k) (eqn : x+1=k*p) : Estimate m (N+1) W x (k*z-1) := by
  have kp := h.positive
  have zp : 1≤|z| := by have := abs_pos.mpr h.nonzero; omega
  have kk : 0<k := by omega
  have xp : 0<x := by nlinarith only [eqn, mul_le_mul_of_nonneg_left (show 1≤p by omega) kk.le,hk]
  have zk : 2≤|k*z| := by rw [abs_mul,abs_of_pos kk]; nlinarith only [mul_le_mul_of_nonneg_left zp kk.le,hk]
  have nz : k*z-1≠0 := by
    intro hh
    have eq_one : k*z=1 := sub_eq_zero.mp hh
    simp [eq_one] at zk
  refine ⟨xp,nz,?_,?_⟩
  · convert (h.congruence.mul_left k).sub_right 1 using 1
    omega
  · have tri := abs_sub (k*z) 1
    rw [abs_mul,abs_of_pos kk,abs_one] at tri
    have orig := mul_le_mul_of_nonneg_left h.size kk.le
    have pw : 0≤(2:ℤ)^W := by positivity
    have factor : 0≤(4:ℤ)^N := by positivity
    have zh : 1≤ k*|z| := by rw [abs_mul,abs_of_pos kk] at zk; omega
    have scale := mul_le_mul_of_nonneg_left (show |k*z-1|≤2*(k*|z|) by omega) pw
    have pay := mul_le_mul_of_nonneg_left (show k*p≤2*x by omega) factor
    rw [pow_succ]
    linarith only [scale,orig,pay]

/-- A marked vertex contributes its full binary weight and is replaced
by -1. All marked weights below it still count in the original product. -/
theorem mark {m N W w : ℕ} {p z k x : ℤ} (h : Estimate m N W p z)
    (eqn : x+1=k*p) (xp : 0<x) (pay : (2:ℤ)^w≤k)
    (residue : x ≡ -1 [ZMOD (2:ℤ)^m]) : Estimate m (N+1) (W+w) x (-1) := by
  refine ⟨xp,by decide,residue,?_⟩
  have zo : 1≤|z| := by have := abs_pos.mpr h.nonzero; omega
  have pw : 0≤(2:ℤ)^W := by positivity
  have F : 0≤(4:ℤ)^N := by positivity
  have low := mul_le_mul_of_nonneg_left zo pw
  have cap : (2:ℤ)^W ≤ 4^N*p := by linarith only [low,h.size]
  have mult := mul_le_mul cap pay (by positivity) (by have := h.positive; positivity)
  have ep := mul_le_mul_of_nonneg_left (show k*p≤2*x by omega) F
  rw [pow_add,pow_succ]
  simp only [abs_neg,abs_one,mul_one]
  linarith only [mult,ep, mul_nonneg F xp.le]

/-- An unused seed makes the congruence nontrivial. Combining its
divisibility with the forest estimate gives a bound for every selection. -/
theorem return_bound {a m N W : ℕ} {p z K : ℤ} (h : Estimate m N W p z)
    (unused : 2≤K) (binary : K*p=(2:ℤ)^a+1) (hm : m≤a) :
    m+W≤a+2+2*N := by
  have kpos : 0<K := by omega
  have zpos : 1≤|z| := by have := abs_pos.mpr h.nonzero; omega
  have kz : 2≤|K*z| := by
    rw [abs_mul,abs_of_pos kpos]
    nlinarith only [mul_le_mul_of_nonneg_left zpos kpos.le,unused]
  have nz : K*z-1≠0 := by
    intro eq
    have eq_one : K*z=1 := sub_eq_zero.mp eq
    simp [eq_one] at kz
  have div : (2:ℤ)^m ∣ K*p-1 := by
    rw [binary,add_sub_cancel_right]
    exact pow_dvd_pow _ hm
  have congr : 1 ≡ K*p [ZMOD (2:ℤ)^m] := Int.modEq_iff_dvd.mpr div
  have dvd := (congr.trans (h.congruence.mul_left K)).dvd
  have bound := Int.natAbs_le_of_dvd_ne_zero dvd nz
  have ma : |(2:ℤ)^m| ≤ |K*z-1| := by
    simpa only [Int.natCast_natAbs] using (Nat.cast_le (α := ℤ)).mpr bound
  rw [abs_of_pos (by positivity : (0:ℤ)<2^m)] at ma
  have tri := abs_sub (K*z) 1
  rw [abs_one] at tri
  have norm : (2:ℤ)^m ≤ 2*(K*|z|) := by
    rw [abs_mul,abs_of_pos kpos] at kz tri
    omega
  have pW : (0:ℤ)≤2^W := by positivity
  have fN : (0:ℤ)≤4^N := by positivity
  have pa : (1:ℤ)≤2^a := one_le_pow₀ (by decide)
  have step := mul_le_mul_of_nonneg_right norm pW
  have old := mul_le_mul_of_nonneg_left h.size kpos.le
  have ep := mul_le_mul_of_nonneg_left (show K*p ≤ 2*2^a by omega) fN
  have powers : (2:ℤ)^(m+W) ≤ 2^(a+2+2*N) := by
    rw [pow_add,pow_add,pow_add,pow_mul]
    norm_num
    linarith only [step,old,ep]
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp powers

end OMA.SeedSuccessorWeight
#print axioms OMA.SeedSuccessorWeight.join
#print axioms OMA.SeedSuccessorWeight.attach
#print axioms OMA.SeedSuccessorWeight.mark
#print axioms OMA.SeedSuccessorWeight.return_bound
