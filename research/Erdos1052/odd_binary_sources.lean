import Mathlib

namespace OMA.OddBinarySources

/-- Abundance of a finite chain of primes congruent to one modulo three.
The multiple m encodes every other factor in the successor plus one. -/
inductive Route : ℕ → ℚ → Prop
  | stop (r : ℕ) (hr : 3 ≤ r) : Route r (1+1/(r:ℚ))
  | step {r s m : ℕ} {x : ℚ} (hr : 3 ≤ r) (hm : m % 3 = 1)
      (hs : s + 1 = 2*m*r) (hp : s.Prime) (tail : Route s x) :
      Route r ((1+1/(r:ℚ))*x)

private theorem cap_mono {s t : ℚ} (ht : 1 < t) (hs : t ≤ s) :
    (s+1)/(s-1) ≤ (t+1)/(t-1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem route_cap {r : ℕ} {x : ℚ} (h : Route r x) : x ≤ ((r:ℚ)+1)/(r-1) := by
  induction h with
  | stop r hr =>
    have hpos : (2:ℚ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    apply (le_div_iff₀ (by linarith)).mpr
    have hp : (0:ℚ) < r := by linarith
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    apply (le_of_sub_nonneg _)
    field_simp [hp.ne']; nlinarith
  | @step r s m x hr hm hs hp tail ih =>
    have hm' : 1 ≤ m := by omega
    have hgr : 2*r ≤ s+1 := by nlinarith
    have hgr' : (2:ℚ)*r ≤ s+1 := by exact_mod_cast hgr
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    have hcap := cap_mono (t := 2*(r:ℚ)-1) (s := (s:ℚ)) (by linarith) (by linarith)
    calc
      _ ≤ (1+1/(r:ℚ))*((2*r-1+1)/(2*r-1-1)) :=
        mul_le_mul_of_nonneg_left (ih.trans hcap) (by positivity)
      _ = _ := by
        have h1 : (r:ℚ)-1 ≠ 0 := by linarith
        have h0 : (r:ℚ) ≠ 0 := by linarith
        rw [show (2:ℚ)*r-1-1 = 2*((r:ℚ)-1) by ring,
          show (2:ℚ)*r-1+1 = 2*r by ring, mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]
        field_simp [h0,h1]

/-- A root whose first possible successor is composite has a stronger cap. -/
theorem forced_skip {r : ℕ} {x : ℚ} (h : Route r x)
    (bad : ¬ (2*r-1).Prime) : x ≤ (1+1/(r:ℚ))*(8*r/(8*r-2)) := by
  cases h with
  | stop r hr =>
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    have gain : (1:ℚ) ≤ 8*r/(8*r-2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact le_mul_of_one_le_right (by positivity) gain
  | @step r s m x hr hm hs hp tail =>
    have hne : m ≠ 1 := by
      rintro rfl
      have eqn : s = 2*r-1 := by omega
      exact bad (eqn ▸ hp)
    have hm' : 4 ≤ m := by omega
    have hgr : 8*r ≤ s+1 := by nlinarith
    have hgr' : (8:ℚ)*r ≤ s+1 := by exact_mod_cast hgr
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    have cap := cap_mono (t := 8*(r:ℚ)-1) (s := (s:ℚ)) (by linarith) (by linarith)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    convert (route_cap tail).trans cap using 1; ring_nf

theorem two_step_cap {r : ℕ} {x C : ℚ} (h : Route r x)
    (bad : ¬ (2*(2*r-1)-1).Prime)
    (stopBound : 1+1/(r:ℚ) ≤ C)
    (skipBound : (1+1/(r:ℚ))*(8*r/(8*r-2)) ≤ C)
    (takeBound : (1+1/(r:ℚ))*(1+1/((2*r-1:ℕ):ℚ))*
      (8*((2*r-1:ℕ):ℚ)/(8*((2*r-1:ℕ):ℚ)-2)) ≤ C) : x ≤ C := by
  cases h with
  | stop r hr => exact stopBound
  | @step r s m x hr hm hs hp tail =>
    by_cases he : m = 1
    · subst m
      have e : s = 2*r-1 := by omega
      subst s
      have hx := mul_le_mul_of_nonneg_left (forced_skip tail bad)
        (by positivity : (0:ℚ) ≤ 1+1/(r:ℚ))
      exact hx.trans (by simpa only [mul_assoc] using takeBound)
    · have hm' : 4 ≤ m := by omega
      have hgr : 8*r ≤ s+1 := by nlinarith
      have hgr' : (8:ℚ)*r ≤ s+1 := by exact_mod_cast hgr
      have hr' : (2:ℚ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
      have cap := cap_mono (t := 8*(r:ℚ)-1) (s := (s:ℚ)) (by linarith) (by linarith)
      apply le_trans _ skipBound
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      convert (route_cap tail).trans cap using 1; ring_nf

theorem seven {x : ℚ} (h : Route 7 x) : x ≤ 64/51 := by
  apply two_step_cap h <;> norm_num

theorem thirty_one {x : ℚ} (h : Route 31 x) : x ≤ 256/243 := by
  apply two_step_cap h <;> norm_num

private def pure : ℚ :=
  (4/3)*(64/51)*(256/243)*(128/126)*(8192/8190)*(131072/131070)*
  (524288/524286)*(2147483648/2147483646)/(1-1/2^59)

theorem pure_bound : pure < 224/125 := by norm_num [pure]

theorem harmonic_barrier {H h L : ℚ} (hn : 0 ≤ H) (hh : H ≤ h) (hpos : h < 3/7)
    (closed : 224/125 < L*((1+h)*(1-7*h/3))) (hL : 0 ≤ L) :
    pure / ((1+H)*(1-7*H/3)) < L := by
  have hs : (1+h)*(1-7*h/3) ≤ (1+H)*(1-7*H/3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 4+7*(h+H))]
  apply (div_lt_iff₀ (mul_pos (by linarith) (by linarith))).mpr
  exact pure_bound.trans (closed.trans_le (mul_le_mul_of_nonneg_left hs hL))

theorem at_seven {H : ℚ} (hn : 0 ≤ H) (hh : H ≤ 1/16) :
    pure / ((1+H)*(1-7*H/3)) < 256/129 := by
  apply harmonic_barrier hn hh <;> norm_num

theorem at_nine {H : ℚ} (hn : 0 ≤ H) (hh : H ≤ 1/15) :
    pure / ((1+H)*(1-7*H/3)) < 1024/513 := by
  apply harmonic_barrier hn hh <;> norm_num

end OMA.OddBinarySources

#print axioms OMA.OddBinarySources.seven
#print axioms OMA.OddBinarySources.thirty_one
#print axioms OMA.OddBinarySources.at_seven
#print axioms OMA.OddBinarySources.at_nine
