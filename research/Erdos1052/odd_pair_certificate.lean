import OMAOddHarmonic

/-! Rational cutoff certificates for two repeated prime bases at odd v₂(n). -/
namespace OMA.OddPair
open OMA.OddHarmonic (bases coefficient squareProduct cutSeven odd_cutoff_certificate)
open OMA.OddPathWeights (sieve sieve_prime capped weight weight_le_capped)

def label (p q : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := 2^(t.1+1)*p^t.2.1*q^t.2.2-1

def labels (p q : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Finset ℕ :=
  ((ts.filter fun t ↦ 0 < t.2.1+t.2.2 ∧ label p q t % 3 = 1).map (label p q)).toFinset

private theorem label_spec {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (p2 : p≠2) (q2 : q≠2)
    {ts : List (ℕ × ℕ × ℕ)} (mem : r ∈ labels p q ts) :
    (2 ∣ r+1 ∧ r%3=1 ∧ ∀ z, z.Prime → z≠2 → z ∣ r+1 → z ∈ ({p,q} : Finset ℕ)) ∧
    ∀ k : ℕ, r+1≠2^k := by
  obtain ⟨⟨i,j,k⟩,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have hm := of_decide_eq_true (List.mem_filter.mp ht).2
  change 0 < j+k ∧ label p q (i,j,k)%3=1 at hm
  have pp := hp.pos
  have pq := hq.pos
  have eq : label p q (i,j,k)+1=2^(i+1)*p^j*q^k := by
    unfold label
    apply Nat.sub_add_cancel
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⟨?_,hm.2,?_⟩,?_⟩
  · rw [eq,pow_succ]
    exact (dvd_mul_left 2 _).mul_right _ |>.mul_right _
  · intro z hz z2 hd
    rw [eq] at hd
    rcases hz.dvd_mul.mp hd with h | h
    · rcases hz.dvd_mul.mp h with h | h
      · exact (z2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h))).elim
      · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hz hp).mp (hz.dvd_of_dvd_pow h)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hz hq).mp (hz.dvd_of_dvd_pow h))))
  · intro b he
    rw [eq] at he
    by_cases hj : j=0
    · have hd : q ∣ 2^b := he ▸ (dvd_pow_self q (by omega : k≠0)).mul_left _
      exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
    · have hd : p ∣ 2^b := he ▸ ((dvd_pow_self p hj).mul_left _).mul_right _
      exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))

def signed (p : ℕ) : ℚ := if p%3=0 then 0 else if p%3=1 then 1 else -1

def coefQ (C : Finset ℕ) : ℚ :=
  (∏ p ∈ C, (1-(p:ℚ)⁻¹)⁻¹) + 1/3*(∏ p ∈ C, (1-signed p*(p:ℚ)⁻¹)⁻¹)

def squaresQ (C : Finset ℕ) : ℚ := ∏ p ∈ C, (1+((p:ℚ)^2)⁻¹)

def residualQ (C E : Finset ℕ) : ℚ := coefQ C / (1-1/256) - 4/3 - ∑ r ∈ E, 2/((r:ℚ)+1)

def pathQ (C E : Finset ℕ) : ℚ :=
  ∏ r ∈ E.filter (fun r ↦ 2 ≤ r ∧ sieve r ∧ r ∉ C), capped sieve 3 r

def ratio (C E : Finset ℕ) : ℚ :=
  (129/128)*(squaresQ C*(1-(1/256)^2)⁻¹)*
    ((224/125)*(if 7 ∈ C then 51/64 else 1)*(pathQ C E*(1-residualQ C E)⁻¹))

def valid (p q : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  let C : Finset ℕ := {p,q}
  let E := labels p q ts
  decide (0 ≤ coefQ C ∧ residualQ C E < 1 ∧ ratio C E < 2)

private theorem re_coef {C : Finset ℕ} (pr : ∀ p ∈ C, p.Prime) : (coefQ C : ℝ) = coefficient C := by
  unfold coefQ coefficient OMA.SourceMass.euler
  rw [Finset.filter_true_of_mem pr]
  push_cast
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  simp [signed,OMA.SourceMass.twisted,OMA.SourceMass.signThree]
  split_ifs <;> simp

private theorem re_squares (C : Finset ℕ) : (squaresQ C : ℝ) = squareProduct C := by
  unfold squaresQ squareProduct
  push_cast
  rfl

def pairPrimes (C E : Finset ℕ) : Finset ℕ := E.filter (fun r ↦ r.Prime ∧ r ∉ C)

private theorem weights_le (C E : Finset ℕ) :
    (∏ r ∈ pairPrimes C E, (weight sieve 3 r : ℝ)) ≤ (pathQ C E : ℝ) := by
  unfold pathQ
  push_cast
  let A := pairPrimes C E
  let B := E.filter (fun r ↦ 2 ≤ r ∧ sieve r ∧ r ∉ C)
  have inc : A ⊆ B := by
    intro r hr
    obtain ⟨he,pr,out⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨he,pr.two_le,sieve_prime r pr,out⟩
  have upper (r : ℕ) (hr : 2 ≤ r) := weight_le_capped sieve 3 hr
  have lower (r : ℕ) (hr : 2 ≤ r) : (1:ℝ) ≤ (weight sieve 3 r : ℝ) := by
    have l := OMA.OddPathWeights.lower sieve 3 hr
    exact_mod_cast ((show (1:ℚ) ≤ 1+1/(r:ℚ) by linarith [show (0:ℚ) ≤ 1/(r:ℚ) by positivity]).trans l)
  have small (r : ℕ) (hr : r ∈ B) : 2 ≤ r := (Finset.mem_filter.mp hr).2.1
  apply le_trans (Finset.prod_le_prod (g := fun r ↦ (capped sieve 3 r : ℝ))
    (fun r hr ↦ (by norm_num : (0:ℝ) ≤ 1).trans (lower r (small r (inc hr))))
    (fun r hr ↦ by exact_mod_cast upper r (small r (inc hr))))
  apply Finset.prod_le_prod_of_subset_of_one_le inc
  · intro r hr
    exact (le_trans (by norm_num : (0:ℝ) ≤ 1) (lower r (small r (inc hr)))).trans
      ((Rat.cast_le (K := ℝ)).mpr (upper _ (small r (inc hr))))
  · intro r hr _
    exact (lower r (small r hr)).trans ((Rat.cast_le (K := ℝ)).mpr (upper _ (small r hr)))

theorem sound {p q n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (ha : 7 ≤ padicValNat 2 n) (b3 : 3 ∉ bases n)
    (pm : p ∈ bases n) (qm : q ∈ bases n) (ts : List (ℕ × ℕ × ℕ))
    (check : valid p q ts = true) : 1/256 < ∑ r ∈ bases n \ {p,q}, (r:ℝ)⁻¹ := by
  let C : Finset ℕ := {p,q}
  let E := labels p q ts
  have sub : C ⊆ bases n := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr qm)
  have pr (t : ℕ) (ht : t ∈ bases n) := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
  have ne (t : ℕ) (ht : t ∈ bases n) := Finset.ne_of_mem_erase (Finset.mem_filter.mp ht).1
  have rc := re_coef (fun r hr ↦ pr r (sub hr))
  have parts := of_decide_eq_true check
  change 0 ≤ coefQ C ∧ residualQ C E < 1 ∧ ratio C E < 2 at parts
  have w : (residualQ C E : ℝ) = coefficient C/(1-1/256)-4/3-∑ r ∈ E, (2:ℝ)/(r+1) := by
    unfold residualQ
    push_cast
    rw [rc]
  have labelsOK := fun r (hr : r ∈ E) ↦ label_spec (pr p pm) (pr q qm) (ne p pm) (ne q qm) hr
  have wg := weights_le C E
  have gap : (residualQ C E : ℝ) < 1 := by exact_mod_cast parts.2.1
  have low : 0 ≤ coefficient C := rc ▸ (by exact_mod_cast parts.1 : (0:ℝ) ≤ (coefQ C : ℝ))
  apply odd_cutoff_certificate h odd ha b3 sub (by norm_num) sieve_prime 3
    (fun r hr ↦ (labelsOK r hr).1) (fun r hr ↦ (labelsOK r hr).2) low (le_of_eq w.symm) gap
  have rt := (Rat.cast_lt (K := ℝ)).mpr parts.2.2
  unfold ratio at rt
  push_cast at rt
  rw [re_squares] at rt
  have cut : (((if 7 ∈ C then 51/64 else 1) : ℚ) : ℝ) = cutSeven (decide (7 ∈ C)) := by
    by_cases hs : 7 ∈ C <;> norm_num [cutSeven,hs]
  rw [cut] at rt
  apply lt_of_le_of_lt _ rt
  have sq : 0 ≤ squareProduct C := Finset.prod_nonneg (fun _ _ ↦ by positivity)
  have pu : 0 ≤ cutSeven (decide (7 ∈ C)) := by unfold cutSeven; split <;> norm_num
  have ix : 0 ≤ ((1:ℝ)-(residualQ C E : ℝ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr gap.le)
  have scale : (1+1/(2:ℝ)^7) = 129/128 := by norm_num
  rw [scale]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right wg ix) (mul_nonneg (by norm_num) pu))
    (mul_nonneg (by norm_num) (mul_nonneg sq (by norm_num)))

def powers (p q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 6).flatMap fun j ↦ (List.range 5).flatMap fun k ↦
    if j+k=0 then [] else ((List.range 16).filter fun i ↦ 2^(i+1)*p^j*q^k ≤ 65536).map fun i ↦ (i,j,k)

def small : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]

def row (p : ℕ) : Bool := small.all fun q ↦ !(p < q) || valid p q (powers p q)

private theorem small_prime {r : ℕ} (pr : r.Prime) (lo : 7 ≤ r) (hi : r < 86) : r ∈ small := by
  interval_cases r <;> norm_num [small] at *

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows (p : ℕ) (hp : p ∈ small) : row p = true := by
  simp only [small,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

/-- At odd binary exponent at least seven, two distinct repeated prime
bases at least seven leave at least 1/256 in the other reciprocals. -/
theorem odd_erase_two {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (ha : 7 ≤ padicValNat 2 n)
    (pm : p ∈ bases n) (qm : q ∈ bases n) (lo : 7 ≤ p) (lt : p < q) :
    1/256 < ∑ r ∈ bases n \ {p,q}, (r:ℝ)⁻¹ := by
  by_cases big : 86 ≤ q
  · have ub : (q:ℝ)⁻¹ ≤ (86:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast big)
    have qm' : q ∈ (bases n).erase p := Finset.mem_erase.mpr ⟨lt.ne',qm⟩
    have total := Finset.sum_erase_add (s := (bases n).erase p) (fun r : ℕ ↦ (r:ℝ)⁻¹) qm'
    have old := OMA.OddHarmonic.odd_erase_one h odd ha pm lo
    rw [Finset.pair_comm,Finset.sdiff_insert,Finset.sdiff_singleton_eq_erase]
    linarith
  by_cases b3 : 3 ∈ bases n
  · have m : 3 ∈ bases n \ {p,q} := Finset.mem_sdiff.mpr ⟨b3,by simp; omega⟩
    have s := Finset.single_le_sum (f := fun r : ℕ ↦ (r:ℝ)⁻¹) (fun _ _ ↦ by positivity) m
    norm_num at s
    linarith
  have pr (t : ℕ) (ht : t ∈ bases n) := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
  have pin := small_prime (pr p pm) lo (by omega)
  have qin := small_prime (pr q qm) (by omega) (by omega)
  have rr := List.all_eq_true.mp (rows p pin) q qin
  apply sound h odd ha b3 pm qm (powers p q)
  simpa [lt] using rr

theorem odd_first_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (ha : 7 ≤ padicValNat 2 n) (b3 : 3 ∉ bases n) (b5 : 5 ∉ bases n) :
    ∃ p ∈ bases n, ∃ q ∈ bases n, ∃ r ∈ bases n, p < q ∧ q < r ∧
      (∀ t ∈ bases n, p ≤ t) ∧ (∀ t ∈ (bases n).erase p, q ≤ t) ∧
      (∀ t ∈ bases n \ {p,q}, r ≤ t) ∧ p < 16*(bases n).card ∧
      q < 64*((bases n).card-1) ∧ r < 256*((bases n).card-2) := by
  have pr (t : ℕ) (ht : t ∈ bases n) := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
  have seven (t : ℕ) (ht : t ∈ bases n) : 7 ≤ t := by
    have prime := pr t ht
    have ne := Finset.ne_of_mem_erase (Finset.mem_filter.mp ht).1
    by_contra! low
    interval_cases t <;> first | contradiction | norm_num at prime
  simpa only [one_mul] using OMA.OddHarmonic.first_three_from_mass (a := 1) (b := 16)
    (c := 64) (d := 256) (by decide) (by decide) (by decide) (by decide) pr
    (by simpa [OMA.OddHarmonic.harmonic] using OMA.OddHarmonic.odd_at_seven h odd ha)
    (fun p pm ↦ by simpa using OMA.OddHarmonic.odd_erase_one h odd ha pm (seven p pm))
    (fun p pm q qm lt ↦ by simpa using odd_erase_two h odd ha pm qm (seven p pm) lt)

end OMA.OddPair

#print axioms OMA.OddPair.sound

#print axioms OMA.OddPair.odd_erase_two

#print axioms OMA.OddPair.odd_first_three
