import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! The seed and successor obstructions in the three-prime classification. -/
namespace OMA.ThreeBadPrimes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 le_fact_of_sq two_src fact_pos)

private theorem source {n p t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (ht : t.Prime) (odd : t ≠ 2)
    (divides : t ∣ 1+p^n.factorization p) : t ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨ht,dvd_of_dvd_two_mul (cop2 ht odd)
    (dvd_two_mul_of_src h hp divides),h.2.ne'⟩

private theorem one {n p : ℕ} (hp : p ∈ n.primeFactors)
    (simple : n.factorization p ≤ 1) : n.factorization p=1 := by
  have := fact_pos hp
  omega

theorem seed_27 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hb : 2 ∈ n.primeFactors)
    (res : n.factorization 2 % 54=27) (simple : n.factorization 87211 ≤ 1) :
    21803 ∈ n.primeFactors := by
  have d : 87211 ∣ 1+2^n.factorization 2 :=
    (show 87211 ∣ 1+(2:ℕ)^27 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=27) res)
  have p := source h hb (by norm_num : Nat.Prime 87211) (by decide) d
  apply source h p (by norm_num) (by decide)
  rw [one p simple]
  decide

theorem seven_forces_137 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : 3 ∈ n.primeFactors)
    (e : n.factorization 3=7) (simple : n.factorization 547 ≤ 1) : 137 ∈ n.primeFactors := by
  have p := source h hp (by norm_num : Nat.Prime 547) (by decide) (by rw [e]; decide)
  apply source h p (by norm_num) (by decide)
  rw [one p simple]
  decide

theorem six_repeats_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : 3 ∈ n.primeFactors)
    (e : n.factorization 3=6)
    (simple : ∀ t ∈ ({73,37,19} : Finset ℕ), n.factorization t ≤ 1) :
    2 ≤ n.factorization 5 := by
  have p := source h hp (by norm_num : Nat.Prime 73) (by decide) (by rw [e]; decide)
  have q := source h p (by norm_num : Nat.Prime 37) (by decide)
    (by rw [one p (simple _ (by decide))]; decide)
  have r := source h q (by norm_num : Nat.Prime 19) (by decide)
    (by rw [one q (simple _ (by decide))]; decide)
  apply le_fact_of_sq h.2.ne' (by norm_num) (by decide)
  exact two_src h hp r (by decide) (by rw [e]; decide)
    (by rw [one r (simple _ (by decide))]; decide)

theorem eight_repeats_seven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : 3 ∈ n.primeFactors)
    (e : n.factorization 3=8) (simple : ∀ t ∈ ({193,97} : Finset ℕ), n.factorization t ≤ 1) :
    2 ≤ n.factorization 7 := by
  have p := source h hp (by norm_num : Nat.Prime 193) (by decide) (by rw [e]; decide)
  have q := source h p (by norm_num : Nat.Prime 97) (by decide)
    (by rw [one p (simple _ (by decide))]; decide)
  apply le_fact_of_sq h.2.ne' (by norm_num) (by decide)
  exact dvd_two_mul_of_src h q (by rw [one q (simple _ (by decide))]; decide)

/-- The factorization for exponent 19 is due to @adammcarter. The same
prime factors are forced for every odd multiple of 19 when the intermediate
prime divisors occur to the first power. -/
theorem nineteen_core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∈ n.primeFactors)
    (res : n.factorization 3 % 38 = 19)
    (simple : ∀ p ∈ ({2851,101917,131,389,13} : Finset ℕ), n.factorization p ≤ 1) :
    ({5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ) ⊆ n.primeFactors := by
  have seed := one_add_pow_dvd_of_odd_mul (z:=3) (e0:=19) res
  have a := source h h3 (by norm_num : Nat.Prime 2851) (by decide)
    ((show 2851 ∣ 1+3^19 by decide).trans seed)
  have b := source h h3 (by norm_num : Nat.Prime 101917) (by decide)
    ((show 101917 ∣ 1+3^19 by decide).trans seed)
  have step {p q : ℕ} (hp : p ∈ n.primeFactors) (hs : n.factorization p ≤ 1)
      (prime : q.Prime) (odd : q ≠ 2) (dv : q ∣ 1+p) : q ∈ n.primeFactors :=
    source h hp prime odd (by simpa [one hp hs] using dv)
  have h23 := step a (simple _ (by decide)) (by norm_num : Nat.Prime 23) (by decide) (by decide)
  have h31 := step a (simple _ (by decide)) (by norm_num : Nat.Prime 31) (by decide) (by decide)
  have h131 := step b (simple _ (by decide)) (by norm_num : Nat.Prime 131) (by decide) (by decide)
  have h389 := step b (simple _ (by decide)) (by norm_num : Nat.Prime 389) (by decide) (by decide)
  have h11 := step h131 (simple _ (by decide)) (by norm_num : Nat.Prime 11) (by decide) (by decide)
  have h5 := step h389 (simple _ (by decide)) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  have h13 := step h389 (simple _ (by decide)) (by norm_num : Nat.Prime 13) (by decide) (by decide)
  have h7 := step h13 (simple _ (by decide)) (by norm_num : Nat.Prime 7) (by decide) (by decide)
  simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
    And.intro h5 ⟨h7,h11,h13,h23,h31,h131,h389,a,b⟩

theorem nineteen_binary_nine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h389 : 389 ∈ n.primeFactors)
    (simple : ∀ p ∈ ({5,19,389} : Finset ℕ), n.factorization p ≤ 1) :
    n.factorization 2 % 18 ≠ 9 := by
  intro res
  have seed := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=9) res
  have h19 := source h h2 (by norm_num : Nat.Prime 19) (by decide)
    ((show 19 ∣ 1+2^9 by decide).trans seed)
  have rep := le_fact_of_sq h.2.ne' (by norm_num : Nat.Prime 5) (by decide)
    (two_src h h19 h389 (by decide)
      (by rw [one h19 (simple _ (by decide))]; decide)
      (by rw [one h389 (simple _ (by decide))]; decide))
  have := simple 5 (by decide)
  omega

def badPrimes (n : ℕ) := n.primeFactors.filter fun p ↦ p ≠ 2 ∧ p%3=2

theorem ternary_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hb : 2 ∈ n.primeFactors)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → n.factorization p=1) :
    n.factorization 3 = (1+2^n.factorization 2).factorization 3 +
      ∑ p ∈ badPrimes n, (p+1).factorization 3 := by
  classical
  have all : ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization 3 =
      n.factorization 3 := by
    rw [← Nat.factorization_prod_apply (by intros; omega),
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,
      Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply]
    norm_num
  rw [← all]
  unfold badPrimes
  rw [Finset.sum_filter]
  have binary : (1+2^n.factorization 2).factorization 3 =
      ∑ p ∈ n.primeFactors, (if p=2 then (1+2^n.factorization 2).factorization 3 else 0) := by
    simp [hb]
  rw [binary,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases two : p=2
  · subst p; simp
  by_cases three : p=3
  · subst p
    have pos := fact_pos hp
    have d := dvd_pow_self 3 (by omega : n.factorization 3≠0)
    have no : ¬3 ∣ 1+3^n.factorization 3 := by omega
    simp [Nat.factorization_eq_zero_of_not_dvd no]
  rw [simple p hp two three,pow_one]
  by_cases res : p%3=2
  · simp [two,res,add_comm]
  · have no : ¬3 ∣ 1+p := by omega
    simp [two,res,Nat.factorization_eq_zero_of_not_dvd no]

theorem five_full_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hb : 2 ∈ n.primeFactors)
    (simple : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → n.factorization p=1)
    (e : n.factorization 3=5) (many : 5 ≤ (badPrimes n).card) :
    (badPrimes n).card=5 ∧ Even (n.factorization 2) ∧
      ∀ p ∈ badPrimes n, (p+1).factorization 3=1 := by
  classical
  have pos (p : ℕ) (hp : p ∈ badPrimes n) : 1 ≤ (p+1).factorization 3 := by
    have res := (Finset.mem_filter.mp hp).2.2
    exact (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd (by omega) (by omega)
  have count : (badPrimes n).card ≤ ∑ p ∈ badPrimes n, (p+1).factorization 3 := by
    simpa using Finset.sum_le_sum pos
  have b := ternary_budget h hb simple
  rw [e] at b
  have cz : (1+2^n.factorization 2).factorization 3=0 := by omega
  refine ⟨by omega,?_,?_⟩
  · by_contra ev
    have odd := Nat.not_even_iff_odd.mp ev
    have dv : 3 ∣ 1+2^n.factorization 2 := by
      simpa only [one_pow,add_comm] using odd.nat_add_dvd_pow_add_pow 2 1
    have big := (show Nat.Prime 3 by norm_num).factorization_pos_of_dvd
      (by positivity : 1+(2:ℕ)^n.factorization 2≠0) dv
    omega
  · intro p hp
    have rest : ((badPrimes n).erase p).card ≤ ∑ q ∈ (badPrimes n).erase p, (q+1).factorization 3 := by
      simpa using Finset.sum_le_sum fun q hq ↦ pos q (Finset.mem_of_mem_erase hq)
    rw [Finset.card_erase_of_mem hp] at rest
    have part := Finset.add_sum_erase (badPrimes n) (fun q : ℕ ↦ (q+1).factorization 3) hp
    have := pos p hp
    omega

end OMA.ThreeBadPrimes
#print axioms OMA.ThreeBadPrimes.seed_27
#print axioms OMA.ThreeBadPrimes.seven_forces_137
#print axioms OMA.ThreeBadPrimes.six_repeats_five
#print axioms OMA.ThreeBadPrimes.eight_repeats_seven

#print axioms OMA.ThreeBadPrimes.ternary_budget
#print axioms OMA.ThreeBadPrimes.five_full_budget
#print axioms OMA.ThreeBadPrimes.nineteen_core
#print axioms OMA.ThreeBadPrimes.nineteen_binary_nine
