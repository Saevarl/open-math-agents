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

end OMA.ThreeBadPrimes
#print axioms OMA.ThreeBadPrimes.seed_27
#print axioms OMA.ThreeBadPrimes.seven_forces_137
#print axioms OMA.ThreeBadPrimes.six_repeats_five
#print axioms OMA.ThreeBadPrimes.eight_repeats_seven
