import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-! Fermat quotients and exponent valuations in the unitary divisor-sum identity. -/
namespace OMA.ExponentProduct

/-- At an odd prime that receives a contribution, split it into the Fermat
quotient of the base and the valuation of the source exponent. -/
theorem successor_valuation {p q e : ℕ} (hp : 1 < p) (hq : q.Prime) (odd : q ≠ 2)
    (he : e ≠ 0) (hit : q ∣ p^e+1) :
    (p^e+1).factorization q = (p^(q-1)-1).factorization q + e.factorization q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have qo := hq.odd_of_ne_two odd
  have q3 : 2 < q := by have := hq.two_le; omega
  have pe : 1 < p^e := Nat.one_lt_pow he hp
  have ndiv : ¬ q ∣ p^e := by
    intro h
    have := Nat.dvd_sub hit h
    simp at this
    exact hq.ne_one this
  have np : ¬ q ∣ p := fun h => ndiv (h.trans (dvd_pow_self p he))
  have nod (k : ℕ) : ¬ q ∣ p^k := fun h => np (hq.dvd_of_dvd_pow h)
  have noMinus : ¬q ∣ p^e-1 := by
    intro h
    have hq2 := Nat.dvd_sub hit h
    have eq : p^e + 1 - (p^e-1) = 2 := by omega
    exact (Nat.le_of_dvd (by decide : 0<2) (eq ▸ hq2)).not_gt q3
  have diff : p^(2*e)-1=(p^e-1)*(p^e+1) := by
    rw [mul_comm 2 e,pow_mul,pow_two]
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show p^e ≠ 0 by omega)
    rw [hu,Nat.succ_sub_one]
    change (u+1)*(u+1)-1 = u*((u+1)+1)
    have : (u+1)*(u+1) = u*((u+1)+1)+1 := by ring
    omega
  have hit2 : q ∣ p^(2*e)-1 := by rw [diff]; exact hit.trans (dvd_mul_left _ _)
  have hfer : q ∣ p^(q-1)-1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hq ((hq.coprime_iff_not_dvd.mpr np).symm))
  have small : ¬q ∣ q-1 := fun h => by have := Nat.le_of_dvd (by omega : 0<q-1) h; omega
  have nod2 : ¬q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have A := padicValNat.pow_sub_pow qo (y:=1) (Nat.one_lt_pow (by omega : 2*e ≠ 0) hp)
    hit2 (nod _) (n:=q-1) (by omega)
  have B := padicValNat.pow_sub_pow qo (y:=1) (Nat.one_lt_pow (by omega : q-1 ≠ 0) hp)
    hfer (nod _) (n:=2*e) (by omega)
  simp only [one_pow,← pow_mul] at A B
  rw [Nat.mul_comm (2*e) (q-1),B] at A
  rw [diff,padicValNat.mul (by omega : p^e-1 ≠ 0) (by omega : p^e+1 ≠ 0),padicValNat.eq_zero_of_not_dvd noMinus,
    padicValNat.eq_zero_of_not_dvd small,padicValNat.mul (by decide : 2≠0) he,
    padicValNat.eq_zero_of_not_dvd nod2] at A
  simpa [Nat.factorization_def _ hq] using A.symm

/-- The full valuation consists of contributions from exactly the sources
whose successors are divisible by the receiving odd prime. -/
theorem exact_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (odd : q ≠ 2) :
    n.factorization q = ∑ p ∈ n.primeFactors.filter (fun p => q ∣ p^(n.factorization p)+1),
      ((p^(q-1)-1).factorization q + (n.factorization p).factorization q) := by
  classical
  have all : ∑ p ∈ n.primeFactors, (1+p^(n.factorization p)).factorization q = n.factorization q := by
    rw [← Nat.factorization_prod_apply (by intros; omega),
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
      Nat.prime_two.factorization,Finsupp.single_apply]
    simp [Ne.symm odd]
  rw [← all,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [add_comm 1]
  by_cases h : q ∣ p^n.factorization p+1
  · rw [if_pos h]
    have prime := (Nat.mem_primeFactors.mp hp).1
    exact successor_valuation prime.one_lt hq odd
      (prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)).ne' h
  · simp [h,Nat.factorization_eq_zero_of_not_dvd h]

/-- After the base contributions, only prime factors of the product of the
source exponents can pay the remaining valuation at q. -/
theorem exponent_budget {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (odd : q ≠ 2) :
    n.factorization q ≤
      (∑ p ∈ n.primeFactors.filter (fun p => q ∣ p^(n.factorization p)+1),
        (p^(q-1)-1).factorization q) +
      (∏ p ∈ n.primeFactors, n.factorization p).factorization q := by
  classical
  refine (exact_balance hn hq odd).le.trans ?_
  rw [Finset.sum_add_distrib, Nat.factorization_prod_apply]
  · exact Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)) _
  · intro p hp
    exact ((Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)).ne'

end OMA.ExponentProduct
#print axioms OMA.ExponentProduct.successor_valuation
#print axioms OMA.ExponentProduct.exact_balance
#print axioms OMA.ExponentProduct.exponent_budget
