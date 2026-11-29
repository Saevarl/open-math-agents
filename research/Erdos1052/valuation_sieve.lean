import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Count odd-prime successor contributions in several exponent classes at once.
The unitary product identity is from @adammcarter. -/

namespace OMA.ValuationSieve

/-- Even the contributions from a subset exhaust at most the valuation of an odd prime. -/
theorem successor_budget {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r ≠ 2)
    {P : Finset ℕ} (hP : P ⊆ n.primeFactors) :
    ∑ p ∈ P, (1+p^n.factorization p).factorization r ≤ n.factorization r := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg hP (by intros; exact Nat.zero_le _)
    _ = (2*n).factorization r := by
      rw [← Nat.factorization_prod_apply (by intros; omega),
        OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    _ = _ := by
      rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply]
      simp [Ne.symm hr]

/-- For each low exponent class choose a witness prime. Every source in the joint
progression uses at least one unit of valuation at its class's witness. -/
theorem count_joint_class {n D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (w : Fin D → ℕ)
    (hw : ∀ i, (w i).Prime ∧ w i ≠ 2) {P : Finset ℕ} (hP : P ⊆ n.primeFactors)
    (h : ∀ p ∈ P, ∃ (i : Fin D) (u : ℕ), Odd u ∧ n.factorization p = 2^i.val*u ∧
      w i ∣ 1 + p^(2^i.val)) :
    P.card ≤ ∑ i, n.factorization (w i) := by
  classical
  calc
    P.card = ∑ p ∈ P, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ P, ∑ i : Fin D, (1+p^n.factorization p).factorization (w i) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨i,u,ho,he,hd⟩ := h p hp
      have hv : w i ∣ 1+p^n.factorization p := by
        rw [he,pow_mul]
        exact hd.trans (by simpa only [one_pow,add_comm 1] using ho.nat_add_dvd_pow_add_pow (p^(2^i.val)) 1)
      have hpos := (hw i).1.factorization_pos_of_dvd (by omega : 1+p^n.factorization p ≠ 0) hv
      exact hpos.trans_le (Finset.single_le_sum (f := fun j => (1+p^n.factorization p).factorization (w j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
    _ = ∑ i, ∑ p ∈ P, (1+p^n.factorization p).factorization (w i) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => successor_budget hn (hw i).2 hP

end OMA.ValuationSieve
#print axioms OMA.ValuationSieve.count_joint_class
