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

/-- Remove all sources using any of the chosen odd primes. The exceptional count
is bounded by the sum of their valuations, including for absent primes. -/
theorem count_sources_meeting {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) {P : Finset ℕ}
    (hP : P ⊆ n.primeFactors)
    (hit : ∀ p ∈ P, ∃ q ∈ Q, q ∣ 1 + p^n.factorization p) :
    P.card ≤ ∑ q ∈ Q, n.factorization q := by
  classical
  calc
    P.card = ∑ p ∈ P, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ P, ∑ q ∈ Q, (1+p^n.factorization p).factorization q := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨q,hq,hd⟩ := hit p hp
      have h := (hQ q hq).1.factorization_pos_of_dvd (by omega : 1+p^n.factorization p ≠ 0) hd
      exact h.trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le ((1+p^n.factorization p).factorization i)) hq)
    _ = ∑ q ∈ Q, ∑ p ∈ P, (1+p^n.factorization p).factorization q := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun q hq => successor_budget hn (hQ q hq).2 hP

theorem count_sources_capped {n y V : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ n.factorization q ≤ V)
    (hy : Q ⊆ Finset.range y) {P : Finset ℕ} (hP : P ⊆ n.primeFactors)
    (hit : ∀ p ∈ P, ∃ q ∈ Q, q ∣ 1+p^n.factorization p) :
    P.card ≤ y*V := by
  calc
    _ ≤ ∑ q ∈ Q, n.factorization q :=
      count_sources_meeting hn Q (fun q hq => ⟨(hQ q hq).1,(hQ q hq).2.1⟩) hP hit
    _ ≤ ∑ q ∈ Q, V := Finset.sum_le_sum fun q hq => (hQ q hq).2.2
    _ = Q.card*V := by simp
    _ ≤ y*V := Nat.mul_le_mul_right V (by simpa using Finset.card_le_card hy)

/-- Any finite upper bound for the surviving residue classes pays once for
the valuations of the sieve primes. Here the source exponent may be any odd number. -/
theorem odd_source_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (P survivors : Finset ℕ) (hP : P ⊆ n.primeFactors)
    (ho : ∀ p ∈ P, Odd (n.factorization p))
    (hs : ∀ p ∈ P, (∀ q ∈ Q, ¬ q ∣ p+1) → p ∈ survivors) :
    P.card ≤ survivors.card + ∑ q ∈ Q, n.factorization q := by
  classical
  have budget : (P \ survivors).card ≤ ∑ q ∈ Q, n.factorization q := by
    refine count_sources_meeting hn Q hQ (Finset.sdiff_subset.trans hP) ?_
    intro p hp
    obtain ⟨hpP,hout⟩ := Finset.mem_sdiff.mp hp
    have hit : ∃ q ∈ Q, q ∣ p+1 := by
      by_contra! empty
      exact hout (hs p hpP empty)
    obtain ⟨q,hq,hd⟩ := hit
    refine ⟨q,hq,hd.trans ?_⟩
    simpa only [one_pow,add_comm 1] using (ho p hpP).nat_add_dvd_pow_add_pow p 1
  have inter : (P ∩ survivors).card ≤ survivors.card := Finset.card_le_card Finset.inter_subset_right
  have sum := Finset.card_sdiff_add_card_inter P survivors
  omega

end OMA.ValuationSieve
#print axioms OMA.ValuationSieve.count_joint_class
#print axioms OMA.ValuationSieve.count_sources_meeting
#print axioms OMA.ValuationSieve.count_sources_capped
#print axioms OMA.ValuationSieve.odd_source_sieve
