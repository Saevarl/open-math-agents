import descent
import support_cuts

/-! Large binary returns in the prime support of a unitary perfect number. -/
namespace OMA.Descent

private theorem odd_multiplier {q : ℕ} (odd : Odd q) (k : ℕ) :
    ∃ u : ℕ, Odd u ∧ q^(2*k+1)+1 = (q+1)*u := by
  obtain ⟨t,ht⟩ := odd
  induction k with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨u,⟨v,hv⟩,hu⟩ := ih
    refine ⟨u + q^(2*k+1)*(2*t), ⟨v+q^(2*k+1)*t,by rw [hv]; ring⟩,?_⟩
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,pow_two]
    nlinarith only [hu, congrArg (q^(2*k+1) * ·) (show q*q=1+(q+1)*(2*t) by rw [ht]; ring)]

/-- Any high binary return of an odd prime power already divides its base plus one. -/
theorem base_return {q e w : ℕ} (odd : Odd q) (hw : 2≤w)
    (hit : 2^w ∣ q^e+1) : 2^w ∣ q+1 := by
  rcases Nat.even_or_odd e with ⟨k,hk⟩|⟨k,hk⟩
  · obtain ⟨v,hv⟩ := (odd.pow : Odd (q^k))
    rw [hk,pow_add,hv] at hit
    have four := (pow_dvd_pow 2 hw).trans hit
    change 4 ∣ (2*v+1)*(2*v+1)+1 at four
    rw [show (2*v+1)*(2*v+1)+1=4*(v*v+v)+2 by ring] at four
    omega
  · rw [hk] at hit
    obtain ⟨u,oddU,hu⟩ := odd_multiplier odd k
    rw [hu] at hit
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (by simpa using oddU.not_two_dvd_nat)).pow_left w).dvd_of_dvd_mul_right hit

/-- Failure of reachability by a descending chain forces a distinct repeated
odd prime to have a successor at least twice the target. -/
theorem chain_or_repeated {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (qo : q ≠ 2) :
    (∃ W, Chain (n.factorization 2) q W) ∨
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ 2 ≤ n.factorization r ∧
      2*q ≤ r^n.factorization r+1 := by
  classical
  let reachable := fun p => ∃ W, Chain (n.factorization 2) p W
  let T := n.primeFactors.filter (fun p => p=2 ∨ p<q ∨ reachable p)
  by_cases found : reachable q
  · exact Or.inl found
  right
  have leftMem : 2 ∈ T := Finset.mem_filter.mpr ⟨two,Or.inl rfl⟩
  have qOut : q ∉ T := by simpa [T,hq,qo] using found
  obtain ⟨r,hr,t,ht,edge⟩ := OMA.SupportCuts.outgoing hn
    (Finset.filter_subset _ _) ⟨2,leftMem⟩ ⟨q,Finset.mem_sdiff.mpr ⟨hq,qOut⟩⟩
  obtain ⟨ht,notT⟩ := Finset.mem_sdiff.mp ht
  have bad : ¬(t=2 ∨ t<q ∨ reachable t) := fun h => notT (Finset.mem_filter.mpr ⟨ht,h⟩)
  have t2 : t ≠ 2 := fun h => bad (Or.inl h)
  have qt : q ≤ t := by by_contra! h; exact bad (Or.inr (Or.inl h))
  have r2 : r ≠ 2 := by
    rintro rfl
    exact bad (.inr (.inr ⟨0,Chain.root edge⟩))
  have rq : r ≠ q := fun h => qOut (h ▸ hr)
  obtain ⟨rmem,which⟩ := Finset.mem_filter.mp hr
  have rp := Nat.prime_of_mem_primeFactors rmem
  have tp := Nat.prime_of_mem_primeFactors ht
  have even : 2 ∣ r^n.factorization r+1 := even_iff_two_dvd.mp (rp.odd_of_ne_two r2).pow.add_one
  have mult := ((Nat.prime_two.coprime_iff_not_dvd.mpr (tp.odd_of_ne_two t2).not_two_dvd_nat).mul_dvd_of_dvd_of_dvd even edge)
  obtain ⟨k,hk⟩ := mult
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk
  have big : 2*t ≤ r^n.factorization r+1 := by
    rw [hk]; exact Nat.le_mul_of_pos_right _ kpos
  by_cases simple : n.factorization r=1
  · rw [simple,pow_one] at big hk
    have tr : t<r := by have := tp.two_le; omega
    rcases which with h|h|⟨W,path⟩
    · exact False.elim (r2 h)
    · omega
    · apply False.elim
      apply bad
      right; right
      exact ⟨W+1, path.step (k:=2*k) (by rw [hk]; ring) (by omega) (by simp)⟩
  · have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rmem)
    exact ⟨r,rmem,r2,rq,by omega,by omega⟩

/-- An individual odd component returning more than half the total binary
valuation forces another odd prime power of size at least twice its base minus one. -/
theorem large_return {n q w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (qo : q ≠ 2) (hw : 3≤w)
    (hit : 2^w ∣ q^n.factorization q+1) (heavy : n.factorization 2+1 < 2*w) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ 2 ≤ n.factorization r ∧ 2*q ≤ r^n.factorization r+1 := by
  have hq' := base_return ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two qo) (by omega : 2≤w) hit
  have four : 4 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have dvd := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hq
    rw [add_comm 1] at dvd
    exact ((pow_dvd_pow 2 (show 2≤w by omega)).trans hit).trans dvd
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,hn.2.ne'⟩
  rcases chain_or_repeated hn two hq qo with ⟨W,path⟩|other
  · have := return_bound path hq' hw
    omega
  · exact other

end OMA.Descent
#print axioms OMA.Descent.base_return
#print axioms OMA.Descent.chain_or_repeated
#print axioms OMA.Descent.large_return
