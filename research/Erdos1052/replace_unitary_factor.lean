import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Replacing a unitary factor by a coprime factor of equal unitary abundancy. -/
namespace OMA.UnitaryReplacement
open OMA.R_Erdos1052_erdos_1052_R1

def sigma (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)

theorem coprime_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (co : u.Coprime v) :
    sigma (u*v) = sigma u * sigma v := by
  classical
  unfold sigma
  rw [co.primeFactors_mul, Finset.prod_union co.disjoint_primeFactors,
    Nat.factorization_mul hu.ne' hv.ne']
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have absent := Finset.disjoint_left.mp co.disjoint_primeFactors hp
    have h : v.factorization p = 0 := by
      by_contra hn
      exact absent (Nat.support_factorization v ▸ Finsupp.mem_support_iff.mpr hn)
    simp [h]
  · apply Finset.prod_congr rfl
    intro p hp
    have absent := Finset.disjoint_left.mp co.symm.disjoint_primeFactors hp
    have h : u.factorization p = 0 := by
      by_contra hn
      exact absent (Nat.support_factorization u ▸ Finsupp.mem_support_iff.mpr hn)
    simp [h]

/-- A unitary divisor may be replaced by any other factor with the same
unitary abundancy which is coprime to the untouched part. -/
theorem replace_factor {u m d : ℕ} (hn : Erdos1052.IsUnitaryPerfect (u*m))
    (hd : 0 < d) (old : u.Coprime m) (new : u.Coprime d)
    (ratio : sigma m * d = sigma d * m) : Erdos1052.IsUnitaryPerfect (u*d) := by
  have hu : 0 < u := by
    by_contra! h
    have : u = 0 := by omega
    simpa [this] using hn.2
  have hm : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simpa [this] using hn.2
  have eqn : sigma u * sigma m = 2*(u*m) := by
    rw [← coprime_mul hu hm old]
    exact prod_eq_two_mul hn
  have cancel : m * (sigma u * sigma d) = m * (2*(u*d)) := by
    calc
      _ = sigma u * (sigma d * m) := by ring
      _ = sigma u * (sigma m * d) := by rw [ratio]
      _ = (sigma u * sigma m)*d := by ring
      _ = _ := by rw [eqn]; ring
  have eqd := Nat.eq_of_mul_eq_mul_left hm cancel
  have pos := Nat.mul_pos hu hd
  have full := sum_udiv_eq_sum_proper_add pos.ne'
  rw [sum_udiv_eq_prod pos.ne'] at full
  change sigma (u*d) = _ at full
  rw [coprime_mul hu hd new, eqd] at full
  exact ⟨by omega, pos⟩

end OMA.UnitaryReplacement
#print axioms OMA.UnitaryReplacement.coprime_mul
#print axioms OMA.UnitaryReplacement.replace_factor
