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

/-- The binary weight of a closed collection of seed trees is determined
by the change of binary exponent. -/
theorem binary_layer_weight {a b w q : ℕ} (hb : 0 < b) (hba : b < a)
    (seeds : (2^b+1)*q = 2^a+1)
    (below : q < 2^w) (above : 2^w < 2*q) : w = a-b := by
  have power : (2:ℕ)^(a-b) * 2^b = 2^a := by
    rw [← pow_add, Nat.sub_add_cancel hba.le]
  have diff : 1 < (2:ℕ)^(a-b) := Nat.one_lt_pow (by omega) (by decide)
  have bp : 1 < (2:ℕ)^b := Nat.one_lt_pow (by omega) (by decide)
  have dq : q < 2^(a-b) := by
    by_contra! h
    have cmp := Nat.mul_le_mul_left (2^b+1) h
    nlinarith only [seeds, power, diff, cmp]
  have qd : 2^(a-b) < 2*q := by
    by_contra! h
    have cmp := Nat.mul_le_mul_left (2^b+1) h
    have keep := Nat.mul_le_mul_left (2^(a-b)) (show 1 ≤ (2:ℕ)^b by omega)
    nlinarith only [seeds, power, cmp, keep]
  rcases lt_trichotomy w (a-b) with h|h|h
  · have cmp := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show w+1 ≤ a-b by omega)
    rw [pow_succ] at cmp
    omega
  · exact h
  · have cmp := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show a-b+1 ≤ w by omega)
    rw [pow_succ] at cmp
    omega

private theorem sigma_two_pow {a : ℕ} (ha : 0 < a) : sigma (2^a) = 2^a+1 := by
  rw [sigma, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two, Finset.prod_singleton,
    Nat.factorization_pow_self Nat.prime_two, Nat.add_comm]

/-- Contract a closed seed layer, retaining the original unitary-perfect predicate. -/
theorem contract_binary_layer {u z a b w q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect (u*(2^a*z))) (hb : 0 < b) (hba : b < a)
    (hz : 0 < z) (zo : Odd z) (uo : Odd u) (cop : u.Coprime (2^a*z))
    (seeds : (2^b+1)*q = 2^a+1) (balance : q*sigma z = 2^w*z)
    (below : q < 2^w) (above : 2^w < 2*q) : Erdos1052.IsUnitaryPerfect (u*2^b) := by
  have wt := binary_layer_weight hb hba seeds below above
  have power : (2:ℕ)^w * 2^b = 2^a := by
    rw [wt, ← pow_add, Nat.sub_add_cancel hba.le]
  apply replace_factor hn (by positivity) cop (uo.coprime_two_right.pow_right b)
  rw [coprime_mul (by positivity) hz (zo.coprime_two_left.pow_left a),
    sigma_two_pow (by omega : 0 < a), sigma_two_pow hb]
  calc
    (2^a+1)*sigma z*2^b = (2^b+1)*(q*sigma z)*2^b := by rw [← seeds]; ring
    _ = (2^b+1)*(2^a*z) := by rw [balance, ← power]; ring

/-- A closed seed block with initial supply 2^b+1 and weight b+1
produces a unitary perfect number with binary exponent b. -/
theorem graft_seed {b z : ℕ} (hb : 0 < b) (hz : 0 < z) (zo : Odd z)
    (balance : (2^b+1)*sigma z = 2^(b+1)*z) :
    Erdos1052.IsUnitaryPerfect (2^b*z) := by
  have pos : 0 < 2^b*z := by positivity
  have eqn : sigma (2^b*z) = 2*(2^b*z) := by
    rw [coprime_mul (by positivity) hz (zo.coprime_two_left.pow_left b), sigma_two_pow hb,
      balance, pow_succ]
    ring
  have hs := sum_udiv_eq_sum_proper_add pos.ne'
  rw [sum_udiv_eq_prod pos.ne'] at hs
  change sigma (2^b*z) = _ at hs
  rw [eqn] at hs
  exact ⟨by omega, pos⟩

end OMA.UnitaryReplacement
#print axioms OMA.UnitaryReplacement.coprime_mul
#print axioms OMA.UnitaryReplacement.replace_factor
#print axioms OMA.UnitaryReplacement.binary_layer_weight
#print axioms OMA.UnitaryReplacement.contract_binary_layer
#print axioms OMA.UnitaryReplacement.graft_seed
