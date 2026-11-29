import Mathlib
import support_cuts
import residual_exponent_factors
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Finite arithmetic checks for the path proof when the odd quotient is
squarefree and coprime to the binary successor. -/
namespace OMA.SquarefreeQuotient

private theorem support_subset {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (twoN : 2 ∈ n.primeFactors)
    (twoM : 2 ∈ m.primeFactors)
    (agree : ∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p = m.factorization p) :
    n.primeFactors ⊆ m.primeFactors := by
  let T := n.primeFactors ∩ m.primeFactors
  intro q qn
  by_contra qm
  have qout : q ∈ n.primeFactors \ T :=
    Finset.mem_sdiff.mpr ⟨qn,fun h => qm (Finset.mem_inter.mp h).2⟩
  obtain ⟨s,hs,t,ht,edge⟩ := OMA.SupportCuts.outgoing hn Finset.inter_subset_left
    (T := T) ⟨2,Finset.mem_inter.mpr ⟨twoN,twoM⟩⟩ ⟨q,qout⟩
  obtain ⟨sn,sm⟩ := Finset.mem_inter.mp hs
  obtain ⟨tn,tout⟩ := Finset.mem_sdiff.mp ht
  have tp := Nat.prime_of_mem_primeFactors tn
  rw [agree s sn sm,add_comm] at edge
  have divides : t ∣ 2*m := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hm]
    exact edge.trans (Finset.dvd_prod_of_mem _ sm)
  apply tout
  refine Finset.mem_inter.mpr ⟨tn,?_⟩
  rcases tp.dvd_mul.mp divides with h | h
  · exact (Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp h ▸ twoM
  · exact Nat.mem_primeFactors.mpr ⟨tp,h,hm.2.ne'⟩

/-- Two distinct unitary perfect numbers disagree on the exponent of a prime
that divides both. Agreement is only required on their common support. -/
theorem eq_of_common_exponents {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m)
    (agree : ∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p = m.factorization p) :
    n = m := by
  have two {k : ℕ} (h : Erdos1052.IsUnitaryPerfect k) : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have sub := support_subset hn hm (two hn) (two hm) agree
  have same := Finset.Subset.antisymm sub (support_subset hm hn (two hm) (two hn)
    (fun p pm pn => (agree p pn pm).symm))
  calc
    n = n.primeFactors.prod (fun p => p ^ n.factorization p) := Nat.prod_primeFactors_pow_factorization hn.2.ne'
    _ = n.primeFactors.prod (fun p => p ^ m.factorization p) :=
      Finset.prod_congr rfl (fun p pn => by rw [agree p pn (sub pn)])
    _ = m := by rw [same]; exact (Nat.prod_primeFactors_pow_factorization hm.2.ne').symm

private def seed (n : ℕ) := 2^(n.factorization 2)+1

private noncomputable def excess (n : ℕ) : ℕ →₀ ℕ :=
  (Finsupp.zipWith (fun e b : ℕ => e - max 1 b) (by decide) n.factorization
    (seed n).factorization).erase 2

/-- The product of odd prime powers left over after allowing each present
base its seed multiplicity or one occurrence, whichever is greater. -/
noncomputable def excessProduct (n : ℕ) : ℕ := (excess n).prod (· ^ ·)

private theorem recover_excess (n : ℕ) : (excessProduct n).factorization = excess n := by
  apply Nat.factorization_prod_pow_eq_self_of_le_factorization (n := n)
  intro p
  by_cases h : p = 2
  · simp [excess,h]
  · simp [excess,h,Finsupp.zipWith_apply]

private theorem seed_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors) (odd : p ≠ 2) :
    max 1 ((seed n).factorization p) ≤ n.factorization p := by
  obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp pm
  have tmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have seedDvd : seed n ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa [seed,add_comm] using
      (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) tmem)
  have pos : seed n ≠ 0 := by simp [seed]
  have le := (Nat.factorization_le_iff_dvd pos (mul_ne_zero (by decide) hn0)).2 seedDvd p
  have no : ¬ p ∣ 2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rw [Nat.factorization_mul (by decide) hn0,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,zero_add] at le
  exact max_le (hp.factorization_pos_of_dvd hn0 hd) le

/-- The exponent of each odd prime in the excess product. -/
theorem excess_valuation (n p : ℕ) (odd : p ≠ 2) :
    (excessProduct n).factorization p =
      n.factorization p - max 1 ((2^n.factorization 2+1).factorization p) := by
  simp [recover_excess, excess, odd, Finsupp.zipWith_apply, seed]

/-- Recover the full exponent of a present odd prime. -/
theorem component_valuation {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors) (odd : p ≠ 2) :
    n.factorization p = max 1 ((2^n.factorization 2+1).factorization p) +
      (excessProduct n).factorization p := by
  rw [excess_valuation _ _ odd]
  exact (Nat.add_sub_of_le (seed_le hn pm odd)).symm

/-- The binary exponent and the integer product of excess powers determine
a unitary perfect number. The simple primes outside the seed need no encoding. -/
theorem eq_of_excessProduct {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (ha : n.factorization 2 = m.factorization 2)
    (he : excessProduct n = excessProduct m) : n = m := by
  apply eq_of_common_exponents hn hm
  intro p pn pm
  by_cases two : p = 2
  · simpa [two] using ha
  have same := congrArg (fun z : ℕ => z.factorization p) he
  change (excessProduct n).factorization p = (excessProduct m).factorization p at same
  rw [recover_excess,recover_excess] at same
  have seeds : seed n = seed m := by simp only [seed,ha]
  simp only [excess,Finsupp.erase_apply,if_neg two,Finsupp.zipWith_apply,seeds] at same
  have ln := seed_le hn pn two
  have lm := seed_le hm pm two
  rw [seeds] at ln
  omega

private def splitCheck (x : ℕ) : Bool :=
  [3,5,7,9,11,17].any (fun d => decide (1 < d ∧ 1 < x/d ∧ d*(x/d) = x ∧ d.Coprime (x/d)))

private theorem sound {x : ℕ} (h : splitCheck x = true) : ¬ IsPrimePow x := by
  obtain ⟨d, _, test⟩ := List.any_eq_true.mp h
  obtain ⟨hd, hk, eqn, co⟩ := of_decide_eq_true test
  intro hpow
  have either := (co.isPrimePow_dvd_mul hpow).mp (show x ∣ d*(x/d) by rw [eqn])
  rcases either with hit | hit
  · have le := Nat.le_of_dvd (by omega : 0 < d) hit
    nlinarith [Nat.mul_le_mul_left d hk]
  · have le := Nat.le_of_dvd (by omega : 0 < x/d) hit
    nlinarith [Nat.mul_le_mul_right (x/d) hd]

/-- The powers tested on the path above 127 all have multiple prime divisors. -/
theorem after127 (i : ℕ) (h : 1 ≤ i) (hi : i < 8) :
    ¬ IsPrimePow (127*2^i-1) := by
  interval_cases i <;> apply sound <;> decide

/-- On a branch containing components 3 and 5, another component cannot
use either of those bases. -/
theorem after7 (i : ℕ) (h : 1 ≤ i) (hi : i < 5) :
    let x := 7*2^i-1
    x = 13 ∨ (¬ IsPrimePow x) ∨ 3 ∣ x ∨ 5 ∣ x := by
  interval_cases i <;> first | left; decide | right; right; decide

theorem after13 (i : ℕ) (h : 1 ≤ i) (hi : i < 7) :
    let x := 13*2^i-1
    x = 103 ∨ (¬ IsPrimePow x) ∨ 3 ∣ x ∨ 5 ∣ x := by
  interval_cases i <;> first | left; decide | right; right; decide

theorem after103 (h : ℕ) (lo : 1 ≤ h) (hi : h < 4) :
    let x := 103*(2*h)-1
    (¬ IsPrimePow x) ∨ 3 ∣ (2*h) := by
  interval_cases h <;> first | left; apply sound; decide | right; decide

/-- Upper bounds for total abundancy in the six cases of the proof.
The fourth and fifth bounds use the refined path above 127. -/
theorem path_caps :
    let binary : ℚ := 1025/1024
    let large : ℚ := 3072/3071
    let rough := (64/63)*large
    let sharp := (128/127)*(16256/16255)*large
    let start := binary*(4/3)*(6/5)
    let cap : ℚ := 2*(1-2/32767)
    binary*(4/3)*(4/3)*(16/15)*rough < cap ∧
    binary*(4/3)*(30/29)*(4/3)*(16/15)*rough < cap ∧
    start*(16/15)*rough < cap ∧
    start*(8/7)*(112/111)*(16/15)*sharp < cap ∧
    start*(8/7)*(14/13)*(832/831)*sharp < cap ∧
    start*(8/7)*(14/13)*(104/103)*(412/411)*large < cap := by
  norm_num

private def allPathCaps (binary cap : ℚ) : Prop :=
    let large : ℚ := 3072/3071
    let rough := (64/63)*large
    let sharp := (128/127)*(16256/16255)*large
    let start := binary*(4/3)*(6/5)
    binary*(4/3)*(4/3)*(16/15)*rough < cap ∧
    binary*(4/3)*(30/29)*(4/3)*(16/15)*rough < cap ∧
    start*(16/15)*rough < cap ∧
    start*(8/7)*(112/111)*(16/15)*sharp < cap ∧
    start*(8/7)*(14/13)*(832/831)*sharp < cap ∧
    start*(8/7)*(14/13)*(104/103)*(412/411)*large < cap

/-- Numerical path bounds at binary exponents at least ten and sixteen. -/
theorem path_caps_950 : allPathCaps (1025/1024) (2*(1-2/949)) := by
  norm_num [allPathCaps]

theorem path_caps_654 : allPathCaps (65537/65536) (2*(1-2/653)) := by
  norm_num [allPathCaps]

/-- The odd-exponent gap persists after allowing every successor supported
on lifted primes and two. -/
theorem odd_caps :
    let paths : ℚ := (4/3)*(4/3)*(16/15)*(64/63)*(3072/3071)
    (33/32)*paths < 2*(1-2/511) ∧
    (129/128)*paths < 2*(1-2/79) ∧
    (2049/2048)*paths < 2*(1-2/59) := by
  norm_num

theorem excluded_leaves :
    (2:ℚ) < (4/3)*(6/5)*(8/7)*(14/13)*(32/31) ∧
    (2:ℚ) < (4/3)*(6/5)*(8/7)*(14/13)*(104/103)*(128/127) := by
  norm_num

/-- A prime with odd valuation in a smaller seed must divide the exponent
multiplier if its valuation in the final seed is even. -/
theorem divisor_step {d k q : ℕ} (hp : q.Prime) (qo : Odd q) (ko : Odd k)
    (hit : q ∣ 2^d+1) (initial : padicValNat q (2^d+1) % 2 = 1)
    (finalParity : padicValNat q (2^(d*k)+1) % 2 = 0) : q ∣ k := by
  by_contra h
  rw [OMA.ResidualExponentFactors.layer_valuation hp qo hit ko,
    padicValNat.eq_zero_of_not_dvd h,add_zero,initial] at finalParity
  contradiction

/-- Each pair (d,q) is a unit of demand for q in the seed at exponent d. -/
theorem small_layers :
    ∀ z ∈ ([(2,5),(10,41),(410,821),(4,17),(8,257),(32,641)] : List (ℕ × ℕ)),
      z.2.Prime ∧ z.2 % 3 = 2 ∧ z.2 < 32768 ∧
      z.2 ∣ 2^z.1+1 ∧ ¬z.2^2 ∣ 2^z.1+1 := by
  decide +kernel

theorem density_cap :
    (1:ℚ)/(4*5*41*821) + 1/(8*17) + 1/(16*257) + 1/32 + 1/(64*641) + 1/64 < 109/2000 := by
  norm_num

end OMA.SquarefreeQuotient

#print axioms OMA.SquarefreeQuotient.after127
#print axioms OMA.SquarefreeQuotient.after7
#print axioms OMA.SquarefreeQuotient.after13
#print axioms OMA.SquarefreeQuotient.after103
#print axioms OMA.SquarefreeQuotient.path_caps
#print axioms OMA.SquarefreeQuotient.excluded_leaves
#print axioms OMA.SquarefreeQuotient.odd_caps
#print axioms OMA.SquarefreeQuotient.eq_of_common_exponents
#print axioms OMA.SquarefreeQuotient.eq_of_excessProduct
#print axioms OMA.SquarefreeQuotient.divisor_step
#print axioms OMA.SquarefreeQuotient.small_layers
#print axioms OMA.SquarefreeQuotient.density_cap

#print axioms OMA.SquarefreeQuotient.path_caps_950
#print axioms OMA.SquarefreeQuotient.path_caps_654
