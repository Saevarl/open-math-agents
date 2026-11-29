import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! An odd prime in the binary successor can return at most two binary factors. -/
namespace OMA.SeedPrimes

theorem not_seven {a q : ℕ} (hq : q.Prime) (hd : q ∣ 2^a+1) : q % 8 ≠ 7 := by
  intro hm
  let _ : Fact q.Prime := ⟨hq⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).2 (Or.inr hm)
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).2 hd
  push_cast at hz
  have heq : (2 : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have hn := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).1 (heq ▸ hs.pow a)
  omega

theorem binary_return {a q e : ℕ} (hq : q.Prime) (qodd : q ≠ 2) (hd : q ∣ 2^a+1) :
    padicValNat 2 (q^e+1) ≤ 2 := by
  have h := not_seven hq hd
  have cyc : q^e % 8 ≠ 7 := by
    have ho := hq.odd_of_ne_two qodd
    have residues : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 := by
      have := Nat.odd_iff.mp ho
      omega
    have powers : ∀ k : ℕ, q^k % 8 = 1 ∨ q^k % 8 = q % 8 := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with ih|ih <;> rcases residues with hh|hh|hh <;> simp [ih,hh]
    rcases powers e with hh|hh <;> omega
  by_contra! big
  have dv : 2^3 ∣ q^e+1 :=
    (padicValNat_dvd_iff_le (p:=2) (a:=q^e+1) (n:=3) (by omega)).mpr big
  change 8 ∣ q^e+1 at dv
  omega

/-- After removing all primes in the binary successor, the other sources
still supply the binary exponent, up to two units for each removed prime. -/
theorem outside_return {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2 + 1 ≤
      (∑ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ 2^(n.factorization 2)+1),
        padicValNat 2 (p^n.factorization p+1)) +
      2 * (n.primeFactors.filter (fun p => p ∣ 2^(n.factorization 2)+1)).card := by
  classical
  let S := n.primeFactors.filter (fun p => p ∣ 2^(n.factorization 2)+1)
  let w := fun p : ℕ => padicValNat 2 (p^n.factorization p+1)
  have full : n.primeFactors.sum w = n.factorization 2+1 := by
    change (∑ p ∈ n.primeFactors, padicValNat 2 (p^n.factorization p+1)) = _
    simp_rw [← Nat.factorization_def _ Nat.prime_two, add_comm (_ ^ _) 1]
    rw [← Nat.factorization_prod_apply (by intros; omega),
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization]
    simp; omega
  have bound : S.sum w ≤ S.sum (fun _ => 2) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp,hit⟩ := Finset.mem_filter.mp hp
    have prime := (Nat.mem_primeFactors.mp hp).1
    have odd : p ≠ 2 := by
      rintro rfl
      have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hd := dvd_pow_self 2 ha.ne'
      have := Nat.dvd_sub hit hd
      simp at this
    exact binary_return prime odd hit
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at bound
  have split := Finset.sum_filter_add_sum_filter_not n.primeFactors
    (fun p => p ∣ 2^(n.factorization 2)+1) w
  change _ ≤ _ + 2*S.card
  change S.sum w + _ = _ at split
  rw [full] at split
  dsimp only [w] at split bound
  omega

end OMA.SeedPrimes
#print axioms OMA.SeedPrimes.not_seven
#print axioms OMA.SeedPrimes.binary_return
#print axioms OMA.SeedPrimes.outside_return
