import Mathlib.NumberTheory.Fermat
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Odd-exponent successor closure and the distinct linear forms in its prime chains. -/

namespace OMA.SuccessorChains

/-- Odd prime divisors of p+1 stay in the support at odd-exponent sources.
The unitary product identity is from @adammcarter. -/
theorem odd_successor_mem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (he : Odd (n.factorization p))
    (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ p+1) : q ∈ n.primeFactors := by
  have hpow : p+1 ∣ 1+p^n.factorization p := by
    simpa [add_comm 1] using he.nat_add_dvd_pow_add_pow p 1
  have hb : q ∣ 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn ▸
    (hd.trans hpow).trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hp)
  exact Nat.mem_primeFactors.mpr ⟨hq, (hq.dvd_mul.mp hb).resolve_left
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)), hn.2.ne'⟩

/-- For consecutive multipliers ms the initial prime is A times the last prime minus B. -/
def coeff : List ℕ → ℕ × ℕ
  | [] => (1,0)
  | m :: ms => (m*(coeff ms).1,m*(coeff ms).2+1)

theorem coeff_append (us vs : List ℕ) :
    coeff (us++vs) = ((coeff us).1*(coeff vs).1,
      (coeff us).1*(coeff vs).2+(coeff us).2) := by
  induction us with
  | nil => simp [coeff]
  | cons m ms ih => simp [coeff,ih]; constructor <;> ring

theorem offset_lt_slope (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m) :
    (coeff ms).2 < (coeff ms).1 := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have h := ih (fun t ht => hm t (by simp [ht]))
    have hm2 := hm m (by simp)
    have bound := Nat.mul_le_mul_left m (show (coeff ms).2+1 ≤ (coeff ms).1 from h)
    simp only [coeff, Nat.mul_add, Nat.mul_one] at bound ⊢
    omega

/-- The normalized offsets strictly increase on extending a chain backwards.
Cross multiplication gives a nonzero determinant for every pair of suffix forms. -/
theorem suffix_determinant (m : ℕ) (us vs : List ℕ) (hv : ∀ t ∈ vs, 2 ≤ t) :
    (coeff ((m::us)++vs)).1*(coeff vs).2 <
      (coeff vs).1*(coeff ((m::us)++vs)).2 := by
  have hp := offset_lt_slope vs hv
  have hv' : 0 < (coeff vs).1 := by omega
  have hu : 0 < (coeff (m::us)).2 := by simp [coeff]
  have hpos := Nat.mul_pos hv' hu
  rw [coeff_append]
  dsimp only
  nlinarith [Nat.mul_add (coeff vs).1 ((coeff (m::us)).1*(coeff vs).2) (coeff (m::us)).2]

/-- Removing the unique factor of two from each even-exponent odd successor
leaves a product dividing the odd components in the required residue class. -/
theorem deep_odd_parts_dvd {n D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hpos : 0 < D)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (hodd : ∀ p ∈ T, p ≠ 2)
    (hD : ∀ p ∈ T, 2^D ∣ n.factorization p) :
    (∏ p ∈ T, ((1+p^n.factorization p)/2)) ∣
      ∏ q ∈ n.primeFactors.filter (fun q => q % 2^(D+1) = 1), q^n.factorization q := by
  let g := fun p => (1+p^n.factorization p)/2
  let A := ∏ p ∈ T, g p
  have hmod (p) (hp : p ∈ T) : p^n.factorization p % 4 = 1 := by
    have ho := (Nat.prime_of_mem_primeFactors (hT hp)).odd_of_ne_two (hodd p hp)
    have hpow : p^2 ≡ 1 [MOD 4] := by
      obtain ⟨b,rfl⟩ := ho
      dsimp [Nat.ModEq]
      rw [show (2*b+1)^2=4*(b*b+b)+1 by ring]
      simp
    have hd2 := (dvd_pow_self 2 (Nat.ne_of_gt hpos)).trans (hD p hp)
    obtain ⟨b,hb⟩ := hd2
    rw [hb,pow_mul]
    simpa [Nat.ModEq] using hpow.pow b
  have hg (p) (hp : p ∈ T) : g p ∣ 1+p^n.factorization p := by
    apply Nat.div_dvd_of_dvd
    have := hmod p hp
    omega
  have hfull : A ∣ 2*n :=
    (Finset.prod_dvd_prod_of_dvd g _ hg).trans
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn ▸
        Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have hoddA : ¬ 2 ∣ A := by
    intro h
    obtain ⟨p,hp,hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff g).mp h
    have := hmod p hp
    dsimp [g] at hd
    omega
  have hAn : A ∣ n := (Nat.prime_two.coprime_iff_not_dvd.mpr hoddA).symm.dvd_of_dvd_mul_left hfull
  have hA' : A ≠ 0 := fun h => hn.2.ne' (by simpa [h] using hAn)
  have hsub : A.primeFactors ⊆ n.primeFactors.filter (fun q => q % 2^(D+1) = 1) := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hAn hn.2.ne' hq, ?_⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have h2 : q ≠ 2 := fun he => hoddA (he ▸ Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨p,hp,hd⟩ := (hqp.prime.dvd_finsetProd_iff g).mp (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨b,hb⟩ := hD p hp
    have hd' : q ∣ (p^b)^(2^D)+1 := by
      rw [← pow_mul, Nat.mul_comm b, ← hb, Nat.add_comm]
      exact hd.trans (hg p hp)
    obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hqp h2 hd'
    rw [hk, Nat.mul_comm k, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide : 1 < 2))]
  calc
    A = ∏ q ∈ A.primeFactors, q^A.factorization q := Nat.prod_primeFactors_pow_factorization hA'
    _ ∣ ∏ q ∈ A.primeFactors, q^n.factorization q :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q _ =>
        pow_dvd_pow _ ((Nat.factorization_le_iff_dvd hA' hn.2.ne').mpr hAn q)
    _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ hsub

end OMA.SuccessorChains

#print axioms OMA.SuccessorChains.odd_successor_mem
#print axioms OMA.SuccessorChains.suffix_determinant

#print axioms OMA.SuccessorChains.deep_odd_parts_dvd
