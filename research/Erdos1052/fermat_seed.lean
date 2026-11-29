import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

/-! A prime divisor of the binary seed simultaneous in the two required residue classes. -/

namespace OMA.FermatSeed

private theorem prime_factor_two_mod_three (N : ℕ) (h : N % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    by_cases hp2 : p % 3 = 2
    · exact ⟨p,hp,hd,hp2⟩
    obtain ⟨k,hk⟩ := hd
    have hk' : k < N := by
      have hpos : 0 < k := by by_contra! hz; have := hp.two_le; simp_all
      have := Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      omega
    have mod : k % 3 = 2 := by
      rw [hk,Nat.mul_mod] at h
      have hp' := Nat.mod_lt p (by decide : 0 < 3)
      have hk' := Nat.mod_lt k (by decide : 0 < 3)
      interval_cases a : p%3 <;> interval_cases b : k%3 <;> simp_all
    obtain ⟨q,hq,hqk,hq2⟩ := ih k hk' mod
    exact ⟨q,hq,hqk.trans (hk ▸ dvd_mul_left k p),hq2⟩

/-- For every positive multiple of 2^j, j ≥ 1, there is a prime of 2^a+1
which uses a factor of 3 in its successor and is one modulo 2^(j+1). -/
theorem exists_seed {a j : ℕ} (ha : 0 < a) (hj : 1 ≤ j) (hja : 2^j ∣ a) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^a+1 ∧ q%3 = 2 ∧ q%(2^(j+1)) = 1 := by
  obtain ⟨t,b,hb,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := a) ha.ne' 2 (by decide)
  have ht : j ≤ t := by
    by_contra! h
    have hd := (pow_dvd_pow 2 (by omega : t+1 ≤ j)).trans hja
    rw [e,pow_succ] at hd
    exact hb (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)
  have ht' : t = (t-1)+1 := by omega
  have hm4 : Nat.ModEq 3 (2^2) 1 := by decide
  have hf : (2^(2^t)+1)%3 = 2 := by
    have hh := hm4.pow (2^(t-1))
    simp only [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 3)] at hh
    have he : 2^t = 2 * 2^(t-1) := by
      conv_lhs => rw [ht',pow_succ]
      ring
    rw [he,pow_mul,Nat.add_mod,hh]
  obtain ⟨q,hq,hqF,hq3⟩ := prime_factor_two_mod_three _ hf
  have hodd : Odd b := Nat.odd_iff.mpr (by omega)
  have hbinary : 2^(2^t)+1 ∣ 2^a+1 := by
    rw [e,pow_mul]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2^(2^t)) 1
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have h2 : 2 ∣ 2^(2^t) := dvd_pow_self 2 (by positivity)
    omega
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hqF
  obtain ⟨u,hu⟩ := pow_dvd_pow 2 (by omega : j+1 ≤ t+1)
  have hqform : q = 2^(j+1)*(k*u)+1 := by rw [hk,hu]; ring
  have hsize : 1 < (2:ℕ)^(j+1) := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨q,hq,hqF.trans hbinary,hq3,?_⟩
  rw [hqform,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hsize]

end OMA.FermatSeed
#print axioms OMA.FermatSeed.exists_seed
