import Mathlib
import residual_exponent_factors

/-! Odd valuations in the prime factorization of a binary successor. -/
namespace OMA.CoprimeSeed

theorem seed_mod_three {a : ℕ} (h : Even a) : (2^a+1)%3=2 := by
  obtain ⟨k,hk⟩ := h
  have pow1 := (show 4 ≡ 1 [MOD 3] by decide).pow k
  rw [one_pow] at pow1
  rw [hk,← two_mul, pow_mul]
  change (4^k+1)%3=2
  exact pow1.add_right 1

/-- An integer congruent to two modulo three has a prime in that residue class
with odd valuation. -/
theorem odd_factor {N : ℕ} (res : N%3=2) :
    ∃ p ∈ N.primeFactors, p%3=2 ∧ Odd (N.factorization p) := by
  have nz : N ≠ 0 := by omega
  by_contra! none
  have allOne (p) (hp : p ∈ N.primeFactors) : p^(N.factorization p) ≡ 1 [MOD 3] := by
    have no3 : ¬ 3 ∣ p := fun h => by
      have := Nat.mod_eq_zero_of_dvd (h.trans (Nat.dvd_of_mem_primeFactors hp))
      omega
    have m := Nat.mod_lt p (by decide : 0<3)
    by_cases two : p%3=2
    · obtain ⟨k,eq⟩ := Nat.not_odd_iff_even.mp (none p hp two)
      have base : p ≡ 2 [MOD 3] := two
      have sq : p^2 ≡ 1 [MOD 3] :=
        (base.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])
      rw [eq,←two_mul,pow_mul]
      simpa using sq.pow k
    · have base : p ≡ 1 [MOD 3] := by
        have := Nat.dvd_of_mod_eq_zero (m := p) (n := 3)
        change p%3=1
        omega
      simpa using base.pow (N.factorization p)
  have all := Nat.ModEq.prod_one allOne
  rw [← Nat.prod_primeFactors_pow_factorization nz] at all
  change N%3=1 at all
  omega

/-- At every positive even a, some prime 2 mod 3 occurs to an odd
valuation in 2^a+1 and does not divide a. -/
theorem witness (a : ℕ) (pos : 0<a) (even : Even a) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ 2^a+1 ∧ ¬p ∣ a ∧ Odd (padicValNat p (2^a+1)) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    obtain ⟨q,qm,qres,qval⟩ := odd_factor (seed_mod_three even)
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
    rw [Nat.factorization_def _ qp] at qval
    by_cases hit : q ∣ a
    · obtain ⟨d,eq⟩ := hit
      have dp : 0<d := by by_contra! z; simp [show d=0 by omega] at eq; omega
      have less : d<a := by
        have := Nat.mul_lt_mul_of_pos_right qp.one_lt dp
        simpa [eq] using this
      have qo : Odd q := qp.odd_of_ne_two (by
        rintro rfl
        have ao := even
        obtain ⟨k,hk⟩ := ao
        have ah : 0<a := pos
        have : ¬ 2 ∣ 2^a+1 := by simp [Nat.pow_mod, Nat.ne_of_gt ah, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
        exact this qd)
      have de : Even d := by
        rw [eq,Nat.even_mul] at even
        exact even.resolve_left (Nat.not_even_iff_odd.mpr qo)
      obtain ⟨p,pp,pr,pd,pnd,pv⟩ := ih d less dp de
      have po : Odd p := pp.odd_of_ne_two (by
        rintro rfl
        have : ¬ 2 ∣ 2^d+1 := by simp [Nat.pow_mod, Nat.ne_of_gt dp, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
        exact this pd)
      have balance := OMA.ResidualExponentFactors.layer_valuation pp po pd qo
      rw [← show d*q=a by simpa [mul_comm] using eq.symm] at qval
      by_cases same : p=q
      · subst p
        rw [balance,padicValNat.self qp.one_lt] at qval
        obtain ⟨u,hu⟩ := qval
        obtain ⟨v,hv⟩ := pv
        omega
      · have miss := (Nat.prime_dvd_prime_iff_eq pp qp).not.mpr same
        rw [padicValNat.eq_zero_of_not_dvd miss,add_zero] at balance
        have dvdUp : p ∣ 2^(d*q)+1 := by
          rw [pow_mul]
          simpa using pd.trans (qo.nat_add_dvd_pow_add_pow (2^d) 1)
        rw [eq,Nat.mul_comm q d]
        exact ⟨p,pp,pr,dvdUp,fun h => (pp.dvd_mul.mp h).elim pnd miss, balance ▸ pv⟩
    · exact ⟨q,qp,qres,qd,hit,qval⟩

/-- The fixed Wieferich valuation and the valuation of the binary exponent
give the full valuation of every odd divisor of the binary successor. -/
theorem seed_valuation {p a : ℕ} (pp : p.Prime) (po : Odd p) (pos : 0<a)
    (hit : p ∣ 2^a+1) :
    padicValNat p (2^a+1) = padicValNat p (2^(p-1)-1) + padicValNat p a := by
  let _ : Fact p.Prime := ⟨pp⟩
  have ne : p≠2 := by intro h; subst p; exact (by decide : ¬ Odd 2) po
  have no2 : ¬p ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have noPow (k : ℕ) : ¬ p ∣ 2^k := fun h => no2 (pp.dvd_of_dvd_pow h)
  have cop : Nat.Coprime 2 p := (pp.coprime_iff_not_dvd.mpr no2).symm
  have flt := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card pp cop)
  have predpos : 0<p-1 := by have := pp.one_lt; omega
  have first := padicValNat.pow_sub_pow po (x:=2^(p-1)) (y:=1)
    (one_lt_pow' (by decide) predpos.ne') flt (noPow _) (n:=2*a) (by positivity)
  have big : 1<2^a := one_lt_pow' (by decide) pos.ne'
  have sq : 2^(2*a)-1 = (2^a+1)*(2^a-1) := by
    rw [Nat.mul_comm 2 a,pow_mul]
    exact Nat.pow_two_sub_pow_two _ 1
  have second := padicValNat.pow_sub_pow po (x:=2^(2*a)) (y:=1)
    (one_lt_pow' (by decide) (by positivity)) (sq ▸ dvd_mul_of_dvd_left hit _) (noPow _)
      (n:=p-1) predpos.ne'
  have nominus : ¬p ∣ 2^a-1 := by
    intro h
    have d := Nat.dvd_sub hit h
    have eq : 2^a+1-(2^a-1)=2 := by omega
    exact no2 (eq ▸ d)
  have nopred : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt predpos (by omega)
  simp only [one_pow,←pow_mul] at first second
  rw [Nat.mul_comm (p-1) (2*a)] at first
  rw [sq, padicValNat.mul (by positivity) (by omega), padicValNat.eq_zero_of_not_dvd nominus,
    padicValNat.eq_zero_of_not_dvd nopred,add_zero,add_zero] at second
  rw [padicValNat.mul (by decide : (2:ℕ)≠0) pos.ne',padicValNat.eq_zero_of_not_dvd no2,zero_add] at first
  exact second.symm.trans first

end OMA.CoprimeSeed
#print axioms OMA.CoprimeSeed.witness
#print axioms OMA.CoprimeSeed.seed_valuation
