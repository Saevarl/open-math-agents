import OMAReductions.R_Erdos1052_erdos_1052_R1

namespace ClosedSupport

theorem product_one_mod {d u : ℕ} (hu : u ≠ 0)
    (h : ∀ q, q.Prime → q ∣ u → q ≡ 1 [MOD d]) : u ≡ 1 [MOD d] := by
  have aux : ∀ l : List ℕ, (∀ q ∈ l, q ≡ 1 [MOD d]) → l.prod ≡ 1 [MOD d] := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hall
      simpa using (hall p List.mem_cons_self).mul (ih (fun q hq => hall q (List.mem_cons_of_mem p hq)))
  rw [← Nat.prod_primeFactorsList hu]
  exact aux _ (fun q hq => h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))

theorem even_exponent {p d e u : ℕ} (hd : 2 ≤ d) (hdEven : 2 ∣ d)
    (hp : p ≡ d+1 [MOD 2*d]) (hu : p^e+1 = 2*u)
    (hclosed : ∀ q, q.Prime → q ∣ u → q ≡ 1 [MOD d]) : Even e := by
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
  have hpos : u ≠ 0 := by omega
  have hodd := (product_one_mod hpos hclosed).mul_left' 2
  obtain ⟨j, hj⟩ := hdEven
  have hsq : (d+1)^2 ≡ 1 [MOD 2*d] := by
    rw [show (d+1)^2 = (2*d)*(j+1)+1 by rw [hj]; ring]
    simp
  have hpow : p^e ≡ d+1 [MOD 2*d] := by
    apply (hp.pow e).trans
    rw [hk, pow_add, pow_mul, pow_one]
    simpa using (hsq.pow k).mul_right (d+1)
  have hf : d+2 ≡ 2 [MOD 2*d] := (hpow.add_right 1).symm.trans (by simpa [hu] using hodd)
  change (d+2)%(2*d) = 2%(2*d) at hf
  by_cases hd2 : d=2
  · rw [hd2] at hf; norm_num at hf
  · rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hf; omega

theorem divisor_of_successor {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (ho : q ≠ 2)
    (hd : q ∣ p^(n.factorization p)+1) : q ∣ n := by
  have hdiv := Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^(n.factorization r)) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hdiv
  have hh := hq.dvd_mul.mp ((by simpa [Nat.add_comm] using hd : q ∣ 1+p^n.factorization p).trans hdiv)
  exact hh.resolve_left (fun hq2 => ho ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2))

theorem five_mod_eight {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q % 4 = 1) (h5 : p % 8 = 5) :
    Even (n.factorization p) := by
  let q := p^(n.factorization p)
  have hp4 : p ≡ 1 [MOD 4] := ((show p ≡ 5 [MOD 8] from h5).of_dvd (by decide : 4 ∣ 8)).trans (by decide : 5 ≡ 1 [MOD 4])
  have hq4 : q ≡ 1 [MOD 4] := by simpa [q] using hp4.pow (n.factorization p)
  change q%4=1 at hq4
  let u := (q+1)/2
  have hc : q+1 = 2*u := by dsimp [u]; omega
  apply even_exponent (d:=4) (u:=u) (by decide) (by decide) h5 hc
  intro r hr hd
  have hn2 : r ≠ 2 := by
    intro hr2
    subst r
    have : u % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hv : r ∣ q+1 := hc ▸ dvd_trans hd (dvd_mul_left _ _)
  exact hall r (Nat.mem_primeFactors.mpr ⟨hr,divisor_of_successor h hp hr hn2 hv,h.2.ne'⟩) hn2

end ClosedSupport
#print axioms ClosedSupport.even_exponent
#print axioms ClosedSupport.five_mod_eight
