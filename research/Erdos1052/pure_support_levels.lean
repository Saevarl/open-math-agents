import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! A prime divisor congruent to 3 modulo 4 from the explicit finite-product estimate
proved in the companion research note. -/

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


def Allowed (p : ℕ) : Prop :=
  p % 8 = 1 ∧ ∀ l, l.Prime → l % 4 = 3 → ¬ l ∣ p+1

open Classical in
noncomputable def component (p : ℕ) := if Allowed p then p else p^2

def MassEstimate : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) →
  257 * (∏ p ∈ S, (component p + 1)) < 512 * (∏ p ∈ S, component p)

theorem component_le {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hn2 : p ≠ 2) (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q % 4 = 1) :
    component p ≤ p ^ n.factorization p := by
  classical
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p := hpr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have has : n.factorization p = 1 → Allowed p := by
    intro h1
    have h4 := hall p hp hn2
    constructor
    · by_contra hf
      have hh := five_mod_eight h hp hall (by omega)
      rw [h1] at hh
      exact (by decide : ¬ Even 1) hh
    · intro l hl h3 hd
      have hl2 : l ≠ 2 := by omega
      have hdn := divisor_of_successor h hp hl hl2 (by simpa [h1] using hd)
      have hm := hall l (Nat.mem_primeFactors.mpr ⟨hl,hdn,h.2.ne'⟩) hl2
      omega
  simp only [component]
  split
  · simpa using Nat.pow_le_pow_right hpr.pos he
  · rename_i hex
    exact Nat.pow_le_pow_right hpr.pos (by have := mt has hex; omega)

-- Evenness proof by @Dolcruz, adapted from Erdos1052.erdos_1052.R4.H1.R1.
lemma two_dvd_one_add_odd_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ a := by
  obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := a)
  exact ⟨k + 1, by omega⟩

lemma even_of_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ n.factorization 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn1 : n ≠ 1 := by
    intro h
    subst h
    simp at hbal
  by_contra hlt
  have hv0 : n.factorization 2 = 0 := by omega
  have h2ndvd : ¬ 2 ∣ n := by
    intro h2
    have hpos : 0 < n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2
    omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  by_cases hcard : 2 ≤ n.primeFactors.card
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
    have hpair_sub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have hpair_dvd :
        (∏ r ∈ ({p, q} : Finset ℕ), (1 + r ^ n.factorization r)) ∣
          ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hpair_sub
    rw [Finset.prod_pair hpq, hbal] at hpair_dvd
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hq2 : q ≠ 2 := fun h => h2ndvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have h4 : 2 * 2 ∣ (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) :=
      mul_dvd_mul (two_dvd_one_add_odd_pow hpPrime hp2) (two_dvd_one_add_odd_pow hqPrime hq2)
    have h4n : 2 * 2 ∣ 2 * n := h4.trans hpair_dvd
    have h2n : 2 ∣ n := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h4n
    exact h2ndvd h2n
  · have hc1 : n.primeFactors.card = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rw [hp_eq, Finset.prod_singleton] at hprod hbal
    omega

theorem odd_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (2 ^ n.factorization 2 + 1) * (∏ p ∈ n.primeFactors.erase 2,(p^n.factorization p + 1)) =
    (2 * 2 ^ n.factorization 2) * (∏ p ∈ n.primeFactors.erase 2,p^n.factorization p) := by
  let a := n.factorization 2
  have h2n := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (Nat.ne_of_gt (even_of_unitary_perfect h)), h.2.ne'⟩
  let S := n.primeFactors.erase 2
  let c := fun p => p^n.factorization p
  have core := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have pn := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne'
  have s1 := Finset.mul_prod_erase n.primeFactors (fun p => 1+c p) h2n
  have s2 := Finset.mul_prod_erase n.primeFactors c h2n
  show (2^a+1)*(∏ p ∈ S, (c p+1)) = (2*2^a)*(∏ p ∈ S, c p)
  calc
    _ = ∏ p ∈ n.primeFactors, (1+c p) := by simpa [S,a,c,add_comm] using s1
    _ = 2*n := core
    _ = _ := by rw [← pn, Nat.mul_assoc]; congr 1; exact s2.symm

theorem bounded_of_mass (bound : MassEstimate) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hall : ∀ q ∈ n.primeFactors, q ≠ 2 → q % 4 = 1) : padicValNat 2 n ≤ 7 := by
  classical
  by_contra! hlarge
  let a := n.factorization 2
  have h8 : 8 ≤ a := by dsimp [a]; rw [Nat.factorization_def n Nat.prime_two]; omega
  let S := n.primeFactors.erase 2
  let c := fun p => p^n.factorization p
  have hp (p) (hmem : p ∈ S) := Finset.mem_erase.mp hmem
  have E := odd_balance h
  change (2^a+1)*(∏ p ∈ S,(c p+1)) = (2*2^a)*(∏ p ∈ S,c p) at E
  have cmp : (∏ p ∈ S,(c p+1)) * (∏ p ∈ S,component p) ≤
             (∏ p ∈ S,(component p+1)) * (∏ p ∈ S,c p) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hmem
    have := component_le h (hp p hmem).2 (hp p hmem).1 hall
    dsimp [c]
    nlinarith
  have hh := bound S (fun p hmem => ⟨Nat.prime_of_mem_primeFactors (hp p hmem).2, hall p (hp p hmem).2 (hp p hmem).1⟩)
  have hpos : 0 < ∏ p ∈ S, c p :=
    Finset.prod_pos fun p hmem => Nat.pow_pos (Nat.prime_of_mem_primeFactors (hp p hmem).2).pos
  have ht : 257*(∏ p ∈ S,(c p+1)) < 512*(∏ p ∈ S,c p) := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ S,component p)
    calc
      _ ≤ 257*((∏ p ∈ S,(component p+1))*(∏ p ∈ S,c p)) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 257 cmp
      _ < _ := by simpa [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hh hpos
  have h256 : 256 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) h8
  have h512 : 512*(2^a+1) ≤ 257*(2*2^a) := by omega
  have bad := Nat.mul_lt_mul_of_pos_left ht (Nat.succ_pos (2^a))
  nlinarith [Nat.mul_le_mul_right (∏ p ∈ S,c p) h512, congrArg (257*·) E]

theorem three_mod_four_of_mass (bound : MassEstimate) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∃ p ∈ n.primeFactors, p % 4 = 3 := by
  classical
  by_contra! avoid
  have hall (p) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) : p%4=1 := by
    have := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2)
    have := avoid p hp
    omega
  let a := n.factorization 2
  let S := n.primeFactors.erase 2
  let c := fun p => p ^ n.factorization p
  have hsmall := bounded_of_mass bound h hall
  have ha : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have a1 : 1 ≤ a := even_of_unitary_perfect h
  have E := odd_balance h
  change (2^a+1)*(∏ p ∈ S,(c p+1)) = (2*2^a)*(∏ p ∈ S,c p) at E
  have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
  rw [Finset.filter_ne'] at hcard
  change S.card ≤ _ at hcard
  have low (p) (hp : p ∈ S) : 17 ≤ c p := by
    obtain ⟨hn2, hmem⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h4 := hall p hmem hn2
    have he := component_le h hmem hn2 hall
    by_cases hlarge : 17 ≤ p
    · apply hlarge.trans
      have hpos := hpr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hmem)
      simpa [c] using Nat.pow_le_pow_right hpr.pos hpos
    · have hh : p=5 ∨ p=13 := by
        interval_cases p <;> first | omega | exact absurd hpr (by decide)
      rcases hh with rfl | rfl <;> exact le_trans (by norm_num [component, Allowed]) he
  have hpos : 0 < ∏ p ∈ S, c p := Finset.prod_pos (fun p hp => by have := low p hp; omega)
  by_cases hone : a = 1
  · have hd : 3 ∣ (2*2^a)*(∏ p ∈ S,c p) := E ▸ (by rw [hone]; exact dvd_mul_right _ _)
    rcases Nat.prime_three.dvd_mul.mp hd with hfour | hprod
    · rw [hone] at hfour
      exact (by decide : ¬3 ∣ 2*2^1) hfour
    obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hprod
    have hmem := (Finset.mem_erase.mp hp).2
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hmem)).mp
      (Nat.prime_three.dvd_of_dvd_pow hdiv)
    exact avoid 3 (eq.symm ▸ hmem) (by decide)
  have hcard8 : S.card ≤ 8 := by omega
  have hrat : 5*18^S.card < 8*17^S.card := by
    generalize S.card = k at hcard8 ⊢
    interval_cases k <;> decide
  have hprod : (∏ p ∈ S,(c p+1)) * 17^S.card ≤ (∏ p ∈ S,c p) * 18^S.card := by
    rw [← Finset.prod_const (s := S) (b := 17),← Finset.prod_const (s := S) (b := 18),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have := low p hp
    omega
  have hr : 5*(∏ p ∈ S,(c p+1)) < 8*(∏ p ∈ S,c p) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 17^S.card)
    calc
      _ ≤ 5*((∏ p ∈ S,c p)*18^S.card) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 5 hprod
      _ < _ := by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hrat hpos
  have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ a)
  have hcmp : 8*(2^a+1) ≤ 5*(2*2^a) := by omega
  have hh := Nat.mul_lt_mul_of_pos_left hr (Nat.succ_pos (2^a))
  nlinarith [Nat.mul_le_mul_right (∏ p ∈ S,c p) hcmp, congrArg (5*·) E]

end ClosedSupport
#print axioms ClosedSupport.three_mod_four_of_mass
