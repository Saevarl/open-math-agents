import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! Local consequences of the unitary perfect balance. The balance and the
modulo-three restriction at an odd binary exponent are due to @adammcarter. -/
namespace OMA.ForcedComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_two_mul_of_src cop2 dvd_of_dvd_two_mul two_src le_fact_of_sq fact_pos branch_odd)

theorem forced {n b q t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2)
    (he : n.factorization b % (2*t) = t) (hd : q ∣ 1+b^t) : q ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq, dvd_of_dvd_two_mul (cop2 hq h2)
    (dvd_two_mul_of_src hn hb (hd.trans (one_add_pow_dvd_of_odd_mul he))), hn.2.ne'⟩

private theorem simple {n q : ℕ} (hq : q ∈ n.primeFactors) (h : n.factorization q ≤ 1) :
    n.factorization q = 1 := by have := fact_pos hq; omega

theorem residue_forces_repeat {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n % 2=1) (hq : q ∈ n.primeFactors)
    (h2 : q≠2) (mod3 : q%3=2) : 2 ≤ n.factorization q := by
  let S := n.primeFactors.filter fun p ↦ p ≠ 2 ∧ p^2 ∣ n
  have spec (p : ℕ) : p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n := by
    constructor
    · intro hp
      obtain ⟨mem,h2',sq⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors mem,h2',sq⟩
    · rintro ⟨pr,ne,sq⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨pr,(dvd_pow_self p (by decide : (2:ℕ)≠0)).trans sq,hn.2.ne'⟩,ne,sq⟩
  by_contra h
  exact (branch_odd hn spec h3 ha).2.1 q hq h2 (simple hq (by omega)) mod3

private def residue (q : ℕ) : ℕ → ℕ
  | 0 => 5 % q
  | s+1 => residue q s ^ 2 % q

private theorem residue_spec (q s : ℕ) : 5^(2^s) % q = residue q s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [pow_succ (2:ℕ),pow_mul,Nat.pow_mod,ih]
    rfl

/-- Each row (s,q) gives 2 ≤ v_q(n) when v₂(v₅(n)) = s. -/
theorem five_residues {n s q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n % 2=1) (h5 : 5 ∈ n.primeFactors)
    (he : n.factorization 5 % (2*(2^s)) = 2^s)
    (row : (s,q) ∈ ([(3,17),(5,641),(7,257),(9,19457),(13,163841),
                      (15,65537)] : List (ℕ × ℕ))) :
    2 ≤ n.factorization q := by
  have data : q.Prime ∧ q≠2 ∧ q%3=2 ∧ ((1%q)+residue q s)%q=0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
    rcases row with h | h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h
    all_goals exact ⟨by norm_num,by decide,by decide,by decide +kernel⟩
  have hd : q ∣ 1+5^(2^s) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,residue_spec]
    exact data.2.2.2
  exact residue_forces_repeat hn h3 ha (forced hn h5 data.1 data.2.1 he hd) data.2.1 data.2.2.1

private theorem seed {n s q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∈ n.primeFactors)
    (hq : q.Prime) (ne : q≠2) (he : n.factorization 5 % (2*(2^s)) = 2^s)
    (test : ((1%q)+residue q s)%q=0) : q ∈ n.primeFactors := by
  apply forced hn h5 hq ne he
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,residue_spec]
  exact test

private theorem from_simple {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (small : ¬2 ≤ n.factorization p)
    (hq : q.Prime) (ne : q≠2) (hd : q ∣ 1+p) : q ∈ n.primeFactors := by
  have e := simple hp (by omega : n.factorization p ≤ 1)
  exact forced hn hp hq ne (t:=1) (by rw [e]) (by simpa using hd)

/-- The seed 2593 for v₂(v₅(n))=4 either repeats, or forces 1297.
If both are simple their successors force two repeated bases. -/
theorem five_seed_2593 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n % 2=1) (h5 : 5 ∈ n.primeFactors)
    (he : n.factorization 5 % 32 = 16) :
    2 ≤ n.factorization 2593 ∨ 2 ≤ n.factorization 1297 ∨
    (2 ≤ n.factorization 11 ∧ 2 ≤ n.factorization 59) := by
  by_cases a : 2 ≤ n.factorization 2593
  · exact Or.inl a
  by_cases b : 2 ≤ n.factorization 1297
  · exact Or.inr (Or.inl b)
  have p := seed (s:=4) hn h5 (by norm_num : Nat.Prime 2593) (by decide) he (by decide)
  have q := from_simple hn p a (by norm_num : Nat.Prime 1297) (by decide) (by decide)
  exact Or.inr (Or.inr ⟨residue_forces_repeat hn h3 ha
    (from_simple hn q b (by norm_num : Nat.Prime 11) (by decide) (by decide)) (by decide) (by decide),
    residue_forces_repeat hn h3 ha
    (from_simple hn q b (by norm_num : Nat.Prime 59) (by decide) (by decide)) (by decide) (by decide)⟩)

/-- A simple seed at either 769 or 786433 forces the repeated prime 11. -/
theorem five_seed_eleven {n s q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n % 2=1) (h5 : 5 ∈ n.primeFactors)
    (he : n.factorization 5 % (2*(2^s)) = 2^s)
    (row : (s=6 ∧ q=769) ∨ (s=17 ∧ q=786433)) :
    2 ≤ n.factorization q ∨ 2 ≤ n.factorization 11 := by
  by_cases a : 2 ≤ n.factorization q
  · exact Or.inl a
  have data : q.Prime ∧ q≠2 ∧ ((1%q)+residue q s)%q=0 ∧ 11 ∣ 1+q := by
    rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals exact ⟨by norm_num,by decide,by decide +kernel,by decide⟩
  have mem := seed hn h5 data.1 data.2.1 he data.2.2.1
  exact Or.inr (residue_forces_repeat hn h3 ha
    (from_simple hn mem a (by norm_num : Nat.Prime 11) (by decide) data.2.2.2) (by decide) (by decide))

/-- The exceptional triple in the reciprocal-sum computation forces the
exponents at 17 and 19 to be multiples of four. -/
theorem triple_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h17 : 17 ∈ n.primeFactors) (h19 : 19 ∈ n.primeFactors)
    (even17 : n.factorization 17 % 2 = 0) (h5 : ¬ 5 ∣ n)
    (h7 : n.factorization 7 ≤ 1) (h13 : n.factorization 13 ≤ 1)
    (h181 : n.factorization 181 ≤ 1) :
    n.factorization 17 % 4 = 0 ∧ n.factorization 19 % 4 = 0 := by
  constructor
  · by_contra no
    have mod4 : n.factorization 17 % (2*2) = 2 := by omega
    exact h5 (Nat.dvd_of_mem_primeFactors (forced hn h17 (by decide : Nat.Prime 5)
      (by decide) mod4 (by decide)))
  · have even19 : n.factorization 19 % 2 = 0 := by
      by_contra odd
      have mod2 : n.factorization 19 % (2*1) = 1 := by omega
      exact h5 (Nat.dvd_of_mem_primeFactors (forced hn h19 (by decide : Nat.Prime 5)
        (by decide) mod2 (by decide)))
    by_contra no
    have mod4 : n.factorization 19 % (2*2) = 2 := by omega
    have mem181 := forced hn h19 (by norm_num : Nat.Prime 181) (by decide) mod4 (by decide)
    have e181 := simple mem181 h181
    have mem13 := forced hn mem181 (by decide : Nat.Prime 13) (by decide)
      (t:=1) (by omega) (by decide)
    have e13 := simple mem13 h13
    have twice := two_src (c:=7) hn mem13 mem181 (by decide)
      (by rw [e13]; decide) (by rw [e181]; decide)
    have := le_fact_of_sq hn.2.ne' (by decide : Nat.Prime 7) (by decide) twice
    omega

end OMA.ForcedComponents

#print axioms OMA.ForcedComponents.five_residues
#print axioms OMA.ForcedComponents.triple_exponents
#print axioms OMA.ForcedComponents.five_seed_2593
#print axioms OMA.ForcedComponents.five_seed_eleven
