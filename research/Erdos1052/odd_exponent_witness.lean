import coprime_seed
import squarefree_quotient

/-! Prime witnesses at odd binary exponents and their forced excess. -/
namespace OMA.OddExponentForest

/-- Each odd prime two modulo three forces a larger prime in the same
residue class, at odd valuation in its binary successor. -/
theorem larger_prime {q : ℕ} (qp : q.Prime) (qo : Odd q) (qr : q % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ 2*q ∣ p-1 ∧ q < p ∧
      Odd ((2^q+1).factorization p) := by
  have q6 : q = 6*(q/6)+5 := by
    obtain ⟨k,hk⟩ := qo
    omega
  have one : 2^(6*(q/6)) ≡ 1 [MOD 9] := by
    rw [pow_mul]
    simpa using (show 2^6 ≡ 1 [MOD 9] by decide).pow (q/6)
  have res : (2^q+1)%9 = 6 := by
    calc (2^q+1)%9 = (2^(6*(q/6))*2^5+1)%9 := by conv_lhs => rw [q6, pow_add]
         _ = (1*2^5+1)%9 := (one.mul_right _).add_right _
         _ = 6 := by decide
  let N := (2^q+1)/3
  have hN : N%3=2 := by dsimp [N]; omega
  have eqN : 2^q+1 = 3*N := by dsimp [N]; omega
  obtain ⟨p,hp,pr,pv⟩ := OMA.CoprimeSeed.odd_factor hN
  obtain ⟨pp,pd,posN⟩ := Nat.mem_primeFactors.mp hp
  have not3 : ¬p ∣ 3 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h
    omega
  have dv : p ∣ 2^q+1 := eqN ▸ dvd_mul_of_dvd_right pd _
  have not2 : ¬p ∣ 2 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h
    subst p
    have := (show Odd (2^q+1) from Even.add_one (Even.pow_of_ne_zero (by decide : Even 2) qp.ne_zero))
    exact (Nat.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr dv)
  let _ : Fact p.Prime := ⟨pp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr not2
  have hx : (2 : ZMod p)^q = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  let d := orderOf (2 : ZMod p)
  have h2q : d ∣ 2*q := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hx]
    norm_num
  have nq : ¬d ∣ q := by
    intro h
    have heq : (2 : ZMod p)^q = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hx] at heq
    exact hn (by linear_combination -heq)
  have nod2 : ¬d ∣ 2 := by
    intro h
    have heq : (2 : ZMod p)^2 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    apply not3
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination heq
  have qd : q ∣ d := by
    by_contra h
    exact nod2 ((qp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right h2q)
  obtain ⟨k,hk⟩ := qd
  have kd : k ∣ 2 := by
    rw [hk, Nat.mul_comm 2 q] at h2q
    exact Nat.dvd_of_mul_dvd_mul_left qp.pos h2q
  have dk : d = 2*q := by
    rcases (Nat.dvd_prime Nat.prime_two).mp kd with h|h
    · simp [h] at hk
      exact False.elim (nq (hk ▸ dvd_rfl))
    · simpa [h,Nat.mul_comm] using hk
  have dp : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [dk] at dp
  have ple := Nat.le_of_dvd (by have := pp.one_lt; omega : 0 < p-1) dp
  refine ⟨p,pp,pr,dp,by omega,?_⟩
  rw [eqN,Nat.factorization_mul (by decide : (3:ℕ)≠0) posN,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd not3,zero_add]
  exact pv

/-- Above any prime two modulo three dividing an odd binary exponent
there is a marked seed outside that exponent. -/
theorem terminal_prime {a q : ℕ} (ao : Odd a) (qp : q.Prime) (qr : q%3=2) (qa : q ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ q<p ∧ p ∣ 2^a+1 ∧ ¬p ∣ a ∧
      Odd ((2^a+1).factorization p) := by
  have az : a ≠ 0 := fun h => by simp [h] at ao
  let S := a.primeFactors.filter (fun p => p%3=2)
  have qm : q ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qa,az⟩,qr⟩
  let b := S.max' ⟨q,qm⟩
  have bm := Finset.mem_filter.mp (show b ∈ S from S.max'_mem _)
  obtain ⟨bp,ba,_⟩ := Nat.mem_primeFactors.mp bm.1
  obtain ⟨k,ak⟩ := ba
  have oddprod : Odd (b*k) := ak ▸ ao
  obtain ⟨bo,ko⟩ := Nat.odd_mul.mp oddprod
  obtain ⟨p,pp,pr,_,big,odd⟩ := larger_prime bp bo bm.2
  have pd : p ∣ 2^b+1 := Nat.dvd_of_factorization_pos (by
    obtain ⟨i,hi⟩ := odd
    omega)
  have pn : ¬p ∣ a := by
    intro h
    have pm : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,h,az⟩,pr⟩
    exact (not_le_of_gt big) (S.le_max' p pm)
  have pk : ¬p ∣ k := fun h => pn (ak ▸ dvd_mul_of_dvd_right h _)
  have po := pp.odd_of_ne_two (by have := bp.two_le; omega)
  have val := OMA.ResidualExponentFactors.layer_valuation pp po pd ko
  rw [padicValNat.eq_zero_of_not_dvd pk,add_zero,←ak] at val
  have hit : p ∣ 2^a+1 := by
    rw [ak,pow_mul]
    simpa using pd.trans (ko.nat_add_dvd_pow_add_pow (2^b) 1)
  rw [Nat.factorization_def _ pp] at odd
  exact ⟨p,pp,pr,lt_of_le_of_lt (S.le_max' q qm) big,hit,pn,by
    rw [Nat.factorization_def _ pp,val]; exact odd⟩

/-- With three unraised, every odd prime two modulo three dividing the odd
binary exponent forces a larger raised seed, with odd excess exponent. -/
theorem larger_raised_seed {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (qp : q.Prime) (qr : q%3=2)
    (qa : q ∣ n.factorization 2) (no3 : ¬3 ∣ OMA.SquarefreeQuotient.excessProduct n) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ q<p ∧ p ∣ 2^n.factorization 2+1 ∧
      Odd ((OMA.SquarefreeQuotient.excessProduct n).factorization p) := by
  let B := 2^n.factorization 2+1
  let row := fun t : ℕ => 1+t^n.factorization t
  have prodn := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  obtain ⟨p,pp,pr,big,hit,_,odd⟩ := terminal_prime ao qp qr qa
  have bd : B ∣ 2*n := by
    rw [←prodn]
    simpa [B,row,add_comm] using Finset.dvd_prod_of_mem row two
  have ne : p≠2 := by have := qp.two_le; omega
  have nop2 : ¬p ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have pm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pp,(pp.dvd_mul.mp (hit.trans bd)).resolve_left nop2,hn.2.ne'⟩
  have threeB : 3 ∣ B := by
    simpa [B] using ao.nat_add_dvd_pow_add_pow 2 1
  have bp : B ≠ 0 := by dsimp [B]; positivity
  have threeN : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (Nat.prime_three.dvd_mul.mp (threeB.trans bd)).resolve_left (by decide),hn.2.ne'⟩
  have cap := OMA.SquarefreeQuotient.component_valuation hn threeN (by decide : 3≠2)
  change n.factorization 3 = max 1 (B.factorization 3) + _ at cap
  rw [Nat.factorization_eq_zero_of_not_dvd no3,add_zero,max_eq_right
    (Nat.prime_three.factorization_pos_of_dvd bp threeB)] at cap
  have nt : ¬3 ∣ row p := by
    intro h
    have sub : ({2,p} : Finset ℕ) ⊆ n.primeFactors  := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have pair := Finset.prod_dvd_prod_of_subset _ _ row sub
    rw [Finset.prod_pair (Ne.symm ne)] at pair
    have dvd : B*row p ∣ 2*n := by
      rw [←prodn]
      simpa only [row,B,Nat.add_comm 1 _] using pair
    have le := (Nat.factorization_le_iff_dvd (mul_ne_zero bp (by dsimp [row]; positivity))
      (mul_ne_zero (by decide) hn.2.ne')).mpr dvd 3
    rw [Nat.factorization_mul bp (by dsimp [row]; positivity),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),
      zero_add,cap] at le
    have pos := Nat.prime_three.factorization_pos_of_dvd (by dsimp [row]; positivity : row p≠0) h
    omega
  have even : Even (n.factorization p) := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
    have base : p ≡ 2 [MOD 3] := pr
    have sq := (base.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])
    have val : p^n.factorization p ≡ 2 [MOD 3] := by
      rw [hk,pow_succ,pow_mul]
      simpa using (sq.pow k).mul base
    apply nt
    dsimp [row]
    change p^n.factorization p%3=2 at val
    omega
  have ep := OMA.SquarefreeQuotient.component_valuation hn pm ne
  change n.factorization p = max 1 (B.factorization p) + _ at ep
  rw [max_eq_right (pp.factorization_pos_of_dvd bp hit)] at ep
  rw [ep] at even
  refine ⟨p,pp,pr,big,hit,?_⟩
  change Odd (B.factorization p) at odd
  obtain ⟨i,hi⟩ := even
  obtain ⟨j,hj⟩ := odd
  exact Nat.odd_iff.mpr (by omega)

end OMA.OddExponentForest
#print axioms OMA.OddExponentForest.larger_prime
#print axioms OMA.OddExponentForest.terminal_prime
#print axioms OMA.OddExponentForest.larger_raised_seed
