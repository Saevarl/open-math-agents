import squarefree_quotient
import coprime_seed

/-! Powers of five in the excess product at even binary exponent. -/
namespace OMA.EvenExcessFive

open OMA.SquarefreeQuotient

private theorem fivePrime : Nat.Prime 5 := by decide
private theorem threePrime : Nat.Prime 3 := by decide

private theorem odd_twos_mod_three {x j : ℕ} (base : x%3=2) (odd : Odd j) :
    x^j ≡ 2 [MOD 3] := by
  obtain ⟨k,hk⟩ := odd
  have h : x ≡ 2 [MOD 3] := base
  have sq := (h.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])
  rw [hk,pow_succ,pow_mul]
  simpa using (sq.pow k).mul h

private theorem primePower {r : ℕ} (rp : r.Prime) (j p : ℕ) :
    (r^j).factorization p = if p=r then j else 0 := by
  by_cases h : p=r
  · subst p; rw [if_pos rfl, Nat.factorization_pow_self rp]
  · simp [rp.factorization_pow, h]

private theorem unique_three_row {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cap : n.factorization 3 ≤ 1) (pn : p ∈ n.primeFactors) (qn : q ∈ n.primeFactors)
    (hp : p^(n.factorization p)%3=2) (hq : q^(n.factorization q)%3=2) : p=q := by
  by_contra ne
  let f := fun r : ℕ => 1+r^(n.factorization r)
  have hitP : 3 ∣ f p := by dsimp [f]; omega
  have hitQ : 3 ∣ f q := by dsimp [f]; omega
  have pair : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have divides := Finset.prod_dvd_prod_of_subset _ _ f pair
  rw [Finset.prod_pair ne] at divides
  have nine : 3^2 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (mul_dvd_mul hitP hitQ).trans divides
  have le := (threePrime.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp nine
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),zero_add] at le
  omega

/-- With at most one factor of three, a subproduct of full prime powers
congruent to one modulo three has every component congruent to one. -/
theorem components_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cap : n.factorization 3 ≤ 1) {T : Finset ℕ} (sub : T ⊆ n.primeFactors)
    (one : T.prod (fun p => p^n.factorization p) ≡ 1 [MOD 3]) :
    ∀ q ∈ T, q^n.factorization q ≡ 1 [MOD 3] := by
  let component := fun p : ℕ => p^(n.factorization p)
  have nonzero (p) (pm : p ∈ T) : ¬3 ∣ component p := by
    intro h
    have dv := Nat.mod_eq_zero_of_dvd (h.trans (Finset.dvd_prod_of_mem component pm))
    change T.prod component % 3=1 at one
    change T.prod component % 3=0 at dv
    omega
  intro q qm
  by_contra bad
  have qtwo : component q ≡ 2 [MOD 3] := by
    change component q % 3≠1 at bad
    change component q % 3=2
    have bound := Nat.mod_lt (component q) (by decide : 0<3)
    have h := nonzero q qm
    have := Nat.dvd_of_mod_eq_zero (m := component q) (n := 3)
    omega
  have rest : (T.erase q).prod component ≡ 1 [MOD 3] := by
    apply Nat.ModEq.prod_one
    intro p pm
    obtain ⟨diff,pB⟩ := Finset.mem_erase.mp pm
    have nz := nonzero p pB
    have notTwo : (component p)%3≠2 := fun h =>
      diff (unique_three_row hn (by omega) (sub pB) (sub qm) h qtwo)
    change component p % 3 = 1
    have bound := Nat.mod_lt (component p) (by decide : 0<3)
    have := Nat.dvd_of_mod_eq_zero (m := component p) (n := 3)
    omega
  have wrong := rest.mul qtwo
  rw [Finset.prod_erase_mul _ _ qm] at wrong
  exact (by decide : ¬ 1 ≡ 1*2 [MOD 3]) (one.symm.trans wrong)

/-- A single raised seed with residue two modulo three and odd excess
exponent cannot divide the even binary exponent. -/
theorem prime_not_dvd_exponent {n j r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rr : r%3=2) (even : Even (n.factorization 2))
    (odd : Odd j) (code : excessProduct n=r^j) (seedHit : r ∣ 2^(n.factorization 2)+1) :
    ¬r ∣ n.factorization 2 := by
  let a := n.factorization 2
  let B := 2^a+1
  let component := fun p : ℕ => p^(n.factorization p)
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have apos : 0<a := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two
  have Bpos : B≠0 := by simp [B]
  have Bmod : B%3=2 := OMA.CoprimeSeed.seed_mod_three even
  have Bodd : ¬ 2 ∣ B := by
    have d := dvd_pow_self 2 (n := a) apos.ne'
    dsimp [B]; omega
  have BD : B ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩
    simpa [B,a,add_comm] using Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) m
  have sub (p) (pm : p ∈ B.primeFactors) : p ∈ n.primeFactors := by
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
    apply Nat.mem_primeFactors.mpr
    refine ⟨pp, (pp.dvd_mul.mp (pd.trans BD)).resolve_left ?_,hn.2.ne'⟩
    intro h
    exact Bodd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h ▸ pd)
  have exponent (p) (pm : p ∈ B.primeFactors) :
      n.factorization p = B.factorization p + (if p=r then j else 0) := by
    have ne : p≠2 := by rintro rfl; exact Bodd (Nat.dvd_of_mem_primeFactors pm)
    have le := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd Bpos
      (Nat.dvd_of_mem_primeFactors pm)
    have e := component_valuation hn (sub p pm) ne
    change n.factorization p = max 1 (B.factorization p) + _ at e
    rwa [code,primePower rp,max_eq_right le] at e
  have mr : r ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,seedHit,Bpos⟩
  have product : B.primeFactors.prod component = B*r^j := by
    calc
      _ = B.primeFactors.prod (fun p => p^(B.factorization p) * (if p=r then r^j else 1)) := by
        apply Finset.prod_congr rfl
        intro p pm
        dsimp [component]
        rw [exponent p pm, pow_add]
        split_ifs with h <;> simp_all only [pow_zero]
      _ = B*r^j := by
        rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization Bpos,
          Finset.prod_ite_eq_of_mem' _ r (fun _ => r^j) mr]
  have one : B.primeFactors.prod component ≡ 1 [MOD 3] := by
    rw [product]
    exact ((show B ≡ 2 [MOD 3] from Bmod).mul (odd_twos_mod_three rr odd)).trans
      (by decide : 2*2 ≡ 1 [MOD 3])
  have no3 : ¬3 ∣ B := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  have cap := excess_valuation n 3 (by decide)
  change (excessProduct n).factorization 3 = n.factorization 3 - max 1 (B.factorization 3) at cap
  rw [code,primePower rp,if_neg (show 3≠r by intro h; subst r; contradiction), Nat.factorization_eq_zero_of_not_dvd no3] at cap
  obtain ⟨q,qp,qr,qd,qmiss,qodd⟩ := OMA.CoprimeSeed.witness a apos even
  suffices q=r by simpa [←this] using qmiss
  by_contra ne
  have qm : q ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,qd,Bpos⟩
  have eq := exponent q qm
  rw [if_neg ne,add_zero,Nat.factorization_def B qp] at eq
  have qtwo : component q ≡ 2 [MOD 3] := by
    dsimp [component]; rw [eq]; exact odd_twos_mod_three qr qodd
  have all := components_one hn (by omega) (fun _ h => sub _ h) one q qm
  exact (by decide : ¬ 1 ≡ 2 [MOD 3]) (all.symm.trans qtwo)

/-- For a single odd prime with residue two modulo three, the two possible
full exponents are determined by its excess and its base-two Fermat valuation. -/
theorem exact_prime_valuation {n j r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (ro : Odd r) (rr : r%3=2) (even : Even (n.factorization 2))
    (odd : Odd j) (code : excessProduct n=r^j) :
    n.factorization r = j + (if r ∣ 2^(n.factorization 2)+1
      then padicValNat r (2^(r-1)-1) else 1) := by
  have ne : r≠2 := by rintro rfl; exact (by decide : ¬Odd 2) ro
  have e := excess_valuation n r ne
  rw [code,Nat.factorization_pow_self rp] at e
  obtain ⟨k,hk⟩ := odd
  split_ifs with hit
  · have miss := prime_not_dvd_exponent hn rp rr even ⟨k,hk⟩ code hit
    have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
    have val := OMA.CoprimeSeed.seed_valuation rp ro pos hit
    rw [padicValNat.eq_zero_of_not_dvd miss,add_zero] at val
    have le := rp.factorization_pos_of_dvd (by positivity) hit
    rw [max_eq_right le, Nat.factorization_def (2^n.factorization 2+1) rp,val] at e
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hit] at e
    omega

/-- For five the Fermat valuation is one, so the exponent is the same
whether or not five divides the binary successor. -/
theorem exact_five_valuation {n j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (even : Even (n.factorization 2)) (odd : Odd j) (code : excessProduct n=5^j) :
    n.factorization 5=j+1 := by
  have h := exact_prime_valuation hn fivePrime (by decide) (by decide) even odd code
  have val : padicValNat 5 (2^(5-1)-1)=1 := by
    let _ : Fact (Nat.Prime 5) := ⟨fivePrime⟩
    change padicValNat 5 (5*3)=1
    rw [padicValNat.mul (by decide) (by decide),padicValNat.self fivePrime.one_lt,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 3), add_zero]
  rw [val,ite_self] at h
  exact h

theorem square_at_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (even : Even (n.factorization 2)) (code : excessProduct n=5) :
    n.factorization 5=2 := by
  exact exact_five_valuation (j:=1) hn even (by decide) (by simpa using code)

/-- Seven is never a seed. Its raised component 49 would send two
additional occurrences of five into the odd quotient. -/
theorem excess_ne_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : excessProduct n≠7 := by
  intro code
  let a := n.factorization 2
  let B := 2^a+1
  have no7all (k : ℕ) : 2^k%7=1 ∨ 2^k%7=2 ∨ 2^k%7=4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h | h | h <;> rw [h] <;> decide
  have no7 : ¬7 ∣ B := by have := no7all a; dsimp [B]; omega
  have seven : Nat.Prime 7 := by decide
  have e := excess_valuation n 7 (by decide)
  change (excessProduct n).factorization 7=n.factorization 7 - max 1 (B.factorization 7) at e
  rw [code,seven.factorization_self,Nat.factorization_eq_zero_of_not_dvd no7] at e
  have sq : n.factorization 7=2 := by omega
  have sm : 7 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨seven,?_,hn.2.ne'⟩
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at sq
    contradiction
  have tm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have incl : ({2,7} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have factors := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => 1+p^n.factorization p) incl
  rw [Finset.prod_pair (by decide : (2:ℕ)≠7),OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,sq] at factors
  have dvd : B*50 ∣ 2*n := by simpa [B,a,add_comm] using factors
  have nz : B≠0 := by simp [B]
  have le := (Nat.factorization_le_iff_dvd (mul_ne_zero nz (by decide))
    (mul_ne_zero (by decide) hn.2.ne')).mpr dvd 5
  rw [Nat.factorization_mul nz (by decide),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2),
    zero_add] at le
  have fifty : Nat.factorization 50 5=2 := by
    change (2*5^2).factorization 5=2
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 2),Nat.factorization_pow_self fivePrime]
  have limit := excess_valuation n 5 (by decide)
  change (excessProduct n).factorization 5=n.factorization 5-max 1 (B.factorization 5) at limit
  rw [code,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 7)] at limit
  omega

end OMA.EvenExcessFive
#print axioms OMA.EvenExcessFive.components_one
#print axioms OMA.EvenExcessFive.prime_not_dvd_exponent
#print axioms OMA.EvenExcessFive.exact_five_valuation
#print axioms OMA.EvenExcessFive.square_at_five
#print axioms OMA.EvenExcessFive.exact_prime_valuation
#print axioms OMA.EvenExcessFive.excess_ne_seven
