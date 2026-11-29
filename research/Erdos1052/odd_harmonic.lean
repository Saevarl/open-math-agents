import OMASourceMass
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-! The balance, leaf decomposition and small Mersenne bound are by @adammcarter.
OMASourceMass is built from source_mass.lean in this directory. -/
namespace OMA.OddHarmonic

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen mersenne_bound B_anti one_add_le_B two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (kernel_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd branch_none)

private def cap (withThree : Bool) (p : ℕ) : ℚ :=
  if p = 3 then (if withThree then 4/3 else 1)
  else if p = 7 then 64/51
  else if p = 13 then (14/13)*(104/102)
  else if p = 31 then 256/243
  else if p = 61 then (62/61)*(488/486)
  else ((p:ℚ)+1)/(p-1)

private theorem special {b p} (h : cap b p ≠ ((p:ℚ)+1)/(p-1)) :
    p=3 ∨ p=7 ∨ p=13 ∨ p=31 ∨ p=61 := by
  by_contra hn
  push Not at hn
  simp [cap,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2] at h

private theorem bounds {b : Bool} {p : ℕ} (hp : 2 ≤ p) (h3 : p=3 → b=true) :
    1+1/(p:ℚ) ≤ cap b p ∧ cap b p ≤ ((p:ℚ)+1)/(p-1) := by
  by_cases h : cap b p = ((p:ℚ)+1)/(p-1)
  · rw [h]; exact ⟨one_add_le_B hp,le_rfl⟩
  rcases special h with rfl | rfl | rfl | rfl | rfl
  · rw [h3 rfl]; norm_num [cap]
  all_goals norm_num [cap]

private theorem step_cut {c p T : ℕ} {three : Bool}
    (ht : 2 ≤ T) (big : T ≤ p) (bound : cap three p ≤ ((p:ℚ)+1)/(p-1))
    (num : (1+1/(c:ℚ))*(((T:ℚ)+1)/(T-1)) ≤ cap three c) :
    (1+1/(c:ℚ))*cap three p ≤ cap three c :=
  (mul_le_mul_of_nonneg_left (bound.trans (B_anti ht big)) (by positivity)).trans num

private theorem weight_step {b : Bool} {p c : ℕ} (prime : p.Prime) (odd : p%2=1)
    (mod3 : p=3 ∨ p%3=1) (allow : p=3 → b=true) (dvd : c ∣ p+1)
    (spec : cap b c ≠ ((c:ℚ)+1)/(c-1)) :
    (1+1/(c:ℚ))*cap b p ≤ cap b c := by
  have up := (bounds prime.two_le allow).2
  rcases special spec with rfl | rfl | rfl | rfl | rfl
  · omega
  · by_cases h : p=13
    · subst p; norm_num [cap]
    · apply step_cut (T := 55) (by decide) (by omega) up
      norm_num [cap]
  · have ne : p ≠ 25 := by rintro rfl; norm_num at prime
    apply step_cut (T := 103) (by decide) (by omega) up
    norm_num [cap]
  · by_cases h : p=61
    · subst p; norm_num [cap]
    · apply step_cut (T := 247) (by decide) (by omega) up
      norm_num [cap]
  · have ne : p ≠ 121 := by rintro rfl; norm_num at prime
    apply step_cut (T := 487) (by decide) (by omega) up
    norm_num [cap]

private noncomputable def pureBound (three : Bool) : ℝ := if three then 224/125 else 168/125

private noncomputable def cutSeven (s : Bool) : ℝ := if s then 51/64 else 1

private def SourceBudget (B : Finset ℕ) (D : ℝ) : Prop :=
  ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
    (∀ p ∈ T, 2 ∣ p+1 ∧ p%3=1 ∧ ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B) →
    (∀ p ∈ T, ∀ k : ℕ, p+1 ≠ 2^k) →
    ∏ p ∈ T, (((p:ℝ)+1)/(p-1)) ≤ D

private theorem leaf_bound {P B : Finset ℕ} {m K K' : ℕ} {three : Bool}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) {s : Bool} (skip : s=true → 7 ∉ P)
    (mod3 : ∀ p ∈ P, p=3 ∨ p%3=1) (ok3 : 3 ∈ P → three=true)
    (factors : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ B) (pos : 0 < K)
    (bal : (2^m+1)*K'*∏ p ∈ P, (p+1) = 2^(m+1)*K*∏ p ∈ P,p)
    {D : ℝ} (budget : SourceBudget B D) :
    (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*(pureBound three*cutSeven s*D) := by
  have hb {p : ℕ} (hp : p ∈ P) := bounds (b := three) (pr p hp).1.two_le
    (fun e ↦ ok3 (e ▸ hp))
  obtain ⟨L,sub,source,upper⟩ := master_gen pr factors pos bal (cap three)
    (fun _ hp ↦ hb hp) (fun p hp c _ hd _ hne ↦
      weight_step (pr p hp).1 (Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2))
        (mod3 p hp) (fun e ↦ ok3 (e ▸ hp)) hd hne)
  classical
  let isM := fun p : ℕ ↦ ∃ k : ℕ, p+1=2^k
  let M := L.filter isM
  let T := L.filter (fun p ↦ ¬isM p)
  have ms {p} (hp : p ∈ M) : p ∈ L := (Finset.mem_filter.mp hp).1
  have ts {p} (hp : p ∈ T) : p ∈ L := (Finset.mem_filter.mp hp).1
  let w := fun p : ℕ ↦ if s=true ∧ p=7 then (1:ℚ) else cap three p
  have weq (p : ℕ) (hp : p ∈ M) : w p = cap three p := by
    apply if_neg
    rintro ⟨hs,rfl⟩
    exact skip hs (sub (ms hp))
  have mp := mersenne_bound w M (fun p hp ↦ (pr p (sub (ms hp))).1)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
    (fun p hp ↦ by rw [weq p hp]; exact
      ⟨lt_of_lt_of_le (by positivity) (hb (sub (ms hp))).1,(hb (sub (ms hp))).2⟩)
    (by cases three <;> cases s <;> norm_num [w,cap])
  rw [Finset.prod_congr rfl weq] at mp
  have mup : (∏ p ∈ M, cap three p : ℚ) ≤
      (if three then 224/125 else 168/125)*(if s then 51/64 else 1) := by
    apply mp.trans
    cases three <;> cases s <;> norm_num [w,cap]
  have tu := budget T (fun p hp ↦ (pr p (sub (ts hp))).1)
    (fun p hp ↦ by
      have pm := pr p (sub (ts hp))
      have odd := Nat.odd_iff.mp (pm.1.odd_of_ne_two pm.2)
      have diff : p≠3 := by
        rintro rfl
        exact (Finset.mem_filter.mp hp).2 ⟨2,rfl⟩
      exact ⟨by omega,(mod3 p (sub (ts hp))).resolve_left diff,source p (ts hp)⟩)
    (fun _ hp k he ↦ (Finset.mem_filter.mp hp).2 ⟨k,he⟩)
  have tup : ∏ p ∈ T, ((cap three p:ℚ):ℝ) ≤ D := by
    apply le_trans _ tu
    apply Finset.prod_le_prod
    · intro p hp
      exact_mod_cast (le_trans (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ)) (hb (sub (ts hp))).1)
    · intro p hp
      exact_mod_cast (hb (sub (ts hp))).2
  have mreal : ∏ p ∈ M, ((cap three p:ℚ):ℝ) ≤ pureBound three*cutSeven s := by
    have mr := (Rat.cast_le (K := ℝ)).mpr mup
    cases three <;> cases s <;> norm_num [pureBound,cutSeven,Rat.cast_prod] at mr ⊢ <;> exact mr
  have split := Finset.prod_filter_mul_prod_filter_not L isM (fun p ↦ ((cap three p:ℚ):ℝ))
  have lp : ∏ p ∈ L, ((cap three p:ℚ):ℝ) ≤ pureBound three*cutSeven s*D := by
    rw [←split]
    apply mul_le_mul mreal tup
    · apply Finset.prod_nonneg
      intro p hp
      exact_mod_cast (le_trans (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ)) (hb (sub (ts hp))).1)
    · cases three <;> cases s <;> norm_num [pureBound,cutSeven]
  have u : (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*∏ p ∈ L, ((cap three p:ℚ):ℝ) := by
    have ur := (Rat.cast_le (K := ℝ)).mpr upper
    push_cast at ur
    exact ur
  exact u.trans (mul_le_mul_of_nonneg_left lp (by positivity))

/-- The distinct odd primes dividing n to exponent at least two. -/
def bases (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p ↦ 2 ≤ n.factorization p)

noncomputable def harmonic (n : ℕ) : ℝ := ∑ p ∈ bases n, (p:ℝ)⁻¹

private theorem bases_spec {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    p ∈ bases n ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n := by
  simp only [bases,Finset.mem_filter,Finset.mem_erase,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h2,pr,_,_⟩,e⟩
    exact ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩
  · rintro ⟨pr,h2,hd⟩
    exact ⟨⟨h2,pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hd,hn⟩,
      (pr.pow_dvd_iff_le_factorization hn).mp hd⟩

private theorem simple_outside {n p : ℕ} (hn : n≠0) (hp : p ∈ n.primeFactors) (h2 : p≠2)
    (out : p ∉ bases n) : n.factorization p = 1 := by
  have h0 := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have h1 : ¬ 2 ≤ n.factorization p := fun he ↦ out (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,hp⟩,he⟩)
  omega

private theorem unitary_estimate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three s : Bool}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (b3 : 3 ∉ bases n) (skip : s=true → 7 ∈ bases n) {D : ℝ} (db : SourceBudget (bases n) D) :
    (2:ℝ) ≤ (1+1/(2:ℝ)^n.factorization 2)*
      (∏ p ∈ bases n, (1+((p:ℝ)^n.factorization p)⁻¹))*(pureBound three*cutSeven s*D) := by
  classical
  let B := bases n
  let P := (n.primeFactors.erase 2).filter (fun p ↦ p ∉ B)
  have hn := h.2.ne'
  have spec := bases_spec hn
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p≠2 := by
    have mem := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase mem),Finset.ne_of_mem_erase mem⟩
  have bp (p : ℕ) (hp : p ∈ B) := ((spec p).mp hp).1
  have mod3 (p : ℕ) (hp : p ∈ P) : p=3 ∨ p%3=1 := by
    have pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
    have he := simple_outside hn pf (pr p hp).2 (Finset.mem_filter.mp hp).2
    rcases mode with ⟨_,odd⟩ | ⟨_,noThree⟩
    · have hd : 3 ∣ n := by
        by_contra noThree
        have even := (branch_none h spec noThree).1
        omega
      have pf3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hn⟩
      have f3 := simple_outside hn pf3 (by decide) b3
      have m := (branch_odd h spec f3 odd).2.1 p pf (pr p hp).2 he
      by_cases z : p%3=0
      · left
        exact ((Nat.dvd_prime (pr p hp).1).mp (Nat.dvd_of_mod_eq_zero z)).resolve_left (by decide) |>.symm
      · right; omega
    · exact Or.inr ((branch_none h spec noThree).2.2.1 p pf (pr p hp).2 he)
  have ok3 : 3 ∈ P → three=true := by
    intro hp
    rcases mode with ⟨rfl,_⟩ | ⟨_,hd⟩
    · rfl
    · exact (hd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))).elim
  let K := ∏ p ∈ B, p^n.factorization p
  let K' := ∏ p ∈ B, (1+p^n.factorization p)
  have eqB : (n.primeFactors.erase 2).filter (fun p ↦ p ∈ B) = B := by
    ext p
    exact ⟨fun hp ↦ (Finset.mem_filter.mp hp).2,
      fun hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hp⟩⟩
  have bal := kernel_balance (N := B) h (two_dvd_of_isUnitaryPerfect h)
    (fun _ hp h2 out ↦ simple_outside hn hp h2 out)
  rw [eqB] at bal
  have factors (c : ℕ) (hc : c.Prime) (hd : c ∣ K) : c ∈ B := by
    obtain ⟨p,hp,hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hc (bp p hp)).mp (hc.dvd_of_dvd_pow hcp)]
  have pos : 0 < K := Finset.prod_pos (fun p hp ↦ pow_pos (bp p hp).pos _)
  have core := leaf_bound (P := P) (K' := K') pr
    (fun hs hp ↦ (Finset.mem_filter.mp hp).2 (skip hs)) mod3 ok3 factors pos bal db
  have ratio : (K':ℝ)/K = ∏ p ∈ B, (1+((p:ℝ)^n.factorization p)⁻¹) := by
    dsimp [K,K']
    push_cast
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : (0:ℝ)<p := by exact_mod_cast (bp p hp).pos
    field_simp; ring
  rwa [ratio] at core

private theorem unitary_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three : Bool}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (b3 : 3 ∉ bases n) (small : harmonic n < 3/7) :
    (2:ℝ) ≤ (1+1/(2:ℝ)^n.factorization 2)*pureBound three /
      ((1+harmonic n)*(1-7*harmonic n/3)) := by
  have bp (p : ℕ) (hp : p ∈ bases n) := ((bases_spec h.2.ne' p).mp hp).1
  have core := unitary_estimate (s := false) h mode b3 (by simp)
    (D := (1-harmonic n)/(1-7*harmonic n/3))
    (fun T tp src nm ↦ OMA.SourceMass.nonMersenne_path_product b3 bp
      (fun p hp ↦ (tp p hp).one_lt) src nm (H := harmonic n) rfl small)
  simp [cutSeven] at core
  have budget := OMA.SourceMass.repeated_power_product (B := bases n) (e := n.factorization)
    bp (fun _ hp ↦ (Finset.mem_filter.mp hp).2) (H := harmonic n) rfl (by linarith)
  have hnH : 0 ≤ harmonic n := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have posU : 0 ≤ pureBound three := by cases three <;> norm_num [pureBound]
  have posF : 0 ≤ (1-harmonic n)/(1-7*harmonic n/3) := div_nonneg (by linarith) (by linarith)
  apply core.trans
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget (by positivity))
    (mul_nonneg posU posF))
  apply le_of_eq
  rw [show 1-harmonic n^2=(1-harmonic n)*(1+harmonic n) by ring]
  field_simp [show 1-harmonic n≠0 by linarith,show 1+harmonic n≠0 by linarith,
    show 1-7*harmonic n/3≠0 by linarith]

private theorem barrier {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three : Bool}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (hk : k ≤ padicValNat 2 n) {t : ℝ} (low : t < 1/3)
    (compare : (1+1/(2:ℝ)^k)*pureBound three < 2*((1+t)*(1-7*t/3))) :
    t < harmonic n := by
  by_contra! small
  have nonneg : 0 ≤ harmonic n := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have b3 : 3 ∉ bases n := by
    intro mem
    have member : (3:ℝ)⁻¹ ≤ harmonic n := Finset.single_le_sum
      (fun (i : ℕ) _ ↦ (show (0:ℝ) ≤ (i:ℝ)⁻¹ by positivity)) mem
    norm_num at member
    linarith
  have u := unitary_bound h mode b3 (by linarith)
  have pos : 0 < (1+harmonic n)*(1-7*harmonic n/3) := mul_pos (by linarith) (by linarith)
  have lhs := (le_div_iff₀ pos).mp u
  have mono : (1+t)*(1-7*t/3) ≤ (1+harmonic n)*(1-7*harmonic n/3) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 4+7*(t+harmonic n) by linarith)]
  rw [←Nat.factorization_def n Nat.prime_two] at hk
  have hk' := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^k)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  have up := mul_le_mul_of_nonneg_right (add_le_add_left hk' 1)
    (show 0 ≤ pureBound three by cases three <;> norm_num [pureBound])
  linarith

theorem odd_at_seven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (large : 7 ≤ padicValNat 2 n) :
    1/16 < harmonic n :=
  barrier (three := true) h (Or.inl ⟨rfl,odd⟩) large (by norm_num) (by norm_num [pureBound])

theorem odd_at_nine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (large : 9 ≤ padicValNat 2 n) :
    1/15 < harmonic n :=
  barrier (three := true) h (Or.inl ⟨rfl,odd⟩) large (by norm_num) (by norm_num [pureBound])

theorem odd_at_eleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (large : 11 ≤ padicValNat 2 n) :
    2/29 < harmonic n :=
  barrier (three := true) h (Or.inl ⟨rfl,odd⟩) large (by norm_num) (by norm_num [pureBound])

theorem missing_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (absent : ¬3 ∣ n) :
    5/27 < harmonic n := by
  have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound
    h (bases_spec h.2.ne') absent
  exact barrier (three := false) h (Or.inr ⟨rfl,absent⟩) (k := 10) (by omega)
    (by norm_num) (by norm_num [pureBound])


open OMA.SourceMass (euler reciprocal twisted)

private noncomputable def coefficient (C : Finset ℕ) : ℝ :=
  euler C reciprocal + (1/3:ℝ)*euler C twisted

private noncomputable def squareProduct (C : Finset ℕ) : ℝ :=
  ∏ p ∈ C, (1+((p:ℝ)^2)⁻¹)

private noncomputable def allowance (C : Finset ℕ) (d : ℝ) : ℝ :=
  coefficient C/(1-d) - 4/3 - (if 5 ∈ C then 1/25 else 0)

/-- An explicit inequality involving only the selected repeated bases and d
forces the reciprocal mass outside those bases to exceed d. -/
private theorem residual_certificate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) {C : Finset ℕ} (sub : C ⊆ bases n) {d : ℝ}
    (hd : d < 1) (coeff : 0 ≤ coefficient C) (gap : allowance C d < 1)
    (cert : (1+1/(2:ℝ)^10)*(squareProduct C*(1-d^2)⁻¹)*
      ((168/125)*cutSeven (decide (7 ∈ C))*(1-allowance C d)⁻¹) < 2) :
    d < ∑ q ∈ bases n \ C, (q:ℝ)⁻¹ := by
  by_contra! le
  let T := ∑ q ∈ bases n \ C, (q:ℝ)⁻¹
  change T ≤ d at le
  have tpos : 0 ≤ T := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have tsmall : T < 1 := le.trans_lt hd
  have bp (p : ℕ) (hp : p ∈ bases n) := ((bases_spec h.2.ne' p).mp hp).1
  have b3 : 3 ∉ bases n := fun hp ↦ absent (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
  have db : SourceBudget (bases n) (1-allowance C d)⁻¹ := by
    intro L pr src nm
    apply OMA.SourceMass.path_cap_of_mass (fun p hp ↦ (pr p hp).one_lt) _ gap
    have m := OMA.SourceMass.prime_source_mass b3 pr src nm
    have bound := OMA.SourceMass.split_euler sub bp (T := T) rfl tsmall
    change _ ≤ coefficient C / (1-T) at bound
    have up := div_le_div_of_nonneg_left coeff (show 0 < 1-d by linarith)
      (show 1-d ≤ 1-T by linarith)
    have cut : (if 5 ∈ C then (1/25:ℝ) else 0) ≤ (if 5 ∈ bases n then 1/25 else 0) := by
      by_cases h5 : 5 ∈ C
      · simp [h5,sub h5]
      · simp [h5]; split <;> norm_num
    unfold allowance
    linarith
  have core := unitary_estimate (three := false) (s := decide (7 ∈ C)) h (Or.inr ⟨rfl,absent⟩)
    b3 (fun hs ↦ sub (of_decide_eq_true hs)) db
  have bnd := OMA.SourceMass.split_repeated_product sub (e := n.factorization) bp
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2) (T := T) rfl tsmall
  have posD : 0 < 1-d^2 := by nlinarith [mul_pos (show 0 < 1-d by linarith) (show 0 < 1+d by linarith)]
  have sq : T^2 ≤ d^2 := pow_le_pow_left₀ tpos le 2
  have major : ∏ q ∈ bases n, (1+((q:ℝ)^n.factorization q)⁻¹) ≤ squareProduct C*(1-d^2)⁻¹ :=
    bnd.trans (mul_le_mul_of_nonneg_left (inv_anti₀ posD (by linarith)) (by positivity))
  have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound
    h (bases_spec h.2.ne') absent
  rw [←Nat.factorization_def n Nat.prime_two] at ha
  have pa := one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^10)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 10 ≤ n.factorization 2 by omega))
  have pu : 0 ≤ (168/125:ℝ)*cutSeven (decide (7 ∈ C))*(1-allowance C d)⁻¹ := by
    unfold cutSeven
    split <;> apply mul_nonneg (by norm_num) (inv_nonneg.mpr (by linarith))
  change 2 ≤ _ * _ * ((168/125)*cutSeven (decide (7 ∈ C))*(1-allowance C d)⁻¹) at core
  have total := core.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (add_le_add_right pa 1) major (by positivity) (by positivity)) pu)
  exact (not_lt_of_ge total) cert


private theorem small_base {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (absent : ¬3 ∣ n)
    (mem : q ∈ bases n) (small : q < 24) : q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 ∨ q=23 := by
  obtain ⟨pr,h2,hd⟩ := (bases_spec h.2.ne' _).mp mem
  have h3 : q ≠ 3 := by rintro rfl; exact absent ((by decide : 3 ∣ 3^2).trans hd)
  interval_cases q <;> norm_num at *

theorem missing_three_erase_one {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (mem : q ∈ bases n) :
    1/20 < ∑ r ∈ (bases n).erase q, (r:ℝ)⁻¹ := by
  by_cases big : 8 ≤ q
  · have ub : (q:ℝ)⁻¹ ≤ (8:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast big)
    have total := Finset.sum_erase_add (s := bases n) (fun r : ℕ ↦ (r:ℝ)⁻¹) mem
    have old := missing_three h absent
    change 5/27 < ∑ r ∈ bases n, (r:ℝ)⁻¹ at old
    linarith
  · have cl := small_base h absent mem (by omega)
    have sub : ({q} : Finset ℕ) ⊆ bases n := Finset.singleton_subset_iff.mpr mem
    rw [← Finset.sdiff_singleton_eq_erase]
    apply residual_certificate h absent sub (by norm_num)
    all_goals have cases : q=5 ∨ q=7 := by omega
    all_goals rcases cases with rfl | rfl <;> norm_num [allowance, coefficient, squareProduct, cutSeven, euler, reciprocal, twisted, OMA.SourceMass.signThree, Finset.filter_insert, Finset.filter_singleton, Finset.prod_insert]

set_option maxHeartbeats 2000000 in
theorem missing_three_erase_two {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (pm : p ∈ bases n) (qm : q ∈ bases n) (lt : p < q) :
    1/128 < ∑ r ∈ bases n \ {p,q}, (r:ℝ)⁻¹ := by
  by_cases big : 24 ≤ q
  · have ub : (q:ℝ)⁻¹ ≤ (24:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast big)
    have qm' : q ∈ (bases n).erase p := Finset.mem_erase.mpr ⟨lt.ne',qm⟩
    have total := Finset.sum_erase_add (s := (bases n).erase p) (fun r : ℕ ↦ (r:ℝ)⁻¹) qm'
    have old := missing_three_erase_one h absent pm
    rw [Finset.pair_comm, Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase]
    linarith
  · have sub : ({p,q} : Finset ℕ) ⊆ bases n := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr qm)
    have cp := small_base h absent pm (by omega)
    have cq := small_base h absent qm (by omega)
    rcases cp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases cq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | omega | (apply residual_certificate h absent sub (by norm_num) <;> norm_num [allowance, coefficient, squareProduct, cutSeven, euler, reciprocal, twisted, OMA.SourceMass.signThree, Finset.filter_insert, Finset.filter_singleton, Finset.prod_insert])


private theorem least_from_mass {S : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (pr : ∀ p ∈ S, p.Prime) (mass : (a:ℝ)/b < ∑ p ∈ S, (p:ℝ)⁻¹) :
    ∃ q ∈ S, (∀ p ∈ S, q ≤ p) ∧ a*q < b*S.card := by
  have ne : S.Nonempty := by
    by_contra! empty
    simp [empty] at mass
    have pos : 0 < (a:ℝ)/b := by positivity
    linarith
  let q := S.min' ne
  have mem := S.min'_mem ne
  have pos : (0:ℝ) < q := by exact_mod_cast (pr q mem).pos
  have least : ∀ p ∈ S, q ≤ p := fun p hp ↦ S.min'_le p hp
  have ub : (∑ p ∈ S, (p:ℝ)⁻¹) ≤ (S.card:ℝ)/q := by
    calc
      _ ≤ ∑ _p ∈ S, (q:ℝ)⁻¹ := Finset.sum_le_sum fun p hp ↦
        inv_anti₀ pos (by exact_mod_cast least p hp)
      _ = _ := by simp [div_eq_mul_inv]
  have low := (div_lt_div_iff₀ (show (0:ℝ)<b by positivity) pos).mp (mass.trans_le ub)
  exact ⟨q,mem,least,by exact_mod_cast (by linarith : (a:ℝ)*q < b*S.card)⟩

/-- The first three repeated odd primes lie in finite ranges at every fixed
repeated-base count, including when 5 divides the unitary perfect number. -/
theorem missing_three_first_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (absent : ¬3 ∣ n) :
    ∃ p ∈ bases n, ∃ q ∈ bases n, ∃ r ∈ bases n, p < q ∧ q < r ∧
      (∀ t ∈ bases n, p ≤ t) ∧ (∀ t ∈ (bases n).erase p, q ≤ t) ∧
      (∀ t ∈ bases n \ {p,q}, r ≤ t) ∧ 5*p < 27*(bases n).card ∧
      q < 20*((bases n).card-1) ∧ r < 128*((bases n).card-2) := by
  have pr (p : ℕ) (hp : p ∈ bases n) := ((bases_spec h.2.ne' p).mp hp).1
  obtain ⟨p,pm,minp,pb⟩ := least_from_mass (a := 5) (b := 27) (by decide) (by decide)
    pr (missing_three h absent)
  obtain ⟨q,qm,minq,qb⟩ := least_from_mass (S := (bases n).erase p) (a := 1) (b := 20) (by decide) (by decide)
    (fun x hx ↦ pr x (Finset.mem_of_mem_erase hx)) (by simpa using missing_three_erase_one h absent pm)
  have qo := Finset.mem_erase.mp qm
  have pq := lt_of_le_of_ne (minp q qo.2) (Ne.symm qo.1)
  obtain ⟨r,rm,minr,rb⟩ := least_from_mass (S := bases n \ {p,q}) (a := 1) (b := 128) (by decide) (by decide)
    (fun x hx ↦ pr x (Finset.mem_sdiff.mp hx).1) (by simpa using missing_three_erase_two h absent pm qo.2 pq)
  have ro := Finset.mem_sdiff.mp rm
  have neq : r ≠ p ∧ r ≠ q := by simpa using ro.2
  have qr := lt_of_le_of_ne (minq r (Finset.mem_erase.mpr ⟨neq.1,ro.1⟩)) (Ne.symm neq.2)
  have ct : (bases n \ {p,q}).card = (bases n).card-2 := by
    rw [Finset.pair_comm,Finset.sdiff_insert,Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem qm,Finset.card_erase_of_mem pm]
    omega
  rw [one_mul,Finset.card_erase_of_mem pm] at qb
  rw [one_mul,ct] at rb
  exact ⟨p,pm,q,qo.2,r,ro.1,pq,qr,minp,minq,minr,pb,qb,rb⟩

end OMA.OddHarmonic

#print axioms OMA.OddHarmonic.odd_at_seven
#print axioms OMA.OddHarmonic.odd_at_nine
#print axioms OMA.OddHarmonic.odd_at_eleven
#print axioms OMA.OddHarmonic.missing_three

#print axioms OMA.OddHarmonic.missing_three_erase_one
#print axioms OMA.OddHarmonic.missing_three_erase_two

#print axioms OMA.OddHarmonic.missing_three_first_three
