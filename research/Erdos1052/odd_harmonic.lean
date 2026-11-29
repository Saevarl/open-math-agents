import OMAOddPathWeights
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

noncomputable def cutSeven (s : Bool) : ℝ := if s then 51/64 else 1

private def WeightedBudget (B : Finset ℕ) (w : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∉ B) →
    (∀ p ∈ T, 2 ∣ p+1 ∧ p%3=1 ∧ ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B) →
    (∀ p ∈ T, ∀ k : ℕ, p+1 ≠ 2^k) → ∏ p ∈ T, w p ≤ D

private def SourceBudget (B : Finset ℕ) (D : ℝ) : Prop :=
  WeightedBudget B (fun p ↦ ((p:ℝ)+1)/(p-1)) D

private theorem leaf_bound {P B : Finset ℕ} {m K K' : ℕ} {three : Bool}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) {s : Bool} (skip : s=true → 7 ∉ P)
    (mod3 : ∀ p ∈ P, p=3 ∨ p%3=1) (ok3 : 3 ∈ P → three=true)
    (factors : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ B) (pos : 0 < K)
    (bal : (2^m+1)*K'*∏ p ∈ P, (p+1) = 2^(m+1)*K*∏ p ∈ P,p)
    (dis : ∀ p ∈ P, p ∉ B) {live : ℕ → Bool} (cover : ∀ p, p.Prime → live p = true) (d : ℕ)
    {D : ℝ} (budget : WeightedBudget B (fun p ↦ (OMA.OddPathWeights.weight live d p : ℝ)) D) :
    (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*(pureBound three*cutSeven s*D) := by
  have hb {p : ℕ} (hp : p ∈ P) := bounds (b := three) (pr p hp).1.two_le
    (fun e ↦ ok3 (e ▸ hp))
  let v := fun p ↦ min (cap three p) (OMA.OddPathWeights.weight live d p)
  have vlo (p : ℕ) (hp : p ∈ P) : 1+1/(p:ℚ) ≤ v p := le_min (hb hp).1
    (OMA.OddPathWeights.lower _ _ (pr p hp).1.two_le)
  have vpos (p : ℕ) (hp : p ∈ P) : (0:ℝ) ≤ (v p : ℚ) := by
    exact_mod_cast (le_trans (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ)) (vlo p hp))
  obtain ⟨L,sub,source,upper⟩ := master_gen pr factors pos bal v
    (fun p hp ↦ ⟨vlo p hp,(min_le_left ..).trans (hb hp).2⟩) (by
      intro p hp c hc hd _ _
      apply le_min
      · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity))
        by_cases eq : cap three c = ((c:ℚ)+1)/(c-1)
        · rw [eq]
          exact (mul_le_mul_of_nonneg_left (hb hp).2 (by positivity)).trans
            (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_step (pr c hc).1.two_le
              (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
                (pr c hc).1 (pr c hc).2 (pr p hp).1 (pr p hp).2 hd))
        · exact weight_step (pr p hp).1 (Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2))
            (mod3 p hp) (fun e ↦ ok3 (e ▸ hp)) hd eq
      · exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans
          (OMA.OddPathWeights.continuation_of_dvd cover d (pr c hc).1 (pr c hc).2
            (pr p hp).1 (pr p hp).2 (mod3 c hc) (mod3 p hp) hd))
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
  have tu := budget T (fun p hp ↦ (pr p (sub (ts hp))).1) (fun p hp ↦ dis p (sub (ts hp)))
    (fun p hp ↦ by
      have pm := pr p (sub (ts hp))
      have odd := Nat.odd_iff.mp (pm.1.odd_of_ne_two pm.2)
      have diff : p≠3 := by
        rintro rfl
        exact (Finset.mem_filter.mp hp).2 ⟨2,rfl⟩
      exact ⟨by omega,(mod3 p (sub (ts hp))).resolve_left diff,source p (ts hp)⟩)
    (fun _ hp k he ↦ (Finset.mem_filter.mp hp).2 ⟨k,he⟩)
  have tup : ∏ p ∈ T, ((v p:ℚ):ℝ) ≤ D := by
    apply le_trans _ tu
    exact Finset.prod_le_prod (fun p hp ↦ vpos p (sub (ts hp))) (fun p hp ↦ by exact_mod_cast min_le_right _ _)
  have mreal : ∏ p ∈ M, ((v p:ℚ):ℝ) ≤ pureBound three*cutSeven s := by
    apply le_trans (Finset.prod_le_prod (g := fun p ↦ ((cap three p:ℚ):ℝ))
      (fun p hp ↦ vpos p (sub (ms hp))) (fun _ _ ↦ by exact_mod_cast min_le_left _ _))
    have mr := (Rat.cast_le (K := ℝ)).mpr mup
    cases three <;> cases s <;> norm_num [pureBound,cutSeven,Rat.cast_prod] at mr ⊢ <;> exact mr
  have split := Finset.prod_filter_mul_prod_filter_not L isM (fun p ↦ ((v p:ℚ):ℝ))
  have lp : ∏ p ∈ L, ((v p:ℚ):ℝ) ≤ pureBound three*cutSeven s*D := by
    rw [←split]
    apply mul_le_mul mreal tup (Finset.prod_nonneg fun p hp ↦ vpos p (sub (ts hp)))
    cases three <;> cases s <;> norm_num [pureBound,cutSeven]
  have u : (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*∏ p ∈ L, ((v p:ℚ):ℝ) := by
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

private theorem unitary_weighted_estimate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three s : Bool}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (b3 : 3 ∉ bases n) (skip : s=true → 7 ∈ bases n) {live : ℕ → Bool}
    (cover : ∀ p, p.Prime → live p = true) (d : ℕ) {D : ℝ}
    (db : WeightedBudget (bases n) (fun p ↦ (OMA.OddPathWeights.weight live d p : ℝ)) D) :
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
    (fun hs hp ↦ (Finset.mem_filter.mp hp).2 (skip hs)) mod3 ok3 factors pos bal
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2) cover d db
  have ratio : (K':ℝ)/K = ∏ p ∈ B, (1+((p:ℝ)^n.factorization p)⁻¹) := by
    dsimp [K,K']
    push_cast
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : (0:ℝ)<p := by exact_mod_cast (bp p hp).pos
    field_simp; ring
  rwa [ratio] at core

private theorem unitary_estimate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three s : Bool}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (b3 : 3 ∉ bases n) (skip : s=true → 7 ∈ bases n) {D : ℝ} (db : SourceBudget (bases n) D) :
    (2:ℝ) ≤ (1+1/(2:ℝ)^n.factorization 2)*
      (∏ p ∈ bases n, (1+((p:ℝ)^n.factorization p)⁻¹))*(pureBound three*cutSeven s*D) := by
  apply unitary_weighted_estimate (live := fun _ ↦ true) h mode b3 skip (by simp) 0
  intro T pr dis src nm
  simpa [OMA.OddPathWeights.weight,OMA.OddPathWeights.basic,Rat.cast_div] using db T pr dis src nm

private theorem unitary_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three : Bool}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (b3 : 3 ∉ bases n) (small : harmonic n < 3/7) :
    (2:ℝ) ≤ (1+1/(2:ℝ)^n.factorization 2)*pureBound three /
      ((1+harmonic n)*(1-7*harmonic n/3)) := by
  have bp (p : ℕ) (hp : p ∈ bases n) := ((bases_spec h.2.ne' p).mp hp).1
  have core := unitary_estimate (s := false) h mode b3 (by simp)
    (D := (1-harmonic n)/(1-7*harmonic n/3))
    (fun T tp _ src nm ↦ OMA.SourceMass.nonMersenne_path_product b3 bp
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

noncomputable def coefficient (C : Finset ℕ) : ℝ :=
  euler C reciprocal + (1/3:ℝ)*euler C twisted

noncomputable def squareProduct (C : Finset ℕ) : ℝ :=
  ∏ p ∈ C, (1+((p:ℝ)^2)⁻¹)

private noncomputable def allowance (C : Finset ℕ) (d : ℝ) : ℝ :=
  coefficient C/(1-d) - 4/3 - OMA.SourceMass.credit C

private theorem budget_barrier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {three : Bool} {k : ℕ}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (b3 : 3 ∉ bases n) (hk : k ≤ padicValNat 2 n) {C : Finset ℕ} (sub : C ⊆ bases n) {d : ℝ}
    (hd : d < 1) {live : ℕ → Bool} (cover : ∀ p, p.Prime → live p = true)
    (depth : ℕ) {D : ℝ} (pos : 0 ≤ D)
    (weightBound : (∑ p ∈ bases n \ C, (p:ℝ)⁻¹) ≤ d →
      WeightedBudget (bases n) (fun p ↦ (OMA.OddPathWeights.weight live depth p : ℝ)) D)
    (cert : (1+1/(2:ℝ)^k)*(squareProduct C*(1-d^2)⁻¹)*
      (pureBound three*cutSeven (decide (7 ∈ C))*D) < 2) :
    d < ∑ q ∈ bases n \ C, (q:ℝ)⁻¹ := by
  by_contra! le
  let T := ∑ q ∈ bases n \ C, (q:ℝ)⁻¹
  change T ≤ d at le
  have tpos : 0 ≤ T := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have tsmall : T < 1 := le.trans_lt hd
  have bp (p : ℕ) (hp : p ∈ bases n) := ((bases_spec h.2.ne' p).mp hp).1
  have core := unitary_weighted_estimate (s := decide (7 ∈ C)) h mode
    b3 (fun hs ↦ sub (of_decide_eq_true hs)) cover depth (weightBound le)
  have bnd := OMA.SourceMass.split_repeated_product sub (e := n.factorization) bp
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2) (T := T) rfl tsmall
  have posD : 0 < 1-d^2 := by nlinarith [mul_pos (show 0 < 1-d by linarith) (show 0 < 1+d by linarith)]
  have sq : T^2 ≤ d^2 := pow_le_pow_left₀ tpos le 2
  have major : ∏ q ∈ bases n, (1+((q:ℝ)^n.factorization q)⁻¹) ≤ squareProduct C*(1-d^2)⁻¹ :=
    bnd.trans (mul_le_mul_of_nonneg_left (inv_anti₀ posD (by linarith)) (by positivity))
  rw [←Nat.factorization_def n Nat.prime_two] at hk
  have pa := one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^k)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  have pu : 0 ≤ pureBound three*cutSeven (decide (7 ∈ C))*D := by
    apply mul_nonneg _ pos
    cases three <;> unfold cutSeven <;> split <;> norm_num [pureBound]
  change 2 ≤ _ * _ * (pureBound three*cutSeven (decide (7 ∈ C))*D) at core
  have total := core.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (add_le_add_right pa 1) major (by positivity) (by positivity)) pu)
  exact (not_lt_of_ge total) cert


/-- An explicit inequality involving only the selected repeated bases and d
forces the reciprocal mass outside those bases to exceed d. -/
private theorem mode_certificate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {three : Bool} {k : ℕ}
    (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
    (b3 : 3 ∉ bases n) (hk : k ≤ padicValNat 2 n) {C : Finset ℕ} (sub : C ⊆ bases n) {d : ℝ}
    (hd : d < 1) (coeff : 0 ≤ coefficient C) (gap : allowance C d < 1)
    (cert : (1+1/(2:ℝ)^k)*(squareProduct C*(1-d^2)⁻¹)*
      (pureBound three*cutSeven (decide (7 ∈ C))*(1-allowance C d)⁻¹) < 2) :
    d < ∑ q ∈ bases n \ C, (q:ℝ)⁻¹ := by
  apply budget_barrier h mode b3 hk sub hd (live := fun _ ↦ true) (by simp) 0
    (inv_nonneg.mpr (by linarith)) _ cert
  intro le L pr dis src nm
  let T := ∑ q ∈ bases n \ C, (q:ℝ)⁻¹
  have tsmall : T < 1 := le.trans_lt hd
  have bp (p : ℕ) (hp : p ∈ bases n) := ((bases_spec h.2.ne' p).mp hp).1
  simp only [OMA.OddPathWeights.weight,OMA.OddPathWeights.basic,Rat.cast_div,Rat.cast_add,
    Rat.cast_sub,Rat.cast_one,Rat.cast_natCast]
  apply OMA.SourceMass.path_cap_of_mass (fun p hp ↦ (pr p hp).one_lt) _ gap
  have m := OMA.SourceMass.credited_source_mass b3 sub pr src nm
  have bound := OMA.SourceMass.split_euler sub bp (T := T) rfl tsmall
  change _ ≤ coefficient C / (1-T) at bound
  have up := div_le_div_of_nonneg_left coeff (show 0 < 1-d by linarith)
      (show 1-d ≤ 1-T by linarith)
  unfold allowance
  linarith

private theorem residual_certificate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) {C : Finset ℕ} (sub : C ⊆ bases n) {d : ℝ}
    (hd : d < 1) (coeff : 0 ≤ coefficient C) (gap : allowance C d < 1)
    (cert : (1+1/(2:ℝ)^10)*(squareProduct C*(1-d^2)⁻¹)*
      ((168/125)*cutSeven (decide (7 ∈ C))*(1-allowance C d)⁻¹) < 2) :
    d < ∑ q ∈ bases n \ C, (q:ℝ)⁻¹ := by
  have b3 : 3 ∉ bases n := fun hp ↦ absent (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
  have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound
    h (bases_spec h.2.ne') absent
  exact mode_certificate (three := false) (k := 10) h (Or.inr ⟨rfl,absent⟩)
    b3 (by omega) sub hd coeff gap cert

/-- A finite cutoff certificate for odd binary exponent. All displayed
bounds involve only the selected bases and their enumerated source labels. -/
theorem odd_cutoff_certificate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (ha : 7 ≤ padicValNat 2 n) (b3 : 3 ∉ bases n)
    {C E : Finset ℕ} (sub : C ⊆ bases n) {d W : ℝ} (hd : d < 1)
    {live : ℕ → Bool} (cover : ∀ p, p.Prime → live p=true) (depth : ℕ)
    (src : ∀ r ∈ E, 2 ∣ r+1 ∧ r%3=1 ∧ ∀ q, q.Prime → q≠2 → q ∣ r+1 → q ∈ C)
    (nonmer : ∀ r ∈ E, ∀ k : ℕ, r+1≠2^k)
    (coeff : 0 ≤ coefficient C)
    (budget : coefficient C/(1-d)-4/3-(∑ r ∈ E, (2:ℝ)/(r+1)) ≤ W) (gap : W < 1)
    (cert : (1+1/(2:ℝ)^7)*(squareProduct C*(1-d^2)⁻¹)*
      ((224/125)*cutSeven (decide (7 ∈ C))*
        ((∏ r ∈ E.filter (fun r ↦ r.Prime ∧ r ∉ C), (OMA.OddPathWeights.weight live depth r : ℝ))*(1-W)⁻¹)) < 2) :
    d < ∑ q ∈ bases n \ C, (q:ℝ)⁻¹ := by
  have lower (r : ℕ) (hr : r.Prime) : (1:ℝ) ≤ (OMA.OddPathWeights.weight live depth r : ℝ) := by
    have h := OMA.OddPathWeights.lower live depth hr.two_le
    exact_mod_cast ((show (1:ℚ) ≤ 1+1/(r:ℚ) by linarith [show (0:ℚ) ≤ 1/(r:ℚ) by positivity]).trans h)
  apply budget_barrier (three := true) h (Or.inl ⟨rfl,odd⟩) b3 ha sub hd cover depth
    (mul_nonneg (Finset.prod_nonneg fun r hr ↦ (by norm_num : (0:ℝ)≤1).trans
      (lower r (Finset.mem_filter.mp hr).2.1)) (inv_nonneg.mpr (by linarith))) _ cert
  intro le L pr outside source nm
  have bp (p : ℕ) (hp : p ∈ bases n) := ((bases_spec h.2.ne' p).mp hp).1
  apply OMA.SourceMass.enumerated_path_bound b3 sub bp (E := E) (L := L) _ _
    (fun r hr ↦ ⟨pr r hr,fun hc ↦ outside r hr (sub hc)⟩)
    (fun r _ hr _ ↦ lower r hr)
    (fun r hr ↦ (by norm_num : (0:ℝ)≤1).trans (lower r (pr r hr)))
    (fun r hr ↦ by
      have ub := (Rat.cast_le (K := ℝ)).mpr (OMA.OddPathWeights.upper_basic live depth (pr r hr).two_le)
      simpa only [OMA.OddPathWeights.basic,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_one,
        Rat.cast_natCast] using ub)
    rfl le hd coeff budget gap
  · intro r hr
    rcases Finset.mem_union.mp hr with hl | he
    · exact source r hl
    · obtain ⟨two,m,ss⟩ := src r he
      exact ⟨two,m,fun q hq h2 hdq ↦ sub (ss q hq h2 hdq)⟩
  · intro r hr
    exact (Finset.mem_union.mp hr).elim (nm r) (nonmer r)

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
    all_goals rcases cases with rfl | rfl <;> norm_num [OMA.SourceMass.credit, allowance, coefficient, squareProduct, cutSeven, euler, reciprocal, twisted, OMA.SourceMass.signThree, Finset.filter_insert, Finset.filter_singleton, Finset.prod_insert]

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
      first | omega | (apply residual_certificate h absent sub (by norm_num) <;> norm_num [OMA.SourceMass.credit, allowance, coefficient, squareProduct, cutSeven, euler, reciprocal, twisted, OMA.SourceMass.signThree, Finset.filter_insert, Finset.filter_singleton, Finset.prod_insert])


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

theorem first_three_from_mass {S : Finset ℕ} {a b c d : ℕ}
    (apos : 0 < a) (bpos : 0 < b) (cpos : 0 < c) (dpos : 0 < d) (pr : ∀ p ∈ S, p.Prime)
    (total : (a:ℝ)/b < ∑ t ∈ S, (t:ℝ)⁻¹)
    (one : ∀ p ∈ S, 1/(c:ℝ) < ∑ t ∈ S.erase p, (t:ℝ)⁻¹)
    (two : ∀ p ∈ S, ∀ q ∈ S, p < q → 1/(d:ℝ) < ∑ t ∈ S \ {p,q}, (t:ℝ)⁻¹) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p < q ∧ q < r ∧ (∀ t ∈ S, p ≤ t) ∧
      (∀ t ∈ S.erase p, q ≤ t) ∧ (∀ t ∈ S \ {p,q}, r ≤ t) ∧
      a*p < b*S.card ∧ q < c*(S.card-1) ∧ r < d*(S.card-2) := by
  obtain ⟨p,pm,minp,pb⟩ := least_from_mass (a := a) (b := b) apos bpos
    pr total
  obtain ⟨q,qm,minq,qb⟩ := least_from_mass (S := S.erase p) (a := 1) (b := c) (by decide) cpos
    (fun x hx ↦ pr x (Finset.mem_of_mem_erase hx)) (by simpa using one p pm)
  have qo := Finset.mem_erase.mp qm
  have pq := lt_of_le_of_ne (minp q qo.2) (Ne.symm qo.1)
  obtain ⟨r,rm,minr,rb⟩ := least_from_mass (S := S \ {p,q}) (a := 1) (b := d) (by decide) dpos
    (fun x hx ↦ pr x (Finset.mem_sdiff.mp hx).1) (by simpa using two p pm q qo.2 pq)
  have ro := Finset.mem_sdiff.mp rm
  have neq : r ≠ p ∧ r ≠ q := by simpa using ro.2
  have qr := lt_of_le_of_ne (minq r (Finset.mem_erase.mpr ⟨neq.1,ro.1⟩)) (Ne.symm neq.2)
  have ct : (S \ {p,q}).card = S.card-2 := by
    rw [Finset.pair_comm,Finset.sdiff_insert,Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem qm,Finset.card_erase_of_mem pm]
    omega
  rw [one_mul,Finset.card_erase_of_mem pm] at qb
  rw [one_mul,ct] at rb
  exact ⟨p,pm,q,qo.2,r,ro.1,pq,qr,minp,minq,minr,pb,qb,rb⟩

/-- The first three repeated odd primes lie in finite ranges at every fixed
repeated-base count, including when 5 divides the unitary perfect number. -/
theorem missing_three_first_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (absent : ¬3 ∣ n) :
    ∃ p ∈ bases n, ∃ q ∈ bases n, ∃ r ∈ bases n, p < q ∧ q < r ∧
      (∀ t ∈ bases n, p ≤ t) ∧ (∀ t ∈ (bases n).erase p, q ≤ t) ∧
      (∀ t ∈ bases n \ {p,q}, r ≤ t) ∧ 5*p < 27*(bases n).card ∧
      q < 20*((bases n).card-1) ∧ r < 128*((bases n).card-2) := by
  apply first_three_from_mass (by decide) (by decide) (by decide) (by decide)
    (fun p hp ↦ ((bases_spec h.2.ne' p).mp hp).1)
  · simpa [harmonic] using missing_three h absent
  · intro p hp
    simpa using missing_three_erase_one h absent hp
  · intro p hp q hq lt
    simpa using missing_three_erase_two h absent hp hq lt

/-- With odd binary exponent at least seven, deleting any repeated prime
at least seven still leaves positive reciprocal mass of other repeated primes. -/
theorem odd_erase_one {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : padicValNat 2 n % 2 = 1) (ha : 7 ≤ padicValNat 2 n)
    (mem : q ∈ bases n) (hq : 7 ≤ q) :
    1/64 < ∑ r ∈ (bases n).erase q, (r:ℝ)⁻¹ := by
  by_cases three : 3 ∈ bases n
  · have m : 3 ∈ (bases n).erase q := Finset.mem_erase.mpr ⟨by omega,three⟩
    have s := Finset.single_le_sum (f := fun r : ℕ ↦ (r:ℝ)⁻¹) (fun _ _ ↦ by positivity) m
    norm_num at s
    linarith
  by_cases big : 22 ≤ q
  · have ub : (q:ℝ)⁻¹ ≤ (22:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast big)
    have total := Finset.sum_erase_add (s := bases n) (fun r : ℕ ↦ (r:ℝ)⁻¹) mem
    have old := odd_at_seven h odd ha
    change 1/16 < ∑ r ∈ bases n, (r:ℝ)⁻¹ at old
    linarith
  have pr := ((bases_spec h.2.ne' q).mp mem).1
  have cl : q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 := by
    interval_cases q <;> norm_num at *
  have sub : ({q} : Finset ℕ) ⊆ bases n := Finset.singleton_subset_iff.mpr mem
  rw [← Finset.sdiff_singleton_eq_erase]
  apply mode_certificate (three := true) h (Or.inl ⟨rfl,odd⟩) three ha sub (by norm_num)
  all_goals rcases cl with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [OMA.SourceMass.credit, allowance, coefficient, squareProduct, pureBound, cutSeven,
      euler, reciprocal, twisted, OMA.SourceMass.signThree, Finset.filter_singleton]

/-- Keep the primes other than 2 and 3 which either repeat or are 2 modulo 3. -/
def exceptional (n : ℕ) : Finset ℕ :=
  ((n.primeFactors.erase 2).erase 3).filter fun p ↦ 2 ≤ n.factorization p ∨ p%3=2

theorem exceptional_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3 ∈ n.primeFactors) (small : ∑ p ∈ exceptional n, (p:ℝ)⁻¹ < 3/7) :
    (2:ℝ)*(1-7*(∑ p ∈ exceptional n, (p:ℝ)⁻¹)/3) ≤
    (1+1/(2:ℝ)^n.factorization 2)*(1+((3:ℝ)^n.factorization 3)⁻¹)*(168/125) := by
  classical
  let E := exceptional n
  let B := insert 3 E
  let P := (n.primeFactors.erase 2).filter fun p ↦ p ∉ B
  let H : ℝ := ∑ p ∈ E, (p:ℝ)⁻¹
  change H < 3/7 at small
  have ep {p} (hp : p ∈ E) : p ∈ n.primeFactors.erase 2 :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have no3 : 3 ∉ E := fun hp ↦ Finset.notMem_erase 3 _ (Finset.mem_filter.mp hp).1
  have bsub : B ⊆ n.primeFactors.erase 2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | mem
    · exact Finset.mem_erase.mpr ⟨by decide,three⟩
    · exact ep mem
  have bp (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (bsub hp))
  have outside (p : ℕ) (pf : p ∈ n.primeFactors) (h2 : p≠2) (out : p∉B) :
      n.factorization p=1 ∧ p%3=1 := by
    have ne : p≠3 := fun eq ↦ out (Finset.mem_insert.mpr (Or.inl eq))
    have em : p ∈ (n.primeFactors.erase 2).erase 3 :=
      Finset.mem_erase.mpr ⟨ne,Finset.mem_erase.mpr ⟨h2,pf⟩⟩
    have bad : ¬(2 ≤ n.factorization p ∨ p%3=2) :=
      fun w ↦ out (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨em,w⟩ : p ∈ E))
    have pos := (Nat.prime_of_mem_primeFactors pf).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    have nz : p%3≠0 := by
      intro z
      exact ne (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors pf)).mp
        (Nat.dvd_of_mod_eq_zero z)).resolve_left (by decide) |>.symm)
    omega
  let K := ∏ p ∈ B, p^n.factorization p
  let K' := ∏ p ∈ B, (1+p^n.factorization p)
  have eqB : (n.primeFactors.erase 2).filter (fun p ↦ p∈B) = B := by
    ext p
    exact ⟨fun hp ↦ (Finset.mem_filter.mp hp).2,fun hp ↦ Finset.mem_filter.mpr ⟨bsub hp,hp⟩⟩
  have bal := kernel_balance (N:=B) h (two_dvd_of_isUnitaryPerfect h)
    (fun p pf ne out ↦ (outside p pf ne out).1)
  rw [eqB] at bal
  have pos : 0<K := Finset.prod_pos fun p hp ↦ pow_pos (bp p hp).pos _
  have factors (p) (pr : p.Prime) (hd : p ∣ K) : p∈B := by
    obtain ⟨q,hq,div⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq pr (bp q hq)).mp (pr.dvd_of_dvd_pow div)]
  have pm {p} (hp : p∈P) := (Finset.mem_filter.mp hp).1
  have pd {p} (hp : p∈P) := (Finset.mem_filter.mp hp).2
  have pr (p) (hp : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (pm hp)),Finset.ne_of_mem_erase (pm hp)⟩
  have budget : WeightedBudget B (fun p ↦ (OMA.OddPathWeights.weight (fun _ ↦ true) 0 p : ℝ))
      ((1-H)/(1-7*H/3)) := by
    intro T tp _ src nm
    have source (p) (hp : p ∈ T) : 2 ∣ p+1 ∧ p%3=1 ∧
        ∀ q, q.Prime → q≠2 → q ∣ p+1 → q ∈ E := by
      obtain ⟨tw,res,div⟩ := src p hp
      refine ⟨tw,res,fun q pq ne hd ↦ ?_⟩
      rcases Finset.mem_insert.mp (div q pq ne hd) with rfl | mem
      · omega
      · exact mem
    have u := OMA.SourceMass.nonMersenne_path_product no3
      (fun p hp ↦ bp p (Finset.mem_insert_of_mem hp)) (fun p hp ↦ (tp p hp).one_lt)
      source nm (H:=H) rfl small
    simpa [OMA.OddPathWeights.weight,OMA.OddPathWeights.basic,Rat.cast_div] using u
  have core := leaf_bound (three:=false) (s:=false) (P:=P) (K':=K') pr
    (by simp) (fun p hp ↦ Or.inr ((outside p (Finset.mem_of_mem_erase (pm hp)) (pr p hp).2 (pd hp)).2))
    (fun hp ↦ False.elim ((pd hp) (Finset.mem_insert_self ..))) factors pos bal
    (fun _ hp ↦ pd hp) (live:=fun _ ↦ true) (by simp) 0 budget
  have ratio : (K':ℝ)/K = ∏ p ∈ B, (1+((p:ℝ)^n.factorization p)⁻¹) := by
    dsimp [K,K']
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pp : (0:ℝ)<p := by exact_mod_cast (bp p hp).pos
    field_simp; ring
  rw [ratio,show B=insert 3 E from rfl,Finset.prod_insert no3] at core
  norm_num only [pureBound,cutSeven,reduceIte, Bool.false_eq_true,if_false,
    Nat.cast_ofNat,mul_one] at core
  have ed (p) (hp : p∈E) : p.Prime := bp p (Finset.mem_insert_of_mem hp)
  have nonneg : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ by positivity
  have ub : ∏ p ∈ E, (1+((p:ℝ)^n.factorization p)⁻¹) ≤ (1-H)⁻¹ := by
    apply le_trans _ (OMA.SourceMass.inverse_budget E (fun p ↦ (p:ℝ)⁻¹) (fun p hp ↦
      ⟨by positivity, (inv_lt_one_of_one_lt₀ (by exact_mod_cast (ed p hp).one_lt)).le⟩) (by change H<1; linarith))
    apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
    intro p hp
    have pp : (1:ℝ)<p := by exact_mod_cast (ed p hp).one_lt
    have exp := (ed p hp).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (ep hp)))
    have powle : (p:ℝ) ≤ (p:ℝ)^n.factorization p := by
      simpa using (pow_le_pow_right₀ pp.le (by omega : 1 ≤ n.factorization p))
    have invle := inv_anti₀ (by linarith : (0:ℝ)<p) powle
    have lt := inv_lt_one_of_one_lt₀ pp
    apply (add_le_add_right invle (1:ℝ)).trans
    rw [le_inv_comm₀ (by positivity) (by linarith)]
    rw [← one_div (1+(p:ℝ)⁻¹)]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<1+(p:ℝ)⁻¹)).mpr
    nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  have posH : 0 < 1-7*H/3 := by linarith
  have posD : 0 < 1-H := by linarith
  have major := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ub (by positivity :
      (0:ℝ) ≤ 1+((3:ℝ)^n.factorization 3)⁻¹)) (by positivity :
      (0:ℝ) ≤ 1+1/(2:ℝ)^n.factorization 2)) (show (0:ℝ) ≤ 168/125*((1-H)/(1-7*H/3)) by positivity)
  have upper := core.trans major
  change (2:ℝ)*(1-7*H/3) ≤ _
  apply (le_div_iff₀ posH).mp
  refine upper.trans_eq ?_
  rw [div_eq_mul_inv (1-H),div_eq_mul_inv _ (1-7*H/3)]
  ring_nf
  field_simp [ne_of_gt posD]; ring

private theorem exceptional_barrier {n e : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (three : 3 ∈ n.primeFactors) (he : e ≤ n.factorization 3)
    (ha : 7 ≤ padicValNat 2 n) {d : ℝ} (hd : d<3/7)
    (gap : (1+1/(2:ℝ)^7)*(1+((3:ℝ)^e)⁻¹)*(168/125) < 2*(1-7*d/3)) :
    d < ∑ p ∈ exceptional n, (p:ℝ)⁻¹ := by
  by_contra! small
  have u := exceptional_bound h three (small.trans_lt hd)
  rw [←Nat.factorization_def n Nat.prime_two] at ha
  have ae := one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ha)
  have ee := inv_anti₀ (by positivity : (0:ℝ)<3^e) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) he)
  have major := mul_le_mul_of_nonneg_right
    (mul_le_mul (add_le_add_left ae 1) (add_le_add_left ee 1) (by positivity) (by positivity))
    (by norm_num : (0:ℝ)≤168/125)
  linarith

theorem repeated_three_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (e : 2 ≤ n.factorization 3) (a : 7 ≤ padicValNat 2 n) :
    1/10 < ∑ p ∈ exceptional n, (p:ℝ)⁻¹ := by
  have three : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  exact exceptional_barrier h three e a (by norm_num) (by norm_num)

theorem universal_exceptional_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (a : 7 ≤ padicValNat 2 n) : 1/25 < ∑ p ∈ exceptional n, (p:ℝ)⁻¹ := by
  by_cases hd : 3 ∣ n
  · have pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,h.2.ne'⟩
    exact exceptional_barrier h pf (Nat.prime_three.factorization_pos_of_dvd h.2.ne' hd) a
      (by norm_num) (by norm_num)
  · have sub : bases n ⊆ exceptional n := by
      intro p hp
      obtain ⟨em,ex⟩ := Finset.mem_filter.mp hp
      have ne : p≠3 := fun eq ↦ hd (eq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase em))
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,em⟩,Or.inl ex⟩
    have lower := missing_three h hd
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ ↦ (p:ℝ)⁻¹) sub
      (fun _ _ _ ↦ by positivity)
    unfold harmonic at lower
    linarith

end OMA.OddHarmonic

#print axioms OMA.OddHarmonic.odd_at_seven
#print axioms OMA.OddHarmonic.odd_at_nine
#print axioms OMA.OddHarmonic.odd_at_eleven
#print axioms OMA.OddHarmonic.missing_three

#print axioms OMA.OddHarmonic.missing_three_erase_one
#print axioms OMA.OddHarmonic.missing_three_erase_two

#print axioms OMA.OddHarmonic.missing_three_first_three

#print axioms OMA.OddHarmonic.odd_erase_one

#print axioms OMA.OddHarmonic.odd_cutoff_certificate

#print axioms OMA.OddHarmonic.exceptional_bound
#print axioms OMA.OddHarmonic.repeated_three_mass
#print axioms OMA.OddHarmonic.universal_exceptional_mass
