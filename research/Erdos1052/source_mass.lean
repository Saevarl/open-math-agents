import Mathlib

open scoped BigOperators
open Nat

namespace OMA.SourceMass

def signThree (n : ℕ) : ℝ := if n%3 = 0 then 0 else if n%3 = 1 then 1 else -1

private theorem sign_mul (m n : ℕ) : signThree (m*n) = signThree m * signThree n := by
  unfold signThree
  rw [Nat.mul_mod]
  have hm := Nat.mod_lt m (by decide : 0 < 3)
  have hn := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases hm' : m % 3 <;> interval_cases hn' : n % 3 <;> norm_num

noncomputable def reciprocal : ℕ →* ℝ where
  toFun n := (n:ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [mul_comm]

noncomputable def twisted : ℕ →* ℝ where
  toFun n := signThree n * (n:ℝ)⁻¹
  map_one' := by norm_num [signThree]
  map_mul' m n := by simp [sign_mul]; ring

private theorem reciprocal_lt {p : ℕ} (hp : p.Prime) : ‖reciprocal p‖ < 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  change ‖(p:ℝ)⁻¹‖ < 1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_lt_one_of_one_lt₀ h

private theorem twisted_lt {p : ℕ} (hp : p.Prime) : ‖twisted p‖ < 1 := by
  have h := reciprocal_lt hp
  change ‖(p:ℝ)⁻¹‖ < 1 at h
  change ‖signThree p * (p:ℝ)⁻¹‖ < 1
  unfold signThree
  split_ifs <;> simp_all

noncomputable def euler (B : Finset ℕ) (f : ℕ →* ℝ) : ℝ :=
  ∏ p ∈ B with p.Prime, (1-f p)⁻¹

/-- The signed and unsigned Euler products give the total weight of all
possible odd parts after restricting the binary exponent to one parity. -/
theorem odd_part_mass (B : Finset ℕ) :
    HasSum (fun u : factoredNumbers B ↦ reciprocal u.val + (1/3:ℝ)*twisted u.val)
      (euler B reciprocal + (1/3:ℝ)*euler B twisted) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := reciprocal) (fun hp ↦ reciprocal_lt hp) B).2
  have h' := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := twisted) (fun hp ↦ twisted_lt hp) B).2
  exact h.add (h'.mul_left _)

def label (u i : ℕ) : ℕ := 2^(2*i+(if u%3=1 then 1 else 2))*u

private theorem label_eq {u : ℕ} (h : u%3 ≠ 0) (i : ℕ) :
    2/(label u i : ℝ) = (3/4:ℝ)*(reciprocal u + (1/3:ℝ)*twisted u)*(1/4:ℝ)^i := by
  unfold label
  push_cast
  change _ = (3/4:ℝ)*((u:ℝ)⁻¹ + (1/3:ℝ)*(signThree u * (u:ℝ)⁻¹))*(1/4:ℝ)^i
  have eqn : (2:ℝ)^(2*i) = 4^i := by rw [pow_mul]; norm_num
  by_cases h1 : u%3 = 1
  all_goals simp [h,h1,signThree,pow_add,eqn]
  all_goals ring

/-- All pairs of a supported odd part and an eligible binary exponent,
with the exact infinite tail used by the support enumeration. -/
theorem dyadic_mass (B : Finset ℕ) (h3 : 3 ∉ B) :
    HasSum (fun x : factoredNumbers B × ℕ ↦ 2/(label x.1.val x.2 : ℝ))
      (euler B reciprocal + (1/3:ℝ)*euler B twisted) := by
  have hg : HasSum (fun i : ℕ ↦ (1/4:ℝ)^i) (4/3:ℝ) := by
    have g := hasSum_geometric_of_norm_lt_one (ξ := (1/4:ℝ)) (by norm_num)
    norm_num at g ⊢
    exact g
  have h := (odd_part_mass B).mul_left (3/4:ℝ)
  have H := h.mul hg (summable_mul_of_summable_norm h.summable.norm hg.summable.norm)
  rw [show (3/4:ℝ)*(euler B reciprocal + (1/3:ℝ)*euler B twisted)*(4/3) =
    euler B reciprocal + (1/3:ℝ)*euler B twisted by ring] at H
  apply H.congr_fun
  intro ⟨u,i⟩
  apply label_eq
  intro hu
  apply h3
  exact (Nat.mem_factoredNumbers.mp u.property).2 _ (Nat.mem_primeFactorsList'.mpr
    ⟨Nat.prime_three, Nat.dvd_of_mod_eq_zero hu, Nat.ne_zero_of_mem_factoredNumbers u.property⟩)

theorem nonMersenne_mass (B : Finset ℕ) (h3 : 3 ∉ B) :
    HasSum (fun x : factoredNumbers B × ℕ ↦
      if x.1.val = 1 then 0 else 2/(label x.1.val x.2 : ℝ))
      (euler B reciprocal + (1/3:ℝ)*euler B twisted - 4/3) := by
  classical
  let one : factoredNumbers B := ⟨1,by simp [Nat.mem_factoredNumbers]⟩
  have atOne : HasSum (fun u : factoredNumbers B ↦ if u.val = 1 then (1:ℝ) else 0) 1 := by
    refine (hasSum_ite_eq one (1:ℝ)).congr_fun (fun u ↦ ?_)
    have iff : u.val = 1 ↔ u = one := ⟨fun h ↦ Subtype.ext (show u.val = one.val from h),fun h ↦ h ▸ rfl⟩
    simp only [iff]
  have g := hasSum_geometric_of_norm_lt_one (ξ := (1/4:ℝ)) (by norm_num)
  have hg : HasSum (fun i : ℕ ↦ (1/4:ℝ)^i) (4/3:ℝ) := by
    norm_num at g ⊢
    exact g
  have row := atOne.mul hg (summable_mul_of_summable_norm atOne.summable.norm hg.summable.norm)
  rw [one_mul] at row
  refine ((dyadic_mass B h3).sub row).congr_fun (fun x ↦ ?_)
  by_cases h : x.1.val = 1
  · simp only [h,if_pos,one_mul]
    rw [label_eq (by decide : 1%3 ≠ 0)]
    norm_num [reciprocal,twisted,signThree]
  · simp [h]

private theorem euler_twisted_le (B : Finset ℕ) : euler B twisted ≤ euler B reciprocal := by
  apply Finset.prod_le_prod
  · intro p hp
    have h := (le_abs_self _).trans_lt (twisted_lt (Finset.mem_filter.mp hp).2)
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have h := (le_abs_self _).trans_lt (reciprocal_lt (Finset.mem_filter.mp hp).2)
    apply inv_anti₀ (by linarith)
    apply sub_le_sub_left
    change signThree p*(p:ℝ)⁻¹ ≤ (p:ℝ)⁻¹
    have hs : signThree p ≤ 1 := by unfold signThree; split_ifs <;> norm_num
    simpa using mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)

private theorem even_pow_mod_three (i : ℕ) : (2:ℕ)^(2*i)%3 = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

theorem exists_label {p : ℕ} {B : Finset ℕ} (two : 2 ∣ p+1) (res : p%3 = 1)
    (parents : ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B) :
    ∃ x : factoredNumbers B × ℕ, label x.1.val x.2 = p+1 := by
  obtain ⟨k,u,odd,eqn⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1 ≠ 0)
  have un : u ≠ 0 := by rintro rfl; simp at eqn
  have ud : u ∣ p+1 := eqn ▸ dvd_mul_left _ _
  have support : u ∈ factoredNumbers B := by
    refine Nat.mem_factoredNumbers.mpr ⟨un,fun q hq ↦ ?_⟩
    obtain ⟨pq,dq,-⟩ := Nat.mem_primeFactorsList'.mp hq
    apply parents q pq _ (dq.trans ud)
    rintro rfl
    exact odd.not_two_dvd_nat dq
  have kpos : k ≠ 0 := by
    rintro rfl
    simp at eqn
    exact odd.not_two_dvd_nat (eqn ▸ two)
  have rem : (2^k*u)%3 = 2 := by omega
  have hu := Nat.mod_lt u (by decide : 0 < 3)
  by_cases he : k%2=0
  · have ke : k = 2*(k/2) := by omega
    rw [ke, Nat.mul_mod, even_pow_mod_three] at rem
    simp at rem
    refine ⟨(⟨u,support⟩,k/2-1),?_⟩
    have h1 : u%3 ≠ 1 := by omega
    change label u (k/2-1) = p+1
    simp only [label,if_neg h1]
    rw [show 2*(k/2-1)+2=k by omega,← eqn]
  · have ke : k = 2*(k/2)+1 := by omega
    have ep : 2^k%3 = 2 := by
      rw [ke,pow_succ,Nat.mul_mod,even_pow_mod_three]
    rw [Nat.mul_mod,ep] at rem
    have h1 : u%3=1 := by omega
    refine ⟨(⟨u,support⟩,k/2),?_⟩
    change label u (k/2) = p+1
    simp only [label,if_pos h1,←ke,←eqn]

private theorem compare_labels {B L : Finset ℕ} (cost : factoredNumbers B × ℕ → ℝ)
    {total : ℝ} (series : HasSum cost total) (hn : ∀ x, 0 ≤ cost x)
    (ex : ∀ p : ↥L, ∃ x : factoredNumbers B × ℕ,
      label x.1.val x.2 = p.val+1 ∧ cost x = (2:ℝ)/(p.val+1)) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ total := by
  classical
  choose f hf hc using ex
  have inj : Function.Injective f := by
    intro i j hij
    have h1 := hf i
    rw [hij,hf j] at h1
    apply Subtype.ext
    omega
  let S := L.attach.image f
  have upper : ∑ x ∈ S, cost x ≤ total := by
    rw [← series.tsum_eq]
    exact series.summable.sum_le_tsum _ (fun x _ ↦ hn x)
  rw [← Finset.sum_attach L (fun p : ℕ ↦ (2:ℝ)/(p+1))]
  apply le_trans _ upper
  dsimp [S]
  rw [Finset.sum_image inj.injOn]
  exact le_of_eq (Finset.sum_congr rfl fun p _ ↦ (hc p).symm)

theorem finite_source_mass {B L : Finset ℕ} (h3 : 3 ∉ B)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ euler B reciprocal + (1/3:ℝ)*euler B twisted := by
  apply compare_labels _ (dyadic_mass B h3) (fun x ↦ by positivity)
  intro p
  obtain ⟨x,hx⟩ := exists_label (source p p.property).1 (source p p.property).2.1
    (source p p.property).2.2
  exact ⟨x,hx,by simp [hx]⟩

theorem finite_nonMersenne_exact {B L : Finset ℕ} (h3 : 3 ∉ B)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ euler B reciprocal + (1/3:ℝ)*euler B twisted - 4/3 := by
  apply compare_labels _ (nonMersenne_mass B h3) (fun x ↦ by split_ifs <;> positivity)
  intro p
  obtain ⟨x,hx⟩ := exists_label (source p p.property).1 (source p p.property).2.1
    (source p p.property).2.2
  have hn : x.1.val ≠ 1 := by
    intro eq
    apply nmp p p.property (2*x.2+1)
    simpa [label,eq] using hx.symm
  exact ⟨x,hx,by simp [hx,hn]⟩

theorem finite_nonMersenne_mass {B L : Finset ℕ} (h3 : 3 ∉ B)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ (4/3:ℝ)*(euler B reciprocal-1) := by
  have h := euler_twisted_le B
  exact (finite_nonMersenne_exact h3 source nmp).trans (by linarith)

private theorem one_sub_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1) :
    1 - ∑ x ∈ S, w x ≤ ∏ x ∈ S, (1-w x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hw a (by simp)
    have ht (x) (hx : x ∈ S) := hw x (Finset.mem_insert_of_mem hx)
    have hs : 0 ≤ ∑ x ∈ S, w x := Finset.sum_nonneg (fun x hx ↦ (ht x hx).1)
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih ht) (by linarith : 0 ≤ 1-w a))
    nlinarith [mul_nonneg h.1 hs]

theorem inverse_budget {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1) (small : ∑ x ∈ S, w x < 1) :
    ∏ x ∈ S, (1-w x)⁻¹ ≤ (1-∑ x ∈ S, w x)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (by linarith) (one_sub_sum S w hw)

theorem euler_budget {B : Finset ℕ} (primes : ∀ p ∈ B, p.Prime)
    (small : ∑ p ∈ B, (p:ℝ)⁻¹ < 1) :
    euler B reciprocal ≤ (1-∑ p ∈ B, (p:ℝ)⁻¹)⁻¹ := by
  unfold euler
  rw [Finset.filter_true_of_mem primes]
  apply inverse_budget B (fun p ↦ (p:ℝ)⁻¹) _ small
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (primes p hp).one_lt
  exact ⟨by positivity,(inv_lt_one_of_one_lt₀ h).le⟩

/-- Subtract a composite label whose odd part is a power of a repeated prime. -/
theorem source_discount {B L : Finset ℕ} (h3 : 3 ∉ B)
    (pr : ∀ p ∈ L, p.Prime)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k)
    {r z i j : ℕ} (comp : ¬r.Prime) (two : 2 ∣ r+1) (mod3 : r%3=1)
    (fac : r+1=2^i*z^j) (zprime : z.Prime) (odd : z≠2) (hd : z ∣ r+1) (mem : z ∈ B) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ euler B reciprocal + (1/3:ℝ)*euler B twisted - 4/3 - 2/(r+1) := by
  have out : r ∉ L := fun hr ↦ comp (pr _ hr)
  have sc : ∀ p ∈ insert r L, 2 ∣ p+1 ∧ p%3=1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | old
    · refine ⟨two,mod3,?_⟩
      intro q hq h2 hdq
      rw [fac] at hdq
      rcases hq.dvd_mul.mp hdq with h | h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))).elim
      · rwa [(Nat.prime_dvd_prime_iff_eq hq zprime).mp (hq.dvd_of_dvd_pow h)]
    · exact source p old
  have nm : ∀ p ∈ insert r L, ∀ k : ℕ, p+1 ≠ 2^k := by
    intro p hp k
    rcases Finset.mem_insert.mp hp with rfl | old
    · intro eq
      rw [eq] at hd
      exact odd ((Nat.prime_dvd_prime_iff_eq zprime Nat.prime_two).mp (zprime.dvd_of_dvd_pow hd))
    · exact nmp p old k
  have bound := finite_nonMersenne_exact h3 sc nm
  rw [Finset.sum_insert out] at bound
  linarith

noncomputable def credit (C : Finset ℕ) : ℝ :=
  if 13 ∈ C then 1/13 else if 5 ∈ C then 1/25 else if 11 ∈ C then 1/88
  else if 19 ∈ C then 1/361 else 0

set_option maxRecDepth 8192 in
theorem credited_source_mass {B C L : Finset ℕ} (h3 : 3 ∉ B) (sub : C ⊆ B)
    (pr : ∀ p ∈ L, p.Prime)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ euler B reciprocal + (1/3:ℝ)*euler B twisted - 4/3 - credit C := by
  unfold credit
  split_ifs with h h h h
  · convert source_discount h3 pr source nmp (r := 25) (i := 1) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (sub h) using 1
    norm_num
  · convert source_discount h3 pr source nmp (r := 49) (i := 1) (j := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (sub h) using 1
    norm_num
  · convert source_discount h3 pr source nmp (r := 175) (i := 4) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (sub h) using 1
    norm_num
  · convert source_discount h3 pr source nmp (r := 721) (i := 1) (j := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (sub h) using 1
    norm_num
  · simpa using finite_nonMersenne_exact h3 source nmp

theorem prime_source_mass {B L : Finset ℕ} (h3 : 3 ∉ B)
    (pr : ∀ p ∈ L, p.Prime)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k) :
    ∑ p ∈ L, (2:ℝ)/(p+1) ≤ euler B reciprocal + (1/3:ℝ)*euler B twisted - 4/3 -
      (if 5 ∈ B then 1/25 else 0) := by
  by_cases five : 5 ∈ B
  · have cut := source_discount h3 pr source nmp (r := 49) (z := 5) (i := 1) (j := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) five
    norm_num [five] at cut ⊢
    exact cut
  · simpa [five] using finite_nonMersenne_exact h3 source nmp

theorem path_cap_of_mass {L : Finset ℕ} (large : ∀ r ∈ L, 1 < r) {W : ℝ}
    (bound : ∑ r ∈ L, (2:ℝ)/(r+1) ≤ W) (sub : W < 1) :
    ∏ r ∈ L, (((r:ℝ)+1)/(r-1)) ≤ (1-W)⁻¹ := by
  have budget := inverse_budget L (fun p : ℕ ↦ (2:ℝ)/(p+1))
    (by intro x hx; have hp : (1:ℝ)<x := by exact_mod_cast large x hx
        exact ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by linarith)⟩) (bound.trans_lt sub)
  calc
    _ = ∏ p ∈ L, (1-(2:ℝ)/(p+1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : (1:ℝ)<p := by exact_mod_cast large p hp
      rw [one_sub_div (by linarith)]
      field_simp [show (p:ℝ)-1 ≠ 0 by linarith, show (p:ℝ)+1-2 ≠ 0 by linarith]
      ring
    _ ≤ _ := budget
    _ ≤ _ := inv_anti₀ (by linarith) (by linarith)

/-- The Euler contribution of a named finite set of bases. The remaining
bases enter only through the sum of their reciprocals. -/
theorem split_euler {R C : Finset ℕ} (sub : C ⊆ R) (pr : ∀ q ∈ R, q.Prime)
    {T : ℝ} (tail : ∑ q ∈ R \ C, (q:ℝ)⁻¹ = T) (small : T < 1) :
    euler R reciprocal + (1/3:ℝ)*euler R twisted ≤
      (euler C reciprocal + (1/3:ℝ)*euler C twisted)/(1-T) := by
  have part (f : ℕ →* ℝ) : euler R f = euler C f * euler (R \ C) f := by
    simp only [euler,Finset.filter_true_of_mem pr,Finset.filter_true_of_mem
      (fun p hp ↦ pr p (sub hp)),Finset.filter_true_of_mem (fun p hp ↦ pr p (Finset.mem_sdiff.mp hp).1)]
    exact (Finset.prod_sdiff sub).symm.trans (mul_comm ..)
  have t := euler_budget (B := R \ C) (fun p hp ↦ pr p (Finset.mem_sdiff.mp hp).1)
    (by rwa [tail])
  rw [tail] at t
  have nonneg (f : ℕ →* ℝ) (hf : ∀ p, p.Prime → ‖f p‖ < 1) : 0 ≤ euler C f :=
    Finset.prod_nonneg fun p hp ↦ inv_nonneg.mpr (by
      have hf' := (le_abs_self _).trans_lt (hf p (Finset.mem_filter.mp hp).2)
      linarith)
  rw [part reciprocal,part twisted,div_eq_mul_inv (euler C reciprocal + _),add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left t (nonneg _ (fun _ h ↦ reciprocal_lt h)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul_of_nonneg_left ((euler_twisted_le _).trans t) (nonneg _ (fun _ h ↦ twisted_lt h))

/-- The full simple-path budget away from Mersenne sources, uniformly in
the repeated prime exponents and in the number of repeated primes. -/
theorem nonMersenne_path_product {B L : Finset ℕ} (h3 : 3 ∉ B)
    (primes : ∀ p ∈ B, p.Prime) (large : ∀ r ∈ L, 1 < r)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k)
    {H : ℝ} (mass : ∑ p ∈ B, (p:ℝ)⁻¹ = H) (small : H < 3/7) :
    ∏ p ∈ L, (((p:ℝ)+1)/(p-1)) ≤ (1-H)/(1-7*H/3) := by
  have ub := euler_budget primes (show ∑ p ∈ B, (p:ℝ)⁻¹ < 1 by rw [mass]; linarith)
  rw [mass] at ub
  have h := finite_nonMersenne_mass h3 source nmp
  have bound : ∑ p ∈ L, (2:ℝ)/(p+1) ≤ (4/3)*(H/(1-H)) := by
    apply h.trans
    have eqn : (1-H)⁻¹-1 = H/(1-H) := by
      field_simp [show 1-H ≠ 0 by linarith]; ring
    rw [← eqn]
    linarith
  have sub : (4/3:ℝ)*(H/(1-H)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]; linarith
  calc
    _ ≤ _ := path_cap_of_mass large bound sub
    _ = _ := by
      rw [← mul_div_assoc,one_sub_div (by linarith),inv_div]
      congr 1
      ring

/-- The repeated prime powers have combined abundance at most 1/(1-H²). -/
theorem repeated_power_product {B : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ p ∈ B, p.Prime) (repeated : ∀ p ∈ B, 2 ≤ e p)
    {H : ℝ} (mass : ∑ p ∈ B, (p:ℝ)⁻¹ = H) (small : H < 1) :
    ∏ p ∈ B, (1+((p:ℝ)^e p)⁻¹) ≤ (1-H^2)⁻¹ := by
  let v := fun p : ℕ ↦ ((p:ℝ)^e p)⁻¹
  have pos (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have hH : 0 ≤ H := mass ▸ Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have little : H^2 < 1 := by nlinarith [mul_pos (show 0 < 1-H by linarith) (show 0 < 1+H by linarith)]
  have bnd : ∑ p ∈ B, v p ≤ H^2 := by
    calc
      _ ≤ ∑ p ∈ B, (p:ℝ)⁻¹*H := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' : (1:ℝ)<p := by exact_mod_cast (primes p hp).one_lt
        have single : (p:ℝ)⁻¹ ≤ H := by
          rw [← mass]
          exact Finset.single_le_sum (fun (i : ℕ) _ ↦ (show (0:ℝ) ≤ (i:ℝ)⁻¹ by positivity)) hp
        calc
          v p ≤ ((p:ℝ)^2)⁻¹ := inv_anti₀ (by positivity)
            (pow_le_pow_right₀ hp'.le (repeated p hp))
          _ = (p:ℝ)⁻¹*(p:ℝ)⁻¹ := by rw [pow_two,mul_inv_rev]
          _ ≤ _ := mul_le_mul_of_nonneg_left single (by positivity)
      _ = _ := by rw [← Finset.sum_mul,mass,pow_two]
  have each (p : ℕ) (hp : p ∈ B) : v p < 1 :=
    (Finset.single_le_sum (fun i _ ↦ pos i) hp).trans_lt (bnd.trans_lt little)
  calc
    _ ≤ ∏ p ∈ B, (1-v p)⁻¹ := by
      apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
      intro p hp
      change 1+v p ≤ (1-v p)⁻¹
      rw [← one_div, le_div_iff₀ (by linarith [each p hp])]
      nlinarith [sq_nonneg (v p)]
    _ ≤ _ := inverse_budget B v (fun p hp ↦ ⟨pos p,(each p hp).le⟩) (bnd.trans_lt little)
    _ ≤ _ := inv_anti₀ (by linarith) (by linarith)

theorem split_repeated_product {R C : Finset ℕ} (sub : C ⊆ R) {e : ℕ → ℕ}
    (pr : ∀ q ∈ R, q.Prime) (rep : ∀ q ∈ R, 2 ≤ e q)
    {T : ℝ} (tail : ∑ q ∈ R \ C, (q:ℝ)⁻¹ = T) (small : T < 1) :
    ∏ q ∈ R, (1+((q:ℝ)^e q)⁻¹) ≤ (∏ q ∈ C, (1+((q:ℝ)^2)⁻¹))*(1-T^2)⁻¹ := by
  have D := repeated_power_product (B := R \ C) (e := e)
    (fun p hp ↦ pr p (Finset.mem_sdiff.mp hp).1)
    (fun p hp ↦ rep p (Finset.mem_sdiff.mp hp).1) tail small
  rw [← Finset.prod_sdiff sub, mul_comm]
  apply mul_le_mul _ D (by positivity) (by positivity)
  apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
  intro q hq
  have ht : (1:ℝ) < q := by exact_mod_cast (pr q (sub hq)).one_lt
  apply add_le_add_right
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ ht.le (rep q (sub hq)))

/-- A finite selection of source labels may be evaluated separately. All
their weights are subtracted from the Euler mass, including composites.
Only prime labels outside the repeated bases contribute to the product. -/
theorem enumerated_path_bound {B C E L : Finset ℕ} (h3 : 3 ∉ B) (sub : C ⊆ B)
    (bp : ∀ q ∈ B, q.Prime)
    (sc : ∀ r ∈ L ∪ E, 2 ∣ r+1 ∧ r%3=1 ∧ ∀ q, q.Prime → q≠2 → q ∣ r+1 → q ∈ B)
    (nm : ∀ r ∈ L ∪ E, ∀ k : ℕ, r+1 ≠ 2^k)
    (lp : ∀ r ∈ L, r.Prime ∧ r ∉ C) {w : ℕ → ℝ}
    (one : ∀ r ∈ E, r.Prime → r ∉ C → 1 ≤ w r)
    (wpos : ∀ r ∈ L, 0 ≤ w r)
    (ub : ∀ r ∈ L, w r ≤ ((r:ℝ)+1)/(r-1))
    {T d W : ℝ} (mass : ∑ q ∈ B \ C, (q:ℝ)⁻¹ = T) (le : T ≤ d) (hd : d < 1)
    (coeff : 0 ≤ euler C reciprocal + (1/3:ℝ)*euler C twisted)
    (budget : (euler C reciprocal + (1/3:ℝ)*euler C twisted)/(1-d) - 4/3 -
        ∑ r ∈ E, (2:ℝ)/(r+1) ≤ W) (gap : W < 1) :
    ∏ r ∈ L, w r ≤ (∏ r ∈ E.filter (fun r ↦ r.Prime ∧ r ∉ C), w r)*(1-W)⁻¹ := by
  classical
  let U := L.filter (fun r ↦ r ∉ E)
  have lu : U ⊆ L := Finset.filter_subset _ _
  have inc : U ∪ E ⊆ L ∪ E := Finset.union_subset_union_left lu
  have dis : Disjoint U E := Finset.disjoint_left.mpr fun _ hu he ↦ (Finset.mem_filter.mp hu).2 he
  have total := finite_nonMersenne_exact h3 (L := U ∪ E) (fun r hr ↦ sc r (inc hr))
    (fun r hr ↦ nm r (inc hr))
  rw [Finset.sum_union dis] at total
  have split := split_euler sub bp mass (le.trans_lt hd)
  have mono := div_le_div_of_nonneg_left coeff (show 0 < 1-d by linarith)
    (show 1-d ≤ 1-T by linarith)
  have mw : ∑ r ∈ U, (2:ℝ)/(r+1) ≤ W := by linarith
  have big := path_cap_of_mass (L := U) (fun r hr ↦ (lp r (lu hr)).1.one_lt) mw gap
  have hi : ∏ r ∈ U, w r ≤ (1-W)⁻¹ :=
    (Finset.prod_le_prod (fun r hr ↦ wpos r (lu hr)) (fun r hr ↦ ub r (lu hr))).trans big
  have incl : L.filter (fun r ↦ r ∈ E) ⊆ E.filter (fun r ↦ r.Prime ∧ r ∉ C) := by
    intro r hr
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨he,lp r hl⟩
  have low := Finset.prod_le_prod_of_subset_of_one_le (f := w) incl
    (fun r hr ↦ wpos r (Finset.mem_filter.mp hr).1)
    (fun r hr _ ↦ one r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun r ↦ r ∈ E) w]
  exact mul_le_mul low hi (Finset.prod_nonneg fun r hr ↦ wpos r (lu hr))
    (Finset.prod_nonneg fun r hr ↦ (show (0:ℝ) ≤ 1 by norm_num).trans
      (one r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2))

end OMA.SourceMass

#print axioms OMA.SourceMass.dyadic_mass

#print axioms OMA.SourceMass.finite_source_mass

#print axioms OMA.SourceMass.finite_nonMersenne_mass

#print axioms OMA.SourceMass.nonMersenne_path_product

#print axioms OMA.SourceMass.repeated_power_product

#print axioms OMA.SourceMass.credited_source_mass
#print axioms OMA.SourceMass.split_euler
#print axioms OMA.SourceMass.split_repeated_product

#print axioms OMA.SourceMass.enumerated_path_bound
