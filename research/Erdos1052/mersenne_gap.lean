import one_chain
import mersenne_gap_cases

/-! A uniform gap for products of arbitrarily many finite chains rooted at
distinct Mersenne primes. The entries may be listed in increasing root order. -/
namespace OMA.MersenneGap
open OMA.OneChain OMA.DyadicBoxes

/-- Accumulate the actual unitary abundancy factor at each prime of a chain. -/
inductive Measured (r : ℕ) : ℕ → ℕ → ℚ → Prop
  | root (hp : r.Prime) (ho : Odd r) : Measured r r 0 (1+1/(r:ℚ))
  | append {p s A} (prev : Measured r p s A) {q k : ℕ} (hk : 0 < k)
      (step : q+1 = 2^k*p) (hp : q.Prime) (ho : Odd q) :
      Measured r q (s+k) (A*(1+1/(q:ℚ)))

theorem measured_properties {r p s A} (h : Measured r p s A) :
    Chain r p s ∧ r.Prime ∧ 1 ≤ A ∧ A*((p:ℚ)/2^s) = r+1 := by
  induction h with
  | root prime odd =>
    refine ⟨.root prime odd,prime,le_add_of_nonneg_right (by positivity),?_⟩
    have nz : (r:ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
    simp only [pow_zero,div_one]; field_simp
  | @append p s A prev q k hk step hp ho ih =>
    obtain ⟨ch,hr,ha,tel⟩ := ih
    have q0 : (q:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have eqn : (q:ℚ)+1 = 2^k*(p:ℚ) := by exact_mod_cast step
    refine ⟨.append ch hk step hp ho, hr, one_le_mul_of_one_le_of_one_le ha (le_add_of_nonneg_right (by positivity)), ?_⟩
    calc
      _ = A*((q:ℚ)+1)/2^(s+k) := by field_simp
      _ = A*((p:ℚ)/2^s) := by rw [eqn,pow_add]; field_simp
      _ = _ := tel

structure Entry where
  k : ℕ
  terminal : ℕ
  shift : ℕ
  factor : ℚ
  valid : Measured (2^k-1) terminal shift factor

def Entry.root (e : Entry) : ℕ := 2^e.k-1
def Entry.x (e : Entry) : ℚ := (e.terminal:ℚ)/2^e.shift

private theorem entry_fits (e : Entry) : Fits e.root e.x :=
  finite_endpoint_rat (measured_properties e.valid).1

private theorem entry_eq (e : Entry) : e.factor*e.x = (e.root:ℚ)+1 :=
  (measured_properties e.valid).2.2.2

private theorem root_plus (e : Entry) : (e.root:ℚ)+1 = 2^e.k := by
  have h : e.root+1=2^e.k := Nat.sub_add_cancel (Nat.one_le_two_pow)
  exact_mod_cast h

private def tail (b : ℕ) : ℚ := 2^b/(2^b-4)

private theorem pow_four {b : ℕ} (hb : 3 ≤ b) : (4:ℚ) < 2^b :=
  lt_of_lt_of_le (by norm_num : (4:ℚ)<2^3) (pow_le_pow_right₀ (by norm_num) hb)

private theorem tail_le {b k : ℕ} (hb : 3 ≤ b) (hk : b ≤ k) : tail k ≤ tail b := by
  have h := pow_four hb
  have h' : (2:ℚ)^b ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  dsimp [tail]; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem tail_step {k : ℕ} (hk : 3 ≤ k) :
    ((2:ℚ)^k/(2^k-2))*tail (k+1) ≤ tail k := by
  have h := pow_four hk
  dsimp [tail]; rw [pow_succ]
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
  nlinarith

private theorem entry_bound (e : Entry) (hk : 3 ≤ e.k) :
    e.factor ≤ (2:ℚ)^e.k/(2^e.k-2) := by
  have h := pow_four hk
  have hr := root_plus e
  have hl := (entry_fits e).2.1
  have ha := (measured_properties e.valid).2.2.1
  apply (le_div_iff₀ (by linarith)).mpr
  calc
    _ ≤ e.factor*e.x := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := (entry_eq e).trans hr

private theorem large_bound (es : List Entry) (hs : es.Pairwise (fun x y => x.k < y.k))
    (b : ℕ) (hb : 3 ≤ b) (lower : ∀ e ∈ es, b ≤ e.k) :
    (es.map Entry.factor).prod ≤ tail b := by
  induction es generalizing b with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    dsimp [tail]; apply (le_div_iff₀ (by linarith [pow_four hb])).mpr; linarith
  | cons e es ih =>
    obtain ⟨next,ord⟩ := List.pairwise_cons.mp hs
    have he := lower e (by simp)
    have hk := hb.trans he
    have ht := ih ord (e.k+1) (by omega) (fun f hf => next f hf)
    have ha := (measured_properties e.valid).2.2.1
    simp only [List.map_cons,List.prod_cons]
    calc
      _ ≤ e.factor*tail (e.k+1) := mul_le_mul_of_nonneg_left ht (by linarith)
      _ ≤ ((2:ℚ)^e.k/(2^e.k-2))*tail (e.k+1) := mul_le_mul_of_nonneg_right
        (entry_bound e hk) (by dsimp [tail]; have h := pow_four (by omega : 3 ≤ e.k+1); positivity)
      _ ≤ tail e.k := tail_step hk
      _ ≤ tail b := tail_le hb he

private def smallK : List ℕ := [2,3,5,7,13,17,19,31]
private def smallR : List ℕ := [3,7,31,127,8191,131071,524287,2147483647]

private theorem possible_small (k : ℕ) (hk : k < 37) (hp : (2^k-1).Prime) : k ∈ smallK := by
  have table : ∀ j : Fin 37, (decide (j.val ∈ smallK ∨ 2^j.val-1 < 2) ||
      [3,7,23,31,47,233].any (fun d => blocks d (2^j.val-1))) = true := by decide +kernel
  have row := table ⟨k,hk⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,blocks] at row
  rcases row with (allowed | tooSmall) | ⟨d,_,gt,lt,dv⟩
  · exact allowed
  · exact (hp.two_le.not_gt tooSmall).elim
  · rcases (Nat.dvd_prime hp).mp dv with h | h <;> omega

private theorem small_sublist (es : List Entry) (hs : es.Pairwise (fun x y => x.k < y.k))
    (hb : ∀ e ∈ es, e.k < 37) : (es.map Entry.root).Sublist smallR := by
  have ord : (es.map Entry.k).Pairwise (· < ·) := hs.map _ (fun _ _ h => h)
  have incl : es.map Entry.k ⊆ smallK := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
    exact possible_small e.k (hb e he) (measured_properties e.valid).2.1
  have sub := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset ord.nodup incl) ord
    (by decide : smallK.Pairwise (· < ·))
  have hr := sub.map (fun k : ℕ => 2^k-1)
  rw [show smallK.map (fun k : ℕ => 2^k-1) = smallR by decide +kernel] at hr
  change (es.map (fun e => 2^e.k-1)).Sublist smallR
  simpa only [List.map_map,Function.comp_def] using hr

private theorem all_fits (es : List Entry) :
    List.Forall₂ Fits (es.map Entry.root) (es.map Entry.x) := by
  induction es with
  | nil => exact .nil
  | cons e _ ih => exact .cons (entry_fits e) ih

private theorem all_one (es : List Entry) : 1 ≤ (es.map Entry.factor).prod := by
  induction es with
  | nil => simp
  | cons e _ ih => exact one_le_mul_of_one_le_of_one_le (measured_properties e.valid).2.2.1 ih

private theorem all_eq (es : List Entry) :
    (es.map Entry.factor).prod*(es.map Entry.x).prod =
      ((((es.map Entry.root).map (·+1)).prod : ℕ):ℚ) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_mul_mul_comm, entry_eq, ih]

/-- If the binary and uncovered components contribute C to a product of 2,
then C exceeds 1+2⁻³⁰, regardless of the number or lengths of the selected
disjoint prime chains. Their distinct Mersenne roots are listed in ascending order. -/
theorem residual_gap (es : List Entry) (hs : es.Pairwise (fun x y => x.k < y.k))
    (C : ℚ) (hc : 1 ≤ C) (balance : C*(es.map Entry.factor).prod = 2) :
    1+1/(2:ℚ)^30 < C := by
  by_contra! cap
  let ss := es.filter (fun e => decide (e.k < 37))
  let ls := es.filter (fun e => decide (¬e.k < 37))
  have small : (ss.map Entry.root).Sublist smallR :=
    small_sublist ss (hs.filter _) (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
  have lim : (ls.map Entry.factor).prod ≤ tail 37 :=
    large_bound ls (hs.filter _) 37 (by decide) (fun e he =>
      Nat.le_of_not_lt (of_decide_eq_true (List.mem_filter.mp he).2))
  have split : (ss.map Entry.factor).prod*(ls.map Entry.factor).prod = (es.map Entry.factor).prod :=
    List.prod_map_filter_mul_prod_map_filter_not _ _ _
  let N : ℚ := (((ss.map Entry.root).map (·+1)).prod : ℕ)
  let X := (ss.map Entry.x).prod
  let B := (ls.map Entry.factor).prod
  have n0 : 0 ≤ N := by dsimp [N]; positivity
  have prod : C*B*N = 2*X := by
    change C*(ls.map Entry.factor).prod*(((ss.map Entry.root).map (·+1)).prod:ℕ)
      = 2*(ss.map Entry.x).prod
    rw [← all_eq, ← balance, ← split]; ring
  have lo : N ≤ 2*X := calc
    _ ≤ C*B*N := le_mul_of_one_le_left n0 (one_le_mul_of_one_le_of_one_le hc (all_one ls))
    _ = _ := prod
  have ub : C*B ≤ (1+1/(2:ℚ)^30)*tail 37 :=
    mul_le_mul cap lim (le_trans zero_le_one (all_one ls)) (by positivity)
  have hi := mul_le_mul_of_nonneg_right ub n0
  rw [prod] at hi
  apply OMA.DyadicBoxes.Mersenne.all_subsets _ (List.mem_sublists.mpr small) _ (all_fits ss)
  constructor
  · change N ≤ X * (2:ℚ)
    linarith
  · change X*((2*2^30*(2^35-1):ℕ):ℚ) ≤
      (((((ss.map Entry.root).map (·+1)).prod*(2^30+1)*2^35:ℕ)):ℚ)
    simp only [Nat.cast_mul]
    change X*(((2:ℕ):ℚ)*(2^30:ℕ)*(2^35-1:ℕ)) ≤ N*(2^30+1:ℕ)*(2^35:ℕ)
    norm_num [tail] at hi ⊢
    linarith

/-- The residual bound is independent of the order in which the chains are supplied. -/
theorem residual_gap_of_nodup (es : List Entry) (distinct : (es.map Entry.k).Nodup)
    (C : ℚ) (hc : 1 ≤ C) (balance : C*(es.map Entry.factor).prod = 2) :
    1+1/(2:ℚ)^30 < C := by
  let cmp := fun (x y : Entry) => decide (x.k ≤ y.k)
  let sorted := es.mergeSort cmp
  have perm : sorted.Perm es := es.mergeSort_perm cmp
  have soft : sorted.Pairwise (fun x y => x.k ≤ y.k) := by
    have p := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp [cmp]; omega) (by intro a b; simp [cmp]; omega) es
    simpa only [cmp,decide_eq_true_eq] using p
  have unique : sorted.Pairwise (fun x y => x.k ≠ y.k) :=
    List.pairwise_map.mp (((perm.map Entry.k).nodup_iff).mpr distinct)
  apply residual_gap sorted ((soft.and unique).imp (fun h => lt_of_le_of_ne h.1 h.2)) C hc
  rwa [(perm.map Entry.factor).prod_eq]

/-- At binary exponent at least 32 the uncovered odd components alone
contribute a factor strictly exceeding 1+2⁻³². -/
theorem uncovered_odd_gap (es : List Entry) (distinct : (es.map Entry.k).Nodup)
    (a : ℕ) (ha : 32 ≤ a) (R : ℚ) (hr : 1 ≤ R)
    (balance : ((1+1/(2:ℚ)^a)*R)*(es.map Entry.factor).prod = 2) :
    1+1/(2:ℚ)^32 < R := by
  have gap := residual_gap_of_nodup es distinct _ (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) hr) balance
  by_contra! small
  have h := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^32)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have ub := mul_le_mul (add_le_add_right h 1) small (zero_le_one.trans hr)
    (by positivity : (0:ℚ) ≤ 1+1/2^32)
  norm_num at ub gap
  linarith

end OMA.MersenneGap

#print axioms OMA.MersenneGap.residual_gap

#print axioms OMA.MersenneGap.uncovered_odd_gap
