import Mathlib

/-! Along each assigned path a simple odd parent q divides the odd part of p+1.
Its remaining odd cofactor may exceed one. -/
namespace OMA.DivisorPaths

/-- Weight a step by the entire binary part of the larger prime plus one.
The current height minus one pays for that binary growth. -/
theorem step_bound {p q k d : ℕ} (hp : 0 < p) (hk : 0 < k) (hd : 0 < d)
    (step : q+1 = 2^k*p*d) : 2^k*(p-1) ≤ q-1 := by
  have htwo : 2 ≤ 2^k := Nat.le_self_pow hk.ne' _
  have large : 2^k*p ≤ q+1 := step ▸ Nat.le_mul_of_pos_right _ hd
  have sub : 2^k*(p-1) + 2^k = 2^k*p := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- In a finite path from r to p, s is the total binary valuation paid by
the vertices after the root. -/
inductive Path (r : ℕ) : ℕ → ℕ → Prop
  | root (h : 2 ≤ r) : Path r r 0
  | next {p q s k d} (prev : Path r p s) (hp : 0 < p) (hk : 0 < k) (hd : 0 < d)
      (step : q+1 = 2^k*p*d) : Path r q (s+k)

theorem path_bound {r p s : ℕ} (ch : Path r p s) : 2^s*(r-1) ≤ p-1 := by
  induction ch with
  | root h => simp
  | @next p q s k d prev hp hk hd step ih =>
    calc
      _ = 2^k*(2^s*(r-1)) := by rw [pow_add]; ring
      _ ≤ 2^k*(p-1) := Nat.mul_le_mul_left _ ih
      _ ≤ q-1 := step_bound hp hk hd step

/-- Including the root, the binary weight of a whole path is at most
log₂(2(p−1)), where p is its terminal. -/
theorem total_weight {r p s k : ℕ} (ch : Path r p s) (hr : 3 ≤ r)
    (rootBinary : 2^k ∣ r+1) : 2^(k+s) ≤ 2*(p-1) := by
  have h := path_bound ch
  have hroot := Nat.le_of_dvd (Nat.succ_pos r) rootBinary
  have hratio : 2^k ≤ 2*(r-1) := by omega
  calc
    _ = 2^k*2^s := pow_add _ _ _
    _ ≤ (2*(r-1))*2^s := Nat.mul_le_mul_right _ hratio
    _ = 2*(2^s*(r-1)) := by ring
    _ ≤ 2*(p-1) := Nat.mul_le_mul_left _ h

/-- A path below a marked prime has bounded total abundance even when other
simple parents or repeated prime factors enter some of its successors. -/
inductive MarkedPath (r : ℕ) : ℕ → ℚ → Prop
  | start (hr : 3 ≤ r) : MarkedPath r r (1+1/(r:ℚ))
  | grow {p q A} (prev : MarkedPath r p A) (growth : 2*p-1 ≤ q) :
      MarkedPath r q (A*(1+1/(q:ℚ)))

theorem marked_path_bound {r p A} (path : MarkedPath r p A) :
    3 ≤ p ∧ 0 < A ∧ A*(p:ℚ)/((p:ℚ)-1) ≤ ((r:ℚ)+1)/((r:ℚ)-1) := by
  induction path with
  | start hr =>
    have pos : (0:ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    refine ⟨hr,by positivity,?_⟩
    have eqn : (1+1/(r:ℚ))*r = r+1 := by field_simp
    rw [eqn]
  | @grow p q A prev growth ih =>
    obtain ⟨hp,ha,upper⟩ := ih
    have hq : 3 ≤ q := by omega
    have ppos : (1:ℚ) < p := by exact_mod_cast (by omega : 1 < p)
    have qpos : (1:ℚ) < q := by exact_mod_cast (by omega : 1 < q)
    have grow : (2:ℚ)*p ≤ q+1 := by exact_mod_cast (by omega : 2*p ≤ q+1)
    refine ⟨hq,by positivity,le_trans ?_ upper⟩
    have eqn : (1+1/(q:ℚ))*q = q+1 := by field_simp
    rw [mul_assoc,eqn]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr grow)]

/-- The scalar estimates used after deleting the repeated components and
their affected paths, with all constants checked in the rational field. -/
theorem repeated_budget {a : ℕ} (ha : 38 ≤ a) {H : ℚ} (hH : H ≤ 1/(2:ℚ)^39) :
    (1+1/(2:ℚ)^a)/((1-5*H)*(1-1/(2:ℚ)^59)) < 1+1/(2:ℚ)^36 := by
  have hA := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^38)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  norm_num at hH hA ⊢
  apply (div_lt_iff₀ (by linarith)).mpr
  linarith

end OMA.DivisorPaths
#print axioms OMA.DivisorPaths.total_weight

#print axioms OMA.DivisorPaths.marked_path_bound
#print axioms OMA.DivisorPaths.repeated_budget
