import Mathlib

/-! A bounded number of odd unitary abundancy factors has a uniform gap from 2. -/

namespace OMA.OddComponentGap

open Filter Topology
open scoped Pointwise

/-- The odd integer in a factor ranges over all odd integers at least three. -/
noncomputable def factor (t : ℕ) : ℝ := ((2*t+4 : ℕ) : ℝ) / (2*t+3 : ℕ)

def factors : Set ℝ := insert 1 (Set.range factor)

/-- The factor 1 allows products of fewer than the given number of factors. -/
def products : ℕ → Set ℝ
  | 0 => {1}
  | r + 1 => factors * products r

private theorem compactFactors : IsCompact factors := by
  have h : Tendsto (fun t : ℕ => 2*t+3) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ 2*t+3 by omega) tendsto_id
  have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h
  have hl : Tendsto factor atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add hz using 1
    · funext t
      simp [factor]
      field_simp
      ring
    · norm_num
  exact hl.isCompact_insert_range

private theorem compactProducts (r : ℕ) : IsCompact (products r) := by
  induction r with
  | zero => exact isCompact_singleton
  | succ r ih => exact compactFactors.mul ih

private def Good (x : ℝ) : Prop :=
  x = 1 ∨ x ∈ Set.range factor ∨ ∃ a b : ℕ, Odd b ∧ x = ((4*a : ℕ) : ℝ) / b

private theorem goodFactorMul (t : ℕ) {x : ℝ} (hx : Good x) : Good (factor t * x) := by
  rcases hx with rfl | ⟨s, rfl⟩ | ⟨a, b, hb, rfl⟩
  · exact Or.inr (Or.inl ⟨t, by simp⟩)
  · right; right
    refine ⟨(t+2)*(s+2), (2*t+3)*(2*s+3), ?_, ?_⟩
    · exact (show Odd (2*t+3) from ⟨t+1, by omega⟩).mul ⟨s+1, by omega⟩
    · unfold factor
      push_cast
      rw [div_mul_div_comm]
      congr 1
      ring
  · right; right
    refine ⟨(2*t+4)*a, (2*t+3)*b, ?_, ?_⟩
    · exact (show Odd (2*t+3) from ⟨t+1, by omega⟩).mul hb
    · unfold factor
      push_cast
      rw [div_mul_div_comm]
      congr 1
      ring

private theorem goodProducts {r : ℕ} {x : ℝ} (hx : x ∈ products r) : Good x := by
  induction r generalizing x with
  | zero => exact Or.inl (Set.mem_singleton_iff.mp hx)
  | succ r ih =>
    obtain ⟨f, hf, y, hy, rfl⟩ := Set.mem_mul.mp hx
    rcases hf with rfl | ⟨t, rfl⟩
    · simpa using ih hy
    · exact goodFactorMul t (ih hy)

private theorem two_not_good : ¬ Good 2 := by
  rintro (h | ⟨t, h⟩ | ⟨a, b, hb, h⟩)
  · norm_num at h
  · have hd : ((2*t+3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hh := (div_eq_iff hd).mp h
    push_cast at hh
    linarith only [hh, Nat.cast_nonneg (α := ℝ) t]
  · obtain ⟨k, rfl⟩ := hb
    have hd : ((2*k+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have he := (eq_div_iff hd).mp h
    have : 2 * (2*k+1) = 4*a := by exact_mod_cast he
    omega

/-- The gap is uniform in the odd integers forming the factors. -/
theorem exists_gap (r : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ products r, ε ≤ |x-2| := by
  have h2 : (2 : ℝ) ∉ products r := fun hx => two_not_good (goodProducts hx)
  obtain ⟨ε, hε, hh⟩ := Metric.isOpen_iff.mp (compactProducts r).isClosed.isOpen_compl 2 h2
  refine ⟨ε, hε, fun x hx => ?_⟩
  by_contra! h
  exact hh (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using h)) hx

private theorem oddFactor {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) :
    (1 + 1 / (q : ℝ)) ∈ factors := by
  obtain ⟨t, rfl⟩ := hodd
  cases t with
  | zero => omega
  | succ t =>
    apply Set.mem_insert_of_mem
    refine ⟨t, ?_⟩
    unfold factor
    push_cast
    field_simp
    ring

private theorem listProduct (qs : List ℕ) (hq : ∀ q ∈ qs, Odd q ∧ 3 ≤ q) :
    (qs.map (fun q => 1 + 1 / (q : ℝ))).prod ∈ products qs.length := by
  induction qs with
  | nil => exact Set.mem_singleton 1
  | cons q qs ih =>
    obtain ⟨ho, hb⟩ := hq q (by simp)
    exact Set.mem_mul.mpr ⟨_, oddFactor ho hb, _, ih (fun t ht => hq t (by simp [ht])), rfl⟩

/-- Concrete version for lists of at most r odd prime powers, or any odd integers at least 3. -/
theorem uniform_odd_product_gap (r : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ qs : List ℕ, qs.length ≤ r →
      (∀ q ∈ qs, Odd q ∧ 3 ≤ q) → ε ≤ |(qs.map (fun q => 1 + 1 / (q : ℝ))).prod - 2| := by
  have hm : Monotone products := monotone_nat_of_le_succ fun i x hx =>
    Set.mem_mul.mpr ⟨1, Set.mem_insert 1 _, x, hx, one_mul x⟩
  obtain ⟨ε,hε,sep⟩ := exists_gap r
  exact ⟨ε, hε, fun qs hl hq => sep _ (hm hl (listProduct qs hq))⟩

end OMA.OddComponentGap

#print axioms OMA.OddComponentGap.uniform_odd_product_gap
