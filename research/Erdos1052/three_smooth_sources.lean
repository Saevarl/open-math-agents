import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Bounds for paths whose roots have successors of the form 2^(i+1)*3^j.
The disjoint-path product estimate is due to @adammcarter. -/
namespace OMA.ThreeSmoothSources

def label (u : ℕ × ℕ) : ℕ := 2^(u.1+1)*3^u.2
def loss (u : ℕ × ℕ) : ℚ := 2/(label u : ℚ)

private theorem geom (x : ℚ) (hx : 0 ≤ x) (lt : x < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, x^k) ≤ 1/(1-x) := by
  induction n with
  | zero => simpa using (one_div_nonneg.mpr (sub_nonneg.mpr lt.le))
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    have h := mul_le_mul_of_nonneg_right ih hx
    have e : (1/(1-x))*x+1 = 1/(1-x) := by field_simp [ne_of_gt (sub_pos.mpr lt)]; ring
    linarith

theorem label_budget (A : Finset (ℕ × ℕ)) :
    ∑ u ∈ A, loss u ≤ 3 := by
  classical
  let i := 1 + A.sup Prod.fst
  let j := 1 + A.sup Prod.snd
  have sub : A ⊆ (Finset.range i) ×ˢ (Finset.range j) := by
    intro u hu
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.le_sup (f := Prod.fst) hu; dsimp [i]; omega),
      Finset.mem_range.mpr (by
      have := Finset.le_sup (f := Prod.snd) hu; dsimp [j]; omega)⟩
  have w (u : ℕ × ℕ) : loss u = (1/2:ℚ)^u.1*(1/3:ℚ)^u.2 := by
    simp [loss,label,pow_succ,div_eq_mul_inv,mul_comm,mul_assoc]
  calc
    _ ≤ ∑ u ∈ (Finset.range i) ×ˢ (Finset.range j), loss u :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intro u hu hn; rw [w]; positivity)
    _ = (∑ a ∈ Finset.range i, (1/2:ℚ)^a) * (∑ b ∈ Finset.range j, (1/3:ℚ)^b) := by
      simp only [w,Finset.sum_product,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ (1/(1-1/2:ℚ))*(1/(1-1/3:ℚ)) := mul_le_mul
      (geom _ (by norm_num) (by norm_num) _) (geom _ (by norm_num) (by norm_num) _)
      (by positivity) (by norm_num)
    _ = _ := by norm_num

theorem remaining_loss {A B : Finset (ℕ × ℕ)} (dis : Disjoint A B) :
    ∑ u ∈ A, loss u ≤ 3 - ∑ u ∈ B, loss u := by
  have h := label_budget (A ∪ B)
  rw [Finset.sum_union dis] at h
  linarith

/-- A finite window followed by the geometric path bound covers every
possible child on the far side of the window. -/
theorem outside_bound {c p Y : ℕ} (hc : 2 ≤ c) (hy : Y < p) (step : 2*c ≤ p+1) :
    ((p:ℚ)+1)/(p-1) ≤
      (((max (Y+1) (2*c-1) : ℕ) : ℚ)+1)/(((max (Y+1) (2*c-1) : ℕ) : ℚ)-1) := by
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti <;> omega

/-- Removing an additional set of repeated primes costs the paths they
affect and the abundancy of the removed prime powers. -/
theorem marked_budget {H Z A P : ℝ} (ht : 7*H < 1)
    (hz : Z ≤ 1/(1-H)) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (marked : A * (1-6*(Z-1)) ≤ 1) (powers : P ≤ 1/(1-H)) :
    A*P ≤ 1/(1-7*H) := by
  have h1 : 0 < 1-H := by linarith
  have h7 : 0 < 1-7*H := by linarith
  have zh := (le_div_iff₀ h1).mp hz
  have key : 1-7*H ≤ (1-H)*(1-6*(Z-1)) := by nlinarith
  have akey := mul_le_mul_of_nonneg_left key ha
  have second := mul_le_mul_of_nonneg_right marked h1.le
  have a : A*(1-7*H) ≤ 1-H := by nlinarith
  apply (le_div_iff₀ h7).mpr
  have mul := mul_le_mul_of_nonneg_right a hp
  have bound := (le_div_iff₀ h1).mp powers
  nlinarith

end OMA.ThreeSmoothSources
#print axioms OMA.ThreeSmoothSources.remaining_loss
#print axioms OMA.ThreeSmoothSources.outside_bound
#print axioms OMA.ThreeSmoothSources.marked_budget
