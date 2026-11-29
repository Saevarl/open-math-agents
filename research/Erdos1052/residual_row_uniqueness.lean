import Mathlib

namespace OMA.ResidualRowUniqueness

theorem scaled_successor {z d t : ℝ} (hz : 1 < z) (hd : 2 ≤ d) (ht : 1 < t) :
    ((z+1)/d)^t < (z^t+1)/d := by
  have hc := (strictConvexOn_rpow ht).2 (show z ∈ Set.Ici 0 by exact le_trans zero_le_one hz.le)
    (show (1 : ℝ) ∈ Set.Ici 0 by simp) hz.ne'
    (show 0 < (1/2 : ℝ) by norm_num) (show 0 < (1/2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_one, Real.one_rpow] at hc
  have mid : ((z+1)/2)^t < (z^t+1)/2 := by
    rwa [show (1/2 : ℝ)*z+1/2 = (z+1)/2 by ring,
      show (1/2 : ℝ)*z^t+1/2 = (z^t+1)/2 by ring] at hc
  have dpos : 0 < d := by linarith
  have hp : 0 < 2/d := by positivity
  have small : 2/d ≤ 1 := (div_le_one dpos).2 hd
  have scale : (2/d)^t ≤ 2/d := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp small ht.le
  calc
    ((z+1)/d)^t = (2/d)^t * ((z+1)/2)^t := by
      rw [← Real.mul_rpow hp.le (by positivity)]
      congr 1
      ring
    _ ≤ (2/d)*((z+1)/2)^t := mul_le_mul_of_nonneg_right scale (Real.rpow_nonneg (by positivity) _)
    _ < (2/d)*((z^t+1)/2) := mul_lt_mul_of_pos_left mid hp
    _ = _ := by ring

/-- Positive prime bases are determined by their exponents, binary
multipliers, and the odd valuations in a finite closed set of rows. -/
theorem rows_unique {ι : Type*} [Fintype ι] (e : ι → ℕ) (b : ι → ι → ℕ)
    (d : ι → ℝ) (he : ∀ i, 0 < e i) (hd : ∀ i, 2 ≤ d i)
    (x y : ι → ℝ) (hx : ∀ i, 1 < x i) (hy : ∀ i, 1 < y i)
    (row_x : ∀ i, ((x i)^(e i)+1)/d i = ∏ j, (x j)^(b i j))
    (row_y : ∀ i, ((y i)^(e i)+1)/d i = ∏ j, (y j)^(b i j)) : x = y := by
  classical
  suffices le_of_rows : ∀ (u v : ι → ℝ), (∀ i, 1 < u i) → (∀ i, 1 < v i) →
      (∀ i, ((u i)^(e i)+1)/d i = ∏ j, (u j)^(b i j)) →
      (∀ i, ((v i)^(e i)+1)/d i = ∏ j, (v j)^(b i j)) → ∀ i, v i ≤ u i by
    funext i
    exact le_antisymm (le_of_rows y x hy hx row_y row_x i) (le_of_rows x y hx hy row_x row_y i)
  intro u v hu hv ru rv i
  by_contra! hi
  let _ : Nonempty ι := ⟨i⟩
  let ratio := fun j => Real.log (v j) / Real.log (u j)
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  let t := ratio r
  have hlog j := Real.log_pos (hu j)
  have ht : 1 < t := lt_of_lt_of_le ((one_lt_div (hlog i)).2
    (Real.log_lt_log (zero_lt_one.trans (hu i)) hi)) (hr i (Finset.mem_univ i))
  have upper j : v j ≤ (u j)^t := by
    apply (Real.le_rpow_iff_log_le (zero_lt_one.trans (hv j)) (zero_lt_one.trans (hu j))).2
    exact (div_le_iff₀ (hlog j)).mp (hr j (Finset.mem_univ j))
  have at_root : (u r)^t = v r := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans (hu r))]
    change Real.exp (Real.log (u r) * (Real.log (v r) / Real.log (u r))) = v r
    rw [show Real.log (u r) * (Real.log (v r) / Real.log (u r)) = Real.log (v r) by
      field_simp [(hlog r).ne'], Real.exp_log (zero_lt_one.trans (hv r))]
  have dominated : (∏ j, (v j)^(b r j)) ≤ (∏ j, (u j)^(b r j))^t := by
    calc
      _ ≤ ∏ j, ((u j)^t)^(b r j) := Finset.prod_le_prod (fun j _ =>
        pow_nonneg (zero_le_one.trans (hv j).le) _) (fun j _ =>
        pow_le_pow_left₀ (zero_le_one.trans (hv j).le) (upper j) _)
      _ = _ := by
        simp_rw [Real.rpow_pow_comm (zero_le_one.trans (hu _).le)]
        exact Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (zero_le_one.trans (hu j).le) _) _
  have hstrict := scaled_successor (one_lt_pow₀ (hu r) (he r).ne') (hd r) ht
  rw [← Real.rpow_pow_comm (zero_le_one.trans (hu r).le), at_root, ru, rv] at hstrict
  exact (not_lt_of_ge dominated) hstrict

end OMA.ResidualRowUniqueness
#print axioms OMA.ResidualRowUniqueness.rows_unique
