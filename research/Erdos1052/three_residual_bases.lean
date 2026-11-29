import Mathlib

/-! Lower bound after removing small reciprocal losses and exact three-component completion. -/
namespace OMA.ThreeResidualBases

theorem gap_after_losses (H T core P : ℚ) (hH : H ≤ 1/4096) (hT : T ≤ 2*H)
    (hcore : 501/1000 ≤ core) (hP : core-H-T ≤ P) : (1+1/4096)/2 < P := by
  linarith

theorem three_component_bound (U V x y z : ℤ) (hV : 0 ≤ V)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : U*x*y*z = V*(x+1)*(y+1)*(z+1)) : (U-V)*x ≤ 7*V := by
  have hy : 1 ≤ y := hx.trans hxy
  have hz : 1 ≤ z := hy.trans hyz
  have h1 : x*y ≤ y*z := by nlinarith [mul_nonneg (sub_nonneg.mpr (hxy.trans hyz)) (by omega : 0 ≤ y)]
  have h2 : x*z ≤ y*z := mul_le_mul_of_nonneg_right hxy (by omega)
  have h3 : y ≤ y*z := by nlinarith [mul_nonneg (by omega : 0 ≤ y) (by omega : 0 ≤ z-1)]
  have h4 : z ≤ y*z := by nlinarith [mul_nonneg (by omega : 0 ≤ z) (by omega : 0 ≤ y-1)]
  have h5 : x*y + x*z + y*z + x + y + z + 1 ≤ 7*(y*z) := by omega
  have he : (U-V)*x*(y*z) = V*(x*y+x*z+y*z+x+y+z+1) := by linear_combination h
  have hn : (U-V)*x*(y*z) ≤ (7*V)*(y*z) := calc
    _ = _ := he
    _ ≤ V*(7*(y*z)) := mul_le_mul_of_nonneg_left h5 hV
    _ = _ := by ring
  exact le_of_mul_le_mul_right hn (mul_pos (by omega) (by omega))

end OMA.ThreeResidualBases
