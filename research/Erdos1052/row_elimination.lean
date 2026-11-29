import Mathlib

/-! Reduction of prime-power monomials and the determinant used for an odd row. -/
namespace OMA.RowElimination

open Finset Matrix

variable {ι R A : Type*} [Fintype ι] [DecidableEq ι]
variable [CommRing R] [CommRing A] [Algebra R A]

def term (x : ι → A) (b : ι → ℕ) : A := ∏ i, x i ^ b i

omit [DecidableEq ι] in
private lemma term_add (x : ι → A) (b c : ι → ℕ) :
    term x (b+c) = term x b * term x c := by
  simp [term, pow_add, prod_mul_distrib]

private lemma term_single (x : ι → A) (i : ι) (d : ℕ) :
    term x (Pi.single i d) = x i ^ d := by
  classical
  unfold term
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

def weight (w b : ι → ℕ) := ∑ i, b i * w i

omit [DecidableEq ι] in
private lemma weight_add (w b c : ι → ℕ) :
    weight w (b+c) = weight w b + weight w c := by
  simp [weight, add_mul, sum_add_distrib]

private lemma weight_single (w : ι → ℕ) (i : ι) (d : ℕ) :
    weight w (Pi.single i d) = d * w i := by
  unfold weight
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- If replacing a pure power strictly lowers weight, the bounded monomials
span all monomials over the coefficient ring, including when the rows cycle. -/
theorem bounded_monomials_span (x : ι → A) (c : ι → R) (d w : ι → ℕ)
    (m : ι → ι → ℕ)
    (lower : ∀ i, weight w (m i) < d i * w i)
    (rows : ∀ i, x i ^ d i = c i • term x (m i) - 1) (b : ι → ℕ) :
    term x b ∈ Submodule.span R {v | ∃ t : ι → ℕ, (∀ i, t i < d i) ∧ v = term x t} := by
  classical
  generalize hg : weight w b = g
  induction g using Nat.strong_induction_on generalizing b with
  | h g ih =>
    by_cases bounded : ∀ i, b i < d i
    · exact Submodule.subset_span ⟨b, bounded, rfl⟩
    push Not at bounded
    obtain ⟨i, hi⟩ := bounded
    let s : ι → ℕ := Pi.single i (d i)
    let t := b - s
    have hs : s ≤ b := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa [s] using hi
      · simp [s, Pi.single_eq_of_ne hji]
    have hb : t + s = b := tsub_add_cancel_of_le hs
    have hwt : weight w t + d i * w i = g := by
      rw [← weight_single w i (d i), ← weight_add, ← hg, hb]
    have hlow := lower i
    have ht := ih (weight w t) (by omega) t rfl
    have htm := ih (weight w (t + m i)) (by rw [weight_add]; omega) (t + m i) rfl
    have heq : term x b = c i • term x (t + m i) - term x t := by
      rw [← hb, term_add, term_single, rows, term_add, mul_sub, mul_one, mul_smul_comm]
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ htm) ht

/-- The vector of evaluated monomials contains the constant monomial one. -/
theorem determinant_annihilates {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℤ) (v : κ → ℤ) (i : κ) (hunit : v i = 1) (z c : ℤ)
    (heval : (c • M) *ᵥ v = z • v) :
    (z • (1 : Matrix κ κ ℤ) - c • M).det = 0 := by
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := i)
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heval, sub_self]
  · rw [hunit]
    exact one_mem _

/-- Killing the even root coefficient leaves just the pure power in the determinant. -/
theorem determinant_after_specialization {κ S : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing S] (f : R →+* S) (z c : R) (M : Matrix κ κ R) (hc : f c = 0) :
    f ((z • (1 : Matrix κ κ R) - c • M).det) = (f z)^(Fintype.card κ) := by
  rw [RingHom.map_det]
  have h : f.mapMatrix (z • (1 : Matrix κ κ R) - c • M) = f z • (1 : Matrix κ κ S) := by
    ext i j
    by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij, hc]
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one]

end OMA.RowElimination
