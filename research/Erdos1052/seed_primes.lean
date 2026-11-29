import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! An odd prime in the binary successor can return at most two binary factors. -/
namespace OMA.SeedPrimes

theorem not_seven {a q : ℕ} (hq : q.Prime) (hd : q ∣ 2^a+1) : q % 8 ≠ 7 := by
  intro hm
  let _ : Fact q.Prime := ⟨hq⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p:=q) (by omega)).2 (Or.inr hm)
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).2 hd
  push_cast at hz
  have heq : (2 : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have hn := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).1 (heq ▸ hs.pow a)
  omega

theorem binary_return {a q e : ℕ} (hq : q.Prime) (qodd : q ≠ 2) (hd : q ∣ 2^a+1) :
    padicValNat 2 (q^e+1) ≤ 2 := by
  have h := not_seven hq hd
  have cyc : q^e % 8 ≠ 7 := by
    have ho := hq.odd_of_ne_two qodd
    have residues : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 := by
      have := Nat.odd_iff.mp ho
      omega
    have powers : ∀ k : ℕ, q^k % 8 = 1 ∨ q^k % 8 = q % 8 := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with ih|ih <;> rcases residues with hh|hh|hh <;> simp [ih,hh]
    rcases powers e with hh|hh <;> omega
  by_contra! big
  have dv : 2^3 ∣ q^e+1 :=
    (padicValNat_dvd_iff_le (p:=2) (a:=q^e+1) (n:=3) (by omega)).mpr big
  change 8 ∣ q^e+1 at dv
  omega

end OMA.SeedPrimes
#print axioms OMA.SeedPrimes.not_seven
#print axioms OMA.SeedPrimes.binary_return
