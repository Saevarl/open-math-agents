import Mathlib

namespace OMA.ResidualSeedCount
open Finset

/-- A uniform bound on the loss from prime factors smaller than a chosen threshold. -/
theorem product_bound (S T : Finset ℕ) (base loss : ℕ)
    (small : ∀ U ∈ T.powerset, base^U.card ≤ loss * ∏ p ∈ U, p)
    (large : ∀ p ∈ S, p ∉ T → base ≤ p) :
    base^S.card ≤ loss * ∏ p ∈ S, p := by
  classical
  let U := S ∩ T
  let V := S \ T
  have hdis : Disjoint U V := by
    simp [U,V,Finset.disjoint_left]
    tauto
  have hun : U ∪ V = S := by ext p; simp [U,V]; tauto
  have hs := small U (Finset.mem_powerset.mpr Finset.inter_subset_right)
  have hv : base^V.card ≤ ∏ p ∈ V, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => large p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
  calc
    base^S.card = base^U.card * base^V.card := by rw [← hun, Finset.card_union_of_disjoint hdis, pow_add]
    _ ≤ (loss * ∏ p ∈ U, p) * ∏ p ∈ V, p := Nat.mul_le_mul hs hv
    _ = loss * ∏ p ∈ S, p := by rw [← hun, Finset.prod_union hdis, Nat.mul_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem small_odd_primes :
    ∀ U ∈ ({3,5,7,11,13,17,19,23,29,31} : Finset ℕ).powerset,
      32^U.card ≤ 2^16 * ∏ p ∈ U, p := by decide

end OMA.ResidualSeedCount
