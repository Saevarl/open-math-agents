import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! A prime in a prescribed progression simultaneously supplies a missing denominator and
controls the normalized error at a finite set of primes. -/

namespace OMA.OnePrimeCompletion

/-- Given s/(s+k)<1, a prime q can clear the whole denominator of
s(q+1)/(s+k) while prescribing its residue modulo M. -/
theorem complete {s k M : ℕ} (hs : 0 < s) (hk : 0 < k) (hM : 0 < M)
    (hsu : s.Coprime ((s+k)*M)) (hku : k.Coprime ((s+k)*M)) (B : ℕ) :
    ∃ q u : ℕ, B < q ∧ q.Prime ∧ 0 < u ∧ u < q ∧
      s*(q+1) = (s+k)*u ∧ u ≡ q [MOD M] := by
  let L := (s+k)*M
  have : NeZero L := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hM)⟩
  let S : (ZMod L)ˣ := ZMod.unitOfCoprime s hsu
  let K : (ZMod L)ˣ := ZMod.unitOfCoprime k hku
  obtain ⟨q,hq,hp,hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (Units.isUnit (S*K⁻¹)) (max B s)
  have hkq : (k:ZMod L)*q = s := by
    change (K:ZMod L)*q = (S:ZMod L)
    rw [hres, Units.val_mul, mul_left_comm, Units.mul_inv, mul_one]
  have congr : s*(q+1) ≡ (s+k)*q [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    linear_combination -hkq
  have hd : s+k ∣ s*(q+1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (congr.of_dvd (dvd_mul_right _ _)).trans ((dvd_mul_right _ _).modEq_zero_nat)
  obtain ⟨u,hu⟩ := hd
  have hmax : s < q := (le_max_right _ _).trans_lt hq
  have hsq : s < k*q := hmax.trans_le (by simpa using Nat.mul_le_mul_right q hk)
  refine ⟨q,u,(le_max_left _ _).trans_lt hq,hp,?_,?_,hu,?_⟩
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hu
    omega
  · apply (Nat.mul_lt_mul_left (by omega : 0 < s+k)).mp
    rw [← hu, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  · apply Nat.ModEq.mul_left_cancel' (by omega : s+k ≠ 0)
    rwa [← hu]

end OMA.OnePrimeCompletion

#print axioms OMA.OnePrimeCompletion.complete
