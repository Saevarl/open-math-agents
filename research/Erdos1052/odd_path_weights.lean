import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Computable upper bounds for paths of primes congruent to 1 modulo 3.
The comparison with the unrestricted path uses the Graham-style weight
inequalities proved by @adammcarter. -/
namespace OMA.OddPathWeights

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step B_anti one_add_le_B)

def basic (c : ℕ) : ℚ := ((c:ℚ)+1)/(c-1)

def successor (c j : ℕ) : ℕ := 2*(1+3*j)*c-1

private theorem grows {c j : ℕ} (_hc : 2 ≤ c) : 2*c ≤ successor c j + 1 := by
  unfold successor
  have : 2*c ≤ 2*(1+3*j)*c := Nat.mul_le_mul_right c (by omega)
  omega

private theorem grows_index {c i j : ℕ} (h : i ≤ j) : successor c i ≤ successor c j :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_right c (by omega)) 1

private def choice (live : ℕ → Bool) (v : ℕ → ℚ) (c : ℕ) (j : Fin 23) : ℚ :=
  if j.val < 22 ∧ live (successor c j.val) then v (successor c j.val)
  else basic (successor c 22)

/-- Take the largest admissible continuation through the requested depth.
The last entry bounds every multiplier from 67 onward. -/
def weight (live : ℕ → Bool) : ℕ → ℕ → ℚ
  | 0,c => basic c
  | d+1,c => (1+1/(c:ℚ)) * Finset.univ.sup' Finset.univ_nonempty (choice live (weight live d) c)

private theorem lower_basic {c : ℕ} (hc : 2 ≤ c) : 1 ≤ basic c :=
  (show (1:ℚ) ≤ 1+1/(c:ℚ) by linarith [show (0:ℚ) ≤ 1/(c:ℚ) by positivity]).trans (one_add_le_B hc)

theorem depth_le (live : ℕ → Bool) (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    weight live (d+1) c ≤ weight live d c := by
  induction d generalizing c with
  | zero =>
    change (1+1/(c:ℚ))*_ ≤ basic c
    apply le_trans _ (B_step hc (grows (j := 0) hc))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sup'_le
    intro j _
    unfold choice
    split <;> apply B_anti (by have := grows (j := 0) hc; omega) (grows_index (Nat.zero_le _))
  | succ d ih =>
    change (1+1/(c:ℚ))*_ ≤ (1+1/(c:ℚ))*_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sup'_le
    intro j hj
    apply le_trans _ (Finset.le_sup' (f := choice live (weight live d) c) hj)
    unfold choice
    split
    · exact ih (by have := grows (j := j.val) hc; omega)
    · rfl

theorem upper_basic (live : ℕ → Bool) (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    weight live d c ≤ basic c := by
  induction d with
  | zero => rfl
  | succ d ih => exact (depth_le live d hc).trans ih

theorem lower (live : ℕ → Bool) (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    1+1/(c:ℚ) ≤ weight live d c := by
  cases d with
  | zero => exact one_add_le_B hc
  | succ d =>
    have h := Finset.le_sup' (f := choice live (weight live d) c)
      (Finset.mem_univ (22 : Fin 23))
    change basic (successor c 22) ≤ _ at h
    exact le_mul_of_one_le_right (by positivity) ((lower_basic (by have := grows (j := 22) hc; omega)).trans h)

theorem continuation {live : ℕ → Bool} (primes : ∀ p, p.Prime → live p = true)
    (d : ℕ) {c j : ℕ} (hc : 2 ≤ c) (prime : (successor c j).Prime) :
    (1+1/(c:ℚ))*weight live d (successor c j) ≤ weight live d c := by
  cases d with
  | zero => exact B_step hc (grows hc)
  | succ d =>
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs : 2 ≤ successor c j := by have := grows (j := j) hc; omega
    by_cases hj : j < 22
    · let i : Fin 23 := ⟨j,by omega⟩
      have h := Finset.le_sup' (f := choice live (weight live d) c) (Finset.mem_univ i)
      apply (depth_le live d hs).trans
      simpa only [choice,i,hj,primes _ prime,and_self,if_true] using h
    · have h := Finset.le_sup' (f := choice live (weight live d) c) (Finset.mem_univ (22 : Fin 23))
      change basic (successor c 22) ≤ _ at h
      exact (upper_basic live (d+1) hs).trans ((B_anti (by have := grows (j := 22) hc; omega)
        (grows_index (by omega : 22 ≤ j))).trans h)

theorem continuation_of_dvd {live : ℕ → Bool} (primes : ∀ p, p.Prime → live p = true)
    (d : ℕ) {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (mc : c = 3 ∨ c%3=1) (mp : p = 3 ∨ p%3=1) (div : c ∣ p+1) :
    (1+1/(c:ℚ))*weight live d p ≤ weight live d c := by
  have size := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2 hp hp2 div
  have c2 := hc.two_le
  have mP : p%3=1 := mp.resolve_left (by omega)
  have mC : c%3=1 := mc.resolve_left (by rintro rfl; omega)
  have cop := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have two : 2 ∣ p+1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  obtain ⟨u,hu⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd cop two div
  have mod := congrArg (fun k : ℕ ↦ k%3) hu
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2 c, mP, mC] at mod
  norm_num at mod
  have u3 : u%3=1 := by omega
  have eq : p = successor c (u/3) := by
    have ue : u = 1+3*(u/3) := by omega
    unfold successor
    rw [← Nat.mul_right_comm, ←ue, ←hu]
    omega
  rw [eq]
  exact continuation primes d hc.two_le (eq ▸ hp)

private def shortChoice (live : ℕ → Bool) (v : ℕ → ℚ) (c : ℕ) (i : Fin 8) : ℚ :=
  if i.val < 7 ∧ live (successor c i.val) then v (successor c i.val) else basic (successor c 7)

/-- An inexpensive rational majorant. At primes above 10000 use the
unrestricted cap, and at smaller vertices group indices seven and up. -/
def capped (live : ℕ → Bool) : ℕ → ℕ → ℚ
  | 0,c => basic c
  | depth+1,c => if 10000 < c then basic c else
    (1+1/(c:ℚ))*Finset.univ.sup' Finset.univ_nonempty (shortChoice live (capped live depth) c)

theorem weight_le_capped (live : ℕ → Bool) (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    weight live d c ≤ capped live d c := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih =>
    rw [capped]
    split
    · exact upper_basic live (d+1) hc
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sup'_le
      intro j _
      have fallback := Finset.le_sup' (f := shortChoice live (capped live d) c)
        (Finset.mem_univ (7 : Fin 8))
      change basic (successor c 7) ≤ _ at fallback
      have from7 (k : ℕ) (hk : 7 ≤ k) : basic (successor c k) ≤ basic (successor c 7) :=
        B_anti (by have := grows (j := 7) hc; omega) (grows_index hk)
      by_cases good : j.val < 7 ∧ live (successor c j.val) = true
      · let i : Fin 8 := ⟨j.val,by omega⟩
        have h := Finset.le_sup' (f := shortChoice live (capped live d) c) (Finset.mem_univ i)
        have k := ih (c := successor c j.val) (by have := grows (j := j.val) hc; omega)
        rw [choice,if_pos ⟨by omega,good.2⟩]
        apply k.trans
        simpa only [shortChoice,i,good,and_self,if_true] using h
      · unfold choice
        split
        · rename_i livej
          have ge : 7 ≤ j.val := by by_contra! h; exact good ⟨h,livej.2⟩
          exact (upper_basic live d (by have := grows (j := j.val) hc; omega)).trans
            ((from7 j.val ge).trans fallback)
        · exact (from7 22 (by decide)).trans fallback

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

def sieve (n : ℕ) : Bool := smallPrimes.all fun p ↦ n == p || n % p != 0

theorem sieve_prime (n : ℕ) (pr : n.Prime) : sieve n = true := by
  have valid : ∀ p ∈ smallPrimes, p.Prime := by decide
  apply List.all_eq_true.mpr
  intro p hp
  by_cases eq : n=p
  · simp [eq]
  · have h : ¬ p ∣ n := fun hd ↦ eq ((Nat.prime_dvd_prime_iff_eq (valid p hp) pr).mp hd).symm
    simpa [eq,Nat.dvd_iff_mod_eq_zero] using h

end OMA.OddPathWeights

#print axioms OMA.OddPathWeights.continuation

#print axioms OMA.OddPathWeights.continuation_of_dvd

#print axioms OMA.OddPathWeights.weight_le_capped
