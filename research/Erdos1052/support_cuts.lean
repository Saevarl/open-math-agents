import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Data.Nat.GCD.BigOperators

/-! Strong connectivity of the prime-successor graph of a unitary perfect number. -/
namespace OMA.SupportCuts

private theorem crosses {x y u v : ℕ} (hx : 0 < x) (hxu : x < u)
    (hyv : y < v) (balance : u*v=2*x*y) : ¬ u.Coprime y := by
  intro co
  have hd : u ∣ 2*x*y := ⟨v,balance.symm⟩
  obtain ⟨k,hk⟩ := co.dvd_of_dvd_mul_right hd
  have ksmall : k < 2 := by
    by_contra! big
    have := Nat.mul_le_mul_left u big
    omega
  have kpos : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    simp [this] at hk
    omega
  have : k=1 := by omega
  rw [this,mul_one] at hk
  rw [hk] at balance
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0<u) balance
  omega

/-- Every nontrivial cut of the support has an outgoing successor edge.
Thus every prime in a unitary perfect number is reachable from every other. -/
theorem outgoing {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (sub : T ⊆ n.primeFactors) (ht : T.Nonempty)
    (hu : (n.primeFactors \ T).Nonempty) :
    ∃ p ∈ T, ∃ q ∈ n.primeFactors \ T, q ∣ p^(n.factorization p)+1 := by
  classical
  let U := n.primeFactors \ T
  let f := fun p : ℕ => p^n.factorization p
  let g := fun p : ℕ => 1+f p
  have up : U ⊆ n.primeFactors := Finset.sdiff_subset
  have pos {p} (hp : p ∈ n.primeFactors) : 0 < f p :=
    pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  have lt_prod (V : Finset ℕ) (hs : V ⊆ n.primeFactors) (hv : V.Nonempty) :
      V.prod f < V.prod g :=
    Finset.prod_lt_prod_of_nonempty (fun _ hp => pos (hs hp))
      (fun p _ => by change f p < 1 + f p; omega) hv
  have eqf : U.prod f * T.prod f = n :=
    (Finset.prod_sdiff sub).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have eqg : U.prod g * T.prod g = 2*n :=
    (Finset.prod_sdiff sub).trans (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  have balance : T.prod g * U.prod g = 2*T.prod f*U.prod f := by
    rw [mul_comm (T.prod g),eqg,← eqf]
    ac_rfl
  have cross := crosses (Finset.prod_pos (fun _ hp => pos (sub hp)))
    (lt_prod T sub ht) (lt_prod U up hu) balance
  by_contra! h
  apply cross
  refine Nat.coprime_prod_left_iff.mpr (fun p hp => Nat.coprime_prod_right_iff.mpr (fun q hq => ?_))
  have no : ¬ q ∣ g p := by simpa [g,f,add_comm] using h p hp q hq
  exact (((Nat.mem_primeFactors.mp (up hq)).1.coprime_iff_not_dvd.mpr no).symm).pow_right _

end OMA.SupportCuts
#print axioms OMA.SupportCuts.outgoing
