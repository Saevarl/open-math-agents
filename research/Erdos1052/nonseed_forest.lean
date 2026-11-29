import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib.Algebra.BigOperators.Associated

/-! The odd simple-prime descendants of a repeated row cancel completely in
its partial unitary abundancy product. The construction is due to Gemini Neon. -/
namespace OMA.NonseedForest

open OMA.R_Erdos1052_erdos_1052_R1

/-- Follow an odd successor only when its base lies outside the prescribed repeated bases. -/
def Edge (n : ℕ) (R : Finset ℕ) (p q : ℕ) : Prop :=
  q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ∉ R ∧ q ∣ 1+p^n.factorization p

/-- Root row with all its reachable simple descendants. -/
noncomputable def block (n : ℕ) (R : Finset ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter (Relation.ReflTransGen (Edge n R) r)

private theorem member {n r q : ℕ} {R : Finset ℕ} :
    q ∈ block n R r ↔ q ∈ n.primeFactors ∧ Relation.ReflTransGen (Edge n R) r q := by
  classical
  simp [block]

private theorem row_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (sub : S ⊆ n.primeFactors) : (∏ p ∈ S, (1+p^n.factorization p)) ∣ 2*n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.prod_dvd_prod_of_subset _ _ _ sub

private theorem parent {n r q : ℕ} {R : Finset ℕ} (hr : r ∈ n.primeFactors)
    (hq : q ∈ block n R r) (diff : q≠r) :
    ∃ p ∈ block n R r, Edge n R p q := by
  rcases (member.mp hq).2.cases_tail with eq | ⟨p,earlier,edge⟩
  · exact (diff eq).elim
  · have pm : p ∈ n.primeFactors := by
      rcases earlier.cases_tail with eq|⟨_,_,last⟩
      · exact eq ▸ hr
      · exact last.1
    exact ⟨p,member.mpr ⟨pm,earlier⟩,edge⟩

/-- At every odd prime outside the prescribed bases, the valuations in the
numerator and denominator of the full descendant block agree. -/
theorem cancellation {n r q : ℕ} {R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ R → n.factorization p=1)
    (root : r ∈ R) (hr : r ∈ n.primeFactors) (hq : q.Prime) (odd : q ≠ 2) (away : q ∉ R) :
    (∏ p ∈ block n R r, (1+p^n.factorization p)).factorization q =
    (∏ p ∈ block n R r, p^n.factorization p).factorization q := by
  classical
  let S := block n R r
  let N := ∏ p ∈ S, (1+p^n.factorization p)
  have sn : S ⊆ n.primeFactors := fun _ hp => (member.mp hp).1
  have pos : 0<N := Finset.prod_pos (by intro p _; omega)
  have dv : N ∣ 2*n := row_dvd hn sn
  have full : (2*n).factorization q = n.factorization q := by
    rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
      Finsupp.single_apply,if_neg (Ne.symm odd),zero_add]
  rw [factorization_ppart sn]
  change N.factorization q = if q ∈ S then n.factorization q else 0
  by_cases inside : q ∈ S
  · rw [if_pos inside,simple q (sn inside) odd away]
    have ne : q ≠ r := fun eq => away (eq ▸ root)
    obtain ⟨p,pm,edge⟩ := parent hr inside ne
    have divides : q ∣ N := edge.2.2.2.trans (Finset.dvd_prod_of_mem _ pm)
    have low := hq.factorization_pos_of_dvd pos.ne' divides
    have high := (Nat.factorization_le_iff_dvd pos.ne' (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr dv q
    rw [full,simple q (sn inside) odd away] at high
    omega
  · rw [if_neg inside]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro divides
    have qn : q ∣ n := (hq.dvd_mul.mp (divides.trans dv)).resolve_left (fun hd =>
      odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd))
    obtain ⟨p,pm,edge⟩ := (hq.prime.dvd_finsetProd_iff _).mp divides
    have qm := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
    exact inside (member.mpr ⟨qm,(member.mp pm).2.tail ⟨qm,odd,away,edge⟩⟩)

/-- A simple odd factor can occur in only one supplier row. -/
theorem unique_supplier {n q p b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (qo : q ≠ 2) (one : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
    (hit : q ∣ 1+p^n.factorization p) (hitb : q ∣ 1+b^n.factorization b) : p=b := by
  classical
  by_contra pp
  have subset : ({b,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hb
    · exact hp
  have dbl := row_dvd hn subset
  rw [Finset.prod_pair (Ne.symm pp)] at dbl
  have sq : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hitb hit).trans dbl
  have prime := Nat.prime_of_mem_primeFactors qm
  have bound := (prime.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn.2.ne')).mp sq
  rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_apply,if_neg (Ne.symm qo),zero_add,one] at bound
  omega

/-- Each descendant other than the root lies outside the binary successor.
A factor in the seed would spend the same simple prime twice. -/
theorem no_seed {n r q : ℕ} {R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ R → n.factorization p=1)
    (hr : r ∈ n.primeFactors) (ro : r ≠ 2) (inside : q ∈ block n R r) (diff : q≠r) :
    ¬q ∣ 2^n.factorization 2+1 := by
  classical
  intro seed
  obtain ⟨p,pm,edge⟩ := parent hr inside diff
  obtain ⟨qm,qo,away,hit⟩ := edge
  have pp : p ≠ 2 := by
    rcases (member.mp pm).2.cases_tail with eq|⟨_,_,last⟩
    · exact eq ▸ ro
    · exact last.2.1
  exact pp (unique_supplier hn qm qo (simple q qm qo away) (member.mp pm).1 two hit
    (by simpa [add_comm] using seed))

/-- Distinct repeated roots have disjoint blocks of simple descendants. -/
theorem disjoint_blocks {n r b : ℕ} {R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ R → n.factorization p=1)
    (rr : r ∈ R) (br : b ∈ R) (hr : r ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
    (diff : r ≠ b) : Disjoint (block n R r) (block n R b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  have paths := (member.mp hq).2
  have other := (member.mp hq').2
  clear hq hq'
  induction paths with
  | refl =>
    rcases other.cases_tail with eq | ⟨_,_,last⟩
    · exact diff eq
    · exact last.2.2.1 rr
  | @tail p q earlier edge ih =>
    rcases other.cases_tail with eq | ⟨x,xpath,xedge⟩
    · exact edge.2.2.1 (eq ▸ br)
    · have base {z t : ℕ} (hz : z ∈ n.primeFactors)
          (path : Relation.ReflTransGen (Edge n R) z t) : t ∈ n.primeFactors := by
        rcases path.cases_tail with eq | ⟨_,_,last⟩
        · exact eq ▸ hz
        · exact last.1
      have sup := unique_supplier hn edge.1 edge.2.1 (simple q edge.1 edge.2.1 edge.2.2.1)
        (base hr earlier) (base hb xpath) edge.2.2.2 xedge.2.2.2
      exact ih (sup ▸ xpath)

/-- The block ratio is strictly between one and two. This makes every
remaining tail in the logarithmic argument strictly positive. -/
theorem strict_ratio {n r : ℕ} {R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (ro : r ≠ 2) :
    let S := block n R r
    let D := ∏ p ∈ S, p^n.factorization p
    let N := ∏ p ∈ S, (1+p^n.factorization p)
    D<N ∧ N<2*D := by
  classical
  let S := block n R r
  let U := n.primeFactors \ S
  let f := fun p : ℕ => p^n.factorization p
  let g := fun p : ℕ => 1+p^n.factorization p
  have sub : S ⊆ n.primeFactors := fun _ hp => (member.mp hp).1
  have left : S.Nonempty := ⟨r,member.mpr ⟨hr,.refl⟩⟩
  have no : 2 ∉ S := by
    intro h
    rcases (member.mp h).2.cases_tail with eq|⟨_,_,edge⟩
    · exact ro eq.symm
    · exact edge.2.1 rfl
  have right : U.Nonempty := ⟨2,Finset.mem_sdiff.mpr ⟨two,no⟩⟩
  have strict (V : Finset ℕ) (vsub : V ⊆ n.primeFactors) (hv : V.Nonempty) :
      V.prod f < V.prod g := Finset.prod_lt_prod_of_nonempty
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (vsub hp)).pos _)
    (fun p _ => by change p^n.factorization p < 1+p^n.factorization p; omega) hv
  have a := strict S sub left
  have b := strict U Finset.sdiff_subset right
  have posS : 0 < S.prod f := Finset.prod_pos
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (sub hp)).pos _)
  have eqf : U.prod f * S.prod f = n :=
    (Finset.prod_sdiff sub).trans (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have eqg : U.prod g * S.prod g = 2*n :=
    (Finset.prod_sdiff sub).trans (prod_eq_two_mul hn)
  change S.prod f < S.prod g ∧ S.prod g < 2*S.prod f
  refine ⟨a,?_⟩
  by_contra! bad
  have one := Nat.mul_le_mul_left (U.prod g) bad
  have more := Nat.mul_lt_mul_of_pos_right b (show 0<2*S.prod f by omega)
  nlinarith only [one,more,eqf,eqg]

end OMA.NonseedForest
#print axioms OMA.NonseedForest.cancellation
#print axioms OMA.NonseedForest.no_seed
#print axioms OMA.NonseedForest.unique_supplier
#print axioms OMA.NonseedForest.disjoint_blocks
#print axioms OMA.NonseedForest.strict_ratio
