import support_cuts
import Mathlib.Combinatorics.Enumerative.Composition
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! A deterministic encoding of unitary perfect numbers by prime-power exponents. -/

namespace OMA.ForcedExponentCode

private def components (n : ℕ) (T : Finset ℕ) := T.prod (fun p => p ^ n.factorization p)
private def successors (n : ℕ) (T : Finset ℕ) := T.prod (fun p => 1 + p ^ n.factorization p)

private def nextPrime (T : Finset ℕ) (s : ℕ) : ℕ :=
  if h : (s.primeFactors \ T).Nonempty then (s.primeFactors \ T).min' h else 0

/-- Recover the number from a table of small exponents and a list of large-prime
exponents in the order in which previously processed successors force their bases. -/
def replay (y : ℕ) (small : ℕ → ℕ) : ℕ → Finset ℕ → ℕ → ℕ → List ℕ → ℕ
  | 0, _, n, _, _ => n
  | k+1, T, n, s, es =>
    let p := nextPrime T s
    if p = 0 then n else
      let z := p ^ (if p ≤ y then small p else es.headD 0)
      replay y small k (insert p T) (z*n) ((1+z)*s) (if p ≤ y then es else es.drop 1)

private theorem frontier_subset {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (sub : T ⊆ n.primeFactors) (two : 2 ∈ T) :
    (successors n T).primeFactors \ T ⊆ n.primeFactors \ T := by
  intro p h
  obtain ⟨mem, outside⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp mem
  have allRows : successors n T ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, hn.2.ne'⟩, outside⟩
  rcases hp.dvd_mul.mp (hd.trans allRows) with hit | hit
  · exact False.elim (outside ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hit ▸ two))
  · exact hit

private theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (sub : T ⊆ n.primeFactors) (two : 2 ∈ T) (proper : T ≠ n.primeFactors) :
    nextPrime T (successors n T) ∈ n.primeFactors \ T := by
  have rem : (n.primeFactors \ T).Nonempty := Finset.sdiff_nonempty.mpr (fun h => proper (Finset.Subset.antisymm sub h))
  obtain ⟨p, hp, q, hq, hd⟩ := OMA.SupportCuts.outgoing hn sub ⟨2,two⟩ rem
  have hq' := Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1
  have hs : (successors n T).primeFactors \ T |>.Nonempty := by
    refine ⟨q,Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq'.1, ?_, ?_⟩, (Finset.mem_sdiff.mp hq).2⟩⟩
    · rw [add_comm] at hd
      exact hd.trans (Finset.dvd_prod_of_mem _ hp)
    · exact (Finset.prod_pos (fun p (_ : p ∈ T) => by change 0 < 1+p^n.factorization p; omega) : 0 < successors n T).ne'
  rw [nextPrime, dif_pos hs]
  exact frontier_subset hn sub two (Finset.min'_mem _ hs)

private theorem reconstruct {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : ℕ → ℕ) (agree : ∀ p ≤ y, small p = n.factorization p) (fuel : ℕ)
    {T : Finset ℕ} (sub : T ⊆ n.primeFactors) (two : 2 ∈ T)
    (enough : n.primeFactors.card ≤ T.card + fuel) :
    ∃ es : List ℕ, (∀ e ∈ es, 0 < e) ∧
      (y+1)^es.sum * components n T ≤ n ∧
      replay y small fuel T (components n T) (successors n T) es = n := by
  induction fuel generalizing T with
  | zero =>
    have eqT := Finset.eq_of_subset_of_card_le sub (by simpa using enough)
    have total : components n T = n := by
      rw [eqT]
      exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    exact ⟨[],by simp,by simp [total],by simp [replay,total]⟩
  | succ k ih =>
    by_cases eqT : T = n.primeFactors
    · have empty : ((successors n T).primeFactors \ T) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have := frontier_subset hn sub two hp
        simp [eqT] at this
      have total : components n T = n := by
        rw [eqT]
        exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
      exact ⟨[],by simp,by simp [total],by simp [replay,nextPrime,empty,total]⟩
    · let p := nextPrime T (successors n T)
      obtain ⟨mem, fresh⟩ := Finset.mem_sdiff.mp (forced hn sub two eqT)
      have hp := (Nat.mem_primeFactors.mp mem).1
      have hnz : p ≠ 0 := hp.ne_zero
      have fs : insert p T ⊆ n.primeFactors := Finset.insert_subset mem sub
      have fc : n.primeFactors.card ≤ (insert p T).card + k := by
        rw [Finset.card_insert_of_notMem fresh]
        omega
      obtain ⟨es, pos, mass, rec⟩ := ih fs (Finset.mem_insert_of_mem two) fc
      let e := n.factorization p
      have ep : 0 < e := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      have nstep : components n (insert p T) = p^e * components n T := Finset.prod_insert fresh
      have sstep : successors n (insert p T) = (1+p^e) * successors n T := Finset.prod_insert fresh
      rw [nstep] at mass
      rw [nstep,sstep] at rec
      have zpos : 1 ≤ p^e := Nat.one_le_pow _ _ hp.pos
      by_cases low : p ≤ y
      · refine ⟨es,pos,?_,?_⟩
        · exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ zpos)) mass
        · simpa [replay, p, if_neg hnz, if_pos low, agree _ low, e] using rec
      · refine ⟨e :: es, by simpa [ep] using pos, ?_, ?_⟩
        · simp only [List.sum_cons, pow_add]
          calc
            _ ≤ (p^e * (y+1)^es.sum) * components n T :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
            _ = _ := by ac_rfl
            _ ≤ n := mass
        · simpa [replay, p, if_neg hnz, if_neg low, e] using rec

/-- Every unitary perfect number has a deterministic encoding. The product budget
bounds the sum of the listed exponents without any restriction on the support. -/
theorem has_code {n y fuel : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hy : 2 ≤ y)
    (small : ℕ → ℕ) (agree : ∀ p ≤ y, small p = n.factorization p)
    (enough : n.primeFactors.card ≤ fuel + 1) :
    ∃ es : List ℕ, (∀ e ∈ es, 0 < e) ∧
      (y+1)^es.sum * 2^(small 2) ≤ n ∧
      replay y small fuel {2} (2^(small 2)) (1+2^(small 2)) es = n := by
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  simpa [components,successors,agree 2 hy] using
    reconstruct hn small agree fuel (T := {2}) (Finset.singleton_subset_iff.mpr mem)
      (Finset.mem_singleton_self 2) (by simpa [Nat.add_comm] using enough)


private abbrev Table (X y : ℕ) := Fin (y+1) → Fin (Nat.log 2 X + 1)

private def lookup {X y : ℕ} (t : Table X y) (p : ℕ) : ℕ :=
  if h : p < y+1 then (t ⟨p,h⟩).val else 0

open scoped Classical

/-- Uniform bound for all unitary perfect numbers up to a value cutoff, with
a freely chosen cutoff for the primes recorded in the exponent table. -/
theorem count_le (X y : ℕ) (hy : 2 ≤ y) :
    ((Finset.range (X+1)).filter Erdos1052.IsUnitaryPerfect).card ≤
      (Nat.log 2 X + 1)^(y+1) * 2^Nat.log (y+1) X := by
  classical
  let M := Nat.log (y+1) X
  let decode (c : Table X y × Composition (M+1)) :=
    replay y (lookup c.1) X {2} (2^(lookup c.1 2)) (1+2^(lookup c.1 2)) c.2.blocks.tail
  have cover : (Finset.range (X+1)).filter Erdos1052.IsUnitaryPerfect ⊆ Finset.univ.image decode := by
    intro n hit
    obtain ⟨inRange,hn⟩ := Finset.mem_filter.mp hit
    have bounded : n ≤ X := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using inRange
    have expBound (p : ℕ) : n.factorization p ≤ Nat.log 2 X := by
      by_cases hp : p.Prime
      · apply Nat.le_log_of_pow_le (by decide)
        exact (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.ordProj_le p hn.2.ne').trans bounded)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    let t : Table X y := fun p => ⟨n.factorization p, Nat.lt_succ_of_le (expBound p)⟩
    have agree (p : ℕ) (h : p ≤ y) : lookup t p = n.factorization p := by
      simp [lookup,t,Nat.lt_succ_of_le h]
    have sub : n.primeFactors ⊆ Finset.range (X+1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hp)).trans bounded))
    obtain ⟨es,pos,mass,back⟩ := has_code hn hy (lookup t) agree
      (by simpa using Finset.card_le_card sub : n.primeFactors.card ≤ X+1)
    have sumBound : es.sum ≤ M := by
      apply Nat.le_log_of_pow_le (by omega)
      exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide) (n := lookup t 2))).trans (mass.trans bounded)
    let parts : Composition (M+1) := {
      blocks := (M+1-es.sum) :: es
      blocks_pos := by
        intro e he
        rcases List.mem_cons.mp he with h | h
        · omega
        · exact pos e h
      blocks_sum := by simp only [List.sum_cons]; omega }
    exact Finset.mem_image.mpr ⟨(t,parts),Finset.mem_univ _,back⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp [Fintype.card_prod, composition_card, M]

end OMA.ForcedExponentCode
#print axioms OMA.ForcedExponentCode.has_code
#print axioms OMA.ForcedExponentCode.count_le
