import seed_primes
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Count primes outside the binary successor by balancing odd prime multiplicities. -/
namespace OMA.NonseedCount

open ArithmeticFunction
/-- Odd prime factors counted with multiplicity. -/
def oddCount (x : ℕ) := cardFactors x - x.factorization 2

private theorem split_two {x : ℕ} (hx : 0<x) :
    ∃ t, 0<t ∧ x=2^(x.factorization 2)*t ∧ oddCount x=cardFactors t := by
  obtain ⟨t,ht⟩ := Nat.ordProj_dvd x 2
  change x = 2^(x.factorization 2)*t at ht
  have tpos : 0<t := by by_contra! h; simp [show t=0 by omega] at ht; omega
  have count := congrArg (fun k => cardFactors k) ht
  rw [cardFactors_mul (by positivity) tpos.ne',cardFactors_apply_prime_pow Nat.prime_two] at count
  exact ⟨t,tpos,ht,by unfold oddCount; omega⟩

private theorem count_le {x : ℕ} (hx : 0<x) : x.factorization 2 ≤ cardFactors x := by
  obtain ⟨t,ht,he,-⟩ := split_two hx
  have h := congrArg (fun k => cardFactors k) he
  rw [cardFactors_mul (by positivity) ht.ne',cardFactors_apply_prime_pow Nat.prime_two] at h
  omega

private theorem pure {x : ℕ} (hx : 0<x) (h : oddCount x=0) : x=2^(x.factorization 2) := by
  obtain ⟨t,ht,he,hc⟩ := split_two hx
  have := cardFactors_eq_zero_iff_eq_zero_or_one.mp (hc ▸ h)
  simpa [show t=1 by omega] using he

private theorem additive {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    oddCount (x*y)=oddCount x+oddCount y := by
  simp only [oddCount,cardFactors_mul hx.ne' hy.ne',Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply]
  have := count_le hx
  have := count_le hy
  omega

private theorem count_prod (S : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ p ∈ S, 0<f p) :
    oddCount (S.prod f)=S.sum (fun p => oddCount (f p)) := by
  induction S using Finset.induction_on with
  | empty => simp [oddCount]
  | @insert p S hp ih =>
    have p0 := pos p (Finset.mem_insert_self p S)
    have s0 := fun r hr => pos r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp,additive p0 (Finset.prod_pos s0),ih s0,Finset.sum_insert hp]

private theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) :
    cardFactors (2^n.factorization 2+1) +
      ∑ p ∈ n.primeFactors.erase 2, oddCount (1+p^n.factorization p) =
      ∑ p ∈ n.primeFactors.erase 2, n.factorization p := by
  have eq := congrArg oddCount (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [count_prod _ _ (by intros; omega),additive (by decide) hn.2] at eq
  have twoZero : oddCount 2=0 := by simp [oddCount,Nat.prime_two.factorization,cardFactors_apply_prime Nat.prime_two]
  rw [twoZero,zero_add] at eq
  have erase := Finset.sum_erase_add (s:=n.primeFactors) (fun p => oddCount (1+p^n.factorization p)) two
  have fac : cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [cardFactors_eq_sum_factorization]; rfl
  have ea := Finset.sum_erase_add (s:=n.primeFactors) (fun p => n.factorization p) two
  have ha := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors two)
  have odd : ¬2 ∣ 1+2^n.factorization 2 := by
    have := dvd_pow_self 2 ha.ne'
    omega
  rw [show oddCount (1+2^n.factorization 2)=cardFactors (2^n.factorization 2+1) by
    simp [oddCount,Nat.factorization_eq_zero_of_not_dvd odd,add_comm]] at erase
  change _ = cardFactors n - n.factorization 2 at eq
  omega

/-- Upper bound on the number of seed prime factors, counting multiplicity.
A pure binary successor contributes one slot, as does each excess odd exponent. -/
theorem seed_multiplicity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) :
    cardFactors (2^n.factorization 2+1) ≤
      ((n.primeFactors.erase 2).filter (fun p => oddCount (1+p^n.factorization p)=0)).card +
      ∑ p ∈ n.primeFactors.erase 2, (n.factorization p-1) := by
  let S := n.primeFactors.erase 2
  let f := fun p : ℕ => oddCount (1+p^n.factorization p)
  have he := balance hn two
  have positive : ∀ p ∈ S, 1≤n.factorization p := by
    intro p hp
    have hm := (Finset.mem_erase.mp hp).2
    exact (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
  have ex : S.sum (fun p => n.factorization p-1) + S.card = S.sum (fun p => n.factorization p) := by
    calc
      _ = S.sum (fun p => n.factorization p-1) + S.sum (fun _ => 1) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp => by have := positive p hp; omega
  have atLeast : (S.filter (fun p => f p ≠ 0)).card ≤ S.sum f := by
    calc
      _ = ∑ _p ∈ S.filter (fun p => f p ≠ 0), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => f p ≠ 0), f p := Finset.sum_le_sum fun p hp =>
        Nat.pos_of_ne_zero (Finset.mem_filter.mp hp).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
  have parts := Finset.card_filter_add_card_filter_not (s:=S) (fun p => f p=0)
  change (S.filter (fun p => f p=0)).card + (S.filter (fun p => f p ≠ 0)).card = S.card at parts
  change cardFactors _ + S.sum f = S.sum _ at he
  change cardFactors _ ≤ (S.filter (fun p => f p=0)).card + S.sum _
  omega

/-- Odd prime divisors outside the binary successor. -/
def outside (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p ∣ 2^n.factorization 2+1)

/-- Sum of the exponent excesses of odd prime divisors. -/
def excess (n : ℕ) := ∑ p ∈ n.primeFactors.erase 2, (n.factorization p-1)

private theorem pure_seed_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sm : p ∈ n.primeFactors.erase 2) (seed : p ∣ 2^n.factorization 2+1)
    (hc : oddCount (1+p^n.factorization p)=0) : p=3 := by
  obtain ⟨po,pm⟩ := Finset.mem_erase.mp sm
  have prime := Nat.prime_of_mem_primeFactors pm
  have he := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have val := OMA.SeedPrimes.binary_return (e:=n.factorization p) prime po seed
  have val' : (1+p^n.factorization p).factorization 2 ≤ 2 := by
    simpa [Nat.factorization_def _ Nat.prime_two,add_comm] using val
  have size := (pure (by omega : 0<1+p^n.factorization p) hc).le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) val')
  have low : p ≤ p^n.factorization p := Nat.le_self_pow he.ne' _
  have := prime.two_le
  norm_num at size
  omega

private theorem distinct_le {B : ℕ} (hB : B≠0) : B.primeFactors.card ≤ cardFactors B := by
  rw [cardFactors_eq_sum_factorization]
  change _ ≤ ∑ p ∈ B.primeFactors, B.factorization p
  calc
    _ = ∑ _p ∈ B.primeFactors, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hB (Nat.dvd_of_mem_primeFactors hp))

/-- The support is controlled by the count of nonseed primes and the odd
exponent excess, independently of the sizes of all the primes. -/
theorem support_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ 2*(outside n).card+excess n+2 := by
  classical
  by_cases two : 2 ∈ n.primeFactors
  · let S := n.primeFactors.erase 2
    let B := 2^n.factorization 2+1
    let roots := S.filter (fun p => oddCount (1+p^n.factorization p)=0)
    have sub : roots ⊆ insert 3 (outside n) := by
      intro p hp
      obtain ⟨sm,hc⟩ := Finset.mem_filter.mp hp
      by_cases seed : p ∣ B
      · exact (pure_seed_three hn sm seed hc) ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨sm,seed⟩)
    have rootCount := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have seeds := seed_multiplicity hn two
    change cardFactors B ≤ roots.card + excess n at seeds
    have incl : S.filter (fun p => p ∣ B) ⊆ B.primeFactors := by
      intro p hp
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hm).2,
        hd,Nat.succ_ne_zero _⟩
    have cnt : B.primeFactors.card ≤ cardFactors B := distinct_le (Nat.succ_ne_zero _)
    have split := Finset.card_filter_add_card_filter_not (s:=S) (fun p => p ∣ B)
    change (S.filter (fun p => p ∣ B)).card + (outside n).card = S.card at split
    have total : S.card + 1 = n.primeFactors.card := Finset.card_erase_add_one two
    have := (Finset.card_le_card incl).trans cnt
    omega
  · have hd : ¬2 ∣ n := fun h => two (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,hn.2.ne'⟩)
    have h := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
    rw [padicValNat.eq_zero_of_not_dvd hd] at h
    omega

/-- Beyond a cutoff at least three, count the odd tail using twice its nonseed
count, the number of small pure binary successors, and the odd exponent excess. -/
theorem tail_count {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) (hX : 3≤X) :
    ((n.primeFactors.erase 2).filter (fun p => X<p)).card ≤
      2*((outside n).filter (fun p => X<p)).card +
      ((n.primeFactors.erase 2).filter (fun p => p≤X ∧ oddCount (1+p^n.factorization p)=0)).card +
      excess n := by
  classical
  let S := n.primeFactors.erase 2
  let B := 2^n.factorization 2+1
  let tail := S.filter (fun p => X<p)
  let large := (outside n).filter (fun p => X<p)
  let roots := S.filter (fun p => oddCount (1+p^n.factorization p)=0)
  let small := S.filter (fun p => p≤X ∧ oddCount (1+p^n.factorization p)=0)
  have cover : roots ⊆ small ∪ large := by
    intro p hp
    obtain ⟨mem,hc⟩ := Finset.mem_filter.mp hp
    by_cases hi : p≤X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,hi,hc⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,?_⟩,by omega⟩
      intro seed
      have := pure_seed_three hn mem seed hc
      omega
  have rootCount := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have all := seed_multiplicity hn two
  change cardFactors B ≤ roots.card+excess n at all
  have incl : tail ⊆ B.primeFactors ∪ large := by
    intro p hp
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hp
    by_cases seed : p ∣ B
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hm).2,seed,Nat.succ_ne_zero _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,seed⟩,hi⟩)
  have cnt := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have hB : B.primeFactors.card ≤ cardFactors B := distinct_le (Nat.succ_ne_zero _)
  change tail.card ≤ 2*large.card+small.card+excess n
  omega

/-- For each joint bound on nonseed count and odd exponent excess there are
only finitely many unitary perfect numbers. -/
theorem finite_bounded (T E : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ (outside n).card ≤ T ∧ excess n ≤ E}.Finite := by
  refine ((Set.finite_Iic (2*T+E+2)).biUnion (fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)).subset ?_
  rintro n ⟨hn,ht,he⟩
  have := support_bound hn
  exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨hn,rfl⟩

end OMA.NonseedCount
#print axioms OMA.NonseedCount.seed_multiplicity
#print axioms OMA.NonseedCount.support_bound
#print axioms OMA.NonseedCount.finite_bounded

#print axioms OMA.NonseedCount.tail_count
