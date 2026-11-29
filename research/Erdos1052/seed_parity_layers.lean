import coprime_seed

/-! Primes congruent to two modulo three with odd valuation in a binary successor. -/
namespace OMA.SeedParityLayers

private abbrev B (a : ℕ) := 2^a+1

noncomputable def marked (a : ℕ) : Finset ℕ :=
  (B a).primeFactors.filter (fun p => p%3=2 ∧ Odd ((B a).factorization p))

theorem odd_card {a : ℕ} (even : Even a) : Odd (marked a).card := by
  have res := OMA.CoprimeSeed.seed_mod_three even
  let test := fun p => p%3=2 ∧ Odd ((B a).factorization p)
  have comp (p) (pm : p ∈ (B a).primeFactors) :
      p^((B a).factorization p) ≡ (if test p then 2 else 1) [MOD 3] := by
    have no : p%3≠0 := by
      intro z
      have dv := (Nat.dvd_of_mod_eq_zero z).trans (Nat.dvd_of_mem_primeFactors pm)
      have := Nat.mod_eq_zero_of_dvd dv
      change (2^a+1)%3=0 at this
      omega
    have bound := Nat.mod_lt p (by decide : 0<3)
    by_cases two : p%3=2
    · have base : p ≡ 2 [MOD 3] := two
      have sq := (base.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])
      by_cases od : Odd ((B a).factorization p)
      · rw [if_pos (show test p from ⟨two,od⟩)]
        obtain ⟨k,eq⟩ := od
        rw [eq,pow_succ,pow_mul]
        simpa using (sq.pow k).mul base
      · rw [if_neg (show ¬test p from fun h => od h.2)]
        obtain ⟨k,eq⟩ := Nat.not_odd_iff_even.mp od
        rw [eq,←two_mul,pow_mul]
        simpa using sq.pow k
    · rw [if_neg (show ¬test p from fun h => two h.1)]
      have base : p ≡ 1 [MOD 3] := by change p%3=1; omega
      simpa using base.pow ((B a).factorization p)
  have prod := Nat.ModEq.prod comp
  rw [← Nat.prod_primeFactors_pow_factorization (by positivity : B a≠0),
    ← Finset.prod_filter test (fun _ : ℕ => 2),Finset.prod_const] at prod
  change B a ≡ 2^(marked a).card [MOD 3] at prod
  by_contra bad
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp bad
  rw [hk,←two_mul,pow_mul] at prod
  have sq := (by decide : 2^2 ≡ 1 [MOD 3]).pow k
  rw [one_pow] at sq
  have eq := prod.trans sq
  change (2^a+1)%3=1 at eq
  omega

private theorem persist {a p k : ℕ} (pos : 0<a) (pm : p ∈ marked a)
    (odd : Odd k) (miss : ¬p ∣ k) : p ∈ marked (a*k) := by
  obtain ⟨mem,pr,pv⟩ := Finset.mem_filter.mp pm
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
  have po : Odd p := pp.odd_of_ne_two (by
    intro eq
    subst p
    have d : 2 ∣ 2^a := dvd_pow_self 2 pos.ne'
    change 2 ∣ 2^a+1 at pd
    omega)
  have balance := OMA.ResidualExponentFactors.layer_valuation pp po pd odd
  rw [padicValNat.eq_zero_of_not_dvd miss,add_zero] at balance
  have dvdUp : p ∣ B (a*k) := by
    dsimp [B]; rw [pow_mul]
    simpa using pd.trans (odd.nat_add_dvd_pow_add_pow (2^a) 1)
  refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dvdUp,by positivity⟩,pr,?_⟩
  rw [Nat.factorization_def _ pp] at pv ⊢
  rwa [balance]

/-- Multiplying an even exponent by an odd integer never decreases the
number of marked primes, although individual marked primes can disappear. -/
theorem count_mono {a : ℕ} (pos : 0<a) (even : Even a) (k : ℕ) (odd : Odd k) :
    (marked a).card ≤ (marked (a*k)).card := by
  induction k using induction_on_primes with
  | zero => simp at odd
  | one => simp
  | prime_mul p k pp ih =>
    obtain ⟨po,ko⟩ := Nat.odd_mul.mp odd
    have kp := ko.pos
    have move : a*(p*k)=(a*k)*p := by ring
    rw [move]
    apply le_trans (ih ko)
    have old := odd_card (even.mul_right k)
    have new := odd_card ((even.mul_right k).mul_right p)
    have sub : (marked (a*k)).erase p ⊆ marked ((a*k)*p) := by
      intro q qm
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp qm
      have qp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
      exact persist (by positivity) mem po ((Nat.prime_dvd_prime_iff_eq qp pp).not.mpr ne)
    have le := (Finset.pred_card_le_card_erase (s:=marked (a*k)) (a:=p)).trans
      (Finset.card_le_card sub)
    obtain ⟨i,hi⟩ := old
    obtain ⟨j,hj⟩ := new
    omega

private theorem mark_once {a p : ℕ} (pp : p.Prime) (pr : p%3=2)
    (dvd : p ∣ B a) (once : ¬p^2 ∣ B a) : p ∈ marked a := by
  have nz : B a ≠ 0 := by positivity
  have lo := pp.factorization_pos_of_dvd nz dvd
  have hi := (pp.pow_dvd_iff_le_factorization nz).not.mp once
  refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dvd,nz⟩,pr,?_⟩
  rw [show (B a).factorization p=1 by omega]
  decide

private theorem at_least_three {a p q : ℕ} (even : Even a)
    (pm : p ∈ marked a) (qm : q ∈ marked a) (ne : p≠q) : 3≤(marked a).card := by
  have sub : ({p,q} : Finset ℕ) ⊆ marked a := by
    intro r h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  have le := Finset.card_le_card sub
  rw [Finset.card_pair ne] at le
  obtain ⟨k,hk⟩ := odd_card even
  omega

theorem marks50 : 3≤(marked 50).card := by
  apply at_least_three (p:=41) (q:=101) (by decide) <;>
    first | exact mark_once (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) | decide

theorem marks82 : 3≤(marked 82).card := by
  apply at_least_three (p:=5) (q:=10169) (by decide) <;>
    first | exact mark_once (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) | decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 2000000 in
theorem marks1418756 : 3≤(marked 1418756).card := by
  apply at_least_three (p:=17) (q:=964754081) (by decide) <;>
    first | exact mark_once (by norm_num) (by decide) (by decide +kernel) (by decide +kernel) | decide

/-- A unitary factor congruent to two modulo three contains a marked prime. -/
private theorem unit_mark {a u : ℕ} (hu : u%3=2) (hd : u ∣ B a)
    (co : u.Coprime (B a/u)) :
    ∃ p ∈ marked a, p ∣ u := by
  obtain ⟨p,pm,pr,pv⟩ := OMA.CoprimeSeed.odd_factor hu
  obtain ⟨pp,pd,un⟩ := Nat.mem_primeFactors.mp pm
  have nz : B a≠0 := by positivity
  have prod := Nat.mul_div_cancel' hd
  have other : B a/u≠0 := by intro z; rw [z,mul_zero] at prod; exact nz prod.symm
  have miss : ¬p ∣ B a/u := fun h => pp.not_dvd_one (co ▸ Nat.dvd_gcd pd h)
  have eq : (B a).factorization p = u.factorization p := by
    conv_lhs => rw [←prod,Nat.factorization_mul un other,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd miss,add_zero]
  refine ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pd.trans hd,nz⟩,pr,eq ▸ pv⟩,pd⟩

theorem marks2056 : 3≤(marked 2056).card := by
  obtain ⟨p,pm,pd⟩ := unit_mark (a:=2056) (u:=278174343833594068481)
    (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨q,qm,qd⟩ := unit_mark (a:=2056) (u:=18211911279109580438028380542026088481)
    (by decide) (by decide +kernel) (by decide +kernel)
  apply at_least_three (by decide) pm qm
  rintro rfl
  have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp pm).1
  exact pp.not_dvd_one (show p ∣ Nat.gcd 278174343833594068481 18211911279109580438028380542026088481 from Nat.dvd_gcd pd qd)

theorem marks410 : 5≤(marked 410).card := by
  have w (p : ℕ) (hp : p.Prime) (pr : p%3=2) (d : p ∣ B 410) (dd : ¬p^2 ∣ B 410) :=
    mark_once hp pr d dd
  have m1 := w 821 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
  have m2 := w 10169 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
  have m3 := w 43249589 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
  let u := 61213422340181
  obtain ⟨q,qm,qd⟩ := unit_mark (a:=410) (u:=u) (by decide) (by decide +kernel) (by decide +kernel)
  have s : ({821,10169,43249589} : Finset ℕ) ⊆ marked 410 := by
    intro r h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have notin : q ∉ ({821,10169,43249589} : Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> revert qd <;> decide
  have incl := Finset.insert_subset qm s
  have le := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem notin, show ({821,10169,43249589} : Finset ℕ).card=3 by decide] at le
  obtain ⟨k,hk⟩ := odd_card (by decide : Even 410)
  omega

private theorem two_steps {d p q m c : ℕ} (dp : 0<d) (even : Even d) (odd : Odd m)
    (start : p ∈ marked d) (next : q ∈ marked (d*p)) (fork : c≤(marked (d*p*q)).card) :
    p ∈ marked (d*m) ∨ q ∈ marked (d*m) ∨ c≤(marked (d*m)).card := by
  by_cases hp : p ∣ m
  · obtain ⟨k,rfl⟩ := hp
    obtain ⟨po,ko⟩ := Nat.odd_mul.mp odd
    rw [←mul_assoc]
    by_cases hq : q ∣ k
    · obtain ⟨l,rfl⟩ := hq
      rw [←mul_assoc]
      exact Or.inr (Or.inr (fork.trans (count_mono (by have := po.pos; have := (Nat.odd_mul.mp ko).1.pos; positivity)
        ((even.mul_right p).mul_right q) l (Nat.odd_mul.mp ko).2)))
    · exact Or.inr (Or.inl (persist (Nat.mul_pos dp po.pos) next ko hq))
  · exact Or.inl (persist dp start odd hp)

theorem twice_odd (m : ℕ) (odd : Odd m) :
    5 ∈ marked (2*m) ∨ 41 ∈ marked (2*m) ∨ 5≤(marked (2*m)).card := by
  exact two_steps (by decide) (by decide) odd
    (mark_once (by norm_num) (by decide) (by decide) (by decide))
    (mark_once (by norm_num) (by decide) (by decide) (by decide)) marks410

theorem four_times_odd (m : ℕ) (odd : Odd m) :
    17 ∈ marked (4*m) ∨ 354689 ∈ marked (4*m) ∨ 3≤(marked (4*m)).card := by
  have hi := marks1418756.trans (count_mono (a:=1418756) (by decide) (by decide) 17 (by decide))
  exact two_steps (by decide) (by decide) odd
    (mark_once (by norm_num) (by decide) (by decide) (by decide))
    (mark_once (by norm_num) (by decide) (by decide) (by decide)) hi

theorem eight_times_odd (m : ℕ) (odd : Odd m) :
    257 ∈ marked (8*m) ∨ 3≤(marked (8*m)).card := by
  by_cases h : 257 ∣ m
  · obtain ⟨k,rfl⟩ := h
    rw [←mul_assoc]
    exact Or.inr (marks2056.trans (count_mono (by decide) (by decide) k (Nat.odd_mul.mp odd).2))
  · exact Or.inl (persist (by decide) (mark_once (by norm_num) (by decide) (by decide) (by decide)) odd h)

end OMA.SeedParityLayers
#print axioms OMA.SeedParityLayers.count_mono
#print axioms OMA.SeedParityLayers.marks82
#print axioms OMA.SeedParityLayers.marks1418756
#print axioms OMA.SeedParityLayers.marks410
#print axioms OMA.SeedParityLayers.marks2056
#print axioms OMA.SeedParityLayers.twice_odd
#print axioms OMA.SeedParityLayers.four_times_odd
#print axioms OMA.SeedParityLayers.eight_times_odd
