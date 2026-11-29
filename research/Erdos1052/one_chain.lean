import Mathlib

/-! The upper dyadic prefixes of a positive rational cannot trace a single infinite path
of odd primes p with successive primes of the form 2^k p - 1. -/

namespace OMA.OneChain

def upper (m d t : ℕ) := 2^t*m/d+1

private theorem drop_bits (m d t h : ℕ) :
    (upper m d (t+h)-1)/2^h = upper m d t-1 := by
  simp only [upper, Nat.add_sub_cancel]
  rw [Nat.div_div_eq_div_mul, pow_add,
    show 2^t*2^h*m = (2^t*m)*2^h by ring]
  exact Nat.mul_div_mul_right _ _ (by positivity)

private theorem between_endpoints {m d s k u p q : ℕ} (hu : 0 < u) (huk : u < k)
    (hstep : q+1 = 2^k*p) (hq : upper m d (s+k) = q) :
    Even (upper m d (s+u)) := by
  obtain ⟨h,he⟩ := Nat.exists_eq_add_of_le huk.le
  have hh : 0 < h := by omega
  have hd := drop_bits m d (s+u) h
  rw [Nat.add_assoc, ← he, hq] at hd
  let v := 2^u*p
  have eq : q+1 = v*2^h := by rw [hstep,he,pow_add]; dsimp [v]; ring
  have hv : 0 < v := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at eq
  have h2 : 2 ≤ 2^h := Nat.le_self_pow hh.ne' _
  have hv' : (v-1)*2^h + 2^h = v*2^h := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hdiv : (q-1)/2^h = v-1 := Nat.div_eq_of_lt_le (by omega) (by
    rw [show v-1+1=v by omega]; omega)
  have hup : 0 < upper m d (s+u) := Nat.zero_lt_succ _
  rw [hdiv] at hd
  have heq : upper m d (s+u)=v := by omega
  rw [heq]
  exact (even_two.pow_of_ne_zero hu.ne').mul_right _

private theorem prefixes_even_or_prime {m d : ℕ} (p s k : ℕ → ℕ) (hs : s 0 = 0)
    (hk : ∀ i, 0 < k i) (hsucc : ∀ i, s (i+1) = s i + k i)
    (hstep : ∀ i, p (i+1)+1=2^(k i)*p i)
    (hprime : ∀ i, (p i).Prime) (heq : ∀ i, upper m d (s i) = p i) (t : ℕ) :
    Even (upper m d t) ∨ (upper m d t).Prime := by
  have bound : ∀ i, i ≤ s i := by
    intro i; induction i with
    | zero => omega
    | succ i ih => rw [hsucc]; have := hk i; omega
  suffices H : ∀ i j, j ≤ s i → Even (upper m d j) ∨ (upper m d j).Prime from H t t (bound t)
  intro i; induction i with
  | zero =>
    intro j hj
    have hj' : j = s 0 := by omega
    exact Or.inr (hj' ▸ heq 0 ▸ hprime 0)
  | succ i ih =>
    intro j hj
    by_cases h : j ≤ s i
    · exact ih j h
    by_cases h' : j = s (i+1)
    · rw [h',heq]; exact Or.inr (hprime _)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : s i ≤ j)
    rw [hsucc] at hj h'
    rw [hu]
    exact Or.inl (between_endpoints (by omega) (by omega) (hstep i) (hsucc i ▸ heq (i+1)))

/-- For a positive rational, an odd prefix beyond the dyadic part of its denominator
recurs modulo twice itself at arbitrarily late bit positions. -/
private theorem later_congruent {m d s p v u : ℕ} (hm : 0 < m) (hd : 0 < d)
    (he : d = 2^v*u) (hu : ¬ 2 ∣ u) (hs : v+1 ≤ s) (ho : Odd p) (hpp : 0 < p)
    (hp : upper m d s = p) :
    ∃ t, p < upper m d t ∧ upper m d t ≡ p [MOD 2*p] := by
  let w := u*p
  have hco := (Nat.prime_two.coprime_iff_not_dvd.mpr hu).mul_right (Nat.coprime_two_left.mpr ho)
  have heuler : 2^w.totient ≡ 1 [MOD w] := Nat.ModEq.pow_totient hco
  have hw : 0 < w := Nat.mul_pos (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega) hpp
  let j := w.totient*(d*(p+1)+1)
  have hbig : d*(p+1) < j :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa [j] using
      (Nat.mul_le_mul_right (d*(p+1)+1) (Nat.totient_pos.mpr hw)))
  have hperiod : 2^j ≡ 1 [MOD w] := by
    simpa [j,pow_mul] using heuler.pow (d*(p+1)+1)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hs
  have hm' := ((hperiod.mul_left (2^z*m)).mul_left' (2^(v+1)))
  have hpow : 2^(s+j)*m ≡ 2^s*m [MOD d*(2*p)] := by
    simpa only [hz,he,w,pow_add,pow_one,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using hm'
  have hdiv : 2^(s+j)*m/d ≡ 2^s*m/d [MOD 2*p] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, show (2^(s+j)*m)%(d*(2*p)) = (2^s*m)%(d*(2*p)) from hpow]
  refine ⟨s+j, ?_, hp ▸ hdiv.add_right 1⟩
  have hsmall : j < 2^(s+j)*m := by
    have h1 : j < 2^(s+j) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact h1.trans_le (by simpa using Nat.mul_le_mul_left (2^(s+j)) hm)
  have hquot : p+1 ≤ 2^(s+j)*m/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  unfold upper; omega

/-- Every positive rational admits a finite forbidden upper prefix. This supplies
a computable right-hand interval containing no normalized finite-chain endpoint. -/
theorem exists_odd_composite_upper {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    ∃ t, Odd (upper m d t) ∧ ¬ (upper m d t).Prime := by
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by decide)
  let b := v + 1 + d
  have large : d < 2^b := lt_of_le_of_lt (by dsimp [b]; omega) (Nat.lt_two_pow_self)
  have pick : ∃ s, b ≤ s ∧ Odd (upper m d s) := by
    by_contra! hn
    have eqn (j) : upper m d (b+j) = 2^j * upper m d b := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hdro := drop_bits m d (b+j) 1
        simp only [pow_one] at hdro
        have hn' := hn (b+j+1) (by omega)
        obtain ⟨l,hl⟩ := Nat.not_odd_iff_even.mp hn'
        have pos : 0 < upper m d (b+j+1) := Nat.zero_lt_succ _
        have posPrev : 0 < upper m d (b+j) := Nat.zero_lt_succ _
        rw [Nat.add_succ, pow_succ, mul_right_comm, ← ih]
        change upper m d (b+j+1) = upper m d (b+j) * 2
        omega
    have hgap := Nat.lt_mul_div_succ (2^b*m) hd
    have hmul := Nat.mul_div_le (2^(b+d)*m) d
    change 2^b*m < d * upper m d b at hgap
    have eq' := eqn d
    change 2^(b+d)*m/d+1 = 2^d*upper m d b at eq'
    rw [pow_add] at eq' hmul
    have hd' : d < 2^d := Nat.lt_two_pow_self
    nlinarith [Nat.mul_le_mul_left (2^d) (Nat.succ_le_of_lt hgap),
      congrArg (fun n : ℕ => n * d) eq']
  obtain ⟨s,hs,ho⟩ := pick
  let p := upper m d s
  have dsmall : d ≤ 2^s*m := le_trans large.le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (Nat.le_mul_of_pos_right _ hm))
  have pp : 1 < p := by
    have := (Nat.le_div_iff_mul_le hd).2 (by simpa using dsmall : 1*d ≤ 2^s*m)
    dsimp [p,upper]; omega
  obtain ⟨t,ht,hr⟩ := later_congruent hm hd he hu (by dsimp [b] at hs; omega) ho
    (Nat.zero_lt_of_lt pp) rfl
  have hdvd : p ∣ upper m d t := (hr.dvd_iff (dvd_mul_left _ _)).mpr (dvd_refl _)
  have hodd : Odd (upper m d t) := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have dv : 2 ∣ p := (hr.dvd_iff (dvd_mul_right _ _)).mp (even_iff_two_dvd.mp h)
    obtain ⟨z,hz⟩ := ho
    dsimp [p] at dv; omega
  refine ⟨t,hodd,fun prime => ?_⟩
  rcases (Nat.dvd_prime prime).mp hdvd with h | h <;> omega

/-- No positive rational has upper dyadic prefixes following an infinite chain of odd primes. -/
theorem no_rational_prefix_chain {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (p s k : ℕ → ℕ) (hs0 : s 0 = 0) (hk : ∀ i, 0 < k i)
    (hs : ∀ i, s (i+1)=s i+k i) (hstep : ∀ i, p (i+1)+1=2^(k i)*p i)
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) :
    ¬ ∀ i, upper m d (s i) = p i := by
  intro hfloor
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by decide)
  have bound : ∀ i, i ≤ s i := by
    intro i; induction i with
    | zero => omega
    | succ i ih => rw [hs]; have := hk i; omega
  let i := v+1
  obtain ⟨t,ht,hr⟩ := later_congruent hm hd he hu (bound i) (hp i).2 (hp i).1.pos (hfloor i)
  have hdvd : p i ∣ upper m d t := (hr.dvd_iff (dvd_mul_left _ _)).mpr (dvd_refl _)
  have hno : ¬ Even (upper m d t) := by
    intro h
    have dv : 2 ∣ p i := (hr.dvd_iff (dvd_mul_right _ _)).mp (even_iff_two_dvd.mp h)
    obtain ⟨z,hz⟩ := (hp i).2
    omega
  have prime := (prefixes_even_or_prime p s k hs0 hk hs hstep (fun z => (hp z).1) hfloor t).resolve_left hno
  rcases (Nat.dvd_prime prime).mp hdvd with h | h
  · exact (hp i).1.ne_one h
  · omega

/-- A finite chain with root r, terminal prime p, and total binary shift s. -/
inductive Chain (r : ℕ) : ℕ → ℕ → Prop
  | root (hp : r.Prime) (ho : Odd r) : Chain r r 0
  | append {p s} (prev : Chain r p s) {q k : ℕ} (hk : 0 < k)
      (step : q+1 = 2^k*p) (hp : q.Prime) (ho : Odd q) : Chain r q (s+k)

private def bits (p h : ℕ) := (p-1)/2^h + 1

private theorem bits_add (p a b : ℕ) : bits p (a+b) = bits (bits p a) b := by
  simp [bits, Nat.div_div_eq_div_mul, pow_add]

private theorem bits_step {p q k h : ℕ} (hpos : 0 < h) (hle : h ≤ k)
    (he : q+1 = 2^k*p) : bits q h = 2^(k-h)*p := by
  let v := 2^(k-h)*p
  have step : q+1 = v*2^h := by
    calc
      q+1 = 2^k*p := he
      _ = 2^(k-h+h)*p := by rw [Nat.sub_add_cancel hle]
      _ = v*2^h := by dsimp [v]; rw [pow_add]; ring
  have hv : 0 < v := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at step
  have htwo : 2 ≤ 2^h := Nat.le_self_pow hpos.ne' _
  have sub : (v-1)*2^h + 2^h = v*2^h := by
    rw [← Nat.succ_mul]; congr 1; omega
  have quot : (q-1)/2^h = v-1 := Nat.div_eq_of_lt_le (by omega) (by
    rw [show v-1+1=v by omega]; omega)
  change (q-1)/2^h+1 = v; omega

/-- At every scale up to the terminal shift, the ceiling of the rescaled
terminal prime is even or prime. Beyond that shift it is an even multiple. -/
theorem finite_endpoint_prefix {r p s : ℕ} (chain : Chain r p s) {h : ℕ} (hle : h ≤ s) :
    Even ((p-1)/2^h+1) ∨ ((p-1)/2^h+1).Prime := by
  change Even (bits p h) ∨ (bits p h).Prime
  induction chain generalizing h with
  | root prime odd =>
    have : h = 0 := by omega
    simp [this,bits,Nat.sub_add_cancel prime.one_le,prime]
  | @append p s prev q k hk step hp ho ih =>
    by_cases h0 : h = 0
    · simp [h0,bits,Nat.sub_add_cancel hp.one_le,hp]
    by_cases small : h < k
    · rw [bits_step (by omega) small.le step]
      exact Or.inl ((even_two.pow_of_ne_zero (by omega : k-h ≠ 0)).mul_right _)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ h)
    rw [hj,bits_add,bits_step hk (le_refl k) step,Nat.sub_self,pow_zero,one_mul]
    exact ih (by omega)

/-- Every normalized terminal is in its root cell. Every odd ceiling at every
dyadic scale is prime, including scales after the terminal. -/
theorem finite_endpoint_rat {r p s : ℕ} (ch : Chain r p s) :
    let x := (p:ℚ)/2^s
    0 < x ∧ (r:ℚ)-1 < x ∧ x ≤ r ∧
      ∀ t c : ℕ, (c:ℚ)-1 < 2^t*x → 2^t*x ≤ c → Odd c → c.Prime := by
  dsimp only
  have base : ((r:ℚ)-1)*2^s ≤ (p:ℚ)-1 ∧
      (p:ℚ) ≤ (r:ℚ)*2^s ∧ 0 < p := by
    induction ch with
    | root hp ho => simp [hp.pos]
    | @append p s prev q k hk step hq ho ih =>
      have eqn : (q:ℚ)+1 = 2^k*(p:ℚ) := by exact_mod_cast step
      have two : (2:ℚ) ≤ 2^k := by exact_mod_cast Nat.le_self_pow hk.ne' 2
      rw [pow_add]
      obtain ⟨hl,hh,_⟩ := ih
      refine ⟨?_,?_,hq.pos⟩
      · nlinarith [mul_le_mul_of_nonneg_right hl (by positivity : (0:ℚ) ≤ 2^k)]
      · nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : (0:ℚ) ≤ 2^k)]
  refine ⟨by have := base.2.2; positivity, (lt_div_iff₀ (by positivity)).mpr (by linarith [base.1]),
    (div_le_iff₀ (by positivity)).mpr base.2.1, ?_⟩
  intro t c lo hi ho
  by_cases ht : t ≤ s
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
    have eqn : (2:ℚ)^t*((p:ℚ)/2^s) = (p:ℚ)/2^j := by rw [hj,pow_add]; field_simp
    rw [eqn,lt_div_iff₀ (by positivity)] at lo
    rw [eqn,div_le_iff₀ (by positivity)] at hi
    have hc : 1 ≤ c := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero (by omega : c ≤ 0)] at hi
      exact base.2.2.ne' hi
    have l : (c-1)*2^j < p := by
      exact_mod_cast (show ((c-1:ℕ):ℚ)*2^j < p by rw [Nat.cast_sub hc]; exact lo)
    have h : p ≤ c*2^j := by exact_mod_cast hi
    have eqc : (p-1)/2^j+1 = c := by
      have := base.2.2
      rw [Nat.div_eq_of_lt_le (show (c-1)*2^j ≤ p-1 by omega)
        (show p-1 < (c-1+1)*2^j by rw [Nat.sub_add_cancel hc]; omega),
        Nat.sub_add_cancel hc]
    have z := finite_endpoint_prefix ch (show j ≤ s by omega)
    rw [eqc] at z
    exact z.resolve_left (Nat.not_even_iff_odd.mpr ho)
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ t)
    have hjpos : j ≠ 0 := by omega
    have eqn : (2:ℚ)^t*((p:ℚ)/2^s) = ((2^j*p:ℕ):ℚ) := by
      rw [hj,pow_add]; push_cast; field_simp
    rw [eqn] at lo hi
    have l : c < 2^j*p+1 := by exact_mod_cast (show (c:ℚ)<((2^j*p:ℕ):ℚ)+1 by linarith)
    have h : 2^j*p ≤ c := by exact_mod_cast hi
    have eqc : c=2^j*p := by omega
    exact ((Nat.not_even_iff_odd.mpr ho) (eqc ▸ (even_two.pow_of_ne_zero hjpos).mul_right p)).elim

open Filter Topology

/-- The normalized primes converge, and the limit cannot be a ratio of positive naturals. -/
theorem irrational_normalized_limit (p s k : ℕ → ℕ) (hs0 : s 0 = 0)
    (hk : ∀ i, 0 < k i) (hs : ∀ i, s (i+1)=s i+k i)
    (hstep : ∀ i, p (i+1)+1=2^(k i)*p i) (hp : ∀ i, (p i).Prime ∧ Odd (p i)) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun i => (p i : ℝ)/2^(s i)) atTop (𝓝 r) ∧
      ∀ m d : ℕ, 0 < m → 0 < d → r ≠ (m:ℝ)/d := by
  let hi := fun i => (p i : ℝ)/2^(s i)
  let lo := fun i => ((p i : ℝ)-1)/2^(s i)
  have step (i) : (p (i+1) : ℝ)+1 = (2:ℝ)^(k i)*p i := by exact_mod_cast hstep i
  have decreasing : StrictAnti hi := strictAnti_nat_of_succ_lt fun i => by
    dsimp [hi]; rw [hs,pow_add]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [congrArg (fun t : ℝ => t * 2^(s i)) (step i),
      (by positivity : (0:ℝ) < 2^(s i))]
  have increasing : Monotone lo := monotone_nat_of_le_succ fun i => by
    dsimp [lo]; rw [hs,pow_add]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (2:ℝ) ≤ 2^(k i) := by exact_mod_cast Nat.le_self_pow (hk i).ne' 2
    nlinarith [congrArg (fun t : ℝ => t * 2^(s i)) (step i),
      mul_nonneg (sub_nonneg.mpr h2) (by positivity : (0:ℝ) ≤ 2^(s i))]
  have bracket (i) : lo i ≤ hi i := by dsimp [lo,hi]; gcongr; linarith
  have lim := tendsto_atTop_ciInf decreasing.antitone (show BddBelow (Set.range hi) from
    ⟨lo 0, fun _ ⟨i,hi'⟩ => hi' ▸ (increasing (Nat.zero_le i)).trans (bracket i)⟩)
  let r := ⨅ i, hi i
  have lower (i) : lo i ≤ r := ge_of_tendsto lim <|
    (eventually_ge_atTop i).mono fun j hij => (increasing hij).trans (bracket j)
  have upper' (i) : r < hi i :=
    (le_of_tendsto lim ((eventually_ge_atTop (i+1)).mono
      fun _ h => decreasing.antitone h)).trans_lt (decreasing (Nat.lt_succ_self i))
  have hpos : 0 < lo 0 := by
    dsimp [lo]; rw [hs0,pow_zero,div_one]
    exact sub_pos.mpr (by exact_mod_cast (hp 0).1.one_lt)
  refine ⟨r,hpos.trans_le (lower 0),lim,?_⟩
  intro m d hm hd hr
  apply no_rational_prefix_chain hm hd p s k hs0 hk hs hstep hp
  intro i
  have hlo := lower i
  have hhi := upper' i
  dsimp only [lo] at hlo
  dsimp only [hi] at hhi
  rw [hr,div_le_div_iff₀ (by positivity) (by positivity)] at hlo
  rw [hr,div_lt_div_iff₀ (by positivity) (by positivity)] at hhi
  have hp1 := (hp i).1.one_le
  have a : (p i - 1)*d ≤ 2^(s i)*m := by
    rw [mul_comm (2^(s i))]
    exact_mod_cast (show ((p i-1:ℕ):ℝ)*d ≤ (m:ℝ)*2^(s i) by
      rw [Nat.cast_sub hp1,Nat.cast_one]; exact hlo)
  have b : 2^(s i)*m < (p i-1+1)*d := by
    rw [Nat.sub_add_cancel hp1,mul_comm (2^(s i))]; exact_mod_cast hhi
  unfold upper
  rw [Nat.div_eq_of_lt_le a b,Nat.sub_add_cancel hp1]

/-- The limiting product of the unitary abundancy factors along one infinite chain
is irrational. The product through index j includes both endpoints. -/
theorem irrational_chain_product (p s k : ℕ → ℕ) (hs0 : s 0 = 0)
    (hk : ∀ i, 0 < k i) (hs : ∀ i, s (i+1) = s i + k i)
    (hstep : ∀ i, p (i+1)+1 = 2^(k i)*p i) (hp : ∀ i, (p i).Prime ∧ Odd (p i)) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun j => ∏ i ∈ Finset.range (j+1), (1+1/(p i : ℝ))) atTop (𝓝 c) ∧
      ∀ m d : ℕ, 0 < m → 0 < d → c ≠ (m:ℝ)/d := by
  obtain ⟨r,hr,hlim,hirr⟩ := irrational_normalized_limit p s k hs0 hk hs hstep hp
  have pp (i) : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).1.ne_zero
  have tel (j) : (∏ i ∈ Finset.range (j+1), (1+1/(p i : ℝ))) =
      ((p 0 : ℝ)+1)/((p j : ℝ)/2^(s j)) := by
    induction j with
    | zero => simp [hs0]; field_simp [pp]
    | succ j ih =>
      rw [Finset.prod_range_succ,ih,hs,pow_add]
      have eqn : (p (j+1) : ℝ)+1 = (2:ℝ)^(k j)*p j := by exact_mod_cast hstep j
      field_simp [pp]
      linear_combination eqn
  refine ⟨((p 0 : ℝ)+1)/r, by positivity, ?_, ?_⟩
  · simp_rw [tel]; exact tendsto_const_nhds.div hlim hr.ne'
  · intro m d hm hd h
    apply hirr ((p 0+1)*d) m (by positivity) hm
    rw [div_eq_div_iff hr.ne' (by positivity)] at h
    apply (eq_div_iff (by positivity : (m : ℝ) ≠ 0)).mpr
    push_cast
    linarith only [h, mul_comm r (m : ℝ)]

end OMA.OneChain

#print axioms OMA.OneChain.no_rational_prefix_chain

#print axioms OMA.OneChain.irrational_normalized_limit

#print axioms OMA.OneChain.irrational_chain_product

#print axioms OMA.OneChain.exists_odd_composite_upper

#print axioms OMA.OneChain.finite_endpoint_prefix

#print axioms OMA.OneChain.finite_endpoint_rat
