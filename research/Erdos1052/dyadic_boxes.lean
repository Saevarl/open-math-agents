import Mathlib

/-! Rational dyadic intervals for finite prime-chain endpoints. -/
namespace OMA.DyadicBoxes

/-- At the current scale the ceiling is u. Every future odd ceiling must be prime. -/
def Fits (u : ℕ) (x : ℚ) : Prop :=
  0 < x ∧ (u : ℚ) - 1 < x ∧ x ≤ u ∧
  ∀ (t c : ℕ), (c : ℚ) - 1 < 2^t*x → 2^t*x ≤ c → Odd c → c.Prime

theorem fits_split {u : ℕ} {x : ℚ} (h : Fits u x) :
    Fits (2*u) (2*x) ∨ ((2*u-1).Prime ∧ Fits (2*u-1) (2*x)) := by
  obtain ⟨hx,hl,hh,hp⟩ := h
  have hu : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hh; linarith
  have sub : ((2*u-1 : ℕ) : ℚ) = 2*(u:ℚ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have tail (t c : ℕ) (l : (c:ℚ)-1 < 2^t*(2*x)) (h' : 2^t*(2*x) ≤ c)
      (odd : Odd c) : c.Prime := by
    apply hp (t+1) c <;> first | simpa [pow_succ,mul_assoc] using l | simpa [pow_succ,mul_assoc] using h' | exact odd
  by_cases small : 2*x ≤ 2*(u:ℚ)-1
  · right
    have lower : ((2*u-1 : ℕ) : ℚ)-1 < 2*x := by rw [sub]; linarith
    have upper : 2*x ≤ ((2*u-1 : ℕ):ℚ) := by rwa [sub]
    refine ⟨hp 1 _ (by simpa using lower) (by simpa using upper) ?_,
      by positivity, lower, upper, tail⟩
    exact ⟨u-1,by omega⟩
  · left
    refine ⟨by positivity, ?_, ?_, tail⟩ <;> push_cast <;> linarith

private theorem bounds {cells : List ℕ} {xs : List ℚ} (h : List.Forall₂ Fits cells xs) :
    (((cells.map (·-1)).prod : ℕ) : ℚ) ≤ xs.prod ∧ xs.prod ≤ (cells.prod : ℚ) := by
  induction h with
  | nil => simp
  | @cons u x us ys fit rest ih =>
    obtain ⟨hx,hl,hh,hp⟩ := fit
    have hu : 1 ≤ u := by by_contra! h; simp [Nat.eq_zero_of_le_zero (by omega : u ≤ 0)] at hh; linarith
    have ll : ((u-1:ℕ):ℚ) ≤ x := by rw [Nat.cast_sub hu]; exact hl.le
    have y0 : 0 ≤ ys.prod := le_trans (by positivity) ih.1
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul]
    exact ⟨mul_le_mul ll ih.1 (by positivity) hx.le,
      mul_le_mul hh ih.2 y0 (by positivity)⟩

private theorem split_index {cells : List ℕ} {xs : List ℚ} (h : List.Forall₂ Fits cells xs)
    (i : ℕ) (hi : i < cells.length) :
    ∃ ys : List ℚ, ys.prod = 2*xs.prod ∧
      (List.Forall₂ Fits (cells.set i (2*cells[i])) ys ∨
       (2*cells[i]-1).Prime ∧ List.Forall₂ Fits (cells.set i (2*cells[i]-1)) ys) := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons u x us xs fit rest ih =>
    cases i with
    | zero =>
      refine ⟨(2*x)::xs, by simp [mul_assoc], ?_⟩
      rcases fits_split fit with a | ⟨prime,a⟩
      · exact Or.inl (.cons a rest)
      · exact Or.inr ⟨prime,.cons a rest⟩
    | succ i =>
      have hi' : i < us.length := by simpa using hi
      obtain ⟨ys,hy,choice⟩ := ih i hi'
      refine ⟨x::ys, by simp [hy]; ring, ?_⟩
      rcases choice with a | ⟨prime,a⟩
      · exact Or.inl (.cons fit a)
      · exact Or.inr ⟨prime,.cons fit a⟩

structure Band where
  lowNum : ℕ
  lowDen : ℕ
  highNum : ℕ
  highDen : ℕ

inductive Cert where
  | gap
  | fork (index divisor : ℕ) (even odd : Cert)

def blocks (divisor n : ℕ) : Bool :=
  decide (1 < divisor ∧ divisor < n ∧ divisor ∣ n)

def check (b : Band) : Cert → List ℕ → ℕ → Bool
  | .gap, us, scale =>
    decide (us.prod*b.lowDen < b.lowNum*scale ∨
      b.highNum*scale < (us.map (·-1)).prod*b.highDen)
  | .fork i d even odd, us, scale =>
    if h : i < us.length then
      let v := 2*us[i]
      check b even (us.set i v) (2*scale) &&
        (blocks d (v-1) || check b odd (us.set i (v-1)) (2*scale))
    else false

/-- A checked tree excludes every tuple with admissible dyadic prefixes whose
scaled product lies in the indicated closed rational interval. -/
theorem sound (b : Band) (cert : Cert) {us : List ℕ} {scale : ℕ} (ok : check b cert us scale = true)
    {xs : List ℚ} (fits : List.Forall₂ Fits us xs)
    (low : (b.lowNum:ℚ)*scale ≤ xs.prod*b.lowDen)
    (high : xs.prod*b.highDen ≤ (b.highNum:ℚ)*scale) : False := by
  induction cert generalizing us scale xs with
  | gap =>
    have h := bounds fits
    simp only [check,decide_eq_true_eq] at ok
    rcases ok with left | right
    · have lh : (us.prod:ℚ)*b.lowDen < (b.lowNum:ℚ)*scale := by exact_mod_cast left
      exact (not_lt_of_ge (low.trans (mul_le_mul_of_nonneg_right h.2 (by positivity)))) lh
    · have rh : (b.highNum:ℚ)*scale < (((us.map (·-1)).prod:ℕ):ℚ)*b.highDen := by exact_mod_cast right
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right h.1 (by positivity)).trans high)) rh
  | fork i d even odd ihe iho =>
    simp only [check] at ok
    split at ok
    next hi =>
      simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
      obtain ⟨ys,prod,choice⟩ := split_index fits i hi
      have lo : (b.lowNum:ℚ)*(2*scale:ℕ) ≤ ys.prod*b.lowDen := by
        push_cast; rw [prod]; linarith
      have hh : ys.prod*b.highDen ≤ (b.highNum:ℚ)*(2*scale:ℕ) := by
        push_cast; rw [prod]; linarith
      rcases choice with a | ⟨prime,a⟩
      · exact ihe ok.1 a lo hh
      · rcases ok.2 with blocked | checked
        · simp only [blocks,decide_eq_true_eq] at blocked
          rcases (Nat.dvd_prime prime).mp blocked.2.2 with h | h <;> omega
        · exact iho checked a lo hh
    next => contradiction

end OMA.DyadicBoxes

#print axioms OMA.DyadicBoxes.sound
