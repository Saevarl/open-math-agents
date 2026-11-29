import Mathlib

/-! An effective bound on the remaining prime-power components in a unitary
abundancy product, after an arbitrary set of components has been fixed. -/
namespace OMA.ComponentSize

/-- Product of the successors of the listed prime-power components. -/
def succProd (l : List ℕ) := (l.map (·+1)).prod

private theorem succProd_pos (l : List ℕ) : 0<succProd l := by
  induction l with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos x) ih

private theorem prod_le (l : List ℕ) : l.prod ≤ succProd l := by
  induction l with
  | nil => decide
  | cons x xs ih => exact Nat.mul_le_mul (Nat.le_succ x) ih

/-- The union bound on the reciprocal factors, with denominators cleared. -/
private theorem tail_loss {x : ℕ} (l : List ℕ) (low : ∀ y ∈ l, x≤y) :
    (x+1)*succProd l ≤ (x+1)*l.prod + l.length*succProd l := by
  induction l with
  | nil => simp [succProd]
  | cons y ys ih =>
    have old := ih (fun z hz => low z (List.mem_cons_of_mem y hz))
    have first := low y (List.mem_cons_self)
    have step := Nat.mul_le_mul_left y old
    have extra := Nat.mul_le_mul_right (succProd ys) first
    change (x+1)*((y+1)*succProd ys) ≤ (x+1)*(y*ys.prod) +
      (ys.length+1)*((y+1)*succProd ys)
    nlinarith only [step,extra,Nat.zero_le (ys.length*succProd ys)]

theorem next_component {H D x : ℕ} {xs : List ℕ} (hd : 0<D)
    (order : ∀ y ∈ xs, x≤y)
    (balance : H*succProd (x::xs) = 2*D*(x::xs).prod) :
    x+1 ≤ 2*D*(xs.length+1) := by
  let l := x::xs
  have lo : ∀ y ∈ l, x≤y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact Nat.le_refl _
    · exact order y h
  have V := succProd_pos l
  have strict : l.prod < succProd l := by
    change x*xs.prod < (x+1)*succProd xs
    have a := Nat.mul_le_mul_left x (prod_le xs)
    have b := succProd_pos xs
    nlinarith
  have eqn : H*succProd l = 2*D*l.prod := balance
  have gap : H < 2*D := by
    by_contra! higher
    have := Nat.mul_le_mul_right (succProd l) higher
    have := Nat.mul_lt_mul_of_pos_left strict (by omega : 0<2*D)
    omega
  have loss := Nat.mul_le_mul_left (2*D) (tail_loss l lo)
  have cancellation : ((x+1)*(2*D))*succProd l ≤
      ((x+1)*H+2*D*l.length)*succProd l := by
    have := congrArg ((x+1)* ·) eqn
    nlinarith only [loss,this]
  have after := Nat.le_of_mul_le_mul_right cancellation V
  have pay := Nat.mul_le_mul_left (x+1) (show H+1≤2*D by omega)
  change x+1≤2*D*l.length
  nlinarith only [after,pay]

/-- If H/D is the product of already chosen unitary factors, the remaining
sorted components grow at most doubly exponentially in their count. -/
theorem completion_bound (xs : List ℕ) {C H D : ℕ} (hd : 0<D)
    (positive : ∀ x ∈ xs, 0<x) (order : xs.Pairwise (· ≤ ·))
    (cap : 2*xs.length≤C) (cpos : 0<C) (balance : H*succProd xs=2*D*xs.prod) :
    D*xs.prod ≤ (C*D)^(2^xs.length) := by
  induction xs generalizing H D with
  | nil =>
    simpa using (Nat.le_mul_of_pos_left D cpos)
  | cons x xs ih =>
    have xp := positive x List.mem_cons_self
    have ⟨low,sorted⟩ := List.pairwise_cons.mp order
    have bound := next_component hd low balance
    change 2*(xs.length+1)≤C at cap
    have xsBound : x≤C*D := by
      have := Nat.mul_le_mul_right D cap
      nlinarith only [this,bound]
    have update : (H*(x+1))*succProd xs=2*(D*x)*xs.prod := by
      change H*((x+1)*succProd xs)=2*D*(x*xs.prod) at balance
      nlinarith only [balance]
    have tail := ih (Nat.mul_pos hd xp) (fun y hy => positive y (List.mem_cons_of_mem x hy))
      sorted (by omega) update
    have sq : C*(D*x) ≤ (C*D)^2 := by
      rw [pow_two,← mul_assoc]
      exact Nat.mul_le_mul_left _ xsBound
    calc
      D*(x::xs).prod = D*x*xs.prod := by simp [mul_assoc]
      _ ≤ _ := tail
      _ ≤ ((C*D)^2)^(2^xs.length) := Nat.pow_le_pow_left sq _
      _ = (C*D)^(2^(x::xs).length) := by rw [← pow_mul,List.length_cons,pow_succ]; ring_nf

/-- If a forest has abundancy 2X/D in (1,2) and at most I components,
its full product is bounded in terms of the external denominator and I.
The integer X may contain contributions sent to other raised trees. -/
theorem forest_product_bound (xs : List ℕ) {X D I : ℕ}
    (hx : 0 < X) (hxd : X < D) (hi : 0 < I) (length : xs.length ≤ I)
    (positive : ∀ x ∈ xs, 0 < x) (order : xs.Pairwise (· ≤ ·))
    (balance : D * succProd xs = 2 * X * xs.prod) :
    xs.prod ≤ (2 * I * D) ^ (2 ^ I) := by
  have bound := completion_bound xs (C := 2*I) hx positive order (by omega) (by omega) balance
  calc
    xs.prod ≤ X * xs.prod := Nat.le_mul_of_pos_left _ hx
    _ ≤ (2*I*X)^(2^xs.length) := bound
    _ ≤ (2*I*D)^(2^xs.length) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_of_lt hxd)) _
    _ ≤ (2*I*D)^(2^I) :=
      Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos (by decide) hi) (by omega))
        (Nat.pow_le_pow_right (by decide) length)

end OMA.ComponentSize
#print axioms OMA.ComponentSize.completion_bound
#print axioms OMA.ComponentSize.forest_product_bound
