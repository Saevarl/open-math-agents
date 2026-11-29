import Mathlib

/-! Exhaustive arithmetic part of the uniform reciprocal bound on raised primes. -/
namespace OMA.RaisedGap

-- A trial divisor is used only if its division and coprimality tests succeed.
private def trials : List Nat :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
   61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,
   149,151,157,163,167,173,179,181,197,211,223,227,229,233,239,241,251,
   257,277,281,283,307,311,313,317,331,349,379,397,401,419,457,541,569,
   571,619,659,673,691,761,797,883,887,929,967,991,1061,1103,1109,1171,1249,
   1259,1307,1381,1447,1483,1531,1567,1571,1613,2239,2357,2593,2693,2731,2749,3041,3109,
   3539,3623,3697,3701,4021,4937,5683,6917,7417,7817,8941,9241,11287,13367,14923,16699,18517,
   19379,20897,21407,23039,33601,33773,83857,88093]

private def strip (d : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k+1, m => if m%d=0 then strip d k (m/d) else m

/-- A split certifies at least two different prime divisors. -/
theorem excludes_prime_power {x z : Nat}
    (hz : 1<z) (hq : 1<x/z) (eqn : z*(x/z)=x) (co : z.Coprime (x/z)) :
    ¬ IsPrimePow x := by
  intro pp
  have either := (co.isPrimePow_dvd_mul pp).mp (show x ∣ z*(x/z) by rw [eqn])
  rcases either with h | h
  · have le := Nat.le_of_dvd (by omega : 0<z) h
    nlinarith [Nat.mul_le_mul_left z hq]
  · have le := Nat.le_of_dvd (by omega : 0<x/z) h
    nlinarith [Nat.mul_le_mul_right (x/z) hz]

-- none excludes a component; false retains the component as composite.
private def kind (x : Nat) : Option Bool := Id.run do
  for d in trials do
    if d*d>x then break
    if x%d=0 then
      let z := strip d 42 x
      if 1<z && 1<x/z && z*(x/z)==x && z.Coprime (x/z) then return none
      return some false
  return some true

-- Each odd part chooses a subset of distinct unused simple primes.
private def choices : List Nat → List (Nat × List Nat)
  | [] => [(1,[])]
  | p::ps =>
    let tail := choices ps
    tail.map (fun (d,left) => (d,p::left)) ++ tail.map (fun (d,left) => (p*d,left))

private def dyadic (check : Nat → Bool) (upper : Nat) : Nat → Nat → Bool
  | 0, y => decide (upper+1<y)
  | k+1, y => upper+1<y || (check (y-1) && dyadic check upper k (2*y))

private def visit : Nat → Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, last, free, num, den =>
    let binary := 2^38
    let L := 2^39
    let left := 2*binary*num*(L-3)
    let right := (binary+1)*den*(L-1)
    let bound := 2*binary*num*(L-1)*(2*free.length+4)/(left-right)
    right<left && bound<2*L-1 && (choices free).all fun (d,remain) =>
      dyadic (fun x =>
        if x≤last || 2*num*x≤den*(x+1) || ¬num.Coprime x then true else
        match kind x with
        | none => true
        | some simple => visit fuel x (if simple then x::remain else remain) (num*x) (den*(x+1)))
        bound 42 (2*d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustion : visit 48 1 [] 1 1 = true := by decide +kernel

-- remaining is the number of occurrences of five still available.
-- When five is outside the seed, the component supplying three is a seed.
private def fiveVisit (outside : Bool) : Nat → Nat → List Nat → Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, last, free, remaining, mandatory, num, den =>
    let binary := 2^196
    let left := 2*binary*num
    let right := (binary+1)*den
    let bound := left*(2*(free.length+remaining)+4)/(left-right)
    let upper := min bound (mandatory.head?.getD bound)
    right<left && bound<2^40 && (choices free).all fun (d,remain) =>
      let special := outside && free.contains 3 && !remain.contains 3
      (List.range (remaining+1)).all fun used =>
        dyadic (fun x =>
          if x≤last || 2*num*x≤den*(x+1) || ¬num.Coprime x ||
             (x%5==0 && x != 25) || (special && x%8 != 1) then true else
          match kind x with
          | none => true
          | some simple =>
            let must := if mandatory.head? == some x then mandatory.drop 1 else mandatory
            fiveVisit outside fuel x (if simple && !special then x::remain else remain)
              (remaining-used) must (num*x) (den*(x+1)))
          upper 42 (2*d*5^used)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_inside : fiveVisit false 48 1 [] 1 [7,13,25] 1 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem five_outside : fiveVisit true 48 1 [] 2 [7,13,25] 1 1 = true := by decide +kernel

-- All powers of the specified raised prime are allowed. Larger powers
-- than r^2 cannot occur in a visible successor at the verified cutoff.
private def reserved : Nat → Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, last, free, num, den =>
    let r := 354689
    let L := 2^44
    let T := 2^60
    let h := (r-1)*(L-1)
    let left := 2*T*num*(h-2*r)
    let right := (T+1)*den*h
    let bound := 2*T*num*h*(2*free.length+15)/(left-right)+1
    right<left && bound<2*L-1 && bound<r^3 && (choices free).all fun (d,remain) =>
      (List.range 3).all fun j =>
        dyadic (fun x =>
          if x≤last || x==r || 2*num*x≤den*(x+1) || ¬num.Coprime x then true else
          match kind x with
          | none => true
          | some simple => reserved fuel x (if simple then x::remain else remain) (num*x) (den*(x+1)))
          bound 46 (2*d*r^j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reserved_exhaustion : reserved 64 1 [] 1 1 = true := by decide +kernel

end OMA.RaisedGap
#print axioms OMA.RaisedGap.excludes_prime_power
#print axioms OMA.RaisedGap.exhaustion
#print axioms OMA.RaisedGap.five_inside
#print axioms OMA.RaisedGap.five_outside
#print axioms OMA.RaisedGap.reserved_exhaustion
