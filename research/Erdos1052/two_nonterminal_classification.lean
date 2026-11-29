import Mathlib

namespace OMA.TwoNonterminalClassification

/-- Cross-multiplication reconstructs the last component z from the other
components D/H of inverse abundancy and the target B/den. -/
theorem last_component {B den D H z : ℕ} (bp : 0 < B*H)
    (balance : den*D*z = B*H*(z+1)) :
    B*H < den*D ∧ z = B*H / (den*D-B*H) := by
  have lt : B*H*z < den*D*z := by nlinarith only [balance,bp]
  have gap := Nat.lt_of_mul_lt_mul_right lt
  have exact_gap : (den*D-B*H)*z = B*H := by
    rw [Nat.sub_mul]
    rw [balance, Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨gap, ?_⟩
  calc
    z = (den*D-B*H)*z/(den*D-B*H) :=
      (Nat.mul_div_cancel_left z (Nat.sub_pos_of_lt gap)).symm
    _ = _ := congrArg (fun t => t/(den*D-B*H)) exact_gap

def seedComponents : List (List ℕ) := [
  [3],
  [5],
  [9],
  [17],
  [3,11],
  [5,13],
  [3,43],
  [257],
  [27,19],
  [25,41],
  [3,683],
  [17,241],
  [3,2731],
  [5,29,113],
  [9,11,331],
  [65537],
  [3,43691],
  [5,13,37,109],
  [3,174763],
  [17,61681],
  [9,43,5419],
  [5,397,2113],
  [3,2796203],
  [97,257,673],
  [3,11,251,4051],
  [5,53,157,1613],
  [81,19,87211]]

def terminals (a : ℕ) : List ℕ :=
  ([2,3,5,7,13,17,19].filter (· ≤ a+1)).map (fun j : ℕ => 2^j-1)

def checkAt (a : ℕ) (seeds : List ℕ) : Bool :=
  let B := 2^a+1
  let den := 2^(a+1)
  seeds.prod == B && seeds.sublists.all (fun keep =>
    if keep.length+2 < seeds.length then true else
    (terminals a).sublists.all (fun leaves =>
      if ¬ Nat.Coprime B leaves.prod then true else
        let xs := leaves ++ keep
        let H := (xs.map (·+1)).prod
        let D := xs.prod
        decide (den*D ≤ B*H ∨ den*H + 1024*(B*H) ≤ 1024*(den*D))))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem small_binary_separation : seedComponents.zipIdx.all (fun row =>
    checkAt (row.2+1) row.1) = true := by decide +kernel

end OMA.TwoNonterminalClassification
#print axioms OMA.TwoNonterminalClassification.last_component
#print axioms OMA.TwoNonterminalClassification.small_binary_separation
