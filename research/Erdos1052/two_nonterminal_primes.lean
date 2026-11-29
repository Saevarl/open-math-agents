import Mathlib

namespace OMA.TwoNonterminalPrimes

/-- A nonempty set of prime powers cannot be supplied entirely by smaller
odd parts of its own rows. -/
theorem external_supplier {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (component oddPart : ι → ℕ) (hpos : ∀ i ∈ s, 0 < oddPart i)
    (hless : ∀ i ∈ s, oddPart i < component i) :
    ¬ (∏ i ∈ s, component i) ∣ ∏ i ∈ s, oddPart i := by
  intro hd
  have hu := Nat.le_of_dvd (Finset.prod_pos hpos) hd
  obtain ⟨i, hi⟩ := hs
  have lower := Finset.prod_lt_prod hpos
    (fun j hj => (hless j hj).le) ⟨i, hi, hless i hi⟩
  omega

def binarySeeds : List (List ℕ) := [[3],[5],[9],[17],[3,11],[5,13],[3,43],
  [257],[27,19],[25,41]]

def checkSmallBinary (i : ℕ) (xs : List ℕ) : Bool :=
  let den := 2^(i+2)
  let B := 2^(i+1)+1
  xs.prod == B && (List.range (xs.length+1)).all (fun skip =>
    let kept := (xs.zipIdx.filter fun z => z.2+1 != skip).map Prod.fst
    ([3,7,31,127] : List ℕ).sublists.all (fun leaves =>
      let components := kept ++ leaves
      let d := components.prod
      let h := (components.map (·+1)).prod
      decide (¬ Nat.Coprime leaves.prod B ∨ d*den ≤ h*B ∨
        757*h*den + 131072*h*B ≤ 131072*d*den)))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem small_binary_gap : binarySeeds.zipIdx.all (fun row =>
    checkSmallBinary row.2 row.1) = true := by decide +kernel

theorem small_component_clearance : (1/4096 : ℚ) + 1/32768 + 1/16384 +
    (9/5)/16383 < 507793/1073741824 := by norm_num

theorem small_binary_clearance : (2/16384 : ℚ) < 757/131072 := by norm_num

end OMA.TwoNonterminalPrimes
#print axioms OMA.TwoNonterminalPrimes.external_supplier
#print axioms OMA.TwoNonterminalPrimes.small_binary_gap
#print axioms OMA.TwoNonterminalPrimes.small_component_clearance
