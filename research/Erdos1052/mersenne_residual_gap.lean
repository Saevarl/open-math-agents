import Mathlib

/-! Finite inverse-abundancy separation for the small Mersenne components.
Products H/D below represent odd abundancy. A group stores the successor
of a seed, including its binary multiplier. -/
namespace OMA.MersenneResidualGap

/-- All ways to multiply one existing group by p. -/
def attach (p : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | g :: gs => ((p*g) :: gs) :: (attach p gs).map (g :: ·)

def checkGroups (test : ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], H, D, gs =>
    let h := H * gs.prod
    let d := D * (gs.map (· - 1)).prod
    test h d && test (4*h) (3*d)
  | p :: ps, H, D, gs =>
    let child := checkGroups test ps (H*(p+1)) (D*p)
    checkGroups test ps H D gs && child gs && child (2*p :: gs) &&
      child (4*p :: gs) && (attach p gs).all child

def highTest (h d : ℕ) : Bool :=
  decide (2*d ≤ h ∨ 68817645765*h ≤ 137438953472*d)

def lowTest (h d : ℕ) : Bool := (List.range 10).all fun i =>
  let a := i+1
  let den := 2^(a+1)
  let num := 2^a+1
  decide (d*den ≤ h*num ∨ 583*h*den + 2097152*h*num ≤ 2097152*d*den)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem high_gap : checkGroups highTest [3,7,31,127,8191] 1 1 [] = true := by decide +kernel
theorem low_gap : checkGroups lowTest [3,7,31,127] 1 1 [] = true := by decide +kernel

/-- The reciprocal contributions discarded in the written argument. -/
theorem loss_bound {s : ℝ} (hs : s ≤ 1/8192) :
    s + (6/5)*s/(1-s) ≤ (1/8192 : ℝ) + (6/5)/8191 := by
  have pos : 0 < 1-s := by linarith
  have h : (6/5 : ℝ)*s/(1-s) ≤ (6/5)/8191 := by
    apply (div_le_iff₀ pos).2
    linarith
  linarith

theorem low_separation :
    (1/8192 : ℚ) + (6/5)/8191 < 583/2097152 := by norm_num

theorem high_separation :
    (1 + (1/2 : ℚ)^11)/2 + 1/32768 + 1/8192 + (6/5)/8191 <
      68817645765/137438953472 := by norm_num

/-- Check the remaining binary exponents and subsets of the four Mersenne
primes. The seed contribution uses the actual prime factors of 2^a+1. -/
def smallCandidate (a : ℕ) (leaves : List ℕ) : Bool :=
  let B := 2^a+1
  let q := leaves.prod
  let n := 2^a*B*q
  let seedRows := B.primeFactors.prod fun p => p ^ B.factorization p + 1
  decide (¬ Nat.Coprime B q ∨ B*seedRows*(leaves.map (·+1)).prod ≠ 2*n ∨
    n ∈ [6,60,87360])

theorem small_candidates : (List.range 10).all (fun i =>
    ([3,7,31,127] : List ℕ).sublists.all (smallCandidate (i+1))) = true := by decide +kernel

end OMA.MersenneResidualGap
#print axioms OMA.MersenneResidualGap.high_gap
#print axioms OMA.MersenneResidualGap.low_gap
#print axioms OMA.MersenneResidualGap.loss_bound
#print axioms OMA.MersenneResidualGap.small_candidates
