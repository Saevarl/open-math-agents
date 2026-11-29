import Mathlib

/-! Finite inverse-abundancy search on the reachable small rows for C=5 at odd a. -/
namespace OMA.OddExcessFive

private structure Row where
  value : ℕ
  baseBit : ℕ
  freeBit : ℕ
  fives : ℕ
  children : ℕ
  deriving Inhabited

private def trial : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, n => if n == 1 then [] else [n]
  | _+1, [], n => if n == 1 then [] else [n]
  | k+1, p::ps, n =>
    if n == 1 then [] else
    if n%p == 0 then p :: trial k (p::ps) (n/p) else trial k ps n

/-- All inputs are at most 6401. The list contains every prime below 81;
22 trial divisors and at most 12 successful divisions suffice. -/
private def factors (n : ℕ) := trial 40
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79] n

private structure Table where
  bits : List (ℕ × ℕ) := []
  free : List (ℕ × ℕ) := []
  rows : List Row := []
  nextBit : ℕ := 1
  deriving Inhabited

private def addRow (t : Table) (i : ℕ) : Table := Id.run do
  let x := 2*i+3
  let p :: rest := factors x | return t
  if !rest.all (· == p) then return t
  if p == 5 then
    if x != 25 then return t
  else if x != p then
    let oddPart := ((factors (p-1)).filter (· != 2)).prod
    if (2^oddPart)%p != p-1 then return t
  let fs := factors (x+1)
  let fives := fs.count 5
  let qs := fs.filter (fun q => q != 2 && q != 5)
  if fives > 2 || qs.contains 3 || qs.eraseDups.length != qs.length then return t
  let mut mask := 0
  for q in qs do
    let some b := t.free.lookup q | return t
    mask := mask ||| b
  let old := t.bits.lookup p
  let bit := old.getD t.nextBit
  let simple := x == p && p != 3
  let row : Row := ⟨x,bit,if simple then bit else 0,fives,mask⟩
  return {
    bits := if old.isSome then t.bits else (p,bit)::t.bits
    free := if simple then (p,bit)::t.free else t.free
    rows := row::t.rows
    nextBit := if old.isSome then t.nextBit else 2*t.nextBit }

private def rows : List Row := ((List.range 3199).foldl addRow {}).rows.reverse

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, v => if v == 0 then 0 else v%2 + popcount fuel (v/2)

private def closes (x free spent num den : ℕ) : Bool :=
  let paths := popcount 108 free + 2-spent
  let twoPower := 2^(x+1).log2.succ
  let scale := (x+1)*twoPower
  let loss := 2*paths*twoPower + 4*(x+1)
  2*(2^196)*num*(scale-loss) > (2^196+1)*den*scale

private def search (forbidden : ℕ) : List Row → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, free, spent, num, den => closes 6400 free spent num den
  | row :: more, seen, free, spent, num, den =>
    if row.value > 30 && closes (row.value-1) free spent num den then true else
    let forced := row.value == 7 || row.value == 13 || row.value == 25
    let take := row.value != forbidden && (seen &&& row.baseBit) == 0 &&
      spent+row.fives ≤ 2 && (free &&& row.children) == row.children &&
      2*num*row.value > den*(row.value+1)
    (forced || search forbidden more seen free spent num den) &&
      (!take || search forbidden more (seen ||| row.baseBit)
        ((free ^^^ row.children) ||| row.freeBit) (spent+row.fives)
        (num*row.value) (den*(row.value+1)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem short_forest_check :
    rows.length = 108 ∧ [3,19,79].all (fun q => search q rows 0 0 0 1 1) = true := by
  decide +kernel

end OMA.OddExcessFive
#print axioms OMA.OddExcessFive.short_forest_check
