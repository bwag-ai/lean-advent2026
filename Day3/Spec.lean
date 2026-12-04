import Mathlib
import Day3.Solution

namespace Day3

abbrev SpecPos := Int × Int

def perp (v : SpecPos) : SpecPos :=
  (-v.2, v.1)

abbrev isSpecPosTree (g : Grid) (p : SpecPos) : Prop :=
  ∃ gnonempty : g.size > 0,
    ∃ p2bounds : 0 ≤ p.2 ∧ p.2 < g.size,
      ∃ p1bounds : 0 ≤ p.1 ∧ p.1 < g[p.2.toNat].size,
        g[p.2.toNat][p.1.toNat] = Square.Tree

abbrev areTrees (g : Grid) (ps : List SpecPos) : Prop :=
  ∀ p ∈ ps, isSpecPosTree g p

abbrev isSquare (p1 p2 p3 p4 : SpecPos) : Prop :=
  let v := p2 - p1
  v ≠ (0 , 0)
    ∧ p3 = p1 + (perp v)
    ∧ p4 = p1 + v + (perp v)

abbrev isAxisAligned (p1 p2 p3 p4 : SpecPos) : Prop :=
  p1.2 = p2.2

abbrev lt (p q : SpecPos) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

-- Lemma? lt defines a total order

abbrev areSorted (p1 p2 p3 p4 : SpecPos) : Prop :=
  (lt p1 p2) ∧ (lt p2 p3) ∧ (lt p3 p4)

def doPartNaive (part_filter : SpecPos × SpecPos × SpecPos × SpecPos → Bool) (g : Grid) : Nat :=
  if h: g.size > 0 then
    let allx : List Int := (0...g[0].size).toList.map Int.ofNat
    let ally : List Int := (0...g.size).toList.map Int.ofNat
    let allpos :=  allx.product ally
    let allquads := allpos ×ˢ allpos ×ˢ allpos ×ˢ allpos
    let keep : SpecPos × SpecPos × SpecPos × SpecPos → Bool :=
      fun (a, b, c, d) => decide <| (areTrees g [a, b, c, d]) ∧ (isSquare a b c d)
    let allsquares := allquads.filter keep |>.filter part_filter
    let allsets : List (Finset SpecPos) := allsquares.map (fun (a, b, c, d) => [a, b, c, d].toFinset)
    allsets.dedup.length
  else
    0

def part1Filter : SpecPos × SpecPos × SpecPos × SpecPos → Bool
  | (a, b, c, d) => decide (isAxisAligned a b c d)

def part1Naive := doPartNaive part1Filter
def part2Naive := doPartNaive (fun _ => true)

end Day3
