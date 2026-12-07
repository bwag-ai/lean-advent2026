import Mathlib
import Day6.Solution

namespace Day6

def isPath (adj : AdjMap) (p : List String) : Prop :=
  let path := p
  if hpath: path.length > 0 then
    ∀ i, (hi: i+1 < path.length) ->
    path[i+1] ∈ adj.getD path[i] ∅
  else
    False

def isCorner (adj : AdjMap) (s : String) : Prop :=
  (adj.getD s ∅).size = 2

def canReachCornerIn (adj : AdjMap) (s : String) (d : Nat) : Prop :=
  ∃ p : List String,
  isPath adj p
  ∧ d + 1 = p.length
  ∧ ∃ c, p.getLast? = some c ∧ isCorner adj c
  ∧ p.head? = some s

def minDistToCornerIs (adj : AdjMap) (s : String) (d : Nat) : Prop :=
  canReachCornerIn adj s d
  ∧ ¬ (∃ d2, d2 < d ∧ canReachCornerIn adj s d2)

-- the one with the largest min-distance to a corner
def isCenter (adj : AdjMap) (s : String) : Prop :=
  ∃ d,
  minDistToCornerIs adj s d
  ∧ ∀ s2 d2, d2 > d -> ¬ (minDistToCornerIs adj s2 d2)


def part1Spec (adj : AdjMap) (n : Nat) :=
  isCenter adj (toString n)


-- part 2

def manhattanDist (p1 p2 : Pos) : Nat :=
  (p1.1 - p2.1).natAbs + (p1.2 - p2.2).natAbs

def isNeighbor : Option Pos -> Option Pos -> Prop
  | some p1 , some p2 => manhattanDist p1 p2 = 1
  | _ , _ => False

def posMapIsGrid (adj : AdjMap) (pos : PosMap) :=
  (∀ s1 s2, (s2 ∈ adj.getD s1 ∅) -> isNeighbor pos[s1]? pos[s2]?)
  ∧ (∀ (s1 s2 : String) (p1 p2 : Pos), pos[s1]? = p1 ∧ pos[s2]? = p2 ∧ s1 ≠ s2 -> p1 ≠ p2)

def part2Spec (adj : AdjMap) (p : Pos) : Prop :=
  ∃ pos : PosMap,
    posMapIsGrid adj pos
    ∧ ∃ (M : Matrix) (delta : Pos) (p1 p2 p3 p2026 : Pos),
      pos["1"]? = some p1 ∧ pos["2"]? = some p2 ∧ pos["3"]? = some p3 ∧ pos["2026"]? = some p2026
      ∧ M * p1 + delta = (47, 30)
      ∧ M * p2 + delta = (29, 59)
      ∧ M * p3 + delta = (56, 35)
      ∧ M * p2026 + delta = p
  



end Day6
