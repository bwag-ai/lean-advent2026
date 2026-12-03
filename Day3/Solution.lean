import Batteries
import Std.Data.HashMap 
import Std.Data.HashSet
open Std

namespace Day3

-- Types and setup

def orderedPairs : List α → List (α × α)
    | [] => []
    | x :: rest => rest.map (x, ·) ++ orderedPairs rest

inductive Square where
  | Tree | Ground
  deriving DecidableEq, Repr, Inhabited

def Square.from? (c : Char) : Option Square :=
  match c with
  | '#' => some Square.Tree
  | '.' => some Square.Ground
  | _ => none

abbrev Grid := Array (Array Square)   -- g[y][x]
abbrev Pos := Nat × Nat     -- x, y

instance : Add Pos where
  add p1 p2 := (p1.1 + p2.1 , p1.2 + p2.2)

structure Grid.InBounds (g : Grid) (p : Pos) : Prop where
  hy : p.2 < g.size
  hx : p.1 < g[p.2].size

instance : Membership Pos Grid where
  mem g p := g.InBounds p

instance (p : Pos) (g : Grid) : Decidable (p ∈ g) :=
  if hy : p.2 < g.size then
    if hx : p.1 < g[p.2].size then
      isTrue ⟨ hy , hx ⟩
    else
      isFalse (fun h => hx h.hx)
  else
    isFalse (fun h => hy h.hy)

instance : GetElem Grid Pos Square (fun g p => p ∈ g) where
  getElem g p h := have := h.hy; have := h.hx; g[p.2][p.1]

structure IsTree (g : Grid) (p : Pos) : Prop where
  member : p ∈ g
  value: g[p] = Square.Tree
  
instance (p : Pos) (g : Grid) : Decidable (IsTree g p) :=
  if hm : p ∈ g then
    if hv : g[p] = Square.Tree then
      isTrue ⟨hm, hv⟩
    else
      isFalse (fun h => hv h.value)
  else
    isFalse (fun h => hm h.member)


-- code

def areAllTrees (g : Grid) (ps : List Pos) : Bool :=
  ∀ p ∈ ps, IsTree g p

-- trees sorted from left to right, ties broken top to bottom
def getTrees (g : Grid) : List Pos :=
  if h : g.size > 0 then
    let pairs := (0...g[0].size).toList.product (0...g.size).toList
    pairs.filter (IsTree g)
  else
    []

-- only count if p1.1 < p2.1 and p1.2 = p2.2, i.e. both same y-coord
def isTopOfSquare (g : Grid) (p1 p2 : Pos) : Bool :=
  if hx: p1.1 ≥ p2.1 then
    false
  else if hy: p1.2 ≠ p2.2 then
    false
  else
    let d := (0 , p2.1 - p1.1)
    areAllTrees g [p1, p2, p1 + d, p2 + d]

-- only count if p1.x < p2.x and p1.y ≥ p2.y; all squares have exactly one such "top" edge
def isTopLeftOfRotatedSquare (g : Grid) (p1 p2 : Pos) : Bool :=
  if hx: p1.1 ≥ p2.1 then
    false
  else if hy: p1.2 < p2.2 then
    false
  else
    let d := (p1.2 - p2.2 , p2.1 - p1.1)  -- both nonnegative by hx,hy
    areAllTrees g [p1, p2, p1 + d, p2 + d]

def doPart (f : Grid → Pos → Pos → Bool) (g : Grid) : Nat :=
  let trees : List Pos := getTrees g
  if h: trees.length > 0 then
    (orderedPairs trees).filter (f g).uncurry |>.length   -- uncurry: take (Pos × Pos)
  else
    0

def part1 : Grid → Nat := doPart isTopOfSquare

def part2 : Grid → Nat := doPart isTopLeftOfRotatedSquare

def parse (input : String) : Grid :=
  let lines := input.trimAscii.toString.splitOn "\n"
  lines.map (·.trimAscii.toString.toList.filterMap Square.from? |>.toArray) |>.toArray

end Day3


open Day3

def main(args : List String) : IO Unit := do
  let g := parse (<- IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {part1 g}"
  IO.println s!"Part 2: {part2 g}"

--  for row in g do
--    IO.println (row.map (fun c => if c == Square.Tree then '#' else '.'))
--  for row in countSquares g do
--    IO.println row

--  IO.println (orderedPairs (allTrees g))
--  IO.println ((orderedPairs (allTrees g)).map (fun (p1 , p2) => isTopLeftOfRotatedSquare p1 p2 g))

