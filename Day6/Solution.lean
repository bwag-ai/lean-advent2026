import Batteries
import Std.Data.HashMap
import Std.Data.HashSet
open Std

namespace Day6

abbrev AdjMap := HashMap String (HashSet String)

def getUnmarkedNeighbors (adj : AdjMap) (current : List String) (unmarked : HashSet String) : List String :=
-------- this gives a list of hashsets, we need to "flatten" that
  let all_neighborsets : List (HashSet String) := current.filterMap (adj[·]?)
  let all_neighbors : HashSet String := all_neighborsets.foldl (fun acc hs => acc.union hs) {}
  all_neighbors.filter (unmarked.contains ·) |>.toList

-- tiers must nonempty; starts with all edge nodes
def getTiers (adj : AdjMap) (unmarked : HashSet String) (tiers : List (List String)) : List (List String) :=
  let nextList := getUnmarkedNeighbors adj tiers[tiers.length-1]! unmarked
  let newUnmarked := unmarked.diff (HashSet.ofList nextList)
  if h : newUnmarked.size < unmarked.size then
    getTiers adj newUnmarked (tiers.concat nextList)
  else
    tiers
  termination_by unmarked.size
  decreasing_by exact h

def part1 (input : AdjMap) : Nat :=
  let edge_nodes := input.filter (fun k v => v.size < 4) |>.keys
  let unseen := HashSet.ofList input.keys |>.diff (HashSet.ofList edge_nodes)
  let tiers := getTiers input unseen [edge_nodes]
  let centernode := (tiers[tiers.length-1]![0]!)
  centernode.toNat!


-- part 2

abbrev Pos := Int × Int

instance : Add Pos := ⟨fun a b => ⟨a.1 + b.1 , a.2 + b.2⟩⟩
instance : Sub Pos := ⟨fun a b => ⟨a.1 - b.1 , a.2 - b.2⟩⟩

-- [[a b][c d]]
structure Matrix where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr

instance : Mul Matrix where
  mul X Y := ⟨X.a * Y.a + X.b * Y.c , X.a * Y.b + X.b * Y.d , X.c * Y.a + X.d * Y.c , X.c * Y.b + X.d * Y.d⟩

instance : HMul Matrix Pos Pos where
  hMul m p := (m.a * p.1 + m.b * p.2 , m.c * p.1 + m.d * p.2)

abbrev PosMap := HashMap String Pos

def fillEdge (adj : AdjMap) (pos : PosMap) (unseen : HashSet String) (start : String) (loc : Pos) (dir : Pos) : PosMap :=
  let newunseen := unseen.erase start
  if adj[start]!.size > 3 then  -- only fill in the edge up to the next corner
    pos
  else if adj[start]!.size < 3 then  -- fill in this corner and stop
    pos.insert start loc
  else if h : newunseen.size < unseen.size then  -- go to the unseen neighbor without 4 neighbors
    fillEdge adj (pos.insert start loc) newunseen (adj[start]!.filter (fun v => v ∈ newunseen ∧ adj[v]!.size ≤ 3)).toList.head! (loc + dir) dir
  else
    pos
  termination_by unseen.size

def updateIfUpLeft (adj : AdjMap) (pos : PosMap) (v : String) : PosMap :=
  let nbrs := adj[v]! |>.filter (fun v => v ∈ pos)
  if h: v ∉ pos ∧ nbrs.size ≥ 2 then
    -- check if there is one that is left of all others and one that is above all others
    let lefttoright := nbrs.toList.mergeSort (fun u v => pos[u]!.1 ≤ pos[v]!.1) |>.toArray
    let uptodown := nbrs.toList.mergeSort (fun u v => pos[u]!.2 ≤ pos[v]!.2) |>.toArray
    let left := lefttoright[0]!
    let up := uptodown[0]!
    if pos[left]!.1 < pos[lefttoright[1]!]!.1 ∧ pos[up]!.2 < pos[uptodown[1]!]!.2 then
      -- if so, update PosMap to insert it with the (max(), max()) position
      pos.insert v (pos[up]!.1 , pos[left]!.2)
    else
      pos
  else
    pos

def fillRest (adj : AdjMap) (pos : PosMap) (unseen : HashSet String) : PosMap :=
  if unseen.size = 0 then
    pos
  else
    let newpos := unseen.fold (updateIfUpLeft adj) pos
    let newunseen := unseen.diff (HashSet.ofList newpos.keys)
    if h : newunseen.size < unseen.size then
      fillRest adj newpos newunseen
    else
      newpos
  termination_by unseen.size

def buildPositions (adj : AdjMap) (upleft : String) : PosMap :=
  let pos := ({} : PosMap).insert upleft (0 , 0)
  let nbrs := adj[upleft]!.toArray
  let pos := fillEdge adj pos ((HashSet.ofList adj.keys).erase upleft) nbrs[0]! (0 , 1) (0 , 1)  -- fill down
  let pos := fillEdge adj pos ((HashSet.ofList adj.keys).erase upleft) nbrs[1]! (1 , 0) (1 , 0)  -- fill right
  fillRest adj pos ((HashSet.ofList adj.keys).insert upleft)

def allFlipsAndRotations (pos : PosMap) : List PosMap :=
  let flips : List Matrix := [⟨1,0,0,1⟩, ⟨1,0,0,-1⟩]
  let rotates : List Matrix := [⟨1,0,0,1⟩, ⟨0,-1,1,0⟩, ⟨-1,0,0,-1⟩, ⟨0,1,-1,0⟩]
  let transforms : List Matrix := flips.flatMap (fun X => rotates.map (fun Y => X * Y))
  transforms.map (fun X => pos.fold (fun acc state p => acc.insert state (X * p)) {})

def transformNeeded (fixed : PosMap) (pos : PosMap) : Option (PosMap × Pos) :=
  let keys := fixed.keys
  if h: keys.length > 0 then
    let delta : Pos := fixed[keys.head!]! - pos[keys.head!]!
    if keys.all (fun k => fixed[k]! - pos[k]! = delta) then
      some (pos , delta)
    else
      none
  else
    none

def part2 (input : AdjMap) : Pos :=
  let corners := input.filter (fun k v => v.size = 2) |>.keys
  let pos := buildPositions input corners[0]!
  let all_pos := allFlipsAndRotations pos
  let fixed : PosMap := HashMap.ofList [("1", (47, 30)) , ("2", (29,59)), ("3", (56,35))]
  let valid_transform := all_pos.filterMap (transformNeeded fixed) |>.head!
  valid_transform.1["2026"]! + valid_transform.2


end Day6

open Day6

def parseLine (line : String) : (String × List String) :=
  let ab := line.splitOn "-" |>.toArray
  (ab[0]! , ab[1]!.splitOn ",")

-- need to make each string map to ALL its neighbors
def parse (contents : String) : AdjMap :=
  let adjlist := contents.trimAscii.toString.splitOn "\n" |>.map parseLine
  let next (hmap : AdjMap) (pr : String × List String) : AdjMap :=
    hmap.insert pr.1 (HashSet.ofList pr.2)
  let adjmap : AdjMap := adjlist.foldl next {}
  -- if k -> s, then insert k into s's adjacency set
  let next2 (hmap : AdjMap) (k : String) (v : HashSet String) : AdjMap :=
    let next3 (acc : AdjMap) (s : String) : AdjMap :=
      acc.insert s ((acc.insertIfNew s {})[s].insert k)
    v.fold next3 hmap
  adjmap.fold next2 adjmap

def main (args : List String) : IO Unit := do
  let input := parse (← IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {Day6.part1 input}"
  IO.println s!"Part 2: {Day6.part2 input}"

