import Batteries
import Std.Data.HashMap
import Std.Data.HashSet
open Std

namespace Day7


-- Types and parsing

structure Pos where
  x : Int
  y : Int
  deriving Repr

instance : ToString Pos := ⟨fun p => (toString p.x) ++ "," ++ (toString p.y)⟩

instance : Add Pos := ⟨fun a b => ⟨a.x + b.x , a.y + b.y⟩⟩
instance : Sub Pos := ⟨fun a b => ⟨a.x - b.x , a.y - b.y⟩⟩
instance : HMul Int Pos Pos := ⟨fun t a => ⟨t * a.x , t * a.y⟩⟩
instance : HDiv Pos Int Pos := ⟨fun a t => ⟨a.x / t , a.y / t⟩⟩


inductive InputLine where
 | At : String -> Int -> Int -> InputLine
 | From : String -> Int -> Int -> String -> InputLine
 | Between : String -> String -> String -> InputLine
 deriving Repr

def toSignedString (n : Int) : String :=
  if n ≥ 0 then "+" ++ (toString n) else (toString n)

def parseSignedString (s : String) : Option Int := do
  let first <- (s.take 1).toString
  if first = "+" then
    (s.drop 1).toString.toInt?
  else
    s.toInt?
  

def InputLine.toString : InputLine -> String
 | InputLine.At s a b => s ++ " is at " ++ (ToString.toString a) ++ "," ++ (ToString.toString b)
 | InputLine.From s a b t => s ++ " is " ++ (toSignedString a) ++ "," ++ (toSignedString b) ++ " from " ++ t
 | InputLine.Between s u v => s ++ " is between " ++ u ++ " and " ++ v

instance : ToString InputLine := ⟨InputLine.toString⟩

def InputLine.parse (line : String) : Option InputLine := do
  let ab := line.splitOn " is "
  let s <- ab[0]?
  let rest <- ab[1]?
  let next2 <- (rest.take 2).toString
  if next2 = "at" then
    let nums := (rest.drop 3).toString.splitOn ","
    let astr <- nums[0]?
    let a <- astr.toInt?
    let bstr <- nums[1]?
    let b <- bstr.toInt?
    return (InputLine.At s a b)
  else if next2 = "be" then
    let nodes := (rest.drop 8).toString.splitOn " and "
    let u <- nodes[0]?
    let v <- nodes[1]?
    return (InputLine.Between s u v)
  else
    let parts := rest.splitOn " from "
    let t <- parts[1]?
    let numpart <- parts[0]?
    let numstrs := numpart.splitOn ","
    let astr <- numstrs[0]?
    let a <- parseSignedString astr
    let bstr <- numstrs[1]?
    let b <- parseSignedString bstr
    return (InputLine.From s a b t)
  

-- by naive Topological sort (quadratic time):
-- go through unseen nodes, set positions of those whose dependencies are set, remove them from unseen, repeat

abbrev LineMap := HashMap String InputLine

-- map s to the nodes it *depends on*
abbrev AdjMap := HashMap String (HashSet String)

abbrev PosMap := HashMap String Pos

def addLineToLM (LM : LineMap) (line : InputLine) : LineMap :=
  match line with
  | InputLine.At s a b => (if s ∈ LM then panic! s!"{s}" else LM.insert s line)
  | InputLine.From s a b t => LM.insert s line
  | InputLine.Between s u v => LM.insert s line

def buildLM : List InputLine -> LineMap :=
  List.foldl addLineToLM {}

def addLineToAdj (A : AdjMap) : InputLine -> AdjMap
 | InputLine.At s a b => A
 | InputLine.From s a b t => A.insert s ((A.getD s ∅).insert t)
 | InputLine.Between s u v => A.insert s (((A.getD s ∅).insert u).insert v)

def buildAdj : List InputLine -> AdjMap :=
  List.foldl addLineToAdj {}

def setPositionOption (LM : LineMap) (A : AdjMap) (P : PosMap) (s : String) : Option PosMap := do
  let line <- LM[s]?
  match line with
  | InputLine.At s a b => P.insert s ⟨a , b⟩
  | InputLine.From s a b t =>
      let tpos <- P[t]?
      P.insert s (tpos + ⟨a , b⟩)
  | InputLine.Between s u v =>
      let upos <- P[u]?
      let vpos <- P[v]?
      P.insert s ((upos + vpos) / (2 : Int))

def setPosition (LM : LineMap) (A : AdjMap) (P : PosMap) (s : String) : PosMap :=
  (setPositionOption LM A P s).getD P

def buildPosUp (P : PosMap) (LM : LineMap) (A : AdjMap) (unseen : HashSet String) : PosMap :=
  let new := unseen.filter (fun s => s ∉ P ∧ (A.getD s ∅).all (· ∉ unseen))   -- not done, but dependencies done
  let newunseen := unseen.diff new
  if h: newunseen.size < unseen.size then
    let newP := new.fold (setPosition LM A) P
    buildPosUp newP LM A newunseen
  else
    P
  termination_by unseen.size

def buildPos (LM : LineMap) (A : AdjMap) : PosMap :=
  buildPosUp ∅ LM A (HashSet.ofList LM.keys)
  

-- parts

def part1 (input : List InputLine) : Pos :=
  let LM := buildLM input
  let A := buildAdj input
  let P := buildPos LM A
  P["SHOVEL"]?.getD ⟨-1,-1⟩

def part2 (input : List InputLine) : Pos :=
  let LM := buildLM input
  let A := buildAdj input
  let P := buildPos LM A
  P["X"]?.getD ⟨-1,-1⟩


end Day7


open Day7

def parse (input : String) : List InputLine :=
  input.trimAscii.toString.splitOn "\n" |>.filterMap InputLine.parse

def main (args : List String) : IO Unit := do
  let input := parse (← IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {Day7.part1 input}"
  IO.println s!"Part 2: {Day7.part2 input}"

