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
 | Past : String -> String -> String -> InputLine      -- (a,b,c) are located as b---c---a
 | Equals : String -> String -> InputLine   -- s and t are the same
 deriving Repr

def toSignedString (n : Int) : String :=
  if n ≥ 0 then "+" ++ (toString n) else (toString n)

def parseSignedString (s : String) : Option Int := do
  let first := (s.take 1).toString
  if first = "+" then
    (s.drop 1).toString.toInt?
  else
    s.toInt?
  

def InputLine.toString : InputLine -> String
 | InputLine.At s a b => s ++ " is at " ++ (ToString.toString a) ++ "," ++ (ToString.toString b)
 | InputLine.From s a b t => s ++ " is " ++ (toSignedString a) ++ "," ++ (toSignedString b) ++ " from " ++ t
 | InputLine.Between s u v => s ++ " is between " ++ u ++ " and " ++ v
 | InputLine.Past s u v => s ++ " is past " ++ u ++ " and " ++ v
 | InputLine.Equals s t => s ++ " is equal to " ++ t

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
  -- don't parse my custom "past" constructor 


def addNodes (hs : HashSet String) : InputLine -> HashSet String
 | InputLine.At s a b => hs.insert s
 | InputLine.From s a b t => (hs.insert s).insert t
 | InputLine.Between s u v => ((hs.insert s).insert u).insert v
 | InputLine.Past s u v => ((hs.insert s).insert u).insert v
 | InputLine.Equals s t => (hs.insert s).insert t

def getAllNodes (lines : List InputLine) : HashSet String :=
  lines.foldl addNodes ∅

def newLinesFrom : InputLine -> Option (List InputLine)
  | InputLine.Between s u v => some [InputLine.Past u v s , InputLine.Past v u s]
  | InputLine.From s x y t  => some [InputLine.From t (-x) (-y) s]
  | _ => none

def addLinesPast (input : List InputLine) : List InputLine :=
  let new := input.filterMap newLinesFrom |>.flatten
  input ++ new


-- -- generate a constraint from this ordered pair, if possible
-- def genNewLine (x y : InputLine) : Option InputLine :=
--   match (x , y) with
--   | (InputLine.At t a b , InputLine.From s a2 b2 t) => some InputLine.At s (a + a2) (b + b2)
--   | (InputLine.At s a b , InputLine.Equals s t) => some InputLine.At t a b
--   | (InputLine.From s a b t , InputLine.From t a2 b2 u) => some InputLine.From s (a + a2) (b + b2) u
--   | (InputLine.From s a b t , InputLine.Equals t u) => some InputLine.From s a b u
--   | (InputLine.Between s u v , InputLine.Between 
--   | (_ , _) => none


abbrev PosMap := HashMap String Pos

def updatePosForOption (P : PosMap) (line : InputLine) : Option PosMap := do
  match line with
  | InputLine.At s a b => P.insert s ⟨a , b⟩
  | InputLine.From s a b t =>
      let tpos <- P[t]?
      P.insert s (tpos + ⟨a , b⟩)
  | InputLine.Between s u v =>
      let upos <- P[u]?
      let vpos <- P[v]?
      P.insert s ((upos + vpos) / (2 : Int))
  | InputLine.Past s u v =>
      let upos <- P[u]?
      let vpos <- P[v]?
      P.insert s (vpos + (vpos - upos))  -- v is between u and s
  | InputLine.Equals s t =>
      let tpos <- P[t]?
      P.insert s tpos

def updatePosFor (P : PosMap) (line : InputLine) : PosMap :=
  match updatePosForOption P line with
  | some newP => newP
  | none => P

def updatePos (P : PosMap) (lines : List InputLine) : PosMap :=
  lines.foldl updatePosFor P


-- def ReplaceEquals (P : PosMap) : PosMap :=
--   let postonode : HashMap Pos String := P.fold (fun acc s p => acc.insert p s)
--   ∅ 
  

def buildP (P : PosMap) (lines : List InputLine) (unset : HashSet String) : PosMap :=
  dbg_trace s!"{unset.size}"
  let newP := updatePos P lines
  let newunset := unset.diff (HashSet.ofList newP.keys)
  if h : newunset.size < unset.size then
    buildP newP lines newunset
  else
    newP
  termination_by unset.size


-- parts

def getPosMap (input : List InputLine) : PosMap :=
  let all := addLinesPast input
  let nodes := getAllNodes input
  buildP ∅ all nodes


end Day7


open Day7

def parse (input : String) : List InputLine :=
  input.trimAscii.toString.splitOn "\n" |>.filterMap InputLine.parse

def main (args : List String) : IO Unit := do
  let input := parse (← IO.FS.readFile args[0]!)
  let P := Day7.getPosMap input
  IO.println s!"Part 1: {P["SHOVEL"]?.getD ⟨-1,-1⟩}"
  IO.println s!"Part 2: {P["X"]?.getD ⟨-1,-1⟩}"

