import Batteries
import Std.Data.HashMap
import Std.Data.HashSet
open Std

namespace Day7


-- Types and parsing

structure Pos where
  x : Rat
  y : Rat
  deriving Repr

instance : ToString Pos := ⟨fun p => (toString p.x) ++ "," ++ (toString p.y)⟩

instance : Add Pos := ⟨fun a b => ⟨a.x + b.x , a.y + b.y⟩⟩
instance : Sub Pos := ⟨fun a b => ⟨a.x - b.x , a.y - b.y⟩⟩
instance : HMul Int Pos Pos := ⟨fun t a => ⟨t * a.x , t * a.y⟩⟩
instance : HDiv Pos Int Pos := ⟨fun a t => ⟨a.x / t , a.y / t⟩⟩

abbrev PosMap := HashMap String Pos

abbrev Matrix := Array (Array Rat)
abbrev Vector := Array Rat

inductive InputLine where
 | At : String -> Int -> Int -> InputLine
 | From : String -> Int -> Int -> String -> InputLine
 | Between : String -> String -> String -> InputLine
 deriving Repr

def parseSignedString (s : String) : Option Int := do
  let first := (s.take 1).toString
  if first = "+" then
    (s.drop 1).toString.toInt?
  else
    s.toInt?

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

def nodeListAcc (acc : List String) : InputLine -> List String
 | InputLine.At s a b => s :: acc
 | InputLine.From s a b t => s :: (t :: acc)
 | InputLine.Between s u v => s :: (u :: (v :: acc))

def getNodeList (L : List InputLine) : List String :=
  L.foldl nodeListAcc []

def getIndToNode (NL : List String) : HashMap String Nat :=
  NL.zipIdx.foldl (fun acc (s , i) => acc.insert s i) ∅


def addToMatrix (NL : List String) (IN : HashMap String Nat) (M : Matrix) : (InputLine × Nat) -> Matrix
 | (InputLine.At s a b , i) => M[i]![IN[s]!]! 
 | (InputLine.From s a b t , i) => 
 | (InputLine.Between s u v , i) => 

def getNodeMatrix (L : List InputLine) (NL : List String) (IN : HashMap String Nat) : Matrix :=
  let n := L.length
  let m := NL.length + 1
  let M := Array.replicate n (Array.replicate m (0 : Rat))
  L.zipIdx.foldl (addToMatrix NL IN) M

def getPosMap (L : List InputLine) : PosMap :=
  let NL := getNodeList L
  let IN := getIndToNode NL
  let A := getMatrix L NL IN
  ∅ 

end Day7


open Day7

def parse (input : String) : List InputLine :=
  input.trimAscii.toString.splitOn "\n" |>.filterMap InputLine.parse

def main (args : List String) : IO Unit := do
  let input := parse (← IO.FS.readFile args[0]!)
  let P := Day7.getPosMap input
  IO.println s!"Part 1: {P["SHOVEL"]?.getD ⟨-1,-1⟩}"
  IO.println s!"Part 2: {P["X"]?.getD ⟨-1,-1⟩}"

