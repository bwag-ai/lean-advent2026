import Batteries
import Std.Data.HashMap
import Std.Data.HashSet
open Std

namespace Day5

-- types and setup

abbrev Digit := Fin 10

def Digit.fromChar? : Char → Option Digit
  | '0' => some 0
  | '1' => some 1
  | '2' => some 2
  | '3' => some 3
  | '4' => some 4
  | '5' => some 5
  | '6' => some 6
  | '7' => some 7
  | '8' => some 8
  | '9' => some 9
  | _ => none

inductive Button where
 | Append : Digit → Button
 | Multiply : Nat → Button
 | Divide : Nat → Button
 | Replace : Digit → Digit → Button
 | Oct
 | Bksp

def Button.toString : Button -> String
 | Button.Append d => "[" ++ (ToString.toString d.val) ++ "]"
 | Button.Multiply d => "[*" ++ (ToString.toString d) ++ "]"
 | Button.Divide d => "[/" ++ (ToString.toString d) ++ "]"
 | Button.Replace a b => "[" ++ (ToString.toString a.val) ++ "->" ++ (ToString.toString b.val) ++ "]"
 | Button.Oct => "[oct]"
 | Button.Bksp => "[bksp]"

instance : ToString Button := ⟨ Button.toString ⟩ 

def parseDigit (s : String) : Option Digit :=
  let arr := s.toList.toArray
  if h: arr.size = 1 then
    Digit.fromChar? arr[0]
  else
    none

-- assume [] have been stripped already
def Button.parse? (s : String) : Option Button :=
  if s = "oct" then
    some Button.Oct
  else if s = "bksp" then
    some Button.Bksp
  else if s.contains "->" then
    let ab := s.splitOn "->"
    if h: ab.length = 2 then
      let a := parseDigit ab[0]
      let b := parseDigit ab[1]
      match (a , b) with
      | (some x , some y) => Button.Replace x y
      | _ => none
    else
      none
  else if s.contains "/" then
    match (s.replace "/" "").toNat? with
    | some x => Button.Divide x
    | none => none
  else if s.contains "*" then
    match (s.replace "*" "").toNat? with
    | some x => Button.Multiply x
    | none => none
  else
    match parseDigit s with
    | some x => Button.Append x
    | none => none

abbrev State := Nat

def Press (s : State) : Button → State
  | Button.Append d => 10 * s + d
  | Button.Multiply d => s * d 
  | Button.Divide d => s / d
  | Button.Replace a b => (toString s).replace (toString a) (toString b) |>.toNat!
  | Button.Oct => String.ofList ((8 : Nat).toDigits s) |>.toNat!
  | Button.Bksp => s / 10

def nextStates (bs : List Button) (ss : List State) :=
  ss.map (fun s => bs.map (fun b => Press s b)) |>.flatten.eraseDups


-- part 1

def addNextStates (bs : List Button) (ss : List State) :=
  ss ++ (nextStates bs ss) |>.eraseDups

def statesAfterPresses (bs : List Button) : Nat → List State
  | 0 => [0]
  | k + 1 => addNextStates bs (statesAfterPresses bs k)

def part1 (input : List Button) : Nat :=
  statesAfterPresses input 3 |>.sum


-- part 2

def MAXSTATE := 10000

def LimitPress (s : State) (b : Button) : State :=
  let new := Press s b
  if new < MAXSTATE then
    new
  else
    s

-- erase everything in the list from the hashset
def setDifferenceFromList [BEq α] [Hashable α] (hs : HashSet α) (xs : List α) : HashSet α :=
  xs.foldl (fun acc x => acc.erase x) hs

-- keep everything in the list if also in the hashset
def setIntersectToList [BEq α] [Hashable α] (hs : HashSet α) (xs : List α) : List α :=
  let step (acc : List α) (x : α) : List α :=
    if x ∈ hs then
      x :: acc
    else
      acc
  xs.foldl step []

-- given a hashset of unseen states, and a frontier of states we now visit,
-- mark the frontier as visited by removing them from unseen
-- and recurse on the frontier states we're seeing for the first time
def eliminateUnseen (bs : List Button) (unseen : HashSet State) (frontier : List State) : HashSet State :=
  let next_unseen := setDifferenceFromList unseen frontier
  if h: next_unseen.size < unseen.size then
    let new_frontier := setIntersectToList unseen frontier
    let next_frontier := nextStates bs new_frontier
    eliminateUnseen bs next_unseen next_frontier
  else
    unseen
  termination_by unseen.size

def part2 (input : List Button) : Nat :=
  let unseen := eliminateUnseen input (HashSet.ofList (List.range MAXSTATE)) [0]
  let sum_all := MAXSTATE * (MAXSTATE - 1) / 2
  sum_all - unseen.toList.sum

end Day5


open Day5

def stripBrackets (s : String) : String :=
  s.replace "[" "" |>.replace "]" ""

def parse (input : String) : List Button :=
  let stringlist := input.trimAscii.toString.splitOn " " |>.map stripBrackets
  stringlist.filterMap Button.parse?

def main (args : List String) : IO Unit := do
  let input : List Button := parse (← IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {Day5.part1 input}"
  IO.println s!"Part 2: {Day5.part2 input}"

--  let rawInput := (← IO.FS.readFile args[0]!)
--  let stringlist := rawInput.trimAscii.toString.splitOn " " |>.map stripBrackets
