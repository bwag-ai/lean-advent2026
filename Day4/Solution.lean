import Batteries
import Std.Data.HashMap
import Std.Data.HashSet
open Std

namespace Day4

def everyNthCharFrom (s : Array Char) (n : Nat) (i : Nat) : List Char :=
  let indices : List Nat := (List.range s.size).filter (fun k => k ≥ i ∧ k % n = i % n)
  let chars : List Char := indices.filterMap (s[·]?)  -- every index is valid, but need ? to compile
  chars.eraseDups.erase '?'

def indsAreUnique (s : Array Char) (n : Nat) (i : Nat) : Bool :=
  (everyNthCharFrom s n i).length ≤ 1

def isValidPatternOfLength (s : Array Char) (n : Nat) : Bool :=
  (0...=n).toList.all (indsAreUnique s n)

def minValidPattern (s : Array Char) : Nat :=
  let natlist : List Nat := (1...s.size).toList.filter (isValidPatternOfLength s)
  if h: natlist ≠ [] then
    natlist.min h
  else
    s.size

def part1 (input : List (Array Char)) : Nat :=
  input.map minValidPattern |>.sum

def part2 (input : List (Array Char)) : Nat :=
  minValidPattern input.toArray.flatten

end Day4


def parse (input : String) : List (Array Char) :=
  input.trimAscii.toString.splitOn "\n" |>.map (·.toList.toArray)

def main (args : List String) : IO Unit := do
  let input := parse (← IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {Day4.part1 input}"
  IO.println s!"Part 2: {Day4.part2 input}"

