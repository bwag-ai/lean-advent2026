import Batteries
import Std.Data.HashMap 
import Std.Data.HashSet
open Std

namespace Day2

def template : List Char := "roygbvroygbv".toList

def dist_to_next (a b : Char) : Nat :=
  (template.drop ((template.idxOf a) + 1)).idxOf b + 1

def total_dist (program : List Char) : Nat :=
  let step (acc : Char × Nat) (c : Char) : Char × Nat :=
    (c, acc.2 + (dist_to_next acc.1 c))
  program.foldl step ('r', 0) |>.2

def part1 := total_dist



def part2 (program : List Char) : Nat :=
  let offsets : List Nat := (program.eraseDups.erase 'r').map (template.idxOf ·)
  6 * (program.length - 1) + (offsets.foldl min 6)


def parse (input : String) : List Char :=
  input.trimAscii.toString.toList

end Day2


open Day2

def main(args : List String) : IO Unit := do
  let program := parse (<- IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {part1 program}"
  IO.println s!"Part 2: {part2 program}"


