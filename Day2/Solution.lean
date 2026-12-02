import Batteries
import Std.Data.HashMap 
import Std.Data.HashSet
open Std

namespace Day2

inductive Color where
  | R | O | Y | G | B | V
  deriving DecidableEq, Repr, Inhabited

def Color.from? : Char -> Option Color
  | 'r' => some R
  | 'o' => some O
  | 'y' => some Y
  | 'g' => some G
  | 'b' => some B
  | 'v' => some V
  | _ => none

def template : List Color := "roygbvroygbv".toList.filterMap Color.from?

def dist_to_next (a b : Color) : Nat :=
  (template.drop ((template.idxOf a) + 1)).idxOf b + 1

def total_dist (program : List Color) : Nat :=
  let step (acc : Color × Nat) (c : Color) : Color × Nat :=
    (c, acc.2 + (dist_to_next acc.1 c))
  program.foldl step (Color.R, 0) |>.2

def part1 := total_dist



-- note the if/else is necessary because for an empty program,
-- program.length - 1 == 0 - 1 == 0 in Lean's Nat type
def part2 (program : List Color) : Nat :=
  if program.length = 0 then
    0
  else
    let offsets : List Nat := (program.eraseDups.erase Color.R).map (template.idxOf ·)
    6 * (program.length - 1) + (offsets.foldl min 6)


def parse (input : String) : List Color :=
  input.trimAscii.toString.toList.filterMap Color.from?

end Day2


open Day2

def main(args : List String) : IO Unit := do
  let program := parse (<- IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {part1 program}"
  IO.println s!"Part 2: {part2 program}"


