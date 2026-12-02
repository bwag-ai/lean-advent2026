import Std.Data.HashMap 
open Std

namespace Day1

def parse (input : String) : List Nat :=
  input.splitOn "\n" |>.filterMap (·.trimAscii.toNat?)   -- claude


def either_part (nums : List Nat) (cmp : Nat → Nat → Bool) : Nat :=
  let step (acc : HashMap Nat Nat) (n : Nat) : HashMap Nat Nat :=
    acc.insert n ((acc.getD n 0) + 1)
  let counts : HashMap Nat Nat :=
    nums.foldl step {}
  let pairs : List (Nat × Nat) :=
    counts.toList.mergeSort (fun a b => cmp a.2 b.2)
  if atleast3vals : (pairs.length < 3) then
    0
  else
    pairs[0].1 * pairs[1].1 * pairs[2].1

def part1 (nums : List Nat) : Nat := either_part nums (· ≥ ·)
  
def part2 (nums: List Nat) : Nat := either_part nums (· ≤ ·)

end Day1

-------- entry point for `lake exe day1 [path]` (moved from Day1/Main.lean)
open Day1

def INPUT : String := "Day1/input.txt"

def main(args : List String) : IO Unit := do
  let path := args.headD INPUT
  let nums := parse (<- IO.FS.readFile path)
  IO.println s!"Part 1: {part1 nums}"
  IO.println s!"Part 2: {part2 nums}"
