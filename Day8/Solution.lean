import Batteries
import Std.Data.HashMap
import Std.Data.HashSet
open Std

namespace Day8

-- lower bound a is inclusive, upper bound b is exclusive
def binarySearchHelper (A : Array Nat) (x a b: Nat) : Nat :=
  if a ≥ b then
    a
  else
    let i := (b - a) / 2
    if x = A[a + i]! then
      a + i
    else if x < A[a + i]! then
      binarySearchHelper A x a (a+i)
    else
      binarySearchHelper A x (a+i+1) b
  termination_by b-a

-- position of x in the sorted list A, or where x should be inserted if not present
def binarySearch (A : Array Nat) (x : Nat) : Nat :=
  binarySearchHelper A x 0 A.size


-- return A where A[N] = 0-based index where run N-1 ends (0 = seed)
-- [len(seed)-1, len(seed), len(seed) + 2, len(seed) + 5,...]
def indsUpTo (seedLen maxInd : Nat) : Array Nat :=
  let maxK := (2 * maxInd).sqrt
  (List.range' 1 (maxK+1)).foldl (fun acc x => acc.push (acc[acc.size-1]! + x)) [seedLen-1].toArray


-- takes a one-based index
def charAtOneBased (seed : String) (nums : Array Nat) (x : Nat) : Char :=
  let zx := x - 1
  let N := binarySearch nums zx   -- which run length (0 = seed)
  if N = 0 then                   -- zx < len(seed)
    seed.toList.toArray[zx]!
  else
    let k := nums[N]! - zx         -- zx is the kth read char of Nth batch
    if h: (N + k) < x then
      charAtOneBased seed nums (N + k)
    else
      '0'  -- to prove termination; o.w. need to use properties of `nums`


def partBoth (seed : String) (start length : Nat) : String :=
  let nums := indsUpTo seed.length (start + length + 1)
  let addNextChar acc x :=
    acc.push (charAtOneBased seed nums x)
  (List.range' start length).foldl addNextChar ""


end Day8

def parse (input : String) : (String × Nat × Nat) :=
  let lines := input.trimAscii.toString.splitOn "\n"
  let seed := (lines[0]!.splitOn ": ")[1]!
  let start := (lines[1]!.splitOn ": ")[1]! |>.toNat!
  let length := (lines[2]!.splitOn ": ")[1]! |>.toNat!
  (seed , start , length)

def main (args : List String) : IO Unit := do
  let (seed , start , length) := parse (← IO.FS.readFile args[0]!)
  IO.println s!"Part 1: {Day8.partBoth seed start length}"
  IO.println s!"Part 2: {Day8.partBoth seed (start + 100000000000000) length}"

