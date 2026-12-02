import Mathlib
import Day2.Solution

namespace Day2

-- Color is finite and we can iterate over it
def Color.all : List Color := [.R, .O, .Y, .G, .B, .V]

theorem Color.mem_all (c : Color) : c ∈ Color.all := by cases c <;> decide

instance : Fintype Color := Fintype.ofList Color.all Color.mem_all


def waypoints : List Color := "roygbv".toList.filterMap Color.from?

lemma lenWaypoints : waypoints.length = 6 := by decide



-- witness[i] = distance traveled to ith waypoint, which has character program[i-1]
-- Claim to be shown: if witness[i] = n and program[i-1] = c, then waypoints[n % 6] = c and none of waypoints[(witness[i-1]+1) % 6], ... = c.
def part1SpecHelper (program : List Color) (witness : List Nat) (ans : Nat) : Prop :=
  ∃ nonemptywitness : witness.length > 0,
    witness[0] = 0
    ∧ witness[witness.length - 1] = ans
    ∧ witness.IsChain (· < ·)
    ∧ ∃ witnessonelonger : witness.length = program.length + 1,
      ∀ i, ∀ inbetween : i > 0 ∧ i < witness.length,
        program[i-1] = waypoints[witness[i] % 6]'(by rw [lenWaypoints]; omega)
        ∧ (∀ n < witness[i], n > witness[i-1] -> waypoints[n % 6]'(by rw [lenWaypoints]; omega) ≠ program[i-1])
  

def part1Spec (program : List Color) (ans : Nat) : Prop :=
  ∃ witness : List Nat,
    part1SpecHelper program witness ans

def dist (a b : Color) : Nat :=
  let i := waypoints.idxOf a
  let j := waypoints.idxOf b
  match compare i j with
  | .lt => j - i
  | .gt => 6 + j - i
  | .eq => 6


-- from a, dist to b and remaining program if b in program, else none
def distAndRemainder (a b : Color) (program : List Color) : Option (Nat × Color × {l : List Color // l.length < program.length}) :=
  if h : b ∈ program then
    let remain := program.erase b
    let proof : remain.length < program.length := by rw [List.length_erase_of_mem h]; have := List.length_pos_of_mem h; omega
    some (dist a b, b, ⟨remain, proof⟩)
  else
    none

def allDistAndRemainders (c : Color) (program : List Color) : List (Nat × Color × {l : List Color // l.length < program.length}) :=
  Color.all.filterMap (distAndRemainder c · program)

def maxDistAndRemainder (c : Color) (program : List Color) : Option (Nat × Color × {l : List Color // l.length < program.length}) :=
  (allDistAndRemainders c program).argmax (·.1)

def maxTotalDistFrom (c : Color) (program : List Color) : Nat :=
  match maxDistAndRemainder c program with
  | some (d, x, ⟨leftover, proof⟩) => d + (maxTotalDistFrom x leftover)
  | none => 0
  termination_by program.length

def part2Spec (program : List Color) : Nat :=
  maxTotalDistFrom Color.R program


end Day2
