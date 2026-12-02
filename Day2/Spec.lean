import Mathlib

namespace Day2


-- witness[i] = index of ith waypoint, which has character program[i-1]
-- Claim: if witness[i] = n and program[i-1] = c, then waypoints[n] = c and none of waypoints[witness[i-1]+1], ... = c.
-- def part1Spec : (waypoints : List Char) (program : List Char) (witness : List Nat) (ans : Nat) : Prop :=
--   witness.sum = ans
--   ∧ witness.len = program.len + 1
--   ∧ witness.len > 0
--   ∧ witness[0] = 0
--   ∧ ∀ i < witness.len - 1, witness[i] < witness[i+1]
--   ∧ witness[witness.len - 1] < waypoints.len
--   ∧ ∀ i < witness.len, i > 0 ->
--     program[i-1] = waypoints[witness[i]]
--     ∧ ∀ n < witness[i], n > witness[i-1] -> waypoints[n] ≠ program[i-1]
  



end Day2
