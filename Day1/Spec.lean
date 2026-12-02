import Mathlib

namespace Day1


-- Claim: `n` is the correct answer on input `nums`
-- if fewer than 3 unique values, correct answer = 0 (non-obvious)
def eitherPartSpec (nums : List Nat) (n : Nat) (cmp : Nat → Nat → Bool) : Prop :=
  ∃ a b c : ℕ,
    a ≠ b
    ∧ a ≠ c
    ∧ b ≠ c
    ∧ n = a*b*c
    ∧ ∀ x ∉ [a, b, c], x ∈ nums ->
      cmp (nums.count a) (nums.count x)
      ∧ cmp (nums.count b) (nums.count x)
      ∧ cmp (nums.count c) (nums.count x)

def part1Spec (nums : List Nat) (n : Nat) : Prop :=
  eitherPartSpec nums n (· ≥ ·)

def part2Spec (nums : List Nat) (n : Nat) : Prop :=
  eitherPartSpec nums n (· ≤ ·)

end Day1
