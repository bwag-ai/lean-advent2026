import Mathlib
import Day8.Solution

namespace Day8

def isCorrectSeq (seed : String) (seq : ℕ -> Char) : Prop :=
  (∀ i (h: i < seed.length), seq i = seed.toList[i])
  ∧ (∀ n ≥ 1, ∀ i ∈ (1...=n), seq (n+i-2) = seq (seed.length + (n*(n+1)/2) - i))

def stringMatchesSeq (seq : ℕ -> Char) (start : Nat) (password : String) : Prop :=
  ∀ i (h: i ∈ (0...password.length)), password.toList[i] = seq (start - 1 + i)

def partBothSpec (seed : String) (start length : Nat) (output : String) : Prop :=
  seed.length ≥ 2
  ∧ output.length = length
  ∧ ∃ seq : ℕ -> Char,
    isCorrectSeq seed seq
    ∧ stringMatchesSeq seq start output

end Day8

