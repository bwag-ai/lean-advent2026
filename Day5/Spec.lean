import Mathlib
import Day5.Solution

namespace Day5

-- reuses Press and LimitPress from Day5.Solution

def isLegalSeq (legal : List Button) (seq : List Button) : Prop :=
  ∀ b ∈ seq, b ∈ legal

def ReachesFrom (start : State) (PressFunc : State -> Button -> State) (final : State) (seq : List Button) : Prop :=
  match seq with
  | [] => start = final
  | b :: rest => ReachesFrom (PressFunc start b) PressFunc final rest

def Reaches := ReachesFrom 0

def LegallyReaches (PressFunc : State -> Button -> State) (input : List Button) (s : State) (seq : List Button) : Prop :=
  isLegalSeq input seq
  ∧ Reaches PressFunc s seq

def LegallyReachesWithin (steps : Nat) (input : List Button) (s : State) (seq : List Button) : Prop :=
  LegallyReaches Press input s seq  -- Press from Solution.lean
  ∧ seq.length ≤ steps

def is3ReachableSet (input : List Button) (reachable : List State) : Prop :=
  0 ∈ reachable
  ∧ (∀ s ∈ reachable, ∃ seq, LegallyReachesWithin 3 input s seq)
  ∧ (∀ seq state, LegallyReachesWithin 3 input state seq → state ∈ reachable)

def isFullReachableSet (input : List Button) (reachable : List State) : Prop :=
  0 ∈ reachable
  ∧ (∀ state ∈ reachable, ∃ seq, LegallyReaches LimitPress input state seq)  -- LimitPress from Solution.lean
  ∧ (∀ seq state, LegallyReaches LimitPress input state seq -> state ∈ reachable)

def partSpec (reachable_spec : List Button -> List State -> Prop) (input : List Button) (n : Nat) :=
  ∃ reachable : List State,
  reachable_spec input reachable
  ∧ reachable.Nodup
  ∧ reachable.sum = n

def part1Spec := partSpec is3ReachableSet

def part2Spec := partSpec isFullReachableSet


end Day5
