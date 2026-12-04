import Mathlib
import Day4.Solution

namespace Day4

inductive Color where
  | R | O | Y | G | B | V | Q
  deriving DecidableEq, Repr

def Color.ofChar? : Char → Option Color
 | 'r' => some R
 | 'o' => some O
 | 'y' => some Y
 | 'g' => some G
 | 'b' => some B
 | 'v' => some V
 | '?' => some Q
 | _ => none

def Color.toChar : Color -> Char
 | R => 'r' | O => 'o' | Y => 'y' | G => 'g' | B => 'b' | V => 'v' | Q => '?'

abbrev Pattern := Array Color

def Pattern.toCharArray (p : Pattern) : Array Char :=
  p.map Color.toChar

def COLORS : Pattern := [Color.R, Color.O, Color.Y, Color.B, Color.G, Color.V, Color.Q].toArray

def patternIsValid (s : Pattern) (p : Pattern) : Bool :=
  if h: s.size > 0 ∧ p.size > 0 then
    (List.finRange s.size).all (fun i => decide (s[i] = Color.Q ∨ s[i] = p[i % p.size]'(Nat.mod_lt _ h.2)))
  else
    false

def allPatternsUpTo (n : Nat) : Array Pattern :=
  if h: n > 1 then
    let sofar := allPatternsUpTo (n-1)
    COLORS.map (fun c => sofar.map (fun cs => cs.push c)) |>.flatten
  else if n =1 then
    [COLORS].toArray
  else
    [].toArray

def minValidIsN (s : Pattern) (n : Nat) : Prop :=
  (∃ p : Pattern, p.size = n ∧ patternIsValid s p)
  ∧ (∀ p : Pattern, (0 < p.size ∧ p.size < n) → ¬ patternIsValid s p)


def part1Correct (lines : List Pattern) (n : Nat) : Prop :=
  ∃ ns : List Nat,
    ns.sum = n
    ∧ ∃ h: ns.length = lines.length,
      (∀ i ∈ (List.finRange lines.length), minValidIsN lines[i] ns[i])

def part2Correct (lines : List Pattern) (n : Nat) : Prop :=
  minValidIsN (lines.toArray.flatten) n

end Day4
