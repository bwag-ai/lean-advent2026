import Day8.Solution
import Day8.Spec
import Mathlib

/-!
# Day 8 correctness proofs

**Claude-generated proofs.** Everything in this file was written by Claude
(Anthropic), following the proof plan agreed with the user. The spec
(`Day8/Spec.lean`) and solution (`Day8/Solution.lean`) are the user's; the
statements of `seqExists` and `partBothCorrect` are the user's too (with the
unneeded `length ≥ 1` hypothesis dropped, as agreed).

Main results:
* `seqExists : 2 ≤ seed.length → ∃ seq, isCorrectSeq seed seq`
* `isCorrectSeq_unique : 2 ≤ seed.length → isCorrectSeq seed f → f = refSeq seed`
  (so the `∃ seq` in `partBothSpec` cannot be satisfied by a "wrong" sequence)
* `partBothCorrect : 2 ≤ seed.length → 1 ≤ start →
    partBothSpec seed start length (partBoth seed start length)`

Outline:
1. Triangular numbers `tri n = n(n+1)/2`, defined recursively so that `omega`
   can work with them (it cannot handle `n * (n + 1)`).
2. Runs: position `L + q` (`q ≥ 0`) lies in run `runIdx q`, the least `n` with
   `q < tri n`. Run `n` covers offsets `tri (n-1) ≤ q < tri n`.
3. A reference sequence `refSeq`, defined directly from the rule, which
   satisfies `isCorrectSeq` (existence) and is the only one that does (uniqueness).
4. Facts about the solution: `indsUpTo` lists the run ends `L - 1 + tri j`;
   `binarySearch` finds the run containing a position; `nums` is long enough.
5. `charAtOneBased` agrees with `refSeq`, by strong induction on the position.
6. `partBoth` is the string of `charAtOneBased` values; put it all together.
-/

namespace Day8

/-! ## 1. Triangular numbers (Claude-generated) -/

-- [Claude] `tri n = 0 + 1 + ⋯ + n`. Recursive rather than `n * (n + 1) / 2`,
-- so proofs can use `tri_succ` and stay within linear arithmetic.
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

-- [Claude]
lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := rfl

-- [Claude]
lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri_succ, mul_add, ih]; ring

-- [Claude] connects the spec's `n*(n+1)/2` with `tri`
lemma tri_eq (n : ℕ) : n * (n + 1) / 2 = tri n := by
  rw [← two_mul_tri]; omega

-- [Claude]
lemma le_tri (n : ℕ) : n ≤ tri n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri_succ]; omega

-- [Claude]
lemma tri_pred {n : ℕ} (h : 1 ≤ n) : tri n = tri (n - 1) + n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [tri_succ]

-- [Claude]
lemma tri_mono {m n : ℕ} (h : m ≤ n) : tri m ≤ tri n := by
  induction h with
  | refl => rfl
  | step _ ih => rw [tri_succ]; omega

-- [Claude]
lemma tri_strictMono {m n : ℕ} (h : m < n) : tri m < tri n := by
  have := tri_mono (show m + 1 ≤ n by omega)
  rw [tri_succ] at this; omega

-- [Claude] the inequality behind "the copied position comes earlier"
-- (it is where the hypothesis `2 ≤ seed.length` gets used)
lemma three_mul_le_tri (n : ℕ) : 3 * n ≤ tri n + 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tri_succ]
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h
    · decide
    · decide
    · omega

-- [Claude] membership in the spec's ranges unfolds to two inequalities
lemma mem_rcc_iff {i a b : ℕ} : i ∈ (a...=b) ↔ a ≤ i ∧ i ≤ b := Iff.rfl

-- [Claude]
lemma mem_rco_iff {i a b : ℕ} : i ∈ (a...b) ↔ a ≤ i ∧ i < b := Iff.rfl

/-! ## 2. Runs (Claude-generated)

Run `n ≥ 1` occupies positions `L + tri (n-1)` to `L + tri n - 1`; in the
spec's terms these are `L + tri n - i` for `i = n, …, 1`. -/

-- [Claude]
lemma exists_tri_gt (q : ℕ) : ∃ n, q < tri n :=
  ⟨q + 1, by have := le_tri (q + 1); omega⟩

-- [Claude] the run containing offset `q` past the seed: the least `n` with `q < tri n`
def runIdx (q : ℕ) : ℕ := Nat.find (exists_tri_gt q)

-- [Claude]
lemma runIdx_spec (q : ℕ) :
    1 ≤ runIdx q ∧ tri (runIdx q - 1) ≤ q ∧ q < tri (runIdx q) := by
  have hspec : q < tri (runIdx q) := Nat.find_spec (exists_tri_gt q)
  have hpos : 1 ≤ runIdx q := by
    by_contra h
    rw [show runIdx q = 0 by omega] at hspec
    simp [tri] at hspec
  refine ⟨hpos, ?_, hspec⟩
  have := Nat.find_min (exists_tri_gt q) (m := runIdx q - 1) (by unfold runIdx at hpos ⊢; omega)
  omega

-- [Claude] runs don't overlap: an offset in run `N`'s range has `runIdx = N`
lemma runIdx_eq {q N : ℕ} (h1 : tri (N - 1) ≤ q) (h2 : q < tri N) : runIdx q = N := by
  obtain ⟨hp, hlo, hhi⟩ := runIdx_spec q
  rcases lt_trichotomy (runIdx q) N with h | h | h
  · have := tri_mono (show runIdx q ≤ N - 1 by omega); omega
  · exact h
  · have := tri_mono (show N ≤ runIdx q - 1 by omega); omega

/-! ## 3. The reference sequence: existence and uniqueness (Claude-generated) -/

-- [Claude] the sequence, written straight from the rule: seed characters first;
-- position `p = L + tri n - i` in run `n` copies position `n + i - 2`.
-- The `if` guard is only there to make termination obvious; with
-- `2 ≤ seed.length` it always holds (see `refSeq_run`). Like the solution's
-- `charAtOneBased`, the unreachable fallback is `'0'`.
def refSeq (seed : String) (p : ℕ) : Char :=
  if h : p < seed.length then
    seed.toList[p]'(by rw [String.length_toList]; exact h)
  else
    let n := runIdx (p - seed.length)
    let i := seed.length + tri n - p
    if n + i - 2 < p then refSeq seed (n + i - 2) else '0'
termination_by p

-- [Claude]
lemma refSeq_seed (seed : String) {p : ℕ} (h : p < seed.length) :
    refSeq seed p = seed.toList[p]'(by rw [String.length_toList]; exact h) := by
  rw [refSeq]; simp only [h, ↓reduceDIte]

-- [Claude] the spec's rule holds for `refSeq` (exactly as `isCorrectSeq` states it,
-- up to `tri`)
lemma refSeq_run (seed : String) (hL : 2 ≤ seed.length) {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    refSeq seed (seed.length + tri n - i) = refSeq seed (n + i - 2) := by
  have h3 := three_mul_le_tri n
  have hle := le_tri n
  have hpred := tri_pred (show 1 ≤ n by omega)
  have hrun : runIdx (seed.length + tri n - i - seed.length) = n :=
    runIdx_eq (by omega) (by omega)
  rw [refSeq]
  simp only [show ¬ seed.length + tri n - i < seed.length by omega, ↓reduceDIte, hrun,
    show seed.length + tri n - (seed.length + tri n - i) = i by omega,
    show n + i - 2 < seed.length + tri n - i by omega, ↓reduceIte]

-- [Claude] existence: `refSeq` satisfies the spec
theorem refSeq_correct (seed : String) (hL : 2 ≤ seed.length) :
    isCorrectSeq seed (refSeq seed) := by
  refine ⟨fun i h => refSeq_seed seed h, fun n hn i hi => ?_⟩
  have hi' := mem_rcc_iff.1 hi
  rw [tri_eq, refSeq_run seed hL hi'.1 hi'.2]

-- [Claude] uniqueness: any sequence satisfying the spec is `refSeq`.
-- Strong induction on the position: a position past the seed is
-- `L + tri n - i` for its run `n`, and copies the earlier position `n + i - 2`.
theorem isCorrectSeq_unique (seed : String) (hL : 2 ≤ seed.length)
    (f : ℕ → Char) (hf : isCorrectSeq seed f) : f = refSeq seed := by
  funext p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  by_cases hp : p < seed.length
  · rw [hf.1 p hp, refSeq_seed seed hp]; rfl
  · obtain ⟨h1, hlo, hhi⟩ := runIdx_spec (p - seed.length)
    have hpred := tri_pred h1
    have h3 := three_mul_le_tri (runIdx (p - seed.length))
    have key := hf.2 (runIdx (p - seed.length)) h1 (seed.length + tri (runIdx (p - seed.length)) - p)
      (mem_rcc_iff.2 ⟨by omega, by omega⟩)
    rw [tri_eq, show seed.length + tri (runIdx (p - seed.length))
        - (seed.length + tri (runIdx (p - seed.length)) - p) = p by omega] at key
    rw [← key, ih _ (by omega), ← refSeq_run seed hL (by omega) (by omega),
      show seed.length + tri (runIdx (p - seed.length))
        - (seed.length + tri (runIdx (p - seed.length)) - p) = p by omega]

-- [Claude] proof of the user's lemma: `refSeq` is the witness
lemma seqExists :
  ∀ seed : String, seed.length ≥ 2 ->
  ∃ seq : ℕ -> Char,
  isCorrectSeq seed seq := by
  intro seed hL
  exact ⟨refSeq seed, refSeq_correct seed hL⟩

/-! ## 4. Facts about the solution's helpers (Claude-generated) -/

-- [Claude]
lemma getElem!_push_lt (a : Array ℕ) (v : ℕ) {j : ℕ} (h : j < a.size) :
    (a.push v)[j]! = a[j]! := by
  rw [getElem!_pos (a.push v) j (by simp; omega), getElem!_pos a j h, Array.getElem_push_lt]

-- [Claude] loop invariant for the `foldl` in `indsUpTo`: if `acc` holds
-- `L - 1 + tri j` at every index `j < s`, then after pushing `s, s+1, …` it
-- still has that form, now `s + c` long.
lemma indsFold (L c : ℕ) : ∀ (s : ℕ) (acc : Array ℕ), 1 ≤ s → acc.size = s →
    (∀ j < s, acc[j]! = L - 1 + tri j) →
    ((List.range' s c).foldl (fun acc x => acc.push (acc[acc.size - 1]! + x)) acc).size = s + c ∧
    ∀ j < s + c,
      ((List.range' s c).foldl (fun acc x => acc.push (acc[acc.size - 1]! + x)) acc)[j]!
        = L - 1 + tri j := by
  induction c with
  | zero => intro s acc _ hsz hval; exact ⟨by simpa using hsz, by simpa using hval⟩
  | succ c ih =>
    intro s acc hs hsz hval
    subst hsz
    rw [List.range'_succ, List.foldl_cons]
    have hlast : acc[acc.size - 1]! + acc.size = L - 1 + tri acc.size := by
      rw [hval (acc.size - 1) (by omega), tri_pred hs]; omega
    have := ih (acc.size + 1) (acc.push (acc[acc.size - 1]! + acc.size)) (by omega) (by simp) (by
      intro j hj
      rcases (show j < acc.size ∨ j = acc.size by omega) with h | h
      · rw [getElem!_push_lt _ _ h, hval j h]
      · rw [h, ← hlast]; simp)
    rw [show acc.size + (c + 1) = acc.size + 1 + c by omega]
    exact this

-- [Claude] `indsUpTo` is what its comment says: entry `j` is `L - 1 + tri j`,
-- the last position of run `j` (run 0 = the seed)
lemma indsUpTo_spec (L m : ℕ) :
    (indsUpTo L m).size = (2 * m).sqrt + 2 ∧
    ∀ j < (2 * m).sqrt + 2, (indsUpTo L m)[j]! = L - 1 + tri j := by
  have := indsFold L ((2 * m).sqrt + 1) 1 #[L - 1] le_rfl rfl (by
    intro j hj; rw [show j = 0 by omega]; rfl)
  rw [show 1 + ((2 * m).sqrt + 1) = (2 * m).sqrt + 2 by omega] at this
  exact this

-- [Claude] `indsUpTo L m` is long enough: its last entry is past `m`
lemma le_tri_sqrt (m : ℕ) : m < tri ((2 * m).sqrt + 1) := by
  have h1 := Nat.lt_succ_sqrt' (2 * m)
  have h2 := two_mul_tri ((2 * m).sqrt + 1)
  set k := (2 * m).sqrt
  have : (k + 1) ^ 2 ≤ (k + 1) * (k + 1 + 1) := by nlinarith
  rw [Nat.succ_eq_add_one] at h1
  omega

-- [Claude] binary search correctness, for a strictly increasing array.
-- Invariant: everything before `a` is `< x`, everything from `b` on is `≥ x`.
-- Result: the first index whose entry is `≥ x` (or `A.size` if there is none).
-- Induction is on the width `n = b - a` of the search window.
theorem binarySearchHelper_spec (A : Array ℕ) (x : ℕ)
    (hmono : ∀ i j, i < j → j < A.size → A[i]! < A[j]!) :
    ∀ n a b, b - a = n → a ≤ b → b ≤ A.size → (∀ j < a, A[j]! < x) →
      (∀ j, b ≤ j → j < A.size → x ≤ A[j]!) →
      binarySearchHelper A x a b ≤ A.size ∧
      (∀ j < binarySearchHelper A x a b, A[j]! < x) ∧
      (binarySearchHelper A x a b < A.size → x ≤ A[binarySearchHelper A x a b]!) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn hab hb hlo hhi
  rw [binarySearchHelper]
  by_cases hge : a ≥ b
  · -- empty window: `a` is the answer
    simp only [hge, ↓reduceIte]
    exact ⟨by omega, hlo, fun h => hhi a (by omega) h⟩
  · simp only [hge, ↓reduceIte]
    generalize hm : a + (b - a) / 2 = m
    have hmb : m < b := by omega
    have ham : a ≤ m := by omega
    split_ifs with h1 h2
    · -- found `x` at `m`; everything before is smaller by monotonicity
      refine ⟨by omega, fun j hj => ?_, fun _ => h1.le⟩
      have := hmono j m hj (by omega); omega
    · -- `x < A[m]`: search `[a, m)`
      apply ih (m - a) (by omega) a m rfl ham (by omega) hlo
      intro j hj hjs
      rcases (show j = m ∨ m < j by omega) with h | h
      · subst h; omega
      · have := hmono _ j h hjs; omega
    · -- `A[m] < x`: search `[m+1, b)`
      apply ih (b - (m + 1)) (by omega) (m + 1) b rfl (by omega) hb _ hhi
      intro j hj
      rcases (show j = m ∨ j < m by omega) with h | h
      · subst h; omega
      · have := hmono j _ h (by omega); omega

/-! ## 5. The key link: `charAtOneBased` computes `refSeq` (Claude-generated) -/

-- [Claude] for any `nums` of the `indsUpTo` shape that covers position `x - 1`,
-- `charAtOneBased` returns `refSeq` at that (0-based) position.
-- Strong induction on `x`: binary search finds the run `N` of `x - 1`, so
-- `k = nums[N] - (x-1) = i - 1` and the recursive call at `N + k` (1-based)
-- is exactly `refSeq`'s recursive call at `N + i - 2` (0-based). Both use the
-- same guard, so the `'0'` branches match too.
theorem charAt_eq_refSeq (seed : String) (hL : 1 ≤ seed.length) (nums : Array ℕ) (K : ℕ)
    (hsize : nums.size = K + 1) (hval : ∀ j < K + 1, nums[j]! = seed.length - 1 + tri j) :
    ∀ x, 1 ≤ x → x - 1 ≤ seed.length - 1 + tri K →
      charAtOneBased seed nums x = refSeq seed (x - 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx hcov
  have hmono : ∀ i j, i < j → j < nums.size → nums[i]! < nums[j]! := by
    intro i j hij hj
    rw [hval i (by omega), hval j (by omega)]
    have := tri_strictMono hij; omega
  have hbs := binarySearchHelper_spec nums (x - 1) hmono _ 0 nums.size rfl (by omega) le_rfl
    (fun j hj => absurd hj (by omega)) (fun j hj hjs => by omega)
  rw [charAtOneBased]
  simp only [binarySearch]
  obtain ⟨N, hN⟩ : ∃ N, binarySearchHelper nums (x - 1) 0 nums.size = N := ⟨_, rfl⟩
  rw [hN] at hbs
  simp only [hN]
  obtain ⟨_, hbelow, hat⟩ := hbs
  -- the search succeeds, because the last entry of `nums` covers `x - 1`
  have hNlt : N < nums.size := by
    by_contra h
    have := hbelow K (by omega)
    rw [hval K (by omega)] at this; omega
  have hNat := hat hNlt
  rw [hval N (by omega)] at hNat
  by_cases hN0 : N = 0
  · -- run 0: a seed character
    have hlt : x - 1 < seed.length := by
      rw [hN0] at hNat; simp only [tri] at hNat; omega
    simp only [hN0, ↓reduceIte]
    rw [refSeq_seed seed hlt, List.getElem!_toArray,
      getElem!_pos seed.toList (x - 1) (by rw [String.length_toList]; exact hlt)]
  · -- run `N ≥ 1`: `x - 1` lies strictly after the end of run `N - 1`
    have hprev := hbelow (N - 1) (by omega)
    rw [hval (N - 1) (by omega)] at hprev
    have hpred := tri_pred (show 1 ≤ N by omega)
    have hrun : runIdx (x - 1 - seed.length) = N := runIdx_eq (by omega) (by omega)
    simp only [hN0, ↓reduceIte]
    rw [hval N (by omega), refSeq]
    simp only [show ¬ (x - 1 < seed.length) by omega, ↓reduceDIte, hrun]
    by_cases hg : N + (seed.length - 1 + tri N - (x - 1)) < x
    · simp only [hg, ↓reduceDIte,
        show N + (seed.length + tri N - (x - 1)) - 2 < x - 1 by omega, ↓reduceIte]
      rw [ih _ hg (by omega) (by omega)]
      congr 1; omega
    · simp only [hg, ↓reduceDIte,
        show ¬ (N + (seed.length + tri N - (x - 1)) - 2 < x - 1) by omega, ↓reduceIte]

/-! ## 6. Main theorem (Claude-generated proof) -/

-- [Claude] the `foldl` in `partBoth` just appends one character per element
lemma foldl_push_toList (f : ℕ → Char) : ∀ (l : List ℕ) (s : String),
    (l.foldl (fun acc x => acc.push (f x)) s).toList = s.toList ++ l.map f := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons a l ih => intro s; rw [List.foldl_cons, ih, String.toList_push]; simp

-- [Claude] proof of the user's theorem. The witness sequence is `refSeq`;
-- the output is `charAtOneBased` at `start, …, start + length - 1`, which by
-- `charAt_eq_refSeq` is `refSeq` at `start - 1 + i`.
theorem partBothCorrect :
  ∀ seed : String, seed.length ≥ 2 ->
  ∀ start : Nat, start ≥ 1 ->
  ∀ length : Nat,
  partBothSpec seed start length (partBoth seed start length) := by
  intro seed hL start hs length
  obtain ⟨hsize, hval⟩ := indsUpTo_spec seed.length (start + length + 1)
  have hcov := le_tri_sqrt (start + length + 1)
  have hout : (partBoth seed start length).toList =
      (List.range' start length).map
        (charAtOneBased seed (indsUpTo seed.length (start + length + 1))) := by
    simp only [partBoth]; rw [foldl_push_toList]; simp
  refine ⟨hL, ?_, refSeq seed, refSeq_correct seed hL, ?_⟩
  · -- output length
    rw [← String.length_toList, hout]; simp
  · -- each output character
    intro i hi
    have hi' : i < length := by
      have := (mem_rco_iff.1 hi).2
      rw [← String.length_toList, hout] at this; simpa using this
    rw [List.getElem_of_eq hout]
    simp only [List.getElem_map, List.getElem_range', one_mul]
    rw [charAt_eq_refSeq seed (by omega) _ ((2 * (start + length + 1)).sqrt + 1) (by omega)
      (fun j hj => hval j (by omega)) (start + i) (by omega) (by omega)]
    congr 1; omega

end Day8
