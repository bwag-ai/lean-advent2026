import Day1.Solution
import Day1.Spec
import Mathlib

import Std.Data.HashMap 
open Std

namespace Day1

-------- a version of the specs that is broken down and hopefully easier to reason about
def unique (a b c : Nat) : Prop :=
  a ≠ b
  ∧ a ≠ c
  ∧ b ≠ c

def is_product (a b c n : Nat) : Prop :=
  n = a * b * c

def count_compares (nums : List Nat) (d x : Nat) (cmp : Nat -> Nat -> Bool) : Prop :=
  cmp (nums.count d) (nums.count x)

def forall_count_compares (nums : List Nat) (a b c : Nat) (cmp : Nat -> Nat -> Bool) : Prop :=
  ∀ x ∉ [a, b, c], x ∈ nums ->
    count_compares nums a x cmp
    ∧ count_compares nums b x cmp
    ∧ count_compares nums c x cmp

def eitherPartSpec_again (nums : List Nat) (n : Nat) (cmp : Nat -> Nat -> Bool) : Prop :=
  ∃ a b c : ℕ,
    unique a b c
    ∧ is_product a b c n
    ∧ forall_count_compares nums a b c cmp

def part1Spec_again (nums : List Nat) (n : Nat) : Prop :=
  eitherPartSpec_again nums n (· ≥ ·)

def part2Spec_again (nums : List Nat) (n : Nat) : Prop :=
  eitherPartSpec_again nums n (· ≤ ·)


-------- a version of the implementation that is easier to reason about
def step (acc : HashMap Nat Nat) (n : Nat) : HashMap Nat Nat :=
  acc.insert n ((acc.getD n 0) + 1)

def build_counts (nums : List Nat) : HashMap Nat Nat :=
  nums.foldl step {}

def sort_pairs (pairs : List (Nat × Nat)) (cmp : Nat -> Nat -> Bool) : List (Nat × Nat) :=
  pairs.mergeSort (fun a b => cmp a.2 b.2)

def do_part_again (nums : List Nat) (cmp : Nat -> Nat -> Bool) : Nat :=
  let counts : HashMap Nat Nat := build_counts nums
  let counts_list : List (Nat × Nat) := counts.toList
  let sorted_pairs : List (Nat × Nat) := sort_pairs counts_list cmp
  if atleast3vals : (sorted_pairs.length < 3) then
    0
  else
    sorted_pairs[0].1 * sorted_pairs[1].1 * sorted_pairs[2].1

def part1_again (nums : List Nat) : Nat :=
  do_part_again nums (· ≥ ·)

def part2_again (nums : List Nat) : Nat :=
  do_part_again nums (· ≤ ·)

/-! ============================================================================
## SPOILERS BELOW: Claude's proofs (`either_part_correct`, `part1_correct_claude`,
## `part2_correct_claude`)

Written by Claude as a reference copy.

The main result is `either_part_correct`: for every `nums` and every `cmp` that is
transitive and total, `eitherPartSpec nums (either_part nums cmp) cmp`.
(Some condition on `cmp` is needed: with `cmp := fun _ _ => false` and four distinct
values, no answer meets the spec.) Parts 1 and 2 are corollaries with `≥` and `≤`.

Structure:
* Implementation: `either_part = do_part_again` by `rfl`, then facts about
  `build_counts` (it counts) and `sort_pairs` (it sorts).
* Spec: `eitherPartSpec ↔ eitherPartSpec_again` (regrouping `∧`s), then
  `eitherPartSpec_again_intro` builds it from `unique`, `is_product` and
  `forall_count_compares`.
* `either_part_correct_again` handles one case per branch of the `if` in
  `do_part_again`; `either_part_correct` translates back to the original spec.

It relies on the definitions at the top of this file and on `either_part`, `part1`,
`part2` in Solution.lean (`either_part = do_part_again` is proved by `rfl`);
changing those may break it. Helpers live in `Day1.Claude`.
============================================================================ -/

namespace Claude

/-! ### Switching to the `_again` versions -/

/-- Not `Iff.rfl`: `unique` groups the three `≠`s together, while `eitherPartSpec`
chains everything to the right, so the `∧`s have to be regrouped. -/
theorem eitherPartSpec_iff_again (nums : List Nat) (n : Nat) (cmp : Nat → Nat → Bool) :
    eitherPartSpec nums n cmp ↔ eitherPartSpec_again nums n cmp := by
  unfold eitherPartSpec eitherPartSpec_again unique is_product
    forall_count_compares count_compares
  simp only [and_assoc]

theorem either_part_eq_again (nums : List Nat) (cmp : Nat → Nat → Bool) :
    either_part nums cmp = do_part_again nums cmp := rfl

/-- The list `do_part_again` reads its answer from: (value, count), sorted by `cmp` on counts. -/
def ranked (nums : List Nat) (cmp : Nat → Nat → Bool) : List (Nat × Nat) :=
  sort_pairs (build_counts nums).toList cmp

theorem do_part_again_eq (nums : List Nat) (cmp : Nat → Nat → Bool) :
    do_part_again nums cmp =
      if h : (ranked nums cmp).length < 3 then 0
      else (ranked nums cmp)[0].1 * (ranked nums cmp)[1].1 * (ranked nums cmp)[2].1 := rfl

/-! ### Implementation pieces: `build_counts` counts -/

theorem foldl_step_getD (l : List Nat) (m : HashMap Nat Nat) (k : Nat) :
    (l.foldl step m).getD k 0 = m.getD k 0 + l.count k := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, step, HashMap.getD_insert, List.count_cons]
    by_cases hxk : x = k
    · subst hxk; simp; omega
    · simp [hxk]

theorem build_counts_getD (nums : List Nat) (k : Nat) :
    (build_counts nums).getD k 0 = nums.count k := by
  rw [build_counts, foldl_step_getD]
  simp [HashMap.getD_eq_getD_getElem?]

/-- Each entry `(k, v)` of the map's list has `v = count k`. -/
theorem eq_count_of_mem_toList {nums : List Nat} {k v : Nat}
    (h : (k, v) ∈ (build_counts nums).toList) : v = nums.count k := by
  rw [HashMap.mem_toList_iff_getElem?_eq_some] at h
  have hc := build_counts_getD nums k
  rw [HashMap.getD_eq_getD_getElem?, h] at hc
  simpa using hc

/-- Every value that occurs in `nums` is in the map's list, paired with its count. -/
theorem mem_toList_of_mem {nums : List Nat} {x : Nat} (hx : x ∈ nums) :
    (x, nums.count x) ∈ (build_counts nums).toList := by
  have hpos : 0 < nums.count x := List.count_pos_iff.mpr hx
  rw [HashMap.mem_toList_iff_getElem?_eq_some]
  have hc := build_counts_getD nums x
  rw [HashMap.getD_eq_getD_getElem?] at hc
  cases h : (build_counts nums)[x]? with
  | none => rw [h] at hc; simp at hc; omega
  | some v => rw [h] at hc; simp at hc; simp [hc]

/-! ### Implementation pieces: `sort_pairs` sorts (any input list) -/

theorem mem_sort_pairs {l : List (Nat × Nat)} {cmp : Nat → Nat → Bool} {p : Nat × Nat} :
    p ∈ sort_pairs l cmp ↔ p ∈ l := by
  simp [sort_pairs]

theorem sort_pairs_perm (l : List (Nat × Nat)) (cmp : Nat → Nat → Bool) :
    (sort_pairs l cmp).Perm l :=
  List.mergeSort_perm _ _

/-- If `cmp` is transitive and total, `sort_pairs` returns a list sorted by `cmp` on counts. -/
theorem sort_pairs_sorted (l : List (Nat × Nat)) (cmp : Nat → Nat → Bool)
    (trans : ∀ a b c, cmp a b → cmp b c → cmp a c) (total : ∀ a b, cmp a b ∨ cmp b a) :
    (sort_pairs l cmp).Pairwise (fun p q => cmp p.2 q.2) :=
  List.pairwise_mergeSort (le := fun p q => cmp p.2 q.2)
    (fun p q r => trans p.2 q.2 r.2)
    (fun p q => by rcases total p.2 q.2 with h | h <;> simp [h]) l

/-! ### Facts about `ranked` -/

theorem eq_count_of_mem_ranked {nums : List Nat} {cmp : Nat → Nat → Bool} {p : Nat × Nat}
    (hp : p ∈ ranked nums cmp) : p.2 = nums.count p.1 :=
  eq_count_of_mem_toList (mem_sort_pairs.mp hp)

theorem mem_ranked_of_mem {nums : List Nat} {cmp : Nat → Nat → Bool} {x : Nat}
    (hx : x ∈ nums) : (x, nums.count x) ∈ ranked nums cmp :=
  mem_sort_pairs.mpr (mem_toList_of_mem hx)

theorem ranked_keys_distinct (nums : List Nat) (cmp : Nat → Nat → Bool) :
    (ranked nums cmp).Pairwise (fun a b => a.1 ≠ b.1) := by
  refine ((sort_pairs_perm _ _).pairwise_iff ?_).mpr
    (HashMap.distinct_keys_toList.imp ?_)
  · intro a b hab; exact fun h => hab h.symm
  · intro a b hab; simpa using hab

/-! ### Spec pieces -/

/-- Assemble `eitherPartSpec_again` from its three pieces. -/
theorem eitherPartSpec_again_intro {nums : List Nat} {n a b c : Nat} {cmp : Nat → Nat → Bool}
    (hu : unique a b c) (hp : is_product a b c n)
    (hf : forall_count_compares nums a b c cmp) :
    eitherPartSpec_again nums n cmp :=
  ⟨a, b, c, hu, hp, hf⟩

/-- If every value that occurs is among `a, b, c`, `forall_count_compares` holds vacuously. -/
theorem forall_count_compares_of_cover {nums : List Nat} {a b c : Nat}
    {cmp : Nat → Nat → Bool} (hcover : ∀ x ∈ nums, x ∈ [a, b, c]) :
    forall_count_compares nums a b c cmp := by
  unfold forall_count_compares
  intro x hx hxn
  exact absurd (hcover x hxn) hx

/-- `count_compares` for an entry of a sorted `ranked` against a value at a later position. -/
theorem count_compares_of_later {nums : List Nat} {cmp : Nat → Nat → Bool}
    (hsorted : (ranked nums cmp).Pairwise (fun p q => cmp p.2 q.2))
    {i j : Nat} (hj : j < (ranked nums cmp).length) (hij : i < j) {x : Nat}
    (hx : (ranked nums cmp)[j] = (x, nums.count x)) :
    count_compares nums ((ranked nums cmp)[i]'(by omega)).1 x cmp := by
  have hi : i < (ranked nums cmp).length := by omega
  have hs := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
  have hc := eq_count_of_mem_ranked (List.getElem_mem hi)
  rw [hx, hc] at hs
  exact hs

/-! ### Case 1: fewer than 3 distinct values, answer 0 (works for any `cmp`) -/

theorem spec_zero_of_short (nums : List Nat) (cmp : Nat → Nat → Bool)
    (hlt : (ranked nums cmp).length < 3) :
    eitherPartSpec_again nums 0 cmp := by
  have hkeys := ranked_keys_distinct nums cmp
  have hcover : ∀ x ∈ nums, ∃ p ∈ ranked nums cmp, p.1 = x :=
    fun x hx => ⟨_, mem_ranked_of_mem hx, rfl⟩
  generalize ranked nums cmp = ps at hlt hkeys hcover
  match ps, hlt, hkeys, hcover with
  | [], _, _, hcover =>
    -- nothing occurs: pick 0, 1, 2
    refine eitherPartSpec_again_intro (a := 0) (b := 1) (c := 2)
      (by unfold unique; decide) (by unfold is_product; rfl)
      (forall_count_compares_of_cover fun x hx => ?_)
    obtain ⟨p, hp, _⟩ := hcover x hx; simp at hp
  | [p], _, _, hcover =>
    -- one value occurs: pick it, plus fillers that include 0
    have cov : ∀ x ∈ nums, x = p.1 := by
      intro x hx; obtain ⟨q, hq, rfl⟩ := hcover x hx; simp at hq; rw [hq]
    by_cases h0 : p.1 = 0
    · refine eitherPartSpec_again_intro (a := 0) (b := 1) (c := 2)
        (by unfold unique; decide) (by unfold is_product; rfl)
        (forall_count_compares_of_cover fun x hx => ?_)
      simp [cov x hx, h0]
    · refine eitherPartSpec_again_intro (a := p.1) (b := 0) (c := p.1 + 1)
        (by unfold unique; omega) (by unfold is_product; simp)
        (forall_count_compares_of_cover fun x hx => ?_)
      simp [cov x hx]
  | [p, q], _, hkeys, hcover =>
    -- two values occur: pick both, plus a filler (0 unless one of them is already 0)
    have hpq : p.1 ≠ q.1 := by simpa using hkeys
    have cov : ∀ x ∈ nums, x = p.1 ∨ x = q.1 := by
      intro x hx; obtain ⟨r, hr, rfl⟩ := hcover x hx
      simp at hr; rcases hr with rfl | rfl <;> simp
    by_cases h0 : p.1 = 0 ∨ q.1 = 0
    · refine eitherPartSpec_again_intro (a := p.1) (b := q.1) (c := p.1 + q.1 + 1)
        (by unfold unique; omega) (by unfold is_product; rcases h0 with h | h <;> simp [h])
        (forall_count_compares_of_cover fun x hx => ?_)
      rcases cov x hx with h | h <;> simp [h]
    · refine eitherPartSpec_again_intro (a := p.1) (b := q.1) (c := 0)
        (by unfold unique; omega) (by unfold is_product; simp)
        (forall_count_compares_of_cover fun x hx => ?_)
      rcases cov x hx with h | h <;> simp [h]
  | _ :: _ :: _ :: _, hlt, _, _ => simp at hlt; omega

/-! ### Case 2: at least 3 distinct values, answer is the product of the first three -/

theorem unique_top3 (nums : List Nat) (cmp : Nat → Nat → Bool)
    (h : 3 ≤ (ranked nums cmp).length) :
    unique (ranked nums cmp)[0].1 (ranked nums cmp)[1].1 (ranked nums cmp)[2].1 := by
  have hkeys := List.pairwise_iff_getElem.mp (ranked_keys_distinct nums cmp)
  exact ⟨hkeys 0 1 (by omega) (by omega) (by omega),
    hkeys 0 2 (by omega) (by omega) (by omega),
    hkeys 1 2 (by omega) (by omega) (by omega)⟩

theorem forall_count_compares_top3 (nums : List Nat) (cmp : Nat → Nat → Bool)
    (hsorted : (ranked nums cmp).Pairwise (fun p q => cmp p.2 q.2))
    (h : 3 ≤ (ranked nums cmp).length) :
    forall_count_compares nums (ranked nums cmp)[0].1 (ranked nums cmp)[1].1
      (ranked nums cmp)[2].1 cmp := by
  unfold forall_count_compares
  intro x hx hxn
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨hxa, hxb, hxc⟩ := hx
  -- x occurs, so it sits at some position j of `ranked`; it isn't in the first three, so j ≥ 3
  obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp (mem_ranked_of_mem (cmp := cmp) hxn)
  have hj3 : 3 ≤ j := by
    by_contra hlt
    have hkey : (ranked nums cmp)[j].1 = x := by rw [hjx]
    interval_cases j
    · exact hxa hkey.symm
    · exact hxb hkey.symm
    · exact hxc hkey.symm
  exact ⟨count_compares_of_later hsorted hj (by omega) hjx,
    count_compares_of_later hsorted hj (by omega) hjx,
    count_compares_of_later hsorted hj (by omega) hjx⟩

end Claude

/-! ### Main theorems -/

open Claude in
/-- The `_again` implementation meets the `_again` spec for any transitive, total comparison. -/
theorem either_part_correct_again (nums : List Nat) (cmp : Nat → Nat → Bool)
    (trans : ∀ a b c, cmp a b → cmp b c → cmp a c) (total : ∀ a b, cmp a b ∨ cmp b a) :
    eitherPartSpec_again nums (do_part_again nums cmp) cmp := by
  rw [do_part_again_eq]
  split
  · next hlt => exact spec_zero_of_short nums cmp hlt
  · next hge =>
    have h3 : 3 ≤ (ranked nums cmp).length := by omega
    exact eitherPartSpec_again_intro (unique_top3 nums cmp h3) rfl
      (forall_count_compares_top3 nums cmp (sort_pairs_sorted _ cmp trans total) h3)

open Claude in
/-- `either_part` meets `eitherPartSpec` for any transitive, total comparison. -/
theorem either_part_correct (nums : List Nat) (cmp : Nat → Nat → Bool)
    (trans : ∀ a b c, cmp a b → cmp b c → cmp a c) (total : ∀ a b, cmp a b ∨ cmp b a) :
    eitherPartSpec nums (either_part nums cmp) cmp := by
  rw [eitherPartSpec_iff_again, either_part_eq_again]
  exact either_part_correct_again nums cmp trans total

theorem part1_correct_claude (nums : List Nat) : part1Spec nums (part1 nums) :=
  either_part_correct nums (· ≥ ·)
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [decide_eq_true_eq]; omega)

theorem part2_correct_claude (nums : List Nat) : part2Spec nums (part2 nums) :=
  either_part_correct nums (· ≤ ·)
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [decide_eq_true_eq]; omega)

end Day1
