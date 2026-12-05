import Day5.Solution
import Day5.Spec
import Mathlib

/-!
# Day 5 correctness proofs

**Claude-generated proofs.** Everything in this file was written by Claude
(Anthropic), following the lemma plan agreed with the user. The spec
(`Day5/Spec.lean`) and solution (`Day5/Solution.lean`) are the user's.

Main results:
* `Part1IsValid : part1Spec input (part1 input)`
* `Part2IsValid : part2Spec input (part2 input)`
-/

open Std

namespace Day5

/-! ## A. Spec bridge (Claude-generated)

Restate the spec's reachability in terms of `List.foldl`, and the spec's
three-part set conditions as a single `↔`. -/

-- [Claude] states reachable from 0 with at most `k` legal presses
def ReachIn (step : State → Button → State) (input : List Button) (k : Nat) (s : State) : Prop :=
  ∃ seq : List Button, (∀ b ∈ seq, b ∈ input) ∧ seq.length ≤ k ∧ seq.foldl step 0 = s

-- [Claude] states reachable from 0 with any number of legal presses
def ReachAny (step : State → Button → State) (input : List Button) (s : State) : Prop :=
  ∃ seq : List Button, (∀ b ∈ seq, b ∈ input) ∧ seq.foldl step 0 = s

-- [Claude]
theorem reachesFrom_iff (f : State → Button → State) (start final : State) (seq : List Button) :
    ReachesFrom start f final seq ↔ seq.foldl f start = final := by
  induction seq generalizing start with
  | nil => simp [ReachesFrom]
  | cons b rest ih => simp [ReachesFrom, ih]

-- [Claude]
theorem legallyReaches_iff (f : State → Button → State) (input : List Button) (s : State)
    (seq : List Button) :
    LegallyReaches f input s seq ↔ (∀ b ∈ seq, b ∈ input) ∧ seq.foldl f 0 = s := by
  simp [LegallyReaches, isLegalSeq, Reaches, reachesFrom_iff]

-- [Claude]
theorem is3ReachableSet_iff (input : List Button) (L : List State) :
    is3ReachableSet input L ↔ ∀ s, s ∈ L ↔ ReachIn Press input 3 s := by
  simp only [is3ReachableSet, LegallyReachesWithin, legallyReaches_iff, ReachIn]
  constructor
  · rintro ⟨-, h1, h2⟩ s
    constructor
    · intro hs
      obtain ⟨seq, ⟨hl, hf⟩, hlen⟩ := h1 s hs
      exact ⟨seq, hl, hlen, hf⟩
    · rintro ⟨seq, hl, hlen, hf⟩
      exact h2 seq s ⟨⟨hl, hf⟩, hlen⟩
  · intro h
    refine ⟨(h 0).2 ⟨[], by simp, by simp, rfl⟩, fun s hs => ?_, fun seq s hs => ?_⟩
    · obtain ⟨seq, hl, hlen, hf⟩ := (h s).1 hs
      exact ⟨seq, ⟨hl, hf⟩, hlen⟩
    · obtain ⟨⟨hl, hf⟩, hlen⟩ := hs
      exact (h s).2 ⟨seq, hl, hlen, hf⟩

-- [Claude]
theorem isFullReachableSet_iff (input : List Button) (L : List State) :
    isFullReachableSet input L ↔ ∀ s, s ∈ L ↔ ReachAny LimitPress input s := by
  simp only [isFullReachableSet, legallyReaches_iff, ReachAny]
  constructor
  · rintro ⟨-, h1, h2⟩ s
    constructor
    · intro hs
      obtain ⟨seq, hl, hf⟩ := h1 s hs
      exact ⟨seq, hl, hf⟩
    · rintro ⟨seq, hl, hf⟩
      exact h2 seq s ⟨hl, hf⟩
  · intro h
    refine ⟨(h 0).2 ⟨[], by simp, rfl⟩, fun s hs => (h s).1 hs, fun seq s hs => (h s).2 ⟨seq, hs⟩⟩

-- [Claude]
theorem partSpec_of_list (spec : List Button → List State → Prop) (input : List Button)
    (L : List State) (hspec : spec input L) (hnd : L.Nodup) : partSpec spec input L.sum :=
  ⟨L, hspec, hnd, rfl⟩

/-! ## B. Part 1 (Claude-generated) -/

-- [Claude] copied from Day 4's proofs (also Claude-generated)
theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      have := List.length_filter_le (fun b => !b == a) as
      simp at h; omega

-- [Claude]
theorem mem_nextStates (bs : List Button) (ss : List State) (t : State) :
    t ∈ nextStates bs ss ↔ ∃ s ∈ ss, ∃ b ∈ bs, Press s b = t := by
  simp [nextStates, List.mem_eraseDups]

-- [Claude]
theorem mem_addNextStates (bs : List Button) (ss : List State) (t : State) :
    t ∈ addNextStates bs ss ↔ t ∈ ss ∨ ∃ s ∈ ss, ∃ b ∈ bs, Press s b = t := by
  simp only [addNextStates, List.mem_eraseDups, List.mem_append, mem_nextStates]

-- [Claude]
theorem mem_statesAfterPresses (bs : List Button) (k : Nat) (s : State) :
    s ∈ statesAfterPresses bs k ↔ ReachIn Press bs k s := by
  induction k generalizing s with
  | zero =>
    simp only [statesAfterPresses, List.mem_singleton, ReachIn, Nat.le_zero,
      List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[], by simp, rfl, rfl⟩
    · rintro ⟨seq, -, rfl, rfl⟩; rfl
  | succ k ih =>
    simp only [statesAfterPresses, mem_addNextStates, ih]
    constructor
    · rintro (⟨seq, hl, hlen, hf⟩ | ⟨t, ⟨seq, hl, hlen, rfl⟩, b, hb, rfl⟩)
      · exact ⟨seq, hl, by omega, hf⟩
      · refine ⟨seq ++ [b], ?_, by simp; omega, by simp⟩
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hl x hx
        · exact hb
    · rintro ⟨seq, hl, hlen, hf⟩
      rcases seq.eq_nil_or_concat with rfl | ⟨l, b, rfl⟩
      · exact Or.inl ⟨[], by simp, by simp, hf⟩
      · right
        refine ⟨l.foldl Press 0, ⟨l, fun x hx => hl x (by simp [hx]), ?_, rfl⟩, b,
          hl b (by simp), by simpa using hf⟩
        simp at hlen; omega

-- [Claude]
theorem nodup_statesAfterPresses (bs : List Button) (k : Nat) :
    (statesAfterPresses bs k).Nodup := by
  cases k with
  | zero => simp [statesAfterPresses]
  | succ k => exact nodup_eraseDups _

-- [Claude] main theorem, part 1
theorem Part1IsValid (input : List Button) : part1Spec input (part1 input) :=
  partSpec_of_list _ _ _
    ((is3ReachableSet_iff _ _).2 (fun s => mem_statesAfterPresses input 3 s))
    (nodup_statesAfterPresses input 3)

/-! ## C. Part 2 (Claude-generated) -/

/-! ### C1. `LimitPress` stays below `MAXSTATE` -/

-- [Claude]
theorem zero_lt_MAXSTATE : 0 < MAXSTATE := by decide

-- [Claude]
theorem limitPress_lt {s : State} (b : Button) (hs : s < MAXSTATE) : LimitPress s b < MAXSTATE := by
  simp only [LimitPress]; split <;> assumption

-- [Claude]
theorem limitPress_of_lt {s : State} {b : Button} (h : Press s b < MAXSTATE) :
    LimitPress s b = Press s b := by
  simp [LimitPress, h]

-- [Claude]
theorem limitPress_of_not_lt {s : State} {b : Button} (h : ¬ Press s b < MAXSTATE) :
    LimitPress s b = s := by
  simp [LimitPress, h]

-- [Claude]
theorem lt_of_reachAny {input : List Button} {s : State} (h : ReachAny LimitPress input s) :
    s < MAXSTATE := by
  have key : ∀ (seq : List Button) (start : State), start < MAXSTATE →
      seq.foldl LimitPress start < MAXSTATE := by
    intro seq
    induction seq with
    | nil => intro start h; simpa using h
    | cons b rest ih => intro start h; exact ih _ (limitPress_lt b h)
  obtain ⟨seq, -, rfl⟩ := h
  exact key seq 0 zero_lt_MAXSTATE

/-! ### C2. Reachability facts -/

-- [Claude] a set containing 0 and closed under legal presses contains every reachable state
theorem reachAny_of_closed (f : State → Button → State) (input : List Button) (V : State → Prop)
    (h0 : V 0) (hc : ∀ s b, V s → b ∈ input → V (f s b)) :
    ∀ s, ReachAny f input s → V s := by
  have key : ∀ (seq : List Button) (start : State), V start → (∀ b ∈ seq, b ∈ input) →
      V (seq.foldl f start) := by
    intro seq
    induction seq with
    | nil => intro start h _; simpa using h
    | cons b rest ih =>
      intro start h hl
      exact ih _ (hc _ _ h (hl b (by simp))) (fun x hx => hl x (by simp [hx]))
  rintro s ⟨seq, hl, rfl⟩
  exact key seq 0 h0 hl

-- [Claude] one more legal press keeps a state reachable
theorem reachAny_step {f : State → Button → State} {input : List Button} {s : State} {b : Button}
    (h : ReachAny f input s) (hb : b ∈ input) : ReachAny f input (f s b) := by
  obtain ⟨seq, hl, rfl⟩ := h
  refine ⟨seq ++ [b], fun x hx => ?_, by simp⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hl x hx
  · exact hb

-- [Claude]
theorem reachAny_zero (f : State → Button → State) (input : List Button) : ReachAny f input 0 :=
  ⟨[], by simp, rfl⟩

/-! ### C3. `HashSet` helpers -/

-- [Claude]
theorem mem_setDifferenceFromList (hs : HashSet State) (xs : List State) (x : State) :
    x ∈ setDifferenceFromList hs xs ↔ x ∈ hs ∧ x ∉ xs := by
  unfold setDifferenceFromList
  induction xs generalizing hs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, HashSet.mem_erase, List.mem_cons, beq_eq_false_iff_ne]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]

-- [Claude]
theorem mem_setIntersectToList (hs : HashSet State) (xs : List State) (x : State) :
    x ∈ setIntersectToList hs xs ↔ x ∈ hs ∧ x ∈ xs := by
  have key : ∀ acc : List State,
      x ∈ xs.foldl (fun acc y => if y ∈ hs then y :: acc else acc) acc ↔
        x ∈ acc ∨ (x ∈ hs ∧ x ∈ xs) := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      by_cases hy : y ∈ hs <;> by_cases hxy : x = y <;> simp_all
  simpa [setIntersectToList] using key []

-- [Claude]
theorem size_setDifferenceFromList_le (hs : HashSet State) (xs : List State) :
    (setDifferenceFromList hs xs).size ≤ hs.size := by
  unfold setDifferenceFromList
  induction xs generalizing hs with
  | nil => simp
  | cons y ys ih => exact (ih _).trans HashSet.size_erase_le

-- [Claude] erasing the frontier shrinks `unseen` if some frontier state was unseen
theorem size_setDifferenceFromList_lt (hs : HashSet State) (xs : List State) (x : State)
    (hx : x ∈ xs) (hh : x ∈ hs) : (setDifferenceFromList hs xs).size < hs.size := by
  induction xs generalizing hs with
  | nil => simp at hx
  | cons y ys ih =>
    change (setDifferenceFromList (hs.erase y) ys).size < hs.size
    by_cases hxy : x = y
    · subst hxy
      have hne : hs.size ≠ 0 := by
        have h := (HashSet.isEmpty_eq_false_iff_exists_mem (m := hs)).2 ⟨x, hh⟩
        rw [HashSet.isEmpty_eq_size_eq_zero] at h
        simpa using h
      have h1 : (hs.erase x).size < hs.size := by
        rw [HashSet.size_erase]; simp only [hh, ↓reduceIte]; omega
      exact Nat.lt_of_le_of_lt (size_setDifferenceFromList_le _ _) h1
    · have hx' : x ∈ ys := by simpa [hxy] using hx
      have hh' : x ∈ hs.erase y := by
        rw [HashSet.mem_erase]; exact ⟨by simpa using Ne.symm hxy, hh⟩
      exact Nat.lt_of_lt_of_le (ih _ hx' hh') HashSet.size_erase_le

-- [Claude]
theorem mem_ofList_range (x : State) :
    x ∈ HashSet.ofList (List.range MAXSTATE) ↔ x < MAXSTATE := by
  simp

-- [Claude]
theorem nodup_toList (hs : HashSet State) : hs.toList.Nodup :=
  HashSet.distinct_toList.imp (fun h => by simpa using h)

/-! ### C4. Loop invariant for `eliminateUnseen`

"Visited" means: below `MAXSTATE` and no longer in `unseen`. -/

-- [Claude]
def Inv (input : List Button) (unseen : HashSet State) (frontier : List State) : Prop :=
  -- ① unseen states are in range
  (∀ x ∈ unseen, x < MAXSTATE)
  -- ② visited states are reachable
  ∧ (∀ x < MAXSTATE, x ∉ unseen → ReachAny LimitPress input x)
  -- ③ in-range frontier states are reachable
  ∧ (∀ x ∈ frontier, x < MAXSTATE → ReachAny LimitPress input x)
  -- ④ 0 is visited or queued
  ∧ (0 ∉ unseen ∨ 0 ∈ frontier)
  -- ⑤ successors of visited states are visited or queued
  ∧ (∀ s < MAXSTATE, s ∉ unseen → ∀ b ∈ input,
      LimitPress s b ∉ unseen ∨ LimitPress s b ∈ frontier)

-- [Claude]
theorem inv_init (input : List Button) : Inv input (HashSet.ofList (List.range MAXSTATE)) [0] := by
  refine ⟨fun x hx => (mem_ofList_range x).1 hx, fun x hx hn => ?_, fun x hx _ => ?_,
    Or.inr (by simp), fun s hs hn => ?_⟩
  · exact absurd ((mem_ofList_range x).2 hx) hn
  · simp only [List.mem_singleton] at hx; subst hx; exact reachAny_zero _ _
  · exact absurd ((mem_ofList_range s).2 hs) hn

-- [Claude] one recursive call of `eliminateUnseen` preserves the invariant
theorem inv_step (input : List Button) (unseen : HashSet State) (frontier : List State)
    (hI : Inv input unseen frontier) :
    Inv input (setDifferenceFromList unseen frontier)
      (nextStates input (setIntersectToList unseen frontier)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- ①
  · intro x hx
    exact h1 x ((mem_setDifferenceFromList _ _ _).1 hx).1
  -- ②: newly visited states come from the frontier
  · intro x hx hn
    rw [mem_setDifferenceFromList, not_and, not_not] at hn
    by_cases hu : x ∈ unseen
    · exact h3 x (hn hu) hx
    · exact h2 x hx hu
  -- ③: new frontier states are one press away from a reachable state
  · intro x hx hlt
    obtain ⟨s, hs, b, hb, rfl⟩ := (mem_nextStates _ _ _).1 hx
    rw [mem_setIntersectToList] at hs
    have hr := reachAny_step (h3 s hs.2 (h1 s hs.1)) hb
    rwa [limitPress_of_lt hlt] at hr
  -- ④
  · left
    rw [mem_setDifferenceFromList, not_and, not_not]
    intro h0
    rcases h4 with h | h
    · exact absurd h0 h
    · exact h
  -- ⑤
  · intro s hs hn b hb
    rw [mem_setDifferenceFromList, not_and, not_not] at hn
    by_cases hsu : s ∈ unseen
    · -- `s` was visited in this step (it was unseen and in the frontier)
      have hsf := hn hsu
      by_cases hlt : Press s b < MAXSTATE
      · -- its successor is queued in the new frontier
        right
        rw [limitPress_of_lt hlt, mem_nextStates]
        exact ⟨s, (mem_setIntersectToList _ _ _).2 ⟨hsu, hsf⟩, b, hb, rfl⟩
      · -- the press is blocked, so the successor is `s` itself, now visited
        left
        rw [limitPress_of_not_lt hlt, mem_setDifferenceFromList, not_and, not_not]
        exact fun _ => hsf
    · -- `s` was already visited: use the old invariant
      left
      rw [mem_setDifferenceFromList, not_and, not_not]
      intro hu
      rcases h5 s hs hsu b hb with h | h
      · exact absurd hu h
      · exact h

-- [Claude] when no frontier state is unseen, the visited states are exactly the reachable ones
theorem closed_of_inv_done (input : List Button) (unseen : HashSet State) (frontier : List State)
    (hI : Inv input unseen frontier) (hdone : ∀ x ∈ frontier, x ∉ unseen) :
    ∀ x < MAXSTATE, (x ∉ unseen ↔ ReachAny LimitPress input x) := by
  obtain ⟨-, h2, -, h4, h5⟩ := hI
  intro x hx
  refine ⟨h2 x hx, fun hr => ?_⟩
  -- the visited set contains 0 and is closed under legal presses
  have key := reachAny_of_closed LimitPress input (fun s => s < MAXSTATE ∧ s ∉ unseen)
    ⟨zero_lt_MAXSTATE, h4.elim id (hdone 0)⟩
    (fun s b ⟨hs, hn⟩ hb => ⟨limitPress_lt b hs, (h5 s hs hn b hb).elim id (hdone _)⟩)
  exact (key x hr).2

/-! ### C5. What `eliminateUnseen` returns -/

-- [Claude] the result is exactly the in-range states that are not reachable
theorem eliminateUnseen_spec (input : List Button) :
    ∀ (unseen : HashSet State) (frontier : List State), Inv input unseen frontier →
      ∀ x, x ∈ eliminateUnseen input unseen frontier ↔
        x < MAXSTATE ∧ ¬ ReachAny LimitPress input x := by
  intro unseen
  induction h : unseen.size using Nat.strong_induction_on generalizing unseen with
  | _ n ih =>
    intro frontier hI x
    rw [eliminateUnseen]
    split
    · -- recursive case: `unseen` shrank
      rename_i hlt
      exact ih _ (h ▸ hlt) _ rfl _ (inv_step input unseen frontier hI) x
    · -- stopping case: no frontier state was unseen
      rename_i hlt
      have hdone : ∀ y ∈ frontier, y ∉ unseen :=
        fun y hy hu => hlt (size_setDifferenceFromList_lt _ _ y hy hu)
      have hc := closed_of_inv_done input unseen frontier hI hdone
      constructor
      · intro hx
        have hxlt := hI.1 x hx
        exact ⟨hxlt, fun hr => (hc x hxlt).2 hr hx⟩
      · rintro ⟨hxlt, hnr⟩
        by_contra hx
        exact hnr ((hc x hxlt).1 hx)

/-! ### C6. From `sum_all - unseen.sum` to the sum of the reachable list -/

-- [Claude]
theorem sum_range_eq (n : Nat) : (List.range n).sum = n * (n - 1) / 2 := by
  rw [← Finset.sum_range_id]
  simp [Finset.sum, Finset.range, Multiset.range]

-- [Claude] the final `unseen` set
abbrev finalUnseen (input : List Button) : HashSet State :=
  eliminateUnseen input (HashSet.ofList (List.range MAXSTATE)) [0]

-- [Claude]
theorem mem_finalUnseen (input : List Button) (x : State) :
    x ∈ finalUnseen input ↔ x < MAXSTATE ∧ ¬ ReachAny LimitPress input x :=
  eliminateUnseen_spec input _ _ (inv_init input) x

-- [Claude] `part2`, with its `let`s unfolded and the final set named
theorem part2_def (input : List Button) :
    part2 input = MAXSTATE * (MAXSTATE - 1) / 2 - (finalUnseen input).toList.sum := rfl

-- [Claude] the states of `range` that are in the final set are a rearrangement of its `toList`
theorem perm_filter_finalUnseen (input : List Button) :
    List.Perm ((List.range MAXSTATE).filter (fun x => !decide (x ∉ finalUnseen input)))
      (finalUnseen input).toList := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (nodup_toList _)]
  intro x
  simp only [List.mem_filter, List.mem_range, decide_not, Bool.not_not, decide_eq_true_eq,
    HashSet.mem_toList]
  exact ⟨fun h => h.2, fun h => ⟨((mem_finalUnseen input x).1 h).1, h⟩⟩

-- [Claude]
theorem part2_eq_sum (input : List Button) :
    part2 input = ((List.range MAXSTATE).filter (fun x => x ∉ finalUnseen input)).sum := by
  have hsplit : (List.range MAXSTATE).sum =
      ((List.range MAXSTATE).filter (fun x => x ∉ finalUnseen input)).sum
        + (finalUnseen input).toList.sum := by
    rw [← (perm_filter_finalUnseen input).sum_eq, ← List.sum_append]
    exact (List.filter_append_perm _ _).sum_eq.symm
  rw [part2_def, ← sum_range_eq, hsplit]
  exact Nat.add_sub_cancel _ _

/-! ### C7. Main theorem, part 2 -/

-- [Claude] main theorem, part 2
theorem Part2IsValid (input : List Button) : part2Spec input (part2 input) := by
  rw [part2_eq_sum]
  apply partSpec_of_list
  · rw [isFullReachableSet_iff]
    intro s
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, mem_finalUnseen, not_and,
      not_not]
    exact ⟨fun ⟨hlt, h⟩ => h hlt, fun h => ⟨lt_of_reachAny h, fun _ => h⟩⟩
  · exact List.nodup_range.filter _

end Day5
