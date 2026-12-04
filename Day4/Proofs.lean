import Day4.Solution
import Day4.Spec
import Mathlib

namespace Day4

-- Claude-generated proofs

def allNonempty (lines : List Pattern) : Prop :=
  ∀ l ∈ lines, l.size > 0

/-! ## General list helpers -/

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

theorem length_le_one_iff_of_nodup {α} {l : List α} (h : l.Nodup) :
    l.length ≤ 1 ↔ ∀ a ∈ l, ∀ b ∈ l, a = b := by
  match l, h with
  | [], _ => simp
  | [a], _ => simp
  | a :: b :: t, h =>
    simp only [List.length_cons, List.mem_cons]
    constructor
    · intro; omega
    · intro hall
      exfalso
      have hab : a ≠ b := by
        intro e; subst e; simp at h
      exact hab (hall a (by simp) b (by simp))

/-! ## Step 1: what `isValidPatternOfLength` means -/

/-- Residue class `i` (positions `≥ i` that are `≡ i mod n`) has at most one non-`?` char. -/
theorem indsAreUnique_iff (s : Array Char) (n i : Nat) :
    indsAreUnique s n i = true ↔
      ∀ j k (hj : j < s.size) (hk : k < s.size),
        i ≤ j → j % n = i % n → i ≤ k → k % n = i % n →
        s[j] ≠ '?' → s[k] ≠ '?' → s[j] = s[k] := by
  unfold indsAreUnique everyNthCharFrom
  simp only [decide_eq_true_eq]
  rw [length_le_one_iff_of_nodup ((nodup_eraseDups _).erase _)]
  simp only [(nodup_eraseDups _).mem_erase_iff, List.mem_eraseDups, List.mem_filterMap,
    List.mem_filter, List.mem_range]
  constructor
  · intro H j k hj hk hij hj' hik hk' hsj hsk
    exact H _ ⟨hsj, j, ⟨hj, by simp [hij, hj']⟩, by simp [hj]⟩ _ ⟨hsk, k, ⟨hk, by simp [hik, hk']⟩, by simp [hk]⟩
  · rintro H a ⟨ha, j, ⟨hj, hjc⟩, hsj⟩ b ⟨hb, k, ⟨hk, hkc⟩, hsk⟩
    simp only [decide_eq_true_eq] at hjc hkc
    rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hsj
    rw [Array.getElem?_eq_getElem hk, Option.some.injEq] at hsk
    subst hsj hsk
    exact H j k hj hk hjc.1 hjc.2 hkc.1 hkc.2 ha hb

/-- Length `n` works iff any two non-`?` chars in the same class mod `n` agree. -/
theorem isValidPatternOfLength_iff (s : Array Char) (n : Nat) (hn : 0 < n) :
    isValidPatternOfLength s n = true ↔
      ∀ j k (hj : j < s.size) (hk : k < s.size), j % n = k % n →
        s[j] ≠ '?' → s[k] ≠ '?' → s[j] = s[k] := by
  unfold isValidPatternOfLength
  simp only [List.all_eq_true, indsAreUnique_iff]
  constructor
  · intro H j k hj hk hjk
    have hmem : j % n ∈ (0...=n).toList := by
      rw [Std.Rcc.mem_toList_iff_mem]; simp [Std.Rcc.mem_iff]; exact (Nat.mod_lt _ hn).le
    exact H (j % n) hmem j k hj hk (Nat.mod_le _ _) (by simp)
      (by rw [hjk]; exact Nat.mod_le _ _) (by rw [Nat.mod_mod, hjk])
  · intro H i _ j k hj hk _ hji _ hki
    exact H j k hj hk (hji.trans hki.symm)

/-! ## Step 2: `Color` vs `Char` -/

theorem Color.toChar_injective : Function.Injective Color.toChar := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [Color.toChar] at h)

theorem Color.toChar_eq_q {c : Color} : c.toChar = '?' ↔ c = .Q := by
  cases c <;> simp [Color.toChar]

/-! ## Step 3: connecting `patternIsValid` and `isValidPatternOfLength` -/

/-- Any two non-`Q` entries of `s` in the same class mod `n` agree. -/
def Consistent (s : Pattern) (n : Nat) : Prop :=
  ∀ j k (hj : j < s.size) (hk : k < s.size), j % n = k % n →
    s[j] ≠ .Q → s[k] ≠ .Q → s[j] = s[k]

theorem isValidPatternOfLength_toCharArray (s : Pattern) (n : Nat) (hn : 0 < n) :
    isValidPatternOfLength s.toCharArray n = true ↔ Consistent s n := by
  rw [isValidPatternOfLength_iff _ _ hn]
  simp only [Pattern.toCharArray, Array.size_map, Array.getElem_map, ne_eq,
    Color.toChar_eq_q, Color.toChar_injective.eq_iff]
  rfl

theorem patternIsValid_iff (s p : Pattern) :
    patternIsValid s p = true ↔
      0 < s.size ∧ ∃ hp : 0 < p.size,
        ∀ j (hj : j < s.size), s[j] = .Q ∨ s[j] = p[j % p.size]'(Nat.mod_lt _ hp) := by
  unfold patternIsValid
  split
  · next h =>
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq, Fin.forall_iff]
    exact ⟨fun H => ⟨h.1, h.2, H⟩, fun ⟨_, _, H⟩ => H⟩
  · next h =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hs, hp, _⟩
    exact h ⟨hs, hp⟩

/-- A valid pattern of length `n` makes `s` consistent mod `n`. -/
theorem consistent_of_patternIsValid {s p : Pattern} (h : patternIsValid s p = true) :
    Consistent s p.size := by
  obtain ⟨_, hp, H⟩ := (patternIsValid_iff s p).1 h
  intro j k hj hk hjk hsj hsk
  have ej := (H j hj).resolve_left hsj
  have ek := (H k hk).resolve_left hsk
  rw [ej, ek]
  simp only [hjk]

/-- If `s` is consistent mod `n`, some pattern of length `n` is valid for it. -/
theorem exists_patternIsValid_of_consistent {s : Pattern} {n : Nat} (hs : 0 < s.size)
    (hn : 0 < n) (hc : Consistent s n) :
    ∃ p : Pattern, p.size = n ∧ patternIsValid s p = true := by
  classical
  -- in class `r`, use some non-`Q` entry of `s` if there is one, otherwise `R`
  let pick : Fin n → Color := fun r =>
    if h : ∃ j : Fin s.size, j.val % n = r.val ∧ s[j] ≠ .Q then s[h.choose] else .R
  refine ⟨Array.ofFn pick, Array.size_ofFn, ?_⟩
  rw [patternIsValid_iff]
  refine ⟨hs, by simpa using hn, fun j hj => ?_⟩
  by_cases hq : s[j] = .Q
  · exact .inl hq
  · right
    have hex : ∃ j' : Fin s.size, j'.val % n = (⟨j % n, Nat.mod_lt _ hn⟩ : Fin n).val ∧ s[j'] ≠ .Q :=
      ⟨⟨j, hj⟩, rfl, hq⟩
    simp only [Array.size_ofFn, Array.getElem_ofFn, pick]
    split
    · next h' =>
      obtain ⟨hmod, hne⟩ := h'.choose_spec
      exact hc j _ hj h'.choose.isLt hmod.symm hq hne
    · next h' => exact absurd hex h'

/-- Every nonempty `s` is consistent mod its own length. -/
theorem consistent_size (s : Pattern) : Consistent s s.size := by
  intro j k hj hk hjk _ _
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at hjk
  subst hjk; rfl

/-! ## Step 4: `minValidPattern` meets `minValidIsN` -/

theorem minValidPattern_correct (s : Pattern) (hs : 0 < s.size) :
    minValidIsN s (minValidPattern s.toCharArray) := by
  -- `m` is a length that works, and nothing shorter works
  have key : ∃ m, minValidPattern s.toCharArray = m ∧ 0 < m ∧ Consistent s m ∧
      ∀ q, 0 < q → q < m → ¬ Consistent s q := by
    have hsz : s.toCharArray.size = s.size := by simp [Pattern.toCharArray]
    -- a consistent length below `s.size` lands in the filtered list
    have mem_of : ∀ q, 0 < q → q < s.size → Consistent s q →
        q ∈ (1...s.toCharArray.size).toList.filter (isValidPatternOfLength s.toCharArray) := by
      intro q hq hqs hc
      rw [List.mem_filter, Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff, hsz,
        isValidPatternOfLength_toCharArray _ _ hq]
      exact ⟨⟨hq, hqs⟩, hc⟩
    unfold minValidPattern
    simp only
    split
    · next h =>
      have hmem := List.min_mem h
      have hle : ∀ q ∈ (1...s.toCharArray.size).toList.filter (isValidPatternOfLength s.toCharArray),
          List.min _ h ≤ q := fun q hq => List.min_le_of_mem hq
      generalize List.min _ h = m at hmem hle ⊢
      refine ⟨m, rfl, ?_⟩
      rw [List.mem_filter, Std.Rco.mem_toList_iff_mem, Std.Rco.mem_iff] at hmem
      obtain ⟨⟨h1, h2⟩, hv⟩ := hmem
      change 1 ≤ m at h1
      change m < s.toCharArray.size at h2
      rw [hsz] at h2
      rw [isValidPatternOfLength_toCharArray _ _ h1] at hv
      refine ⟨h1, hv, fun q hq hqm hc => ?_⟩
      have := hle q (mem_of q hq (by omega) hc)
      omega
    · next h =>
      refine ⟨_, rfl, by simpa [hsz] using hs, by rw [hsz]; exact consistent_size s,
        fun q hq hqs hc => h ?_⟩
      rw [hsz] at hqs
      exact List.ne_nil_of_mem (mem_of q hq hqs hc)
  obtain ⟨m, hm, hm0, hc, hmin⟩ := key
  rw [hm]
  refine ⟨exists_patternIsValid_of_consistent hs hm0 hc, ?_⟩
  rintro p ⟨hp0, hpm⟩ hv
  exact hmin p.size hp0 hpm (consistent_of_patternIsValid (by simpa using hv))

/-! ## Steps 5–6: the main theorems -/

theorem Part1IsValid (lines : List Pattern) : (allNonempty lines) → part1Correct lines (part1 (lines.map Pattern.toCharArray)) := by
  intro hne
  refine ⟨lines.map (fun l => minValidPattern l.toCharArray), ?_, by simp, ?_⟩
  · simp [part1, List.map_map, Function.comp_def]
  · intro i _
    simp only [Fin.getElem_fin, List.getElem_map]
    exact minValidPattern_correct _ (hne _ (List.getElem_mem _))

theorem Part2IsValid (lines : List Pattern) : (allNonempty lines) → lines ≠ [] → part2Correct lines (part2 (lines.map Pattern.toCharArray)) := by
  intro hne hnil
  have hflat : (lines.map Pattern.toCharArray).toArray.flatten =
      Pattern.toCharArray lines.toArray.flatten := by
    simp [Pattern.toCharArray, Function.comp_def]
  unfold part2Correct part2
  rw [hflat]
  apply minValidPattern_correct
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil lines hnil
  have hl0 := hne l hl
  apply Array.size_pos_of_mem (a := l[0])
  rw [Array.mem_flatten]
  exact ⟨l, by simpa using hl, Array.getElem_mem hl0⟩

end Day4
