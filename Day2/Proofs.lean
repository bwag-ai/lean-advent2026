import Day2.Solution
import Day2.Spec
import Mathlib

import Std.Data.HashMap 
open Std

namespace Day2


/-! ===== SPOILERS BELOW: Claude's proof of part 1 =====
Plan: a separate predicate `ValidFrom p` (part1SpecHelper with the witness
starting at `p`), the witness `positions`, and induction on the program. -/

namespace Claude

/-- The color at position `n` on the repeating track. -/
def colAt (n : Nat) : Color := waypoints[n % 6]'(by rw [lenWaypoints]; omega)

lemma colAt_mod (n : Nat) : colAt (n % 6) = colAt n := by
  unfold colAt; congr 1; omega

lemma colAt_add_mod (p j : Nat) : colAt (p % 6 + j) = colAt (p + j) := by
  unfold colAt; congr 1; omega

/-- Lemma 1: `step` pulled out of `total_dist`. -/
def step (acc : Color × Nat) (c : Color) : Color × Nat :=
  (c, acc.2 + dist_to_next acc.1 c)

lemma part1_eq (program : List Color) : part1 program = (program.foldl step (.R, 0)).2 := rfl

/-- Lemma 2: the finite fact about `dist_to_next`. -/
lemma dist_spec_fin (a b : Color) : ∀ k < 6, colAt k = a →
    1 ≤ dist_to_next a b ∧ colAt (k + dist_to_next a b) = b
    ∧ ∀ j < dist_to_next a b, 0 < j → colAt (k + j) ≠ b := by
  cases a <;> cases b <;> decide

/-- Lemma 3: the same at any position. -/
lemma dist_spec {a b : Color} {p : Nat} (hp : colAt p = a) :
    1 ≤ dist_to_next a b ∧ colAt (p + dist_to_next a b) = b
    ∧ ∀ n < p + dist_to_next a b, n > p → colAt n ≠ b := by
  obtain ⟨h1, h2, h3⟩ := dist_spec_fin a b (p % 6) (Nat.mod_lt _ (by omega)) (by rw [colAt_mod, hp])
  refine ⟨h1, by rwa [colAt_add_mod] at h2, fun n hn hpn => ?_⟩
  have := h3 (n - p) (by omega) (by omega)
  rwa [colAt_add_mod, Nat.add_sub_cancel' (by omega)] at this

/-- Lemma 4: the witness. -/
def positions : Color → Nat → List Color → List Nat
  | _, p, [] => [p]
  | c, p, x :: xs => p :: positions x (p + dist_to_next c x) xs

@[simp] lemma positions_length (c : Color) (p : Nat) (xs : List Color) :
    (positions c p xs).length = xs.length + 1 := by
  induction xs generalizing c p <;> simp_all [positions]

@[simp] lemma positions_zero (c : Color) (p : Nat) (xs : List Color) :
    (positions c p xs)[0]'(by simp) = p := by
  cases xs <;> rfl

lemma positions_last (c : Color) (p : Nat) (xs : List Color) :
    (positions c p xs)[xs.length]'(by simp) = (xs.foldl step (c, p)).2 := by
  induction xs generalizing c p with
  | nil => rfl
  | cons x xs ih => simp [positions, ih, step]

lemma positions_chain (c : Color) (p : Nat) (xs : List Color) :
    (positions c p xs).IsChain (· < ·) := by
  induction xs generalizing c p with
  | nil => exact List.isChain_singleton p
  | cons x xs ih =>
    cases xs with
    | nil => simp [positions, dist_to_next]
    | cons y ys =>
      simp only [positions] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨by simp [dist_to_next], ih _ _⟩

/-- The separate predicate: `part1SpecHelper` with the witness starting at `p`. -/
def ValidFrom (p : Nat) (program : List Color) (witness : List Nat) (ans : Nat) : Prop :=
  ∃ nonemptywitness : witness.length > 0,
    witness[0] = p
    ∧ witness[witness.length - 1] = ans
    ∧ witness.IsChain (· < ·)
    ∧ ∃ witnessonelonger : witness.length = program.length + 1,
      ∀ i, ∀ inbetween : i > 0 ∧ i < witness.length,
        program[i-1] = waypoints[witness[i] % 6]'(by rw [lenWaypoints]; omega)
        ∧ (∀ n < witness[i], n > witness[i-1] -> waypoints[n % 6]'(by rw [lenWaypoints]; omega) ≠ program[i-1])

lemma helper_iff (program : List Color) (witness : List Nat) (ans : Nat) :
    part1SpecHelper program witness ans ↔ ValidFrom 0 program witness ans := Iff.rfl

/-- Lemma 5, the `∀ i` part, by induction. -/
lemma positions_steps (xs : List Color) : ∀ (c : Color) (p : Nat), colAt p = c →
    ∀ i (hi : i > 0 ∧ i < (positions c p xs).length),
      xs[i-1]'(by simp at hi; omega) = colAt (positions c p xs)[i]
      ∧ ∀ n < (positions c p xs)[i], n > (positions c p xs)[i-1] →
          colAt n ≠ xs[i-1]'(by simp at hi; omega) := by
  induction xs with
  | nil => intro c p _ i hi; simp at hi; omega
  | cons x xs ih =>
    intro c p hp i hi
    obtain ⟨d1, d2, d3⟩ := dist_spec (b := x) hp
    match i, hi with
    | 1, _ =>
      simp only [positions, List.getElem_cons_succ, positions_zero]
      exact ⟨d2.symm, d3⟩
    | j + 2, hi =>
      have hj : j + 1 > 0 ∧ j + 1 < (positions x (p + dist_to_next c x) xs).length := by
        simp [positions] at hi ⊢; omega
      have := ih x _ d2 (j + 1) hj
      simpa [positions] using this

/-- Lemma 5: the generalized main lemma. -/
lemma positions_valid (c : Color) (p : Nat) (xs : List Color) (hp : colAt p = c) :
    ValidFrom p xs (positions c p xs) (xs.foldl step (c, p)).2 := by
  refine ⟨by simp, positions_zero c p xs, ?_, positions_chain c p xs, positions_length c p xs, ?_⟩
  · simpa using positions_last c p xs
  · intro i hi
    exact positions_steps xs c p hp i hi

end Claude

open Claude in
theorem part1_correct_claude (program : List Color) : part1Spec program (part1 program) := by
  refine ⟨positions .R 0 program, ?_⟩
  rw [helper_iff, part1_eq]
  exact positions_valid .R 0 program (by decide)

/-! ===== SPOILERS BELOW: Claude's proof of part 2 =====
`part2_correct_claude` proves `part2 program = part2Spec program` for every program
(the empty program is handled separately: both sides are 0).

Plan: closed form `maxTotalDistFrom c p = 6 * (p.length - 1) + minOff c (S p)`, where
`S p` is the set of colors in `p` and `minOff` the smallest cyclic offset from `c` to
another color in it (6 if none). The induction step only depends on `c`, the chosen
color and which colors are present, so it reduces to a finite check (`fin_step_mk`). -/


namespace Claude2

def off (c b : Color) : Nat := (waypoints.idxOf b + 6 - waypoints.idxOf c) % 6

def minOff (c : Color) (T : Color → Bool) : Nat :=
  (Color.all.filter (fun b => T b && b != c)).foldl (fun m b => min m (off c b)) 6

def mk (r o y g b v : Bool) : Color → Bool
  | .R => r | .O => o | .Y => y | .G => g | .B => b | .V => v

def remove (T : Color → Bool) (x : Color) : Color → Bool := fun b => T b && b != x

def isEmpty (T : Color → Bool) : Bool := Color.all.all (fun b => !T b)

theorem fin_step_mk : ∀ r o y g b v : Bool, ∀ c x : Color,
    mk r o y g b v x = true →
    (Color.all.all fun b' => !mk r o y g b v b' || decide (dist c b' ≤ dist c x)) = true →
    ∀ T' ∈ [mk r o y g b v, remove (mk r o y g b v) x],
      (isEmpty T' = true → dist c x = minOff c (mk r o y g b v))
      ∧ (isEmpty T' = false → dist c x + minOff x T' = 6 + minOff c (mk r o y g b v)) := by
  intro r o y g b v c x
  cases c <;> cases x <;> revert r o y g b v <;> decide +kernel

theorem mk_eta (T : Color → Bool) : mk (T .R) (T .O) (T .Y) (T .G) (T .B) (T .V) = T := by
  funext b; cases b <;> rfl

theorem fin_step (T : Color → Bool) (c x : Color) (hx : T x = true)
    (hmax : ∀ b, T b = true → dist c b ≤ dist c x) (T' : Color → Bool) (hT' : T' = T ∨ T' = remove T x) :
    (isEmpty T' = true → dist c x = minOff c T)
    ∧ (isEmpty T' = false → dist c x + minOff x T' = 6 + minOff c T) := by
  have := fin_step_mk (T .R) (T .O) (T .Y) (T .G) (T .B) (T .V) c x
  rw [mk_eta] at this
  refine this hx ?_ T' (by rcases hT' with rfl | rfl <;> simp)
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
  intro b _
  by_cases hb : T b = true
  · exact Or.inr (hmax b hb)
  · left; simpa using hb

/-- Which colors occur in a list. -/
def S (p : List Color) : Color → Bool := fun b => decide (b ∈ p)

theorem isEmpty_S (l : List Color) : isEmpty (S l) = true ↔ l = [] := by
  simp [isEmpty, S, List.all_eq_true, Color.mem_all, List.eq_nil_iff_forall_not_mem]

theorem S_erase {p : List Color} {x : Color} (hx : x ∈ p) :
    S (p.erase x) = S p ∨ S (p.erase x) = remove (S p) x := by
  by_cases hx' : x ∈ p.erase x
  · left; funext b
    by_cases hb : b = x
    · subst hb; simp [S, hx, hx']
    · simp [S, List.mem_erase_of_ne hb]
  · right; funext b
    by_cases hb : b = x
    · subst hb; simp [S, remove, hx']
    · simp [S, remove, List.mem_erase_of_ne hb, hb]

theorem dar_spec {c b : Color} {p : List Color} {e} (h : distAndRemainder c b p = some e) :
    b ∈ p ∧ e.1 = dist c b ∧ e.2.1 = b ∧ e.2.2.val = p.erase b := by
  unfold distAndRemainder at h
  split at h
  · cases h; exact ⟨‹_›, rfl, rfl, rfl⟩
  · cases h

theorem dar_some {c b : Color} {p : List Color} (hb : b ∈ p) :
    ∃ e, distAndRemainder c b p = some e ∧ e.1 = dist c b := by
  unfold distAndRemainder
  simp only [hb, ↓reduceDIte]
  exact ⟨_, rfl, rfl⟩

theorem maxTotalDistFrom_nil (x : Color) : maxTotalDistFrom x [] = 0 := by
  rw [maxTotalDistFrom]
  have : maxDistAndRemainder x [] = none := by
    simp [maxDistAndRemainder, allDistAndRemainders, distAndRemainder]
  rw [this]

theorem spec_closed (p : List Color) (c : Color) (hp : p ≠ []) :
    maxTotalDistFrom c p = 6 * (p.length - 1) + minOff c (S p) := by
  rw [maxTotalDistFrom]
  rcases he : maxDistAndRemainder c p with _ | ⟨d, x, l, hl⟩
  · exfalso
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil p hp
    obtain ⟨e, he', -⟩ := dar_some (c := c) hb
    have hmem : e ∈ allDistAndRemainders c p := List.mem_filterMap.mpr ⟨b, Color.mem_all b, he'⟩
    rw [maxDistAndRemainder, List.argmax_eq_none] at he
    rw [he] at hmem; simp at hmem
  · simp only
    have hmem := List.argmax_mem he
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp hmem
    obtain ⟨hbp, hd, hx, hlv⟩ := dar_spec hb
    simp only at hd hx hlv
    subst hd hx hlv
    have hmax : ∀ b', S p b' = true → dist c b' ≤ dist c x := by
      intro b' hb'
      have hb'p : b' ∈ p := by simpa [S] using hb'
      obtain ⟨e, he', he1⟩ := dar_some (c := c) hb'p
      have := List.le_of_mem_argmax (List.mem_filterMap.mpr ⟨b', Color.mem_all b', he'⟩) he
      simpa [he1] using this
    have hxS : S p x = true := by simpa [S] using hbp
    have hlen := List.length_erase_of_mem hbp
    have hpos := List.length_pos_of_mem hbp
    obtain ⟨h1, h2⟩ := fin_step (S p) c x hxS hmax (S (p.erase x)) (S_erase hbp)
    by_cases hl0 : p.erase x = []
    · rw [hl0, maxTotalDistFrom_nil, h1 ((isEmpty_S _).mpr hl0)]
      rw [hl0] at hlen; simp at hlen; omega
    · have ih := spec_closed (p.erase x) x hl0
      have := h2 (by rw [Bool.eq_false_iff]; exact fun h => hl0 ((isEmpty_S _).mp h))
      have : (p.erase x).length > 0 := List.length_pos_iff.mpr hl0
      rw [ih]; omega
termination_by p.length
decreasing_by omega

theorem foldl_min_le_iff {α : Type} (g : α → Nat) : ∀ (L : List α) (a k : Nat),
    k ≤ L.foldl (fun m b => min m (g b)) a ↔ k ≤ a ∧ ∀ b ∈ L, k ≤ g b := by
  intro L
  induction L with
  | nil => simp
  | cons x xs ih => intro a k; simp [ih, Nat.le_min, and_assoc]

theorem nodup_eraseDups : ∀ l : List Color, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨by simp [List.mem_eraseDups], nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by simp_wf; have := List.length_filter_le (fun b => !b == a) as; omega

theorem template_idxOf (b : Color) : template.idxOf b = off .R b := by cases b <;> decide

theorem part2_eq (p : List Color) (hp : p ≠ []) :
    part2 p = 6 * (p.length - 1) + minOff .R (S p) := by
  unfold part2
  have hlen : p.length ≠ 0 := by simpa using hp
  simp only [hlen, ↓reduceIte]
  simp only [List.foldl_map]
  congr 1
  have key : ∀ k, k ≤ (p.eraseDups.erase .R).foldl (fun m b => min m (template.idxOf b)) 6
      ↔ k ≤ minOff .R (S p) := by
    intro k
    rw [foldl_min_le_iff, minOff, foldl_min_le_iff]
    simp only [(nodup_eraseDups p).mem_erase_iff, List.mem_eraseDups, List.mem_filter, S,
      template_idxOf, Color.mem_all, true_and, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨h6, h⟩; exact ⟨h6, fun b ⟨hb, hne⟩ => h b ⟨hne, hb⟩⟩
    · rintro ⟨h6, h⟩; exact ⟨h6, fun b ⟨hne, hb⟩ => h b ⟨hb, hne⟩⟩
  exact Nat.le_antisymm ((key _).mp (Nat.le_refl _)) ((key _).mpr (Nat.le_refl _))

end Claude2

open Claude2 in
theorem part2_correct_claude (program : List Color) :
    part2 program = part2Spec program := by
  by_cases h : program = []
  · subst h
    rw [part2Spec, maxTotalDistFrom_nil]
    rfl
  · rw [part2_eq _ h, part2Spec, spec_closed _ _ h]

end Day2
