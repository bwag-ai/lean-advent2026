import Day6.Solution
import Day6.Spec
import Mathlib

/-!
# Day 6 correctness proofs

**Claude-generated proofs.** Everything in this file was written by Claude
(Anthropic), following the proof plan agreed with the user. The spec
(`Day6/Spec.lean`) and solution (`Day6/Solution.lean`) are the user's.

Main result:
* `Part1IsValid : 2 ≤ n → IsSquareGrid adj n → (node names are numerals) →
    part1Spec adj (part1 adj)`

Outline: in a square grid, graph distance is Manhattan distance, so the
distance from `(r, c)` to the nearest corner is `min r (n-1-r) + min c (n-1-c)`
and the distance to the nearest edge is `min (min r c) (min (n-1-r) (n-1-c))`.
Both are maximal exactly at the central cell(s). `part1` is a breadth-first
search inward from the edge, so it returns a node of maximal edge distance,
which is therefore a center in the sense of `isCenter`.
-/

open Std

namespace Day6

/-! ## 0. The grid hypothesis (Claude-generated)

The theorem's assumption about the input: `adj` is an `n × n` grid. -/

-- [Claude] grid cells `a` and `b` are orthogonal neighbours
def gridNb (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

-- [Claude]
instance (a b : ℕ × ℕ) : Decidable (gridNb a b) := by unfold gridNb; infer_instance

-- [Claude] `coord` puts the nodes of `adj` on an `n × n` grid, one node per
-- cell, with an edge exactly between orthogonally neighbouring cells
structure GridData (adj : AdjMap) (n : ℕ) (coord : String → ℕ × ℕ) : Prop where
  bound : ∀ s ∈ adj, (coord s).1 < n ∧ (coord s).2 < n
  inj : ∀ s ∈ adj, ∀ t ∈ adj, coord s = coord t → s = t
  surj : ∀ r < n, ∀ c < n, ∃ s ∈ adj, coord s = (r, c)
  adj_iff : ∀ u v, v ∈ adj.getD u ∅ ↔ u ∈ adj ∧ v ∈ adj ∧ gridNb (coord u) (coord v)

-- [Claude]
def IsSquareGrid (adj : AdjMap) (n : ℕ) : Prop := ∃ coord, GridData adj n coord

/-! ## 1. Arithmetic on grid cells (Claude-generated) -/

-- [Claude] Manhattan distance
def mdist (a b : ℕ × ℕ) : ℕ := (a.1 - b.1) + (b.1 - a.1) + ((a.2 - b.2) + (b.2 - a.2))

-- [Claude] distance from a cell to the nearest edge of the grid
def edist (n : ℕ) (a : ℕ × ℕ) : ℕ := min (min a.1 a.2) (min (n - 1 - a.1) (n - 1 - a.2))

-- [Claude] distance from a cell to the nearest corner of the grid
def cdist (n : ℕ) (a : ℕ × ℕ) : ℕ := min a.1 (n - 1 - a.1) + min a.2 (n - 1 - a.2)

-- [Claude]
def IsCornerCell (n : ℕ) (a : ℕ × ℕ) : Prop := (a.1 = 0 ∨ a.1 = n - 1) ∧ (a.2 = 0 ∨ a.2 = n - 1)

-- [Claude] the number of in-bounds neighbours of a cell
def deg (n : ℕ) (a : ℕ × ℕ) : ℕ :=
  (if a.1 + 1 < n then 1 else 0) + (if 0 < a.1 then 1 else 0) +
  (if a.2 + 1 < n then 1 else 0) + (if 0 < a.2 then 1 else 0)

-- [Claude]
theorem edist_le (n : ℕ) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n) :
    edist n a ≤ (n - 1) / 2 := by
  unfold edist; omega

-- [Claude]
theorem cdist_le (n : ℕ) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n) :
    cdist n a ≤ 2 * ((n - 1) / 2) := by
  unfold cdist; omega

-- [Claude] a cell of maximal edge distance has maximal corner distance
theorem cdist_of_edist (n : ℕ) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n)
    (h : edist n a = (n - 1) / 2) : cdist n a = 2 * ((n - 1) / 2) := by
  unfold edist at h; unfold cdist; omega

-- [Claude]
theorem cdist_le_mdist (n : ℕ) (a b : ℕ × ℕ) (hb : IsCornerCell n b) :
    cdist n a ≤ mdist a b := by
  unfold cdist mdist; unfold IsCornerCell at hb; omega

-- [Claude] the corner nearest to `a`
def nearCorner (n : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (if a.1 ≤ n - 1 - a.1 then 0 else n - 1, if a.2 ≤ n - 1 - a.2 then 0 else n - 1)

-- [Claude]
theorem nearCorner_spec (n : ℕ) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n) :
    IsCornerCell n (nearCorner n a) ∧ (nearCorner n a).1 < n ∧ (nearCorner n a).2 < n ∧
      mdist a (nearCorner n a) = cdist n a := by
  unfold IsCornerCell nearCorner mdist cdist
  split_ifs <;> simp <;> omega

-- [Claude] edge distance changes by at most one between neighbours
theorem edist_le_of_gridNb (n : ℕ) (a b : ℕ × ℕ) (ha1 : a.1 < n) (ha2 : a.2 < n)
    (hb1 : b.1 < n) (hb2 : b.2 < n) (h : gridNb a b) : edist n a ≤ edist n b + 1 := by
  unfold edist; unfold gridNb at h; omega

-- [Claude] `2 ≤ n`: a cell has exactly 2 neighbours iff it is a corner
theorem deg_eq_two_iff (n : ℕ) (hn : 2 ≤ n) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n) :
    deg n a = 2 ↔ IsCornerCell n a := by
  unfold deg IsCornerCell
  split_ifs <;> omega

-- [Claude] a cell has fewer than 4 neighbours iff it is on the edge
theorem deg_lt_four_iff (n : ℕ) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n) :
    deg n a < 4 ↔ edist n a = 0 := by
  unfold deg edist
  split_ifs <;> omega

/-! ## 2. Neighbour counts (Claude-generated)

The number of neighbours of a node is the number of in-bounds neighbouring
cells, `deg n (coord v)`. -/

-- [Claude] edges of the graph, as the spec writes them
abbrev Adj (adj : AdjMap) (u v : String) : Prop := v ∈ adj.getD u ∅

-- [Claude]
theorem nodup_toList (hs : HashSet String) : hs.toList.Nodup :=
  HashSet.distinct_toList.imp (fun h => by simpa using h)

-- [Claude] an in-bounds neighbouring cell
def NbCell (n : ℕ) (a q : ℕ × ℕ) : Prop := q.1 < n ∧ q.2 < n ∧ gridNb a q

-- [Claude]
instance (n : ℕ) (a q : ℕ × ℕ) : Decidable (NbCell n a q) := by unfold NbCell; infer_instance

-- [Claude] the four candidate neighbouring cells
def cands (a : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(a.1 + 1, a.2), (a.1 - 1, a.2), (a.1, a.2 + 1), (a.1, a.2 - 1)]

-- [Claude]
theorem mem_filter_cands (n : ℕ) (a q : ℕ × ℕ) :
    q ∈ (cands a).filter (fun q => decide (NbCell n a q)) ↔ NbCell n a q := by
  simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  obtain ⟨-, -, h⟩ := h
  obtain ⟨q1, q2⟩ := q
  unfold gridNb at h
  simp only [cands, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
  omega

-- [Claude]
theorem nodup_filter_cands (n : ℕ) (a : ℕ × ℕ) :
    ((cands a).filter (fun q => decide (NbCell n a q))).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_filter]
  simp only [cands, NbCell, gridNb, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, decide_eq_true_eq, ne_eq, Prod.mk.injEq,
    List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  omega

-- [Claude]
theorem length_filter_cands (n : ℕ) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n) :
    ((cands a).filter (fun q => decide (NbCell n a q))).length = deg n a := by
  have e1 : NbCell n a (a.1 + 1, a.2) ↔ a.1 + 1 < n := by unfold NbCell gridNb; simp; omega
  have e2 : NbCell n a (a.1 - 1, a.2) ↔ 0 < a.1 := by unfold NbCell gridNb; simp; omega
  have e3 : NbCell n a (a.1, a.2 + 1) ↔ a.2 + 1 < n := by unfold NbCell gridNb; simp; omega
  have e4 : NbCell n a (a.1, a.2 - 1) ↔ 0 < a.2 := by unfold NbCell gridNb; simp; omega
  simp only [cands, List.filter_cons, List.filter_nil, e1, e2, e3, e4, deg]
  split_ifs <;> simp_all

-- [Claude] a set of strings with no more distinct members than a list
theorem size_le_of_subset (s : HashSet String) (l : List String) (h : ∀ x ∈ s, x ∈ l) :
    s.size ≤ l.length := by
  rw [← HashSet.length_toList]
  exact ((nodup_toList s).subperm (fun x hx => h x (HashSet.mem_toList.1 hx))).length_le

-- [Claude] the neighbour set of `v` has `deg` elements
theorem size_nbrs {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} (g : GridData adj n coord)
    {v : String} (hv : v ∈ adj) : (adj.getD v ∅).size = deg n (coord v) := by
  obtain ⟨h1, h2⟩ := g.bound v hv
  rw [← length_filter_cands n (coord v) h1 h2, ← HashSet.length_toList,
    ← List.length_map (f := coord)]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup _ (nodup_filter_cands n (coord v))]
  · intro q
    rw [mem_filter_cands, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [HashSet.mem_toList] at hx
      obtain ⟨-, hx', hnb⟩ := (g.adj_iff v x).1 hx
      exact ⟨(g.bound x hx').1, (g.bound x hx').2, hnb⟩
    · rintro ⟨hq1, hq2, hnb⟩
      obtain ⟨x, hx, hxq⟩ := g.surj q.1 hq1 q.2 hq2
      refine ⟨x, HashSet.mem_toList.2 ((g.adj_iff v x).2 ⟨hv, hx, ?_⟩), by simp [hxq]⟩
      simpa [hxq] using hnb
  · apply (nodup_toList _).map_on
    intro x hx y hy hxy
    rw [HashSet.mem_toList] at hx hy
    exact g.inj x ((g.adj_iff v x).1 hx).2.1 y ((g.adj_iff v y).1 hy).2.1 hxy

-- [Claude] a node outside the map has no neighbours
theorem size_nbrs_of_not_mem {adj : AdjMap} {v : String} (hv : v ∉ adj) :
    (adj.getD v ∅).size = 0 := by
  rw [HashMap.getD_eq_fallback hv]; rfl

-- [Claude] the spec's corners are the nodes in corner cells
theorem isCorner_iff {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} (g : GridData adj n coord)
    (hn : 2 ≤ n) (v : String) : isCorner adj v ↔ v ∈ adj ∧ IsCornerCell n (coord v) := by
  unfold isCorner
  by_cases hv : v ∈ adj
  · obtain ⟨h1, h2⟩ := g.bound v hv
    rw [size_nbrs g hv, deg_eq_two_iff n hn _ h1 h2]
    simp [hv]
  · simp [size_nbrs_of_not_mem hv, hv]

/-! ## 3. Paths and walks (Claude-generated) -/

-- [Claude] the spec's index-based `isPath`, as a chain
theorem isPath_iff (adj : AdjMap) (p : List String) :
    isPath adj p ↔ p ≠ [] ∧ p.IsChain (Adj adj) := by
  rw [List.isChain_iff_getElem]
  unfold isPath
  by_cases h : p.length > 0
  · simp only [h, dite_true, List.ne_nil_of_length_pos h, ne_eq, not_false_eq_true, true_and]
  · simp only [h, dite_false, false_iff, not_and]
    intro hne; exact absurd (List.length_pos_of_ne_nil hne) h

-- [Claude]
theorem canReachCornerIn_iff (adj : AdjMap) (s : String) (d : ℕ) :
    canReachCornerIn adj s d ↔ ∃ (p : List String) (c : String), p.IsChain (Adj adj) ∧ p.length = d + 1 ∧
      p.head? = some s ∧ p.getLast? = some c ∧ isCorner adj c := by
  unfold canReachCornerIn
  simp only [isPath_iff]
  constructor
  · rintro ⟨p, ⟨-, hc⟩, hlen, c, hl, hcor, hh⟩
    exact ⟨p, c, hc, hlen.symm, hh, hl, hcor⟩
  · rintro ⟨p, c, hc, hlen, hh, hl, hcor⟩
    refine ⟨p, ⟨?_, hc⟩, hlen.symm, c, hl, hcor, hh⟩
    rintro rfl; simp at hh

-- [Claude] a walk is at least as long as the Manhattan distance between its ends
theorem mdist_le_length {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} (g : GridData adj n coord) :
    ∀ (p : List String) (u w : String), p.IsChain (Adj adj) → p.head? = some u →
      p.getLast? = some w → mdist (coord u) (coord w) + 1 ≤ p.length
  | [], _, _, _, h, _ => by simp at h
  | [x], u, w, _, hu, hw => by
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hu hw
      subst hu; subst hw; simp [mdist]
  | x :: y :: l, u, w, hc, hu, hw => by
      rw [List.isChain_cons_cons] at hc
      simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
      have ih := mdist_le_length g (y :: l) y w hc.2 rfl
        (by rw [List.getLast?_cons_cons] at hw; exact hw)
      have hnb := ((g.adj_iff x y).1 hc.1).2.2
      simp only [List.length_cons] at ih ⊢
      unfold mdist at ih ⊢; unfold gridNb at hnb; omega

-- [Claude] from any node there is a walk of Manhattan length to any in-bounds cell
theorem exists_walk {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} (g : GridData adj n coord) :
    ∀ (k : ℕ) (u : String), u ∈ adj → ∀ t : ℕ × ℕ, t.1 < n → t.2 < n → mdist (coord u) t = k →
      ∃ (p : List String) (w : String), p.IsChain (Adj adj) ∧ p.head? = some u ∧ p.getLast? = some w ∧ w ∈ adj ∧
        coord w = t ∧ p.length = k + 1
  | 0, u, hu, t, _, _, hd => by
      refine ⟨[u], u, by simp, rfl, rfl, hu, ?_, rfl⟩
      unfold mdist at hd; ext <;> omega
  | k + 1, u, hu, t, ht1, ht2, hd => by
      have hb := g.bound u hu
      obtain ⟨q, hq1, hq2, hnb, hqd⟩ : ∃ q : ℕ × ℕ, q.1 < n ∧ q.2 < n ∧ gridNb (coord u) q ∧
          mdist q t = k := by
        unfold mdist at hd
        by_cases c1 : (coord u).1 < t.1
        · exact ⟨((coord u).1 + 1, (coord u).2), by simp; omega, by simp; omega,
            by unfold gridNb; simp, by unfold mdist; simp; omega⟩
        by_cases c2 : t.1 < (coord u).1
        · exact ⟨((coord u).1 - 1, (coord u).2), by simp; omega, by simp; omega,
            by unfold gridNb; simp; omega, by unfold mdist; simp; omega⟩
        by_cases c3 : (coord u).2 < t.2
        · exact ⟨((coord u).1, (coord u).2 + 1), by simp; omega, by simp; omega,
            by unfold gridNb; simp, by unfold mdist; simp; omega⟩
        · exact ⟨((coord u).1, (coord u).2 - 1), by simp; omega, by simp; omega,
            by unfold gridNb; simp; omega, by unfold mdist; simp; omega⟩
      obtain ⟨v, hv, hvq⟩ := g.surj q.1 hq1 q.2 hq2
      have huv : Adj adj u v := (g.adj_iff u v).2 ⟨hu, hv, by simpa [hvq] using hnb⟩
      obtain ⟨p, w, hc, hh, hl, hw, hwt, hlen⟩ :=
        exists_walk g k v hv t ht1 ht2 (by simpa [hvq] using hqd)
      match p, hh with
      | v' :: rest, hh =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        refine ⟨u :: v' :: rest, w, hc.cons_cons huv, rfl, ?_, hw, hwt, ?_⟩
        · rw [List.getLast?_cons_cons]; exact hl
        · simp only [List.length_cons] at hlen ⊢; omega

/-! ## 4. Distance to the nearest corner, and `isCenter` (Claude-generated) -/

section corner
variable {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ}

-- [Claude] every node can reach a corner in `cdist` steps
theorem canReach_cdist (g : GridData adj n coord) (hn : 2 ≤ n) {v : String} (hv : v ∈ adj) :
    canReachCornerIn adj v (cdist n (coord v)) := by
  obtain ⟨h1, h2⟩ := g.bound v hv
  obtain ⟨hc, hc1, hc2, hd⟩ := nearCorner_spec n (coord v) h1 h2
  obtain ⟨p, w, hch, hh, hl, hw, hwt, hlen⟩ := exists_walk g _ v hv _ hc1 hc2 hd
  rw [canReachCornerIn_iff]
  exact ⟨p, w, hch, hlen, hh, hl, (isCorner_iff g hn w).2 ⟨hw, hwt ▸ hc⟩⟩

-- [Claude] a node that can reach a corner in `d` steps is in the grid, with `cdist ≤ d`
theorem cdist_le_of_canReach (g : GridData adj n coord) (hn : 2 ≤ n) {v : String} {d : ℕ}
    (h : canReachCornerIn adj v d) : v ∈ adj ∧ cdist n (coord v) ≤ d := by
  rw [canReachCornerIn_iff] at h
  obtain ⟨p, c, hch, hlen, hh, hl, hcor⟩ := h
  obtain ⟨hc, hcc⟩ := (isCorner_iff g hn c).1 hcor
  have hm := mdist_le_length g p v c hch hh hl
  refine ⟨?_, by have := cdist_le_mdist n (coord v) (coord c) hcc; omega⟩
  match p, hh, hch, hl with
  | [x], hh, _, hl =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    rw [← hh, hl]; exact hc
  | x :: y :: l, hh, hch, _ =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    exact ((g.adj_iff x y).1 (List.isChain_cons_cons.1 hch).1).1

-- [Claude] a node of maximal edge distance is a center
theorem isCenter_of_edist (g : GridData adj n coord) (hn : 2 ≤ n) {v : String} (hv : v ∈ adj)
    (he : edist n (coord v) = (n - 1) / 2) : isCenter adj v := by
  obtain ⟨h1, h2⟩ := g.bound v hv
  have hcd := cdist_of_edist n _ h1 h2 he
  refine ⟨2 * ((n - 1) / 2), ⟨?_, ?_⟩, ?_⟩
  · rw [← hcd]; exact canReach_cdist g hn hv
  · rintro ⟨d2, hlt, hr⟩
    have := (cdist_le_of_canReach g hn hr).2; omega
  · rintro s2 d2 hgt ⟨hr, hmin⟩
    have hs2 := (cdist_le_of_canReach g hn hr).1
    obtain ⟨b1, b2⟩ := g.bound s2 hs2
    exact hmin ⟨_, by have := cdist_le n _ b1 b2; omega, canReach_cdist g hn hs2⟩

end corner

/-! ## 5. `getTiers` is a breadth-first search inward from the edge (Claude-generated) -/

-- [Claude]
theorem edist_le_of_gridNb' (n : ℕ) (a b : ℕ × ℕ) (ha1 : a.1 < n) (ha2 : a.2 < n)
    (hb1 : b.1 < n) (hb2 : b.2 < n) (h : gridNb a b) : edist n b ≤ edist n a + 1 := by
  unfold edist; unfold gridNb at h; omega

-- [Claude] an inner cell has a neighbour one step closer to the edge
theorem exists_outer_nb (n : ℕ) (a : ℕ × ℕ) (h1 : a.1 < n) (h2 : a.2 < n)
    (h : 0 < edist n a) : ∃ q : ℕ × ℕ, q.1 < n ∧ q.2 < n ∧ gridNb q a ∧ edist n q + 1 = edist n a := by
  unfold edist at h
  by_cases c1 : a.1 = edist n a
  · refine ⟨(a.1 - 1, a.2), by simp; omega, by simp; omega, by unfold gridNb; simp; omega, ?_⟩
    unfold edist at c1 ⊢; simp; omega
  by_cases c2 : a.2 = edist n a
  · refine ⟨(a.1, a.2 - 1), by simp; omega, by simp; omega, by unfold gridNb; simp; omega, ?_⟩
    unfold edist at c1 c2 ⊢; simp; omega
  by_cases c3 : n - 1 - a.1 = edist n a
  · refine ⟨(a.1 + 1, a.2), by simp; unfold edist at c3; omega, by simp; omega,
      by unfold gridNb; simp, ?_⟩
    unfold edist at c1 c2 c3 ⊢; simp; omega
  · refine ⟨(a.1, a.2 + 1), by simp; omega, by simp; unfold edist at c1 c2 c3; omega,
      by unfold gridNb; simp, ?_⟩
    unfold edist at c1 c2 c3 ⊢; simp; omega

-- [Claude]
theorem size_pos_of_mem {s : HashSet String} {x : String} (h : x ∈ s) : 0 < s.size := by
  rw [← HashSet.length_toList]; exact List.length_pos_of_mem (HashSet.mem_toList.2 h)

-- [Claude]
theorem mem_foldl_union (L : List (HashSet String)) (acc : HashSet String) (x : String) :
    x ∈ L.foldl (fun acc hs => acc.union hs) acc ↔ x ∈ acc ∨ ∃ hs ∈ L, x ∈ hs := by
  induction L generalizing acc with
  | nil => simp
  | cons h t ih =>
    rw [List.foldl_cons, ih]
    have : x ∈ acc.union h ↔ x ∈ acc ∨ x ∈ h := by
      show x ∈ acc ∪ h ↔ _
      simp only [HashSet.mem_iff_contains, HashSet.mem_union_iff]
    rw [this]; simp only [List.mem_cons, exists_eq_or_imp]; tauto

-- [Claude]
theorem mem_getUnmarkedNeighbors (adj : AdjMap) (cur : List String) (unmarked : HashSet String)
    (x : String) : x ∈ getUnmarkedNeighbors adj cur unmarked ↔
      x ∈ unmarked ∧ ∃ u ∈ cur, x ∈ adj.getD u ∅ := by
  unfold getUnmarkedNeighbors
  simp only [HashSet.mem_toList, HashSet.mem_filter, mem_foldl_union, List.mem_filterMap]
  constructor
  · rintro ⟨hx, hc⟩
    rw [HashSet.get_eq] at hc
    refine ⟨HashSet.mem_iff_contains.2 hc, ?_⟩
    rcases hx with hx | ⟨hs, ⟨u, hu, hus⟩, hxs⟩
    · simp at hx
    · exact ⟨u, hu, by rw [HashMap.getD_eq_getD_getElem?, hus]; exact hxs⟩
  · rintro ⟨hx, u, hu, hxu⟩
    rw [HashMap.getD_eq_getD_getElem?] at hxu
    cases hau : adj[u]? with
    | none => rw [hau] at hxu; simp at hxu
    | some hs =>
      rw [hau] at hxu
      have hmem : x ∈ ({} : HashSet String) ∨ ∃ hs ∈ cur.filterMap (adj[·]?), x ∈ hs :=
        Or.inr ⟨hs, List.mem_filterMap.2 ⟨u, hu, hau⟩, hxu⟩
      simp only [List.mem_filterMap] at hmem
      refine ⟨hmem, ?_⟩
      rw [HashSet.get_eq]; exact HashSet.mem_iff_contains.1 hx

section bfs
variable {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ}

-- [Claude] the tier after the nodes at edge distance `k` is the nodes at distance `k + 1`
theorem next_tier (g : GridData adj n coord) {T : List String} {unmarked : HashSet String} {k : ℕ}
    (hT : ∀ v, v ∈ T ↔ v ∈ adj ∧ edist n (coord v) = k)
    (hU : ∀ v, v ∈ unmarked ↔ v ∈ adj ∧ k < edist n (coord v)) (v : String) :
    v ∈ getUnmarkedNeighbors adj T unmarked ↔ v ∈ adj ∧ edist n (coord v) = k + 1 := by
  rw [mem_getUnmarkedNeighbors, hU]
  constructor
  · rintro ⟨⟨hv, hk⟩, u, hu, huv⟩
    obtain ⟨hu', -, hnb⟩ := (g.adj_iff u v).1 huv
    have := edist_le_of_gridNb' n _ _ (g.bound u hu').1 (g.bound u hu').2
      (g.bound v hv).1 (g.bound v hv).2 hnb
    have := ((hT u).1 hu).2
    exact ⟨hv, by omega⟩
  · rintro ⟨hv, hk⟩
    obtain ⟨b1, b2⟩ := g.bound v hv
    obtain ⟨q, hq1, hq2, hnb, hq⟩ := exists_outer_nb n (coord v) b1 b2 (by omega)
    obtain ⟨u, hu, huq⟩ := g.surj q.1 hq1 q.2 hq2
    have huq' : coord u = q := by simp [huq]
    refine ⟨⟨hv, by omega⟩, u, (hT u).2 ⟨hu, by rw [huq']; omega⟩, ?_⟩
    exact (g.adj_iff u v).2 ⟨hu, hv, by rw [huq']; exact hnb⟩

-- [Claude] loop invariant: the last tier is edge distance `k`, `unmarked` is everything further in
theorem getTiers_spec (g : GridData adj n coord) (hn : 2 ≤ n) :
    ∀ (unmarked : HashSet String) (tiers : List (List String)) (k : ℕ), k ≤ (n - 1) / 2 →
      (∀ v, v ∈ tiers[tiers.length - 1]! ↔ v ∈ adj ∧ edist n (coord v) = k) →
      (∀ v, v ∈ unmarked ↔ v ∈ adj ∧ k < edist n (coord v)) →
      ∀ v, v ∈ (getTiers adj unmarked tiers)[(getTiers adj unmarked tiers).length - 1]! ↔
        v ∈ adj ∧ edist n (coord v) = (n - 1) / 2 := by
  intro unmarked
  induction hN : unmarked.size using Nat.strong_induction_on generalizing unmarked with
  | _ N ih =>
  intro tiers k hk hT hU
  have hNext := next_tier g hT hU
  have hNextSet : ∀ v, v ∈ HashSet.ofList (getUnmarkedNeighbors adj tiers[tiers.length - 1]! unmarked)
      ↔ v ∈ adj ∧ edist n (coord v) = k + 1 := by
    intro v; rw [← hNext]; simp [HashSet.mem_ofList]
  rw [getTiers]
  split
  · rename_i hlt
    -- the next tier is nonempty, so `k + 1 ≤ (n - 1) / 2`
    have hk' : k + 1 ≤ (n - 1) / 2 := by
      by_contra hc
      apply absurd hlt
      rw [_root_.not_lt]
      show unmarked.size ≤ (unmarked \ _).size
      rw [HashSet.size_diff_eq_size_left]
      intro a _ ha
      obtain ⟨ha', hea⟩ := (hNextSet a).1 ha
      have := edist_le n (coord a) (g.bound a ha').1 (g.bound a ha').2
      omega
    refine ih _ (hN ▸ hlt) _ rfl _ (k + 1) hk' ?_ ?_
    · intro v; simpa using hNext v
    · intro v
      show v ∈ unmarked \ _ ↔ _
      rw [HashSet.mem_diff_iff, hU, hNextSet]
      by_cases hv : v ∈ adj
      · simp only [hv, true_and]; omega
      · simp [hv]
  · rename_i hge
    -- no node at edge distance `k + 1`, so `k` is the maximum
    have hkm : k = (n - 1) / 2 := by
      by_contra hc
      obtain ⟨w, hw, hwc⟩ := g.surj (k + 1) (by omega) (k + 1) (by omega)
      have hew : edist n (coord w) = k + 1 := by rw [hwc]; unfold edist; simp; omega
      apply hge
      have hwI : w ∈ unmarked ∩ HashSet.ofList (getUnmarkedNeighbors adj tiers[tiers.length - 1]! unmarked) := by
        rw [HashSet.mem_iff_contains, HashSet.mem_inter_iff, ← HashSet.mem_iff_contains,
          ← HashSet.mem_iff_contains, hU, hNextSet]
        exact ⟨⟨hw, by omega⟩, hw, hew⟩
      have h1 := size_pos_of_mem hwI
      have h2 := HashSet.size_diff_add_size_inter_eq_size_left (m₁ := unmarked)
        (m₂ := HashSet.ofList (getUnmarkedNeighbors adj tiers[tiers.length - 1]! unmarked))
      show (unmarked \ _).size < unmarked.size
      omega
    subst hkm; exact hT

-- [Claude] `part1` returns (the name of) a node of maximal edge distance
theorem part1_spec (g : GridData adj n coord) (hn : 2 ≤ n) :
    ∃ v, v ∈ adj ∧ edist n (coord v) = (n - 1) / 2 ∧ part1 adj = v.toNat! := by
  -- the edge nodes are the nodes with fewer than 4 neighbours
  have hE : ∀ v, v ∈ (adj.filter (fun _ v => decide (v.size < 4))).keys ↔
      v ∈ adj ∧ edist n (coord v) = 0 := by
    intro v
    rw [HashMap.mem_keys, HashMap.mem_filter]
    constructor
    · rintro ⟨hv, hs⟩
      obtain ⟨b1, b2⟩ := g.bound v hv
      have : (adj.getD v ∅).size < 4 := by
        rw [HashMap.getD_eq_getD_getElem?, HashMap.getElem?_eq_some_getElem hv]; simpa using hs
      rw [size_nbrs g hv, deg_lt_four_iff n _ b1 b2] at this
      exact ⟨hv, this⟩
    · rintro ⟨hv, he⟩
      obtain ⟨b1, b2⟩ := g.bound v hv
      refine ⟨hv, ?_⟩
      have : (adj.getD v ∅).size < 4 := by rw [size_nbrs g hv, deg_lt_four_iff n _ b1 b2]; exact he
      rw [HashMap.getD_eq_getD_getElem?, HashMap.getElem?_eq_some_getElem hv] at this
      simpa using this
  have hU : ∀ v, v ∈ (HashSet.ofList adj.keys).diff
      (HashSet.ofList (adj.filter (fun _ v => decide (v.size < 4))).keys) ↔
      v ∈ adj ∧ 0 < edist n (coord v) := by
    intro v
    show v ∈ HashSet.ofList adj.keys \ _ ↔ _
    rw [HashSet.mem_diff_iff]
    simp only [HashSet.mem_ofList, List.contains_iff_mem, HashMap.mem_keys]
    rw [← HashMap.mem_keys (m := HashMap.filter _ _), hE]
    by_cases hv : v ∈ adj
    · simp only [hv, true_and]; omega
    · simp [hv]
  have hT := getTiers_spec g hn _ [(adj.filter (fun _ v => decide (v.size < 4))).keys] 0
    (Nat.zero_le _) (by simpa using hE) hU
  -- a central cell exists, so the last tier is nonempty
  obtain ⟨c, hc, hcc⟩ := g.surj ((n - 1) / 2) (by omega) ((n - 1) / 2) (by omega)
  have hcT := (hT c).2 ⟨hc, by rw [hcc]; unfold edist; simp; omega⟩
  have hpos := List.length_pos_of_mem hcT
  have hmem := (hT _).1 (List.getElem_mem hpos)
  rw [← getElem!_pos] at hmem
  exact ⟨_, hmem.1, hmem.2, rfl⟩

end bfs

/-! ## 6. Main theorem (Claude-generated) -/

-- [Claude] on a square grid (side at least 2) whose node names are numerals,
-- `part1` returns a center node
theorem Part1IsValid (adj : AdjMap) (n : ℕ) (hn : 2 ≤ n) (hgrid : IsSquareGrid adj n)
    (hnames : ∀ s ∈ adj, toString s.toNat! = s) : part1Spec adj (part1 adj) := by
  obtain ⟨coord, g⟩ := hgrid
  obtain ⟨v, hv, he, hp⟩ := part1_spec g hn
  unfold part1Spec
  rw [hp, hnames v hv]
  exact isCenter_of_edist g hn hv he

/-! # Part 2

Main results:
* `buildPositions_spec`: after a change of grid coordinates, `buildPositions`
  places every node at its grid cell.
* `rigid`: any layout satisfying `posMapIsGrid` is the grid, rotated or
  reflected and then shifted.
* `Part2IsValid`: if the puzzle has an axis-aligned solution, `part2` satisfies
  `part2Spec`, and every `p` satisfying `part2Spec` (with any matrix) equals it.
-/

/-! ## 7. Positions and matrices (Claude-generated) -/

-- [Claude] a grid cell as a `Pos`
def toPos (a : ℕ × ℕ) : Pos := ((a.1 : ℤ), (a.2 : ℤ))

-- [Claude]
@[simp] theorem toPos_fst (a : ℕ × ℕ) : (toPos a).1 = a.1 := rfl
-- [Claude]
@[simp] theorem toPos_snd (a : ℕ × ℕ) : (toPos a).2 = a.2 := rfl

-- [Claude] the user's `Add`, `Sub` and `HMul` instances, componentwise
@[simp] theorem pos_add_fst (a b : Pos) : (a + b).1 = a.1 + b.1 := rfl
-- [Claude]
@[simp] theorem pos_add_snd (a b : Pos) : (a + b).2 = a.2 + b.2 := rfl
-- [Claude]
@[simp] theorem pos_sub_fst (a b : Pos) : (a - b).1 = a.1 - b.1 := rfl
-- [Claude]
@[simp] theorem pos_sub_snd (a b : Pos) : (a - b).2 = a.2 - b.2 := rfl
-- [Claude]
@[simp] theorem mat_mul_fst (M : Matrix) (p : Pos) : (M * p).1 = M.a * p.1 + M.b * p.2 := rfl
-- [Claude]
@[simp] theorem mat_mul_snd (M : Matrix) (p : Pos) : (M * p).2 = M.c * p.1 + M.d * p.2 := rfl

-- [Claude]
theorem mat_mul_def (X Y : Matrix) : X * Y =
    ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d, X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩ :=
  rfl

-- [Claude]
deriving instance DecidableEq for Matrix

-- [Claude] the 8 rotations and reflections, in the order `allFlipsAndRotations` builds them
def symmetries : List Matrix :=
  [⟨1, 0, 0, 1⟩, ⟨0, -1, 1, 0⟩, ⟨-1, 0, 0, -1⟩, ⟨0, 1, -1, 0⟩,
   ⟨1, 0, 0, -1⟩, ⟨0, -1, -1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩]

-- [Claude] the symmetries are closed under multiplication
theorem mul_mem_symmetries : ∀ M ∈ symmetries, ∀ A ∈ symmetries, M * A ∈ symmetries := by
  decide

-- [Claude] applying a product of matrices
theorem mat_mul_mul (M A : Matrix) (p : Pos) : (M * A) * p = M * (A * p) := by
  ext <;> simp [mat_mul_def] <;> ring

-- [Claude]
theorem mat_mul_add (M : Matrix) (p q : Pos) : M * (p + q) = M * p + M * q := by
  ext <;> simp <;> ring

-- [Claude] the layout transformed by `X`, as `allFlipsAndRotations` builds it
def mapPos (X : Matrix) (pos : PosMap) : PosMap :=
  pos.fold (fun acc state p => acc.insert state (X * p)) {}

-- [Claude]
theorem allFlipsAndRotations_eq (pos : PosMap) :
    allFlipsAndRotations pos = symmetries.map (fun X => mapPos X pos) := by
  rfl

-- [Claude]
theorem foldl_insert_of_not_mem (X : Matrix) (k : String) :
    ∀ (l : List (String × Pos)) (acc : PosMap), k ∉ l.map Prod.fst →
      (l.foldl (fun acc b => acc.insert b.1 (X * b.2)) acc)[k]? = acc[k]?
  | [], _, _ => rfl
  | b :: t, acc, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, foldl_insert_of_not_mem X k t _ h.2, HashMap.getElem?_insert]
    simp [Ne.symm h.1]

-- [Claude]
theorem foldl_insert_of_mem (X : Matrix) (k : String) (p : Pos) :
    ∀ (l : List (String × Pos)) (acc : PosMap), l.Pairwise (fun a b => (a.1 == b.1) = false) →
      (k, p) ∈ l → (l.foldl (fun acc b => acc.insert b.1 (X * b.2)) acc)[k]? = some (X * p)
  | [], _, _, h => by simp at h
  | b :: t, acc, hd, h => by
    rw [List.pairwise_cons] at hd
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h
      rw [foldl_insert_of_not_mem X k t _ ?_, HashMap.getElem?_insert_self]
      intro hk
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      have := hd.1 c hc
      simp at this
    · exact foldl_insert_of_mem X k p t _ hd.2 h

-- [Claude] looking up a key in the transformed layout
theorem mapPos_getElem? (X : Matrix) (pos : PosMap) (k : String) :
    (mapPos X pos)[k]? = pos[k]?.map (fun p : Pos => X * p) := by
  unfold mapPos
  rw [HashMap.fold_eq_foldl_toList]
  cases hk : pos[k]? with
  | some p =>
    exact foldl_insert_of_mem X k p _ _ HashMap.distinct_keys_toList
      (HashMap.mem_toList_iff_getElem?_eq_some.2 hk)
  | none =>
    rw [foldl_insert_of_not_mem]
    · simp
    · intro hm
      obtain ⟨⟨k', p⟩, hp, rfl⟩ := List.mem_map.1 hm
      rw [HashMap.mem_toList_iff_getElem?_eq_some] at hp
      simp [hp] at hk

/-! ## 8. Changing grid coordinates (Claude-generated)

Rotating or reflecting the grid gives another valid `GridData`. We use this to
put the starting corner at `(0, 0)`, its first neighbour at `(0, 1)` and its
second at `(1, 0)`, which is exactly how `buildPositions` lays them out. -/

-- [Claude] a symmetry of the `n × n` grid of cells
structure GridSym (n : ℕ) (T : ℕ × ℕ → ℕ × ℕ) : Prop where
  bound : ∀ a : ℕ × ℕ, a.1 < n → a.2 < n → (T a).1 < n ∧ (T a).2 < n
  inj : ∀ a b : ℕ × ℕ, a.1 < n → a.2 < n → b.1 < n → b.2 < n → T a = T b → a = b
  surj : ∀ b : ℕ × ℕ, b.1 < n → b.2 < n → ∃ a : ℕ × ℕ, a.1 < n ∧ a.2 < n ∧ T a = b
  nb : ∀ a b : ℕ × ℕ, a.1 < n → a.2 < n → b.1 < n → b.2 < n → (gridNb (T a) (T b) ↔ gridNb a b)

-- [Claude]
theorem GridData.comp {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} {T : ℕ × ℕ → ℕ × ℕ}
    (g : GridData adj n coord) (hT : GridSym n T) : GridData adj n (T ∘ coord) where
  bound s hs := hT.bound _ (g.bound s hs).1 (g.bound s hs).2
  inj s hs t ht h := g.inj s hs t ht
    (hT.inj _ _ (g.bound s hs).1 (g.bound s hs).2 (g.bound t ht).1 (g.bound t ht).2 h)
  surj r hr c hc := by
    obtain ⟨a, ha1, ha2, hTa⟩ := hT.surj (r, c) hr hc
    obtain ⟨s, hs, hsa⟩ := g.surj a.1 ha1 a.2 ha2
    exact ⟨s, hs, by simp only [Function.comp_apply, hsa, Prod.mk.eta, hTa]⟩
  adj_iff u v := by
    rw [g.adj_iff]
    constructor
    · rintro ⟨hu, hv, h⟩
      exact ⟨hu, hv, (hT.nb _ _ (g.bound u hu).1 (g.bound u hu).2 (g.bound v hv).1
        (g.bound v hv).2).2 h⟩
    · rintro ⟨hu, hv, h⟩
      exact ⟨hu, hv, (hT.nb _ _ (g.bound u hu).1 (g.bound u hu).2 (g.bound v hv).1
        (g.bound v hv).2).1 h⟩

-- [Claude]
def flip1 (n : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (n - 1 - a.1, a.2)
-- [Claude]
def flip2 (n : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (a.1, n - 1 - a.2)
-- [Claude]
def swapCell (a : ℕ × ℕ) : ℕ × ℕ := (a.2, a.1)

-- [Claude]
theorem gridSym_flip1 (n : ℕ) : GridSym n (flip1 n) where
  bound a h1 h2 := by simp only [flip1]; omega
  inj a b h1 h2 h3 h4 h := by simp only [flip1, Prod.mk.injEq] at h; ext <;> omega
  surj b h1 h2 := ⟨(n - 1 - b.1, b.2), by simp only; omega, h2,
    Prod.ext (by simp only [flip1]; omega) rfl⟩
  nb a b h1 h2 h3 h4 := by simp only [flip1, gridNb]; omega

-- [Claude]
theorem gridSym_flip2 (n : ℕ) : GridSym n (flip2 n) where
  bound a h1 h2 := by simp only [flip2]; omega
  inj a b h1 h2 h3 h4 h := by simp only [flip2, Prod.mk.injEq] at h; ext <;> omega
  surj b h1 h2 := ⟨(b.1, n - 1 - b.2), h1, by simp only; omega,
    Prod.ext rfl (by simp only [flip2]; omega)⟩
  nb a b h1 h2 h3 h4 := by simp only [flip2, gridNb]; omega

-- [Claude]
theorem gridSym_swap (n : ℕ) : GridSym n swapCell where
  bound a h1 h2 := ⟨h2, h1⟩
  inj a b h1 h2 h3 h4 h := by simp only [swapCell, Prod.mk.injEq] at h; ext <;> omega
  surj b h1 h2 := ⟨(b.2, b.1), h2, h1, rfl⟩
  nb a b h1 h2 h3 h4 := by simp only [swapCell, gridNb]; omega

-- [Claude] the neighbours of the cell `(0, 0)`
theorem nb_origin {c : ℕ × ℕ} (h : gridNb (0, 0) c) : c = (0, 1) ∨ c = (1, 0) := by
  obtain ⟨c1, c2⟩ := c
  unfold gridNb at h
  simp only [Prod.mk.injEq] at h ⊢
  omega

-- [Claude] choose coordinates with the corner `c0` at `(0, 0)`, `u0` at `(0, 1)`, `u1` at `(1, 0)`
theorem recoord {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} (g : GridData adj n coord)
    {c0 u0 u1 : String} (hc0 : c0 ∈ adj) (hcorner : IsCornerCell n (coord c0))
    (hu0 : u0 ∈ adj.getD c0 ∅) (hu1 : u1 ∈ adj.getD c0 ∅) (hne : u0 ≠ u1) :
    ∃ coord', GridData adj n coord' ∧ coord' c0 = (0, 0) ∧ coord' u0 = (0, 1) ∧
      coord' u1 = (1, 0) := by
  have hb := g.bound c0 hc0
  -- move the corner to the first column
  obtain ⟨cA, gA, hA1, hA2⟩ : ∃ cA, GridData adj n cA ∧ (cA c0).1 = 0 ∧
      (cA c0).2 = (coord c0).2 := by
    by_cases h : (coord c0).1 = 0
    · exact ⟨coord, g, h, rfl⟩
    · refine ⟨flip1 n ∘ coord, g.comp (gridSym_flip1 n), ?_, rfl⟩
      unfold IsCornerCell at hcorner; simp only [Function.comp_apply, flip1]; omega
  -- and to the first row
  obtain ⟨cB, gB, hB⟩ : ∃ cB, GridData adj n cB ∧ cB c0 = (0, 0) := by
    by_cases h : (cA c0).2 = 0
    · exact ⟨cA, gA, by ext <;> simp [hA1, h]⟩
    · refine ⟨flip2 n ∘ cA, gA.comp (gridSym_flip2 n), ?_⟩
      unfold IsCornerCell at hcorner
      ext <;> simp only [Function.comp_apply, flip2] <;> omega
  -- its two neighbours are at `(0, 1)` and `(1, 0)`, in some order
  have nbs : ∀ u, u ∈ adj.getD c0 ∅ → u ∈ adj ∧ (cB u = (0, 1) ∨ cB u = (1, 0)) := by
    intro u hu
    obtain ⟨-, hu', h⟩ := (gB.adj_iff c0 u).1 hu
    rw [hB] at h
    exact ⟨hu', nb_origin h⟩
  obtain ⟨hu0', h0⟩ := nbs u0 hu0
  obtain ⟨hu1', h1⟩ := nbs u1 hu1
  have hdiff : cB u0 ≠ cB u1 := fun h => hne (gB.inj u0 hu0' u1 hu1' h)
  rcases h0 with h0 | h0
  · refine ⟨cB, gB, hB, h0, ?_⟩
    rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hdiff
    · exact h1
  · refine ⟨swapCell ∘ cB, gB.comp (gridSym_swap n), by simp [swapCell, hB],
      by simp [swapCell, h0], ?_⟩
    rcases h1 with h1 | h1
    · simp [swapCell, h1]
    · exact absurd (h0.trans h1.symm) hdiff

/-! ## 9. `fillEdge` walks along an edge (Claude-generated)

Stated for an edge along the first axis, cells `(j, 0)`. The other call of
`fillEdge` is handled by swapping coordinates. -/

-- [Claude] `adj[v]!` is the spec's `adj.getD v ∅`
theorem getElem!_adj (adj : AdjMap) (v : String) : adj[v]! = adj.getD v ∅ := by
  rw [HashMap.getElem!_eq_getD_default]; rfl

-- [Claude] the only element of a one-element set comes first in its list
theorem toList_head!_of_unique {s : HashSet String} {x : String} (h : ∀ v, v ∈ s ↔ v = x) :
    s.toList.head! = x := by
  have hx : x ∈ s.toList := HashSet.mem_toList.2 ((h x).2 rfl)
  cases hl : s.toList with
  | nil => rw [hl] at hx; simp at hx
  | cons y t =>
    have : y ∈ s := HashSet.mem_toList.1 (by rw [hl]; simp)
    simpa using (h y).1 this

-- [Claude]
theorem mem_filter_decide (s : HashSet String) (P : String → Prop) [DecidablePred P] (v : String) :
    v ∈ s.filter (fun v => decide (P v)) ↔ v ∈ s ∧ P v := by
  rw [HashSet.mem_filter]
  constructor
  · rintro ⟨h, hp⟩; rw [HashSet.get_eq] at hp; exact ⟨h, by simpa using hp⟩
  · rintro ⟨h, hp⟩; exact ⟨h, by rw [HashSet.get_eq]; simpa using hp⟩

section edge
variable {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ}

-- [Claude] the neighbours of an edge cell `(j, 0)` with `0 < j`
theorem nb_edge_cell {j : ℕ} {c : ℕ × ℕ} (hj : 0 < j) (h : gridNb (j, 0) c) :
    c = (j + 1, 0) ∨ c = (j - 1, 0) ∨ c = (j, 1) := by
  obtain ⟨c1, c2⟩ := c
  unfold gridNb at h
  simp only [Prod.mk.injEq] at h ⊢
  omega

-- [Claude] `fillEdge` started at cell `(j, 0)` places every cell `(i, 0)` with `i ≥ j`
-- at `loc + (i - j) • dir`, and changes nothing else
theorem fillEdge_spec (g : GridData adj n coord) (hn : 2 ≤ n) :
    ∀ (k j : ℕ) (pos : PosMap) (unseen : HashSet String) (start : String) (loc dir : Pos),
      j + k = n - 1 → 1 ≤ j → start ∈ adj → coord start = (j, 0) →
      (∀ v ∈ adj, (coord v).2 = 0 → j ≤ (coord v).1 → v ∈ unseen) →
      (∀ v ∈ adj, coord v = (j - 1, 0) → v ∉ unseen) →
      (∀ w ∈ adj, (coord w).2 = 0 → j ≤ (coord w).1 →
        (fillEdge adj pos unseen start loc dir)[w]? =
          some (loc.1 + (((coord w).1 - j : ℕ) : ℤ) * dir.1,
                loc.2 + (((coord w).1 - j : ℕ) : ℤ) * dir.2)) ∧
      (∀ w, (w ∈ adj → (coord w).2 = 0 → (coord w).1 < j) →
        (fillEdge adj pos unseen start loc dir)[w]? = pos[w]?)
  | k, j, pos, unseen, start, loc, dir, hjk, hj, hs, hsc, hun, hprev => by
    have hsize : (adj.getD start ∅).size = deg n (j, 0) := by rw [size_nbrs g hs, hsc]
    have hstart_un : start ∈ unseen := hun start hs (by rw [hsc]) (by rw [hsc])
    -- every node on the axis at or after `start` is `start` or comes later
    have hcells : ∀ w ∈ adj, (coord w).2 = 0 → j ≤ (coord w).1 → w = start ∨ j + 1 ≤ (coord w).1 := by
      intro w hw h2 h1
      by_cases h : (coord w).1 = j
      · exact Or.inl (g.inj w hw start hs (by rw [hsc]; ext <;> simp [h, h2]))
      · exact Or.inr (by omega)
    -- `start` gets `loc`, and other nodes are untouched by that insert
    have hins_self : (pos.insert start loc)[start]? = some loc := HashMap.getElem?_insert_self
    have hins_other : ∀ w, (w ∈ adj → (coord w).2 = 0 → (coord w).1 < j) →
        (pos.insert start loc)[w]? = pos[w]? := by
      intro w hw
      rw [HashMap.getElem?_insert]
      have : ¬ (start == w) = true := by
        intro h; rw [beq_iff_eq] at h; rw [← h] at hw
        have := hw hs (by rw [hsc]); rw [hsc] at this; simp at this
      simp [this]
    rw [fillEdge, getElem!_adj, hsize]
    match k with
    | 0 =>
      -- `start` is the far corner: insert it and stop
      have hd : deg n (j, 0) = 2 := by unfold deg; simp only; split_ifs <;> omega
      rw [hd]
      split_ifs <;> try omega
      refine ⟨fun w hw h2 h1 => ?_, hins_other⟩
      rcases hcells w hw h2 h1 with h | h
      · rw [h, hins_self]; simp [hsc]
      · have := (g.bound w hw).1; omega
    | k + 1 =>
      have hd : deg n (j, 0) = 3 := by unfold deg; simp only; split_ifs <;> omega
      have hlt : (unseen.erase start).size < unseen.size := by
        rw [HashSet.size_erase]
        have := size_pos_of_mem hstart_un
        simp only [hstart_un, ite_true]; omega
      -- the next node along the edge
      obtain ⟨nxt, hnxt, hnxtc⟩ := g.surj (j + 1) (by omega) 0 (by omega)
      have hfilter : ∀ v, v ∈ (adj.getD start ∅).filter
          (fun v => decide (v ∈ unseen.erase start ∧ adj[v]!.size ≤ 3)) ↔ v = nxt := by
        intro v
        rw [mem_filter_decide, getElem!_adj]
        constructor
        · rintro ⟨hv, hvu, hvd⟩
          obtain ⟨-, hv', hnb⟩ := (g.adj_iff start v).1 hv
          rw [hsc] at hnb
          rcases nb_edge_cell (by omega) hnb with h | h | h
          · exact g.inj v hv' nxt hnxt (by rw [h, hnxtc])
          · exact absurd (HashSet.mem_erase.1 hvu).2 (hprev v hv' h)
          · rw [size_nbrs g hv', h] at hvd
            unfold deg at hvd; simp only at hvd; split_ifs at hvd <;> omega
        · intro hv; rw [hv]
          refine ⟨(g.adj_iff start nxt).2 ⟨hs, hnxt, by rw [hsc, hnxtc]; unfold gridNb; simp⟩,
            HashSet.mem_erase.2 ⟨?_, hun nxt hnxt (by rw [hnxtc]) (by rw [hnxtc]; simp)⟩, ?_⟩
          · rw [beq_eq_false_iff_ne]; intro h; rw [← h, hsc] at hnxtc; simp at hnxtc
          · rw [size_nbrs g hnxt, hnxtc]; unfold deg; simp only; split_ifs <;> omega
      have hhead := toList_head!_of_unique hfilter
      obtain ⟨ih1, ih2⟩ := fillEdge_spec g hn k (j + 1) (pos.insert start loc) (unseen.erase start)
        nxt (loc + dir) dir (by omega) (by omega) hnxt hnxtc
        (fun v hv h2 h1 => HashSet.mem_erase.2 ⟨by
          rw [beq_eq_false_iff_ne]; intro h; rw [← h, hsc] at h1; simp at h1, hun v hv h2 (by omega)⟩)
        (fun v hv hvc h => by
          rw [HashSet.mem_erase] at h
          have : v = start := g.inj v hv start hs (by rw [hvc, hsc]; simp)
          rw [this] at h; simp at h)
      rw [hd]
      split_ifs <;> try omega
      rw [hhead]
      refine ⟨fun w hw h2 h1 => ?_, fun w hw => ?_⟩
      · rcases hcells w hw h2 h1 with h | h
        · rw [h, ih2 _ (fun _ _ => by rw [hsc]; simp), hins_self]
          simp [hsc]
        · rw [ih1 w hw h2 h]
          have e : (((coord w).1 - j : ℕ) : ℤ) = (((coord w).1 - (j + 1) : ℕ) : ℤ) + 1 := by
            omega
          simp only [pos_add_fst, pos_add_snd, e]
          simp only [Option.some.injEq, Prod.mk.injEq]; constructor <;> ring
      · rw [ih2 w (fun h1 h2 => by have := hw h1 h2; omega)]
        exact hins_other w hw

end edge

/-! ## 10. `updateIfUpLeft` and `fillRest` fill in the rest of the grid (Claude-generated)

Invariant `Placed`: every placed node is at its own cell, the two axes are
placed, and the placed cells are closed downward (if `(x, y)` is placed then so
is every cell `(x', y')` with `x' ≤ x` and `y' ≤ y`). Then an unplaced node can
only have placed neighbours to its left and above, so `updateIfUpLeft` places it
correctly whenever it has two placed neighbours, in whatever order nodes are
visited. -/

section rest
variable {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ}

-- [Claude]
def Placed (adj : AdjMap) (coord : String → ℕ × ℕ) (pos : PosMap) : Prop :=
  (∀ v p, pos[v]? = some p → v ∈ adj ∧ p = toPos (coord v)) ∧
  (∀ v ∈ adj, (coord v).1 = 0 ∨ (coord v).2 = 0 → v ∈ pos) ∧
  (∀ v ∈ pos, ∀ u ∈ adj, (coord u).1 ≤ (coord v).1 → (coord u).2 ≤ (coord v).2 → u ∈ pos)

-- [Claude] `u` is strictly below and to the left of `v` (or equal in one coordinate)
def Below (adj : AdjMap) (coord : String → ℕ × ℕ) (u v : String) : Prop :=
  u ∈ adj ∧ (coord u).1 ≤ (coord v).1 ∧ (coord u).2 ≤ (coord v).2 ∧ u ≠ v

-- [Claude]
theorem le_size_of_subset (s : HashSet String) (l : List String) (hl : l.Nodup)
    (h : ∀ x ∈ l, x ∈ s) : l.length ≤ s.size := by
  rw [← HashSet.length_toList]
  exact (hl.subperm (fun x hx => HashSet.mem_toList.2 (h x hx))).length_le

-- [Claude]
theorem getElem!_of_getElem? {pos : PosMap} {u : String} {p : Pos} (h : pos[u]? = some p) :
    pos[u]! = p := by
  rw [HashMap.getElem!_eq_getD_default, HashMap.getD_eq_getD_getElem?, h]; rfl

-- [Claude] a duplicate-free list of length 2 containing `a ≠ b`
theorem list_two {l : List String} {a b : String} (hl : l.Nodup) (hlen : l.length = 2)
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : l = [a, b] ∨ l = [b, a] := by
  match l, hlen with
  | [x, y], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hab

-- [Claude] sorting the two placed neighbours by a coordinate
theorem mergeSort_two {l : List String} {a b : String} (key : String → ℤ)
    (h : l = [a, b] ∨ l = [b, a]) (hk : key a < key b) :
    l.mergeSort (fun u v => decide (key u ≤ key v)) = [a, b] := by
  rcases h with rfl | rfl
  · rw [List.mergeSort_pair]; simp [_root_.le_of_lt hk]
  · rw [List.mergeSort_pair]; simp [_root_.not_le.2 hk]

-- [Claude] one step of `fillRest`'s fold
theorem update_spec (g : GridData adj n coord) {pos : PosMap} (hP : Placed adj coord pos)
    (v : String) :
    Placed adj coord (updateIfUpLeft adj pos v) ∧ (∀ w ∈ pos, w ∈ updateIfUpLeft adj pos v) ∧
      (v ∈ adj → (∀ u, Below adj coord u v → u ∈ pos) → v ∈ updateIfUpLeft adj pos v) := by
  obtain ⟨hcor, haxes, hdown⟩ := hP
  -- the set of placed neighbours
  have hmem : ∀ u, u ∈ adj[v]!.filter (fun u => decide (u ∈ pos)) ↔ u ∈ adj.getD v ∅ ∧ u ∈ pos := by
    intro u; rw [mem_filter_decide, getElem!_adj]
  -- the case where `v` gets placed: its placed neighbours are exactly `L` and `U`
  have key : v ∈ adj → v ∉ pos → ∃ L U, L ∈ adj ∧ U ∈ adj ∧
      coord L = ((coord v).1 - 1, (coord v).2) ∧ coord U = ((coord v).1, (coord v).2 - 1) ∧
      0 < (coord v).1 ∧ 0 < (coord v).2 ∧
      (∀ u, u ∈ adj.getD v ∅ ∧ u ∈ pos → u = L ∨ u = U) ∧
      L ∈ adj.getD v ∅ ∧ U ∈ adj.getD v ∅ := by
    intro hv hvp
    obtain ⟨b1, b2⟩ := g.bound v hv
    have h1 : 0 < (coord v).1 := by
      by_contra h; exact hvp (haxes v hv (Or.inl (by omega)))
    have h2 : 0 < (coord v).2 := by
      by_contra h; exact hvp (haxes v hv (Or.inr (by omega)))
    obtain ⟨L, hL, hLc⟩ := g.surj ((coord v).1 - 1) (by omega) (coord v).2 b2
    obtain ⟨U, hU, hUc⟩ := g.surj (coord v).1 b1 ((coord v).2 - 1) (by omega)
    refine ⟨L, U, hL, hU, hLc, hUc, h1, h2, ?_, ?_, ?_⟩
    · rintro u ⟨hu, hup⟩
      obtain ⟨-, hu', hnb⟩ := (g.adj_iff v u).1 hu
      unfold gridNb at hnb
      -- a placed neighbour to the right or below would make `v` placed
      have hnot : ¬ ((coord v).1 ≤ (coord u).1 ∧ (coord v).2 ≤ (coord u).2) := by
        rintro ⟨a, b⟩; exact hvp (hdown u hup v hv a b)
      rcases hnb with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
      · exact absurd ⟨by omega, by omega⟩ hnot
      · exact Or.inr (g.inj u hu' U hU (by rw [hUc]; ext <;> simp <;> omega))
      · exact absurd ⟨by omega, by omega⟩ hnot
      · exact Or.inl (g.inj u hu' L hL (by rw [hLc]; ext <;> simp <;> omega))
    · exact (g.adj_iff v L).2 ⟨hv, hL, by rw [hLc]; unfold gridNb; simp; omega⟩
    · exact (g.adj_iff v U).2 ⟨hv, hU, by rw [hUc]; unfold gridNb; simp; omega⟩
  unfold updateIfUpLeft
  dsimp only
  by_cases hif : v ∉ pos ∧ (adj[v]!.filter (fun u => decide (u ∈ pos))).size ≥ 2
  · -- `v` is placed at its own cell
    rw [dite_eq_left_of_eq_true (eq_true hif)]
    obtain ⟨hvp, hsize⟩ := hif
    have hv : v ∈ adj := by
      by_contra hv
      have : (adj[v]!.filter (fun u => decide (u ∈ pos))).size = 0 := by
        apply Nat.eq_zero_of_le_zero
        have := size_le_of_subset (adj[v]!.filter (fun u => decide (u ∈ pos))) [] (by
          intro x hx; rw [hmem, HashMap.getD_eq_fallback hv] at hx; simp at hx)
        simpa using this
      omega
    obtain ⟨L, U, hL, hU, hLc, hUc, h1, h2, honly, hLn, hUn⟩ := key hv hvp
    have hLU : L ≠ U := by
      intro h; rw [h, hUc] at hLc; simp only [Prod.mk.injEq] at hLc; omega
    -- both `L` and `U` are placed, since there are at least two placed neighbours
    have hboth : L ∈ pos ∧ U ∈ pos := by
      by_contra hb
      have : (adj[v]!.filter (fun u => decide (u ∈ pos))).size ≤ 1 := by
        rcases not_and_or.1 hb with hb | hb
        · have := size_le_of_subset _ [U] (by
            intro x hx; rw [hmem] at hx
            rcases honly x hx with rfl | rfl
            · exact absurd hx.2 hb
            · simp)
          simpa using this
        · have := size_le_of_subset _ [L] (by
            intro x hx; rw [hmem] at hx
            rcases honly x hx with rfl | rfl
            · simp
            · exact absurd hx.2 hb)
          simpa using this
      omega
    have hset : ∀ u, u ∈ adj[v]!.filter (fun u => decide (u ∈ pos)) ↔ u = L ∨ u = U := by
      intro u; rw [hmem]
      constructor
      · exact honly u
      · rintro (rfl | rfl)
        · exact ⟨hLn, hboth.1⟩
        · exact ⟨hUn, hboth.2⟩
    -- the placed neighbours, as a list
    have hlist : (adj[v]!.filter (fun u => decide (u ∈ pos))).toList = [L, U] ∨
        (adj[v]!.filter (fun u => decide (u ∈ pos))).toList = [U, L] := by
      apply list_two (nodup_toList _) _ (HashSet.mem_toList.2 ((hset L).2 (Or.inl rfl)))
        (HashSet.mem_toList.2 ((hset U).2 (Or.inr rfl))) hLU
      rw [HashSet.length_toList]
      have := size_le_of_subset _ [L, U] (fun x hx => by
        rcases (hset x).1 hx with rfl | rfl <;> simp)
      simp at this
      omega
    have hposL : pos[L]! = toPos (coord L) := by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (HashMap.isSome_getElem?_iff_mem.2 hboth.1)
      rw [getElem!_of_getElem? hp, (hcor L p hp).2]
    have hposU : pos[U]! = toPos (coord U) := by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (HashMap.isSome_getElem?_iff_mem.2 hboth.2)
      rw [getElem!_of_getElem? hp, (hcor U p hp).2]
    have hsort1 := mergeSort_two (fun u => pos[u]!.1) hlist (by
      simp only [hposL, hposU, toPos_fst, hLc, hUc]; omega)
    have hsort2 := mergeSort_two (fun u => pos[u]!.2) hlist.symm (by
      simp only [hposL, hposU, toPos_snd, hLc, hUc]; omega)
    simp only [hsort1, hsort2, List.getElem!_toArray, List.getElem!_cons_zero,
      List.getElem!_cons_succ]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      simp only [hposL, hposU, toPos_fst, toPos_snd, hLc, hUc]; omega))]
    have hval : (pos[U]!.1, pos[L]!.2) = toPos (coord v) := by
      rw [hposL, hposU]; simp [toPos, hLc, hUc]
    rw [hval]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ _ => ?_⟩
    · intro w p hw
      rw [HashMap.getElem?_insert] at hw
      split_ifs at hw with h
      · rw [beq_iff_eq] at h; subst h; simp at hw; exact ⟨hv, hw.symm⟩
      · exact hcor w p hw
    · intro w hw hax; exact HashMap.mem_insert.2 (Or.inr (haxes w hw hax))
    · intro w hw u hu a b
      rw [HashMap.mem_insert] at hw ⊢
      rcases hw with h | h
      · rw [beq_iff_eq] at h; rw [← h] at a b
        by_cases huv : u = v
        · exact Or.inl (by rw [huv]; simp)
        · right
          by_cases ha : (coord u).1 < (coord v).1
          · exact hdown L hboth.1 u hu (by rw [hLc]; simp; omega) (by rw [hLc]; simpa using b)
          · have : (coord u).2 < (coord v).2 := by
              by_contra hb'; apply huv; exact g.inj u hu v hv (by ext <;> omega)
            exact hdown U hboth.2 u hu (by rw [hUc]; simpa using a) (by rw [hUc]; simp; omega)
      · exact Or.inr (hdown w h u hu a b)
    · intro w hw; exact HashMap.mem_insert.2 (Or.inr hw)
    · exact HashMap.mem_insert.2 (Or.inl (by simp))
  · -- nothing changes
    rw [dite_eq_right_of_eq_false (eq_false hif)]
    refine ⟨⟨hcor, haxes, hdown⟩, fun w hw => hw, fun hv hbelow => ?_⟩
    by_contra hvp
    apply hif
    refine ⟨hvp, ?_⟩
    obtain ⟨L, U, hL, hU, hLc, hUc, h1, h2, -, hLn, hUn⟩ := key hv hvp
    have hLU : L ≠ U := by
      intro h; rw [h, hUc] at hLc; simp only [Prod.mk.injEq] at hLc; omega
    have hLp : L ∈ pos := hbelow L ⟨hL, by rw [hLc]; simp, by rw [hLc], by
      intro h; rw [h] at hLc; simp only [Prod.ext_iff] at hLc; omega⟩
    have hUp : U ∈ pos := hbelow U ⟨hU, by rw [hUc], by rw [hUc]; simp, by
      intro h; rw [h] at hUc; simp only [Prod.ext_iff] at hUc; omega⟩
    have := le_size_of_subset (adj[v]!.filter (fun u => decide (u ∈ pos))) [L, U]
      (by simp [hLU]) (fun x hx => by
        rw [hmem]; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hLn, hLp⟩
        · exact ⟨hUn, hUp⟩)
    simpa using this

-- [Claude] one pass of `fillRest`, over the list of nodes in any order
theorem foldl_update_spec (g : GridData adj n coord) :
    ∀ (l : List String) (pos : PosMap), Placed adj coord pos →
      Placed adj coord (l.foldl (updateIfUpLeft adj) pos) ∧
      (∀ w ∈ pos, w ∈ l.foldl (updateIfUpLeft adj) pos) ∧
      (∀ v ∈ l, v ∈ adj → (∀ u, Below adj coord u v → u ∈ pos) →
        v ∈ l.foldl (updateIfUpLeft adj) pos)
  | [], pos, hP => ⟨hP, fun _ h => h, fun _ h => by simp at h⟩
  | x :: t, pos, hP => by
    obtain ⟨hP1, hmono1, hprog1⟩ := update_spec g hP x
    obtain ⟨hP2, hmono2, hprog2⟩ := foldl_update_spec g t _ hP1
    refine ⟨hP2, fun w hw => hmono2 w (hmono1 w hw), fun v hv hva hb => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hmono2 _ (hprog1 hva hb)
    · exact hprog2 v hv hva (fun u hu => hmono1 u (hb u hu))

-- [Claude] if some node is unplaced, some unplaced node has everything below it placed
theorem exists_minimal_unplaced (g : GridData adj n coord) {pos : PosMap} {v : String}
    (hv : v ∈ adj) (hvp : v ∉ pos) :
    ∃ w ∈ adj, w ∉ pos ∧ ∀ u, Below adj coord u w → u ∈ pos := by
  classical
  have hex : ∃ m, ∃ w ∈ adj, w ∉ pos ∧ (coord w).1 + (coord w).2 = m := ⟨_, v, hv, hvp, rfl⟩
  obtain ⟨w, hw, hwp, hwm⟩ := Nat.find_spec hex
  refine ⟨w, hw, hwp, fun u ⟨hu, a, b, hne⟩ => ?_⟩
  by_contra hup
  have hlt : (coord u).1 + (coord u).2 < Nat.find hex := by
    rw [← hwm]
    rcases Nat.lt_or_ge (coord u).1 (coord w).1 with h | h
    · omega
    · rcases Nat.lt_or_ge (coord u).2 (coord w).2 with h' | h'
      · omega
      · -- same cell, so the same node
        exact absurd (g.inj u hu w hw (by ext <;> omega)) hne
  exact Nat.find_min hex hlt ⟨u, hu, hup, rfl⟩

-- [Claude] `fillRest` places every node, at its own cell
theorem fillRest_spec (g : GridData adj n coord) :
    ∀ (unseen : HashSet String) (pos : PosMap), Placed adj coord pos →
      (∀ v ∈ adj, v ∉ pos → v ∈ unseen) →
      Placed adj coord (fillRest adj pos unseen) ∧ ∀ v ∈ adj, v ∈ fillRest adj pos unseen := by
  intro unseen
  induction hN : unseen.size using Nat.strong_induction_on generalizing unseen with
  | _ N ih =>
  intro pos hP hJ
  rw [fillRest]
  dsimp only
  split_ifs with h0 hlt
  · refine ⟨hP, fun v hv => ?_⟩
    by_contra hvp
    have := size_pos_of_mem (hJ v hv hvp); omega
  · obtain ⟨hP', hmono, hprog⟩ := foldl_update_spec g unseen.toList pos hP
    rw [HashSet.fold_eq_foldl_toList] at hlt ⊢
    refine ih _ (hN ▸ hlt) _ rfl _ hP' (fun v hv hvp => ?_)
    show v ∈ unseen \ _
    rw [HashSet.mem_diff_iff]
    refine ⟨hJ v hv (fun h => hvp (hmono v h)), ?_⟩
    rw [HashSet.mem_ofList]; simpa using hvp
  · obtain ⟨hP', hmono, hprog⟩ := foldl_update_spec g unseen.toList pos hP
    rw [HashSet.fold_eq_foldl_toList] at hlt ⊢
    refine ⟨hP', fun v hv => ?_⟩
    by_contra hvp
    -- some unplaced node gets placed in this pass, so `unseen` shrinks
    obtain ⟨w, hw, hwp, hwb⟩ := exists_minimal_unplaced g hv (fun h => hvp (hmono v h))
    have hwu := hJ w hw hwp
    have hwn := hprog w (HashSet.mem_toList.2 hwu) hw hwb
    apply hlt
    have hwI : w ∈ unseen ∩ HashSet.ofList (unseen.toList.foldl (updateIfUpLeft adj) pos).keys := by
      rw [HashSet.mem_iff_contains, HashSet.mem_inter_iff, ← HashSet.mem_iff_contains,
        ← HashSet.mem_iff_contains, HashSet.mem_ofList]
      exact ⟨hwu, by simpa using hwn⟩
    have h1 := size_pos_of_mem hwI
    have h2 := HashSet.size_diff_add_size_inter_eq_size_left (m₁ := unseen)
      (m₂ := HashSet.ofList (unseen.toList.foldl (updateIfUpLeft adj) pos).keys)
    show (unseen \ _).size < unseen.size
    omega

end rest

/-! ## 11. `buildPositions` lays out the whole grid (Claude-generated) -/

section build
variable {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ}

-- [Claude] the neighbour set of a corner, as a two-element list
theorem corner_nbrs (g : GridData adj n coord) (hn : 2 ≤ n) {c0 : String} (hc0 : c0 ∈ adj)
    (hcorner : IsCornerCell n (coord c0)) :
    ∃ a b, (adj.getD c0 ∅).toList = [a, b] ∧ a ≠ b := by
  have hsz : (adj.getD c0 ∅).size = 2 := by
    rw [size_nbrs g hc0]
    exact (deg_eq_two_iff n hn _ (g.bound c0 hc0).1 (g.bound c0 hc0).2).2 hcorner
  have hlen : (adj.getD c0 ∅).toList.length = 2 := by rw [HashSet.length_toList, hsz]
  have hnd := nodup_toList (adj.getD c0 ∅)
  match h : (adj.getD c0 ∅).toList, hlen with
  | [a, b], _ =>
    rw [h] at hnd
    exact ⟨a, b, rfl, by simpa using hnd⟩

-- [Claude] after re-choosing coordinates, `buildPositions` puts every node at its own cell
theorem buildPositions_spec (g : GridData adj n coord) (hn : 2 ≤ n) {c0 : String}
    (hc0 : c0 ∈ adj) (hcorner : IsCornerCell n (coord c0)) :
    ∃ coord', GridData adj n coord' ∧
      (∀ v ∈ adj, (buildPositions adj c0)[v]? = some (toPos (coord' v))) ∧
      (∀ v p, (buildPositions adj c0)[v]? = some p → v ∈ adj) := by
  classical
  obtain ⟨a, b, hab, hne⟩ := corner_nbrs g hn hc0 hcorner
  have ha : a ∈ adj.getD c0 ∅ := HashSet.mem_toList.1 (by rw [hab]; simp)
  have hb : b ∈ adj.getD c0 ∅ := HashSet.mem_toList.1 (by rw [hab]; simp)
  have harr : (adj.getD c0 ∅).toArray = #[a, b] := by
    apply Array.ext'; rw [HashSet.toList_toArray, hab]
  obtain ⟨c', g', h0, hac, hbc⟩ := recoord g hc0 hcorner ha hb hne
  have ha' : a ∈ adj := ((g'.adj_iff c0 a).1 ha).2.1
  have hb' : b ∈ adj := ((g'.adj_iff c0 b).1 hb).2.1
  have hc0eq : ∀ v ∈ adj, c' v = (0, 0) → v = c0 := fun v hv h => g'.inj v hv c0 hc0 (by rw [h, h0])
  unfold buildPositions
  dsimp only
  rw [getElem!_adj, harr]
  simp only [List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rw [show (#[a, b][0]?.getD default : String) = a from rfl,
    show (#[a, b][1]?.getD default : String) = b from rfl]
  -- the two edges
  set unseen1 := (HashSet.ofList adj.keys).erase c0 with hunseen1
  have hmem1 : ∀ v ∈ adj, c' v ≠ (0, 0) → v ∈ unseen1 := by
    intro v hv hv0
    rw [HashSet.mem_erase, HashSet.mem_ofList]
    refine ⟨?_, by simpa using hv⟩
    rw [beq_eq_false_iff_ne]; intro h; rw [← h, h0] at hv0; exact hv0 rfl
  have hnot1 : ∀ v ∈ adj, c' v = (0, 0) → v ∉ unseen1 := by
    intro v hv h hm
    rw [hc0eq v hv h, HashSet.mem_erase] at hm; simp at hm
  set pos0 : PosMap := ({} : PosMap).insert c0 (0, 0) with hpos0
  have gs := g'.comp (gridSym_swap n)
  obtain ⟨E1a, E1b⟩ := fillEdge_spec gs hn (n - 2) 1 pos0 unseen1 a (0, 1) (0, 1)
    (by omega) le_rfl ha' (by simp [swapCell, hac])
    (fun v hv h2 h1 => hmem1 v hv (by
      intro h; simp only [Function.comp_apply, swapCell, h] at h1; omega))
    (fun v hv h => hnot1 v hv (by
      simp only [Function.comp_apply, swapCell, Prod.mk.injEq] at h; ext <;> simp [h.1, h.2]))
  set pos1 := fillEdge adj pos0 unseen1 a (0, 1) (0, 1) with hpos1
  obtain ⟨E2a, E2b⟩ := fillEdge_spec g' hn (n - 2) 1 pos1 unseen1 b (1, 0) (1, 0)
    (by omega) le_rfl hb' hbc
    (fun v hv h2 h1 => hmem1 v hv (by intro h; rw [h] at h1; simp at h1))
    (fun v hv h => hnot1 v hv (by simpa using h))
  set pos2 := fillEdge adj pos1 unseen1 b (1, 0) (1, 0) with hpos2
  -- after both edges, exactly the nodes on the two axes are placed
  have hpos2v : ∀ v, pos2[v]? =
      if v ∈ adj ∧ ((c' v).1 = 0 ∨ (c' v).2 = 0) then some (toPos (c' v)) else none := by
    intro v
    by_cases hv : v ∈ adj
    · by_cases hx : (c' v).2 = 0 ∧ 1 ≤ (c' v).1
      · rw [E2a v hv hx.1 hx.2, if_pos ⟨hv, Or.inr hx.1⟩]
        simp only [toPos, hx.1]; congr 1; ext <;> simp <;> omega
      rw [E2b v (fun _ h2 => by omega)]
      by_cases hy : (c' v).1 = 0 ∧ 1 ≤ (c' v).2
      · rw [E1a v hv (by simp [swapCell, hy.1]) (by simpa [swapCell] using hy.2),
          if_pos ⟨hv, Or.inl hy.1⟩]
        simp only [toPos, hy.1, Function.comp_apply, swapCell]; congr 1; ext <;> simp <;> omega
      rw [E1b v (fun _ h2 => by simp only [Function.comp_apply, swapCell] at h2 ⊢; omega)]
      by_cases hvc : v = c0
      · rw [hvc, hpos0, HashMap.getElem?_insert_self, if_pos ⟨hc0, Or.inl (by rw [h0])⟩, h0]; rfl
      · rw [hpos0, HashMap.getElem?_insert, if_neg (by simpa using Ne.symm hvc)]
        rw [if_neg]
        · simp
        · rintro ⟨-, h | h⟩
          · apply hvc; apply hc0eq v hv; ext
            · exact h
            · by_contra h'; exact hy ⟨h, by omega⟩
          · apply hvc; apply hc0eq v hv; ext
            · by_contra h'; exact hx ⟨h, by omega⟩
            · exact h
    · rw [E2b v (fun h => absurd h hv), E1b v (fun h => absurd h hv), hpos0,
        HashMap.getElem?_insert]
      have : ¬ (c0 == v) = true := by intro h; rw [beq_iff_eq] at h; rw [← h] at hv; exact hv hc0
      simp [this, hv]
  have hP : Placed adj c' pos2 := by
    refine ⟨fun v p h => ?_, fun v hv hax => ?_, fun v hv u hu h1 h2 => ?_⟩
    · rw [hpos2v] at h; split_ifs at h with hc
      · simp at h; exact ⟨hc.1, h.symm⟩
    · have : pos2[v]?.isSome := by rw [hpos2v, if_pos ⟨hv, hax⟩]; rfl
      exact HashMap.isSome_getElem?_iff_mem.1 this
    · have hs := HashMap.isSome_getElem?_iff_mem.2 hv
      rw [hpos2v] at hs; split_ifs at hs with hc
      · have : pos2[u]?.isSome := by rw [hpos2v, if_pos ⟨hu, by omega⟩]; rfl
        exact HashMap.isSome_getElem?_iff_mem.1 this
      · simp at hs
  obtain ⟨hPf, hall⟩ := fillRest_spec g' ((HashSet.ofList adj.keys).insert c0) pos2 hP
    (fun v hv _ => HashSet.mem_insert.2 (Or.inr (by rw [HashSet.mem_ofList]; simpa using hv)))
  refine ⟨c', g', fun v hv => ?_, fun v p h => (hPf.1 v p h).1⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (HashMap.isSome_getElem?_iff_mem.2 (hall v hv))
  rw [hp, (hPf.1 v p hp).2]

end build

/-! ## 12. Any valid layout is the grid, rotated or reflected and shifted (Claude-generated)

The four corners of a grid square must land on a unit square, so neighbouring
steps agree; hence one row step `R` and one column step `C` work everywhere,
and `R`, `C` are perpendicular unit vectors. -/

-- [Claude]
theorem unit_cases {x y : ℤ} (h : x.natAbs + y.natAbs = 1) :
    (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  omega

-- [Claude] the four neighbours of a position
theorem nb_cases {p q : Pos} (h : manhattanDist p q = 1) :
    q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) := by
  obtain ⟨q1, q2⟩ := q
  unfold manhattanDist at h
  simp only [Prod.mk.injEq]
  omega

-- [Claude] a unit square: the fourth corner is determined, and the sides are perpendicular
theorem square {a b d e : Pos} (hab : manhattanDist a b = 1) (had : manhattanDist a d = 1)
    (hbe : manhattanDist b e = 1) (hde : manhattanDist d e = 1) (hae : a ≠ e) (hbd : b ≠ d) :
    e = b + d - a ∧ b - a ≠ a - d := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨e1, e2⟩ := e
  unfold manhattanDist at hbe hde
  rcases nb_cases hab with rfl | rfl | rfl | rfl <;>
  rcases nb_cases had with rfl | rfl | rfl | rfl <;>
  simp only [ne_eq, Prod.ext_iff, pos_add_fst, pos_add_snd, pos_sub_fst,
    pos_sub_snd, not_true_eq_false, and_true, true_and] at hbe hde hae hbd ⊢ <;>
  omega

-- [Claude] three consecutive cells of a row land on a straight line
theorem straight {p0 p1 p2 q0 q1 : Pos} (h01 : manhattanDist p0 p1 = 1)
    (h12 : manhattanDist p1 p2 = 1) (h0q : manhattanDist p0 q0 = 1) (hq1 : q1 = p1 + q0 - p0)
    (hne1 : p1 - p0 ≠ p0 - q0) (hne1' : p1 ≠ q0) (hne2 : p2 - p1 ≠ p1 - q1) (hne2' : p2 ≠ q1)
    (h02 : p2 ≠ p0) : p2 - p1 = p1 - p0 := by
  subst hq1
  obtain ⟨a1, a2⟩ := p0
  rcases nb_cases h01 with rfl | rfl | rfl | rfl <;>
  rcases nb_cases h0q with rfl | rfl | rfl | rfl <;>
  rcases nb_cases h12 with rfl | rfl | rfl | rfl <;>
  simp only [ne_eq, Prod.ext_iff, pos_add_fst, pos_add_snd, pos_sub_fst,
    pos_sub_snd, not_true_eq_false, and_true, true_and] at hne1 hne1' hne2 hne2' h02 ⊢ <;>
  omega

-- [Claude] a map from cells to positions that keeps neighbours adjacent and cells apart
-- is a symmetry followed by a shift
theorem rigid_fun (n : ℕ) (hn : 2 ≤ n) (Q : ℕ × ℕ → Pos)
    (hd : ∀ a b : ℕ × ℕ, a.1 < n → a.2 < n → b.1 < n → b.2 < n → gridNb a b →
      manhattanDist (Q a) (Q b) = 1)
    (hi : ∀ a b : ℕ × ℕ, a.1 < n → a.2 < n → b.1 < n → b.2 < n → a ≠ b → Q a ≠ Q b) :
    ∃ A ∈ symmetries, ∀ a : ℕ × ℕ, a.1 < n → a.2 < n → Q a = A * toPos a + Q (0, 0) := by
  have adjR : ∀ r c, r + 1 < n → c < n → manhattanDist (Q (r, c)) (Q (r + 1, c)) = 1 :=
    fun r c hr hc => hd _ _ (by simp; omega) hc hr hc (by unfold gridNb; simp)
  have adjC : ∀ r c, r < n → c + 1 < n → manhattanDist (Q (r, c)) (Q (r, c + 1)) = 1 :=
    fun r c hr hc => hd _ _ hr (by simp; omega) hr hc (by unfold gridNb; simp)
  have sq : ∀ r c, r + 1 < n → c + 1 < n →
      Q (r + 1, c + 1) = Q (r + 1, c) + Q (r, c + 1) - Q (r, c) ∧
        Q (r + 1, c) - Q (r, c) ≠ Q (r, c) - Q (r, c + 1) := by
    intro r c hr hc
    exact square (adjR r c hr (by omega)) (adjC r c (by omega) hc) (adjC (r + 1) c hr hc)
      (adjR r (c + 1) hr hc) (hi _ _ (by simp; omega) (by simp; omega) hr hc (by intro h; simp only [Prod.mk.injEq] at h; omega))
      (hi _ _ hr (by simp; omega) (by simp; omega) hc (by intro h; simp only [Prod.mk.injEq] at h; omega))
  set R := Q (1, 0) - Q (0, 0) with hR
  set C := Q (0, 1) - Q (0, 0) with hC
  -- row steps along the first column
  have hH0 : ∀ r, r + 1 < n → Q (r + 1, 0) - Q (r, 0) = R := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [← ih (by omega)]
      obtain ⟨e0, o0⟩ := sq r 0 (by omega) (by omega)
      obtain ⟨-, o1⟩ := sq (r + 1) 0 hr (by omega)
      exact straight (adjR r 0 (by omega) (by omega)) (adjR (r + 1) 0 hr (by omega))
        (adjC r 0 (by omega) (by omega)) e0 o0
        (hi _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by intro h; simp only [Prod.mk.injEq] at h; omega))
        o1 (hi _ _ hr (by simp; omega) (by simp; omega) (by simp; omega) (by intro h; simp only [Prod.mk.injEq] at h; omega))
        (hi _ _ hr (by simp; omega) (by simp; omega) (by simp; omega) (by intro h; simp only [Prod.mk.injEq] at h; omega))
  -- row steps everywhere
  have hH : ∀ c, c < n → ∀ r, r + 1 < n → Q (r + 1, c) - Q (r, c) = R := by
    intro c
    induction c with
    | zero => intro _ r hr; exact hH0 r hr
    | succ c ih =>
      intro hc r hr
      rw [← ih (by omega) r hr, (sq r c hr hc).1]
      ext <;> simp <;> ring
  -- column steps along the first row
  have hV0 : ∀ c, c + 1 < n → Q (0, c + 1) - Q (0, c) = C := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [← ih (by omega)]
      obtain ⟨e0, o0⟩ := sq 0 c (by omega) (by omega)
      obtain ⟨-, o1⟩ := sq 0 (c + 1) (by omega) hc
      refine straight (q1 := Q (1, c + 1)) (adjC 0 c (by omega) (by omega)) (adjC 0 (c + 1) (by omega) hc)
        (adjR 0 c (by omega) (by omega)) (by rw [e0]; ext <;> simp <;> ring) ?_
        (hi _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by intro h; simp only [Prod.mk.injEq] at h; omega))
        ?_ (hi _ _ (by simp; omega) hc (by simp; omega) (by simp; omega) (by intro h; simp only [Prod.mk.injEq] at h; omega))
        (hi _ _ (by simp; omega) hc (by simp; omega) (by simp; omega) (by intro h; simp only [Prod.mk.injEq] at h; omega))
      · intro h; apply o0; simp only [Prod.ext_iff, pos_sub_fst, pos_sub_snd] at h ⊢; omega
      · intro h; apply o1
        simp only [Prod.ext_iff, pos_sub_fst, pos_sub_snd, pos_add_fst, pos_add_snd,
          Nat.zero_add] at h ⊢
        omega
  -- column steps everywhere
  have hV : ∀ r, r < n → ∀ c, c + 1 < n → Q (r, c + 1) - Q (r, c) = C := by
    intro r
    induction r with
    | zero => intro _ c hc; exact hV0 c hc
    | succ r ih =>
      intro hr c hc
      rw [← ih (by omega) c hc, (sq r c hr hc).1]
      ext <;> simp <;> ring
  -- the formula
  have hform : ∀ r, r < n → ∀ c, c < n →
      Q (r, c) = ((Q (0, 0)).1 + r * R.1 + c * C.1, (Q (0, 0)).2 + r * R.2 + c * C.2) := by
    intro r
    induction r with
    | zero =>
      intro _ c
      induction c with
      | zero => intro _; simp
      | succ c ih =>
        intro hc
        have := hV 0 (by omega) c hc
        rw [Prod.ext_iff] at this ⊢
        simp only [pos_sub_fst, pos_sub_snd] at this
        rw [ih (by omega)] at this
        push_cast at this ⊢; constructor <;> linarith [this.1, this.2]
    | succ r ih =>
      intro hr c hc
      have := hH c hc r hr
      rw [Prod.ext_iff] at this ⊢
      simp only [pos_sub_fst, pos_sub_snd] at this
      rw [ih (by omega) c hc] at this
      push_cast at this ⊢; constructor <;> linarith [this.1, this.2]
  -- `R` and `C` are perpendicular unit vectors, so they form a symmetry
  have hRu := adjR 0 0 (by omega) (by omega)
  have hCu := adjC 0 0 (by omega) (by omega)
  have hRC : Q (1, 0) ≠ Q (0, 1) := hi (1, 0) (0, 1) (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by simp only; omega) (by intro h; simp only [Prod.mk.injEq] at h; omega)
  have hRC' := (sq 0 0 (by omega) (by omega)).2
  refine ⟨⟨R.1, C.1, R.2, C.2⟩, ?_, fun a h1 h2 => ?_⟩
  · obtain ⟨q1, q2⟩ := Q (0, 0)
    rw [hR, hC]
    rcases nb_cases hRu with h | h | h | h <;> rcases nb_cases hCu with h' | h' | h' | h' <;>
    simp only [h, h', ne_eq, Prod.mk.injEq, Prod.ext_iff, pos_sub_fst, pos_sub_snd,
      not_true_eq_false, and_true, true_and] at hRC hRC' ⊢ <;>
    first | omega | (simp [symmetries]; try omega)
  · rw [show a = (a.1, a.2) from rfl, hform a.1 h1 a.2 h2]
    ext <;> simp [toPos] <;> ring

-- [Claude] the node in cell `a` (any string if there is none)
open Classical in
noncomputable def nodeAt (adj : AdjMap) (coord : String → ℕ × ℕ) (a : ℕ × ℕ) : String :=
  if h : ∃ s ∈ adj, coord s = a then Classical.choose h else ""

-- [Claude]
theorem nodeAt_spec {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} (g : GridData adj n coord)
    {a : ℕ × ℕ} (h1 : a.1 < n) (h2 : a.2 < n) :
    nodeAt adj coord a ∈ adj ∧ coord (nodeAt adj coord a) = a := by
  have h : ∃ s ∈ adj, coord s = a := by
    obtain ⟨s, hs, hsa⟩ := g.surj a.1 h1 a.2 h2; exact ⟨s, hs, by simp [hsa]⟩
  unfold nodeAt; rw [dif_pos h]; exact Classical.choose_spec h

-- [Claude]
theorem isNeighbor_iff {x y : Option Pos} :
    isNeighbor x y ↔ ∃ p q, x = some p ∧ y = some q ∧ manhattanDist p q = 1 := by
  cases x <;> cases y <;> simp [isNeighbor]

-- [Claude] any layout satisfying `posMapIsGrid` is the grid, rotated or reflected and shifted
theorem rigid {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ} (g : GridData adj n coord)
    (hn : 2 ≤ n) {pos : PosMap} (hpos : posMapIsGrid adj pos) :
    ∃ A ∈ symmetries, ∃ P0 : Pos, ∀ v ∈ adj, pos[v]? = some (A * toPos (coord v) + P0) := by
  -- every node has a neighbour, hence a position
  have hhas : ∀ v ∈ adj, ∃ p, pos[v]? = some p := by
    intro v hv
    obtain ⟨b1, b2⟩ := g.bound v hv
    obtain ⟨w, hw, hwc⟩ : ∃ w ∈ adj, gridNb (coord v) (coord w) := by
      by_cases h : (coord v).1 + 1 < n
      · obtain ⟨w, hw, hwc⟩ := g.surj ((coord v).1 + 1) h (coord v).2 b2
        exact ⟨w, hw, by rw [hwc]; unfold gridNb; simp⟩
      · obtain ⟨w, hw, hwc⟩ := g.surj ((coord v).1 - 1) (by omega) (coord v).2 b2
        exact ⟨w, hw, by rw [hwc]; unfold gridNb; simp; omega⟩
    obtain ⟨p, q, hp, -, -⟩ := isNeighbor_iff.1 (hpos.1 v w ((g.adj_iff v w).2 ⟨hv, hw, hwc⟩))
    exact ⟨p, hp⟩
  set Q : ℕ × ℕ → Pos := fun a => pos.getD (nodeAt adj coord a) 0 with hQ
  have hQv : ∀ v ∈ adj, pos[v]? = some (Q (coord v)) := by
    intro v hv
    obtain ⟨b1, b2⟩ := g.bound v hv
    obtain ⟨hn1, hn2⟩ := nodeAt_spec g b1 b2
    have : nodeAt adj coord (coord v) = v := g.inj _ hn1 v hv hn2
    obtain ⟨p, hp⟩ := hhas v hv
    rw [hp, hQ]; simp only [this, HashMap.getD_eq_getD_getElem?, hp, Option.getD_some]
  have hQa : ∀ a : ℕ × ℕ, a.1 < n → a.2 < n → pos[nodeAt adj coord a]? = some (Q a) := by
    intro a h1 h2
    obtain ⟨hn1, hn2⟩ := nodeAt_spec g h1 h2
    have := hQv _ hn1; rwa [hn2] at this
  obtain ⟨A, hA, hform⟩ := rigid_fun n hn Q
    (fun a b h1 h2 h3 h4 hnb => by
      obtain ⟨ha1, ha2⟩ := nodeAt_spec g h1 h2
      obtain ⟨hb1, hb2⟩ := nodeAt_spec g h3 h4
      have := hpos.1 _ _ ((g.adj_iff _ _).2 ⟨ha1, hb1, by rw [ha2, hb2]; exact hnb⟩)
      obtain ⟨p, q, hp, hq, hpq⟩ := isNeighbor_iff.1 this
      rw [hQa a h1 h2] at hp; rw [hQa b h3 h4] at hq
      simp only [Option.some.injEq] at hp hq; rw [hp, hq]; exact hpq)
    (fun a b h1 h2 h3 h4 hab => by
      obtain ⟨ha1, ha2⟩ := nodeAt_spec g h1 h2
      obtain ⟨hb1, hb2⟩ := nodeAt_spec g h3 h4
      refine hpos.2 _ _ (Q a) (Q b) ⟨hQa a h1 h2, hQa b h3 h4, ?_⟩
      intro h; apply hab; rw [← ha2, ← hb2, h])
  refine ⟨A, hA, Q (0, 0), fun v hv => ?_⟩
  obtain ⟨b1, b2⟩ := g.bound v hv
  rw [hQv v hv, hform _ b1 b2]

/-! ## 13. The clues determine the answer (Claude-generated)

If `B * cₖ + t = fₖ` for the three clues, then `B` and `t` are determined: the
clue differences `(18, -29)` and `(-9, -5)` are independent (determinant `-351`),
so the cell differences are too, and a matrix is fixed by two independent
vectors. Any matrix `B` works here, not only the 8 symmetries. -/

-- [Claude]
theorem clue_unique (B B' : Matrix) (t t' c1 c2 c3 c4 : Pos)
    (h1 : B * c1 + t = (47, 30)) (h2 : B * c2 + t = (29, 59)) (h3 : B * c3 + t = (56, 35))
    (h1' : B' * c1 + t' = (47, 30)) (h2' : B' * c2 + t' = (29, 59))
    (h3' : B' * c3 + t' = (56, 35)) :
    B * c4 + t = B' * c4 + t' := by
  obtain ⟨a, b, c, d⟩ := B
  obtain ⟨a', b', c', d'⟩ := B'
  obtain ⟨x1, y1⟩ := c1; obtain ⟨x2, y2⟩ := c2; obtain ⟨x3, y3⟩ := c3; obtain ⟨x4, y4⟩ := c4
  obtain ⟨t1, t2⟩ := t; obtain ⟨t1', t2'⟩ := t'
  simp only [Prod.ext_iff, pos_add_fst, pos_add_snd, mat_mul_fst, mat_mul_snd] at *
  obtain ⟨h1a, h1b⟩ := h1; obtain ⟨h2a, h2b⟩ := h2; obtain ⟨h3a, h3b⟩ := h3
  obtain ⟨h1a', h1b'⟩ := h1'; obtain ⟨h2a', h2b'⟩ := h2'; obtain ⟨h3a', h3b'⟩ := h3'
  -- the two cell differences are independent
  have hΔ : (a * d - b * c) * ((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) = -351 := by
    linear_combination (c * (x1 - x3) + d * (y1 - y3)) * (h1a - h2a)
      + 18 * (h1b - h3b) - (a * (x1 - x3) + b * (y1 - y3)) * (h1b - h2b) + 29 * (h1a - h3a)
  have hΔ0 : (x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3) ≠ 0 := by
    intro h; rw [h, mul_zero] at hΔ; norm_num at hΔ
  -- so the matrices agree
  have ea : (a - a') * ((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) = 0 := by
    linear_combination (y1 - y3) * (h1a - h2a - h1a' + h2a') - (y1 - y2) * (h1a - h3a - h1a' + h3a')
  have eb : (b - b') * ((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) = 0 := by
    linear_combination (x1 - x2) * (h1a - h3a - h1a' + h3a') - (x1 - x3) * (h1a - h2a - h1a' + h2a')
  have ec : (c - c') * ((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) = 0 := by
    linear_combination (y1 - y3) * (h1b - h2b - h1b' + h2b') - (y1 - y2) * (h1b - h3b - h1b' + h3b')
  have ed : (d - d') * ((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) = 0 := by
    linear_combination (x1 - x2) * (h1b - h3b - h1b' + h3b') - (x1 - x3) * (h1b - h2b - h1b' + h2b')
  have ha := sub_eq_zero.1 ((mul_eq_zero.1 ea).resolve_right hΔ0)
  have hb := sub_eq_zero.1 ((mul_eq_zero.1 eb).resolve_right hΔ0)
  have hc := sub_eq_zero.1 ((mul_eq_zero.1 ec).resolve_right hΔ0)
  have hd := sub_eq_zero.1 ((mul_eq_zero.1 ed).resolve_right hΔ0)
  subst ha hb hc hd
  constructor <;> linarith

/-! ## 14. `transformNeeded` (Claude-generated) -/

-- [Claude] the clue map in `part2`
def fixedMap : PosMap := HashMap.ofList [("1", (47, 30)), ("2", (29, 59)), ("3", (56, 35))]

-- [Claude]
theorem fixed_pairwise : List.Pairwise (fun (a b : String × Pos) => (a.1 == b.1) = false)
    [("1", ((47 : ℤ), (30 : ℤ))), ("2", (29, 59)), ("3", (56, 35))] := by
  decide

-- [Claude]
theorem mem_fixedMap (k : String) : k ∈ fixedMap ↔ k = "1" ∨ k = "2" ∨ k = "3" := by
  unfold fixedMap; rw [HashMap.mem_ofList]; simp

-- [Claude] the clue at each key
def clue (k : String) : Pos :=
  if k = "1" then (47, 30) else if k = "2" then (29, 59) else (56, 35)

-- [Claude]
theorem fixedMap_get! {k : String} (hk : k = "1" ∨ k = "2" ∨ k = "3") : fixedMap[k]! = clue k := by
  apply getElem!_of_getElem?
  rcases hk with rfl | rfl | rfl
  · exact HashMap.getElem?_ofList_of_mem (k := "1") (by decide) fixed_pairwise (by simp [clue])
  · exact HashMap.getElem?_ofList_of_mem (k := "2") (by decide) fixed_pairwise (by simp [clue])
  · exact HashMap.getElem?_ofList_of_mem (k := "3") (by decide) fixed_pairwise (by simp [clue])

-- [Claude]
theorem head!_mem_of_ne_nil {l : List String} (h : l ≠ []) : l.head! ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x t => simp

-- [Claude] what a successful `transformNeeded` means
theorem transformNeeded_sound {q : PosMap} {r : PosMap × Pos}
    (h : transformNeeded fixedMap q = some r) :
    r.1 = q ∧ ∀ k, (k = "1" ∨ k = "2" ∨ k = "3") → clue k - q[k]! = r.2 := by
  unfold transformNeeded at h
  dsimp only at h
  split_ifs at h with h0 hall
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨rfl, fun k hk => ?_⟩
  have hk' : k ∈ fixedMap.keys := HashMap.mem_keys.2 ((mem_fixedMap k).2 hk)
  have := List.all_eq_true.1 hall k hk'
  rw [decide_eq_true_eq, fixedMap_get! hk] at this
  exact this

-- [Claude] `transformNeeded` succeeds when the clues are matched up to one shift
theorem transformNeeded_complete {q : PosMap} {δ : Pos}
    (h : ∀ k, (k = "1" ∨ k = "2" ∨ k = "3") → clue k - q[k]! = δ) :
    ∃ r, transformNeeded fixedMap q = some r := by
  have hne : fixedMap.keys ≠ [] := by
    intro h0
    have : "1" ∈ fixedMap.keys := HashMap.mem_keys.2 ((mem_fixedMap _).2 (Or.inl rfl))
    rw [h0] at this; simp at this
  have hkeys : ∀ k ∈ fixedMap.keys, k = "1" ∨ k = "2" ∨ k = "3" :=
    fun k hk => (mem_fixedMap k).1 (HashMap.mem_keys.1 hk)
  unfold transformNeeded
  dsimp only
  rw [dif_pos (List.length_pos_of_ne_nil hne)]
  have hhead := hkeys _ (head!_mem_of_ne_nil hne)
  rw [if_pos]
  · exact ⟨_, rfl⟩
  · rw [List.all_eq_true]
    intro k hk
    rw [decide_eq_true_eq, fixedMap_get! (hkeys k hk), fixedMap_get! hhead, h k (hkeys k hk),
      h _ hhead]

/-! ## 15. Main theorem, part 2 (Claude-generated) -/

-- [Claude] `part2Spec` with the matrix restricted to the 8 symmetries: the puzzle's promise
def part2SpecAxis (adj : AdjMap) (p : Pos) : Prop :=
  ∃ pos : PosMap,
    posMapIsGrid adj pos
    ∧ ∃ M ∈ symmetries, ∃ (delta p1 p2 p3 p2026 : Pos),
      pos["1"]? = some p1 ∧ pos["2"]? = some p2 ∧ pos["3"]? = some p3 ∧ pos["2026"]? = some p2026
      ∧ M * p1 + delta = (47, 30)
      ∧ M * p2 + delta = (29, 59)
      ∧ M * p3 + delta = (56, 35)
      ∧ M * p2026 + delta = p

section main
variable {adj : AdjMap} {n : ℕ} {coord : String → ℕ × ℕ}

-- [Claude] any solution of the spec, in grid coordinates: `p = B * c₂₀₂₆ + t` with the clues
-- satisfied, and `B` a symmetry whenever the spec's matrix is
theorem spec_affine (g : GridData adj n coord) (hn : 2 ≤ n)
    (hkeys : "1" ∈ adj ∧ "2" ∈ adj ∧ "3" ∈ adj ∧ "2026" ∈ adj) {pos : PosMap}
    (hpos : posMapIsGrid adj pos) {M : Matrix} {delta p1 p2 p3 p2026 p : Pos}
    (e1 : pos["1"]? = some p1) (e2 : pos["2"]? = some p2) (e3 : pos["3"]? = some p3)
    (e4 : pos["2026"]? = some p2026)
    (f1 : M * p1 + delta = (47, 30)) (f2 : M * p2 + delta = (29, 59))
    (f3 : M * p3 + delta = (56, 35)) (f4 : M * p2026 + delta = p) :
    ∃ A ∈ symmetries, ∃ t : Pos,
      (M * A) * toPos (coord "1") + t = (47, 30) ∧ (M * A) * toPos (coord "2") + t = (29, 59) ∧
      (M * A) * toPos (coord "3") + t = (56, 35) ∧ (M * A) * toPos (coord "2026") + t = p := by
  obtain ⟨A, hA, P0, hform⟩ := rigid g hn hpos
  have key : ∀ k pk, k ∈ adj → pos[k]? = some pk → M * pk + delta = (M * A) * toPos (coord k) + (M * P0 + delta) := by
    intro k pk hk e
    rw [hform k hk, Option.some.injEq] at e
    rw [← e, mat_mul_add, mat_mul_mul]
    ext <;> simp <;> ring
  refine ⟨A, hA, M * P0 + delta, ?_, ?_, ?_, ?_⟩
  · rw [← key _ _ hkeys.1 e1, f1]
  · rw [← key _ _ hkeys.2.1 e2, f2]
  · rw [← key _ _ hkeys.2.2.1 e3, f3]
  · rw [← key _ _ hkeys.2.2.2 e4, f4]

end main

-- [Claude] if the puzzle has an axis-aligned solution, `part2` satisfies the spec, and it is the
-- only answer the spec allows (with any matrix)
theorem Part2IsValid (adj : AdjMap) (n : ℕ) (hn : 2 ≤ n) (hgrid : IsSquareGrid adj n)
    (hkeys : "1" ∈ adj ∧ "2" ∈ adj ∧ "3" ∈ adj ∧ "2026" ∈ adj)
    (haxis : ∃ p, part2SpecAxis adj p) :
    part2Spec adj (part2 adj) ∧ ∀ p, part2Spec adj p → p = part2 adj := by
  obtain ⟨coord, g⟩ := hgrid
  -- the starting corner
  set corners := (adj.filter (fun _ v => decide (v.size = 2))).keys with hcorners
  have hmemc : ∀ v, v ∈ corners ↔ v ∈ adj ∧ (adj.getD v ∅).size = 2 := by
    intro v
    rw [hcorners, HashMap.mem_keys, HashMap.mem_filter]
    constructor
    · rintro ⟨hv, hs⟩
      refine ⟨hv, ?_⟩
      rw [HashMap.getD_eq_getD_getElem?, HashMap.getElem?_eq_some_getElem hv]; simpa using hs
    · rintro ⟨hv, hs⟩
      refine ⟨hv, ?_⟩
      rw [HashMap.getD_eq_getD_getElem?, HashMap.getElem?_eq_some_getElem hv] at hs; simpa using hs
  obtain ⟨z, hz, hzc⟩ := g.surj 0 (by omega) 0 (by omega)
  have hzcor : z ∈ corners := (hmemc z).2 ⟨hz, by
    rw [size_nbrs g hz, deg_eq_two_iff n hn _ (by rw [hzc]; omega) (by rw [hzc]; omega), hzc]
    unfold IsCornerCell; simp⟩
  have hne : corners ≠ [] := List.ne_nil_of_mem hzcor
  have hc0mem : corners[0]! ∈ corners := by
    rw [getElem!_pos corners 0 (List.length_pos_of_ne_nil hne)]; exact List.getElem_mem _
  obtain ⟨hc0, hc0s⟩ := (hmemc _).1 hc0mem
  have hcorner : IsCornerCell n (coord corners[0]!) := by
    rw [size_nbrs g hc0] at hc0s
    exact (deg_eq_two_iff n hn _ (g.bound _ hc0).1 (g.bound _ hc0).2).1 hc0s
  -- the code's layout
  obtain ⟨c', g', hall, hsub⟩ := buildPositions_spec g hn hc0 hcorner
  set pos := buildPositions adj corners[0]! with hpos
  set cell : String → Pos := fun k => toPos (c' k) with hcell
  have hposgrid : posMapIsGrid adj pos := by
    refine ⟨fun s1 s2 h => ?_, fun s1 s2 p1 p2 ⟨h1, h2, hne⟩ => ?_⟩
    · obtain ⟨hs1, hs2, hnb⟩ := (g'.adj_iff s1 s2).1 h
      rw [hall s1 hs1, hall s2 hs2, isNeighbor_iff]
      refine ⟨_, _, rfl, rfl, ?_⟩
      unfold gridNb at hnb; unfold manhattanDist; simp only [toPos]; omega
    · have hs1 := hsub s1 p1 h1
      have hs2 := hsub s2 p2 h2
      rw [hall s1 hs1, Option.some.injEq] at h1
      rw [hall s2 hs2, Option.some.injEq] at h2
      rw [← h1, ← h2]
      intro h; apply hne; apply g'.inj s1 hs1 s2 hs2
      simp only [toPos, Prod.mk.injEq, Nat.cast_inj] at h; ext <;> simp [h.1, h.2]
  -- the axis-aligned solution, in the code's coordinates, gives a transform that passes
  obtain ⟨p0, posA, hposA, M, hM, deltaA, q1, q2, q3, q4, e1, e2, e3, e4, f1, f2, f3, f4⟩ := haxis
  obtain ⟨A, hA, tA, g1, g2, g3, -⟩ := spec_affine g' hn hkeys hposA e1 e2 e3 e4 f1 f2 f3 f4
  have hX : M * A ∈ symmetries := mul_mem_symmetries M hM A hA
  have hlook : ∀ (X : Matrix) (k : String), k ∈ adj → (mapPos X pos)[k]! = X * cell k := by
    intro X k hk
    apply getElem!_of_getElem?
    rw [mapPos_getElem?, hall k hk]; rfl
  have hclues : ∀ k, (k = "1" ∨ k = "2" ∨ k = "3") → k ∈ adj := by
    rintro k (rfl | rfl | rfl)
    · exact hkeys.1
    · exact hkeys.2.1
    · exact hkeys.2.2.1
  obtain ⟨r0, hr0⟩ := transformNeeded_complete (q := mapPos (M * A) pos) (δ := tA) (by
    rintro k (rfl | rfl | rfl)
    · rw [hlook _ _ hkeys.1]; simp only [clue]; rw [← g1]; ext <;> simp [hcell, toPos]
    · rw [hlook _ _ hkeys.2.1]; simp only [clue]; rw [← g2]; ext <;> simp [hcell, toPos]
    · rw [hlook _ _ hkeys.2.2.1]; simp only [clue]; rw [← g3]; ext <;> simp [hcell, toPos])
  have hlist : (allFlipsAndRotations pos).filterMap (transformNeeded fixedMap) ≠ [] := by
    intro h0
    have : r0 ∈ (allFlipsAndRotations pos).filterMap (transformNeeded fixedMap) :=
      List.mem_filterMap.2 ⟨_, by rw [allFlipsAndRotations_eq]; exact List.mem_map_of_mem hX, hr0⟩
    rw [h0] at this; simp at this
  -- the transform `part2` actually uses
  set vt := ((allFlipsAndRotations pos).filterMap (transformNeeded fixedMap)).head! with hvt
  have hvtmem : vt ∈ (allFlipsAndRotations pos).filterMap (transformNeeded fixedMap) := by
    rw [hvt]
    cases hl : (allFlipsAndRotations pos).filterMap (transformNeeded fixedMap) with
    | nil => exact absurd hl hlist
    | cons x t => simp
  obtain ⟨q, hq, hqvt⟩ := List.mem_filterMap.1 hvtmem
  rw [allFlipsAndRotations_eq, List.mem_map] at hq
  obtain ⟨X, hXs, rfl⟩ := hq
  obtain ⟨hvt1, hvt2⟩ := transformNeeded_sound hqvt
  have hpart2 : part2 adj = X * cell "2026" + vt.2 := by
    show (((allFlipsAndRotations pos).filterMap (transformNeeded fixedMap)).head!).1["2026"]! +
      (((allFlipsAndRotations pos).filterMap (transformNeeded fixedMap)).head!).2 = _
    rw [← hvt, hvt1, hlook X _ hkeys.2.2.2]
  -- the code's answer satisfies the clues with `X` and `vt.2`
  have hcl : ∀ k, (k = "1" ∨ k = "2" ∨ k = "3") → X * cell k + vt.2 = clue k := by
    intro k hk
    have := hvt2 k hk
    rw [hlook X k (hclues k hk)] at this
    rw [← this]; ext <;> simp
  have c1 := hcl "1" (Or.inl rfl); have c2 := hcl "2" (Or.inr (Or.inl rfl))
  have c3 := hcl "3" (Or.inr (Or.inr rfl))
  simp only [clue, if_true, show ("2" : String) ≠ "1" from by decide,
    show ("3" : String) ≠ "1" from by decide, show ("3" : String) ≠ "2" from by decide,
    if_false] at c1 c2 c3
  refine ⟨?_, fun p hp => ?_⟩
  · -- existence
    refine ⟨pos, hposgrid, X, vt.2, cell "1", cell "2", cell "3", cell "2026",
      hall _ hkeys.1, hall _ hkeys.2.1, hall _ hkeys.2.2.1, hall _ hkeys.2.2.2, c1, c2, c3, ?_⟩
    rw [hpart2]
  · -- uniqueness
    obtain ⟨posP, hposP, MP, deltaP, r1, r2, r3, r4, e1', e2', e3', e4', f1', f2', f3', f4'⟩ := hp
    obtain ⟨AP, -, tP, k1, k2, k3, k4⟩ := spec_affine g' hn hkeys hposP e1' e2' e3' e4' f1' f2' f3' f4'
    rw [← k4, hpart2]
    exact clue_unique _ _ _ _ _ _ _ _ k1 k2 k3 c1 c2 c3

end Day6
