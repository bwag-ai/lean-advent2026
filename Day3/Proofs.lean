import Day3.Solution
import Day3.Spec
import Mathlib

import Std.Data.HashMap
open Std

namespace Day3

/-! ## Correctness of both parts

Both sides of each theorem are the size of a finite set.
* `part1` / `part2` count pairs `(p1, p2)` (the "top edge" of a square) in `solList f g`.
* `part1Naive` / `part2Naive` count distinct corner-sets in `specSets F g hg`.
The map `φ` sending a top edge to its four corners is a bijection between them.
-/

namespace SquareProof

/-- `Nat` positions to `Int` positions, and back. -/
def ι (p : Pos) : SpecPos := ((p.1 : ℤ), (p.2 : ℤ))
def ρ (q : SpecPos) : Pos := (q.1.toNat, q.2.toNat)

/-- In-range check used by the spec's enumeration. -/
def InR (W Hh : ℕ) (q : SpecPos) : Prop := 0 ≤ q.1 ∧ q.1 < W ∧ 0 ≤ q.2 ∧ q.2 < Hh

/-- The list whose length is `doPart f g`. -/
def solList (f : Grid → Pos → Pos → Bool) (g : Grid) : List (Pos × Pos) :=
  (orderedPairs (getTrees g)).filter (f g).uncurry

/-- The list whose deduplicated length is `doPartNaive F g` (copied from the spec). -/
def specSets (F : SpecPos × SpecPos × SpecPos × SpecPos → Bool) (g : Grid) (h : g.size > 0) :
    List (Finset SpecPos) :=
  let allx : List Int := (0...g[0].size).toList.map Int.ofNat
  let ally : List Int := (0...g.size).toList.map Int.ofNat
  let allpos :=  allx.product ally
  let allquads := allpos ×ˢ allpos ×ˢ allpos ×ˢ allpos
  let keep : SpecPos × SpecPos × SpecPos × SpecPos → Bool :=
    fun (a, b, c, d) => decide <| (areTrees g [a, b, c, d]) ∧ (isSquare a b c d)
  let allsquares := allquads.filter keep |>.filter F
  let allsets : List (Finset SpecPos) := allsquares.map (fun (a, b, c, d) => [a, b, c, d].toFinset)
  allsets

/-- The four corners of the square whose top edge is `(p.1, p.2)`, written exactly as
the spec writes them so that membership in `specSets` needs no reordering. -/
def φ (p : Pos × Pos) : Finset SpecPos :=
  let a := ι p.1
  let b := ι p.2
  [a, b, a + perp (b - a), a + (b - a) + perp (b - a)].toFinset

/-- All rows have the same length (true of real puzzle inputs). -/
def IsRect (g : Grid) : Prop := ∀ i j (hi : i < g.size) (hj : j < g.size), g[i].size = g[j].size

/-! ### Step 0: setup -/

theorem pos_add (p q : Pos) : p + q = (p.1 + q.1, p.2 + q.2) := rfl

theorem doPart_eq (f : Grid → Pos → Pos → Bool) (g : Grid) :
    doPart f g = ((orderedPairs (getTrees g)).filter (f g).uncurry).length := by
  unfold doPart
  simp only
  split
  · rfl
  · rename_i h
    have : getTrees g = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, orderedPairs]

theorem getTrees_of_size_zero (g : Grid) (hg : ¬ g.size > 0) : getTrees g = [] := by
  unfold getTrees
  simp [hg]

theorem doPartNaive_of_size_zero (F : SpecPos × SpecPos × SpecPos × SpecPos → Bool) (g : Grid)
    (hg : ¬ g.size > 0) : doPartNaive F g = 0 := by
  unfold doPartNaive
  simp [hg]

/-! ### Step 1: the solution side -/

theorem mem_orderedPairs_cons {α : Type} (x : α) (rest : List α) (a b : α) :
    (a, b) ∈ orderedPairs (x :: rest) ↔ (a = x ∧ b ∈ rest) ∨ (a, b) ∈ orderedPairs rest := by
  simp only [orderedPairs, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨y, hy, rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr h
  · rintro (⟨rfl, hb⟩ | h)
    · exact Or.inl ⟨b, hb, rfl, rfl⟩
    · exact Or.inr h

theorem mem_of_mem_orderedPairs {α : Type} {l : List α} {a b : α} (h : (a, b) ∈ orderedPairs l) :
    a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [orderedPairs] at h
  | cons x rest ih =>
    rw [mem_orderedPairs_cons] at h
    rcases h with ⟨rfl, hb⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
    · obtain ⟨ha, hb⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

theorem nodup_orderedPairs {α : Type} {l : List α} (h : l.Nodup) : (orderedPairs l).Nodup := by
  induction l with
  | nil => simp [orderedPairs]
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    obtain ⟨hx, hr⟩ := h
    simp only [orderedPairs]
    rw [List.nodup_append]
    refine ⟨hr.map (fun a b hab => (Prod.mk.inj hab).2), ih hr, ?_⟩
    intro p hp q hq hpq
    simp only [List.mem_map] at hp
    obtain ⟨y, _, rfl⟩ := hp
    subst hpq
    exact hx (mem_of_mem_orderedPairs hq).1

theorem mem_orderedPairs_of_lt {l : List Pos} (hl : l.Pairwise (fun p q => p.1 ≤ q.1))
    {a b : Pos} (ha : a ∈ l) (hb : b ∈ l) (hab : a.1 < b.1) : (a, b) ∈ orderedPairs l := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    rw [List.pairwise_cons] at hl
    rw [mem_orderedPairs_cons]
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · omega
      · exact Or.inl ⟨rfl, hb⟩
    · rcases hb with rfl | hb
      · have := hl.1 a ha
        omega
      · exact Or.inr (ih hl.2 ha hb)

theorem mem_getTrees (g : Grid) (hg : g.size > 0) (p : Pos) :
    p ∈ getTrees g ↔ p.1 < g[0].size ∧ IsTree g p := by
  obtain ⟨x, y⟩ := p
  unfold getTrees
  simp only [hg, ↓reduceDIte]
  simp only [List.mem_filter, List.pair_mem_product, ← List.range_eq_toList_rco, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx, _⟩, ht⟩
    exact ⟨hx, ht⟩
  · rintro ⟨hx, ht⟩
    exact ⟨⟨hx, ht.member.hy⟩, ht⟩

theorem nodup_getTrees (g : Grid) : (getTrees g).Nodup := by
  unfold getTrees
  split
  · rw [← List.range_eq_toList_rco, ← List.range_eq_toList_rco]
    exact (List.Nodup.product List.nodup_range List.nodup_range).filter _
  · simp

theorem pairwise_product_fst {β : Type} {l₁ : List ℕ} (l₂ : List β) (h : l₁.Pairwise (· < ·)) :
    (l₁.product l₂).Pairwise (fun p q => p.1 ≤ q.1) := by
  unfold List.product
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => _root_.le_refl a)
  · refine h.imp ?_
    intro a b hab x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨u, _, rfl⟩ := hx
    obtain ⟨v, _, rfl⟩ := hy
    exact Nat.le_of_lt hab

theorem pairwise_getTrees (g : Grid) : (getTrees g).Pairwise (fun p q => p.1 ≤ q.1) := by
  unfold getTrees
  split
  · rw [← List.range_eq_toList_rco, ← List.range_eq_toList_rco]
    exact (pairwise_product_fst _ List.pairwise_lt_range).filter _
  · simp

theorem mem_solList (f : Grid → Pos → Pos → Bool) (g : Grid) (hg : g.size > 0)
    (hf : ∀ a b, f g a b = true → a.1 < b.1 ∧ IsTree g a ∧ IsTree g b) (p : Pos × Pos) :
    p ∈ solList f g ↔ p.1.1 < g[0].size ∧ p.2.1 < g[0].size ∧ f g p.1 p.2 = true := by
  obtain ⟨a, b⟩ := p
  unfold solList
  rw [List.mem_filter]
  simp only [Function.uncurry_apply_pair]
  constructor
  · rintro ⟨hmem, htop⟩
    obtain ⟨ha, hb⟩ := mem_of_mem_orderedPairs hmem
    rw [mem_getTrees g hg] at ha hb
    exact ⟨ha.1, hb.1, htop⟩
  · rintro ⟨ha, hb, htop⟩
    have h := hf a b htop
    refine ⟨mem_orderedPairs_of_lt (pairwise_getTrees g) ((mem_getTrees g hg a).2 ⟨ha, h.2.1⟩)
      ((mem_getTrees g hg b).2 ⟨hb, h.2.2⟩) h.1, htop⟩

theorem doPart_eq_card (f : Grid → Pos → Pos → Bool) (g : Grid) :
    doPart f g = (solList f g).toFinset.card := by
  unfold solList
  rw [List.toFinset_card_of_nodup ((nodup_orderedPairs (nodup_getTrees g)).filter _)]
  rw [doPart_eq]

theorem solList_of_size_zero (f : Grid → Pos → Pos → Bool) (g : Grid) (hg : ¬ g.size > 0) :
    (solList f g).toFinset.card = 0 := by
  simp [solList, getTrees_of_size_zero g hg, orderedPairs]

/-! ### Step 2: the spec side -/

theorem mem_ofNat_range (n : ℕ) (z : ℤ) : z ∈ (0...n).toList.map Int.ofNat ↔ 0 ≤ z ∧ z < n := by
  rw [← List.range_eq_toList_rco]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    simp only [Int.ofNat_eq_natCast]
    omega
  · rintro ⟨h0, h1⟩
    exact ⟨z.toNat, by omega, by simp [Int.toNat_of_nonneg h0]⟩

theorem mem_specSets (F : SpecPos × SpecPos × SpecPos × SpecPos → Bool) (g : Grid)
    (hg : g.size > 0) (s : Finset SpecPos) :
    s ∈ specSets F g hg ↔ ∃ a b c d : SpecPos,
      InR g[0].size g.size a ∧ InR g[0].size g.size b ∧
      InR g[0].size g.size c ∧ InR g[0].size g.size d ∧
      areTrees g [a, b, c, d] ∧ isSquare a b c d ∧ F (a, b, c, d) = true ∧
      [a, b, c, d].toFinset = s := by
  unfold specSets
  simp only [List.mem_map, List.mem_filter, Prod.exists, List.mem_product, decide_eq_true_eq]
  simp only [List.pair_mem_product, mem_ofNat_range, InR, and_assoc]

theorem doPartNaive_eq_card (F : SpecPos × SpecPos × SpecPos × SpecPos → Bool) (g : Grid)
    (hg : g.size > 0) : doPartNaive F g = (specSets F g hg).toFinset.card := by
  unfold doPartNaive
  simp only [hg, ↓reduceDIte]
  rw [List.card_toFinset]
  rfl

/-! ### Step 3: translating between `Pos` and `SpecPos` -/

theorem isSpecPosTree_iff (g : Grid) (q : SpecPos) (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2) :
    isSpecPosTree g q ↔ IsTree g (ρ q) := by
  obtain ⟨x, y⟩ := q
  simp only at h1 h2
  unfold isSpecPosTree ρ
  constructor
  · rintro ⟨_, ⟨_, hy⟩, ⟨_, hx⟩, hv⟩
    simp only at hy hx hv
    exact ⟨⟨by simp only; omega, by simp only; omega⟩, hv⟩
  · rintro ⟨⟨hy, hx⟩, hv⟩
    simp only at hy hx hv
    refine ⟨by omega, ⟨h2, by omega⟩, ⟨h1, ?_⟩, hv⟩
    simp only
    omega

theorem ρ_ι (p : Pos) : ρ (ι p) = p := by
  simp [ρ, ι]

theorem ι_ρ (q : SpecPos) (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2) : ι (ρ q) = q := by
  obtain ⟨x, y⟩ := q
  simp only at h1 h2
  simp [ρ, ι, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]

theorem isSpecPosTree_ι (g : Grid) (p : Pos) : isSpecPosTree g (ι p) ↔ IsTree g p := by
  rw [isSpecPosTree_iff g (ι p) (by simp [ι]) (by simp [ι]), ρ_ι]

/-! ### Step 4 (shared): `φ` is one-to-one on top edges

For a top edge `p1 → p2` going right and not down (`p1.1 < p2.1`, `p2.2 ≤ p1.2`), the corner
`ι p1` is the least corner in (x, then y) order, and `ι p2` is the least in (y, then -x)
order. So the corner set determines the edge. -/

theorem φ_extreme (p1 p2 : Pos) (hx : p1.1 < p2.1) (hy : p2.2 ≤ p1.2) (z : SpecPos)
    (hz : z ∈ φ (p1, p2)) :
    ((p1.1 : ℤ) < z.1 ∨ ((p1.1 : ℤ) = z.1 ∧ (p1.2 : ℤ) ≤ z.2)) ∧
      ((p2.2 : ℤ) < z.2 ∨ ((p2.2 : ℤ) = z.2 ∧ z.1 ≤ (p2.1 : ℤ))) := by
  obtain ⟨x1, y1⟩ := p1
  obtain ⟨x2, y2⟩ := p2
  simp only at hx hy
  simp only [φ, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [ι, perp, Prod.mk_sub_mk, Prod.mk_add_mk, true_and] <;> omega

theorem φ_inj_of (p q : Pos × Pos) (hp : p.1.1 < p.2.1 ∧ p.2.2 ≤ p.1.2)
    (hq : q.1.1 < q.2.1 ∧ q.2.2 ≤ q.1.2) (h : φ p = φ q) : p = q := by
  obtain ⟨⟨px1, py1⟩, ⟨px2, py2⟩⟩ := p
  obtain ⟨⟨qx1, qy1⟩, ⟨qx2, qy2⟩⟩ := q
  simp only at hp hq
  have m1 : ι (px1, py1) ∈ φ ((qx1, qy1), (qx2, qy2)) := by rw [← h]; simp [φ]
  have m2 : ι (px2, py2) ∈ φ ((qx1, qy1), (qx2, qy2)) := by rw [← h]; simp [φ]
  have m3 : ι (qx1, qy1) ∈ φ ((px1, py1), (px2, py2)) := by rw [h]; simp [φ]
  have m4 : ι (qx2, qy2) ∈ φ ((px1, py1), (px2, py2)) := by rw [h]; simp [φ]
  have e1 := φ_extreme _ _ hq.1 hq.2 _ m1
  have e2 := φ_extreme _ _ hq.1 hq.2 _ m2
  have e3 := φ_extreme _ _ hp.1 hp.2 _ m3
  have e4 := φ_extreme _ _ hp.1 hp.2 _ m4
  simp only [ι] at e1 e2 e3 e4
  simp only [Prod.mk.injEq]
  omega

/-! ### Part 1 -/

theorem isTopOfSquare_iff (g : Grid) (p1 p2 : Pos) :
    isTopOfSquare g p1 p2 = true ↔
      p1.1 < p2.1 ∧ p1.2 = p2.2 ∧ IsTree g p1 ∧ IsTree g p2 ∧
      IsTree g (p1.1, p1.2 + (p2.1 - p1.1)) ∧ IsTree g (p2.1, p2.2 + (p2.1 - p1.1)) := by
  unfold isTopOfSquare areAllTrees
  split_ifs with h1 h2
  · simp only [false_iff]
    omega
  · simp only [false_iff]
    omega
  · simp only [decide_eq_true_eq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, pos_add]
    constructor
    · rintro ⟨t1, t2, t3, t4⟩
      exact ⟨by omega, by omega, t1, t2, by simpa using t3, by simpa using t4⟩
    · rintro ⟨_, _, t1, t2, t3, t4⟩
      exact ⟨t1, t2, by simpa using t3, by simpa using t4⟩

theorem hf1 (g : Grid) : ∀ a b, isTopOfSquare g a b = true → a.1 < b.1 ∧ IsTree g a ∧ IsTree g b :=
  fun a b h => let t := (isTopOfSquare_iff g a b).1 h; ⟨t.1, t.2.2.1, t.2.2.2.1⟩

theorem φ_mem1 (g : Grid) (hg : g.size > 0) (p : Pos × Pos) (hp : p ∈ solList isTopOfSquare g) :
    φ p ∈ specSets part1Filter g hg := by
  obtain ⟨hx1, hx2, ht⟩ := (mem_solList _ g hg (hf1 g) p).1 hp
  rw [isTopOfSquare_iff] at ht
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ := p
  obtain ⟨hlt, hyeq, t1, t2, t3, t4⟩ := ht
  simp only at hx1 hx2 hlt hyeq t1 t2 t3 t4
  subst hyeq
  have h1 := t1.member.hy
  have h3 := t3.member.hy
  simp only at h1 h3
  have hc : ι (x1, y1) + perp (ι (x2, y1) - ι (x1, y1)) = ι (x1, y1 + (x2 - x1)) := by
    simp only [ι, perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  have hd : ι (x1, y1) + (ι (x2, y1) - ι (x1, y1)) + perp (ι (x2, y1) - ι (x1, y1)) =
      ι (x2, y1 + (x2 - x1)) := by
    simp only [ι, perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  unfold φ
  simp only
  rw [mem_specSets]
  refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [InR, ι]; omega
  · simp only [InR, ι]; omega
  · rw [hc]; simp only [InR, ι]; omega
  · rw [hd]; simp only [InR, ι]; omega
  · simp only [areTrees, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    rw [hc, hd, isSpecPosTree_ι, isSpecPosTree_ι, isSpecPosTree_ι, isSpecPosTree_ι]
    exact ⟨t1, t2, t3, t4⟩
  · simp only [isSquare, and_true]
    intro h
    have := congrArg Prod.fst h
    simp only [ι, Prod.fst_sub] at this
    omega
  · simp [part1Filter, ι]

theorem φ_surj1 (g : Grid) (hg : g.size > 0) (s : Finset SpecPos) (hs : s ∈ specSets part1Filter g hg) :
    ∃ p ∈ solList isTopOfSquare g, φ p = s := by
  rw [mem_specSets] at hs
  obtain ⟨⟨ax, ay⟩, ⟨bx, by'⟩, ⟨cx, cy⟩, ⟨dx, dy⟩, ia, ib, ic, id, htrees, hsq, hab, rfl⟩ := hs
  simp only [InR] at ia ib ic id
  simp only [part1Filter, decide_eq_true_eq] at hab
  subst hab
  simp only [isSquare, perp, Prod.mk_sub_mk, Prod.mk_add_mk, ne_eq, Prod.mk.injEq] at hsq
  obtain ⟨hne, ⟨hcx, hcy⟩, ⟨hdx, hdy⟩⟩ := hsq
  simp only [areTrees, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at htrees
  obtain ⟨ta, tb, tc, td⟩ := htrees
  rw [isSpecPosTree_iff g _ (by omega) (by omega)] at ta tb tc td
  simp only [ρ] at ta tb tc td
  rcases lt_or_gt_of_ne (show bx - ax ≠ 0 by omega) with hneg | hpos
  · -- side points left: the top edge is `d`–`c`
    refine ⟨(ρ (dx, dy), ρ (cx, cy)), ?_, ?_⟩
    · rw [mem_solList _ g hg (hf1 g), isTopOfSquare_iff]
      simp only [ρ]
      refine ⟨by omega, by omega, by omega, by omega, td, tc, ?_, ?_⟩
      · have e : (dx.toNat, dy.toNat + (cx.toNat - dx.toNat)) = (bx.toNat, ay.toNat) := by
          simp only [Prod.mk.injEq]; omega
        rw [e]; exact tb
      · have e : (cx.toNat, cy.toNat + (cx.toNat - dx.toNat)) = (ax.toNat, ay.toNat) := by
          simp only [Prod.mk.injEq]; omega
        rw [e]; exact ta
    · unfold φ
      simp only
      rw [ι_ρ _ (by omega) (by omega), ι_ρ _ (by omega) (by omega)]
      have e1 : (dx, dy) + perp ((cx, cy) - (dx, dy)) = (bx, ay) := by
        simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega
      have e2 : (dx, dy) + ((cx, cy) - (dx, dy)) + perp ((cx, cy) - (dx, dy)) = (ax, ay) := by
        simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega
      rw [e1, e2]
      ext z
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      tauto
  · -- side points right: the top edge is `a`–`b`
    refine ⟨(ρ (ax, ay), ρ (bx, ay)), ?_, ?_⟩
    · rw [mem_solList _ g hg (hf1 g), isTopOfSquare_iff]
      simp only [ρ]
      refine ⟨by omega, by omega, by omega, trivial, ta, tb, ?_, ?_⟩
      · have e : (ax.toNat, ay.toNat + (bx.toNat - ax.toNat)) = (cx.toNat, cy.toNat) := by
          simp only [Prod.mk.injEq]; omega
        rw [e]; exact tc
      · have e : (bx.toNat, ay.toNat + (bx.toNat - ax.toNat)) = (dx.toNat, dy.toNat) := by
          simp only [Prod.mk.injEq]; omega
        rw [e]; exact td
    · unfold φ
      simp only
      rw [ι_ρ _ (by omega) (by omega), ι_ρ _ (by omega) (by omega)]
      have e1 : (ax, ay) + perp ((bx, ay) - (ax, ay)) = (cx, cy) := by
        simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega
      have e2 : (ax, ay) + ((bx, ay) - (ax, ay)) + perp ((bx, ay) - (ax, ay)) = (dx, dy) := by
        simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega
      rw [e1, e2]

theorem card_eq1 (g : Grid) (hg : g.size > 0) :
    (solList isTopOfSquare g).toFinset.card = (specSets part1Filter g hg).toFinset.card := by
  apply Finset.card_bij (fun p _ => φ p)
  · intro p hp
    rw [List.mem_toFinset] at hp ⊢
    exact φ_mem1 g hg p hp
  · intro p hp q hq h
    rw [List.mem_toFinset] at hp hq
    have tp := (isTopOfSquare_iff g _ _).1 ((mem_solList _ g hg (hf1 g) p).1 hp).2.2
    have tq := (isTopOfSquare_iff g _ _).1 ((mem_solList _ g hg (hf1 g) q).1 hq).2.2
    exact φ_inj_of p q ⟨tp.1, by omega⟩ ⟨tq.1, by omega⟩ h
  · intro s hs
    rw [List.mem_toFinset] at hs
    obtain ⟨p, hp, rfl⟩ := φ_surj1 g hg s hs
    exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩

/-! ### Part 2 -/

theorem isTopLeftOfRotatedSquare_iff (g : Grid) (p1 p2 : Pos) :
    isTopLeftOfRotatedSquare g p1 p2 = true ↔
      p1.1 < p2.1 ∧ p2.2 ≤ p1.2 ∧ IsTree g p1 ∧ IsTree g p2 ∧
      IsTree g (p1.1 + (p1.2 - p2.2), p1.2 + (p2.1 - p1.1)) ∧
      IsTree g (p2.1 + (p1.2 - p2.2), p2.2 + (p2.1 - p1.1)) := by
  unfold isTopLeftOfRotatedSquare areAllTrees
  split_ifs with h1 h2
  · simp only [false_iff]
    omega
  · simp only [false_iff]
    omega
  · simp only [decide_eq_true_eq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, pos_add]
    constructor
    · rintro ⟨t1, t2, t3, t4⟩
      exact ⟨by omega, by omega, t1, t2, t3, t4⟩
    · rintro ⟨_, _, t1, t2, t3, t4⟩
      exact ⟨t1, t2, t3, t4⟩

theorem hf2 (g : Grid) :
    ∀ a b, isTopLeftOfRotatedSquare g a b = true → a.1 < b.1 ∧ IsTree g a ∧ IsTree g b :=
  fun a b h => let t := (isTopLeftOfRotatedSquare_iff g a b).1 h; ⟨t.1, t.2.2.1, t.2.2.2.1⟩

theorem φ_mem2 (g : Grid) (hg : g.size > 0) (hrect : IsRect g) (p : Pos × Pos)
    (hp : p ∈ solList isTopLeftOfRotatedSquare g) : φ p ∈ specSets (fun _ => true) g hg := by
  obtain ⟨hx1, hx2, ht⟩ := (mem_solList _ g hg (hf2 g) p).1 hp
  rw [isTopLeftOfRotatedSquare_iff] at ht
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ := p
  obtain ⟨hlt, hle, t1, t2, t3, t4⟩ := ht
  simp only at hx1 hx2 hlt hle t1 t2 t3 t4
  have h1 := t1.member.hy
  have h2 := t2.member.hy
  have h3 := t3.member.hy
  have h4 := t4.member.hy
  have w3 := t3.member.hx
  have w4 := t4.member.hx
  simp only at h1 h2 h3 h4 w3 w4
  have r3 := hrect _ 0 h3 hg
  have r4 := hrect _ 0 h4 hg
  have hc : ι (x1, y1) + perp (ι (x2, y2) - ι (x1, y1)) =
      ι (x1 + (y1 - y2), y1 + (x2 - x1)) := by
    simp only [ι, perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  have hd : ι (x1, y1) + (ι (x2, y2) - ι (x1, y1)) + perp (ι (x2, y2) - ι (x1, y1)) =
      ι (x2 + (y1 - y2), y2 + (x2 - x1)) := by
    simp only [ι, perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  unfold φ
  simp only
  rw [mem_specSets]
  refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp only [InR, ι]; omega
  · simp only [InR, ι]; omega
  · rw [hc]; simp only [InR, ι]; omega
  · rw [hd]; simp only [InR, ι]; omega
  · simp only [areTrees, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    rw [hc, hd, isSpecPosTree_ι, isSpecPosTree_ι, isSpecPosTree_ι, isSpecPosTree_ι]
    exact ⟨t1, t2, t3, t4⟩
  · simp only [isSquare, and_true]
    intro h
    have := congrArg Prod.fst h
    simp only [ι, Prod.fst_sub] at this
    omega

/-- One case of surjectivity: if `P → Q` is a valid top edge of the square `P, Q, R, S`
(with `R`, `S` the corners below `P`, `Q`), then `(ρ P, ρ Q)` is counted and maps to it. -/
theorem surj_case2 (g : Grid) (hg : g.size > 0) (P Q R S : SpecPos)
    (iP : InR g[0].size g.size P) (iQ : InR g[0].size g.size Q)
    (iR : InR g[0].size g.size R) (iS : InR g[0].size g.size S)
    (tP : isSpecPosTree g P) (tQ : isSpecPosTree g Q)
    (tR : isSpecPosTree g R) (tS : isSpecPosTree g S)
    (hx : P.1 < Q.1) (hy : Q.2 ≤ P.2)
    (hR : R = P + perp (Q - P)) (hS : S = Q + perp (Q - P)) :
    (ρ P, ρ Q) ∈ solList isTopLeftOfRotatedSquare g ∧ φ (ρ P, ρ Q) = [P, Q, R, S].toFinset := by
  obtain ⟨px, py⟩ := P
  obtain ⟨qx, qy⟩ := Q
  obtain ⟨rx, ry⟩ := R
  obtain ⟨sx, sy⟩ := S
  simp only [InR] at iP iQ iR iS
  simp only at hx hy
  simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq] at hR hS
  rw [isSpecPosTree_iff g _ (by omega) (by omega)] at tP tQ tR tS
  simp only [ρ] at tP tQ tR tS
  constructor
  · rw [mem_solList _ g hg (hf2 g), isTopLeftOfRotatedSquare_iff]
    simp only [ρ]
    refine ⟨by omega, by omega, by omega, by omega, tP, tQ, ?_, ?_⟩
    · have e : (px.toNat + (py.toNat - qy.toNat), py.toNat + (qx.toNat - px.toNat)) =
          (rx.toNat, ry.toNat) := by
        simp only [Prod.mk.injEq]; omega
      rw [e]; exact tR
    · have e : (qx.toNat + (py.toNat - qy.toNat), qy.toNat + (qx.toNat - px.toNat)) =
          (sx.toNat, sy.toNat) := by
        simp only [Prod.mk.injEq]; omega
      rw [e]; exact tS
  · unfold φ
    simp only
    rw [ι_ρ _ (by omega) (by omega), ι_ρ _ (by omega) (by omega)]
    have e1 : (px, py) + perp ((qx, qy) - (px, py)) = (rx, ry) := by
      simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega
    have e2 : (px, py) + ((qx, qy) - (px, py)) + perp ((qx, qy) - (px, py)) = (sx, sy) := by
      simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega
    rw [e1, e2]

theorem perm_bdac {α : Type} [DecidableEq α] (a b c d : α) :
    [b, d, a, c].toFinset = [a, b, c, d].toFinset := by
  ext z; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem perm_dcba {α : Type} [DecidableEq α] (a b c d : α) :
    [d, c, b, a].toFinset = [a, b, c, d].toFinset := by
  ext z; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem perm_cadb {α : Type} [DecidableEq α] (a b c d : α) :
    [c, a, d, b].toFinset = [a, b, c, d].toFinset := by
  ext z; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; tauto

theorem φ_surj2 (g : Grid) (hg : g.size > 0) (s : Finset SpecPos)
    (hs : s ∈ specSets (fun _ => true) g hg) :
    ∃ p ∈ solList isTopLeftOfRotatedSquare g, φ p = s := by
  rw [mem_specSets] at hs
  obtain ⟨⟨ax, ay⟩, ⟨bx, by'⟩, ⟨cx, cy⟩, ⟨dx, dy⟩, ia, ib, ic, id, htrees, hsq, -, rfl⟩ := hs
  simp only [isSquare, perp, Prod.mk_sub_mk, Prod.mk_add_mk, ne_eq, Prod.mk.injEq] at hsq
  obtain ⟨hne, ⟨hcx, hcy⟩, ⟨hdx, hdy⟩⟩ := hsq
  simp only [areTrees, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at htrees
  obtain ⟨ta, tb, tc, td⟩ := htrees
  simp only [InR] at ia ib ic id
  -- `v = b - a = (e, f)`; exactly one of `v, perp v, -v, -perp v` points right and not down.
  by_cases h1 : 0 < bx - ax ∧ by' - ay ≤ 0
  · obtain ⟨hm, he⟩ := surj_case2 g hg (ax, ay) (bx, by') (cx, cy) (dx, dy) ia ib ic id ta tb tc td
      (by simp only; omega) (by simp only; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
    exact ⟨_, hm, he⟩
  by_cases h2 : by' - ay < 0 ∧ bx - ax ≤ 0
  · obtain ⟨hm, he⟩ := surj_case2 g hg (bx, by') (dx, dy) (ax, ay) (cx, cy) ib id ia ic tb td ta tc
      (by simp only; omega) (by simp only; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
    exact ⟨_, hm, he.trans (perm_bdac _ _ _ _)⟩
  by_cases h3 : bx - ax < 0 ∧ 0 ≤ by' - ay
  · obtain ⟨hm, he⟩ := surj_case2 g hg (dx, dy) (cx, cy) (bx, by') (ax, ay) id ic ib ia td tc tb ta
      (by simp only; omega) (by simp only; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
    exact ⟨_, hm, he.trans (perm_dcba _ _ _ _)⟩
  · obtain ⟨hm, he⟩ := surj_case2 g hg (cx, cy) (ax, ay) (dx, dy) (bx, by') ic ia id ib tc ta td tb
      (by simp only; omega) (by simp only; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
      (by simp only [perp, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]; omega)
    exact ⟨_, hm, he.trans (perm_cadb _ _ _ _)⟩

theorem card_eq2 (g : Grid) (hg : g.size > 0) (hrect : IsRect g) :
    (solList isTopLeftOfRotatedSquare g).toFinset.card =
      (specSets (fun _ => true) g hg).toFinset.card := by
  apply Finset.card_bij (fun p _ => φ p)
  · intro p hp
    rw [List.mem_toFinset] at hp ⊢
    exact φ_mem2 g hg hrect p hp
  · intro p hp q hq h
    rw [List.mem_toFinset] at hp hq
    have tp := (isTopLeftOfRotatedSquare_iff g _ _).1 ((mem_solList _ g hg (hf2 g) p).1 hp).2.2
    have tq := (isTopLeftOfRotatedSquare_iff g _ _).1 ((mem_solList _ g hg (hf2 g) q).1 hq).2.2
    exact φ_inj_of p q ⟨tp.1, tp.2.1⟩ ⟨tq.1, tq.2.1⟩ h
  · intro s hs
    rw [List.mem_toFinset] at hs
    obtain ⟨p, hp, rfl⟩ := φ_surj2 g hg s hs
    exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩

end SquareProof

open SquareProof in
theorem part1Correct (g : Grid) : part1 g = part1Naive g := by
  show doPart isTopOfSquare g = doPartNaive part1Filter g
  rw [doPart_eq_card]
  by_cases hg : g.size > 0
  · rw [doPartNaive_eq_card _ g hg]
    exact card_eq1 g hg
  · rw [doPartNaive_of_size_zero _ g hg, solList_of_size_zero _ g hg]

open SquareProof in
/-- Part 2 holds for rectangular grids. (For ragged grids it can fail: the solution checks the
two lower corners only against their own row's length, the spec against row 0's.) -/
theorem part2Correct (g : Grid) (hrect : IsRect g) : part2 g = part2Naive g := by
  show doPart isTopLeftOfRotatedSquare g = doPartNaive (fun _ => true) g
  rw [doPart_eq_card]
  by_cases hg : g.size > 0
  · rw [doPartNaive_eq_card _ g hg]
    exact card_eq2 g hg hrect
  · rw [doPartNaive_of_size_zero _ g hg, solList_of_size_zero _ g hg]

end Day3
