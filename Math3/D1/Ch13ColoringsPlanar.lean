/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Path
import Math3.D1.Ch10Connectivity
import Math3.Core

/-!
# D1 Chapter 13: colorings and planar graphs

This module states and proves the results of Chapter 13 of the volume D1.

* Colorings with `k` colors and the chromatic number, cliques and independent sets, and the two
  lower bounds `χ(G) ≥ ω(G)` and `n ≤ χ(G) α(G)`.
* Greedy coloring as a function of the order of the vertices, the bound `Δ(G) + 1`, the
  existence of an order for which greedy uses at most `χ(G)` colors, and the bound
  `min(deg(v_i) + 1, i)` behind the Welsh-Powell bound.
* The chromatic number of a cycle, two-colorable graphs, bipartite graphs and odd cycles.
* Kempe chains and the exchange of two colors on a chain.
* Plane drawings with polygonal arcs, planar graphs and the faces of a drawing.
* Edge colorings, the chromatic index, the lower bound of Vizing's theorem and the chromatic
  index of the complete graphs.

Not stated here: Brooks's theorem and its case for graphs that are not regular, the Jordan curve
theorem for polygons, Euler's formula, the edge bound for planar graphs, the graphs `K_5` and
`K_{3,3}`, the vertex of degree at most five, Kuratowski's theorem and the six, five and four
color theorems.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset SimpleGraph

variable {V : Type*}

/-! ### Colorings and the chromatic number -/

/-- Let `G` be a graph with the vertex set `V`, and let `k ≥ 1` be an integer. A **coloring** of
`G` with `k` colors is a function `c : V → {1, …, k}` such that `c(u) ≠ c(v)` for each edge `uv`
of `G`.

In Lean: the colors are `Fin k`, that is `0, …, k - 1`. -/
@[book "def:coloring"]
def ColIsColoring (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

/-- A graph has a coloring with `k` colors if and only if it is `k`-colorable in Mathlib. -/
theorem colIsColoring_iff (G : SimpleGraph V) (k : ℕ) :
    (∃ c, ColIsColoring G k c) ↔ G.Colorable k :=
  ⟨fun ⟨c, hc⟩ => ⟨Coloring.mk c fun h => hc h⟩, fun ⟨C⟩ => ⟨C, fun _ _ h => C.valid h⟩⟩

/-- The **chromatic number** `χ(G)` of a graph `G` is the least `k` such that `G` is
`k`-colorable.

In Lean: this is `G.chromaticNumber` in `ℕ∞`, with the value `⊤` when no `k` exists. -/
@[book "def:chromatic-number"]
noncomputable def colChi (G : SimpleGraph V) : ℕ∞ :=
  G.chromaticNumber

/-- `χ(G) ≤ k` if and only if `G` is `k`-colorable. -/
theorem colChi_le_iff (G : SimpleGraph V) (k : ℕ) : colChi G ≤ k ↔ G.Colorable k :=
  chromaticNumber_le_iff_colorable

/-- The **clique number** `ω(G)` is the largest size of a clique: a set of vertices any two of
which are joined by an edge.

In Lean: this is `G.cliqueNum`. -/
@[book "def:col-clique-independent"]
noncomputable def colOmega (G : SimpleGraph V) : ℕ :=
  G.cliqueNum

/-- The **independence number** `α(G)` is the largest size of an independent set: a set of
vertices no two of which are joined by an edge.

In Lean: this is `G.indepNum`. -/
@[book "def:col-clique-independent"]
noncomputable def colAlpha (G : SimpleGraph V) : ℕ :=
  G.indepNum

/-- If `G` is `k`-colorable, then `n ≤ k α(G)`: each color class is an independent set. -/
theorem col_card_le_mul_alpha [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : G.Colorable k) :
    Fintype.card V ≤ k * colAlpha G := by
  classical
  obtain ⟨C⟩ := hk
  calc Fintype.card V = ∑ i : Fin k, #(univ.filter fun v => C v = i) := by
        rw [← card_univ]; exact card_eq_sum_card_fiberwise fun v _ => mem_univ (C v)
    _ ≤ ∑ _i : Fin k, colAlpha G := by
        refine sum_le_sum fun i _ => IsIndepSet.card_le_indepNum ?_
        intro u hu v hv _ hadj
        rw [mem_coe, mem_filter] at hu hv
        exact C.valid hadj (hu.2.trans hv.2.symm)
    _ = k * colAlpha G := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Let `G` be a graph with `n ≥ 1` vertices. Then `χ(G) ≥ ω(G)` and `χ(G) ≥ n / α(G)`.

In Lean: the second bound is `n ≤ χ(G) α(G)`. -/
@[book "prop:col-lower-bounds"]
theorem col_lower_bounds [Fintype V] (G : SimpleGraph V) :
    (colOmega G : ℕ∞) ≤ colChi G ∧ Fintype.card V ≤ (colChi G).toNat * colAlpha G :=
  ⟨G.cliqueNum_le_chromaticNumber,
    col_card_le_mul_alpha G G.colorable_chromaticNumber_of_fintype⟩

/-! ### Greedy coloring -/

theorem colFirstFree_ex (s : Finset ℕ) : ∃ m, 0 < m ∧ m ∉ s :=
  ⟨s.sup id + 1, by omega, fun h => Nat.not_succ_le_self _ (le_sup (f := id) h)⟩

/-- The least positive integer that is not in `s`. -/
def colFirstFree (s : Finset ℕ) : ℕ :=
  Nat.find (colFirstFree_ex s)

theorem colFirstFree_pos (s : Finset ℕ) : 0 < colFirstFree s :=
  (Nat.find_spec (colFirstFree_ex s)).1

theorem colFirstFree_not_mem (s : Finset ℕ) : colFirstFree s ∉ s :=
  (Nat.find_spec (colFirstFree_ex s)).2

theorem colFirstFree_le_of (s : Finset ℕ) {m : ℕ} (hm : 0 < m) (h : ∀ x ∈ s, x < m) :
    colFirstFree s ≤ m :=
  Nat.find_min' _ ⟨hm, fun hs => lt_irrefl _ (h m hs)⟩

theorem colFirstFree_le (s : Finset ℕ) : colFirstFree s ≤ #(s.filter (0 < ·)) + 1 := by
  have h : Icc 1 (colFirstFree s - 1) ⊆ s.filter (0 < ·) := by
    intro m hm
    rw [mem_Icc] at hm
    rw [mem_filter]
    refine ⟨?_, by omega⟩
    by_contra hms
    exact Nat.find_min (colFirstFree_ex s) (show m < colFirstFree s by omega) ⟨by omega, hms⟩
  have := card_le_card h
  rw [Nat.card_Icc] at this
  omega

section Greedy

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One step of greedy coloring: the vertex `v` gets the least positive integer that is not the
color of a neighbour. The color `0` means that a vertex has no color yet. -/
def colGreedyStep (c : V → ℕ) (v : V) : V → ℕ :=
  Function.update c v (colFirstFree ((G.neighborFinset v).image c))

/-- **Greedy coloring.** Input: a graph `G` and an order `v_1, …, v_n` of its vertices. For `i`
from 1 to `n`, let `U` be the set of the colors of the neighbours of `v_i` among
`v_1, …, v_{i-1}`, and give `v_i` the least positive integer that is not in `U`.

In Lean: the order is a list `l`. The vertices that have no color yet carry the value `0`, so
`U` may be taken over all the neighbours of `v_i`. -/
@[book "alg:greedy-coloring"]
def colGreedy (l : List V) : V → ℕ :=
  l.foldl (colGreedyStep G) fun _ => 0

theorem colGreedyStep_apply (c : V → ℕ) (v u : V) :
    colGreedyStep G c v u = if u = v then colFirstFree ((G.neighborFinset v).image c) else c u :=
  Function.update_apply _ _ _ _

theorem colGreedyStep_spec (c : V → ℕ) (v : V)
    (hP : ∀ u w, G.Adj u w → c u ≠ 0 → c w ≠ 0 → c u ≠ c w)
    (hQ : ∀ u, c u ≤ G.maxDegree + 1) :
    (∀ u w, G.Adj u w → colGreedyStep G c v u ≠ 0 → colGreedyStep G c v w ≠ 0 →
      colGreedyStep G c v u ≠ colGreedyStep G c v w) ∧
    (∀ u, colGreedyStep G c v u ≤ G.maxDegree + 1) ∧
    ∀ u, (u = v ∨ c u ≠ 0) → colGreedyStep G c v u ≠ 0 := by
  have hapos := colFirstFree_pos ((G.neighborFinset v).image c)
  have hnot : ∀ w, G.Adj v w → colFirstFree ((G.neighborFinset v).image c) ≠ c w := by
    intro w hw h
    exact colFirstFree_not_mem _ (h ▸ mem_image_of_mem c ((mem_neighborFinset G v w).2 hw))
  have hab : colFirstFree ((G.neighborFinset v).image c) ≤ G.maxDegree + 1 :=
    calc _ ≤ #(((G.neighborFinset v).image c).filter (0 < ·)) + 1 := colFirstFree_le _
      _ ≤ #(G.neighborFinset v) + 1 :=
          Nat.add_le_add_right ((card_filter_le _ _).trans card_image_le) 1
      _ = G.degree v + 1 := by rw [card_neighborFinset_eq_degree]
      _ ≤ G.maxDegree + 1 := Nat.add_le_add_right (G.degree_le_maxDegree v) 1
  refine ⟨fun u w huw hu hw => ?_, fun u => ?_, fun u hu => ?_⟩
  · simp only [colGreedyStep_apply] at hu hw ⊢
    by_cases h1 : u = v <;> by_cases h2 : w = v
    · rw [h1, h2] at huw; exact (G.irrefl huw).elim
    · rw [ite_eq_left h1, ite_eq_right h2]; rw [h1] at huw; exact hnot w huw
    · rw [ite_eq_right h1, ite_eq_left h2]; rw [h2] at huw; exact (hnot u huw.symm).symm
    · rw [ite_eq_right h1] at hu; rw [ite_eq_right h2] at hw
      rw [ite_eq_right h1, ite_eq_right h2]; exact hP u w huw hu hw
  · rw [colGreedyStep_apply]
    split_ifs
    · exact hab
    · exact hQ u
  · rw [colGreedyStep_apply]
    split_ifs with h
    · omega
    · rcases hu with h' | h'
      · exact absurd h' h
      · exact h'

theorem colGreedy_foldl_spec (l : List V) : ∀ c : V → ℕ,
    (∀ u w, G.Adj u w → c u ≠ 0 → c w ≠ 0 → c u ≠ c w) → (∀ u, c u ≤ G.maxDegree + 1) →
    (∀ u w, G.Adj u w → l.foldl (colGreedyStep G) c u ≠ 0 →
      l.foldl (colGreedyStep G) c w ≠ 0 →
      l.foldl (colGreedyStep G) c u ≠ l.foldl (colGreedyStep G) c w) ∧
    (∀ u, l.foldl (colGreedyStep G) c u ≤ G.maxDegree + 1) ∧
    ∀ u, (u ∈ l ∨ c u ≠ 0) → l.foldl (colGreedyStep G) c u ≠ 0 := by
  induction l with
  | nil =>
    intro c hP hQ
    refine ⟨hP, hQ, fun u hu => ?_⟩
    rcases hu with hu | hu
    · cases hu
    · exact hu
  | cons v l ih =>
    intro c hP hQ
    obtain ⟨hP', hQ', hR'⟩ := colGreedyStep_spec G c v hP hQ
    obtain ⟨h1, h2, h3⟩ := ih _ hP' hQ'
    rw [List.foldl_cons]
    refine ⟨h1, h2, fun u hu => h3 u ?_⟩
    rcases hu with hu | hu
    · rcases List.mem_cons.1 hu with hu | hu
      · exact Or.inr (hR' u (Or.inl hu))
      · exact Or.inl hu
    · exact Or.inr (hR' u (Or.inr hu))

/-- For every order of the vertices, greedy coloring returns a coloring of `G` with at most
`Δ(G) + 1` colors. In particular `χ(G) ≤ Δ(G) + 1`.

In Lean: the order is a list `l` that contains each vertex. -/
@[book "thm:greedy-bound"]
theorem col_greedy_bound (l : List V) (hl : ∀ v, v ∈ l) :
    (∀ u w, G.Adj u w → colGreedy G l u ≠ colGreedy G l w) ∧
    (∀ v, 1 ≤ colGreedy G l v ∧ colGreedy G l v ≤ G.maxDegree + 1) ∧
    G.Colorable (G.maxDegree + 1) := by
  obtain ⟨h1, h2, h3⟩ :=
    colGreedy_foldl_spec G l (fun _ => 0) (fun _ _ _ h => absurd rfl h) fun _ => Nat.zero_le _
  have hpos : ∀ v, colGreedy G l v ≠ 0 := fun v => h3 v (Or.inl (hl v))
  have hne : ∀ u w, G.Adj u w → colGreedy G l u ≠ colGreedy G l w :=
    fun u w huw => h1 u w huw (hpos u) (hpos w)
  have hle : ∀ v, colGreedy G l v ≤ G.maxDegree + 1 := h2
  refine ⟨hne, fun v => ⟨Nat.one_le_iff_ne_zero.2 (hpos v), hle v⟩, ?_⟩
  refine ⟨Coloring.mk (fun v => ⟨colGreedy G l v - 1, ?_⟩) ?_⟩
  · have := hle v; have := hpos v; omega
  · intro u w huw h
    rw [Fin.mk.injEq] at h
    have := hne u w huw
    have := hpos u
    have := hpos w
    omega

theorem colGreedy_order_aux {k : ℕ} (C : G.Coloring (Fin k)) : ∀ (l : List V) (c : V → ℕ),
    l.Nodup → l.Pairwise (fun a b => (C a : ℕ) ≤ C b) →
    (∀ u, c u ≠ 0 → c u ≤ C u + 1 ∧ u ∉ l ∧ ∀ w ∈ l, (C u : ℕ) ≤ C w) →
    ∀ u, l.foldl (colGreedyStep G) c u ≤ C u + 1
  | [], c, _, _, hc => fun u => by
      rw [List.foldl_nil]
      by_cases h : c u = 0
      · rw [h]; exact Nat.zero_le _
      · exact (hc u h).1
  | v :: l, c, hnd, hs, hc => by
      rw [List.foldl_cons]
      refine colGreedy_order_aux C l _ (List.nodup_cons.1 hnd).2 (List.pairwise_cons.1 hs).2 ?_
      intro u hu
      have hv : v ∉ l := (List.nodup_cons.1 hnd).1
      have hvl : ∀ w ∈ l, (C v : ℕ) ≤ C w := (List.pairwise_cons.1 hs).1
      by_cases huv : u = v
      · rw [huv] at hu ⊢
        rw [colGreedyStep_apply, ite_eq_left rfl] at hu ⊢
        refine ⟨colFirstFree_le_of _ (by omega) fun x hx => ?_, hv, hvl⟩
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
        rw [mem_neighborFinset] at hw
        by_cases hcw : c w = 0
        · rw [hcw]; omega
        · obtain ⟨h1, -, h3⟩ := hc w hcw
          have hle := h3 v (by simp)
          have hne : (C w : ℕ) ≠ C v := fun h => C.valid hw (Fin.ext h).symm
          omega
      · rw [colGreedyStep_apply, ite_eq_right huv] at hu ⊢
        obtain ⟨h1, h2, h3⟩ := hc u hu
        exact ⟨h1, fun h => h2 (List.mem_cons_of_mem _ h),
          fun w hw => h3 w (List.mem_cons_of_mem _ hw)⟩

/-- Every graph `G` has an order of its vertices for which greedy coloring uses exactly `χ(G)`
colors.

In Lean: if `G` is `k`-colorable, then some order gives each vertex a color at most `k`. With
`k = χ(G)` and @thm:greedy-bound, greedy then uses exactly `χ(G)` colors. -/
@[book "prop:col-good-order"]
theorem col_good_order {k : ℕ} (hk : G.Colorable k) :
    ∃ l : List V, (∀ v, v ∈ l) ∧ ∀ v, colGreedy G l v ≤ k := by
  obtain ⟨C⟩ := hk
  have hs := List.pairwise_mergeSort (le := fun a b => decide ((C a : ℕ) ≤ C b))
    (fun a b c hab hbc => by
      rw [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b => by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact le_total _ _)
    univ.toList
  refine ⟨univ.toList.mergeSort fun a b => decide ((C a : ℕ) ≤ C b), fun v => ?_, fun v => ?_⟩
  · rw [List.mem_mergeSort]; exact mem_toList.2 (mem_univ v)
  · have h := colGreedy_order_aux G C _ (fun _ => 0)
      ((List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _))
      (hs.imp fun h => of_decide_eq_true h) (fun _ h => absurd rfl h) v
    exact h.trans (Nat.succ_le_of_lt (C v).isLt)

theorem colGreedy_foldl_not_mem (l : List V) :
    ∀ (c : V → ℕ) (u : V), u ∉ l → l.foldl (colGreedyStep G) c u = c u := by
  induction l with
  | nil => intro c u _; rfl
  | cons v l ih =>
    intro c u hu
    rw [List.foldl_cons, ih _ u (fun h => hu (List.mem_cons_of_mem _ h))]
    have huv : u ≠ v := by rintro rfl; exact hu List.mem_cons_self
    rw [colGreedyStep_apply, ite_eq_right huv]

theorem colGreedyStep_self_le (c : V → ℕ) (v : V) :
    colGreedyStep G c v v ≤ min (G.degree v + 1) (#(univ.filter fun u => c u ≠ 0) + 1) := by
  rw [colGreedyStep_apply, ite_eq_left rfl]
  have hsub : ((G.neighborFinset v).image c).filter (0 < ·) ⊆
      (univ.filter fun u => c u ≠ 0).image c := by
    intro x hx
    rw [mem_filter, mem_image] at hx
    obtain ⟨⟨w, -, rfl⟩, hpos⟩ := hx
    exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, by omega⟩, rfl⟩
  have h0 := colFirstFree_le ((G.neighborFinset v).image c)
  have h1 : #(((G.neighborFinset v).image c).filter (0 < ·)) ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]; exact (card_filter_le _ _).trans card_image_le
  have h2 := (card_le_card hsub).trans (card_image_le (s := univ.filter fun u => c u ≠ 0)
    (f := c))
  omega

theorem colGreedy_wp_aux : ∀ (l : List V) (c : V → ℕ) (m : ℕ), l.Nodup →
    #(univ.filter fun u => c u ≠ 0) ≤ m → ∀ (i : ℕ) (hi : i < l.length),
    l.foldl (colGreedyStep G) c l[i] ≤ min (G.degree l[i] + 1) (m + i + 1)
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | v :: l, c, m, hnd, hm, 0, _ => by
      rw [List.getElem_cons_zero, List.foldl_cons,
        colGreedy_foldl_not_mem G l _ v (List.nodup_cons.1 hnd).1]
      have := colGreedyStep_self_le G c v
      omega
  | v :: l, c, m, hnd, hm, i + 1, hi => by
      rw [List.getElem_cons_succ, List.foldl_cons]
      have hcard : #(univ.filter fun u => colGreedyStep G c v u ≠ 0) ≤ m + 1 := by
        calc _ ≤ #(insert v (univ.filter fun u => c u ≠ 0)) := by
              refine card_le_card fun u hu => ?_
              rw [mem_insert, mem_filter]
              rw [mem_filter] at hu
              by_cases huv : u = v
              · exact Or.inl huv
              · rw [colGreedyStep_apply, ite_eq_right huv] at hu
                exact Or.inr ⟨mem_univ _, hu.2⟩
          _ ≤ m + 1 := (card_insert_le _ _).trans (by omega)
      have := colGreedy_wp_aux l _ (m + 1) (List.nodup_cons.1 hnd).2 hcard i
        (Nat.lt_of_succ_lt_succ hi)
      omega

/-- Let the vertices be ordered so that `deg(v_1) ≥ deg(v_2) ≥ … ≥ deg(v_n)`. Then greedy in
this order uses at most `max_i min(deg(v_i) + 1, i)` colors.

In Lean: for each order without repeats, the vertex `l[i]` (counted from `0`) gets a color at most
`min(deg + 1, i + 1)`. This holds for every order; the order by degree makes the maximum small. -/
@[book "prop:col-welsh-powell"]
theorem col_welsh_powell (l : List V) (hl : l.Nodup) (i : ℕ) (hi : i < l.length) :
    colGreedy G l l[i] ≤ min (G.degree l[i] + 1) (i + 1) := by
  have := colGreedy_wp_aux G l (fun _ => 0) 0 hl (by simp) i hi
  rw [Nat.zero_add] at this
  exact this

/-- Let the vertices be ordered so that `deg(v_1) ≥ deg(v_2) ≥ … ≥ deg(v_n)`. Then greedy in
this order uses at most `max_i min(deg(v_i) + 1, i)` colors.

In Lean: the maximum is given by a bound `m` on each `min(deg + 1, i + 1)`, with `l[i]` counted
from `0`. Then greedy in the order `l` uses only the colors `1, …, m`, and `G` is `m`-colorable.
This holds for every order without repeats that has all the vertices. -/
@[book "prop:col-welsh-powell"]
theorem col_welsh_powell_colorable (l : List V) (hl : l.Nodup) (hall : ∀ v, v ∈ l) (m : ℕ)
    (hm : ∀ (i : ℕ) (hi : i < l.length), min (G.degree l[i] + 1) (i + 1) ≤ m) :
    (∀ v, 1 ≤ colGreedy G l v ∧ colGreedy G l v ≤ m) ∧ G.Colorable m := by
  obtain ⟨hne, hpos, -⟩ := col_greedy_bound G l hall
  have hle : ∀ v, colGreedy G l v ≤ m := fun v => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hall v)
    exact (col_welsh_powell G l hl i hi).trans (hm i hi)
  refine ⟨fun v => ⟨(hpos v).1, hle v⟩, ⟨Coloring.mk (fun v => ⟨colGreedy G l v - 1, ?_⟩) ?_⟩⟩
  · have := hle v; have := (hpos v).1; omega
  · intro u w huw h
    rw [Fin.mk.injEq] at h
    have := hne u w huw
    have := (hpos u).1
    have := (hpos w).1
    omega


end Greedy

/-! ### Two colors and odd cycles -/

/-- Let `n ≥ 3`. The cycle `C_n` has `χ(C_n) = 2` when `n` is even, and `χ(C_n) = 3` when `n` is
odd. -/
@[book "prop:odd-cycle-chromatic"]
theorem col_cycle_chromatic (n : ℕ) (hn : 3 ≤ n) :
    (Even n → (cycleGraph n).chromaticNumber = 2) ∧
      (Odd n → (cycleGraph n).chromaticNumber = 3) :=
  ⟨chromaticNumber_cycleGraph_of_even n (by omega),
    chromaticNumber_cycleGraph_of_odd n (by omega)⟩

/-- For a graph `G` the following are equivalent: `G` is 2-colorable; `G` is bipartite; `G` has
no cycle of odd length.

In Lean: bipartite means that two disjoint sets `s` and `t` exist such that each edge has one end
in `s` and the other in `t`. -/
@[book "thm:col-two-colorable"]
theorem col_two_colorable (G : SimpleGraph V) :
    (G.Colorable 2 ↔ ∃ s t : Set V, G.IsBipartiteWith s t) ∧
      (G.Colorable 2 ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle → Even c.length) := by
  refine ⟨isBipartite_iff_exists_isBipartiteWith, fun h u c _ =>
    isBipartite_iff_forall_walk_even_length.1 h u c, fun h => ?_⟩
  refine isBipartite_iff_forall_walk_even_length.2 fun v p => ?_
  by_contra hp
  rw [Nat.not_even_iff_odd] at hp
  obtain ⟨w, c, hc, hodd, -, -⟩ := conn_odd_closed_walk p hp
  exact Nat.not_even_iff_odd.2 hodd (h w c hc)

/-- If `χ(G) ≥ 3`, then `G` contains a cycle of odd length. -/
@[book "cor:col-three-odd-cycle"]
theorem col_three_odd_cycle (G : SimpleGraph V) (h : 3 ≤ G.chromaticNumber) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length := by
  by_contra hc
  have h2 : G.Colorable 2 := (col_two_colorable G).2.2 fun u c hcyc => by
    by_contra he
    exact hc ⟨u, c, hcyc, Nat.not_even_iff_odd.1 he⟩
  have h3 : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by
    exact_mod_cast h.trans h2.chromaticNumber_le
  exact absurd (ENat.natCast_le_natCast.1 h3) (by norm_num)

/-! ### Kempe chains -/

/-- The graph of the edges of `G` whose two ends have the color `i` or `j`. -/
def colKempeGraph (G : SimpleGraph V) {α : Type*} (c : V → α) (i j : α) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ (c u = i ∨ c u = j) ∧ (c w = i ∨ c w = j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Let `c` be a coloring of a graph `G`, and let `i ≠ j` be two colors. A **Kempe chain** in
the colors `i` and `j` is a connected component of the subgraph of `G` induced by the vertices of
color `i` or `j`. For a vertex `u` of color `i` or `j`, the Kempe chain of `u` is the component
that contains `u`.

In Lean: the Kempe chain of `u` is the set of the vertices that `u` reaches in `colKempeGraph`. -/
@[book "def:col-kempe-chain"]
def colKempeChain (G : SimpleGraph V) {α : Type*} (c : V → α) (i j : α) (u : V) : Set V :=
  {w | (colKempeGraph G c i j).Reachable u w}

open scoped Classical in
/-- Exchange the colors `i` and `j` on the Kempe chain of `u`, and keep all other colors. -/
noncomputable def colKempeSwap (G : SimpleGraph V) {α : Type*} [DecidableEq α] (c : V → α)
    (i j : α) (u v : V) : α :=
  if v ∈ colKempeChain G c i j u then Equiv.swap i j (c v) else c v

/-- Let `c` be a coloring of `G`, and let `K` be a Kempe chain in the colors `i` and `j`.
Exchange the colors `i` and `j` on the vertices of `K`, and keep all other colors. The result is
a coloring of `G`. -/
@[book "lem:col-kempe-swap"]
theorem col_kempe_swap (G : SimpleGraph V) {α : Type*} [DecidableEq α] (c : V → α)
    (hc : ∀ ⦃u w⦄, G.Adj u w → c u ≠ c w) (i j : α) (u : V) :
    ∀ ⦃x y⦄, G.Adj x y → colKempeSwap G c i j u x ≠ colKempeSwap G c i j u y := by
  have key : ∀ x y, G.Adj x y → x ∈ colKempeChain G c i j u →
      y ∉ colKempeChain G c i j u → Equiv.swap i j (c x) ≠ c y := by
    intro x y hxy hx hy h
    have hx' : (colKempeGraph G c i j).Reachable u x := hx
    by_cases hcx : c x = i ∨ c x = j
    · by_cases hcy : c y = i ∨ c y = j
      · exact hy (hx'.trans (SimpleGraph.Adj.reachable
          (show (colKempeGraph G c i j).Adj x y from ⟨hxy, hcx, hcy⟩)))
      · rcases hcx with h' | h'
        · rw [h', Equiv.swap_apply_left] at h; exact hcy (Or.inr h.symm)
        · rw [h', Equiv.swap_apply_right] at h; exact hcy (Or.inl h.symm)
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h' => hcx (Or.inl h'))
        (fun h' => hcx (Or.inr h'))] at h
      exact hc hxy h
  intro x y hxy
  unfold colKempeSwap
  by_cases hx : x ∈ colKempeChain G c i j u <;> by_cases hy : y ∈ colKempeChain G c i j u
  · rw [ite_eq_left hx, ite_eq_left hy]; exact fun h => hc hxy ((Equiv.swap i j).injective h)
  · rw [ite_eq_left hx, ite_eq_right hy]; exact key x y hxy hx hy
  · rw [ite_eq_right hx, ite_eq_left hy]; exact fun h => key y x hxy.symm hy hx h.symm
  · rw [ite_eq_right hx, ite_eq_right hy]; exact hc hxy

/-! ### Plane graphs and faces -/

/-- A set `A` in the plane is a **polygonal arc** from `p` to `q` when it is the image of an
injective path from `p` to `q` and a finite union of segments. -/
def ColIsPolygonalArc (A : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  (∃ γ : Path p q, Function.Injective γ ∧ Set.range γ = A) ∧
    ∃ s : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      A = ⋃ x ∈ s, segment ℝ x.1 x.2

/-- A drawing of a graph `G` in the plane puts each vertex at a point, with distinct points for
distinct vertices. It draws each edge `uv` as a polygonal arc from the point of `u` to the point
of `v`. Two arcs may meet only at a common end, and an arc passes through no vertex other than its
two ends. A **plane graph** is a graph together with such a drawing. A graph is a **planar
graph** if it has a drawing in the plane.

In Lean: the plane is `EuclideanSpace ℝ (Fin 2)`, and the arcs are indexed by the edges. -/
@[book "def:plane-graph"]
structure ColPlaneDrawing (G : SimpleGraph V) where
  /-- The point of each vertex. -/
  point : V → EuclideanSpace ℝ (Fin 2)
  point_injective : Function.Injective point
  /-- The arc of each edge. -/
  arc : G.edgeSet → Set (EuclideanSpace ℝ (Fin 2))
  isArc : ∀ u v (h : G.Adj u v), ColIsPolygonalArc (arc ⟨s(u, v), h⟩) (point u) (point v)
  arc_inter : ∀ e f : G.edgeSet, e ≠ f →
    arc e ∩ arc f ⊆ point '' {w | w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V)}
  point_mem_arc : ∀ (e : G.edgeSet) (w : V), point w ∈ arc e → w ∈ (e : Sym2 V)

/-- A graph is **planar** if it has a drawing in the plane. -/
@[book "def:plane-graph"]
def ColIsPlanar (G : SimpleGraph V) : Prop :=
  Nonempty (ColPlaneDrawing G)

/-- The points of the plane that a drawing uses: the points of the vertices and of the arcs. -/
def colDrawingSet {G : SimpleGraph V} (D : ColPlaneDrawing G) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range D.point ∪ ⋃ e, D.arc e

/-- The **faces** of a plane graph are the regions into which its drawing divides the rest of the
plane. Exactly one face is unbounded; it is the outer face. The length of a face is the number of
edges on its boundary, where an edge counts twice if the face lies on both of its sides.

In Lean: the faces are the connected components of the complement of the drawing.

Partial: The outer face and the length of a face are left out. -/
@[book "def:face"]
def colFaces {G : SimpleGraph V} (D : ColPlaneDrawing G) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {F | ∃ x ∉ colDrawingSet D, F = connectedComponentIn (colDrawingSet D)ᶜ x}

/-! ### Edge colorings -/

/-- Let `G` be a graph and `k ≥ 1`. An **edge coloring** of `G` with `k` colors is a function
from the edges of `G` to `{1, …, k}` such that two edges with a common end have different colors.

In Lean: the colors are `Fin k`. -/
@[book "def:edge-coloring"]
def ColIsEdgeColoring (G : SimpleGraph V) (k : ℕ) (c : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → c e ≠ c f

/-- The **chromatic index** `χ'(G)` is the least `k` for which `G` has an edge coloring with `k`
colors.

In Lean: this is the chromatic number of the line graph. -/
@[book "def:edge-coloring"]
noncomputable def colChiIndex (G : SimpleGraph V) : ℕ∞ :=
  G.lineGraph.chromaticNumber

/-- Edge colorings of `G` are the colorings of its line graph. -/
theorem colIsEdgeColoring_iff (G : SimpleGraph V) (k : ℕ) :
    (∃ c, ColIsEdgeColoring G k c) ↔ G.lineGraph.Colorable k :=
  ⟨fun ⟨c, hc⟩ => ⟨Coloring.mk c fun h =>
      hc _ _ (lineGraph_adj_iff_exists.1 h).1 (lineGraph_adj_iff_exists.1 h).2⟩,
    fun ⟨C⟩ => ⟨C, fun _ _ hne hv => C.valid (lineGraph_adj_iff_exists.2 ⟨hne, hv⟩)⟩⟩

/-- Every graph `G` has `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`.

In Lean: the statement is the lower bound `Δ(G) ≤ χ'(G)`.

Partial: The upper bound `χ'(G) ≤ Δ(G) + 1`, which is the main claim, is left out. -/
theorem col_vizing_lower [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ colChiIndex G := by
  have hdeg : ∀ v, (G.degree v : ℕ∞) ≤ colChiIndex G := fun v =>
    le_chromaticNumber_of_pairwise_adj
      (by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree])
      (fun w : G.neighborSet v => (⟨s(v, w), (G.mem_edgeSet).2 w.2⟩ : G.edgeSet))
      fun a b hab => lineGraph_adj_iff_exists.2
        ⟨fun h => hab (Subtype.ext (Sym2.congr_right.1 (congrArg Subtype.val h))),
          v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  by_cases h : colChiIndex G = ⊤
  · rw [h]; exact le_top
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
    rw [← hm]
    exact_mod_cast G.maxDegree_le_of_forall_degree_le m fun v => by
      have := hdeg v
      rw [← hm] at this
      exact_mod_cast this

/-! ### Edge colorings of complete graphs -/

/-- A symmetric key `κ` on the vertices of `K_n` whose values modulo `k` differ on two edges
at a common vertex gives an edge coloring of `K_n` with `k` colors. -/
theorem colTop_lineGraph_colorable {n k : ℕ} (hk : 0 < k) (κ : Fin n → Fin n → ℕ)
    (hsymm : ∀ i j, κ i j = κ j i)
    (hκ : ∀ v a b : Fin n, v ≠ a → v ≠ b → a ≠ b → ¬κ v a ≡ κ v b [MOD k]) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.Colorable k := by
  let f : Sym2 (Fin n) → Fin k := fun e => ⟨Sym2.lift ⟨κ, hsymm⟩ e % k, Nat.mod_lt _ hk⟩
  refine ⟨Coloring.mk (fun e => f e) fun {e e'} h => ?_⟩
  obtain ⟨hne, v, hv, hv'⟩ := lineGraph_adj_iff_exists.1 h
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.1 hv
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 hv'
  have hea := e.2
  have heb := e'.2
  rw [ha, mem_edgeSet, top_adj] at hea
  rw [hb, mem_edgeSet, top_adj] at heb
  have hab : a ≠ b := by
    rintro rfl
    exact hne (Subtype.ext (ha.trans hb.symm))
  change f e ≠ f e'
  rw [ha, hb]
  intro hf
  exact hκ v a b hea heb hab (congrArg Fin.val hf)

/-- In an edge coloring of `K_n`, the edges at a vertex `u` have different colors. -/
theorem colTop_coloring_injective {n k : ℕ} (C : (⊤ : SimpleGraph (Fin n)).lineGraph.Coloring
    (Fin k)) (u : Fin n) :
    Function.Injective fun w : {w // w ≠ u} => C ⟨s(u, w), (top_adj u w).2 w.2.symm⟩ := by
  intro w w' h
  by_contra hne
  refine C.valid ?_ h
  refine lineGraph_adj_iff_exists.2 ⟨fun he => hne (Subtype.ext ?_), u, Sym2.mem_mk_left _ _,
    Sym2.mem_mk_left _ _⟩
  exact Sym2.congr_right.1 (congrArg Subtype.val he)

/-- For odd `n`, the graph `K_n` has no edge coloring with `n - 1` colors. -/
theorem colTop_not_colorable {n : ℕ} (hn : Odd n) (h2 : 2 ≤ n) :
    ¬(⊤ : SimpleGraph (Fin n)).lineGraph.Colorable (n - 1) := by
  classical
  rintro ⟨C⟩
  let φ : (u : Fin n) → {w // w ≠ u} → Fin (n - 1) := fun u w =>
    C ⟨s(u, w), (top_adj u w).2 w.2.symm⟩
  have hinj : ∀ u, Function.Injective (φ u) := colTop_coloring_injective C
  have hbij : ∀ u, Function.Bijective (φ u) := fun u =>
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj u, by simp⟩
  let c0 : Fin (n - 1) := ⟨0, by omega⟩
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u w => ∃ h : w ≠ u, φ u ⟨w, h⟩ = c0
      symm := ⟨fun u w ⟨h, hc⟩ => ⟨h.symm, by
        rw [← hc]
        exact congrArg C (Subtype.ext Sym2.eq_swap)⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hdeg : ∀ u, H.degree u = 1 := by
    intro u
    obtain ⟨w, hw⟩ := (hbij u).2 c0
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨w, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun x hx => ?_⟩⟩
    · rw [mem_neighborFinset]
      exact ⟨w.2, hw⟩
    · rw [mem_neighborFinset] at hx
      obtain ⟨hx, hxc⟩ := hx
      exact congrArg Subtype.val ((hinj u) (hxc.trans hw.symm))
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  exact Nat.not_even_iff_odd.2 hn ⟨#H.edgeFinset, by omega⟩

/-- Let `n ≥ 2`. Then `χ'(K_n) = n - 1` when `n` is even, and `χ'(K_n) = n` when `n` is odd. -/
@[book "prop:col-round-robin"]
theorem col_round_robin (n : ℕ) (hn : 2 ≤ n) :
    colChiIndex (⊤ : SimpleGraph (Fin n)) = if Even n then ((n - 1 : ℕ) : ℕ∞) else (n : ℕ∞) := by
  have hlow : ((n - 1 : ℕ) : ℕ∞) ≤ colChiIndex (⊤ : SimpleGraph (Fin n)) := by
    let u : Fin n := ⟨0, by omega⟩
    refine le_chromaticNumber_of_pairwise_adj (by rw [Nat.card_eq_fintype_card]; simp)
      (fun w : {w // w ≠ u} =>
        (⟨s(u, w), (top_adj u w).2 w.2.symm⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet))
      fun a b hab => lineGraph_adj_iff_exists.2
        ⟨fun h => hab (Subtype.ext (Sym2.congr_right.1 (congrArg Subtype.val h))), u,
          Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  split_ifs with he
  · -- even `n`: a round robin on `m = n - 1` with the extra vertex `m`
    obtain ⟨t, ht⟩ := he
    have hm : Nat.gcd (n - 1) 2 = 1 := by
      have h1 : n - 1 = 2 * (t - 1) + 1 := by omega
      have h2 : (2 * (t - 1) + 1) % 2 = 1 := by omega
      rw [h1, Nat.gcd_comm, Nat.gcd_rec, h2, Nat.gcd_one_left]
    refine le_antisymm (Colorable.chromaticNumber_le (colTop_lineGraph_colorable (by omega)
      (fun i j => if i.val = n - 1 then 2 * j.val else if j.val = n - 1 then 2 * i.val
        else i.val + j.val) (fun i j => by split_ifs <;> omega) ?_)) hlow
    intro v a b hva hvb hab h
    have hva' : v.val ≠ a.val := fun h => hva (Fin.ext h)
    have hvb' : v.val ≠ b.val := fun h => hvb (Fin.ext h)
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hv := v.2
    have ha := a.2
    have hb := b.2
    split_ifs at h <;> first
      | omega
      | exact hab' (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hm h)
          (by omega) (by omega))
      | exact hvb' (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' v.val
          (by rw [← two_mul]; exact h : v.val + v.val ≡ v.val + b.val [MOD n - 1]))
          (by omega) (by omega))
      | exact hva' (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' v.val
          (by rw [← two_mul]; exact h.symm : v.val + v.val ≡ v.val + a.val [MOD n - 1]))
          (by omega) (by omega))
      | exact hab' (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' v.val h)
          (by omega) (by omega))
  · -- odd `n`: the colors `i + j` modulo `n`
    have hcol : (⊤ : SimpleGraph (Fin n)).lineGraph.Colorable n :=
      colTop_lineGraph_colorable (by omega) (fun i j => i.val + j.val) (fun _ _ => add_comm _ _)
        fun v a b _ _ hab h => hab (Fin.ext (Nat.ModEq.eq_of_lt_of_lt
          (Nat.ModEq.add_left_cancel' v.val h) a.2 b.2))
    have e : ((n : ℕ) : ℕ∞) = ((n - 1 : ℕ) : ℕ∞) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [e]
    unfold colChiIndex
    refine chromaticNumber_eq_iff_colorable_not_colorable.2
      ⟨?_, colTop_not_colorable (Nat.not_even_iff_odd.1 he) hn⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]

end Math3.D1
