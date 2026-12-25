/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Math3.D1.Ch13ColoringsPlanar
import Math3.D3.Ch05VertexColoring

/-!
# D3 Chapter 6: Edge Coloring

The statements of Chapter 6 of D3 Graph Theory. The line graph is Mathlib's
`SimpleGraph.lineGraph`. Edge colorings `Math3.D1.ColIsEdgeColoring` and the chromatic index
`Math3.D1.colChiIndex` come from D1.

These statements are not stated here: the upper bound of `prop:ecol-greedy-bound`,
`prop:ecol-menger-edge`, Kőnig's line coloring theorem `thm:ecol-konig`,
`cor:ecol-regular-bipartite`, `lem:ecol-fan-rotation`, `thm:ecol-misra-gries`, the upper bound
of Vizing's theorem `thm:ecol-vizing`, `thm:ecol-overfull`, `thm:ecol-petersen-class-two`,
Holyer's theorem `thm:ecol-holyer`, Shannon's theorem `thm:ecol-shannon`,
`thm:ecol-vizing-multigraph` and Tait's theorem `thm:ecol-tait`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### The line graph -/

/-- The line graph `L(G)` has the edges of `G` as vertices; two of them are adjacent when the
two edges have a common end.

In Lean: Mathlib's `SimpleGraph.lineGraph`. -/
@[book "def:ecol-line-graph"]
abbrev lineGraphBook (G : SimpleGraph V) : SimpleGraph G.edgeSet :=
  G.lineGraph

/-- A function on the edges of `G` is an edge coloring if and only if it is a proper vertex
coloring of `L(G)`. So `χ'(G) = χ(L(G))`. -/
@[book "thm:ecol-line-chromatic"]
theorem edgeColoring_iff_lineGraph (G : SimpleGraph V) (k : ℕ) :
    (∃ c, Math3.D1.ColIsEdgeColoring G k c) ↔ G.lineGraph.Colorable k :=
  Math3.D1.colIsEdgeColoring_iff G k

/-- The chromatic index is the chromatic number of the line graph. -/
@[book "thm:ecol-line-chromatic"]
theorem chromaticIndex_eq_lineGraph (G : SimpleGraph V) :
    Math3.D1.colChiIndex G = G.lineGraph.chromaticNumber :=
  rfl

/-- Every graph `G` has `Δ(G) ≤ χ'(G) ≤ 2Δ(G) - 1`.

In Lean: the statement is the lower bound `Δ(G) ≤ χ'(G)`.

Partial: The upper bound `χ'(G) ≤ 2Δ(G) - 1`, which is the greedy bound, is left out. -/
theorem maxDegree_le_chromaticIndex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ Math3.D1.colChiIndex G :=
  Math3.D1.col_vizing_lower G

/-- Vizing's theorem: every simple graph `G` has `Δ(G) ≤ χ'(G) ≤ Δ(G) + 1`.

In Lean: the statement is the lower bound `Δ(G) ≤ χ'(G)`.

Partial: The upper bound `χ'(G) ≤ Δ(G) + 1`, which is the main claim, is left out. -/
theorem vizing_lower [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℕ∞) ≤ Math3.D1.colChiIndex G :=
  Math3.D1.col_vizing_lower G

/-! ### Vizing fans -/

/-- A partial edge coloring: a function `c` from the pairs of vertices to `Option α`, where
`none` means that the edge has no color. Two edges with a common end do not have the same
color. -/
def IsPartialEdgeColoringBook {α : Type*} (G : SimpleGraph V) (c : Sym2 V → Option α) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → ∀ a, c s(u, v) = some a → c s(u, w) ≠ some a

/-- The color `a` is free at the vertex `w` if no edge at `w` has the color `a`. -/
def IsFreeBook {α : Type*} (G : SimpleGraph V) (c : Sym2 V → Option α) (a : α) (w : V) :
    Prop :=
  ∀ x, G.Adj w x → c s(w, x) ≠ some a

/-- Let `c` be a partial edge coloring and let `uv_0` be an edge without a color. A Vizing fan
at `u` is a sequence `v_0, ..., v_k` of different neighbours of `u` such that for `1 ≤ i ≤ k`
the edge `uv_i` has a color, and this color is free at `v_{i-1}`. -/
@[book "def:ecol-fan"]
def IsVizingFanBook {α : Type*} (G : SimpleGraph V) (c : Sym2 V → Option α) (u : V) {k : ℕ}
    (v : Fin (k + 1) → V) : Prop :=
  Function.Injective v ∧ (∀ i, G.Adj u (v i)) ∧ c s(u, v 0) = none ∧
    ∀ i : Fin k, ∃ a, c s(u, v i.succ) = some a ∧ IsFreeBook G c a (v i.castSucc)

/-- The fan is maximal if no neighbour of `u` can be added at the end. -/
@[book "def:ecol-fan"]
def IsMaximalVizingFanBook {α : Type*} (G : SimpleGraph V) (c : Sym2 V → Option α) (u : V)
    {k : ℕ} (v : Fin (k + 1) → V) : Prop :=
  IsVizingFanBook G c u v ∧ ∀ x, x ∉ Set.range v → G.Adj u x →
    ∀ a, c s(u, x) = some a → ¬ IsFreeBook G c a (v (Fin.last k))

/-! ### Class one, class two and snarks -/

/-- A simple graph is of class one if `χ'(G) = Δ(G)`. -/
@[book "def:ecol-class"]
def IsClassOneBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Math3.D1.colChiIndex G = G.maxDegree

/-- A simple graph is of class two if `χ'(G) = Δ(G) + 1`. -/
@[book "def:ecol-class"]
def IsClassTwoBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Math3.D1.colChiIndex G = G.maxDegree + 1

/-- A graph with `n` vertices and `m` edges is overfull if `m > Δ(G) ⌊n/2⌋`. -/
@[book "def:ecol-overfull"]
def IsOverfullBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree * (Fintype.card V / 2) < G.edgeSet.ncard

/-- A snark is a cubic graph without bridges that is of class two. -/
@[book "def:ecol-snark"]
def IsSnarkBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsRegularOfDegree 3 ∧ (∀ x y, G.Adj x y → ¬ G.IsBridge s(x, y)) ∧ IsClassTwoBook G

/-- A Tait coloring of a cubic graph is an edge coloring with three colors. -/
@[book "def:ecol-tait-coloring"]
def IsTaitColoringBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.edgeSet → Fin 3) : Prop :=
  G.IsRegularOfDegree 3 ∧ Math3.D1.ColIsEdgeColoring G 3 c

end Math3.D3
