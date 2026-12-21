/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Girth
import Math3.D3.Ch04Hamiltonicity

/-!
# D3 Chapter 5: Vertex Coloring

The statements of Chapter 5 of D3 Graph Theory. A proper coloring with colors in `α` is
Mathlib's `SimpleGraph.Coloring G α`, the chromatic number `χ(G)` is
`SimpleGraph.chromaticNumber` in `ℕ∞`, and the clique number `ω(G)` is `SimpleGraph.cliqueNum`.

These statements are not stated here: the theorem of Szekeres and Wilf
`thm:vcol-szekeres-wilf`, `prop:vcol-interval`, `lem:vcol-lovasz-triple`, Brooks's theorem
`thm:vcol-brooks`, Mycielski's theorem `thm:vcol-mycielski` with `cor:vcol-triangle-free`,
`thm:vcol-zykov`, Erdős's theorem `thm:vcol-erdos-girth`, `lem:vcol-random-pairs`,
`thm:vcol-critical-degree`, `prop:vcol-critical-no-cut`, `thm:vcol-dirac-edge-connected`,
`thm:vcol-gallai-low`, `prop:vcol-hajos-join`, Hajós's theorem `thm:vcol-hajos`,
`thm:vcol-deletion-contraction`, `prop:vcol-tree-polynomial`,
`prop:vcol-polynomial-coefficients`, Stanley's theorem `thm:vcol-stanley`,
`cor:vcol-bipartite-complement`, `lem:vcol-separator-clique`, `lem:vcol-dirac-simplicial`,
`thm:vcol-chordal-peo`, `thm:vcol-chordal-perfect`, `thm:vcol-lexbfs`, the perfect graph
theorem `thm:vcol-perfect-graph` and the strong perfect graph theorem `thm:vcol-strong-perfect`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Degenerate graphs -/

/-- Let `d ≥ 0`. A graph is `d`-degenerate if each subgraph with at least one vertex has a
vertex of degree at most `d`.

In Lean: it is enough to ask this of the induced subgraphs on the finite nonempty sets `s`. -/
@[book "def:vcol-degenerate"]
def IsDegenerateBook (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (G.neighborSet v ∩ s).ncard ≤ d

/-- The degeneracy of `G` is the least `d` for which `G` is `d`-degenerate. -/
@[book "def:vcol-degenerate"]
noncomputable def degeneracyBook (G : SimpleGraph V) : ℕ :=
  sInf {d | IsDegenerateBook G d}

/-! ### Interval graphs, girth and the Mycielski graph -/

/-- An interval graph: the vertices are closed intervals `[a_v, b_v]`, two of them adjacent
when they intersect. -/
@[book "def:vcol-interval"]
def intervalGraphBook (a b : V → ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => max (a u) (a v) ≤ min (b u) (b v)

/-- The girth `g(G)` is the length of a shortest cycle of `G`, and `∞` for a forest.

In Lean: Mathlib's `SimpleGraph.egirth`. -/
@[book "def:vcol-girth"]
noncomputable abbrev girthBook (G : SimpleGraph V) : ℕ∞ :=
  G.egirth

/-- The Mycielski graph `M(G)` has the vertices `v_i` of `G`, new vertices `u_i` and one more
vertex `w`. Its edges are the edges of `G`, an edge `u_i v_j` for each edge `v_i v_j` of `G`,
and the edges `u_i w`.

In Lean: `v_i` is `inl v`, `u_i` is `inr (inl v)` and `w` is `inr (inr ())`. -/
@[book "def:vcol-mycielskian"]
def mycielskianBook (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inr (.inl a), .inl b => G.Adj a b
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False

/-! ### Critical graphs and the chromatic polynomial -/

/-- Let `k ≥ 1`. A graph `G` is `k`-critical if `χ(G) = k` and `χ(H) < k` for each proper
subgraph `H` of `G`. -/
@[book "def:vcol-critical"]
def IsCriticalBook (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧ ∀ H : G.Subgraph, H ≠ ⊤ → H.coe.chromaticNumber < k

/-- The chromatic polynomial: `P(G, k)` is the number of proper colorings of `G` with colors
from `{1, ..., k}`. -/
@[book "def:vcol-chromatic-polynomial"]
noncomputable def chromaticPolyBook (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card (G.Coloring (Fin k))

/-! ### Perfect and chordal graphs -/

/-- A graph is perfect if `χ(H) = ω(H)` for each induced subgraph `H`. -/
@[book "def:vcol-perfect"]
def IsPerfectBook (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, (G.induce s).chromaticNumber = (G.induce s).cliqueNum

/-- A graph is chordal if each cycle of length at least 4 has a chord, an edge between two of
its vertices that is not an edge of the cycle. -/
@[book "def:vcol-chordal"]
def IsChordalBook (G : SimpleGraph V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → 4 ≤ c.length →
    ∃ x ∈ c.support, ∃ y ∈ c.support, G.Adj x y ∧ s(x, y) ∉ c.edges

/-- A vertex is simplicial if its neighbours form a clique. -/
@[book "def:vcol-chordal"]
def IsSimplicialBook (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.neighborSet v)

/-- A perfect elimination order is an order `v_1, ..., v_n` of the vertices in which each `v_i`
is simplicial in the graph on `v_i, ..., v_n`: its later neighbours form a clique. -/
@[book "def:vcol-chordal"]
def IsPerfectEliminationBook (G : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ (∀ v, v ∈ l) ∧ ∀ i : Fin l.length,
    G.IsClique {w | G.Adj (l.get i) w ∧ ∃ j : Fin l.length, i < j ∧ l.get j = w}

end Math3.D3
