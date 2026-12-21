/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import Math3.Core

/-!
# D3 Chapter 1: Connectivity

The statements of Chapter 1 of D3 Graph Theory. A graph is Mathlib's `SimpleGraph V`. For a set
`S` of vertices, `G - S` is the induced graph `G.induce Sᶜ`, and for a set `F` of edges, `G - F`
is `G.deleteEdges F`. A `k`-edge-connected graph is Mathlib's `SimpleGraph.IsEdgeConnected`.

Mathlib does not have Menger's theorem, blocks or ear decompositions yet. These statements are
not stated here: the first inequality `κ(G) ≤ κ'(G)` of `thm:kcon-whitney-inequality`,
`prop:kcon-blocks-meet`, `thm:kcon-block-tree`, `prop:kcon-lowpoint`,
`thm:kcon-whitney-two-connected`, `thm:kcon-closed-ears`, `prop:kcon-chains`,
`lem:kcon-bad-contraction`, `thm:kcon-contractible-edge`, `cor:kcon-from-k4`,
`thm:kcon-tutte-wheel`, Menger's theorems `thm:kcon-menger`, `thm:kcon-menger-edge` and
`thm:kcon-menger-directed`, `lem:kcon-flow-paths`, `lem:kcon-delete-edge`,
`thm:kcon-whitney-k-connected`, `lem:kcon-expansion`, `lem:kcon-fan`, `cor:kcon-two-paths`,
`prop:kcon-dirac-cycle` and Mader's theorem `thm:kcon-mader`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Separating sets and connectivity -/

/-- A set `S` of vertices is a separating set of `G` when `G - S` has more than one component. -/
@[book "def:kcon-separating-set"]
def IsSeparatingSetBook (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (G.induce Sᶜ).Preconnected

/-- For two vertices `x` and `y` outside `S`, the set `S` separates `x` from `y` when `x` and `y`
lie in different components of `G - S`: each walk from `x` to `y` meets `S`. -/
@[book "def:kcon-separating-set"]
def SeparatesBook (G : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  x ∉ S ∧ y ∉ S ∧ ∀ p : G.Walk x y, ∃ v ∈ p.support, v ∈ S

/-- The connectivity `κ(G)` is the least size of a set `S` of vertices such that `G - S` is
disconnected or has only one vertex. -/
@[book "def:kcon-connectivity"]
noncomputable def connectivityBook [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, #S = k ∧
    (¬ (G.induce (S : Set V)ᶜ).Preconnected ∨ Fintype.card V ≤ k + 1)}

/-- A graph is `k`-connected when it has more than `k` vertices and `G - S` is connected for
each set `S` of fewer than `k` vertices. -/
@[book "def:kcon-k-connected"]
def IsKConnectedBook [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, #S < k → (G.induce (S : Set V)ᶜ).Connected

/-- The edge connectivity `κ'(G)` is the least size of a set `F` of edges such that `G - F` is
disconnected. -/
@[book "def:kcon-edge-connectivity"]
noncomputable def edgeConnectivityBook (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ F : Finset (Sym2 V), #F = k ∧ ¬ (G.deleteEdges F).Preconnected}

/-- A graph is `k`-edge-connected when it has at least two vertices and `G - F` is connected for
each set `F` of fewer than `k` edges.

In Lean: the second condition is Mathlib's `SimpleGraph.IsEdgeConnected`. -/
@[book "def:kcon-edge-connectivity"]
def IsKEdgeConnectedBook (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nontrivial V ∧ G.IsEdgeConnected k

/-- **Theorem (Whitney's inequality), in part.** A `k`-edge-connected graph has minimum degree
at least `k`, so `κ'(G) ≤ δ(G)`.

In Lean: Mathlib's `SimpleGraph.IsEdgeConnected.le_degree` at a vertex of least degree. The
inequality `κ(G) ≤ κ'(G)` is not stated here. -/
@[book "thm:kcon-whitney-inequality"]
theorem edgeConnected_le_minDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (h : IsKEdgeConnectedBook G k) : k ≤ G.minDegree := by
  have := h.1
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact_mod_cast h.2.le_degree (u := v)

/-! ### Cut vertices and blocks -/

/-- A vertex `v` is a cut vertex of `G` when `G - v` has more components than `G`. -/
@[book "def:kcon-cut-vertex"]
def IsCutVertexBook (G : SimpleGraph V) (v : V) : Prop :=
  Nat.card G.ConnectedComponent < Nat.card (G.induce {v}ᶜ).ConnectedComponent

/-- A block of `G` is a maximal connected subgraph of `G` that has no cut vertex of its own. -/
@[book "def:kcon-block"]
def IsBlockBook (G : SimpleGraph V) (B : G.Subgraph) : Prop :=
  Maximal (fun H : G.Subgraph => H.Connected ∧ ∀ v : H.verts, ¬ IsCutVertexBook H.coe v) B

/-- The block-cutvertex graph of `G` is the bipartite graph on the blocks and the cut vertices
of `G`, with an edge between a block `B` and a cut vertex `c` when `c ∈ B`. -/
@[book "def:kcon-block-graph"]
def blockCutGraphBook (G : SimpleGraph V) :
    SimpleGraph ({B : G.Subgraph // IsBlockBook G B} ⊕ {v : V // IsCutVertexBook G v}) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | .inl B, .inr c => c.1 ∈ B.1.verts
    | _, _ => False

/-! ### Ear decompositions -/

/-- An ear of a subgraph `H` of `G` is a path of `G` whose two ends are different vertices of
`H` and whose other vertices and edges are not in `H`. -/
@[book "def:kcon-ear-decomposition"]
def IsEarBook {G : SimpleGraph V} (H : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ u ≠ v ∧ u ∈ H.verts ∧ v ∈ H.verts ∧
    (∀ i, 0 < i → i < p.length → p.getVert i ∉ H.verts) ∧ ∀ e ∈ p.edges, e ∉ H.edgeSet

/-- The subgraphs `P_0 ∪ ... ∪ P_i` of an ear decomposition: `P_0` is a cycle, and each later
`P_i` is an ear of the union of the earlier ones. -/
inductive EarBuiltBook {G : SimpleGraph V} : G.Subgraph → Prop
  | cycle {u : V} (c : G.Walk u u) : c.IsCycle → EarBuiltBook c.toSubgraph
  | ear {H : G.Subgraph} {u v : V} (p : G.Walk u v) :
      EarBuiltBook H → IsEarBook H p → EarBuiltBook (H ⊔ p.toSubgraph)

/-- An ear decomposition of `G` is a sequence `P_0, P_1, ..., P_k` in which `P_0` is a cycle,
each `P_i` with `i ≥ 1` is an ear of `P_0 ∪ ... ∪ P_{i-1}`, and the union is `G`. -/
@[book "def:kcon-ear-decomposition"]
def HasEarDecompositionBook (G : SimpleGraph V) : Prop :=
  EarBuiltBook (⊤ : G.Subgraph)

/-! ### Contraction and wheels -/

/-- The contraction `G/e` of the edge `e = xy`: the vertices `x` and `y` become one vertex,
adjacent to each other vertex that is adjacent to `x` or to `y` in `G`.

In Lean: the vertices of `G/e` are the vertices other than `y`, and `x` plays the new vertex. -/
@[book "def:kcon-contraction"]
def contractEdgeBook (G : SimpleGraph V) (x y : V) : SimpleGraph {w : V // w ≠ y} :=
  SimpleGraph.fromRel fun a b => G.Adj a.1 b.1 ∨ (a.1 = x ∧ G.Adj y b.1)

/-- For `n ≥ 3` the wheel `W_n` is the cycle `C_n` with one more vertex, the hub, adjacent to
all vertices of the cycle.

In Lean: the hub is `none`, and the rim is Mathlib's `cycleGraph n` on `some i`. -/
@[book "def:kcon-wheel"]
def wheelBook (n : ℕ) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | none, some _ => True
    | some i, some j => (cycleGraph n).Adj i j
    | _, _ => False

/-! ### Disjoint paths -/

/-- Paths from `x` to `y` are internally disjoint when no two of them share a vertex other
than `x` and `y`. -/
@[book "def:kcon-disjoint-paths"]
def InternallyDisjointBook {G : SimpleGraph V} {x y : V} {ι : Type*} (P : ι → G.Walk x y) :
    Prop :=
  (∀ i, (P i).IsPath) ∧ ∀ i j, i ≠ j → ∀ v ∈ (P i).support, v ∈ (P j).support → v = x ∨ v = y

/-- A set `X` of vertices separates `A` from `B` when each `A`-`B` path has a vertex in `X`.

In Lean: each walk from `A` to `B` meets `X`, which is the same, since each such walk contains
an `A`-`B` path. -/
@[book "def:kcon-disjoint-paths"]
def SeparatesSetsBook (G : SimpleGraph V) (A B X : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ X

/-! ### Directed graphs and flows -/

/-- A directed graph has arcs `uv` between different vertices. The out-degree of `v` is the
number of arcs with the tail `v`.

In Lean: a directed graph is Mathlib's `Digraph V` with no loops. -/
@[book "def:kcon-directed-graph"]
def IsLooplessBook (D : Digraph V) : Prop :=
  ∀ v, ¬ D.Adj v v

/-- The out-degree `deg⁺(v)`, the number of arcs with the tail `v`. -/
@[book "def:kcon-directed-graph"]
def outDegreeBook [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  #{w | D.Adj v w}

/-- The in-degree `deg⁻(v)`, the number of arcs with the head `v`. -/
@[book "def:kcon-directed-graph"]
def inDegreeBook [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  #{w | D.Adj w v}

/-- The residual graph `D_F` of a unit flow `F`, a set of arcs of `D`: it has the arc `uv` for
each arc `uv ∉ F` of `D`, and the reversed arc `vu` for each arc `uv ∈ F`. -/
@[book "def:kcon-residual-graph"]
def residualBook (D : Digraph V) (F : Set (V × V)) : Digraph V where
  Adj u v := (D.Adj u v ∧ (u, v) ∉ F) ∨ (D.Adj v u ∧ (v, u) ∈ F)

end Math3.D3
