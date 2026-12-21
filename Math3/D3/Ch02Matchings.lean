/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Math3.D3.Ch01Connectivity

/-!
# D3 Chapter 2: Matchings in General Graphs

The statements of Chapter 2 of D3 Graph Theory. A matching is Mathlib's
`SimpleGraph.Subgraph.IsMatching`, and a perfect matching is `Subgraph.IsPerfectMatching`. For a
set `S` of vertices, `odd(G - S)` is the number of odd components of the graph without `S`, as
in Mathlib's `SimpleGraph.IsTutteViolator`.

These statements are not stated here: `prop:gmat-deficiency-parity`,
`cor:gmat-petersen-again`, the Tutte-Berge formula `thm:gmat-tutte-berge`,
`cor:gmat-barrier-maximum`, Lovász's ear theorem `thm:gmat-factor-critical-ears`,
`lem:gmat-gallai`, the Gallai-Edmonds theorem `thm:gmat-gallai-edmonds`, `lem:gmat-stability`,
the alternating forests `def:gmat-alternating-tree`, the shrinking lemma `thm:gmat-shrinking`,
`thm:gmat-blossom-correct`, Gallai's identities `thm:gmat-gallai-identities` and
`prop:gmat-konig-edge-cover`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Deficiency and Tutte's theorem -/

/-- The number `odd(G - S)` of odd components of `G - S`. -/
noncomputable def oddCompBook (G : SimpleGraph V) (S : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard

/-- The deficiency `def(G)` is the largest value of `odd(G - S) - |S|` over all sets `S` of
vertices, the empty set included. -/
@[book "def:gmat-deficiency"]
noncomputable def deficiencyBook [Fintype V] (G : SimpleGraph V) : ℤ :=
  (univ : Finset (Finset V)).sup' univ_nonempty fun S => (oddCompBook G S : ℤ) - #S

/-- **Theorem (Tutte's theorem).** A graph `G` has a perfect matching if and only if
`odd(G - S) ≤ |S|` for every set `S` of vertices of `G`.

In Lean: Mathlib's `SimpleGraph.tutte`. -/
@[book "thm:gmat-tutte"]
theorem tutte_book [Finite V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ∀ S : Set V, oddCompBook G S ≤ S.ncard :=
  tutte.trans (forall_congr' fun _ => not_lt)

/-- **Proposition (Hall from Tutte).** Let `G` be bipartite with the sides `X` and `Y`, and let
`|N(T)| ≥ |T|` for every `T ⊆ X`. Then `G` has a matching that covers `X`.

In Lean: Mathlib's `SimpleGraph.exists_isMatching_of_forall_ncard_le`, whose proof goes through
Hall's theorem and not through Tutte's theorem. -/
@[book "prop:gmat-hall-from-tutte"]
theorem hall_of_bipartite {G : SimpleGraph V} [G.LocallyFinite] {X Y : Set V}
    (hG : G.IsBipartiteWith X Y)
    (h : ∀ T ⊆ X, T.ncard ≤ (⋃ x ∈ T, G.neighborSet x).ncard) :
    ∃ M : G.Subgraph, X ⊆ M.verts ∧ M.IsMatching :=
  exists_isMatching_of_forall_ncard_le hG h

/-- A barrier of `G` is a set `S` of vertices with `odd(G - S) - |S| = def(G)`. -/
@[book "def:gmat-barrier"]
def IsBarrierBook [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  (oddCompBook G S : ℤ) - #S = deficiencyBook G

/-! ### Factor-critical graphs and odd ears -/

/-- A graph `G` is factor-critical when `G - v` has a perfect matching for every vertex `v`. -/
@[book "def:gmat-factor-critical"]
def IsFactorCriticalBook (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : (G.induce {v}ᶜ).Subgraph, M.IsPerfectMatching

/-- An odd ear of a subgraph `H`: a path between two different vertices of `H`, or a cycle
through one vertex of `H`, with an odd number of edges, whose other vertices and edges are not
in `H`. -/
@[book "def:gmat-odd-ear"]
def IsOddEarBook {G : SimpleGraph V} (H : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  Odd p.length ∧ u ∈ H.verts ∧ v ∈ H.verts ∧
    (∀ i, 0 < i → i < p.length → p.getVert i ∉ H.verts) ∧ (∀ e ∈ p.edges, e ∉ H.edgeSet) ∧
    ((u ≠ v ∧ p.IsPath) ∨ ∃ h : u = v, (p.copy rfl h.symm).IsCycle)

/-- The subgraphs `P_0 ∪ ... ∪ P_i` of an odd ear decomposition: `P_0` is a single vertex, and
each later `P_i` is an odd ear of the union of the earlier ones. -/
inductive OddEarBuiltBook {G : SimpleGraph V} : G.Subgraph → Prop
  | vertex (w : V) : OddEarBuiltBook (G.singletonSubgraph w)
  | ear {H : G.Subgraph} {u v : V} (p : G.Walk u v) :
      OddEarBuiltBook H → IsOddEarBook H p → OddEarBuiltBook (H ⊔ p.toSubgraph)

/-- An odd ear decomposition of `G` is a sequence `P_0, P_1, ..., P_k` of subgraphs with the
union `G`, in which `P_0` is a single vertex and each `P_i` with `i ≥ 1` is an ear or a closed
ear of `P_0 ∪ ... ∪ P_{i-1}` with an odd number of edges. -/
@[book "def:gmat-odd-ear"]
def HasOddEarDecompositionBook (G : SimpleGraph V) : Prop :=
  OddEarBuiltBook (⊤ : G.Subgraph)

/-! ### The Gallai-Edmonds sets -/

/-- A maximum matching: a matching with at least as many edges as each matching of `G`. -/
def IsMaximumMatchingBook {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard

/-- The set `D(G)` of the vertices that some maximum matching of `G` misses. -/
@[book "def:gmat-gallai-edmonds-sets"]
def gallaiDBook (G : SimpleGraph V) : Set V :=
  {v | ∃ M : G.Subgraph, IsMaximumMatchingBook M ∧ v ∉ M.verts}

/-- The set `A(G)` of the vertices outside `D(G)` with a neighbour in `D(G)`. -/
@[book "def:gmat-gallai-edmonds-sets"]
def gallaiABook (G : SimpleGraph V) : Set V :=
  {v | v ∉ gallaiDBook G ∧ ∃ w ∈ gallaiDBook G, G.Adj v w}

/-- The set `C(G)` of all other vertices. -/
@[book "def:gmat-gallai-edmonds-sets"]
def gallaiCBook (G : SimpleGraph V) : Set V :=
  (gallaiDBook G ∪ gallaiABook G)ᶜ

/-! ### Blossoms and edge covers -/

/-- A blossom for a matching `M` is an odd cycle `B` with `(|B| - 1)/2` edges in `M`. Its base
is the one vertex of `B` that these edges miss.

In Lean: the cycle is a closed walk `c` at its base `b`. -/
@[book "def:gmat-blossom"]
def IsBlossomBook {G : SimpleGraph V} (M : Set (Sym2 V)) {b : V} (c : G.Walk b b) : Prop :=
  c.IsCycle ∧ Odd c.length ∧ 2 * {e | e ∈ c.edges ∧ e ∈ M}.ncard + 1 = c.length ∧
    ∀ e ∈ c.edges, e ∈ M → b ∉ e

/-- An edge cover of `G` is a set `L` of edges such that every vertex is an end of an edge
of `L`. -/
@[book "def:gmat-edge-cover"]
def IsEdgeCoverBook (G : SimpleGraph V) (L : Set (Sym2 V)) : Prop :=
  L ⊆ G.edgeSet ∧ ∀ v : V, ∃ e ∈ L, v ∈ e

/-- The edge cover number `β'(G)`, the smallest size of an edge cover. -/
@[book "def:gmat-edge-cover"]
noncomputable def edgeCoverNumBook (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (L : Set (Sym2 V)) (_ : IsEdgeCoverBook G L), L.encard

end Math3.D3
