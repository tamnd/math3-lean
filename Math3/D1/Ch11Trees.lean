/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Math3.D1.Ch10Connectivity

/-!
# D1 Chapter 11: Trees

This module states and proves the results of Chapter 11 of the volume D1.

* Trees and forests and their link to Mathlib's `SimpleGraph.IsTree` and `IsAcyclic`, the
  count of the edges of a forest, and six equivalent forms of a tree.
* Leaves, the two leaves of a tree, and the removal of a leaf.
* Spanning trees, their existence exactly for connected graphs, and the exchange of an edge.
* Minimum spanning trees and the cut property. Kruskal's algorithm and Prim's algorithm as
  programs that run, with the proofs that they return a minimum spanning tree.
* Union-find with union by size and path compression as a program that runs, with some
  invariants, and the bound `2 ^ h ≤ s` for union by size.
* Rooted trees and the parent of a vertex, the count of binary trees by the Catalan numbers, and
  the bound on the height of a binary tree.
* The Prüfer code of a tree and the decoding of a code as programs that run.

Not stated here: the degrees in the Prüfer code, Cayley's formula and the matrix-tree theorem.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D1

open Finset SimpleGraph Function
open scoped List

variable {V : Type*}

/-! ### Trees and forests -/

/-- A tree is a connected graph with no cycle.

In Lean: `TreeIsTree G` says that `G` is connected and acyclic. `treeIsTree_iff` matches it with
Mathlib's `SimpleGraph.IsTree`, which the rest of the module uses. -/
@[book "def:tree"]
def TreeIsTree (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.IsAcyclic

theorem treeIsTree_iff (G : SimpleGraph V) : TreeIsTree G ↔ G.IsTree :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.connected, h.isAcyclic⟩⟩

/-- A forest is a graph with no cycle. A graph with no cycle is also called acyclic.

In Lean: a cycle is Mathlib's `Walk.IsCycle`. `treeIsForest_iff` matches the definition with
Mathlib's `SimpleGraph.IsAcyclic`. -/
@[book "def:forest"]
def TreeIsForest (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), ¬c.IsCycle

theorem treeIsForest_iff (G : SimpleGraph V) : TreeIsForest G ↔ G.IsAcyclic :=
  isAcyclic_iff_forall_not_isCycle.symm

/-- Let `G` be a graph with `n` vertices, `m` edges and `c` components. Then `m = n - c` if `G`
is a forest, and `m > n - c` if `G` has a cycle.

In Lean: `m = n - c` is written `m + c = n`, and `m > n - c` is written `n < m + c`. The number
`m` is `G.edgeSet.ncard`, and `n` and `c` are cardinals `Nat.card`. -/
@[book "prop:tree-forest-edges"]
theorem tree_forest_edges [Finite V] (G : SimpleGraph V) :
    (G.IsAcyclic → G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V) ∧
    (¬G.IsAcyclic → Nat.card V < G.edgeSet.ncard + Nat.card G.ConnectedComponent) := by
  refine ⟨fun h => h.ncard_edgeSet_add_card_connectedComponent, fun h => ?_⟩
  obtain ⟨F, hFG, hF, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have h1 := hF.ncard_edgeSet_add_card_connectedComponent
  have h2 : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent := by
    unfold ConnectedComponent
    rw [hreach]
  have hne : F ≠ G := by
    rintro rfl
    exact h hF
  have h3 : F.edgeSet.ncard < G.edgeSet.ncard :=
    Set.ncard_lt_ncard (edgeSet_strict_mono (lt_of_le_of_ne hFG hne)) (Set.toFinite _)
  omega

/-- Let `G` be a graph with `n ≥ 1` vertices and `m` edges. The following statements are
equivalent.

1. `G` is connected and has no cycle.
2. For each two vertices `u` and `v`, `G` has exactly one path from `u` to `v`.
3. `G` is connected, and `m = n - 1`.
4. `G` has no cycle, and `m = n - 1`.
5. `G` is connected, and each edge of `G` is a bridge.
6. `G` has no cycle, and for each two vertices `u` and `v` that are not adjacent, `G + uv` has a
cycle.

In Lean: `n ≥ 1` is `Nonempty V`, and `m = n - 1` is `m + 1 = n` with `m = G.edgeSet.ncard`. A
path is a walk with `Walk.IsPath`, a bridge is Mathlib's `IsBridge`, and `G + uv` is
`G ⊔ edge u v`. In the sixth statement the two vertices are different. -/
@[book "thm:tree-characterizations"]
theorem tree_characterizations [Finite V] [Nonempty V] (G : SimpleGraph V) :
    List.TFAE [G.Connected ∧ G.IsAcyclic,
      ∀ u v : V, ∃! p : G.Walk u v, p.IsPath,
      G.Connected ∧ G.edgeSet.ncard + 1 = Nat.card V,
      G.IsAcyclic ∧ G.edgeSet.ncard + 1 = Nat.card V,
      G.Connected ∧ ∀ e ∈ G.edgeSet, G.IsBridge e,
      G.IsAcyclic ∧ ∀ u v : V, u ≠ v → ¬G.Adj u v → ¬(G ⊔ edge u v).IsAcyclic] := by
  have h0 : G.Connected ∧ G.IsAcyclic ↔ G.IsTree := treeIsTree_iff G
  tfae_have 1 ↔ 2 := by
    rw [h0, isTree_iff_existsUnique_path]
    exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩
  tfae_have 1 ↔ 3 := by
    rw [h0, isTree_iff_connected_and_card, Nat.card_coe_set_eq]
  tfae_have 1 ↔ 4 := by
    rw [h0, isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  tfae_have 1 ↔ 5 := by
    refine and_congr_right fun _ => isAcyclic_iff_forall_isBridge.trans ?_
    exact ⟨fun h e he => h he, fun h e he => h e he⟩
  tfae_have 1 ↔ 6 := by
    constructor
    · rintro ⟨hc, ha⟩
      refine ⟨ha, fun u v huv hadj h => ?_⟩
      rw [isAcyclic_sup_fromEdgeSet_iff] at h
      rcases h.2 (hc.preconnected u v) with h' | h'
      · exact huv h'
      · exact hadj h'
    · rintro ⟨ha, hmax⟩
      refine ⟨⟨fun u v => ?_⟩, ha⟩
      by_cases huv : u = v
      · rw [huv]
      by_cases hadj : G.Adj u v
      · exact hadj.reachable
      by_contra hr
      exact hmax u v huv hadj (isAcyclic_sup_fromEdgeSet_iff.mpr ⟨ha, fun h => absurd h hr⟩)
  tfae_finish

/-! ### Leaves -/

/-- A leaf of a graph is a vertex of degree 1. A vertex of a tree that is not a leaf is an
internal vertex.

In Lean: the degree is Mathlib's `SimpleGraph.degree`, which needs a locally finite graph. -/
@[book "def:leaf"]
def TreeIsLeaf (G : SimpleGraph V) [G.LocallyFinite] (v : V) : Prop :=
  G.degree v = 1

/-- An internal vertex is a vertex that is not a leaf. -/
@[book "def:leaf"]
def TreeIsInternal (G : SimpleGraph V) [G.LocallyFinite] (v : V) : Prop :=
  ¬TreeIsLeaf G v

/-- Every tree with `n ≥ 2` vertices has at least two leaves.

In Lean: the leaves are the vertices `v` with `G.degree v = 1`, and the result says that there
are at least two of them. -/
@[book "prop:tree-two-leaves"]
theorem tree_two_leaves [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (h2 : 2 ≤ Fintype.card V) : 2 ≤ #{v | G.degree v = 1} := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hG.exists_ne_and_degree_eq_one
  rw [← Finset.card_pair huv]
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_filter]
  rcases hx with rfl | rfl
  · exact ⟨Finset.mem_univ _, by convert hu⟩
  · exact ⟨Finset.mem_univ _, by convert hv⟩

/-- Let `T` be a tree with `n ≥ 2` vertices and let `v` be a leaf. Then `T - v` is a tree with
`n - 1` vertices. Conversely, if `T'` is a tree and `w` is a new vertex joined to one vertex of
`T'`, the result is a tree.

In Lean: `T - v` is `G.induce {v}ᶜ`. The converse is stated for the same graph: if `v` has
degree 1 and `G - v` is a tree, then `G` is a tree. Here `G` is the tree `G - v` with the new
vertex `v` joined to its one neighbour. A leaf forces `n ≥ 2`, so this is not a hypothesis. -/
@[book "prop:tree-remove-leaf"]
theorem tree_remove_leaf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hv : G.degree v = 1) :
    (G.IsTree → (G.induce {v}ᶜ).IsTree ∧ Nat.card ({v}ᶜ : Set V) = Fintype.card V - 1) ∧
    ((G.induce {v}ᶜ).IsTree → G.IsTree) := by
  classical
  refine ⟨fun hT => ⟨⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv,
    hT.isAcyclic.induce _⟩, ?_⟩, fun hT' => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Set.card_singleton]
  obtain ⟨a, ha, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  have hav : a ≠ v := (G.ne_of_adj ha).symm
  have hr : ∀ x, G.Reachable a x := by
    intro x
    by_cases hx : x = v
    · rw [hx]
      exact ha.symm.reachable
    have h := hT'.connected.preconnected ⟨a, hav⟩ ⟨x, hx⟩
    exact h.map (Embedding.induce _).toHom
  have hconn : G.Connected := by
    have : Nonempty V := ⟨v⟩
    exact ⟨fun x y => (hr x).symm.trans (hr y)⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have h1 := hT'.ncard_edgeSet_add_one
  have h2 := G.card_edgeFinset_induce_compl_singleton v
  have h3 := G.card_edgeFinset_deleteIncidenceSet v
  have hpos : 0 < #G.edgeFinset := Finset.card_pos.mpr ⟨s(v, a), by simpa using ha⟩
  rw [← coe_edgeFinset, Set.ncard_coe_finset, h2, h3, hv] at h1
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset]
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Set.card_singleton] at h1
  rw [Nat.card_eq_fintype_card]
  have : 2 ≤ Fintype.card V := by
    rw [← Finset.card_pair hav]
    exact Finset.card_le_univ _
  omega


/-! ### Spanning trees -/

/-- A spanning tree of a graph `G` is a subgraph of `G` that is a tree and contains all vertices
of `G`.

In Lean: a subgraph with all the vertices of `G` is a graph `T` on the same vertex type with
`T ≤ G`. -/
@[book "def:spanning-tree"]
def TreeIsSpanningTree (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree

/-- A graph has a spanning tree if and only if it is connected. -/
@[book "thm:spanning-tree-exists"]
theorem tree_spanning_tree_exists (G : SimpleGraph V) :
    (∃ T, TreeIsSpanningTree G T) ↔ G.Connected := by
  constructor
  · rintro ⟨T, hle, hT⟩
    exact hT.connected.mono hle
  · intro h
    obtain ⟨T, hle, hT⟩ := h.exists_isTree_le
    exact ⟨T, hle, hT⟩

theorem tree_edge_le {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) : edge u v ≤ G := by
  intro a b hab
  rw [edge_adj] at hab
  obtain ⟨h | h, -⟩ := hab
  · rw [h.1, h.2]
    exact huv
  · rw [h.1, h.2]
    exact huv.symm

theorem tree_edgeSet_exchange {T : SimpleGraph V} {u v : V} (huv : u ≠ v) (f : Sym2 V) :
    ((T ⊔ edge u v).deleteEdges {f}).edgeSet = insert s(u, v) T.edgeSet \ {f} := by
  rw [edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_singleton]

/-- Let `T` be a spanning tree of `G`, and let `e = uv` be an edge of `G` that is not in `T`.
Then `T + e` has exactly one cycle, formed by `e` and the path from `u` to `v` in `T`. For each
edge `f` on this cycle, `T + e - f` is a spanning tree of `G`.

In Lean: `T + e` is `T ⊔ edge u v` and `T + e - f` is `(T ⊔ edge u v).deleteEdges {f}`, and `p`
is the path from `u` to `v` in `T`. The first part gives the cycle made of `e` and `p`. The second
part says that each cycle of `T + e` has these same edges, so it is this cycle, up to the start and
the direction of the closed walk. -/
@[book "prop:tree-exchange"]
theorem tree_exchange [Finite V] {G T : SimpleGraph V} (hT : TreeIsSpanningTree G T) {u v : V}
    (huv : G.Adj u v) (hnot : ¬T.Adj u v) (p : T.Walk u v) (hp : p.IsPath) :
    (∃ c : (T ⊔ edge u v).Walk u u, c.IsCycle ∧ c.edges = s(u, v) :: p.reverse.edges) ∧
    (∀ (x : V) (c : (T ⊔ edge u v).Walk x x), c.IsCycle → c.edges ~ s(u, v) :: p.edges) ∧
    ∀ f ∈ s(u, v) :: p.edges, TreeIsSpanningTree G ((T ⊔ edge u v).deleteEdges {f}) := by
  have huv' : u ≠ v := G.ne_of_adj huv
  have hadj : (T ⊔ edge u v).Adj u v := by
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv'⟩
  have hle : T ≤ T ⊔ edge u v := le_sup_left
  have hnotin : s(u, v) ∉ T.edgeSet := fun h => hnot h
  let c : (T ⊔ edge u v).Walk u u := Walk.cons hadj (p.reverse.mapLe hle)
  have hce : c.edges = s(u, v) :: p.reverse.edges := by
    simp only [c, Walk.edges_cons, Walk.edges_mapLe_eq_edges]
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.edges_mapLe_eq_edges, Walk.isPath_mapLe]
    exact ⟨hp.reverse, fun h => hnotin (p.reverse.edges_subset_edgeSet h)⟩
  have hdel : ∀ (x : V) (c' : (T ⊔ edge u v).Walk x x), c'.IsCycle → ∀ f ∈ c'.edges,
      TreeIsSpanningTree G ((T ⊔ edge u v).deleteEdges {f}) := by
    intro x c' hc' f hf
    refine ⟨(deleteEdges_le _).trans (sup_le hT.1 (tree_edge_le huv)), ?_⟩
    have hconn : (T ⊔ edge u v).Connected := hT.2.connected.mono hle
    have hnb : ¬(T ⊔ edge u v).IsBridge f := fun hb => hb.notMem_edges_of_isCycle hc' hf
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb, ?_⟩
    have hfT : f ∈ insert s(u, v) T.edgeSet := by
      have h1 := c'.edges_subset_edgeSet hf
      rwa [edgeSet_sup, edgeSet_edge_of_ne huv', Set.union_singleton] at h1
    rw [Nat.card_coe_set_eq, tree_edgeSet_exchange huv', Set.ncard_sdiff_singleton_of_mem hfT,
      Set.ncard_insert_of_notMem hnotin, ← hT.2.ncard_edgeSet_add_one]
    omega
  have hsub : ∀ (x y : V) (c₁ : (T ⊔ edge u v).Walk x x) (c₂ : (T ⊔ edge u v).Walk y y),
      c₁.IsCycle → c₂.IsCycle → c₁.edges ⊆ c₂.edges := by
    intro x y c₁ c₂ h₁ h₂ f hf
    by_contra hf₂
    have hsub : ∀ e ∈ c₂.edges, e ∈ ((T ⊔ edge u v).deleteEdges {f}).edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges]
      refine ⟨c₂.edges_subset_edgeSet he, fun h => hf₂ ?_⟩
      rwa [← Set.mem_singleton_iff.mp h]
    exact (hdel x c₁ h₁ f hf).2.isAcyclic _ (h₂.transfer hsub)
  have hperm : c.edges ~ s(u, v) :: p.edges := by
    rw [hce, Walk.edges_reverse]
    exact (List.reverse_perm _).cons _
  refine ⟨⟨c, hc, hce⟩, fun x c' hc' => ?_, fun f hf => hdel u c hc f (hperm.mem_iff.mpr hf)⟩
  refine List.Perm.trans ?_ hperm
  rw [List.perm_ext_iff_of_nodup hc'.edges_nodup hc.edges_nodup]
  exact fun f => ⟨fun hf => hsub x u c' c hc' hc hf, fun hf => hsub u x c c' hc hc' hf⟩

/-! ### Minimum spanning trees -/

/-- The weight `w(T)` of a graph `T`: the sum of the weights of its edges. -/
noncomputable def treeWeight {R : Type*} [AddCommMonoid R] (w : Sym2 V → R)
    (T : SimpleGraph V) : R :=
  ∑ᶠ e ∈ T.edgeSet, w e

/-- A minimum spanning tree of a connected weighted graph `G` is a spanning tree `T` of `G` with
the smallest weight `w(T)` among all spanning trees of `G`.

In Lean: the weights are a function `w : Sym2 V → R` on the edges, with values in an ordered
monoid `R` such as `ℕ`, `ℤ` or `ℝ`. -/
@[book "def:minimum-spanning-tree"]
def TreeIsMinSpanningTree {R : Type*} [AddCommMonoid R] [LE R] (G : SimpleGraph V)
    (w : Sym2 V → R) (T : SimpleGraph V) : Prop :=
  TreeIsSpanningTree G T ∧ ∀ T', TreeIsSpanningTree G T' → treeWeight w T ≤ treeWeight w T'

theorem tree_weight_exchange {R : Type*} [AddCommMonoid R] [Finite V] (w : Sym2 V → R)
    {T : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnot : s(u, v) ∉ T.edgeSet) {f : Sym2 V}
    (hf : f ∈ T.edgeSet) :
    treeWeight w ((T ⊔ edge u v).deleteEdges {f}) + w f = treeWeight w T + w s(u, v) := by
  unfold treeWeight
  rw [tree_edgeSet_exchange huv, add_comm, ← finsum_mem_insert _
    (show f ∉ insert s(u, v) T.edgeSet \ {f} from fun h => h.2 rfl) (Set.toFinite _),
    Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_insert_of_mem _ hf),
    finsum_mem_insert _ hnot (Set.toFinite _), add_comm]

/-- Let `G` be a connected weighted graph, and let `F` be a set of edges that lies in some
minimum spanning tree. Let `S` be a set of vertices with `S ≠ ∅`, `S ≠ V`, such that no edge of
`F` is in the cut of `S`. If `e` is an edge of the cut of `S` with the smallest weight, then
`F ∪ {e}` lies in some minimum spanning tree.

In Lean: `e = uv` with `u ∈ S` and `v ∉ S`, so `S ≠ ∅` and `S ≠ V` follow. The graph is
connected because it has a spanning tree. -/
@[book "thm:cut-property"]
theorem tree_cut_property {R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] [Finite V] {G : SimpleGraph V} (w : Sym2 V → R)
    {F : Set (Sym2 V)} (hF : ∃ T, TreeIsMinSpanningTree G w T ∧ F ⊆ T.edgeSet) {S : Set V}
    (hFS : ∀ x y, s(x, y) ∈ F → (x ∈ S ↔ y ∈ S)) {u v : V} (huv : G.Adj u v) (hu : u ∈ S)
    (hv : v ∉ S) (hmin : ∀ x y, G.Adj x y → x ∈ S → y ∉ S → w s(u, v) ≤ w s(x, y)) :
    ∃ T, TreeIsMinSpanningTree G w T ∧ insert s(u, v) F ⊆ T.edgeSet := by
  obtain ⟨T, ⟨hTs, hTmin⟩, hFT⟩ := hF
  by_cases hTuv : T.Adj u v
  · exact ⟨T, ⟨hTs, hTmin⟩, Set.insert_subset hTuv hFT⟩
  have huv' : u ≠ v := G.ne_of_adj huv
  obtain ⟨p, hp⟩ := hTs.2.connected.exists_isPath u v
  obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart S hu hv
  have hfp : s(d.fst, d.snd) ∈ p.edges := List.mem_map_of_mem hd
  have hfT : s(d.fst, d.snd) ∈ T.edgeSet := p.edges_subset_edgeSet hfp
  have hfF : s(d.fst, d.snd) ∉ F := fun h => hd2 ((hFS _ _ h).mp hd1)
  have hwe : w s(u, v) ≤ w s(d.fst, d.snd) := hmin _ _ (hTs.1 d.adj) hd1 hd2
  obtain ⟨-, -, hex⟩ := tree_exchange hTs huv hTuv p hp
  have hnot : s(u, v) ∉ T.edgeSet := fun h => hTuv h
  have hw := tree_weight_exchange w huv' hnot hfT
  refine ⟨_, ⟨hex _ (List.mem_cons_of_mem _ hfp), fun T'' hT'' => le_trans ?_ (hTmin T'' hT'')⟩, ?_⟩
  · refine le_of_add_le_add_right (a := w s(d.fst, d.snd)) ?_
    rw [hw]
    exact add_le_add_right hwe _
  · rw [tree_edgeSet_exchange huv']
    intro e he
    rcases he with rfl | he
    · exact ⟨Set.mem_insert _ _, fun h => hnot ((Set.mem_singleton_iff.mp h) ▸ hfT)⟩
    · exact ⟨Set.mem_insert_of_mem _ (hFT he), fun h => hfF ((Set.mem_singleton_iff.mp h) ▸ he)⟩

/-! ### Rooted trees -/

/-- A rooted tree is a tree `T` with one chosen vertex `r`, the root. For a vertex `v ≠ r`, the
parent of `v` is the vertex after `v` on the path from `v` to `r`, and `v` is a child of its
parent.

In Lean: the tree is `G` with `hG : G.IsTree`, and the parent of `v` is the second vertex
`Walk.snd` of the unique path from `v` to `r`. `treeParent_spec` says that the parent of
`v ≠ r` is adjacent to `v`, and that the path from `v` to `r` is the edge to the parent followed
by a path from the parent to `r` that does not meet `v`. -/
@[book "def:rooted-tree"]
noncomputable def treeParent {G : SimpleGraph V} (hG : G.IsTree) (r v : V) : V :=
  (hG.existsUnique_path v r).exists.choose.snd

/-- The vertex `v` is a child of `w` when `v ≠ r` and `w` is the parent of `v`. -/
@[book "def:rooted-tree"]
def TreeIsChild {G : SimpleGraph V} (hG : G.IsTree) (r w v : V) : Prop :=
  v ≠ r ∧ treeParent hG r v = w

theorem treeParent_spec {G : SimpleGraph V} (hG : G.IsTree) (r v : V) (hv : v ≠ r) :
    G.Adj v (treeParent hG r v) ∧
      ∃ q : G.Walk (treeParent hG r v) r, q.IsPath ∧ v ∉ q.support := by
  have hspec := (hG.existsUnique_path v r).exists.choose_spec
  set p := (hG.existsUnique_path v r).exists.choose
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hv
  refine ⟨p.adj_snd hnil, p.tail, hspec.tail, fun h => ?_⟩
  have hs := hspec.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hs
  have e := p.support_tail_of_not_nil hnil
  exact hs.1 (e ▸ h)

/-! ### Binary trees -/

/-- Let `b_n` be the number of binary trees with `n` vertices. Then `b_0 = 1` and
`b_n = ∑_{k=0}^{n-1} b_k b_{n-1-k}` for `n ≥ 1`. So `b_n = (1/(n+1)) (2n choose n)`, the
Catalan number `C_n`.

In Lean: a binary tree is Mathlib's `BinaryTree Unit`, its vertices are its nodes `numNodes`,
and `BinaryTree.treesOfNumNodesEq n` is the finite set of the binary trees with `n` nodes. The
recurrence is written for `n + 1`, and the division is exact. -/
@[book "prop:tree-binary-count"]
theorem tree_binary_count :
    #(BinaryTree.treesOfNumNodesEq 0) = 1 ∧
    (∀ n, #(BinaryTree.treesOfNumNodesEq (n + 1)) =
      ∑ k ∈ range (n + 1), #(BinaryTree.treesOfNumNodesEq k) *
        #(BinaryTree.treesOfNumNodesEq (n - k))) ∧
    ∀ n, #(BinaryTree.treesOfNumNodesEq n) = (2 * n).choose n / (n + 1) ∧
      #(BinaryTree.treesOfNumNodesEq n) = catalan n := by
  simp only [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  refine ⟨catalan_zero, fun n => ?_, fun n => ⟨?_, trivial⟩⟩
  · rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i))]
  · rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

/-- A binary tree of height `h` has at most `2^(h+1) - 1` vertices. So a binary tree with `n`
vertices has height at least `log_2(n + 1) - 1`.

In Lean: Mathlib's `BinaryTree.height` counts the levels: the empty tree has height `0`, and a
tree of height `h` in the book has `height = h + 1`. So the bound reads `n + 1 ≤ 2^(h+1)`, and
the second claim is `⌈log_2(n + 1)⌉ ≤ h + 1`, with the ceiling `Nat.clog`. -/
@[book "prop:tree-binary-height"]
theorem tree_binary_height {α : Type*} (t : BinaryTree α) :
    t.numNodes + 1 ≤ 2 ^ t.height ∧ Nat.clog 2 (t.numNodes + 1) ≤ t.height := by
  have h : t.numNodes + 1 ≤ 2 ^ t.height := by
    induction t with
    | nil => simp
    | node a l r hl hr =>
      simp only [BinaryTree.numNodes, BinaryTree.height, pow_succ]
      have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      omega
  exact ⟨h, Nat.clog_le_of_le_pow h⟩

/-! ### Union by size -/

/-- The trees that union by size builds, described by their number `s` of elements and their
height `h`. A single element is a tree of height `0`. The union of a tree with `a` elements and
height `h_a` and a tree with `b ≤ a` elements and height `h_b` hangs the root of the smaller
tree below the other root, so it has `a + b` elements and height `max h_a (h_b + 1)`. -/
inductive TreeUnionBySize : ℕ → ℕ → Prop
  | single : TreeUnionBySize 1 0
  | union {a b ha hb : ℕ} : TreeUnionBySize a ha → TreeUnionBySize b hb → b ≤ a →
      TreeUnionBySize (a + b) (max ha (hb + 1))

/-- With union by size, each tree of height `h` has at least `2^h` elements. So `Find` takes at
most `log_2 n` steps up.

In Lean: the trees are given by `TreeUnionBySize s h`. The number of steps up in `Find` is at
most the height `h`, and the second part says `h ≤ log_2 s ≤ log_2 n`. -/
@[book "prop:tree-union-size"]
theorem tree_union_size {s h : ℕ} (H : TreeUnionBySize s h) : 2 ^ h ≤ s ∧ h ≤ Nat.log 2 s := by
  have key : 2 ^ h ≤ s := by
    induction H with
    | single => simp
    | @union a b ha hb _ _ hba iha ihb =>
      rcases le_total ha (hb + 1) with hle | hle
      · rw [max_eq_right hle, pow_succ]
        omega
      · rw [max_eq_left hle]
        omega
  exact ⟨key, Nat.le_log_of_pow_le (by norm_num) key⟩

/-! ### Kruskal's algorithm -/

/-- With weights in `ℕ`, each connected graph has a minimum spanning tree. -/
theorem tree_exists_minSpanningTree {G : SimpleGraph V} (hG : G.Connected) (w : Sym2 V → ℕ) :
    ∃ T, TreeIsMinSpanningTree G w T := by
  classical
  have hex : ∃ k, ∃ T, TreeIsSpanningTree G T ∧ treeWeight w T = k := by
    obtain ⟨T, hT⟩ := (tree_spanning_tree_exists G).mpr hG
    exact ⟨_, T, hT, rfl⟩
  obtain ⟨T, hT, hw⟩ := Nat.find_spec hex
  refine ⟨T, hT, fun T' hT' => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨T', hT', rfl⟩

/-- A graph `H` below a tree `T` in which each two vertices are joined is `T`. -/
theorem tree_eq_of_le_of_reachable {T H : SimpleGraph V} (hT : T.IsTree) (hHT : H ≤ T)
    (hreach : ∀ u v, H.Reachable u v) : H = T := by
  refine le_antisymm hHT fun a b hab => ?_
  by_contra hn
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
  rw [isBridge_iff] at hb
  refine hb ((hreach a b).mono fun c d hcd => ?_)
  rw [deleteEdges_adj]
  refine ⟨hHT hcd, fun h => hn ?_⟩
  rw [Set.mem_singleton_iff] at h
  exact (H.mem_edgeSet).mp (h ▸ hcd)

/-- The graph on `Fin n` whose edges are the pairs in the list `F`. -/
def treeListGraph {n : ℕ} (F : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ F

instance {n : ℕ} (F : List (Fin n × Fin n)) : DecidableRel (treeListGraph F).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ F ∨ (b, a) ∈ F)))

theorem treeListGraph_nil {n : ℕ} : treeListGraph ([] : List (Fin n × Fin n)) = ⊥ := by
  ext a b
  simp [treeListGraph]

theorem treeListGraph_cons {n : ℕ} (e : Fin n × Fin n) (F : List (Fin n × Fin n))
    (he : e.1 ≠ e.2) : treeListGraph (e :: F) = treeListGraph F ⊔ edge e.1 e.2 := by
  obtain ⟨x, y⟩ := e
  ext a b
  simp only [treeListGraph, fromRel_adj, List.mem_cons, Prod.mk.injEq, sup_adj, edge_adj]
  constructor
  · rintro ⟨hab, (⟨rfl, rfl⟩ | h) | (⟨rfl, rfl⟩ | h)⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inl ⟨hab, Or.inl h⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab⟩
    · exact Or.inl ⟨hab, Or.inr h⟩
  · rintro (⟨hab, h | h⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hab⟩)
    · exact ⟨hab, Or.inl (Or.inr h)⟩
    · exact ⟨hab, Or.inr (Or.inr h)⟩
    · exact ⟨hab, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hab, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- The edges `(x, y)` with `x < y` of `G`, sorted by their weights. -/
def treeSortedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun x =>
      ((List.finRange n).filter fun y => decide (x < y ∧ G.Adj x y)).map fun y => (x, y)).mergeSort
    fun a b => decide (w s(a.1, a.2) ≤ w s(b.1, b.2))

/-- The loop of Kruskal's algorithm: the edges that are left, and the forest `F` so far. -/
def treeKruskalAux {n : ℕ} : List (Fin n × Fin n) → List (Fin n × Fin n) → List (Fin n × Fin n)
  | [], F => F
  | e :: es, F =>
    treeKruskalAux es (if connBfsDist (treeListGraph F) e.1 e.2 < 0 then e :: F else F)

/-- Kruskal's algorithm.

1. sort the edges so that `w(e_1) ≤ w(e_2) ≤ ... ≤ w(e_m)`; set `F = ∅`
2. for `i = 1, ..., m`:
3. if the ends of `e_i` lie in different components of the graph `(V, F)`:
4. add `e_i` to `F`
5. return `F`

In Lean: the graph is on `Fin n`, the weights are in `ℕ`, and `F` is a list of pairs. The test
of step 3 runs breadth-first search `connBfsDist` of Chapter 10 in the graph `(V, F)`: the ends
lie in different components when the distance is `-1`. -/
@[book "alg:kruskal"]
def treeKruskal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → ℕ) :
    List (Fin n × Fin n) :=
  treeKruskalAux (treeSortedEdges G w) []

theorem tree_bfs_neg_iff {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x y : Fin n) :
    connBfsDist H x y < 0 ↔ ¬H.Reachable x y := by
  obtain ⟨h1, h2, -⟩ := conn_bfs_distance H x
  by_cases h : H.Reachable x y
  · rw [h1 y h]
    simp [h]
  · rw [h2 y h]
    simp [h]

theorem tree_reachable_of_sym2 {W : Type*} {K : SimpleGraph W} {a b x y : W}
    (h : K.Reachable a b) (he : s(a, b) = s(x, y)) : K.Reachable x y := by
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact h
  · rw [← h1, ← h2]
    exact h.symm

theorem tree_kruskalAux_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℕ) :
    ∀ (L F : List (Fin n × Fin n)),
      L.Pairwise (fun a b => w s(a.1, a.2) ≤ w s(b.1, b.2)) →
      (∀ q ∈ L, G.Adj q.1 q.2) →
      treeListGraph F ≤ G →
      (∃ T, TreeIsMinSpanningTree G w T ∧ treeListGraph F ≤ T) →
      (∀ x y, G.Adj x y → (∀ q ∈ L, s(q.1, q.2) ≠ s(x, y)) →
        (treeListGraph F).Reachable x y) →
      treeListGraph (treeKruskalAux L F) ≤ G ∧
        (∃ T, TreeIsMinSpanningTree G w T ∧ treeListGraph (treeKruskalAux L F) ≤ T) ∧
        ∀ x y, G.Adj x y → (treeListGraph (treeKruskalAux L F)).Reachable x y
  | [], F, _, _, hle, hT, hc => ⟨hle, hT, fun x y h => hc x y h (by simp)⟩
  | e :: es, F, hs, hL, hle, hT, hc => by
    rw [List.pairwise_cons] at hs
    have he : G.Adj e.1 e.2 := hL e (List.mem_cons_self ..)
    have hL' : ∀ q ∈ es, G.Adj q.1 q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    by_cases hr : (treeListGraph F).Reachable e.1 e.2
    · have hcond : ¬connBfsDist (treeListGraph F) e.1 e.2 < 0 := by
        rw [tree_bfs_neg_iff]
        exact not_not.mpr hr
      simp only [treeKruskalAux, hcond, ↓reduceIte]
      refine tree_kruskalAux_spec G w es F hs.2 hL' hle hT fun x y hxy hq => ?_
      by_cases hxe : s(e.1, e.2) = s(x, y)
      · exact tree_reachable_of_sym2 hr hxe
      · refine hc x y hxy fun q hq' => ?_
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact hxe
        · exact hq q hq'
    · have hcond : connBfsDist (treeListGraph F) e.1 e.2 < 0 := (tree_bfs_neg_iff _ _ _).mpr hr
      simp only [treeKruskalAux, hcond, ↓reduceIte]
      have hne : e.1 ≠ e.2 := G.ne_of_adj he
      have hcons := treeListGraph_cons e F hne
      refine tree_kruskalAux_spec G w es (e :: F) hs.2 hL' ?_ ?_ ?_
      · rw [hcons]
        exact sup_le hle (tree_edge_le he)
      · obtain ⟨T, hTm, hFT⟩ := hT
        have hcut := tree_cut_property w (F := (treeListGraph F).edgeSet)
          ⟨T, hTm, edgeSet_mono hFT⟩ (S := {z | (treeListGraph F).Reachable e.1 z})
          (fun x y hxy => ⟨fun h => h.trans (Adj.reachable hxy),
            fun h => h.trans (Adj.reachable hxy).symm⟩)
          he (Reachable.refl _) hr (fun a b hab ha hb => ?_)
        · obtain ⟨T', hT'm, hT'⟩ := hcut
          refine ⟨T', hT'm, ?_⟩
          rw [hcons, ← edgeSet_subset_edgeSet, edgeSet_sup, edgeSet_edge_of_ne hne,
            Set.union_singleton]
          exact hT'
        · by_cases hq : ∃ q ∈ e :: es, s(q.1, q.2) = s(a, b)
          · obtain ⟨q, hq, hqe⟩ := hq
            rw [← hqe]
            rcases List.mem_cons.mp hq with rfl | hq
            · exact le_rfl
            · exact hs.1 q hq
          · push Not at hq
            exact absurd ((ha : (treeListGraph F).Reachable e.1 a).trans (hc a b hab hq)) hb
      · intro x y hxy hq
        rw [hcons]
        by_cases hxe : s(e.1, e.2) = s(x, y)
        · refine tree_reachable_of_sym2 (Adj.reachable ?_) hxe
          rw [sup_adj, edge_adj]
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
        · refine (hc x y hxy fun q hq' => ?_).mono le_sup_left
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact hxe
          · exact hq q hq'

/-- For a connected weighted graph `G`, Kruskal's algorithm returns a minimum spanning tree.

In Lean: the graph is on `Fin n` with weights in `ℕ`, and the result is the graph
`treeListGraph (treeKruskal G w)` whose edges are the pairs that the algorithm returns. -/
@[book "thm:kruskal-correct"]
theorem tree_kruskal_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (w : Sym2 (Fin n) → ℕ) :
    TreeIsMinSpanningTree G w (treeListGraph (treeKruskal G w)) := by
  have hmem : ∀ q, q ∈ treeSortedEdges G w ↔ q.1 < q.2 ∧ G.Adj q.1 q.2 := by
    intro q
    simp only [treeSortedEdges, List.mem_mergeSort, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, h, rfl⟩
      exact h
    · intro h
      exact ⟨q.1, q.2, h, rfl⟩
  have hsort : (treeSortedEdges G w).Pairwise (fun a b => w s(a.1, a.2) ≤ w s(b.1, b.2)) := by
    refine (List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp ?_
    · simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    · intro a b h
      simpa using h
  have hL : ∀ q ∈ treeSortedEdges G w, G.Adj q.1 q.2 := fun q hq => ((hmem q).mp hq).2
  have hcov : ∀ x y, G.Adj x y → ∃ q ∈ treeSortedEdges G w, s(q.1, q.2) = s(x, y) := by
    intro x y hxy
    rcases lt_or_gt_of_ne (G.ne_of_adj hxy) with h | h
    · exact ⟨(x, y), (hmem _).mpr ⟨h, hxy⟩, rfl⟩
    · exact ⟨(y, x), (hmem _).mpr ⟨h, hxy.symm⟩, Sym2.eq_swap⟩
  obtain ⟨hle, ⟨T, hTm, hHT⟩, hc⟩ := tree_kruskalAux_spec G w _ [] hsort hL
    (by rw [treeListGraph_nil]; exact bot_le)
    (by
      obtain ⟨T, hT⟩ := tree_exists_minSpanningTree hG w
      exact ⟨T, hT, by rw [treeListGraph_nil]; exact bot_le⟩)
    (fun x y hxy hq => by
      obtain ⟨q, hq', he⟩ := hcov x y hxy
      exact absurd he (hq q hq'))
  rw [treeKruskal]
  have hreach :
      ∀ u v, (treeListGraph (treeKruskalAux (treeSortedEdges G w) [])).Reachable u v := by
    intro u v
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (hc _ _ h).trans ih
  rw [tree_eq_of_le_of_reachable hTm.1.2 hHT hreach]
  exact hTm

/-! ### Union-find -/

/-- A union-find structure on `Fin n`: the parent and the size of the block of each element. -/
structure TreeUF (n : ℕ) where
  /-- The parent of each element; a root is its own parent. -/
  parent : Fin n → Fin n
  /-- The number of elements in the tree below a root. -/
  size : Fin n → ℕ

/-- The structure in which each element is a block by itself. -/
def treeUFInit (n : ℕ) : TreeUF n := ⟨id, fun _ => 1⟩

/-- Follow the parents from `x` for at most `k` steps, and stop at a root. -/
def treeUFRoot {n : ℕ} (uf : TreeUF n) : ℕ → Fin n → Fin n
  | 0, x => x
  | k + 1, x => if uf.parent x = x then x else treeUFRoot uf k (uf.parent x)

/-- Path compression: set the parent of each element on the way from `x` up to `r`. -/
def treeUFCompress {n : ℕ} (r : Fin n) : ℕ → TreeUF n → Fin n → TreeUF n
  | 0, uf, _ => uf
  | k + 1, uf, x =>
    if uf.parent x = x then uf
    else treeUFCompress r k { uf with parent := Function.update uf.parent x r } (uf.parent x)

/-- `Find(x)`: the root of `x` and the structure after path compression. -/
def treeUFFind {n : ℕ} (uf : TreeUF n) (x : Fin n) : Fin n × TreeUF n :=
  (treeUFRoot uf n x, treeUFCompress (treeUFRoot uf n x) n uf x)

/-- Union-find with union by size and path compression.

1. each block is a rooted tree; each element `x` stores `parent(x)`, and the root has
   `parent(r) = r`
2. `Find(x)`: follow parents from `x` to the root `r`; then set `parent(y) = r` for each `y` on
   the way; return `r`
3. `Union(x, y)`: find the roots `r` and `s`; if `r ≠ s`, hang the root of the smaller tree below
   the other root

In Lean: the elements are `Fin n`, `Find` is `treeUFFind` and `Union` is this def. We do not
prove that the structure gives the blocks correctly. We prove only these invariants:
`treeUFRoot` returns an element on the parent path of `x`, and path compression keeps the sizes,
sets each changed parent to the root, and keeps a root a root. -/
@[book "alg:union-find"]
def treeUFUnion {n : ℕ} (uf : TreeUF n) (x y : Fin n) : TreeUF n :=
  let r := (treeUFFind uf x).1
  let uf1 := (treeUFFind uf x).2
  let s := (treeUFFind uf1 y).1
  let uf2 := (treeUFFind uf1 y).2
  if r = s then uf2
  else if uf2.size r < uf2.size s then
    ⟨Function.update uf2.parent r s, Function.update uf2.size s (uf2.size s + uf2.size r)⟩
  else ⟨Function.update uf2.parent s r, Function.update uf2.size r (uf2.size r + uf2.size s)⟩

example :
    let uf := treeUFUnion (treeUFUnion (treeUFUnion (treeUFInit 4) 0 1) 2 3) 1 3
    (treeUFFind uf 0).1 = (treeUFFind uf 2).1 ∧ uf.size (treeUFFind uf 0).1 = 4 := by
  decide

example :
    let uf := treeUFUnion (treeUFUnion (treeUFInit 4) 0 1) 2 3
    (treeUFFind uf 0).1 ≠ (treeUFFind uf 2).1 := by
  decide

theorem tree_uf_root_mem_path {n : ℕ} (uf : TreeUF n) :
    ∀ k x, ∃ j ≤ k, treeUFRoot uf k x = uf.parent^[j] x
  | 0, x => ⟨0, le_rfl, rfl⟩
  | k + 1, x => by
    by_cases hx : uf.parent x = x
    · exact ⟨0, Nat.zero_le _, by simp [treeUFRoot, hx]⟩
    · obtain ⟨j, hj, h⟩ := tree_uf_root_mem_path uf k (uf.parent x)
      refine ⟨j + 1, by omega, ?_⟩
      simp only [treeUFRoot, hx, ↓reduceIte, h, Function.iterate_succ_apply]

theorem tree_uf_compress_spec {n : ℕ} (r : Fin n) :
    ∀ k uf x, (treeUFCompress r k uf x).size = uf.size ∧
      ∀ y, (treeUFCompress r k uf x).parent y = uf.parent y ∨
        (treeUFCompress r k uf x).parent y = r
  | 0, uf, _ => ⟨rfl, fun _ => Or.inl rfl⟩
  | k + 1, uf, x => by
    by_cases hx : uf.parent x = x
    · simp [treeUFCompress, hx]
    · simp only [treeUFCompress, hx, ↓reduceIte]
      obtain ⟨h1, h2⟩ := tree_uf_compress_spec r k
        { uf with parent := Function.update uf.parent x r } (uf.parent x)
      refine ⟨h1, fun y => ?_⟩
      rcases h2 y with h | h
      · rw [h]
        by_cases hy : y = x
        · subst hy
          simp
        · simp [hy]
      · exact Or.inr h

/-- Path compression keeps a root a root. -/
theorem tree_uf_compress_root {n : ℕ} (r : Fin n) (k : ℕ) (uf : TreeUF n) (x : Fin n)
    (hr : uf.parent r = r) : (treeUFCompress r k uf x).parent r = r := by
  rcases (tree_uf_compress_spec r k uf x).2 r with h | h
  · rw [h, hr]
  · exact h

/-! ### Prim's algorithm -/

/-- The first element of a list with the smallest value of `f`. -/
def treeArgmin {α : Type*} (f : α → ℕ) : List α → Option α
  | [] => none
  | a :: l =>
    match treeArgmin f l with
    | none => some a
    | some b => if f a ≤ f b then some a else some b

theorem treeArgmin_eq_none {α : Type*} (f : α → ℕ) :
    ∀ l : List α, treeArgmin f l = none → l = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [treeArgmin] at h
    split at h
    · exact absurd h (Option.some_ne_none _)
    · split_ifs at h

theorem treeArgmin_spec {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (m : α), treeArgmin f l = some m → m ∈ l ∧ ∀ a ∈ l, f m ≤ f a
  | [], _, h => absurd h (by simp [treeArgmin])
  | a :: l, m, h => by
    simp only [treeArgmin] at h
    split at h
    · rename_i hn
      cases h
      have hl := treeArgmin_eq_none f l hn
      subst hl
      simp
    · rename_i b hb
      obtain ⟨hbl, hbm⟩ := treeArgmin_spec f l b hb
      split_ifs at h with hab
      · cases h
        refine ⟨List.mem_cons_self .., fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_rfl
        · exact hab.trans (hbm c hc)
      · cases h
        refine ⟨List.mem_cons_of_mem _ hbl, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact hbm c hc

/-- The edges `(u, v)` of `G` with `u ∈ S` and `v ∉ S`: the cut of `S`. -/
def treePrimCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : List (Fin n)) :
    List (Fin n × Fin n) :=
  S.flatMap fun u =>
    ((List.finRange n).filter fun v => decide (v ∉ S ∧ G.Adj u v)).map fun v => (u, v)

theorem tree_mem_primCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : List (Fin n)) (q : Fin n × Fin n) :
    q ∈ treePrimCut G S ↔ q.1 ∈ S ∧ q.2 ∉ S ∧ G.Adj q.1 q.2 := by
  simp only [treePrimCut, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨hu, hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, h1, q.2, h2, rfl⟩

/-- The loop of Prim's algorithm, with at most `k` more steps. -/
def treePrimAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → ℕ) :
    ℕ → List (Fin n) → List (Fin n × Fin n) → List (Fin n × Fin n)
  | 0, _, F => F
  | k + 1, S, F =>
    match treeArgmin (fun e => w s(e.1, e.2)) (treePrimCut G S) with
    | none => F
    | some e => treePrimAux G w k (e.2 :: S) (e :: F)

/-- Prim's algorithm.

1. set `S = {s}` and `F = ∅`
2. while `S ≠ V`:
3. let `e = uv` be an edge of the cut of `S` with the smallest weight, with `u ∈ S`
4. add `e` to `F` and `v` to `S`
5. return `F`

In Lean: the graph is on `Fin n` with weights in `ℕ`, `S` and `F` are lists, and the loop runs
at most `n` times; it stops early when the cut of `S` is empty. The theorem `tree_prim_correct`
proves that for a connected graph the result is a minimum spanning tree. -/
@[book "alg:prim"]
def treePrim {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → ℕ)
    (s : Fin n) : List (Fin n × Fin n) :=
  treePrimAux G w n [s] []

theorem tree_primAux_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (w : Sym2 (Fin n) → ℕ) (s : Fin n) :
    ∀ (k : ℕ) (S : List (Fin n)) (F : List (Fin n × Fin n)),
      S.Nodup → n ≤ S.length + k →
      treeListGraph F ≤ G →
      (∃ T, TreeIsMinSpanningTree G w T ∧ treeListGraph F ≤ T) →
      (∀ x y, (treeListGraph F).Adj x y → x ∈ S) → s ∈ S →
      (∀ v ∈ S, (treeListGraph F).Reachable s v) →
      treeListGraph (treePrimAux G w k S F) ≤ G ∧
        (∃ T, TreeIsMinSpanningTree G w T ∧ treeListGraph (treePrimAux G w k S F) ≤ T) ∧
        ∀ v, (treeListGraph (treePrimAux G w k S F)).Reachable s v
  | 0, S, F, hnd, hlen, hle, hT, _, _, hr => by
    refine ⟨hle, hT, fun v => hr v ?_⟩
    have hcard : S.toFinset.card = Fintype.card (Fin n) := by
      have := Finset.card_le_univ S.toFinset
      rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at this ⊢
      omega
    have hu : S.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    exact List.mem_toFinset.mp (hu ▸ Finset.mem_univ v)
  | k + 1, S, F, hnd, hlen, hle, hT, hS, hs, hr => by
    simp only [treePrimAux]
    split
    · rename_i hn
      have hc := treeArgmin_eq_none _ _ hn
      refine ⟨hle, hT, fun v => hr v ?_⟩
      by_contra hv
      obtain ⟨p⟩ := hG.preconnected s v
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {z | z ∈ S} hs hv
      have hm : (d.fst, d.snd) ∈ treePrimCut G S :=
        (tree_mem_primCut G S _).mpr ⟨hd1, hd2, d.adj⟩
      rw [hc] at hm
      simp at hm
    · rename_i e he
      obtain ⟨hem, hmin⟩ := treeArgmin_spec _ _ _ he
      obtain ⟨he1, he2, hadj⟩ := (tree_mem_primCut G S e).mp hem
      have hne : e.1 ≠ e.2 := G.ne_of_adj hadj
      have hcons := treeListGraph_cons e F hne
      have hadj' : (treeListGraph F ⊔ edge e.1 e.2).Adj e.1 e.2 := by
        rw [sup_adj, edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      refine tree_primAux_spec G hG w s k (e.2 :: S) (e :: F) (List.nodup_cons.mpr ⟨he2, hnd⟩)
        (by simp only [List.length_cons]; omega) ?_ ?_ ?_ (List.mem_cons_of_mem _ hs) ?_
      · rw [hcons]
        exact sup_le hle (tree_edge_le hadj)
      · obtain ⟨T, hTm, hFT⟩ := hT
        obtain ⟨T', hT'm, hT'⟩ := tree_cut_property w (F := (treeListGraph F).edgeSet)
          ⟨T, hTm, edgeSet_mono hFT⟩ (S := {z | z ∈ S})
          (fun x y hxy => ⟨fun _ => hS y x hxy.symm, fun _ => hS x y hxy⟩)
          hadj he1 he2
          (fun x y hxy hx hy => hmin (x, y) ((tree_mem_primCut G S _).mpr ⟨hx, hy, hxy⟩))
        refine ⟨T', hT'm, ?_⟩
        rw [hcons, ← edgeSet_subset_edgeSet, edgeSet_sup, edgeSet_edge_of_ne hne,
          Set.union_singleton]
        exact hT'
      · intro x y hxy
        rw [hcons, sup_adj, edge_adj] at hxy
        rcases hxy with hxy | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · exact List.mem_cons_of_mem _ (hS x y hxy)
        · exact List.mem_cons_of_mem _ he1
        · exact List.mem_cons_self ..
      · intro v hv
        rw [hcons]
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ((hr _ he1).mono le_sup_left).trans hadj'.reachable
        · exact (hr v hv).mono le_sup_left

/-- For a connected weighted graph `G`, Prim's algorithm returns a minimum spanning tree.

In Lean: the graph is on `Fin n` with weights in `ℕ`, and the result is the graph
`treeListGraph (treePrim G w s)`. -/
theorem tree_prim_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (w : Sym2 (Fin n) → ℕ) (s : Fin n) :
    TreeIsMinSpanningTree G w (treeListGraph (treePrim G w s)) := by
  obtain ⟨hle, ⟨T, hTm, hHT⟩, hr⟩ := tree_primAux_spec G hG w s n [s] []
    (List.nodup_singleton s) (by simp) (by rw [treeListGraph_nil]; exact bot_le)
    (by
      obtain ⟨T, hT⟩ := tree_exists_minSpanningTree hG w
      exact ⟨T, hT, by rw [treeListGraph_nil]; exact bot_le⟩)
    (fun x y h => by rw [treeListGraph_nil] at h; exact h.elim) (List.mem_singleton_self s)
    (fun v hv => by rw [List.mem_singleton.mp hv])
  rw [treePrim, tree_eq_of_le_of_reachable hTm.1.2 hHT fun u v => (hr u).symm.trans (hr v)]
  exact hTm

example : treePrim (treeListGraph [(0, 1), (1, 2), (0, 2), (2, 3)] : SimpleGraph (Fin 4))
    (fun e => if e = s(0, 2) then 5 else 1) 0 = [(2, 3), (1, 2), (0, 1)] := by
  decide

/-! ### Prüfer codes -/

/-- The loop of the Prüfer code: `R` is the list of the vertices that are left. -/
def treePrueferAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → List (Fin n) → List (Fin n)
  | 0, _ => []
  | k + 1, R =>
    match R.find? (fun v => decide ((R.filter fun u => decide (G.Adj v u)).length = 1)) with
    | none => []
    | some l =>
      match R.find? (fun u => decide (G.Adj l u)) with
      | none => []
      | some c => c :: treePrueferAux G k (R.erase l)

/-- The Prüfer code of a tree `T` with a vertex set of `n ≥ 2` numbers is the list
`(c_1, ..., c_{n-2})` made as follows. For `i = 1, ..., n - 2`: let `ℓ` be the smallest leaf of
the tree that is left, write its neighbour as `c_i`, and remove `ℓ`.

In Lean: the vertex set is `Fin n`, and the def is a runnable function of a graph on `Fin n`. -/
@[book "def:pruefer-code"]
def treePrueferCode {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n) :=
  treePrueferAux G (n - 2) (List.finRange n)

example : treePrueferCode (treeListGraph [(0, 3), (1, 3), (2, 4), (3, 4)] : SimpleGraph (Fin 5))
    = [3, 3, 4] := by
  decide

/-- The loop of the decoding: the code that is left, and the list `R` of the vertices left. -/
def treePrueferDecodeAux {n : ℕ} : List (Fin n) → List (Fin n) → List (Fin n × Fin n)
  | [], R =>
    match R with
    | [a, b] => [(a, b)]
    | _ => []
  | c :: cs, R =>
    match R.find? (fun v => decide (v ∉ c :: cs)) with
    | none => []
    | some l => (l, c) :: treePrueferDecodeAux cs (R.erase l)

/-- From a code to a tree.

1. let `V` be the set of `n` numbers and `(c_1, ..., c_{n-2})` the code
2. for `i = 1, ..., n - 2`:
3. let `ℓ` be the smallest element of `V` that does not occur in `(c_i, ..., c_{n-2})`
4. add the edge `ℓ c_i`, and remove `ℓ` from `V`
5. add the edge between the two elements left in `V`

In Lean: `V` is `Fin n`, and the def returns the list of edges. We do not prove that the result is
a tree, or that it inverts `treePrueferCode`. We prove only that a code of length `n - 2` gives
`n - 1` edges (`tree_pruefer_decode_length`). -/
@[book "alg:pruefer"]
def treePrueferDecode (n : ℕ) (code : List (Fin n)) : List (Fin n × Fin n) :=
  treePrueferDecodeAux code (List.finRange n)

example : treePrueferDecode 5 [3, 3, 4] = [(0, 3), (1, 3), (2, 4), (3, 4)] := by
  decide

theorem tree_pruefer_decodeAux_length {n : ℕ} :
    ∀ (cs R : List (Fin n)), R.Nodup → R.length = cs.length + 2 →
      (treePrueferDecodeAux cs R).length = cs.length + 1
  | [], R, _, hR => by
    match R, hR with
    | [a, b], _ => rfl
  | c :: cs, R, hnd, hR => by
    simp only [treePrueferDecodeAux]
    split
    · rename_i hn
      rw [List.find?_eq_none] at hn
      exfalso
      have hsub : R.toFinset ⊆ (c :: cs).toFinset := by
        intro v hv
        have := hn v (List.mem_toFinset.mp hv)
        simp only [decide_eq_true_eq, not_not] at this
        exact List.mem_toFinset.mpr this
      have h1 := Finset.card_le_card hsub
      have h2 := List.toFinset_card_le (c :: cs)
      rw [List.toFinset_card_of_nodup hnd] at h1
      simp only [List.length_cons] at hR h2
      omega
    · rename_i l hl
      have hlR : l ∈ R := List.mem_of_find?_eq_some hl
      simp only [List.length_cons]
      rw [tree_pruefer_decodeAux_length cs (R.erase l) (hnd.erase l)
        (by rw [List.length_erase_of_mem hlR, hR]; simp)]

/-- A code of length `n - 2` gives a list of `n - 1` edges. -/
theorem tree_pruefer_decode_length {n : ℕ} (hn : 2 ≤ n) (code : List (Fin n))
    (hc : code.length = n - 2) : (treePrueferDecode n code).length = n - 1 := by
  rw [treePrueferDecode, tree_pruefer_decodeAux_length code _ (List.nodup_finRange n)
    (by rw [List.length_finRange]; omega)]
  omega

end Math3.D1
