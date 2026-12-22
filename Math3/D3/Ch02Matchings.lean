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

These statements are not stated here: `cor:gmat-petersen-again`, the Tutte-Berge formula
`thm:gmat-tutte-berge`, `cor:gmat-barrier-maximum`, Lovász's ear theorem
`thm:gmat-factor-critical-ears`, `lem:gmat-gallai`, the Gallai-Edmonds theorem
`thm:gmat-gallai-edmonds`, `lem:gmat-stability`, the shrinking lemma `thm:gmat-shrinking`,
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

/-! ### The deficiency bound -/

/-- Each odd component `K` of `G - u` has a vertex that is free in the matching `M`, or that
`M` matches to a vertex of `u`. -/
theorem exists_free_or_matched_outside_book [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    {u : Set V} (hM : M.IsMatching)
    (c : ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents) :
    ∃ v : ((⊤ : G.Subgraph).deleteVerts u).verts, v ∈ c.val.supp ∧
      (v.1 ∉ M.verts ∨ ∃ w ∈ u, M.Adj v w) := by
  by_contra! h
  have hMmatch : (M.induce c.val.supp).IsMatching := by
    intro v hv
    obtain ⟨⟨v', hv'⟩, ⟨hv, rfl⟩⟩ := hv
    obtain ⟨w, hw⟩ := hM (h ⟨v', hv'⟩ hv).1
    use w
    have hwnu : w ∉ u := fun hw' ↦ (h ⟨v', hv'⟩ hv).2 w hw' hw.1
    refine ⟨⟨⟨⟨v', hv'⟩, hv, rfl⟩, ?_, hw.1⟩, fun _ hy ↦ hw.2 _ hy.2.2⟩
    apply ConnectedComponent.mem_coe_supp_of_adj ⟨⟨v', hv'⟩, ⟨hv, rfl⟩⟩ ⟨by trivial, hwnu⟩
    simp only [Subgraph.induce_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ, true_and,
      Subgraph.induce_adj, hwnu, not_false_eq_true, and_self, Subgraph.top_adj, M.adj_sub hw.1,
      and_true] at hv' ⊢
    trivial
  apply Nat.not_even_iff_odd.2 c.prop
  have : Fintype ↑(Subgraph.induce M (Subtype.val '' c.val.supp)).verts := Fintype.ofFinite _
  classical
  have := Fintype.ofFinite c.val.supp
  simpa [Finset.card_image_of_injective] using hMmatch.even_card

/-- A matching `M` leaves at least `odd(G - S) - |S|` vertices free. -/
theorem oddCompBook_le_book [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (S : Set V) : oddCompBook G S ≤ S.ncard + (M.vertsᶜ).ncard := by
  classical
  choose f hf hfM using exists_free_or_matched_outside_book hM (u := S)
  let g : ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents → V := fun c =>
    if h : ∃ w ∈ S, M.Adj (f c) w then h.choose else (f c).1
  have hgS : ∀ c, (∃ w ∈ S, M.Adj (f c) w) → g c ∈ S ∧ M.Adj (f c) (g c) := by
    intro c h
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec
  have hgF : ∀ c, ¬ (∃ w ∈ S, M.Adj (f c) w) → g c = (f c).1 ∧ (f c).1 ∉ M.verts := by
    intro c h
    exact ⟨by simp only [g, h, ↓reduceDIte], (hfM c).resolve_right h⟩
  have hfS : ∀ c, (f c).1 ∉ S := fun c => (f c).2.2
  have hg : ∀ c, g c ∈ S ∪ M.vertsᶜ := by
    intro c
    by_cases h : ∃ w ∈ S, M.Adj (f c) w
    · exact Or.inl (hgS c h).1
    · rw [(hgF c h).1]
      exact Or.inr (hgF c h).2
  have hsame : ∀ c d, (f c).1 = (f d).1 → c = d := fun c d hcd =>
    Subtype.val_injective <| ConnectedComponent.eq_of_common_vertex (hf c)
      (Subtype.val_injective hcd ▸ hf d)
  have hinj : Function.Injective g := by
    intro c d hcd
    by_cases hc : ∃ w ∈ S, M.Adj (f c) w <;> by_cases hd : ∃ w ∈ S, M.Adj (f d) w
    · exact hsame c d (hM.eq_of_adj_right (hgS c hc).2 (hcd ▸ (hgS d hd).2))
    · exact absurd ((hgF d hd).1 ▸ hcd ▸ (hgS c hc).1) (hfS d)
    · exact absurd ((hgF c hc).1 ▸ hcd.symm ▸ (hgS d hd).1) (hfS c)
    · exact hsame c d ((hgF c hc).1.symm.trans (hcd.trans (hgF d hd).1))
  have h1 := Nat.card_le_card_of_injective (fun c => (⟨g c, hg c⟩ : ↥(S ∪ M.vertsᶜ)))
    (fun c d hcd => hinj (congrArg Subtype.val hcd))
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1
  exact h1.trans (Set.ncard_union_le _ _)

/-- A matching `M` has `2 |M|` vertices. -/
theorem two_mul_ncard_edgeSet_book [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : 2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  cases nonempty_fintype V
  have h := hM
  rw [Subgraph.isMatching_iff_forall_degree] at h
  rw [← Subgraph.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← coe_edgeFinset, Set.ncard_coe_finset, ← M.coe.sum_degrees_eq_twice_card_edges]
  have hd : ∀ x : M.verts, M.coe.degree x = 1 := fun x => by
    rw [Subgraph.coe_degree]
    convert h x.1 x.2
  refine (Finset.sum_congr rfl (g := fun _ => 1) fun x _ => by convert hd x).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_coe_set_eq]
  exact (Fintype.card_congr' rfl).trans Nat.card_eq_fintype_card.symm

/-- **Proposition (The deficiency bound).** Let `G` have `n` vertices, and let `S` be a set of
vertices.

1. `odd(G - S) - |S| ≡ n (mod 2)`.
2. Every matching of `G` leaves at least `odd(G - S) - |S|` vertices free. So
   `ν(G) ≤ (n - def(G)) / 2`.

In Lean: the free vertices of a matching `M` are the set `M.vertsᶜ`, and the bound on `ν(G)` is
stated for every matching `M`, as `2 |M| ≤ n - def(G)`. -/
@[book "prop:gmat-deficiency-parity"]
theorem deficiency_bound_book [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (oddCompBook G S : ℤ) - #S ≡ Fintype.card V [ZMOD 2] ∧
      ∀ M : G.Subgraph, M.IsMatching →
        (oddCompBook G S : ℤ) - #S ≤ (M.vertsᶜ).ncard ∧
          2 * (M.edgeSet.ncard : ℤ) ≤ Fintype.card V - deficiencyBook G := by
  classical
  refine ⟨?_, fun M hM => ⟨?_, ?_⟩⟩
  · have hodd := odd_ncard_oddComponents ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    have hcard : Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts =
        Fintype.card V - #S := by
      rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top,
        Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
        Set.ncard_coe_finset]
    rw [hcard] at hodd
    have hS : #S ≤ Fintype.card V := card_le_univ S
    rw [Int.modEq_iff_dvd]
    rcases Nat.even_or_odd (oddCompBook G S) with ho | ho
    · have hm : Even (Fintype.card V - #S) := Nat.not_odd_iff_even.1 fun h =>
        Nat.not_odd_iff_even.2 ho (hodd.2 h)
      obtain ⟨a, ha⟩ := ho
      obtain ⟨b, hb⟩ := hm
      exact ⟨(b : ℤ) + #S - a, by omega⟩
    · obtain ⟨a, ha⟩ := ho
      obtain ⟨b, hb⟩ := hodd.1 ⟨a, ha⟩
      exact ⟨(b : ℤ) + #S - a, by omega⟩
  · have := oddCompBook_le_book hM (S : Set V)
    rw [Set.ncard_coe_finset] at this
    omega
  · obtain ⟨T, -, hT⟩ := exists_mem_eq_sup' (univ_nonempty (α := Finset V))
      (fun T => (oddCompBook G T : ℤ) - #T)
    have h1 := oddCompBook_le_book hM (T : Set V)
    rw [Set.ncard_coe_finset] at h1
    have h2 := two_mul_ncard_edgeSet_book hM
    have h3 := Set.ncard_add_ncard_compl M.verts
    rw [Nat.card_eq_fintype_card] at h3
    rw [deficiencyBook, hT]
    omega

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

/-! ### Alternating forests -/

/-- Let `M` be a matching of `G`. An alternating forest for `M` is a forest `F` in `G` with these
properties. Each tree of `F` contains exactly one free vertex, its root. A vertex at even distance
from its root is even, and one at odd distance is odd. Each odd vertex has exactly two neighbours
in `F`: its parent, and its partner in `M` as its only child. A tree of `F` is an alternating
tree.

In Lean: `M` may be any subgraph of `G`, `F` is a subgraph with no cycle, and the trees of `F`
are its connected components. An odd vertex `v` with root `r` has a neighbour `w` in `F` with
`M.Adj v w` one step further from `r`, its child, and every other neighbour of `v` in `F` is one
step nearer to `r`. Since `F` is a forest, `v` has exactly one such neighbour, its parent. The
even and odd vertices and the alternating trees are not given separate definitions. -/
@[book "def:gmat-alternating-tree"]
structure IsAlternatingForestBook {G : SimpleGraph V} (M F : G.Subgraph) : Prop where
  isAcyclic : ∀ ⦃v : F.verts⦄ (c : F.coe.Walk v v), ¬ c.IsCycle
  existsUnique_root : ∀ c : F.coe.ConnectedComponent,
    ∃! r : F.verts, r ∈ c.supp ∧ r.1 ∉ M.verts
  odd_vertex : ∀ r v : F.verts, F.coe.Reachable r v → r.1 ∉ M.verts → Odd (F.coe.dist r v) →
    ∃ w : F.verts, M.Adj v w ∧ F.coe.Adj v w ∧ F.coe.dist r w = F.coe.dist r v + 1 ∧
      ∀ u : F.verts, F.coe.Adj v u → u = w ∨ F.coe.dist r u + 1 = F.coe.dist r v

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
