/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.InformationTheory.Hamming
import Math3.D1.Ch01Counting

/-!
# D1 Chapter 9: Graphs

This module states and proves the results of Chapter 9 of the volume D1.

* A simple graph as a set of 2-element subsets, and its match with Mathlib's `SimpleGraph`.
  Adjacency, the neighbourhood, the degree and regular graphs, each with its Mathlib form.
* The handshake lemma, the even number of odd degrees and the average degree, from Mathlib's
  `SimpleGraph.sum_degrees_eq_twice_card_edges`.
* The theorem of Havel and Hakimi on lists of integers, with the edge swap of its proof, and the
  test of Havel and Hakimi as a program that runs.
* The complete graphs, paths, cycles, bipartite and complete bipartite graphs, the hypercubes and
  the Petersen graph, with the degree sums on the two sides of a bipartite graph.
* Subgraphs, induced subgraphs and the complement, from Mathlib's `SimpleGraph.Subgraph` and `ᶜ`.
* Isomorphism and invariants, from Mathlib's `≃g`, and the count `2 ^ (n choose 2)` of the
  graphs on `n` labelled vertices.
* Adjacency lists, the adjacency table `SimpleGraph.adjMatrix`, and the reading of a graph from a
  text as a program that runs, with the proof that it gives a simple graph.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

namespace Math3.D1

open Finset SimpleGraph Function

variable {V W X : Type*}

/-! ### Simple graphs -/

/-- A simple graph `G = (V, E)` is a finite set `V` and a set `E` of 2-element subsets of `V`.
The elements of `V` are the vertices of `G`, and the elements of `E` are the edges of `G`.

In Lean: the vertices are the elements of a type `V`, finite where a result counts them, and the
edges are a set of `Finset V` with two elements each. `gphGraphEquiv` matches these graphs with
Mathlib's `SimpleGraph V`, which the rest of the module uses. -/
@[book "def:simple-graph"]
structure GphGraph (V : Type*) where
  /-- The edges, 2-element subsets of the vertex set. -/
  edges : Set (Finset V)
  /-- Each edge has two elements. -/
  card_eq_two : ∀ e ∈ edges, e.card = 2

/-- The Mathlib graph of a graph `(V, E)`: `u` and `v` are adjacent when `{u, v} ∈ E`. -/
def GphGraph.toSimpleGraph [DecidableEq V] (G : GphGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ {u, v} ∈ G.edges
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- The graph `(V, E)` of a Mathlib graph: the edges are the sets `{u, v}` with `u` adjacent
to `v`. -/
def gphGraphOfSimple [DecidableEq V] (G : SimpleGraph V) : GphGraph V where
  edges := {e | ∃ u v, G.Adj u v ∧ e = {u, v}}
  card_eq_two := by
    rintro e ⟨u, v, h, rfl⟩
    exact Finset.card_pair h.ne

/-- The graphs `(V, E)` of the book are the Mathlib graphs on `V`. -/
def gphGraphEquiv [DecidableEq V] : GphGraph V ≃ SimpleGraph V where
  toFun := GphGraph.toSimpleGraph
  invFun := gphGraphOfSimple
  left_inv G := by
    obtain ⟨E, hE⟩ := G
    simp only [gphGraphOfSimple, GphGraph.toSimpleGraph, GphGraph.mk.injEq]
    ext e
    constructor
    · rintro ⟨u, v, ⟨-, h⟩, rfl⟩
      exact h
    · intro he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (hE e he)
      exact ⟨u, v, ⟨huv, he⟩, rfl⟩
  right_inv G := by
    ext u v
    simp only [gphGraphOfSimple, GphGraph.toSimpleGraph, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huv, a, b, hab, h⟩
      have hu : u ∈ ({a, b} : Finset V) := by rw [← h]; simp
      have hv : v ∈ ({a, b} : Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hab
      · exact hab.symm
      · exact absurd rfl huv
    · intro h
      exact ⟨h.ne, u, v, h, rfl⟩

/-- Let `G = (V, E)` be a graph. Two vertices `u` and `v` are adjacent when `uv ∈ E`.

In Lean: the edge `uv` of a Mathlib graph is `s(u, v)`, an element of `G.edgeSet`;
`gphAdjacent_iff` says that this is Mathlib's `G.Adj u v`. -/
@[book "def:graph-adjacent"]
def GphAdjacent (G : SimpleGraph V) (u v : V) : Prop :=
  s(u, v) ∈ G.edgeSet

/-- The neighbourhood of `v` is the set `N(v) = {u ∈ V : uv ∈ E}` of its neighbours.

In Lean: this is Mathlib's `G.neighborSet v`, see `gphNbhd_eq`. -/
@[book "def:graph-adjacent"]
def gphNbhd (G : SimpleGraph V) (v : V) : Set V :=
  {u | s(u, v) ∈ G.edgeSet}

theorem gphAdjacent_iff (G : SimpleGraph V) (u v : V) : GphAdjacent G u v ↔ G.Adj u v :=
  G.mem_edgeSet

theorem gphNbhd_eq (G : SimpleGraph V) (v : V) : gphNbhd G v = G.neighborSet v := by
  ext u
  simp [gphNbhd, G.adj_comm]

/-- The adjacency of the book's graph `(V, E)` is the adjacency of its Mathlib graph. -/
theorem gphGraphEquiv_adj [DecidableEq V] (G : GphGraph V) (u v : V) :
    (gphGraphEquiv G).Adj u v ↔ {u, v} ∈ G.edges := by
  refine ⟨fun h => h.2, fun h => ⟨fun huv => ?_, h⟩⟩
  subst huv
  have := G.card_eq_two _ h
  simp at this

/-- The degree of a vertex `v` in a graph `G` is the number of its neighbours,
`deg(v) = |N(v)|`. It is also the number of edges that contain `v`.

In Lean: `Nat.card` counts the neighbourhood, so that no finiteness is needed in the definition.
It is Mathlib's `G.degree v` (`gphDegree_eq_degree`) and the number of edges at `v`
(`gphDegree_eq_card_incidenceFinset`). -/
@[book "def:degree"]
noncomputable def gphDegree (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (gphNbhd G v)

theorem gphDegree_eq_degree (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    gphDegree G v = G.degree v := by
  rw [gphDegree, gphNbhd_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

theorem gphDegree_eq_card_incidenceFinset (G : SimpleGraph V) (v : V) [Fintype V]
    [DecidableRel G.Adj] :
    gphDegree G v = #(G.incidenceFinset v) := by
  rw [gphDegree_eq_degree, card_incidenceFinset_eq_degree]

/-- The degree as a sum of ones over the neighbours. -/
theorem gphDegree_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    gphDegree G v = ∑ w, if G.Adj v w then 1 else 0 := by
  rw [gphDegree_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    card_filter]

/-- Two graphs with the same neighbours at `x` have the same degree at `x`. -/
theorem gphDegree_congr {G G' : SimpleGraph V} {x : V} (h : ∀ y, G'.Adj x y ↔ G.Adj x y) :
    gphDegree G' x = gphDegree G x := by
  rw [gphDegree, gphDegree, gphNbhd_eq, gphNbhd_eq,
    show G'.neighborSet x = G.neighborSet x from Set.ext h]

/-- A graph is regular of degree `k`, or `k`-regular, when each of its vertices has degree `k`.

In Lean: this is Mathlib's `G.IsRegularOfDegree k`, see `gphRegular_iff`. -/
@[book "def:graph-regular"]
def GphRegular (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v, gphDegree G v = k

theorem gphRegular_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    GphRegular G k ↔ G.IsRegularOfDegree k := by
  simp only [GphRegular, gphDegree_eq_degree]
  rfl

/-! ### The handshake lemma -/

/-- In every graph `G = (V, E)`, `∑_{v ∈ V} deg(v) = 2 |E|`.

In Lean: this is Mathlib's `SimpleGraph.sum_degrees_eq_twice_card_edges`, which Chapter 1 met
as `cnt_handshake_simpleGraph`. -/
@[book "thm:handshake"]
theorem gph_handshake [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, G.degree v = 2 * #G.edgeFinset :=
  cnt_handshake_simpleGraph G

/-- In every graph the number of vertices of odd degree is even. -/
@[book "thm:odd-degree-even"]
theorem gph_even_card_odd_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even #(univ.filter fun v => Odd (G.degree v)) :=
  G.even_card_odd_degree_vertices

/-- A graph with `n ≥ 1` vertices and `m` edges has the average degree `2m/n`, and
`δ(G) ≤ 2m/n ≤ Δ(G)`.

In Lean: `δ(G)` and `Δ(G)` are Mathlib's `G.minDegree` and `G.maxDegree`, and the average is
taken in `ℚ`. -/
@[book "cor:graph-average-degree"]
theorem gph_average_degree [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v, (G.degree v : ℚ)) / Fintype.card V = 2 * #G.edgeFinset / Fintype.card V ∧
      (G.minDegree : ℚ) ≤ 2 * #G.edgeFinset / Fintype.card V ∧
      2 * #G.edgeFinset / Fintype.card V ≤ (G.maxDegree : ℚ) := by
  have h := G.sum_degrees_eq_twice_card_edges
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 : Fintype.card V * G.minDegree ≤ 2 * #G.edgeFinset := by
    rw [← h]
    simpa using Finset.card_nsmul_le_sum univ (fun v => G.degree v) G.minDegree
      (fun v _ => G.minDegree_le_degree v)
  have h2 : 2 * #G.edgeFinset ≤ Fintype.card V * G.maxDegree := by
    rw [← h]
    simpa using Finset.sum_le_card_nsmul univ (fun v => G.degree v) G.maxDegree
      (fun v _ => G.degree_le_maxDegree v)
  refine ⟨by rw [← Nat.cast_sum, h]; push_cast; rfl, ?_, ?_⟩
  · rw [le_div_iff₀ hn]
    have : ((Fintype.card V * G.minDegree : ℕ) : ℚ) ≤ ((2 * #G.edgeFinset : ℕ) : ℚ) := by
      exact_mod_cast h1
    push_cast at this
    linarith
  · rw [div_le_iff₀ hn]
    have : ((2 * #G.edgeFinset : ℕ) : ℚ) ≤ ((Fintype.card V * G.maxDegree : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at this
    linarith

/-! ### The theorem of Havel and Hakimi -/

/-- A list `(d_1, ..., d_n)` of integers is graphic when it is the degree sequence of some graph:
there is a graph on the vertices `0, ..., n - 1` in which vertex `i` has the degree `d_{i+1}`.

In Lean: the list need not be in decreasing order; a list in decreasing order is graphic in the
sense of the book exactly when it is graphic here. -/
def GphGraphic (d : List ℤ) : Prop :=
  ∃ G : SimpleGraph (Fin d.length), ∀ i : Fin d.length, (gphDegree G i : ℤ) = d[(i : ℕ)]

/-- `GphGraphic` with the number of vertices given apart from the list. -/
theorem gphGraphic_iff_of_length {d : List ℤ} {n : ℕ} (hn : d.length = n) :
    GphGraphic d ↔ ∃ G : SimpleGraph (Fin n), ∀ i : Fin n,
      (gphDegree G i : ℤ) = d[(i : ℕ)]'(hn ▸ i.2) := by
  subst hn
  rfl

/-- The list `d'` of the theorem of Havel and Hakimi: from `(d_2, ..., d_n)`, subtract 1 from
each of the first `d_1` entries. -/
def gphHHStep (k : ℤ) (t : List ℤ) : List ℤ :=
  (t.take k.toNat).map (· - 1) ++ t.drop k.toNat

theorem gphHHStep_length (k : ℤ) (t : List ℤ) : (gphHHStep k t).length = t.length := by
  simp only [gphHHStep, List.length_append, List.length_map, List.length_take,
    List.length_drop]
  omega

theorem gphHHStep_getElem (k : ℤ) (t : List ℤ) (j : ℕ) (hj : j < t.length) :
    (gphHHStep k t)[j]'(by rw [gphHHStep_length]; exact hj) =
      t[j] - if j < k.toNat then 1 else 0 := by
  unfold gphHHStep
  by_cases h : j < k.toNat
  · rw [List.getElem_append_left (by simp; omega)]
    simp [h]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_drop, List.length_map, List.length_take, h, ↓reduceIte, sub_zero]
    congr 1
    omega

/-- The sum of ones over the `j < k` in `Fin m` is `k`, when `k ≤ m`. -/
theorem gph_sum_fin_lt {m k : ℕ} (hk : k ≤ m) [DecidablePred fun j : Fin m => (j : ℕ) < k] :
    (∑ j : Fin m, if (j : ℕ) < k then 1 else 0) = k := by
  rw [← card_filter]
  have : (univ.filter fun j : Fin m => (j : ℕ) < k) =
      (range k).attachFin (fun j hj => by simp at hj; omega) := by
    ext j
    simp
  rw [this, card_attachFin, card_range]

/-- Toggle in `G` the pairs `x y` with `C x y`, for a symmetric relation `C`. -/
def gphToggle (G : SimpleGraph V) (C : V → V → Prop) (hC : ∀ x y, C x y ↔ C y x) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ ¬ C x y)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [G.adj_comm, hC y x]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem gphToggle_adj_two (G : SimpleGraph V) (C : V → V → Prop) (hC : ∀ x y, C x y ↔ C y x)
    {x p q : V} (hCx : ∀ y, C x y ↔ y = p ∨ y = q) (hxq : x ≠ q) (hp : G.Adj x p)
    (hq : ¬ G.Adj x q) (y : V) :
    (gphToggle G C hC).Adj x y ↔ y = q ∨ (y ≠ p ∧ G.Adj x y) := by
  change x ≠ y ∧ (G.Adj x y ↔ ¬ C x y) ↔ _
  rw [hCx]
  constructor
  · rintro ⟨-, h⟩
    by_cases hyq : y = q
    · exact Or.inl hyq
    · by_cases hyp : y = p
      · rw [hyp] at h
        exact absurd (Or.inl rfl) (h.1 hp)
      · exact Or.inr ⟨hyp, h.2 (by rintro (h' | h') <;> contradiction)⟩
  · rintro (rfl | ⟨hyp, hG⟩)
    · exact ⟨hxq, iff_of_false hq (by simp)⟩
    · refine ⟨G.ne_of_adj hG, iff_of_true hG ?_⟩
      rintro (h | h)
      · exact hyp h
      · exact hq (h ▸ hG)

/-- Toggling the two pairs `x p ∈ E` and `x q ∉ E` at `x` keeps the degree of `x`. -/
theorem gphToggle_degree_two [Finite V] (G : SimpleGraph V) (C : V → V → Prop)
    (hC : ∀ x y, C x y ↔ C y x) {x p q : V} (hCx : ∀ y, C x y ↔ y = p ∨ y = q) (hxq : x ≠ q)
    (hp : G.Adj x p) (hq : ¬ G.Adj x q) :
    gphDegree (gphToggle G C hC) x = gphDegree G x := by
  classical
  have := Fintype.ofFinite V
  rw [gphDegree_eq_degree, gphDegree_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hN : (gphToggle G C hC).neighborFinset x = insert q ((G.neighborFinset x).erase p) := by
    ext y
    rw [mem_neighborFinset, gphToggle_adj_two G C hC hCx hxq hp hq, mem_insert, mem_erase,
      mem_neighborFinset]
  have hpN : p ∈ G.neighborFinset x := by simpa using hp
  rw [hN, card_insert_of_notMem (by simp [hq]), card_erase_of_mem hpN]
  have : 0 < #(G.neighborFinset x) := card_pos.2 ⟨p, hpN⟩
  omega

/-- The pairs of the 4-cycle `p q r s`. -/
def GphCyc (p q r s : V) (x y : V) : Prop :=
  s(x, y) = s(p, q) ∨ s(x, y) = s(q, r) ∨ s(x, y) = s(r, s) ∨ s(x, y) = s(s, p)

theorem gphCyc_symm (p q r s : V) (x y : V) : GphCyc p q r s x y ↔ GphCyc p q r s y x := by
  unfold GphCyc
  rw [Sym2.eq_swap (a := x)]

theorem gphCyc_rot {p q r s x y : V} : GphCyc p q r s x y ↔ GphCyc q r s p x y := by
  unfold GphCyc
  tauto

theorem gphCyc_first {p q r s y : V} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) :
    GphCyc p q r s p y ↔ y = q ∨ y = s := by
  simp only [GphCyc, Sym2.eq_iff, true_and, hpq, hpr, hps, false_and, or_false, false_or]

theorem gphCyc_off {p q r s x y : V} (hp : x ≠ p) (hq : x ≠ q) (hr : x ≠ r) (hs : x ≠ s) :
    ¬ GphCyc p q r s x y := by
  simp [GphCyc, hp, hq, hr, hs]

/-- The edge swap of the proof of Havel and Hakimi. Let `v` be a vertex and `S` a set of
`deg(v)` vertices other than `v`, such that each vertex of `S` has a degree at least as large as
each vertex outside `S ∪ {v}`. Then some graph with the same degrees has `N(v) = S`. -/
theorem gph_exists_nbhd_eq [Finite V] (G : SimpleGraph V) (v : V)
    (S : Finset V) (hvS : v ∉ S) (hcard : #S = gphDegree G v)
    (hdeg : ∀ a ∈ S, ∀ b ∉ S, b ≠ v → gphDegree G b ≤ gphDegree G a) :
    ∃ G' : SimpleGraph V, (∀ x, gphDegree G' x = gphDegree G x) ∧ ∀ y, G'.Adj v y ↔ y ∈ S := by
  classical
  suffices h : ∀ N (G : SimpleGraph V), #(S.filter fun y => ¬ G.Adj v y) = N →
      #S = gphDegree G v → (∀ a ∈ S, ∀ b ∉ S, b ≠ v → gphDegree G b ≤ gphDegree G a) →
      ∃ G' : SimpleGraph V, (∀ x, gphDegree G' x = gphDegree G x) ∧
        ∀ y, G'.Adj v y ↔ y ∈ S from
    h _ G rfl hcard hdeg
  have := Fintype.ofFinite V
  intro N
  induction N with
  | zero =>
    intro G hN hcard _
    refine ⟨G, fun _ => rfl, ?_⟩
    have hsub : S ⊆ G.neighborFinset v := by
      intro y hy
      rw [mem_neighborFinset]
      by_contra h
      have : y ∈ S.filter fun y => ¬ G.Adj v y := mem_filter.2 ⟨hy, h⟩
      rw [card_eq_zero] at hN
      rw [hN] at this
      simp at this
    have heq : S = G.neighborFinset v := eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, ← gphDegree_eq_degree, hcard])
    intro y
    rw [heq, mem_neighborFinset]
  | succ N ih =>
    intro G hN hcard hdeg
    obtain ⟨a, ha⟩ : (S.filter fun y => ¬ G.Adj v y).Nonempty := card_pos.1 (by omega)
    rw [mem_filter] at ha
    obtain ⟨haS, hva⟩ := ha
    obtain ⟨b, hvb, hbS⟩ : ∃ b, G.Adj v b ∧ b ∉ S := by
      by_contra hne
      push Not at hne
      have hsub : G.neighborFinset v ⊆ S := fun y hy => hne y (by simpa using hy)
      have heq := eq_of_subset_of_card_le hsub
        (by rw [card_neighborFinset_eq_degree, ← gphDegree_eq_degree, hcard])
      rw [← heq] at haS
      exact hva (by simpa using haS)
    have hbv : b ≠ v := (G.ne_of_adj hvb).symm
    have hab : a ≠ b := fun h => hbS (h ▸ haS)
    have hav : a ≠ v := fun h => hvS (h ▸ haS)
    have hdab := hdeg a haS b hbS hbv
    obtain ⟨w, haw, hwb, hbw, hwv⟩ : ∃ w, G.Adj a w ∧ w ≠ b ∧ ¬ G.Adj b w ∧ w ≠ v := by
      by_contra hne
      push Not at hne
      have hsub : (G.neighborFinset a).erase b ⊆ ((G.neighborFinset b).erase a).erase v := by
        intro w hw
        simp only [mem_erase, mem_neighborFinset] at hw ⊢
        obtain ⟨hwb, haw⟩ := hw
        have hwv : w ≠ v := fun h => hva (h ▸ haw.symm)
        have hbw : G.Adj b w := by
          by_contra h
          exact hwv (hne w haw hwb h)
        exact ⟨hwv, (G.ne_of_adj haw).symm, hbw⟩
      have h1 := card_le_card hsub
      have hvB : v ∈ (G.neighborFinset b).erase a := by simp [hav.symm, G.adj_symm hvb]
      have hpos := card_pos.2 ⟨v, hvB⟩
      rw [card_erase_of_mem hvB] at h1
      rw [card_erase_eq_ite] at h1 hpos
      rw [card_erase_eq_ite] at h1
      simp only [mem_neighborFinset, card_neighborFinset_eq_degree] at h1 hpos
      rw [gphDegree_eq_degree, gphDegree_eq_degree] at hdab
      have hcomm : G.Adj a b ↔ G.Adj b a := G.adj_comm a b
      by_cases hab' : G.Adj a b
      · have hba' : G.Adj b a := hcomm.1 hab'
        have : 0 < G.degree a := G.degree_pos_iff_exists_adj a |>.2 ⟨b, hab'⟩
        simp only [hab', hba', ↓reduceIte] at h1 hpos
        omega
      · have hba' : ¬ G.Adj b a := fun h => hab' (hcomm.2 h)
        simp only [hab', hba', ↓reduceIte] at h1 hpos
        omega
    have haw' : a ≠ w := G.ne_of_adj haw
    -- the 4-cycle `v b w a`: `vb` and `wa` are edges, `bw` and `av` are not
    let C := GphCyc v b w a
    have hC : ∀ x y, C x y ↔ C y x := gphCyc_symm v b w a
    let G' := gphToggle G C hC
    have hCv : ∀ y, C v y ↔ y = b ∨ y = a := fun y =>
      gphCyc_first hbv.symm hwv.symm hav.symm
    have hCb : ∀ y, C b y ↔ y = v ∨ y = w := fun y => by
      rw [show C b y ↔ GphCyc b w a v b y from gphCyc_rot, gphCyc_first hwb.symm hab.symm hbv,
        or_comm]
    have hCw : ∀ y, C w y ↔ y = a ∨ y = b := fun y => by
      rw [show C w y ↔ GphCyc w a v b w y from gphCyc_rot.trans gphCyc_rot,
        gphCyc_first haw'.symm hwv hwb]
    have hCa : ∀ y, C a y ↔ y = w ∨ y = v := fun y => by
      rw [show C a y ↔ GphCyc a v b w a y from gphCyc_rot.trans (gphCyc_rot.trans gphCyc_rot),
        gphCyc_first hav hab haw', or_comm]
    have hdeg' : ∀ x, gphDegree G' x = gphDegree G x := by
      intro x
      by_cases hxv : x = v
      · subst hxv
        exact gphToggle_degree_two G C hC hCv hav.symm hvb hva
      by_cases hxb : x = b
      · subst hxb
        exact gphToggle_degree_two G C hC hCb hwb.symm (G.adj_symm hvb) hbw
      by_cases hxw : x = w
      · subst hxw
        exact gphToggle_degree_two G C hC hCw hwb (G.adj_symm haw)
          (fun h => hbw (G.adj_symm h))
      by_cases hxa : x = a
      · subst hxa
        exact gphToggle_degree_two G C hC hCa hav haw (fun h => hva (G.adj_symm h))
      refine gphDegree_congr fun y => ?_
      have hoff : ¬ C x y := gphCyc_off hxv hxb hxw hxa
      change x ≠ y ∧ (G.Adj x y ↔ ¬ C x y) ↔ G.Adj x y
      exact ⟨fun h => h.2.2 hoff, fun h => ⟨G.ne_of_adj h, iff_of_true h hoff⟩⟩
    have hfilter : (S.filter fun y => ¬ G'.Adj v y) = (S.filter fun y => ¬ G.Adj v y).erase a := by
      ext y
      rw [mem_filter, mem_erase, mem_filter,
        gphToggle_adj_two G C hC hCv hav.symm hvb hva]
      constructor
      · rintro ⟨hy, h⟩
        refine ⟨fun h' => h (Or.inl h'), hy, fun h' => h (Or.inr ⟨?_, h'⟩)⟩
        rintro rfl
        exact hbS hy
      · rintro ⟨hya, hy, h⟩
        refine ⟨hy, ?_⟩
        rintro (h' | ⟨-, h'⟩)
        · exact hya h'
        · exact h h'
    have hmem : a ∈ S.filter fun y => ¬ G.Adj v y := mem_filter.2 ⟨haS, hva⟩
    obtain ⟨G'', h1, h2⟩ := ih G' (by rw [hfilter, card_erase_of_mem hmem, hN]; rfl)
      (by rw [hdeg']; exact hcard)
      (fun a ha b hb hbv => by rw [hdeg', hdeg']; exact hdeg a ha b hb hbv)
    exact ⟨G'', fun x => (h1 x).trans (hdeg' x), h2⟩

/-- The graph with one more vertex `0`, joined to the vertices `1, ..., k`. -/
def gphAddVertex {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj x y := Fin.cases (motive := fun _ => Prop)
    (Fin.cases (motive := fun _ => Prop) False (fun j => (j : ℕ) < k) y)
    (fun i => Fin.cases (motive := fun _ => Prop) ((i : ℕ) < k) (fun j => H.Adj i j) y) x
  symm := ⟨fun x y h => by
    induction x using Fin.cases <;> induction y using Fin.cases <;>
      simp only [Fin.cases_zero, Fin.cases_succ] at h ⊢
    all_goals first | exact h | exact H.adj_symm h⟩
  loopless := ⟨fun x h => by
    induction x using Fin.cases
    · simp only [Fin.cases_zero] at h
    · simp only [Fin.cases_succ] at h
      exact H.irrefl h⟩

theorem gphAddVertex_adj_zero_zero {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) :
    ¬ (gphAddVertex H k).Adj 0 0 := by
  simp [gphAddVertex]

theorem gphAddVertex_adj_zero_succ {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) (j : Fin m) :
    (gphAddVertex H k).Adj 0 j.succ ↔ (j : ℕ) < k := by
  simp [gphAddVertex]

theorem gphAddVertex_adj_succ_zero {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) (i : Fin m) :
    (gphAddVertex H k).Adj i.succ 0 ↔ (i : ℕ) < k := by
  simp [gphAddVertex]

theorem gphAddVertex_adj_succ_succ {m : ℕ} (H : SimpleGraph (Fin m)) (k : ℕ) (i j : Fin m) :
    (gphAddVertex H k).Adj i.succ j.succ ↔ H.Adj i j := by
  simp [gphAddVertex]

/-- Let `d_1 ≥ d_2 ≥ ... ≥ d_n ≥ 0` with `n ≥ 2` and `d_1 ≤ n - 1`. Let `d'` be the list of
`n - 1` numbers that we get from `(d_2, ..., d_n)` when we subtract 1 from each of the first `d_1`
entries `d_2, ..., d_{d_1 + 1}`. Then `d` is graphic if and only if `d'` is graphic.

In Lean: the list is `d_1 :: t` with `t = (d_2, ..., d_n)`, and `d'` is `gphHHStep d_1 t`. The
entries of `d'` may be out of order, and `GphGraphic` does not ask for an order. The hypothesis
`n ≥ 2` is not needed: for `n = 1` the list is `(0)` and `d'` is empty, both graphic. -/
@[book "thm:graph-havel-hakimi"]
theorem gph_havel_hakimi (d₁ : ℤ) (t : List ℤ) (hsort : (d₁ :: t).Pairwise (· ≥ ·))
    (hnonneg : ∀ x ∈ d₁ :: t, 0 ≤ x) (hd₁ : d₁ ≤ ((d₁ :: t).length : ℤ) - 1) :
    GphGraphic (d₁ :: t) ↔ GphGraphic (gphHHStep d₁ t) := by
  classical
  have hd₀ : 0 ≤ d₁ := hnonneg d₁ (by simp)
  obtain ⟨m, hm⟩ : ∃ m, t.length = m := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, d₁.toNat = k := ⟨_, rfl⟩
  have hkd : (k : ℤ) = d₁ := by rw [← hk]; exact Int.toNat_of_nonneg hd₀
  have hkm : k ≤ m := by
    simp only [List.length_cons, hm] at hd₁
    omega
  have hsort' : t.Pairwise (· ≥ ·) := (List.pairwise_cons.1 hsort).2
  rw [gphGraphic_iff_of_length (show (d₁ :: t).length = m + 1 by simp [hm]),
    gphGraphic_iff_of_length ((gphHHStep_length d₁ t).trans hm)]
  constructor
  · rintro ⟨G, hG⟩
    -- the vertex `0` has the degree `k`
    have h0 : gphDegree G 0 = k := by
      have : (gphDegree G 0 : ℤ) = d₁ := by simpa using hG 0
      omega
    have hsucc : ∀ i : Fin m, (gphDegree G i.succ : ℤ) = t[(i : ℕ)]'(hm ▸ i.2) :=
      fun i => by simpa using hG i.succ
    let S : Finset (Fin (m + 1)) :=
      (univ.filter fun j : Fin m => (j : ℕ) < k).map (Fin.succEmb m)
    have hS : ∀ y : Fin m, y.succ ∈ S ↔ (y : ℕ) < k := fun y => by simp [S]
    have hS0 : (0 : Fin (m + 1)) ∉ S := by simp [S, Fin.succ_ne_zero]
    have hScard : #S = k := by
      rw [card_map, card_filter]
      exact gph_sum_fin_lt hkm
    obtain ⟨G', hG'deg, hG'adj⟩ := gph_exists_nbhd_eq G 0 S hS0 (by rw [hScard, h0])
      (by
        intro a ha b hb hb0
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 from fun h => hS0 (h ▸ ha))
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hb0
        rw [hS] at ha hb
        have hij : (i : ℕ) < j := by omega
        have := List.pairwise_iff_getElem.1 hsort' i j (hm ▸ i.2) (hm ▸ j.2) hij
        have h1 := hsucc i
        have h2 := hsucc j
        omega)
    refine ⟨G'.comap (Fin.succEmb m), fun i => ?_⟩
    have h0i : G'.Adj i.succ 0 ↔ (i : ℕ) < k := by rw [G'.adj_comm, hG'adj, hS]
    have hc : ∀ w : Fin m, (G'.comap (Fin.succEmb m)).Adj i w ↔ G'.Adj i.succ w.succ :=
      fun w => Iff.rfl
    rw [gphHHStep_getElem d₁ t i (hm ▸ i.2), hk, ← hsucc i, ← hG'deg i.succ, gphDegree_eq_sum,
      gphDegree_eq_sum, Fin.sum_univ_succ,
      Finset.sum_congr rfl fun w _ => if_congr (hc w) rfl rfl, if_congr h0i rfl rfl]
    split_ifs <;> push_cast <;> ring
  · rintro ⟨H, hH⟩
    refine ⟨gphAddVertex H k, fun i => ?_⟩
    induction i using Fin.cases with
    | zero =>
      have hs : (∑ j : Fin m, if (gphAddVertex H k).Adj 0 j.succ then 1 else 0) = k :=
        (Finset.sum_congr rfl fun j _ =>
          if_congr (gphAddVertex_adj_zero_succ H k j) rfl rfl).trans (gph_sum_fin_lt hkm)
      rw [gphDegree_eq_sum, Fin.sum_univ_succ, hs]
      simpa [gphAddVertex_adj_zero_zero H k] using hkd
    | succ i =>
      have h1 := hH i
      rw [gphDegree_eq_sum, gphHHStep_getElem d₁ t i (hm ▸ i.2), hk] at h1
      rw [gphDegree_eq_sum, Fin.sum_univ_succ,
        Finset.sum_congr rfl fun j _ => if_congr (gphAddVertex_adj_succ_succ H k i j) rfl rfl,
        if_congr (gphAddVertex_adj_succ_zero H k i) rfl rfl]
      simp only [Fin.val_succ, List.getElem_cons_succ]
      split_ifs at h1 ⊢ <;> push_cast at h1 ⊢ <;> linarith

/-- The test of Havel and Hakimi, with at most `fuel` rounds. Each round sorts the list in
decreasing order, stops with `true` when the list is empty or its first entry is 0, removes the
first entry `k`, stops with `false` when fewer than `k` entries are left, subtracts 1 from each of
the next `k` entries, and stops with `false` when one of them becomes negative. -/
def gphHHRun : ℕ → List ℤ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match d.mergeSort (fun a b => decide (b ≤ a)) with
    | [] => true
    | k :: rest =>
      if k = 0 then true
      else if (rest.length : ℤ) < k then false
      else
        let r := gphHHStep k rest
        if r.any (fun x => decide (x < 0)) then false else gphHHRun fuel r

/-- Is a list graphic? Sort the list, take away the first entry `k`, subtract 1 from the next `k`
entries, and repeat. The list is graphic when we reach a list of zeros, and it is not when an
entry becomes negative or when `k` is larger than the number of entries left.

In Lean: a list with a negative entry is not graphic, so the program first checks that the entries
are at least 0. Each round takes away one entry, so `n + 1` rounds are enough. -/
@[book "alg:havel-hakimi"]
def gphHavelHakimi (d : List ℤ) : Bool :=
  d.all (fun x => decide (0 ≤ x)) && gphHHRun (d.length + 1) d

/-! ### Special graphs -/

/-- Let `n ≥ 1`. The complete graph `K_n` has `n` vertices and every pair of them as an edge.

In Lean: the vertices are `Fin n`; `gphComplete_eq` says that this is Mathlib's
`completeGraph (Fin n)`. -/
@[book "def:graph-complete-path-cycle"]
def gphComplete (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (n : ℕ) : DecidableRel (gphComplete n).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

/-- The path `P_n` has the vertices `v_1, ..., v_n` and the edges `v_1 v_2, ..., v_{n-1} v_n`.

In Lean: the vertices are `0, ..., n - 1` in `Fin n`; `gphPath_eq` says that this is Mathlib's
`pathGraph n`. -/
@[book "def:graph-complete-path-cycle"]
def gphPath (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- For `n ≥ 3`, the cycle `C_n` is the path `P_n` with one more edge, `v_n v_1`.

In Lean: the vertices are `0, ..., n - 1` in `Fin n`, and the extra edge joins `n - 1` and `0`.
The definition asks `u ≠ v`, so that it is a graph for every `n`; `gphCycle_eq` says that for
`n ≥ 3` it is Mathlib's `cycleGraph n`. -/
@[book "def:graph-complete-path-cycle"]
def gphCycle (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((gphPath n).Adj u v ∨ ((u : ℕ) + 1 = n ∧ (v : ℕ) = 0) ∨
    ((v : ℕ) + 1 = n ∧ (u : ℕ) = 0))
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, by rcases h.2 with h | h | h <;> simp_all [(gphPath n).adj_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem gphComplete_eq (n : ℕ) : gphComplete n = completeGraph (Fin n) := by
  ext u v
  simp [gphComplete]

theorem gphPath_eq (n : ℕ) : gphPath n = pathGraph n := by
  ext u v
  rw [pathGraph_adj]
  rfl

theorem gphCycle_eq (n : ℕ) (hn : 3 ≤ n) : gphCycle n = cycleGraph n := by
  ext u v
  rw [cycleGraph_adj']
  change u ≠ v ∧ (((u : ℕ) + 1 = v ∨ (v : ℕ) + 1 = u) ∨ ((u : ℕ) + 1 = n ∧ (v : ℕ) = 0) ∨
    ((v : ℕ) + 1 = n ∧ (u : ℕ) = 0)) ↔ _
  have hu := u.2
  have hv := v.2
  rw [Ne, Fin.ext_iff]
  rcases lt_trichotomy u v with h | h | h
  · have h1 : ((u - v : Fin n) : ℕ) = n + u - v := Fin.coe_sub_iff_lt.2 h
    have h2 : ((v - u : Fin n) : ℕ) = v - u := Fin.coe_sub_iff_le.2 h.le
    rw [h1, h2]
    rw [Fin.lt_def] at h
    omega
  · subst h
    have : NeZero n := ⟨by omega⟩
    simp
  · have h1 : ((v - u : Fin n) : ℕ) = n + v - u := Fin.coe_sub_iff_lt.2 h
    have h2 : ((u - v : Fin n) : ℕ) = u - v := Fin.coe_sub_iff_le.2 h.le
    rw [h1, h2]
    rw [Fin.lt_def] at h
    omega

/-- `K_n` has `n choose 2` edges and is `(n - 1)`-regular. -/
theorem gphComplete_card_edges_regular (n : ℕ) :
    #(gphComplete n).edgeFinset = n.choose 2 ∧ (gphComplete n).IsRegularOfDegree (n - 1) := by
  let f : gphComplete n ≃g (⊤ : SimpleGraph (Fin n)) :=
    { toEquiv := Equiv.refl _, map_rel_iff' := by simp [gphComplete] }
  refine ⟨?_, fun v => ?_⟩
  · rw [f.card_edgeFinset_eq, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  · rw [← f.degree_eq v]
    simpa using IsRegularOfDegree.top (V := Fin n) (f v)

/-- For `n ≥ 3` the cycle `C_n` is 2-regular. -/
theorem gphCycle_regular (n : ℕ) (hn : 3 ≤ n) : GphRegular (gphCycle n) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro v
  rw [gphCycle_eq _ hn, gphDegree_eq_degree]
  exact cycleGraph_degree_three_le

/-- A graph `G = (V, E)` is bipartite when `V` is the union of two disjoint sets `X` and `Y` such
that each edge has one end in `X` and one end in `Y`. The pair `(X, Y)` is a bipartition of `G`.

In Lean: `GphBipartition G X Y` says that `(X, Y)` is a bipartition. -/
@[book "def:bipartite-graph"]
def GphBipartition (G : SimpleGraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Set.univ ∧ ∀ u v, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

/-- A graph is bipartite when it has a bipartition.

In Lean: this is Mathlib's `G.IsBipartite`, see `gphBipartite_iff`. -/
@[book "def:bipartite-graph"]
def GphBipartite (G : SimpleGraph V) : Prop :=
  ∃ X Y : Set V, GphBipartition G X Y

theorem gphBipartite_iff (G : SimpleGraph V) : GphBipartite G ↔ G.IsBipartite := by
  rw [isBipartite_iff_exists_isBipartiteWith]
  constructor
  · rintro ⟨X, Y, hd, -, h⟩
    exact ⟨X, Y, ⟨hd, fun u v huv => h u v huv⟩⟩
  · rintro ⟨s, t, h⟩
    refine ⟨s, sᶜ, disjoint_compl_right, Set.union_compl_self s, fun u v huv => ?_⟩
    rcases h.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hu, fun hv' => Set.disjoint_left.1 h.disjoint hv' hv⟩
    · exact Or.inr ⟨fun hu' => Set.disjoint_left.1 h.disjoint hu' hu, hv⟩

/-- For `p, q ≥ 1`, the complete bipartite graph `K_{p,q}` has two disjoint sides `X` with `p`
vertices and `Y` with `q` vertices, and all `pq` pairs `xy` with `x ∈ X` and `y ∈ Y` as edges.

In Lean: the vertices are `Fin p ⊕ Fin q`; `gphCompleteBipartite_eq` says that this is Mathlib's
`completeBipartiteGraph (Fin p) (Fin q)`. -/
@[book "def:graph-complete-bipartite"]
def gphCompleteBipartite (p q : ℕ) : SimpleGraph (Fin p ⊕ Fin q) where
  Adj a b := (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)
  symm := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun a h => by cases a <;> simp at h⟩

theorem gphCompleteBipartite_eq (p q : ℕ) :
    gphCompleteBipartite p q = completeBipartiteGraph (Fin p) (Fin q) := by
  ext a b
  rw [completeBipartiteGraph_adj]
  rfl

/-- Let `G` be a bipartite graph with sides `X` and `Y`. Then
`∑_{x ∈ X} deg(x) = ∑_{y ∈ Y} deg(y) = |E|`. In particular, if `G` is `k`-regular with `k ≥ 1`,
then `|X| = |Y|`.

In Lean: the sides are `Finset`s, and the sums use Mathlib's
`isBipartiteWith_sum_degrees_eq_card_edges`. -/
@[book "prop:graph-bipartite-sides"]
theorem gph_bipartite_sides [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (h : GphBipartition G X Y) :
    (∑ x ∈ X, G.degree x = #G.edgeFinset ∧ ∑ y ∈ Y, G.degree y = #G.edgeFinset) ∧
      ∀ k, 1 ≤ k → GphRegular G k → #X = #Y := by
  have hw : G.IsBipartiteWith (X : Set V) (Y : Set V) := ⟨h.1, fun u v huv => h.2.2 u v huv⟩
  have hX := isBipartiteWith_sum_degrees_eq_card_edges hw
  have hY := isBipartiteWith_sum_degrees_eq_card_edges' hw
  refine ⟨⟨hX, hY⟩, fun k hk hreg => ?_⟩
  have hdeg : ∀ v, G.degree v = k := fun v => by rw [← gphDegree_eq_degree]; exact hreg v
  rw [Finset.sum_congr rfl fun x _ => hdeg x, sum_const, smul_eq_mul] at hX hY
  have : #X * k = #Y * k := hX.trans hY.symm
  exact Nat.eq_of_mul_eq_mul_right hk this

/-- For `d ≥ 1`, the hypercube `Q_d` has as vertices the `2^d` binary words of length `d`, and
two words are adjacent when they differ in exactly one place.

In Lean: the words are the maps `Fin d → Bool`, and the number of places where two words differ
is Mathlib's `hammingDist`. Mathlib has no hypercube graph. -/
@[book "def:graph-hypercube"]
def gphHypercube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj u v := hammingDist u v = 1
  symm := ⟨fun u v (h : hammingDist u v = 1) => (hammingDist_comm v u).trans h⟩
  loopless := ⟨fun u (h : hammingDist u u = 1) => by simp at h⟩

instance (d : ℕ) : DecidableRel (gphHypercube d).Adj := fun u v =>
  inferInstanceAs (Decidable (hammingDist u v = 1))

/-- The hypercube `Q_d` has `2^d` vertices. -/
theorem gphHypercube_card (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  simp

/-- The neighbours of a word `u` of `Q_d` are the words with one place of `u` changed. -/
theorem gphHypercube_adj_iff {d : ℕ} (u v : Fin d → Bool) :
    (gphHypercube d).Adj u v ↔ ∃ i, v = Function.update u i (!u i) := by
  change hammingDist u v = 1 ↔ _
  rw [hammingDist, card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    have := Finset.ext_iff.1 hi j
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at this
    by_cases hj : j = i
    · subst hj
      have := this.2 rfl
      simp only [update_self]
      cases h : u j <;> cases h' : v j <;> simp_all
    · rw [update_of_ne hj]
      by_contra hne
      exact hj (this.1 (Ne.symm hne))
  · rintro ⟨i, rfl⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- `Q_d` is `d`-regular. -/
theorem gphHypercube_regular (d : ℕ) : (gphHypercube d).IsRegularOfDegree d := by
  intro u
  rw [← card_neighborFinset_eq_degree]
  have : (gphHypercube d).neighborFinset u =
      univ.image fun i => Function.update u i (!u i) := by
    ext v
    rw [mem_neighborFinset, gphHypercube_adj_iff]
    simp [eq_comm]
  rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  have := congrFun hij i
  simp [update_of_ne hne] at this

/-- The Petersen graph has as vertices the 2-subsets of `{1, 2, 3, 4, 5}`, and two of them are
adjacent when they are disjoint.

In Lean: the 2-subsets of `Fin 5`, that is of `{0, ..., 4}`. -/
@[book "def:graph-petersen"]
def gphPetersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have := s.2
    rw [disjoint_self_iff_empty] at h
    rw [h] at this
    simp at this⟩

/-- The Petersen graph has `10` vertices. -/
theorem gphPetersen_card : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by
  simp [Nat.choose]

/-! ### Subgraphs and complements -/

/-- A graph `H` is a subgraph of a graph `G` when `V(H) ⊆ V(G)` and `E(H) ⊆ E(G)`.

In Lean: this is Mathlib's `G.Subgraph`, a set `verts` of vertices and an adjacency below
`G.Adj` whose edges have their ends in `verts`. Its edges are edges of `G`
(`gphSubgraph_edgeSet_subset`). -/
@[book "def:subgraph"]
abbrev GphSubgraph (G : SimpleGraph V) : Type _ :=
  G.Subgraph

/-- When `V(H) = V(G)`, the subgraph is spanning.

In Lean: this is Mathlib's `H.IsSpanning`, see `gphSpanning_iff`. -/
@[book "def:subgraph"]
def GphSpanning {G : SimpleGraph V} (H : GphSubgraph G) : Prop :=
  H.verts = Set.univ

theorem gphSubgraph_edgeSet_subset {G : SimpleGraph V} (H : GphSubgraph G) :
    H.edgeSet ⊆ G.edgeSet :=
  H.edgeSet_subset

theorem gphSpanning_iff {G : SimpleGraph V} (H : GphSubgraph G) :
    GphSpanning H ↔ H.IsSpanning := by
  rw [GphSpanning, Set.eq_univ_iff_forall]
  rfl

/-- Let `G = (V, E)` be a graph and `S ⊆ V`. The subgraph induced by `S` is the graph `G[S]` with
the vertex set `S` and as edges all edges of `G` with both ends in `S`.

In Lean: a `G.Subgraph`; `gphInduced_eq` says that it is Mathlib's `(⊤ : G.Subgraph).induce S`. -/
@[book "def:induced-subgraph"]
def gphInduced (G : SimpleGraph V) (S : Set V) : G.Subgraph where
  verts := S
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  adj_sub h := h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

theorem gphInduced_eq (G : SimpleGraph V) (S : Set V) :
    gphInduced G S = (⊤ : G.Subgraph).induce S := by
  ext u v
  · rfl
  · simp [gphInduced]

/-- `G[S]` is the largest subgraph of `G` with the vertex set `S`. -/
theorem gphInduced_largest (G : SimpleGraph V) (S : Set V) (H : G.Subgraph) (hH : H.verts = S) :
    H ≤ gphInduced G S :=
  ⟨hH.le, fun _ _ h => ⟨hH ▸ H.edge_vert h, hH ▸ H.edge_vert h.symm, H.adj_sub h⟩⟩

/-- The complement of a graph `G = (V, E)` is the graph with the same vertex set `V` in which two
different vertices are adjacent exactly when they are not adjacent in `G`.

In Lean: `gphCompl_eq` says that this is Mathlib's `Gᶜ`. -/
@[book "def:complement-graph"]
def gphCompl (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem gphCompl_eq (G : SimpleGraph V) : gphCompl G = Gᶜ := by
  ext u v
  rw [compl_adj]
  rfl

/-- The degrees of a vertex in `G` and in its complement add up to `n - 1`. -/
theorem gph_degree_add_degree_compl [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  rw [degree_compl]
  have := G.degree_lt_card_verts v
  omega

/-! ### Isomorphism -/

/-- Let `G` and `H` be graphs. An isomorphism from `G` to `H` is a bijection `f : V(G) → V(H)`
such that for all vertices `u, v` of `G`, `uv ∈ E(G) ↔ f(u) f(v) ∈ E(H)`.

In Lean: `GphIsIso G H f` says that `f` is an isomorphism. A Mathlib isomorphism `G ≃g H` is a
bijection that carries this proof (`gphIsomorphic_iff`). -/
@[book "def:graph-isomorphism"]
def GphIsIso (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  Bijective f ∧ ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)

/-- When there is an isomorphism from `G` to `H`, the graphs are isomorphic, and we write
`G ≅ H`. -/
@[book "def:graph-isomorphism"]
def GphIsomorphic (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f, GphIsIso G H f

theorem gphIsomorphic_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    GphIsomorphic G H ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := (h _ _).symm }⟩
  · rintro ⟨e⟩
    exact ⟨e, e.bijective, fun u v => e.map_adj_iff.symm⟩

/-- For all graphs `G`, `H`, `K`: `G ≅ G`; if `G ≅ H` then `H ≅ G`; and if `G ≅ H` and `H ≅ K`
then `G ≅ K`. -/
@[book "prop:graph-isomorphism-equivalence"]
theorem gph_isomorphic_equivalence (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph X) :
    GphIsomorphic G G ∧ (GphIsomorphic G H → GphIsomorphic H G) ∧
      (GphIsomorphic G H → GphIsomorphic H K → GphIsomorphic G K) := by
  simp only [gphIsomorphic_iff]
  exact ⟨⟨Iso.refl⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- A graph invariant is a property or a number that is the same for any two isomorphic graphs.

In Lean: `P` gives a value in any type `α` (a number, or `Prop` for a property) for each graph on
a type of the universe `u`. -/
@[book "def:graph-invariant"]
def GphInvariant {α : Sort*} (P : ∀ {V : Type u}, SimpleGraph V → α) : Prop :=
  ∀ {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W), GphIsomorphic G H → P G = P H

/-- The number of edges is an invariant. -/
theorem gphInvariant_card_edgeSet : GphInvariant.{u} fun G => Nat.card G.edgeSet := by
  intro V W G H h
  obtain ⟨f⟩ := (gphIsomorphic_iff G H).1 h
  exact Nat.card_congr f.mapEdgeSet

/-- If `G ≅ H`, then `G` and `H` have the same number of vertices, the same number of edges, the
same degree sequence and the same number of triangles, and `G̅ ≅ H̅`.

In Lean: the degree sequence is the multiset of the degrees (two lists in decreasing order are
equal exactly when their multisets are), and the triangles are Mathlib's `G.cliqueFinset 3`. -/
@[book "prop:isomorphism-invariants"]
theorem gph_isomorphism_invariants [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : GphIsomorphic G H) :
    Fintype.card V = Fintype.card W ∧ #G.edgeFinset = #H.edgeFinset ∧
      univ.val.map (fun v => G.degree v) = univ.val.map (fun w => H.degree w) ∧
      #(G.cliqueFinset 3) = #(H.cliqueFinset 3) ∧ GphIsomorphic Gᶜ Hᶜ := by
  obtain ⟨f⟩ := (gphIsomorphic_iff G H).1 h
  refine ⟨Fintype.card_congr f.toEquiv, f.card_edgeFinset_eq, ?_, ?_, ?_⟩
  · rw [← map_univ_equiv f.toEquiv, map_val, Multiset.map_map]
    congr 1
    funext v
    exact (f.degree_eq v).symm
  · have hm : G.map f.toEquiv.toEmbedding = H := by
      ext a b
      rw [map_adj]
      constructor
      · rintro ⟨u, v, huv, rfl, rfl⟩
        exact f.map_adj_iff.2 huv
      · intro hab
        refine ⟨f.symm a, f.symm b, ?_, by simp, by simp⟩
        rw [← f.map_adj_iff]
        simpa using hab
    have := congrArg Finset.card (cliqueFinset_map_of_equiv (G := G) f.toEquiv 3)
    rw [card_map] at this
    convert this.symm using 3
    exact hm.symm
  · rw [gphIsomorphic_iff]
    refine ⟨{ toEquiv := f.toEquiv, map_rel_iff' := ?_ }⟩
    intro a b
    simp only [compl_adj, ne_eq]
    change ¬ f a = f b ∧ ¬ H.Adj (f a) (f b) ↔ ¬ a = b ∧ ¬ G.Adj a b
    rw [f.map_adj_iff, f.injective.eq_iff]

/-- The number of graphs on a fixed set of `n` vertices is `2 ^ (n choose 2)`.

In Lean: the graphs on a finite type `V` with `n` elements are the elements of the finite type
`SimpleGraph V`. -/
@[book "prop:graph-count-labelled"]
theorem gph_count_labelled [Fintype V] [DecidableEq V] :
    Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  classical
  let e : SimpleGraph V ≃ Set (⊤ : SimpleGraph V).edgeSet :=
    { toFun := fun G => {x | x.1 ∈ G.edgeSet}
      invFun := fun S => fromEdgeSet (Subtype.val '' S)
      left_inv := fun G => by
        have : Subtype.val '' {x : (⊤ : SimpleGraph V).edgeSet | x.1 ∈ G.edgeSet} =
            G.edgeSet := by
          ext e
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact hx
          · intro he
            exact ⟨⟨e, edgeSet_mono le_top he⟩, he, rfl⟩
        simp only [this, fromEdgeSet_edgeSet]
      right_inv := fun S => by
        ext ⟨x, hx⟩
        change x ∈ (fromEdgeSet (Subtype.val '' S)).edgeSet ↔ ⟨x, hx⟩ ∈ S
        rw [edgeSet_fromEdgeSet, Set.mem_sdiff]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, -⟩
          exact hy
        · intro h
          exact ⟨⟨⟨x, hx⟩, h, rfl⟩, fun hd => not_isDiag_of_mem_edgeSet _ hx hd⟩ }
  rw [Fintype.card_congr e, Fintype.card_set, ← edgeFinset_card,
    card_edgeFinset_top_eq_card_choose_two]

/-! ### Graphs in a computer -/

/-- The adjacency list of a vertex `v` is a list of the neighbours of `v` in some order. A graph
is stored by its adjacency lists when there is one such list for each vertex.

In Lean: the vertices are `Fin n`, and the list of `v` lists its neighbours in increasing
order. -/
@[book "def:adjacency-list"]
def gphAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    List (Fin n) :=
  (List.finRange n).filter fun u => decide (G.Adj v u)

theorem gph_mem_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) :
    u ∈ gphAdjList G v ↔ G.Adj v u := by
  simp [gphAdjList]

/-- The adjacency list of `v` has `deg v` entries, and the lists hold `2m` entries together. -/
theorem gph_adjList_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ v, (gphAdjList G v).length = G.degree v) ∧
      ∑ v, (gphAdjList G v).length = 2 * #G.edgeFinset := by
  have h : ∀ v, (gphAdjList G v).length = G.degree v := by
    intro v
    have hnd : (gphAdjList G v).Nodup := (List.nodup_finRange n).filter _
    rw [← card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup hnd]
    congr 1
    ext u
    rw [List.mem_toFinset, gph_mem_adjList, mem_neighborFinset]
  refine ⟨h, ?_⟩
  simp only [h]
  exact G.sum_degrees_eq_twice_card_edges

/-- The entry `(v, v)` of the square of the adjacency table is `deg v`. -/
theorem gph_adjMatrix_sq_diag [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.adjMatrix ℕ * G.adjMatrix ℕ) v v = G.degree v := by
  rw [adjMatrix_mul_self_apply_self]
  rfl

/-- Add the edge `uv` to adjacency lists: `v` at the end of the list of `u`, and `u` at the end
of the list of `v`. -/
def gphAddEdge (adj : ℕ → List ℕ) (u v : ℕ) : ℕ → List ℕ := fun x =>
  if x = u then adj x ++ [v] else if x = v then adj x ++ [u] else adj x

/-- Add a list of edges to adjacency lists on `n` vertices, and stop with an error at a vertex
that does not exist, a loop, or an edge that is already there. -/
def gphAddEdges (n : ℕ) : (ℕ → List ℕ) → List (ℕ × ℕ) → Except String (ℕ → List ℕ)
  | adj, [] => .ok adj
  | adj, (u, v) :: es =>
    if ¬ (u < n ∧ v < n) then .error s!"edge {u} {v}: no such vertex"
    else if u = v then .error s!"edge {u} {v}: a loop"
    else if v ∈ adj u then .error s!"edge {u} {v}: already there"
    else gphAddEdges n (gphAddEdge adj u v) es

/-- The words of a line, split at white space. -/
def gphWords (l : String) : List String :=
  ((l.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter fun w => !w.isEmpty

/-- The edge on a line of two numbers. -/
def gphParseEdge (l : String) : Except String (ℕ × ℕ) :=
  match (gphWords l).map String.toNat? with
  | [some u, some v] => .ok (u, v)
  | _ => .error s!"bad line: {l}"

/-- Read a graph. Read the first line that is not empty and not a comment; it gives `n`. Make
`n` empty adjacency lists. For each later line that is not empty and not a comment, read two
numbers `u` and `v`; if `u` or `v` is not in `{0, ..., n - 1}`, or `u = v`, or `uv` is already an
edge, stop with an error; otherwise add `v` to the list of `u` and `u` to the list of `v`.

In Lean: the result is `n` and the list of the `n` adjacency lists. `gph_addEdges_simple` proves
that the lists are those of a simple graph. -/
@[book "alg:graph-type"]
def gphRead (s : String) : Except String (ℕ × List (List ℕ)) :=
  let lines := (s.splitOn "\n").filter fun l =>
    match gphWords l with
    | [] => false
    | w :: _ => !w.startsWith "#"
  match lines with
  | [] => .error "no number of vertices"
  | first :: rest =>
    match (gphWords first).map String.toNat? with
    | [some n] => do
      let es ← rest.mapM gphParseEdge
      let adj ← gphAddEdges n (fun _ => []) es
      return (n, (List.range n).map adj)
    | _ => .error s!"bad number of vertices: {first}"

/-- Adjacency lists on `n` vertices that come from a simple graph: each entry is a vertex, no
vertex is in its own list, the lists have no repeated entry, and `v` is in the list of `u`
exactly when `u` is in the list of `v`. -/
def GphSimpleLists (n : ℕ) (adj : ℕ → List ℕ) : Prop :=
  (∀ x y, y ∈ adj x → x < n ∧ y < n) ∧ (∀ x, x ∉ adj x) ∧ (∀ x, (adj x).Nodup) ∧
    ∀ x y, y ∈ adj x ↔ x ∈ adj y

theorem gph_mem_addEdge (adj : ℕ → List ℕ) {u v : ℕ} (huv : u ≠ v) (x y : ℕ) :
    y ∈ gphAddEdge adj u v x ↔ y ∈ adj x ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold gphAddEdge
  by_cases hxu : x = u
  · subst hxu
    simp [huv]
  · by_cases hxv : x = v
    · subst hxv
      simp [hxu]
    · simp [hxu, hxv]

/-- The adjacency lists that `gphAddEdges` builds from the lists of a simple graph are again the
lists of a simple graph. -/
theorem gph_addEdges_simple (n : ℕ) (es : List (ℕ × ℕ)) :
    ∀ adj adj', GphSimpleLists n adj → gphAddEdges n adj es = .ok adj' →
      GphSimpleLists n adj' := by
  induction es with
  | nil =>
    intro adj adj' h he
    simp only [gphAddEdges, Except.ok.injEq] at he
    exact he ▸ h
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    intro adj adj' h he
    simp only [gphAddEdges] at he
    split_ifs at he with h1 h2 h3
    refine ih _ adj' ?_ he
    obtain ⟨hb, hl, hnd, hs⟩ := h
    refine ⟨fun x y hxy => ?_, fun x hx => ?_, fun x => ?_, fun x y => ?_⟩
    · rw [gph_mem_addEdge adj h2] at hxy
      rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb x y hxy
      · exact h1
      · exact ⟨h1.2, h1.1⟩
    · rw [gph_mem_addEdge adj h2] at hx
      rcases hx with hx | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl x hx
      · exact h2 rfl
      · exact h2 rfl
    · unfold gphAddEdge
      split_ifs with hxu hxv
      · subst hxu
        exact (hnd x).append (List.nodup_singleton v)
          (List.disjoint_singleton.2 h3)
      · subst hxv
        refine (hnd x).append (List.nodup_singleton u) (List.disjoint_singleton.2 ?_)
        rw [← hs]
        exact h3
      · exact hnd x
    · rw [gph_mem_addEdge adj h2, gph_mem_addEdge adj h2, hs]
      tauto

/-- Adjacency lists of a simple graph give a Mathlib graph on `Fin n`. -/
def gphOfLists (n : ℕ) (adj : ℕ → List ℕ) (h : GphSimpleLists n adj) : SimpleGraph (Fin n) where
  Adj x y := (y : ℕ) ∈ adj x
  symm := ⟨fun x y hxy => (h.2.2.2 x y).1 hxy⟩
  loopless := ⟨fun x hx => h.2.1 x hx⟩

end Math3.D1
