/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D3.Ch06EdgeColoring

/-!
# D3 Chapter 7: List Coloring

The statements of Chapter 7 of D3 Graph Theory. The colors are natural numbers, and a list
assignment is a function `L : V → Finset ℕ`. Directed graphs are Mathlib's `Digraph`.

These statements are not stated here: the upper bounds of `prop:lcol-choice-bounds`,
`lem:lcol-core`, `thm:lcol-ert`, `prop:lcol-even-cycle`, `prop:lcol-k23`, `lem:lcol-slack`,
`thm:lcol-degree-choosable`, `cor:lcol-list-brooks`, the definition of a near-triangulation
`def:lcol-near-triangulation`, Thomassen's theorem `thm:lcol-thomassen`,
`thm:lcol-five-choosable`, Voigt's theorem `thm:lcol-voigt`, `prop:lcol-triangle-free`, the
Alon-Tarsi theorem `thm:lcol-alon-tarsi`, `cor:lcol-planar-bipartite`,
`thm:lcol-kernel-coloring`, `lem:lcol-stable-kernel` and Galvin's theorem `thm:lcol-galvin`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### List colorings and the choice number -/

/-- A list coloring from the list assignment `L` is a proper coloring `c` of `G` with
`c(v) ∈ L(v)` for each vertex `v`. -/
@[book "def:lcol-list-assignment"]
def IsListColoringBook (G : SimpleGraph V) (L : V → Finset ℕ) (c : V → ℕ) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The graph `G` is `L`-colorable if it has a list coloring from `L`. -/
@[book "def:lcol-list-assignment"]
def IsListColorableBook (G : SimpleGraph V) (L : V → Finset ℕ) : Prop :=
  ∃ c, IsListColoringBook G L c

/-- A graph `G` is `k`-choosable if it is `L`-colorable for each list assignment `L` with
`|L(v)| ≥ k` for all vertices `v`. -/
@[book "def:lcol-choosable"]
def IsChoosableBook (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) → IsListColorableBook G L

/-- The choice number `ch(G)` is the least `k` for which `G` is `k`-choosable, and `∞` if there
is no such `k`. -/
@[book "def:lcol-choice-number"]
noncomputable def choiceNumberBook (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ {k | IsChoosableBook G k}, (k : ℕ∞)

/-- A `k`-choosable graph has a proper coloring with `k` colors. -/
theorem colorable_of_isChoosable {G : SimpleGraph V} {k : ℕ} (h : IsChoosableBook G k) :
    G.Colorable k := by
  obtain ⟨c, hc, hadj⟩ := h (fun _ => range k) (fun _ => by simp)
  exact ⟨Coloring.mk (fun v => ⟨c v, mem_range.1 (hc v)⟩)
    fun huv heq => hadj _ _ huv (congrArg Fin.val heq)⟩

/-- Every graph `G` has `χ(G) ≤ ch(G) ≤ col(G) ≤ Δ(G) + 1`.

In Lean: the statement is the first inequality `χ(G) ≤ ch(G)`.

Partial: The upper bounds `ch(G) ≤ col(G) ≤ Δ(G) + 1` are left out. -/
theorem chromaticNumber_le_choiceNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ choiceNumberBook G :=
  le_iInf₂ fun _ hk => (colorable_of_isChoosable hk).chromaticNumber_le

/-- **Theorem (Bipartite graphs with large choice number).** Let `k ≥ 2` and
`m = C(2k - 1, k)`. Then the complete bipartite graph `K_{m,m}` is not `k`-choosable.

In Lean: `K_{m,m}` is Mathlib's `completeBipartiteGraph (Fin m) (Fin m)`. -/
@[book "thm:lcol-bipartite-not-choosable"]
theorem not_isChoosableBook_completeBipartite {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsChoosableBook (completeBipartiteGraph (Fin ((2 * k - 1).choose k))
      (Fin ((2 * k - 1).choose k))) k := by
  set m := (2 * k - 1).choose k with hm
  set P := (range (2 * k - 1)).powersetCard k with hP
  have hPm : P.card = m := by simp [P, m, card_powersetCard]
  let e : Fin m ≃ P := (P.equivFin.trans (finCongr hPm)).symm
  have he : ∀ i, (e i : Finset ℕ) ⊆ range (2 * k - 1) ∧ #(e i : Finset ℕ) = k :=
    fun i => mem_powersetCard.1 (e i).2
  intro h
  obtain ⟨c, hc, hadj⟩ := h (Sum.elim (fun i => (e i : Finset ℕ)) (fun i => (e i : Finset ℕ)))
    (by rintro (i | i) <;> simp [(he i).2])
  have hside : ∀ f : Fin m → ℕ, (∀ i, f i ∈ (e i : Finset ℕ)) → k ≤ #(univ.image f) := by
    intro f hf
    by_contra! hlt
    have hsd : k ≤ #(range (2 * k - 1) \ univ.image f) := by
      have := le_card_sdiff (univ.image f) (range (2 * k - 1))
      rw [card_range] at this
      omega
    obtain ⟨T, hT, hTk⟩ := exists_subset_card_eq hsd
    obtain ⟨i, hi⟩ := e.surjective ⟨T, mem_powersetCard.2 ⟨hT.trans sdiff_subset, hTk⟩⟩
    have hfi := hf i
    rw [hi] at hfi
    exact (mem_sdiff.1 (hT hfi)).2 (mem_image_of_mem f (mem_univ i))
  have hA := hside (fun i => c (Sum.inl i)) (fun i => by simpa using hc (Sum.inl i))
  have hB := hside (fun i => c (Sum.inr i)) (fun i => by simpa using hc (Sum.inr i))
  have hdisj : Disjoint (univ.image fun i => c (Sum.inl i))
      (univ.image fun i => c (Sum.inr i)) := by
    rw [Finset.disjoint_left]
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact hadj (Sum.inl i) (Sum.inr j) (by simp) hj.symm
  have hsub : (univ.image fun i => c (Sum.inl i)) ∪ (univ.image fun i => c (Sum.inr i)) ⊆
      range (2 * k - 1) := by
    intro a ha
    simp only [mem_union, mem_image, mem_univ, true_and] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (he i).1 (by simpa using hc (Sum.inl i))
    · exact (he i).1 (by simpa using hc (Sum.inr i))
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_range] at this
  omega

/-! ### The core -/

/-- Removals of leaves: `LeafRemovalBook G s t` says that the set `t` comes from the set `s` of
vertices by removing, one at a time, a vertex of degree 1 of the graph left, as long as it has
more than one vertex. The degree of `v` in `G[t]` is `|N(v) ∩ t|`. -/
inductive LeafRemovalBook (G : SimpleGraph V) (s : Set V) : Set V → Prop
  | refl : LeafRemovalBook G s s
  | step {t : Set V} {v : V} : LeafRemovalBook G s t → v ∈ t → t.Nontrivial →
      (G.neighborSet v ∩ t).ncard = 1 → LeafRemovalBook G s (t \ {v})

/-- Let `G` be a connected graph. Remove a vertex of degree 1, and repeat as long as the graph has
a vertex of degree 1 and more than one vertex. The graph that is left is the core of `G`.

In Lean: `IsCoreBook G s` says that `G[s]` is a core of `G`. The set `s` comes from the set of all
vertices by removals of leaves, and the removals stop there: `G[s]` has at most one vertex or no
vertex of degree 1. The text after the definition shows that the core does not depend on the
order of the removals. That is not proved here, so the core is a predicate and not a function
of `G`. -/
@[book "def:lcol-core"]
def IsCoreBook (G : SimpleGraph V) (s : Set V) : Prop :=
  LeafRemovalBook G Set.univ s ∧ (¬ s.Nontrivial ∨ ∀ v ∈ s, (G.neighborSet v ∩ s).ncard ≠ 1)

/-! ### Orientations and kernels -/

/-- An orientation of `G` is a directed graph `D` on the vertices of `G` that has, for each edge
`uv` of `G`, exactly one of the arcs `uv` and `vu`, and no other arcs. -/
@[book "def:lcol-orientation"]
def IsOrientationBook (G : SimpleGraph V) (D : Digraph V) : Prop :=
  ∀ u v, (G.Adj u v ↔ D.Adj u v ∨ D.Adj v u) ∧ ¬ (D.Adj u v ∧ D.Adj v u)

/-- A kernel of a directed graph `D` is an independent set `K` of vertices such that each vertex
outside `K` is the tail of an arc whose head is in `K`. -/
@[book "def:lcol-kernel"]
def IsKernelBook (D : Digraph V) (K : Set V) : Prop :=
  (∀ x ∈ K, ∀ y ∈ K, ¬ D.Adj x y) ∧ ∀ x ∉ K, ∃ y ∈ K, D.Adj x y

/-- A directed graph `D` is kernel-perfect if for each set `S` of vertices the subgraph `D[S]`
induced by `S` has a kernel. -/
@[book "def:lcol-kernel-perfect"]
def IsKernelPerfectBook (D : Digraph V) : Prop :=
  ∀ S : Set V, ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, ¬ D.Adj x y) ∧ ∀ x ∈ S, x ∉ K → ∃ y ∈ K, D.Adj x y

/-- The list chromatic index `ch'(G)` is the least `k` such that for each assignment of lists of
size `k` to the edges, the edges have a proper coloring from their lists.

In Lean: this is `ch(L(G))`, the choice number of the line graph. -/
@[book "def:lcol-list-chromatic-index"]
noncomputable def listChromaticIndexBook (G : SimpleGraph V) : ℕ∞ :=
  choiceNumberBook G.lineGraph

end Math3.D3
