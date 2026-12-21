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

These statements are not stated here: the definition of the core `def:lcol-core`, the upper
bounds of `prop:lcol-choice-bounds`, `thm:lcol-bipartite-not-choosable`, `lem:lcol-core`,
`thm:lcol-ert`, `prop:lcol-even-cycle`, `prop:lcol-k23`, `lem:lcol-slack`,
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

In Lean: only the first inequality `χ(G) ≤ ch(G)` is proved. -/
@[book "prop:lcol-choice-bounds"]
theorem chromaticNumber_le_choiceNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ choiceNumberBook G :=
  le_iInf₂ fun _ hk => (colorable_of_isChoosable hk).chromaticNumber_le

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
