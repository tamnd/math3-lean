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
`prop:vcol-critical-no-cut`, `thm:vcol-dirac-edge-connected`, `thm:vcol-gallai-low`,
`prop:vcol-hajos-join`, Hajós's theorem `thm:vcol-hajos`, `prop:vcol-tree-polynomial`,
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

/-- **Theorem (Critical graphs have large least degree).** Every `k`-critical graph `G` has
`δ(G) ≥ k - 1`.

In Lean: each vertex `v` has `deg(v) ≥ k - 1`, which is the bound for the least degree. -/
@[book "thm:vcol-critical-degree"]
theorem le_degree_of_isCriticalBook [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hG : IsCriticalBook G k) (v : V) : k - 1 ≤ G.degree v := by
  classical
  by_contra! hlt
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set H : G.Subgraph := (⊤ : G.Subgraph).deleteVerts {v} with hH
  have hmem : ∀ w, w ≠ v → w ∈ H.verts := fun w hw => by simp [H, hw]
  have hHne : H ≠ ⊤ := by
    intro h
    have : v ∈ H.verts := by rw [h]; trivial
    simp [H] at this
  have hHk : H.coe.chromaticNumber < ((m + 1 : ℕ) : ℕ∞) + 1 := by
    have := hG.2 H hHne
    push_cast at this ⊢
    rwa [add_assoc, one_add_one_eq_two]
  have hcol : H.coe.Colorable (m + 1) := by
    rw [← chromaticNumber_le_iff_colorable]
    exact Order.le_of_lt_add_one hHk
  obtain ⟨c⟩ := hcol
  let g : V → Fin (m + 1) := fun w => if h : w = v then 0 else c ⟨w, hmem w h⟩
  obtain ⟨j, hj⟩ : ∃ j, j ∉ (G.neighborFinset v).image g := by
    by_contra! hall
    have h1 := card_le_card (fun j (_ : j ∈ (univ : Finset (Fin (m + 1)))) => hall j)
    rw [card_univ, Fintype.card_fin] at h1
    have h2 := h1.trans card_image_le
    rw [card_neighborFinset_eq_degree] at h2
    omega
  let f : V → Fin (m + 1) := fun w => if w = v then j else g w
  have hf : G.Colorable (m + 1) := ⟨Coloring.mk f fun {a b} hab heq => by
    by_cases ha : a = v
    · subst ha
      have hb : b ≠ a := (G.ne_of_adj hab).symm
      simp only [f, hb, ↓reduceIte] at heq
      exact hj (by rw [heq]; exact mem_image_of_mem g (by simpa using hab))
    · by_cases hb : b = v
      · subst hb
        simp only [f, ha, ↓reduceIte] at heq
        exact hj (by rw [← heq]; exact mem_image_of_mem g (by simpa using hab.symm))
      · simp only [f, g, ha, hb, ↓reduceIte, ↓reduceDIte] at heq
        exact c.valid (by simp [H, ha, hb, hab]) heq⟩
  have h3 := hf.chromaticNumber_le
  rw [hG.1] at h3
  norm_cast at h3
  omega

/-- The proper colorings `c` of `G - e` with `c(x) ≠ c(y)`, for the edge `e = xy`, are the
proper colorings of `G`. -/
def deleteEdgeColoringNeEquivBook (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y)
    (α : Type*) :
    {c : (G.deleteEdges {s(x, y)}).Coloring α // c x ≠ c y} ≃ G.Coloring α where
  toFun c := Coloring.mk c.1 fun {a b} hab => by
    by_cases he : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c.2
      · exact c.2.symm
    · exact c.1.valid (by simp [hab, he])
  invFun c := ⟨Coloring.mk c fun hab => c.valid (by simp_all), c.valid hxy⟩
  left_inv c := rfl
  right_inv c := rfl

/-- The proper colorings `c` of `G - e` with `c(x) = c(y)`, for the edge `e = xy`, correspond to
the proper colorings of `G / e`. -/
def deleteEdgeColoringEqEquivBook [DecidableEq V] (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) (α : Type*) :
    {c : (G.deleteEdges {s(x, y)}).Coloring α // c x = c y} ≃
      (contractEdgeBook G x y).Coloring α where
  toFun c := Coloring.mk (fun w => c.1 w.1) fun {a b} hab => by
    have hab' := hab
    simp only [contractEdgeBook, fromRel_adj, ne_eq] at hab'
    obtain ⟨hne, h⟩ := hab'
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    have ha := a.2
    have hb := b.2
    rcases h with (h | ⟨hax, h⟩) | (h | ⟨hbx, h⟩)
    · exact c.1.valid (by simp [h, ha, hb])
    · rw [hax, c.2]
      exact c.1.valid (by simp [h, hb, hax ▸ hne'.symm])
    · exact c.1.valid (by simp [h.symm, ha, hb])
    · rw [hbx, c.2]
      exact (c.1.valid (by simp [h, ha, hbx ▸ hne'])).symm
  invFun d := ⟨Coloring.mk (fun w => if h : w = y then d ⟨x, hxy.ne⟩ else d ⟨w, h⟩)
      fun {a b} hab => by
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
        obtain ⟨hab, he⟩ := hab
        by_cases ha : a = y
        · subst ha
          have hb : b ≠ a := (G.ne_of_adj hab).symm
          have hbx : b ≠ x := by rintro rfl; exact he Sym2.eq_swap
          simpa [Coloring.mk, hb] using d.valid (show (contractEdgeBook G x a).Adj
            ⟨x, hxy.ne⟩ ⟨b, hb⟩ by simp [contractEdgeBook, hab, hbx.symm])
        · by_cases hb : b = y
          · subst hb
            have hax : a ≠ x := by rintro rfl; exact he rfl
            simpa [Coloring.mk, ha] using d.valid (show (contractEdgeBook G x b).Adj
              ⟨a, ha⟩ ⟨x, hxy.ne⟩ by simp [contractEdgeBook, hab.symm, hax])
          · simpa [Coloring.mk, ha, hb] using d.valid (show (contractEdgeBook G x y).Adj
              ⟨a, ha⟩ ⟨b, hb⟩ by simp [contractEdgeBook, hab, G.ne_of_adj hab]),
    by simp [Coloring.mk, hxy.ne]⟩
  left_inv c := by
    ext w
    by_cases hw : w = y
    · subst hw
      simp [Coloring.mk, c.2]
    · simp [Coloring.mk, hw]
  right_inv d := by
    ext w
    simp [Coloring.mk, w.2]

/-- Deletion and contraction in additive form: `P(G - e, k) = P(G, k) + P(G / e, k)` for the
edge `e = xy`. -/
theorem chromaticPolyBook_deleteEdges_eq_add [Finite V] (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) (k : ℕ) :
    chromaticPolyBook (G.deleteEdges {s(x, y)}) k =
      chromaticPolyBook G k + chromaticPolyBook (contractEdgeBook G x y) k := by
  classical
  have hfin : ∀ {W : Type _} [Finite W] (H : SimpleGraph W), Finite (H.Coloring (Fin k)) :=
    fun H => Finite.of_injective _ (DFunLike.coe_injective (F := H.Coloring (Fin k)))
  have := hfin (G.deleteEdges {s(x, y)})
  unfold chromaticPolyBook
  rw [← Nat.card_congr (Equiv.sumCompl fun c : (G.deleteEdges {s(x, y)}).Coloring (Fin k) =>
    c x = c y), Nat.card_sum, add_comm, Nat.card_congr (deleteEdgeColoringNeEquivBook G hxy _),
    Nat.card_congr (deleteEdgeColoringEqEquivBook G hxy _)]

/-- **Theorem (Deletion and contraction).** For every edge `e` of a graph `G`,
`P(G, k) = P(G - e, k) - P(G / e, k)`.

In Lean: `e = xy`, and `G / e` is `contractEdgeBook G x y`. The subtraction is in `ℕ`, and the
identity holds since `P(G - e, k) = P(G, k) + P(G / e, k)`. -/
@[book "thm:vcol-deletion-contraction"]
theorem chromaticPolyBook_eq_deleteEdges_sub [Finite V] (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) (k : ℕ) :
    chromaticPolyBook G k =
      chromaticPolyBook (G.deleteEdges {s(x, y)}) k -
        chromaticPolyBook (contractEdgeBook G x y) k := by
  rw [chromaticPolyBook_deleteEdges_eq_add G hxy k, Nat.add_sub_cancel]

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
