/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Projectivization.Basic
import Math3.D3.Ch07ListColoring

/-!
# D3 Chapter 8: Turán's Theorem

The statements of Chapter 8 of D3 Graph Theory. The extremal number, the Turán graph, the
number of its edges `t_r(n)` and the Turán density are Mathlib's `SimpleGraph.extremalNumber`,
`SimpleGraph.turanGraph`, `SimpleGraph.turanNumber` and `SimpleGraph.turanDensity`. A graph with
no `K_{r+1}` is `G.CliqueFree (r + 1)`.

These statements are not stated here: the part of Mantel's theorem `thm:tur-mantel` on the
extremal graph, `prop:tur-triangle-count`, the formula for `t_r(n)` and the last part of
`prop:tur-edge-count`, the Caro-Wei bound `thm:tur-caro-wei`, `cor:tur-independence`, the
Motzkin-Straus theorem `thm:tur-motzkin-straus`, `thm:tur-andrasfai`, `prop:tur-blowup`, the
Kővári-Sós-Turán bound `thm:tur-kst`, `thm:tur-polarity`, `thm:tur-c4`, the Erdős-Stone theorem
`thm:tur-erdos-stone` and the theorem of Erdős and Simonovits `thm:tur-erdos-simonovits`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Extremal numbers and Mantel's theorem -/

/-- The extremal number `ex(n, H)` is the largest number of edges of an `H`-free graph on `n`
vertices.

In Lean: Mathlib's `SimpleGraph.extremalNumber`. -/
@[book "def:tur-extremal-number"]
noncomputable abbrev extremalNumberBook (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  extremalNumber n H

/-- Mantel's theorem: a graph on `n` vertices with no triangle has at most `⌊n²/4⌋` edges.

In Lean: only the bound is proved, not the part on the extremal graph. -/
@[book "thm:tur-mantel"]
theorem mantel [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.CliqueFree 3) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
  have := h.card_edgeFinset_le (r := 2)
  rwa [turanNumber_two] at this

/-! ### Complete multipartite graphs and the Turán graph -/

/-- A graph is complete multipartite if its vertex set has a partition into independent sets
such that any two vertices in different parts are adjacent.

In Lean: Mathlib's `SimpleGraph.IsCompleteMultipartite`, which says that non-adjacency is
transitive. -/
@[book "def:tur-complete-multipartite"]
abbrev IsCompleteMultipartiteBook (G : SimpleGraph V) : Prop :=
  G.IsCompleteMultipartite

/-- The Turán graph `T_r(n)`, the complete `r`-partite graph on `n` vertices whose part sizes
differ by at most 1.

In Lean: Mathlib's `SimpleGraph.turanGraph`; the parts are the classes of the vertices
modulo `r`. -/
@[book "def:tur-turan-graph"]
abbrev turanGraphBook (n r : ℕ) : SimpleGraph (Fin n) :=
  turanGraph n r

/-- `T_r(n)` has no `K_{r+1}`, and `t_r(n) ≤ (1 - 1/r) n²/2`.

In Lean: the bound is `2 r t_r(n) ≤ (r - 1) n²`. -/
@[book "prop:tur-edge-count"]
theorem turanGraph_edge_count {n r : ℕ} (hr : 0 < r) :
    (turanGraph n r).CliqueFree (r + 1) ∧ 2 * r * turanNumber n r ≤ (r - 1) * n ^ 2 :=
  ⟨turanGraph_cliqueFree hr, mul_turanNumber_le⟩

/-- Turán's theorem: a graph on `n` vertices with no `K_{r+1}` has at most `t_r(n)` edges. -/
@[book "thm:tur-turan"]
theorem turan [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (h : G.CliqueFree (r + 1)) : #G.edgeFinset ≤ turanNumber (Fintype.card V) r :=
  h.card_edgeFinset_le

/-- Turán's theorem for extremal numbers: `ex(n, K_{r+1}) = t_r(n)` for `r ≥ 1`. -/
@[book "thm:tur-turan"]
theorem extremalNumber_complete (n r : ℕ) :
    extremalNumber n (⊤ : SimpleGraph (Fin (r + 2))) = turanNumber n (r + 1) := by
  rw [extremalNumber_top, Fintype.card_fin]
  rfl

/-- The Zykov symmetrization of `u` to `v` removes the edges at `u` and joins `u` to each
neighbour of `v`. -/
@[book "def:tur-symmetrization"]
def zykovBook (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ G.Adj v y)

/-- The extremal graph is unique: each graph on `n` vertices with no `K_{r+1}` and `t_r(n)`
edges is isomorphic to `T_r(n)`. -/
@[book "thm:tur-turan-unique"]
theorem turan_unique [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (h : G.CliqueFree (r + 1)) (he : #G.edgeFinset = turanNumber (Fintype.card V) r) :
    Nonempty (G ≃g turanGraph (Fintype.card V) r) :=
  (isTuranMaximal_iff_nonempty_iso_turanGraph hr).1
    ⟨h, fun _ _ h' => he ▸ h'.card_edgeFinset_le⟩

/-! ### The polarity graph and the Turán density -/

/-- Let `p` be a prime. The polarity graph `ER_p` has the points of the projective plane over
`𝔽_p` as its vertices, and two different points `x` and `y` are adjacent when `x · y = 0`. -/
@[book "def:tur-polarity-graph"]
noncomputable def polarityGraphBook (p : ℕ) [Fact p.Prime] :
    SimpleGraph (Projectivization (ZMod p) (Fin 3 → ZMod p)) :=
  SimpleGraph.fromRel fun x y => dotProduct x.rep y.rep = 0

/-- The Turán density `π(H)`, the limit of `ex(n, H) / C(n, 2)`.

In Lean: Mathlib's `SimpleGraph.turanDensity`. -/
@[book "def:tur-turan-density"]
noncomputable abbrev turanDensityBook {W : Type*} (H : SimpleGraph W) : ℝ :=
  turanDensity H

end Math3.D3
