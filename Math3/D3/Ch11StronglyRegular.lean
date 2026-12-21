/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Data.ZMod.Basic
import Math3.D3.Ch10GraphsAndMatrices

/-!
# D3 Chapter 11: Strongly Regular Graphs

The statements of Chapter 11 of D3 Graph Theory. Mathlib's `SimpleGraph.IsSRGWith n k ℓ μ`
says that `G` has `n` vertices and degree `k`, that two adjacent vertices have `ℓ` common
neighbours, and that two different nonadjacent vertices have `μ` common neighbours.

These statements are not stated here: the direction of `thm:srg-matrix-equation` from the
matrix equation to the graph, `thm:srg-three-eigenvalues`, `thm:srg-multiplicities`,
`thm:srg-integrality`, the Krein conditions `thm:srg-krein`, `prop:srg-squares-mod-p`,
`prop:srg-paley-self-complementary`, `thm:srg-paley`, the Moore bound `thm:srg-moore-bound`,
`thm:srg-moore-srg`, the Hoffman-Singleton theorem `thm:srg-hoffman-singleton`,
`cor:srg-petersen-unique`, the friendship theorem `thm:srg-friendship` and
`prop:srg-friendship-regular`.
-/

namespace Math3.D3

open Finset SimpleGraph

variable {V : Type*}

/-! ### Strongly regular graphs -/

/-- A graph `G` with `n` vertices that is neither complete nor without edges is strongly regular
with the parameters `(n, k, a, c)` if each vertex has degree `k`, two adjacent vertices have
exactly `a` common neighbours, and two nonadjacent vertices have exactly `c` common
neighbours. -/
@[book "def:srg-strongly-regular"]
def IsSRGBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k a c : ℕ) : Prop :=
  G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsSRGWith n k a c

/-- The complement of a strongly regular graph with the parameters `(n, k, a, c)` is strongly
regular with the parameters `(n, n - k - 1, n - 2k + c - 2, n - 2k + a)`.

In Lean: with the subtraction of natural numbers the parameters are written
`n - (2k - c) - 2` and `n - (2k - a)`. -/
@[book "prop:srg-complement"]
theorem srg_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a c : ℕ} (h : G.IsSRGWith n k a c) :
    Gᶜ.IsSRGWith n (n - k - 1) (n - (2 * k - c) - 2) (n - (2 * k - a)) :=
  h.compl

/-- A strongly regular graph with the parameters `(n, k, a, c)` satisfies
`k(k - a - 1) = (n - k - 1)c`. -/
@[book "thm:srg-parameter-relation"]
theorem srg_param_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k a c : ℕ}
    (h : G.IsSRGWith n k a c) (hn : 0 < n) : k * (k - a - 1) = (n - k - 1) * c :=
  IsSRGWith.param_eq G h hn

/-- The adjacency matrix `A` of a strongly regular graph satisfies
`A² = kI + aA + c(J - I - A)`.

In Lean: only this direction is proved, and `J - I - A` is the adjacency matrix of the
complement. -/
@[book "thm:srg-matrix-equation"]
theorem srg_matrix_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k a c : ℕ} (h : G.IsSRGWith n k a c) :
    G.adjMatrix ℤ ^ 2 = k • (1 : Matrix V V ℤ) + a • G.adjMatrix ℤ + c • Gᶜ.adjMatrix ℤ :=
  h.matrix_eq

/-- A conference graph is a strongly regular graph with the parameters
`(4c + 1, 2c, c - 1, c)` for some `c ≥ 1`. -/
@[book "def:srg-conference-graph"]
def IsConferenceGraphBook [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ c, 1 ≤ c ∧ IsSRGBook G (4 * c + 1) (2 * c) (c - 1) c

/-! ### Paley graphs, Moore graphs and windmills -/

/-- Let `p` be a prime with `p ≡ 1 (mod 4)`. The Paley graph `P(p)` has the residues modulo `p`
as its vertices, and `x` and `y` are adjacent when `x - y` is a nonzero square.

In Lean: the relation is made symmetric; for `p ≡ 1 (mod 4)` it is symmetric already, as `-1` is
a square. -/
@[book "def:srg-paley-graph"]
def paleyGraphBook (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun x y => IsSquare (x - y)

/-- A Moore graph is a graph with diameter 2 and girth 5. -/
@[book "def:srg-moore-graph"]
def IsMooreGraphBook (G : SimpleGraph V) : Prop :=
  G.diam = 2 ∧ G.girth = 5

/-- The windmill graph with `m` blades: `m` triangles with one common vertex, the centre, and no
other common vertices.

In Lean: the centre is `none`, and the blade `i` has the vertices `some (i, 0)` and
`some (i, 1)`. -/
@[book "def:srg-windmill"]
def windmillBook (m : ℕ) : SimpleGraph (Option (Fin m × Fin 2)) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | none, some _ => True
    | some u, some v => u.1 = v.1
    | _, _ => False

end Math3.D3
