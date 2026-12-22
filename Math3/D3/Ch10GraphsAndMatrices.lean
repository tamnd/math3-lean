/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Math3.D3.Ch09DirectedGraphs

/-!
# D3 Chapter 10: Graphs and Matrices

The statements of Chapter 10 of D3 Graph Theory. The adjacency matrix and the Laplacian matrix
are Mathlib's `SimpleGraph.adjMatrix` and `SimpleGraph.lapMatrix`. The eigenvalues of a real
symmetric matrix, each as often as its multiplicity, are the roots of its characteristic
polynomial.

These statements are not stated here: `prop:gmx-spectra-examples`, the Cauchy-Binet formula
`thm:gmx-cauchy-binet`, `prop:gmx-incidence-minors`, the matrix-tree theorem `thm:gmx-matrix-tree`,
`thm:gmx-laplacian-eigenvalues-trees`, `cor:gmx-cayley-third`, `thm:gmx-directed-matrix-tree`, the
BEST theorem `thm:gmx-best`, `prop:gmx-de-bruijn-count`, Tutte's determinant theorem
`thm:gmx-tutte-matrix`, `cor:gmx-random-matching-test`, `thm:gmx-lovasz-rank`, Kasteleyn's formula
`thm:gmx-kasteleyn`, `thm:gmx-degree-bounds`, `prop:gmx-perron-graph`,
`thm:gmx-bipartite-symmetric`, `thm:gmx-diameter`, `thm:gmx-interlacing`, Wilf's bound
`thm:gmx-wilf`, Hoffman's bound `thm:gmx-hoffman`, the ratio bound `thm:gmx-ratio-bound`, Fiedler's
bound `thm:gmx-fiedler` and the Cheeger inequality `thm:gmx-cheeger`.
-/

namespace Math3.D3

open Finset SimpleGraph Relation

variable {V : Type*}

/-! ### Spectra -/

/-- The spectrum of `G`: the eigenvalues of its adjacency matrix, each as often as its
multiplicity.

In Lean: the multiset of the roots of the characteristic polynomial. -/
@[book "def:gmx-spectrum"]
noncomputable def spectrumBook [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset ℝ :=
  (G.adjMatrix ℝ).charpoly.roots

/-- The Laplacian spectrum `μ_1 ≤ μ_2 ≤ ... ≤ μ_n`: the eigenvalues of the Laplacian matrix in
increasing order. -/
@[book "def:gmx-spectrum"]
noncomputable def lapSpectrumBook [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : List ℝ :=
  (G.lapMatrix ℝ).charpoly.roots.sort

/-- Two graphs are cospectral if they have the same spectrum. -/
@[book "def:gmx-cospectral"]
def IsCospectralBook {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  spectrumBook G = spectrumBook H

/-! ### Arborescences and the Tutte matrix -/

/-- An arborescence of `D` converging to `r`: a set `T` of arcs of `D` with no directed cycle,
in which each vertex `v ≠ r` is the tail of exactly one arc and `r` is the tail of none. -/
@[book "def:gmx-arborescence"]
def IsArborescenceBook (D : Digraph V) (r : V) (T : Set (V × V)) : Prop :=
  (∀ a ∈ T, D.Adj a.1 a.2) ∧ (∀ v, ¬ TransGen (fun x y => (x, y) ∈ T) v v) ∧
    (∀ v, v ≠ r → ∃! w, (v, w) ∈ T) ∧ ∀ w, (r, w) ∉ T

/-- The Tutte matrix `T(G)` of a graph on the vertices `0, ..., n - 1`: the entry at `(i, j)` is
`x_{ij}` and the entry at `(j, i)` is `-x_{ij}` for each edge `ij` with `i < j`, and the other
entries are 0.

In Lean: the variable `x_{ij}` is `MvPolynomial.X (i, j)`. -/
@[book "def:gmx-tutte-matrix"]
noncomputable def tutteMatrixBook {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
  fun i j => if G.Adj i j then
    (if i < j then MvPolynomial.X (i, j) else -MvPolynomial.X (j, i)) else 0

/-- The Schwartz-Zippel lemma: let `p` be a polynomial in `x_1, ..., x_m` over a field `F`, not
zero, of total degree `d`. Let `S ⊆ F` be a finite set, and choose `s_1, ..., s_m` from `S`
independently and uniformly. Then `Pr[p(s_1, ..., s_m) = 0] ≤ d / |S|`.

In Lean: the probability is the number of the points `s ∈ S^m` with `p(s) = 0`, divided by
`|S|^m`. The proof is Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`. -/
@[book "thm:gmx-schwartz-zippel"]
theorem schwartz_zippel {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {p : MvPolynomial (Fin m) F} (hp : p ≠ 0) (S : Finset F) :
    #{s ∈ Fintype.piFinset fun _ => S | MvPolynomial.eval s p = 0} / (#S ^ m : ℚ≥0) ≤
      p.totalDegree / #S :=
  MvPolynomial.schwartz_zippel_totalDegree hp S

/-! ### Algebraic connectivity -/

/-- The algebraic connectivity of `G` is its second smallest Laplacian eigenvalue `μ_2`. -/
@[book "def:gmx-algebraic-connectivity"]
noncomputable def algebraicConnectivityBook [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (lapSpectrumBook G).getD 1 0

/-- A Fiedler vector of `G` is an eigenvector of the Laplacian matrix for `μ_2`. -/
@[book "def:gmx-algebraic-connectivity"]
def IsFiedlerVectorBook [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ (G.lapMatrix ℝ).mulVec x = algebraicConnectivityBook G • x

end Math3.D3
