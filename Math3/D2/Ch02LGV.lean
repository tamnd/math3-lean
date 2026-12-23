/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# D2 Chapter 2: Lattice Paths and Determinants

The statements of Chapter 2 of D2 Combinatorics. A finite directed graph with weights in a ring `R`
is a matrix `W : Matrix V V R`, where `W u v` is the weight of the edge from `u` to `v`, and
`W u v = 0` when there is no edge. A path is a list of vertices with an edge from each vertex to the
next.

These statements are not stated here: the lemma of Lindström, Gessel and Viennot `thm:lgv-lemma`
and its form for noncrossing families `thm:lgv-noncrossing-count`, the lattice paths
(`lem:lgv-crossing`, `prop:lgv-two-paths`, `lem:lgv-side-by-side`), the count of
`prop:lgv-log-concave-binomial` by pairs of paths (only the inequality is stated), the lozenge
tilings `prop:lgv-plane-partition-tiling` and `cor:lgv-tilings-of-hexagon`, the formula of MacMahon
`thm:lgv-macmahon-box`, the Hankel determinants of the Catalan numbers for `n ≥ 4` in
`thm:lgv-catalan-hankel`, and the count of tableaux `thm:lgv-tableau-count`.
-/

namespace Math3.D2

open Finset Matrix

/-! ### Paths and path families -/

variable {V R : Type*}

/-- A path in the graph with the weights `W` from `u` to `v` is a list of vertices that starts at
`u`, ends at `v`, and has an edge from each vertex to the next. -/
def IsPathBook [Zero R] (W : Matrix V V R) (u v : V) (p : List V) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ ∀ i (h : i + 1 < p.length), W p[i] p[i + 1] ≠ 0

/-- The weight of a path is the product of the weights of its edges. -/
def pathWeightBook [CommMonoid R] (W : Matrix V V R) (p : List V) : R :=
  ((p.zip p.tail).map fun e => W e.1 e.2).prod

/-- Let `G` be a finite acyclic directed graph with weights in a commutative ring. The path matrix
has the entries `m(u, v) = ∑_{P : u → v} w(P)`, the sum of the weights of the paths from `u` to `v`.

In Lean: the sum of the powers `W ^ k` for `k < |V|`. The entry `(W ^ k) u v` is the sum of the
weights of the paths with `k` edges from `u` to `v`, and in an acyclic graph each path has fewer
than `|V|` edges. Then `(1 - W) M = 1` (`one_sub_mul_pathMatrixBook`). -/
@[book "def:lgv-path-matrix"]
def pathMatrixBook [Fintype V] [DecidableEq V] [CommRing R] (W : Matrix V V R) : Matrix V V R :=
  ∑ k ∈ range (Fintype.card V), W ^ k

/-- If `W ^ |V| = 0`, as for an acyclic graph, the path matrix is the inverse of `1 - W`. -/
theorem one_sub_mul_pathMatrixBook [Fintype V] [DecidableEq V] [CommRing R] (W : Matrix V V R)
    (hW : W ^ Fintype.card V = 0) : (1 - W) * pathMatrixBook W = 1 := by
  rw [pathMatrixBook, mul_neg_geom_sum, hW, sub_zero]

/-- A path family is a pair `(σ, P)` of a permutation `σ` of `[k]` and a list `P = (P_1, …, P_k)`
in which `P_i` is a path from `a_i` to `b_{σ(i)}`. Its sign is `sgn σ` and its weight is
`w(P) = ∏ w(P_i)`.

In Lean: the condition on `(σ, P)`, and the signed weight `sgn σ · w(P)`
(`signedWeightBook`). -/
@[book "def:lgv-path-family"]
def IsPathFamilyBook [Zero R] {k : ℕ} (W : Matrix V V R) (a b : Fin k → V)
    (σ : Equiv.Perm (Fin k)) (P : Fin k → List V) : Prop :=
  ∀ i, IsPathBook W (a i) (b (σ i)) (P i)

/-- The signed weight `sgn σ · w(P_1) ⋯ w(P_k)` of a path family. -/
@[book "def:lgv-path-family"]
def signedWeightBook [CommRing R] {k : ℕ} (W : Matrix V V R) (σ : Equiv.Perm (Fin k))
    (P : Fin k → List V) : R :=
  ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, pathWeightBook W (P i)

/-- A path family is nonintersecting if no two of its paths have a common vertex.

In Lean: a vertex of `P i` is not on `P j` for `i ≠ j`. -/
@[book "def:lgv-nonintersecting"]
def IsNonintersectingBook {k : ℕ} (P : Fin k → List V) : Prop :=
  ∀ i j, i ≠ j → ∀ v ∈ P i, v ∉ P j

/-! ### Binomial coefficients and plane partitions -/

/-- For `n ≥ 1` and `0 ≤ k ≤ n`, `C(n, k)^2 - C(n, k - 1) C(n, k + 1)` counts pairs of lattice paths
that do not meet. In particular it is positive.

In Lean: the inequality `C(n, k - 1) C(n, k + 1) < C(n, k)^2` for `1 ≤ k ≤ n`, proved from
`Nat.choose_succ_right_eq`. The case `k = 0` is clear.

Partial: The claim that the difference is the number of pairs of lattice paths that do not meet is
left out. -/
@[book "prop:lgv-log-concave-binomial"]
theorem log_concave_binomial_book {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose (k - 1) * n.choose (k + 1) < n.choose k ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : (j + 1 + m).choose (j + 1) * (j + 1) = (j + 1 + m).choose j * (m + 1) := by
    have := Nat.choose_succ_right_eq (j + 1 + m) j
    rwa [show j + 1 + m - j = m + 1 by omega] at this
  have h2 : (j + 1 + m).choose (j + 1 + 1) * (j + 2) = (j + 1 + m).choose (j + 1) * m := by
    have := Nat.choose_succ_right_eq (j + 1 + m) (j + 1)
    rwa [show j + 1 + m - (j + 1) = m by omega] at this
  have hb : 0 < (j + 1 + m).choose (j + 1) := Nat.choose_pos (by omega)
  have hlt : (j + 1) * m < (m + 1) * (j + 2) := by nlinarith
  have key : (j + 1 + m).choose j * (j + 1 + m).choose (j + 1 + 1) * ((m + 1) * (j + 2)) <
      (j + 1 + m).choose (j + 1) ^ 2 * ((m + 1) * (j + 2)) := by
    calc (j + 1 + m).choose j * (j + 1 + m).choose (j + 1 + 1) * ((m + 1) * (j + 2))
        = ((j + 1 + m).choose j * (m + 1)) * ((j + 1 + m).choose (j + 1 + 1) * (j + 2)) := by
          ring
      _ = ((j + 1 + m).choose (j + 1) * (j + 1)) * ((j + 1 + m).choose (j + 1) * m) := by
          rw [h1, h2]
      _ = (j + 1 + m).choose (j + 1) ^ 2 * ((j + 1) * m) := by ring
      _ < (j + 1 + m).choose (j + 1) ^ 2 * ((m + 1) * (j + 2)) := by
          nlinarith [pow_pos hb 2]
  exact lt_of_mul_lt_mul_right key (Nat.zero_le _)

/-- A plane partition in the `a × b × c` box is an `a × b` array of integers `0 ≤ π_{ij} ≤ c` that
decrease weakly along each row and down each column. `PP(a, b, c)` is their number.

In Lean: an array `π : Fin a → Fin b → ℕ` with the three conditions, and the number `PP(a, b, c)`
(`ppCountBook`). -/
@[book "def:lgv-plane-partition"]
def IsPlanePartitionBook {a b : ℕ} (c : ℕ) (π : Fin a → Fin b → ℕ) : Prop :=
  (∀ i j, π i j ≤ c) ∧ (∀ i j j', j ≤ j' → π i j' ≤ π i j) ∧ ∀ i i' j, i ≤ i' → π i' j ≤ π i j

/-- The number `PP(a, b, c)` of the plane partitions in the `a × b × c` box. -/
@[book "def:lgv-plane-partition"]
noncomputable def ppCountBook (a b c : ℕ) : ℕ :=
  Nat.card {π : Fin a → Fin b → ℕ // IsPlanePartitionBook c π}

/-! ### Hankel determinants and tableaux -/

/-- The Hankel matrix of order `n` and shift `s` of a sequence `μ` is the matrix `(μ_{i+j+s})` with
`0 ≤ i, j ≤ n - 1`, and its determinant is a Hankel determinant.

In Lean: the matrix indexed by `Fin n`. -/
@[book "def:lgv-hankel-determinant"]
def hankelBook (μ : ℕ → R) (n s : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => μ (i + j + s)

/-- For all `n ≥ 1`, `det (C_{i+j}) = 1` and `det (C_{i+j+1}) = 1`.

In Lean: the cases `n = 1, 2, 3`, by computation with `Matrix.det_fin_two` and
`Matrix.det_fin_three`.

Partial: The case of a general `n` is left out. -/
theorem catalan_hankel_book :
    ∀ s ∈ ({0, 1} : Finset ℕ),
      (hankelBook (fun m => (catalan m : ℤ)) 1 s).det = 1 ∧
      (hankelBook (fun m => (catalan m : ℤ)) 2 s).det = 1 ∧
      (hankelBook (fun m => (catalan m : ℤ)) 3 s).det = 1 := by
  have c3 : catalan 3 = 5 := catalan_three
  have c4 : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
  have c5 : catalan 5 = 42 := by rw [catalan_eq_centralBinom_div]; decide
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;>
    simp [hankelBook, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.det_unique,
      catalan_zero, catalan_one, catalan_two, c3, c4, c5]

/-- Let `λ` be a partition and `n ≥ 1`. A semistandard tableau of shape `λ` with entries at most
`n` fills the cells of the Young diagram of `λ` with numbers in `{1, …, n}` that increase weakly
along each row and strictly down each column.

In Lean: a semistandard Young tableau `T` of Mathlib whose entries in the diagram lie in
`{1, …, n}`. -/
@[book "def:lgv-semistandard-tableau"]
def IsBoundedTableauBook {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (n : ℕ) : Prop :=
  ∀ i j, (i, j) ∈ μ → 1 ≤ T i j ∧ T i j ≤ n

/-! ### Lozenge tilings -/

/-- The unit triangles. With `e_1 + e_2 + e_3 = 0`, the point `u e_1 + v e_2` has the coordinates
`(u, v)`, and the lines parallel to `e_3` join `(u, v)` to `(u + 1, v + 1)`. So the diagonal from
`(u, v)` to `(u + 1, v + 1)` cuts the cell with the corner `(u, v)` into two unit triangles,
`(u, v, false)` below it and `(u, v, true)` above it. -/
abbrev UnitTriangleBook : Type := ℤ × ℤ × Bool

/-- The corners of a unit triangle, in the coordinates `(u, v)` of `u e_1 + v e_2`. -/
def triangleCornersBook : UnitTriangleBook → Finset (ℤ × ℤ)
  | (u, v, false) => {(u, v), (u + 1, v), (u + 1, v + 1)}
  | (u, v, true) => {(u, v), (u, v + 1), (u + 1, v + 1)}

/-- A lozenge is the union of two unit triangles with a common side.

In Lean: a set of two unit triangles with two common corners. -/
@[book "def:lgv-lozenge-tiling"]
def IsLozengeBook (L : Finset UnitTriangleBook) : Prop :=
  ∃ s t, s ≠ t ∧ L = {s, t} ∧ (triangleCornersBook s ∩ triangleCornersBook t).card = 2

/-- The lines in the plane parallel to `e_1`, `e_2` and `e_3` through the points `u e_1 + v e_2`
with `u, v ∈ ℤ` cut the plane into unit triangles. A lozenge is the union of two unit triangles with
a common side. A lozenge tiling of a region is a set of lozenges that cover the region and have no
common interior points.

In Lean: a region is a set `R` of unit triangles, and a tiling is a set of lozenges in `R` such that
each triangle of `R` lies in exactly one of them. -/
@[book "def:lgv-lozenge-tiling"]
def IsLozengeTilingBook (R : Set UnitTriangleBook) (T : Set (Finset UnitTriangleBook)) : Prop :=
  (∀ L ∈ T, IsLozengeBook L ∧ ∀ t ∈ L, t ∈ R) ∧ ∀ t ∈ R, ∃! L, L ∈ T ∧ t ∈ L

end Math3.D2
