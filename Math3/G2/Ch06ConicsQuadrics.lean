/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Math3.Core

/-!
# G2 Chapter 6: Conics and quadrics

The definitions of Chapter 6 of G2 Classical Geometry. A conic is the polynomial
`q(x) = xᵀ A x + 2 bᵀ x + c` with a symmetric matrix `A ≠ 0`, stored as the structure `Conic`
of its coefficients, and `Conic.eval` is the value `q(x)`. A quadric is the same in three
variables. A line of `ℝ³` is an affine subspace of dimension `1`.

Not stated: the two-focus definitions (`thm:cnq-two-foci`), Dandelin's theorem
(`thm:cnq-dandelin`), the reflective property (`prop:cnq-reflective`), the determinant test for
degenerate conics (`prop:cnq-degenerate-det`), the Euclidean and affine normal forms and the
invariants (`thm:cnq-euclidean-normal-form`, `prop:cnq-invariants`,
`thm:cnq-affine-classification`, `cor:cnq-ellipse-image-circle`), the classification of the
quadrics (`thm:cnq-quadric-classification`), the two rulings (`thm:cnq-rulings`), the tangent line
(`prop:cnq-tangent`), the lines in a conic (`lem:cnq-line-in-conic`), the conic through five points
(`thm:cnq-five-points`) and the pencil through four points (`prop:cnq-pencil`). They need the
diagonal form of a symmetric matrix under a rotation, Sylvester's law of inertia, the factors of
a polynomial of degree `2` and the linear algebra of the six coefficients, and they are left for a
later pass.
-/

namespace Math3.G2

open Module Matrix

local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

local notation "𝔼³" => EuclideanSpace ℝ (Fin 3)

/-! ### Conics by focus and directrix -/

/-- The conic with the focus `F`, the directrix `d` and the eccentricity `e`: the points `P` with
`|PF| = e · dist(P, d)`. -/
@[book "def:cnq-conic-focus"]
def focusConic (F : 𝔼²) (d : AffineSubspace ℝ 𝔼²) (e : ℝ) : Set 𝔼² :=
  {P | dist P F = e * Metric.infDist P d}

/-- The three types of a conic. -/
inductive ConicType
  | ellipse
  | parabola
  | hyperbola

/-- The type of the conic with the eccentricity `e`: an ellipse when `e < 1`, a parabola when
`e = 1` and a hyperbola when `e > 1`. -/
@[book "def:cnq-eccentricity"]
noncomputable def conicType (e : ℝ) : ConicType :=
  if e < 1 then .ellipse else if e = 1 then .parabola else .hyperbola

/-! ### The matrix of a conic -/

/-- A conic `q(x) = xᵀ A x + 2 bᵀ x + c`, with a symmetric matrix `A ≠ 0`. -/
structure Conic where
  /-- The quadratic part. -/
  A : Matrix (Fin 2) (Fin 2) ℝ
  /-- The linear part. -/
  b : Fin 2 → ℝ
  /-- The constant. -/
  c : ℝ
  isSymm : A.IsSymm
  ne_zero : A ≠ 0

namespace Conic

/-- The value `q(x) = xᵀ A x + 2 bᵀ x + c`. -/
def eval (q : Conic) (x : Fin 2 → ℝ) : ℝ :=
  x ⬝ᵥ (q.A *ᵥ x) + 2 * (q.b ⬝ᵥ x) + q.c

/-- The matrix `Â` of a conic, with the blocks `A`, `b`, `bᵀ` and `c`. -/
@[book "def:cnq-conic-matrix"]
def matrix (q : Conic) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.A 0 0, q.A 0 1, q.b 0; q.A 1 0, q.A 1 1, q.b 1; q.b 0, q.b 1, q.c]

/-- The value of `q` with the complex variables `z`. -/
def evalC (q : Conic) (z : Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ j, (q.A i j : ℂ) * z i * z j + 2 * ∑ i, (q.b i : ℂ) * z i + q.c

/-- A conic is degenerate if it is the product `ℓ₁ ℓ₂` of two polynomials of degree `1` with
complex coefficients. -/
@[book "def:cnq-degenerate"]
def IsDegenerate (q : Conic) : Prop :=
  ∃ (l m : Fin 2 → ℂ) (l₀ m₀ : ℂ), l ≠ 0 ∧ m ≠ 0 ∧
    ∀ z, q.evalC z = (∑ i, l i * z i + l₀) * (∑ i, m i * z i + m₀)

/-- The line through `P` with the direction `v ≠ 0` is a tangent line of `q` at `P` if the
coefficient `β = vᵀ (A P + b)` of `q (P + t v) = α t² + 2 β t + q(P)` is `0`. -/
@[book "def:cnq-tangent"]
def IsTangent (q : Conic) (P v : Fin 2 → ℝ) : Prop :=
  v ≠ 0 ∧ v ⬝ᵥ (q.A *ᵥ P + q.b) = 0

end Conic

/-- The pencil of conics spanned by `q₁` and `q₂`: the polynomials `s q₁ + t q₂` with
`(s, t) ≠ (0, 0)`. -/
@[book "def:cnq-pencil"]
def pencil (q₁ q₂ : (Fin 2 → ℝ) → ℝ) : Set ((Fin 2 → ℝ) → ℝ) :=
  {q | ∃ s t : ℝ, (s, t) ≠ (0, 0) ∧ q = s • q₁ + t • q₂}

/-! ### Quadrics -/

/-- A quadric `q(x) = xᵀ A x + 2 bᵀ x + c` in three variables, with a symmetric matrix `A ≠ 0`.
-/
@[book "def:cnq-quadric"]
structure Quadric where
  /-- The quadratic part. -/
  A : Matrix (Fin 3) (Fin 3) ℝ
  /-- The linear part. -/
  b : Fin 3 → ℝ
  /-- The constant. -/
  c : ℝ
  isSymm : A.IsSymm
  ne_zero : A ≠ 0

namespace Quadric

/-- The value `q(x) = xᵀ A x + 2 bᵀ x + c`. -/
def eval (q : Quadric) (x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (q.A *ᵥ x) + 2 * (q.b ⬝ᵥ x) + q.c

/-- The `4 × 4` matrix `Â` of a quadric, with the blocks `A`, `b`, `bᵀ` and `c`. -/
def matrix (q : Quadric) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ :=
  Matrix.fromBlocks q.A (Matrix.replicateCol Unit q.b) (Matrix.replicateRow Unit q.b)
    fun _ _ => q.c

/-- The set `Z(q)` of the points of a quadric. -/
def zeros (q : Quadric) : Set (Fin 3 → ℝ) :=
  {x | q.eval x = 0}

end Quadric

/-- A ruling of a surface `S`: a family `R` of lines in `S` such that each point of `S` lies on
exactly one line of the family. -/
@[book "def:cnq-ruling"]
def IsRuling (S : Set 𝔼³) (R : Set (AffineSubspace ℝ 𝔼³)) : Prop :=
  (∀ l ∈ R, finrank ℝ l.direction = 1 ∧ (l : Set 𝔼³) ⊆ S) ∧
    ∀ x ∈ S, ∃! l : AffineSubspace ℝ 𝔼³, l ∈ R ∧ x ∈ l

end Math3.G2
