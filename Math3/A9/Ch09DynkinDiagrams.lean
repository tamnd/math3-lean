/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Math3.Core

/-!
# A9 Chapter 9: Dynkin diagrams and the classification

The statements of Chapter 9 of A9 Lie Algebras, for a root pairing `P : RootPairing ι R M N` as
in Chapter 7 with a base `b : P.Base`. The simple roots are the `P.root i` with `i ∈ b.support`.
Mathlib's Cartan matrix `b.cartanMatrix` has the entries `b.cartanMatrix i j = ⟨α_i, α_j⟩`, the
value of `α_i` at the coroot of `α_j`, as in the book.

Mathlib's Lie algebra `Matrix.ToLieAlgebra R A` of an integer matrix `A` uses the relations
`[h_i, e_j] = A i j e_j`, so the book's algebra `L(C)` is `Matrix.ToLieAlgebra ℂ Cᵀ`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open RootPairing

section RootPairing

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The Cartan matrix `C = (c_ij)` of a base, with `c_ij = ⟨α_i, α_j⟩`.

In Lean: Mathlib's `RootPairing.Base.cartanMatrix`. -/
@[book "def:dynk-cartan-matrix"]
noncomputable abbrev dynkCartanMatrix {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) : Matrix b.support b.support ℤ :=
  b.cartanMatrix

/-- **Theorem (the Cartan matrix determines the root system).** If two bases `b` and `b₂` of
reduced root systems have the same Cartan matrix along a bijection `e` of the simple roots, then
the root systems are isomorphic. That the isomorphism is the linear map with `α_i ↦ α'_{e i}` is
not stated.

In Lean: Mathlib's `RootPairing.Base.equivOfCartanMatrixEq`. -/
@[book "thm:dynk-cartan-determines"]
theorem dynk_cartan_determines [Finite ι] {P : RootPairing ι R M N} [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {ι₂ M₂ N₂ : Type*} [Finite ι₂]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {P₂ : RootPairing ι₂ R M₂ N₂} [P₂.IsRootSystem] [P₂.IsCrystallographic] [P₂.IsReduced]
    (b₂ : P₂.Base) (e : b.support ≃ b₂.support)
    (he : ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j) :
    Nonempty (P.Equiv P₂) :=
  ⟨b.equivOfCartanMatrixEq b₂ e he⟩

/-- **Proposition (determinants of Cartan matrices), in part.** A Cartan matrix has a positive
determinant, and the Cartan matrices of the types `E₆`, `E₇`, `E₈`, `F₄` and `G₂` have the
determinants `3`, `2`, `1`, `1` and `1`. The positive principal minors and the determinants of the
types `A_n` to `D_n` are not stated.

In Lean: Mathlib's `Matrix.IsFiniteCartan.det_pos` and `CartanMatrix.E₆_det` and its
companions. -/
@[book "prop:dynk-det"]
theorem dynk_det [Finite ι] [DecidableEq ι] {P : RootPairing ι R M N} [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) :
    0 < b.cartanMatrix.det ∧ (CartanMatrix.E 6).det = 3 ∧ (CartanMatrix.E 7).det = 2 ∧
      (CartanMatrix.E 8).det = 1 ∧ CartanMatrix.F₄.det = 1 ∧ CartanMatrix.G₂.det = 1 :=
  ⟨b.cartanMatrix_isFiniteCartan.det_pos, CartanMatrix.E₆_det, CartanMatrix.E₇_det,
    CartanMatrix.E₈_det, CartanMatrix.F₄_det, CartanMatrix.G₂_det⟩

/-- The Coxeter graph of a base: the vertices `i` and `j ≠ i` are joined by `c_ij c_ji` edges.
The entry `(i, j)` of this matrix is the number of edges between `i` and `j`. -/
@[book "def:dynk-coxeter-graph"]
noncomputable def dynkCoxeterGraph [DecidableEq ι] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) : Matrix b.support b.support ℕ :=
  Matrix.of fun i j => if i = j then 0 else (b.cartanMatrix i j * b.cartanMatrix j i).toNat

/-- The Dynkin diagram of a base: the Coxeter graph, with an arrow from `i` to `j` on a double
or a triple edge when `α_i` is the longer root. This is the case exactly when `c_ij < -1`. -/
@[book "def:dynk-diagram"]
noncomputable def dynkDiagram [DecidableEq ι] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) : Matrix b.support b.support ℕ × (b.support → b.support → Prop) :=
  (dynkCoxeterGraph b, fun i j => b.cartanMatrix i j < -1)

/-- **Proposition (connected diagrams), in part.** The Cartan matrix of a base of an irreducible
root system is indecomposable, so its Dynkin diagram is connected. The converse and the
components of the diagram of a reducible system are not stated.

In Lean: Mathlib's `RootPairing.Base.cartanMatrix_isIndecomposable`. -/
@[book "prop:dynk-connected"]
theorem dynk_connected [Finite ι] {P : RootPairing ι R M N} [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) :
    b.cartanMatrix.IsIndecomposable :=
  b.cartanMatrix_isIndecomposable

/-- The highest root of a base: the positive root `θ` of the largest height. This predicate says
that the root `P.root i` is such a root. -/
@[book "def:dynk-highest-root"]
def DynkIsHighestRoot {P : RootPairing ι R M N} (b : P.Base) (i : ι) : Prop :=
  b.IsPos i ∧ ∀ j, b.IsPos j → b.height j ≤ b.height i

end RootPairing

/-- An admissible set: a finite linearly independent set `U` of unit vectors in a Euclidean space
such that `(u, v)` is `0`, `-1/2`, `-√2/2` or `-√3/2` for all `u ≠ v` in `U`. -/
@[book "def:dynk-admissible"]
def DynkAdmissible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Finset E) :
    Prop :=
  LinearIndependent ℝ ((↑) : U → E) ∧ (∀ u ∈ U, ‖u‖ = 1) ∧
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      inner ℝ u v ∈ ({0, -1 / 2, -Real.sqrt 2 / 2, -Real.sqrt 3 / 2} : Set ℝ)

/-- The Lie algebra `L(C)` over `ℂ` with the generators `e_i`, `f_i`, `h_i` and the Serre
relations of the Cartan matrix `C`.

In Lean: Mathlib's `Matrix.ToLieAlgebra ℂ Cᵀ`, the quotient of the free Lie algebra by the ideal
`CartanMatrix.Relations.toIdeal ℂ Cᵀ` of the relations. -/
@[book "def:dynk-serre-relations"]
abbrev dynkSerreAlgebra {B : Type*} [DecidableEq B] (C : Matrix B B ℤ) : Type _ :=
  Matrix.ToLieAlgebra ℂ C.transpose

/-- The five exceptional Lie algebras `𝔤₂`, `𝔣₄`, `𝔢₆`, `𝔢₇` and `𝔢₈`: the algebras `L(C)` of
the Cartan matrices of the types `G₂`, `F₄`, `E₆`, `E₇` and `E₈`. That they are the simple
algebras of these types is not stated.

In Lean: Mathlib's `LieAlgebra.g₂ ℂ` and its companions. -/
@[book "def:dynk-exceptional"]
def dynkExceptional : Fin 5 → Type :=
  ![LieAlgebra.g₂ ℂ, LieAlgebra.f₄ ℂ, LieAlgebra.e₆ ℂ, LieAlgebra.e₇ ℂ, LieAlgebra.e₈ ℂ]

end Math3.A9
