/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty
import Math3.Core

/-!
# A6 Chapter 8: Tensor, symmetric and exterior algebras

This module states and proves results of Chapter 8 of the volume A6.

* Tensor powers of free modules, the tensor algebra, the free algebra and the universal
  property of the tensor algebra.
* The symmetric algebra and polynomial rings, the exterior algebra and its basis.
* Determinants, the adjugate, Cayley-Hamilton, and onto endomorphisms of finitely generated
  modules.
* Fitting ideals, Clifford algebras and the quaternions.

Not stated here: the formula on the top exterior power in `prop:talg-det-top`, the rank of
`S^k(M)` in `thm:talg-polynomials`, the ranks of `Λ^k(M)` in `thm:talg-exterior-basis`, the
basis of products `e_S` in `thm:talg-clifford-dimension`, and the rows of the chapter that the
sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Function Module TensorProduct PiTensorProduct

section TensorAlgebras

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Lemma.** Let `M` be free with the basis `e_1, ..., e_n`. Then `T^k(M)` is free with the
basis of the `n^k` tensors `e_{i_1} ⊗ ... ⊗ e_{i_k}`, one for each sequence
`(i_1, ..., i_k)` of numbers in `{1, ..., n}`.

In Lean: `Basis.piTensorProduct` on the tensor power `⨂[R]^k M`, indexed by the maps
`Fin k → Fin n`. -/
@[book "lem:talg-words"]
theorem words_book {n : ℕ} (b : Basis (Fin n) R M) (k : ℕ) :
    ∃ B : Basis (Fin k → Fin n) R (⨂[R]^k M), (∀ p, B p = ⨂ₜ[R] i, b (p i)) ∧
      Fintype.card (Fin k → Fin n) = n ^ k :=
  ⟨Basis.piTensorProduct fun _ => b, fun p => Basis.piTensorProduct_apply _ p, by simp⟩

/-- **Definition.** Let `M` be a module. The tensor algebra of `M` is the direct sum
`T(M) = ⨁_{k ≥ 0} T^k(M) = R ⊕ M ⊕ (M ⊗ M) ⊕ ...`, with the product that writes one tensor
after the other. The elements of `T^k(M)` are homogeneous of degree `k`.

In Lean: the Mathlib type `TensorAlgebra R M`; `TensorAlgebra.equivDirectSum` is its
isomorphism with `⨁ k, ⨂[R]^k M`. -/
@[book "def:talg-tensor-algebra"]
abbrev TensorAlgebraBook (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Type _ :=
  TensorAlgebra R M

/-- **Definition.** Let `X` be a set. The free algebra `R⟨X⟩` is the free `R`-module with a
basis of all words `x_1 x_2 ... x_k` in letters `x_i ∈ X`, with `k ≥ 0`. The empty word is
`1`. The product of two words writes them one after the other, and it extends to `R⟨X⟩` by
bilinearity.

In Lean: the Mathlib type `FreeAlgebra R X`, with the basis `FreeAlgebra.basisFreeMonoid` of
the words, the elements of `FreeMonoid X`. -/
@[book "def:talg-free-algebra"]
abbrev FreeAlgebraBook (R : Type*) [CommRing R] (X : Type*) : Type _ :=
  FreeAlgebra R X

/-- **Theorem.** Let `M` be a module, `A` an `R`-algebra, and `f : M → A` a linear map. There
is exactly one homomorphism of `R`-algebras `F : T(M) → A` with `F(x) = f(x)` for each
`x ∈ M`. It is `F(x_1 ⊗ ... ⊗ x_k) = f(x_1) f(x_2) ... f(x_k)`.

In Lean: `TensorAlgebra.lift`. A word `x_1 ⊗ ... ⊗ x_k` is the product of the list of the
`ι x_i`, and the formula on it follows from `map_mul` by induction on the list. -/
@[book "thm:talg-universal"]
theorem universal_algebra_book {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] A) :
    (∃! F : TensorAlgebraBook R M →ₐ[R] A, ∀ x, F (TensorAlgebra.ι R x) = f x) ∧
    ∀ F : TensorAlgebraBook R M →ₐ[R] A, (∀ x, F (TensorAlgebra.ι R x) = f x) →
      ∀ l : List M, F (l.map (TensorAlgebra.ι R)).prod = (l.map f).prod := by
  refine ⟨⟨TensorAlgebra.lift R f, TensorAlgebra.lift_ι_apply f, fun F hF =>
    TensorAlgebra.hom_ext (LinearMap.ext fun x => by simp [hF])⟩, fun F hF l => ?_⟩
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, map_mul, hF, ih]

/-- **Definition.** The symmetric algebra of a module `M` is `S(M) = T(M)/I`. We write
`x_1 x_2 ... x_k` for the class of `x_1 ⊗ ... ⊗ x_k`. The degree `k` part is
`S^k(M) = T^k(M)/I_k`.

In Lean: the Mathlib type `SymmetricAlgebra R M`, the quotient of `TensorAlgebra R M` by the
relations `xy = yx`.

Partial: The grading by the parts `S^k(M)` is left out. -/
@[book "def:talg-symmetric-algebra"]
abbrev SymmetricAlgebraBook (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Type _ :=
  SymmetricAlgebra R M

/-- **Theorem.** 1. Let `A` be a commutative `R`-algebra and `f : M → A` a linear map. There
is exactly one homomorphism of algebras `S(M) → A` that agrees with `f` on `M`. 2. Let `M` be
free with the basis `e_1, ..., e_n`. Then `S(M) ≅ R[x_1, ..., x_n]`, with `e_i ↦ x_i`.

In Lean: by `SymmetricAlgebra.lift` and `SymmetricAlgebra.equivMvPolynomial`, for a basis with any
index type.

Partial: The rank of `S^k(M)` is left out. -/
@[book "thm:talg-polynomials"]
theorem polynomials_book :
    (∀ {A : Type*} [CommRing A] [Algebra R A] (f : M →ₗ[R] A),
      ∃! F : SymmetricAlgebraBook R M →ₐ[R] A, ∀ x, F (SymmetricAlgebra.ι R M x) = f x) ∧
    ∀ {κ : Type*} (b : Basis κ R M), ∃ e : SymmetricAlgebraBook R M ≃ₐ[R] MvPolynomial κ R,
      ∀ i, e (SymmetricAlgebra.ι R M (b i)) = MvPolynomial.X i :=
  ⟨fun f => ⟨SymmetricAlgebra.lift f, SymmetricAlgebra.lift_ι_apply f, fun F hF =>
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by simp [hF])⟩,
    fun b => ⟨SymmetricAlgebra.equivMvPolynomial b,
      SymmetricAlgebra.equivMvPolynomial_ι_apply b⟩⟩

/-- **Definition.** The exterior algebra of a module `M` is `Λ(M) = T(M)/J`. We write
`x_1 ∧ ... ∧ x_k` for the class of `x_1 ⊗ ... ⊗ x_k`. The degree `k` part is the exterior
power `Λ^k(M) = T^k(M)/J_k`.

In Lean: the Mathlib type `ExteriorAlgebra R M`; its degree `k` part is `⋀[R]^k M`. -/
@[book "def:talg-exterior-algebra"]
abbrev ExteriorAlgebraBook (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Type _ :=
  ExteriorAlgebra R M

/-- **Theorem.** Let `M` be free with the basis `e_1, ..., e_n`. For a subset
`S = {s_1 < ... < s_k}`, put `e_S = e_{s_1} ∧ ... ∧ e_{s_k}`. Then `Λ^k(M)` is free with the
basis of the `e_S` with `|S| = k`, and `Λ(M)` has rank `2^n`.

In Lean: the basis is `Module.Basis.exteriorPower`, indexed by the finite sets of size `k`, and the
rank of `Λ(M)` comes from `Module.Basis.ExteriorAlgebra`.

Partial: The rank `C(n, k)` of `Λ^k(M)` is left out. -/
@[book "thm:talg-exterior-basis"]
theorem exterior_basis_book {I : Type*} [LinearOrder I] (b : Basis I R M) :
    (∀ k : ℕ, ∃ B : Basis (Set.powersetCard I k) R (⋀[R]^k M),
      ∀ s, B s = exteriorPower.ιMulti_family R k b s) ∧
    ∀ [Nontrivial R] [Fintype I], finrank R (ExteriorAlgebraBook R M) = 2 ^ Fintype.card I := by
  refine ⟨fun k => ⟨b.exteriorPower k, fun s => by simp⟩, ?_⟩
  intro _ _
  rw [finrank_eq_card_basis b.ExteriorAlgebra, Fintype.card_finset]

end TensorAlgebras

section Matrices

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Proposition.** For each `n × n` matrix `A` over `R`,
`Ae_1 ∧ ... ∧ Ae_n = (det A) e_1 ∧ ... ∧ e_n`. So `det(AB) = det A det B`.

In Lean: partial. Only the product rule, `Matrix.det_mul`. -/
theorem det_top_book (A B : Matrix n n R) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-- **Proposition.** For each `n × n` matrix `A` over a commutative ring `R`,
`A adj(A) = adj(A) A = (det A) I`.

In Lean: `Matrix.mul_adjugate` and `Matrix.adjugate_mul`. -/
@[book "prop:talg-adjugate"]
theorem adjugate_book (A : Matrix n n R) :
    A * A.adjugate = A.det • (1 : Matrix n n R) ∧ A.adjugate * A = A.det • (1 : Matrix n n R) :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

/-- **Proposition.** An `n × n` matrix `A` over `R` is invertible exactly when `det A` is a
unit of `R`. Then `A⁻¹ = (det A)⁻¹ adj(A)`.

In Lean: `Matrix.isUnit_iff_isUnit_det` and `Matrix.inv_def`, with `Ring.inverse` for the
inverse of `det A`. -/
@[book "prop:talg-det-unit"]
theorem det_unit_book (A : Matrix n n R) :
    (IsUnit A ↔ IsUnit A.det) ∧ A⁻¹ = Ring.inverse A.det • A.adjugate :=
  ⟨Matrix.isUnit_iff_isUnit_det A, Matrix.inv_def A⟩

/-- **Theorem (Cayley-Hamilton).** Let `A` be an `n × n` matrix over `R`, with characteristic
polynomial `χ_A`. Then `χ_A(A) = 0`.

In Lean: `Matrix.aeval_self_charpoly`. -/
@[book "thm:talg-cayley-hamilton"]
theorem cayley_hamilton_book (A : Matrix n n R) : Polynomial.aeval A A.charpoly = 0 :=
  Matrix.aeval_self_charpoly A

end Matrices

section Modules

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Proposition.** Let `M` be a finitely generated `R`-module and `f : M → M` an `R`-linear
map that is onto. Then `f` is injective, so it is an isomorphism.

In Lean: `OrzechProperty.injective_of_surjective_endomorphism`; each commutative ring has the
Orzech property. -/
@[book "prop:talg-surjective-injective"]
theorem surjective_injective_book [Module.Finite R M] (f : M →ₗ[R] M) (hf : Surjective f) :
    Bijective f :=
  ⟨OrzechProperty.injective_of_surjective_endomorphism f hf, hf⟩

/-- **Definition.** Let `M` be generated by `m_1, ..., m_n`, with the module of relations
`K`. For `0 ≤ j < n`, the Fitting ideal `Fitt_j(M)` is the ideal generated by the
`(n - j) × (n - j)` minors of all the `n × p` matrices whose columns are in `K`, for all `p`.
For `j ≥ n`, put `Fitt_j(M) = R`.

In Lean: a column `c` is in `K` when `∑ i, c_i m_i = 0`. A minor is the determinant of a submatrix;
a choice of rows or columns with a repeat gives `0`, which does not change the ideal. Mathlib has no
Fitting ideals.

Partial: The chain `Fitt_0(M) ⊆ Fitt_1(M) ⊆ ...` is left out. -/
@[book "def:talg-fitting-ideal"]
def FittingIdealBook {n : ℕ} (m : Fin n → M) (j : ℕ) : Ideal R :=
  if n ≤ j then ⊤ else
    Ideal.span {d | ∃ (p : ℕ) (A : Matrix (Fin n) (Fin p) R) (rows : Fin (n - j) → Fin n)
      (cols : Fin (n - j) → Fin p), (∀ c, ∑ i, A i c • m i = 0) ∧
        d = (A.submatrix rows cols).det}

/-- **Definition.** The Clifford algebra of `(V, q)` is `Cl(V, q) = T(V)/J_q`, where `J_q`
is the ideal generated by the `v ⊗ v - q(v) · 1` for `v ∈ V`. So `v^2 = q(v)` in
`Cl(V, q)`.

In Lean: the Mathlib type `CliffordAlgebra Q`; the rule `v^2 = q(v)` is
`CliffordAlgebra.ι_sq_scalar`. -/
@[book "def:talg-clifford-algebra"]
abbrev CliffordAlgebraBook (Q : QuadraticForm R M) : Type _ :=
  CliffordAlgebra Q

end Modules

/-- **Proposition.** Let `q(x, y) = -x^2 - y^2` on `ℝ^2`. The map `e_1 ↦ i`, `e_2 ↦ j`
extends to an isomorphism `Cl(ℝ^2, q) ≅ ℍ`, with `e_1 e_2 ↦ k`.

In Lean: `CliffordAlgebraQuaternion.equiv` with `c₁ = c₂ = -1`; the quaternions `ℍ` are
`QuaternionAlgebra ℝ (-1) 0 (-1)`. -/
@[book "prop:talg-clifford-quaternions"]
theorem clifford_quaternions_book :
    ∃ e : CliffordAlgebraBook (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1)) ≃ₐ[ℝ]
      QuaternionAlgebra ℝ (-1) 0 (-1),
      e (CliffordAlgebra.ι _ (1, 0)) = ⟨0, 1, 0, 0⟩ ∧
      e (CliffordAlgebra.ι _ (0, 1)) = ⟨0, 0, 1, 0⟩ ∧
      e (CliffordAlgebra.ι _ (1, 0) * CliffordAlgebra.ι _ (0, 1)) = ⟨0, 0, 0, 1⟩ := by
  refine ⟨CliffordAlgebraQuaternion.equiv, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [map_mul]
    simp only [CliffordAlgebraQuaternion.equiv_apply, CliffordAlgebraQuaternion.toQuaternion_ι]
    ext <;> simp

/-- **Theorem.** Let `e_1, ..., e_n` be an orthogonal basis of `(V, q)`. Then the `2^n`
products `e_S` form a basis of `Cl(V, q)`. If `1 + 1 ≠ 0` in `F`, each `(V, q)` has an
orthogonal basis, so `dim Cl(V, q) = 2^(dim V)`.

In Lean: the dimension when `2 ≠ 0`, by the linear isomorphism `CliffordAlgebra.equivExterior` with
the exterior algebra and its basis `Module.Basis.ExteriorAlgebra`.

Partial: The basis of the products `e_S` is left out. -/
@[book "thm:talg-clifford-dimension"]
theorem clifford_dimension_book {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Q : QuadraticForm F V) (h2 : (2 : F) ≠ 0) :
    finrank F (CliffordAlgebraBook Q) = 2 ^ finrank F V := by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  rw [(CliffordAlgebra.equivExterior Q).finrank_eq,
    finrank_eq_card_basis (Module.finBasis F V).ExteriorAlgebra, Fintype.card_finset,
    Fintype.card_fin]

end Math3.A6
