/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Math3.Core

/-!
# A2 Chapter 10: bilinear and quadratic forms

This module states and proves the results of Chapter 10 of the volume A2.

* Bilinear forms, symmetric and skew-symmetric forms, the matrix of a form in a basis, congruent
  matrices, the radical and nondegenerate forms.
* Orthogonal bases for a symmetric form when `1 + 1 ≠ 0`.
* Quadratic forms over a field, with their link to Mathlib's `QuadraticForm`, and polarization.
* The signature of a real symmetric form, and Sylvester's law of inertia for a real quadratic
  form.
* Alternating forms and symplectic bases.
* Hermitian forms.

The matrix form of the theorem on orthogonal bases, the real classification up to congruence,
the existence of symplectic bases and Sylvester's law for Hermitian forms are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ### Bilinear forms and their matrices -/

/-- Let `V` be a vector space over a field `F`. A bilinear form on `V` is a map
`B : V × V → F` that is linear in each slot when the other slot is fixed. It is symmetric when
`B(u, v) = B(v, u)` and skew-symmetric when `B(u, v) = -B(v, u)`, for all `u` and `v`.

In Lean: this is Mathlib's `LinearMap.BilinForm F V`, the linear maps from `V` to the linear
maps from `V` to `F`. The symmetric and the skew-symmetric forms are `FormSymmetric` and
`FormSkew`. -/
@[book "def:form-bilinear"]
abbrev FormBilinear (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  LinearMap.BilinForm F V

/-- A bilinear form `B` is symmetric when `B(u, v) = B(v, u)` for all `u` and `v`. By
`formSymmetric_iff`, this is Mathlib's `LinearMap.BilinForm.IsSymm`. -/
@[book "def:form-bilinear"]
def FormSymmetric (B : FormBilinear F V) : Prop :=
  ∀ u v : V, B u v = B v u

/-- A bilinear form `B` is skew-symmetric when `B(u, v) = -B(v, u)` for all `u` and `v`. -/
def FormSkew (B : FormBilinear F V) : Prop :=
  ∀ u v : V, B u v = -B v u

theorem formSymmetric_iff (B : FormBilinear F V) : FormSymmetric B ↔ B.IsSymm :=
  LinearMap.BilinForm.isSymm_def.symm

/-- Let `v_1, ..., v_n` be a basis of `V`. The matrix of the form `B` in this basis is the
`n × n` matrix `A` with the entries `a_ij = B(v_i, v_j)`.

In Lean: by `formMatrix_eq`, this is Mathlib's `LinearMap.BilinForm.toMatrix`. -/
@[book "def:form-matrix"]
noncomputable def formMatrix {n : Type*} (b : Basis n F V) (B : FormBilinear F V) : Matrix n n F :=
  Matrix.of fun i j => B (b i) (b j)

theorem formMatrix_eq {n : Type*} [Fintype n] [DecidableEq n] (b : Basis n F V)
    (B : FormBilinear F V) : formMatrix b B = LinearMap.BilinForm.toMatrix b B := by
  ext i j
  simp [formMatrix]

/-- Two `n × n` matrices `A` and `A'` over `F` are congruent when `A' = PᵀAP` for an invertible
matrix `P`.

In Lean: the matrix `P` is invertible when its determinant is a unit. -/
@[book "def:form-congruent"]
def FormCongruent {n : Type*} [Fintype n] [DecidableEq n] (A A' : Matrix n n F) : Prop :=
  ∃ P : Matrix n n F, IsUnit P.det ∧ A' = P.transpose * A * P

/-- The radical of a form `B` is the subspace `rad B` of the vectors `u` with `B(u, v) = 0` for
every `v` in `V`. The form is nondegenerate when `rad B = 0`.

In Lean: the radical is the kernel of `B`, seen as a linear map from `V` to the linear maps from
`V` to `F`. By `mem_formRadical`, it holds the vectors of the book. The definition does not need
the form to be symmetric or skew-symmetric. -/
@[book "def:form-nondegenerate"]
def formRadical (B : FormBilinear F V) : Submodule F V :=
  LinearMap.ker B

theorem mem_formRadical (B : FormBilinear F V) (u : V) :
    u ∈ formRadical B ↔ ∀ v : V, B u v = 0 := by
  rw [formRadical, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

/-- A form `B` is nondegenerate when its radical is `0`. By `formNondegenerate_iff`, this says
that only `u = 0` has `B(u, v) = 0` for every `v`. -/
@[book "def:form-nondegenerate"]
def FormNondegenerate (B : FormBilinear F V) : Prop :=
  formRadical B = ⊥

theorem formNondegenerate_iff (B : FormBilinear F V) :
    FormNondegenerate B ↔ ∀ u : V, (∀ v : V, B u v = 0) → u = 0 := by
  rw [FormNondegenerate, Submodule.eq_bot_iff]
  simp only [mem_formRadical]

/-! ### Orthogonal bases -/

/-- Let `F` be a field with `1 + 1 ≠ 0`, and let `B` be a symmetric bilinear form on a
finite-dimensional space `V` over `F`. Then `V` has an orthogonal basis for `B`.

In Lean: the basis `v` is orthogonal when `B(v_i, v_j) = 0` for `i ≠ j`. The form in matrices,
that a symmetric matrix is congruent to a diagonal matrix, is not stated here. -/
@[book "thm:form-orthogonal-basis"]
theorem form_orthogonal_basis [FiniteDimensional F V] (h2 : (2 : F) ≠ 0) (B : FormBilinear F V)
    (hB : FormSymmetric B) :
    ∃ v : Basis (Fin (finrank F V)) F V, ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp ((formSymmetric_iff B).mp hB))
  exact ⟨v, fun i j hij => hv hij⟩

/-! ### Quadratic forms -/

/-- A quadratic form over a field `F`, on a vector space `V` over `F`, is a map `Q : V → F` such
that `Q(av) = a² Q(v)` for every `a` in `F` and `v` in `V`, and such that
`B_Q(u, v) = Q(u + v) - Q(u) - Q(v)` is a bilinear form.

In Lean: by `formQuadratic_iff`, these are the maps of Mathlib's `QuadraticForm F V`. The
equivalence of two quadratic forms is not defined here. -/
@[book "def:form-quadratic-field"]
def FormQuadratic (Q : V → F) : Prop :=
  (∀ (a : F) (v : V), Q (a • v) = a ^ 2 * Q v) ∧
    ∃ B : FormBilinear F V, ∀ u v : V, B u v = Q (u + v) - Q u - Q v

theorem formQuadratic_iff (Q : V → F) :
    FormQuadratic Q ↔ ∃ Q' : QuadraticForm F V, ⇑Q' = Q := by
  constructor
  · rintro ⟨h1, B, hB⟩
    refine ⟨{ toFun := Q
              toFun_smul := fun a v => by rw [h1, smul_eq_mul, sq]
              exists_companion' := ⟨B, fun u v => by rw [hB]; ring⟩ }, rfl⟩
  · rintro ⟨Q', rfl⟩
    exact ⟨fun a v => by rw [QuadraticMap.map_smul, smul_eq_mul, sq],
      QuadraticMap.polarBilin Q', fun u v => rfl⟩

/-- Let `1 + 1 ≠ 0` in `F`. The maps `B ↦ Q` with `Q(v) = B(v, v)` and `Q ↦ B` with
`B(u, v) = (1/2) (Q(u + v) - Q(u) - Q(v))` are inverse bijections between the symmetric bilinear
forms and the quadratic forms on `V`.

In Lean: part 1 says that a symmetric form `B` comes back from `Q(v) = B(v, v)`. Part 2 says that
for a quadratic form `Q`, the map `(1/2) (Q(u + v) - Q(u) - Q(v))` is a symmetric bilinear form
`B` with `B(v, v) = Q(v)`. -/
@[book "thm:form-polarization"]
theorem form_polarization (h2 : (2 : F) ≠ 0) :
    (∀ B : FormBilinear F V, FormSymmetric B →
      ∀ u v : V, B u v = (B (u + v) (u + v) - B u u - B v v) / 2) ∧
    (∀ Q : QuadraticForm F V, ∃ B : FormBilinear F V, FormSymmetric B ∧
      (∀ u v : V, B u v = (Q (u + v) - Q u - Q v) / 2) ∧ ∀ v : V, B v v = Q v) := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  have hpol : ∀ B : FormBilinear F V, FormSymmetric B →
      ∀ u v : V, B u v = (B (u + v) (u + v) - B u u - B v v) / 2 := by
    intro B hB u v
    simp only [map_add, LinearMap.add_apply]
    rw [hB v u]
    field_simp
    ring
  refine ⟨hpol, fun Q => ?_⟩
  have hs : FormSymmetric (QuadraticMap.associated Q) := fun u v =>
    QuadraticMap.associated_isSymm F Q u v
  refine ⟨QuadraticMap.associated Q, hs, fun u v => ?_,
    fun v => QuadraticMap.associated_eq_self_apply F Q v⟩
  rw [hpol _ hs u v, QuadraticMap.associated_eq_self_apply F Q,
    QuadraticMap.associated_eq_self_apply F Q, QuadraticMap.associated_eq_self_apply F Q]

/-! ### The signature -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Let `B` be a symmetric bilinear form on a real space of dimension `n`, with a diagonal matrix
`diag(d_1, ..., d_n)` in some orthogonal basis. Let `n_+`, `n_-` and `n_0` count the positive,
the negative and the zero numbers `d_k`. The pair `(n_+, n_-)` is the signature of `B`.

In Lean: `FormSignature B p q` says that some orthogonal basis has `p` positive and `q` negative
numbers `d_k = B(v_k, v_k)`. Sylvester's law of inertia, which says that `p` and `q` do not
depend on the basis, is `form_sylvester`, for Mathlib's quadratic forms. -/
@[book "def:form-signature"]
def FormSignature [FiniteDimensional ℝ E] (B : FormBilinear ℝ E) (p q : ℕ) : Prop :=
  ∃ v : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, i ≠ j → B (v i) (v j) = 0) ∧
    p = (Finset.univ.filter fun i => 0 < B (v i) (v i)).card ∧
    q = (Finset.univ.filter fun i => B (v i) (v i) < 0).card

/-- Sylvester's law of inertia. Let `Q` be a quadratic form on a real space `V` of dimension `n`,
and let `v_1, ..., v_n` be an orthogonal basis with `Q(v_k) = d_k`. Then `n_+` is the largest
dimension of a subspace `U` with `Q(u) > 0` for every `u ≠ 0` in `U`. In the same way `n_-` is the
largest dimension of a subspace on which `Q` is negative definite, and `n_0 = dim rad B`. So the
three numbers do not depend on the orthogonal basis.

In Lean: `Q` is Mathlib's `QuadraticForm ℝ E`, and the basis is orthogonal for the symmetric
bilinear form `QuadraticMap.associated Q` of `Q`. The radical `rad B` is Mathlib's `Q.radical`.
The proof uses Mathlib's form of the law, `QuadraticForm.sigPos_of_equiv_weightedSumSquares`. -/
@[book "thm:form-sylvester"]
theorem form_sylvester [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E)
    (v : Basis (Fin (finrank ℝ E)) ℝ E)
    (hv : (QuadraticMap.associated (R := ℝ) Q).IsOrthoᵢ v) :
    IsGreatest {r | ∃ U : Submodule ℝ E, finrank ℝ U = r ∧ (Q.restrict U).PosDef}
        {k | 0 < Q (v k)}.ncard ∧
      IsGreatest {r | ∃ U : Submodule ℝ E, finrank ℝ U = r ∧ ((-Q).restrict U).PosDef}
        {k | Q (v k) < 0}.ncard ∧
      {k | Q (v k) = 0}.ncard = finrank ℝ Q.radical := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hQ : QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ fun k => Q (v k)) :=
    ⟨Q.isometryEquivWeightedSumSquares v hv⟩
  have hp := Q.sigPos_of_equiv_weightedSumSquares hQ
  have hn := Q.sigNeg_of_equiv_weightedSumSquares hQ
  refine ⟨hp ▸ Q.sigPos_isGreatest, hn ▸ Q.sigNeg_isGreatest, ?_⟩
  have hs := Q.sigPos_add_sigNeg_add_radical
  have hc : {k | 0 < Q (v k)}.ncard + {k | Q (v k) < 0}.ncard + {k | Q (v k) = 0}.ncard =
      finrank ℝ E := by
    calc {k | 0 < Q (v k)}.ncard + {k | Q (v k) < 0}.ncard + {k | Q (v k) = 0}.ncard
    _ = {k | 0 < Q (v k)}.ncard + {k | Q (v k) ≤ 0}.ncard := by
      rw [add_assoc, add_left_cancel_iff, ← Set.ncard_union_eq]
      · congr 1
        ext
        grind
      · grind [disjoint_iff_ne]
    _ = (Set.univ : Set (Fin (finrank ℝ E))).ncard := by
      rw [← Set.ncard_union_eq]
      · congr 1
        ext
        grind [le_iff_lt_or_eq]
      · grind [disjoint_iff_ne]
    _ = finrank ℝ E := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-! ### Alternating forms -/

/-- A bilinear form `B` on `V` is alternating when `B(v, v) = 0` for every `v` in `V`.

In Lean: by `formAlternating_iff`, this is Mathlib's `LinearMap.BilinForm.IsAlt`. -/
@[book "def:form-alternating"]
def FormAlternating (B : FormBilinear F V) : Prop :=
  ∀ v : V, B v v = 0

theorem formAlternating_iff (B : FormBilinear F V) : FormAlternating B ↔ B.IsAlt :=
  Iff.rfl

/-- The position of an index in the list `e_1, ..., e_m, f_1, ..., f_m, z_1, ..., z_r`, counted
from `0`. -/
def symplecticPos {m r : ℕ} : Fin m ⊕ Fin m ⊕ Fin r → ℕ
  | Sum.inl k => k
  | Sum.inr (Sum.inl k) => m + k
  | Sum.inr (Sum.inr k) => 2 * m + k

/-- Let `B` be an alternating form on `V`. A symplectic basis for `B` is a basis
`e_1, ..., e_m, f_1, ..., f_m, z_1, ..., z_r` of `V` with `B(e_k, f_k) = 1` for each `k`, and
`B(x, y) = 0` for every other pair of basis vectors `x` and `y` with `x` listed before `y`.

In Lean: the basis is indexed by `Fin m ⊕ Fin m ⊕ Fin r`, with `e_k` at `inl k`, `f_k` at
`inr (inl k)` and `z_k` at `inr (inr k)`. The position of an index in the list is
`symplecticPos`. -/
@[book "def:form-symplectic-basis"]
def FormSymplecticBasis {m r : ℕ} (B : FormBilinear F V)
    (b : Basis (Fin m ⊕ Fin m ⊕ Fin r) F V) : Prop :=
  (∀ k : Fin m, B (b (Sum.inl k)) (b (Sum.inr (Sum.inl k))) = 1) ∧
    ∀ x y : Fin m ⊕ Fin m ⊕ Fin r, symplecticPos x < symplecticPos y →
      (∀ k : Fin m, ¬(x = Sum.inl k ∧ y = Sum.inr (Sum.inl k))) → B (b x) (b y) = 0

/-! ### Hermitian forms -/

open scoped ComplexConjugate

/-- Let `V` be a complex vector space. A Hermitian form on `V` is a map `H : V × V → ℂ` that is
linear in the second slot and has `H(v, u) = conj H(u, v)` for all `u` and `v`.

In Lean: by `formHermitian_of_isSymm`, a sesquilinear form of Mathlib with `IsSymm` for the
conjugation is a Hermitian form. -/
@[book "def:form-hermitian"]
def FormHermitian {U : Type*} [AddCommGroup U] [Module ℂ U] (H : U → U → ℂ) : Prop :=
  (∀ u : U, IsLinearMap ℂ (H u)) ∧ ∀ u v : U, H v u = conj (H u v)

theorem formHermitian_of_isSymm {U : Type*} [AddCommGroup U] [Module ℂ U]
    (B : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hB : B.IsSymm) : FormHermitian fun u v => B u v :=
  ⟨fun u => (B u).isLinear, fun u v => (LinearMap.isSymm_def.mp hB u v).symm⟩

end Math3.A2
