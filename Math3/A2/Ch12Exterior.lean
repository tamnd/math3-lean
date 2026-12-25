/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Math3.Core

/-!
# A2 Chapter 12: the exterior algebra

This module states and proves the results of Chapter 12 of the volume A2.

* Multilinear maps and alternating maps, with the rules for alternating maps.
* The alternating forms of `n` vectors in `F^n`, as multiples of the determinant.
* The exterior power `Λ^k V` by its universal property, its basis `e_S` and its dimension
  `C(n, k)`.
* The exterior powers of a linear map, and the determinant as the action on the top power, with
  the rules of the determinant.
* The exterior algebra, decomposable `k`-vectors, and the vanishing of the wedge of dependent
  vectors.
* The symmetric power.

The construction of `Λ^k V` as a quotient, the coordinates of a wedge, the compound matrix, the
Cauchy-Binet formula, the wedge product of a `k`-vector and an `l`-vector with its rules, the
wedge test for a span, the wedge of a subspace, Plücker coordinates and relations, the inner
product of `k`-vectors, the volume from a wedge, the Hodge star, the basis of a symmetric power
and the splitting of the tensor square are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Module exteriorPower

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-! ### Multilinear and alternating maps -/

/-- Let `V_1, ..., V_k` and `W` be vector spaces over a field `F`. A map
`f : V_1 × ... × V_k → W` is a multilinear map, or a `k`-linear map, if it is linear in each
argument when the other arguments are fixed.

In Lean: this is Mathlib's `MultilinearMap (RingHom.id F) V W`, for a family `V` of spaces
indexed by `ι`. -/
@[book "def:wedge-multilinear"]
abbrev WedgeMultilinear (F : Type*) {ι : Type*} (V : ι → Type*) (W : Type*) [Field F]
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [AddCommGroup W] [Module F W] : Type _ :=
  MultilinearMap (RingHom.id F) V W

/-- A `k`-linear map `f : V^k → W` is alternating if `f(v_1, ..., v_k) = 0` whenever `v_i = v_j`
for some `i ≠ j`.

In Lean: this is Mathlib's `V [⋀^ι]→ₗ[F] W`, for the vectors `v : ι → V`. The condition of the
book is `AlternatingMap.map_eq_zero_of_eq`. -/
@[book "def:wedge-alternating"]
abbrev WedgeAlternating (F V W ι : Type*) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] : Type _ :=
  V [⋀^ι]→ₗ[F] W

/-- Let `f : V^k → W` be alternating.

1. If two arguments change places, `f` changes sign.
2. For each permutation `σ` of `{1, ..., k}`, `f(v_σ(1), ..., v_σ(k)) = sgn σ f(v_1, ..., v_k)`.
3. If a multiple of one argument is added to another, `f` does not change.
4. If `v_1, ..., v_k` are linearly dependent, then `f(v_1, ..., v_k) = 0`.

In Lean: in part 3, `c v_i` is added to `v_j` for `i ≠ j`. -/
@[book "prop:wedge-alternating-rules"]
theorem wedge_alternating_rules {ι : Type*} [DecidableEq ι] [Fintype ι]
    (f : WedgeAlternating F V W ι) (v : ι → V) :
    (∀ i j : ι, i ≠ j → f (v ∘ Equiv.swap i j) = -f v) ∧
    (∀ σ : Equiv.Perm ι, f (v ∘ σ) = Equiv.Perm.sign σ • f v) ∧
    (∀ i j : ι, i ≠ j → ∀ c : F, f (Function.update v j (v j + c • v i)) = f v) ∧
    (¬LinearIndependent F v → f v = 0) :=
  ⟨fun _ _ hij => f.map_swap v hij, fun σ => f.map_perm v σ,
    fun i j hij c => by
      rw [f.map_update_add, f.map_update_smul, f.map_update_self v hij.symm, smul_zero, add_zero,
        Function.update_eq_self],
    fun h => f.map_linearDependent v h⟩

/-- Let `D` be an alternating `n`-linear form on `(F^n)^n`. Then
`D(v_1, ..., v_n) = D(e_1, ..., e_n) det[v_1 ⋯ v_n]` for all `v_1, ..., v_n`.

In Lean: the matrix `[v_1 ⋯ v_n]` has the columns `v_j`, so its entry `(i, j)` is `v_j i`.

Partial: The claim on the dimension of the space of these forms is left out. -/
@[book "prop:wedge-top-forms"]
theorem wedge_top_forms {n : ℕ} (D : WedgeAlternating F (Fin n → F) F (Fin n))
    (v : Fin n → Fin n → F) :
    D v = D (Pi.basisFun F (Fin n)) * (Matrix.of fun i j => v j i).det := by
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun F (Fin n)) D]
  rw [_root_.smul_apply, smul_eq_mul, Basis.det_apply]
  congr 2

/-! ### Exterior powers -/

/-- Let `V` be a vector space over `F` and `k ≥ 1`. An exterior power `Λ^k V` is a vector space
with an alternating `k`-linear map `V^k → Λ^k V`, written `(v_1, ..., v_k) ↦ v_1 ∧ ... ∧ v_k`,
such that for every vector space `W` and every alternating `k`-linear map `f : V^k → W` there is
exactly one linear map `L : Λ^k V → W` with `L(v_1 ∧ ... ∧ v_k) = f(v_1, ..., v_k)`.

In Lean: this is Mathlib's `⋀[F]^k V`, with the alternating map `exteriorPower.ιMulti F k`.
`wedge_universal` gives the universal property. -/
@[book "def:wedge-exterior-power"]
abbrev WedgePower (F : Type*) (k : ℕ) (V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Type _ :=
  ⋀[F]^k V

theorem wedge_universal (k : ℕ) (f : WedgeAlternating F V W (Fin k)) :
    ∃! L : WedgePower F k V →ₗ[F] W, ∀ v : Fin k → V, L (ιMulti F k v) = f v := by
  refine ⟨alternatingMapLinearEquiv f, fun v => alternatingMapLinearEquiv_apply_ιMulti f v,
    fun L hL => ?_⟩
  apply linearMap_ext
  ext v
  simp [hL]

/-- Let `e_1, ..., e_n` be a basis of `V` and `0 ≤ k ≤ n`. The `C(n, k)` elements `e_S`, for the
`k`-element subsets `S` of `{1, ..., n}`, form a basis of `Λ^k V`. So `dim Λ^k V = C(n, k)`.

In Lean: the basis of `V` is indexed by a linearly ordered type `I`, and `e_S` is the wedge of the
`e_i` for `i` in `S` in increasing order.

Partial: The formula for the coordinates of a wedge is left out. -/
@[book "thm:wedge-basis"]
theorem wedge_basis {I : Type*} [LinearOrder I] (e : Basis I F V) (k : ℕ) :
    (∃ B : Basis (Set.powersetCard I k) F (WedgePower F k V),
      ∀ S, B S = ιMulti_family F k e S) ∧
      ∀ [FiniteDimensional F V], finrank F (WedgePower F k V) = (finrank F V).choose k :=
  ⟨⟨e.exteriorPower k, fun S => exteriorPower.basis_apply F k e S⟩,
    fun {_} => finrank_eq F V k⟩

/-- Let `T : V → W` be linear and `k ≥ 1`. There is exactly one linear map
`Λ^k T : Λ^k V → Λ^k W` with `Λ^k T (v_1 ∧ ... ∧ v_k) = T v_1 ∧ ... ∧ T v_k`. For linear maps
`S : U → V` and `T : V → W`, `Λ^k (T S) = Λ^k T ∘ Λ^k S`, and `Λ^k id_V = id`.

In Lean: the map `Λ^k T` is Mathlib's `exteriorPower.map k T`. -/
@[book "prop:wedge-induced"]
theorem wedge_induced {U : Type*} [AddCommGroup U] [Module F U] (k : ℕ) (S : U →ₗ[F] V)
    (T : V →ₗ[F] W) :
    (∃! L : WedgePower F k V →ₗ[F] WedgePower F k W,
      ∀ v : Fin k → V, L (ιMulti F k v) = ιMulti F k (T ∘ v)) ∧
    map k (T ∘ₗ S) = map k T ∘ₗ map k S ∧
    map k (LinearMap.id : V →ₗ[F] V) = LinearMap.id := by
  refine ⟨⟨map k T, fun v => map_apply_ιMulti T v, fun L hL => ?_⟩, map_comp S T, map_id⟩
  apply linearMap_ext
  ext v
  simp [hL, Function.comp_def]

/-- Let `T` be an operator on a space `V` of dimension `n ≥ 1`. Then
`T v_1 ∧ ... ∧ T v_n = det T v_1 ∧ ... ∧ v_n` for all `v_1, ..., v_n` in `V`.

In Lean: `det T` is Mathlib's `LinearMap.det T`, the determinant of the matrix of `T` in any
basis. -/
@[book "thm:wedge-det-top"]
theorem wedge_det_top [FiniteDimensional F V] (T : V →ₗ[F] V) (v : Fin (finrank F V) → V) :
    ιMulti F (finrank F V) (T ∘ v) = LinearMap.det T • ιMulti F (finrank F V) v := by
  set e := Module.finBasis F V
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro φ
  have h : ∀ w : Fin (finrank F V) → V,
      φ (ιMulti F (finrank F V) w) = φ (ιMulti F (finrank F V) e) * e.det w := fun w => by
    have := congrArg (fun g => g w)
      (AlternatingMap.eq_smul_basis_det e (φ.compAlternatingMap (ιMulti F (finrank F V))))
    simpa using this
  rw [map_sub, map_smul, h (T ∘ v), h v, e.det_comp, smul_eq_mul]
  ring

/-- Let `S` and `T` be operators on `V`, with `dim V = n`.

1. `det(ST) = det S det T` and `det id = 1`.
2. `T` is invertible if and only if `det T ≠ 0`. -/
@[book "cor:wedge-det-rules"]
theorem wedge_det_rules [FiniteDimensional F V] (S T : V →ₗ[F] V) :
    LinearMap.det (S ∘ₗ T) = LinearMap.det S * LinearMap.det T ∧
    LinearMap.det (LinearMap.id : V →ₗ[F] V) = 1 ∧
    (IsUnit T ↔ LinearMap.det T ≠ 0) :=
  ⟨LinearMap.det_comp S T, LinearMap.det_id,
    (LinearMap.isUnit_iff_isUnit_det T).trans isUnit_iff_ne_zero⟩

/-! ### The exterior algebra and decomposable vectors -/

/-- Let `V` be a vector space of dimension `n`. The exterior algebra of `V` is the direct sum
`ΛV = Λ^0 V ⊕ Λ^1 V ⊕ ... ⊕ Λ^n V` with the product that extends the wedge product by
bilinearity.

In Lean: this is Mathlib's `ExteriorAlgebra F V`, built as a quotient of the tensor algebra. -/
@[book "def:wedge-exterior-algebra"]
abbrev WedgeAlgebra (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  ExteriorAlgebra F V

/-- Let `V` have finite dimension. Vectors `v_1, ..., v_k ∈ V` are linearly independent if and only
if `v_1 ∧ ... ∧ v_k ≠ 0`.

In Lean: this is one direction, that `v_1 ∧ ... ∧ v_k ≠ 0` makes the vectors independent.

Partial: The other direction, that independent vectors have a wedge that is not `0`, is left out. -/
theorem wedge_independence {k : ℕ} (v : Fin k → V) (h : ιMulti F k v ≠ 0) :
    LinearIndependent F v := by
  by_contra hv
  exact h ((ιMulti F k).map_linearDependent v hv)

/-- A `k`-vector `ω ∈ Λ^k V` is decomposable if `ω = v_1 ∧ ... ∧ v_k` for some vectors
`v_1, ..., v_k ∈ V`.

Partial: The Plücker coordinates of a subspace are left out. -/
@[book "def:wedge-decomposable"]
def WedgeDecomposable {k : ℕ} (ω : WedgePower F k V) : Prop :=
  ∃ v : Fin k → V, ω = ιMulti F k v

/-! ### Symmetric powers -/

open scoped TensorProduct

/-- Let `V` be a vector space over `F` and `k ≥ 1`. A symmetric power `S^k V` is a vector space
with a symmetric `k`-linear map `V^k → S^k V`, written `(v_1, ..., v_k) ↦ v_1 v_2 ⋯ v_k`, with
the universal property for symmetric `k`-linear maps.

In Lean: this is Mathlib's `Sym[F]^k V`, a quotient of the tensor power.

Partial: The universal property is left out. -/
@[book "def:wedge-symmetric-power"]
abbrev WedgeSymPower (F : Type) (k : ℕ) (V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Type _ :=
  Sym[F]^k V

end Math3.A2
