/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Complex.Module
import Math3.Core

/-!
# A2 Chapter 11: tensor products

This module states and proves the results of Chapter 11 of the volume A2.

* Bilinear maps and their values on pairs of basis vectors.
* The tensor product by its universal property, its existence, pure tensors, sums of pure
  tensors, the basis `e_i ⊗ f_j` and the dimension, and the rank of a tensor.
* The isomorphisms of commutativity, associativity, unit and distributivity, and the tensor
  product of two linear maps.
* The Kronecker product of matrices with its rules, its determinant and the vec identity, and
  the Kronecker product as the matrix of `S ⊗ T`.
* Linear maps as tensors, the contraction and the trace as a contraction.
* The complexification of a real vector space.
* Strassen's identity for `2 × 2` matrices.

The tensor rank as a matrix rank, the eigenvalues of a Kronecker product, the Sylvester equation,
the vectors and bases of a complexification, the plane of a complex eigenvalue, the exponent of
matrix multiplication and its bound by the rank are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

universe u

open Module TensorProduct
open scoped TensorProduct Kronecker

variable {F V W U : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup U] [Module F U]

/-! ### Bilinear maps -/

/-- Let `V`, `W` and `U` be vector spaces over `F`. A map `β : V × W → U` is a bilinear map if it
is linear in each variable when the other is fixed.

In Lean: a bilinear map is a linear map from `V` to the linear maps from `W` to `U`, as in
Mathlib. -/
@[book "def:tp-bilinear"]
abbrev TpBilinear (F V W U : Type*) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] [AddCommGroup U] [Module F U] : Type _ :=
  V →ₗ[F] W →ₗ[F] U

/-- Let `e_1, ..., e_m` be a basis of `V` and `f_1, ..., f_n` a basis of `W`. For any `mn`
vectors `u_ij` in `U` there is exactly one bilinear map `β : V × W → U` with `β(e_i, f_j) = u_ij`
for all `i` and `j`.

In Lean: the statement is the existence and uniqueness of `β`.

Partial: The formula for `β` in coordinates is left out. -/
@[book "prop:tp-bilinear-basis"]
theorem tp_bilinear_basis {ι κ : Type*} (e : Basis ι F V) (f : Basis κ F W) (u : ι → κ → U) :
    ∃! β : TpBilinear F V W U, ∀ i j, β (e i) (f j) = u i j := by
  refine ⟨e.constr F fun i => f.constr F fun j => u i j, fun i j => by simp, ?_⟩
  intro β hβ
  refine e.ext fun i => f.ext fun j => ?_
  simp [hβ]

/-! ### The tensor product -/

/-- Let `V` and `W` be vector spaces over `F`. A tensor product of `V` and `W` is a vector space
`V ⊗ W` with a bilinear map `V × W → V ⊗ W`, written `(v, w) ↦ v ⊗ w`, such that for every
vector space `U` and every bilinear map `β : V × W → U` there is exactly one linear map
`β' : V ⊗ W → U` with `β'(v ⊗ w) = β(v, w)` for all `v` and `w`.

In Lean: `TpUniversal t` says this for the bilinear map `t`, with the spaces `U` in one universe
`u`. -/
@[book "def:tp-tensor-product"]
def TpUniversal {T : Type*} [AddCommGroup T] [Module F T] (t : TpBilinear F V W T) : Prop :=
  ∀ (U' : Type u) [AddCommGroup U'] [Module F U'] (β : TpBilinear F V W U'),
    ∃! φ : T →ₗ[F] U', ∀ v w, φ (t v w) = β v w

/-- Let `V` and `W` be vector spaces over `F`.

1. A tensor product of `V` and `W` exists.
2. If `(T, ⊗)` and `(T', ⊗')` are two tensor products of `V` and `W`, there is exactly one linear
   map `φ : T → T'` with `φ(v ⊗ w) = v ⊗' w` for all `v` and `w`, and `φ` is an isomorphism.

In Lean: the tensor product of part 1 is Mathlib's `V ⊗[F] W` with the map `TensorProduct.mk`. In
part 2 the maps `⊗` and `⊗'` are `t` and `t'`. -/
@[book "thm:tp-universal"]
theorem tp_universal :
    TpUniversal.{u} (TensorProduct.mk F V W) ∧
    ∀ (T T' : Type u) [AddCommGroup T] [Module F T] [AddCommGroup T'] [Module F T']
      (t : TpBilinear F V W T) (t' : TpBilinear F V W T'),
      TpUniversal.{u} t → TpUniversal.{u} t' →
        (∃! φ : T →ₗ[F] T', ∀ v w, φ (t v w) = t' v w) ∧
        ∀ φ : T →ₗ[F] T', (∀ v w, φ (t v w) = t' v w) → Function.Bijective φ := by
  refine ⟨fun U' _ _ β => ⟨TensorProduct.lift β, fun v w => by simp, fun φ hφ =>
    TensorProduct.ext' fun v w => by simpa using hφ v w⟩, ?_⟩
  intro T T' _ _ _ _ t t' ht ht'
  refine ⟨ht T' t', fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := ht' T t
  have h1 : ψ ∘ₗ φ = LinearMap.id :=
    (ht T t).unique (fun v w => by simp [hφ, hψ]) fun v w => rfl
  have h2 : φ ∘ₗ ψ = LinearMap.id :=
    (ht' T' t').unique (fun v w => by simp [hφ, hψ]) fun v w => rfl
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, fun x => LinearMap.congr_fun h1 x, fun x => LinearMap.congr_fun h2 x⟩

/-- A tensor of the form `v ⊗ w` with `v ∈ V` and `w ∈ W` is a pure tensor. -/
@[book "def:tp-pure-tensor"]
def TpPure (t : V ⊗[F] W) : Prop :=
  ∃ (v : V) (w : W), t = v ⊗ₜ w

/-- Every element of `V ⊗ W` is a finite sum `v_1 ⊗ w_1 + ... + v_r ⊗ w_r` of pure tensors.

In Lean: the pairs `(v_k, w_k)` form a list. -/
@[book "prop:tp-sum-of-pure"]
theorem tp_sum_of_pure (t : V ⊗[F] W) :
    ∃ s : List (V × W), t = (s.map fun p => p.1 ⊗ₜ[F] p.2).sum := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => exact ⟨[(v, w)], by simp⟩
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨s', rfl⟩ := hy
    exact ⟨s ++ s', by simp⟩

/-- Let `e_1, ..., e_m` be a basis of `V` and `f_1, ..., f_n` a basis of `W`. Then the `mn`
tensors `e_i ⊗ f_j` form a basis of `V ⊗ W`. In particular `dim (V ⊗ W) = dim V · dim W`. -/
@[book "thm:tp-basis"]
theorem tp_basis {ι κ : Type*} (e : Basis ι F V) (f : Basis κ F W) :
    (∃ b : Basis (ι × κ) F (V ⊗[F] W), ∀ i j, b (i, j) = e i ⊗ₜ f j) ∧
      finrank F (V ⊗[F] W) = finrank F V * finrank F W :=
  ⟨⟨e.tensorProduct f, fun i j => by simp⟩, Module.finrank_tensorProduct⟩

/-- The tensor rank of `t ∈ V ⊗ W` is the least number `r` such that `t` is a sum of `r` pure
tensors. The zero tensor has rank `0`. -/
@[book "def:tp-tensor-rank"]
noncomputable def tpRank (t : V ⊗[F] W) : ℕ :=
  sInf {r : ℕ | ∃ (v : Fin r → V) (w : Fin r → W), t = ∑ k, v k ⊗ₜ w k}

/-! ### Isomorphisms and maps -/

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

/-- There are unique linear isomorphisms `V ⊗ W → W ⊗ V` with `v ⊗ w ↦ w ⊗ v`,
`(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` with `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`, `F ⊗ V → V` with `c ⊗ v ↦ cv`,
and `(V_1 ⊕ V_2) ⊗ W → (V_1 ⊗ W) ⊕ (V_2 ⊗ W)` with
`(v_1 + v_2) ⊗ w ↦ (v_1 ⊗ w, v_2 ⊗ w)`.

In Lean: the spaces need not be finite-dimensional. The direct sum `V_1 ⊕ V_2` is the product
`V₁ × V₂`. -/
@[book "thm:tp-isomorphisms"]
theorem tp_isomorphisms :
    (∃! φ : V ⊗[F] W ≃ₗ[F] W ⊗[F] V, ∀ v w, φ (v ⊗ₜ w) = w ⊗ₜ v) ∧
    (∃! φ : (U ⊗[F] V) ⊗[F] W ≃ₗ[F] U ⊗[F] (V ⊗[F] W),
      ∀ u v w, φ ((u ⊗ₜ v) ⊗ₜ w) = u ⊗ₜ (v ⊗ₜ w)) ∧
    (∃! φ : F ⊗[F] V ≃ₗ[F] V, ∀ c v, φ (c ⊗ₜ v) = c • v) ∧
    (∃! φ : (V₁ × V₂) ⊗[F] W ≃ₗ[F] (V₁ ⊗[F] W) × (V₂ ⊗[F] W),
      ∀ v₁ v₂ w, φ ((v₁, v₂) ⊗ₜ w) = (v₁ ⊗ₜ w, v₂ ⊗ₜ w)) :=
  ⟨⟨TensorProduct.comm F V W, fun _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun v w => h v w)⟩,
    ⟨TensorProduct.assoc F U V W, fun _ _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun u v w => h u v w)⟩,
    ⟨TensorProduct.lid F V, fun _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun c v => h c v)⟩,
    ⟨TensorProduct.prodLeft F F V₁ V₂ W, fun _ _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun v w => h v.1 v.2 w)⟩⟩

variable {V' W' V'' W'' : Type*} [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']
  [AddCommGroup V''] [Module F V''] [AddCommGroup W''] [Module F W'']

/-- Let `S : V → V'` and `T : W → W'` be linear. There is exactly one linear map
`S ⊗ T : V ⊗ W → V' ⊗ W'` with `(S ⊗ T)(v ⊗ w) = Sv ⊗ Tw` for all `v` and `w`. For linear maps
`S' : V'' → V` and `T' : W'' → W` it satisfies `(S ⊗ T)(S' ⊗ T') = SS' ⊗ TT'`, and
`id_V ⊗ id_W` is the identity of `V ⊗ W`. If `S` and `T` are invertible, so is `S ⊗ T`, with the
inverse `S⁻¹ ⊗ T⁻¹`.

In Lean: the map `S ⊗ T` is Mathlib's `TensorProduct.map S T`. The invertible maps of the last
claim are the linear equivalences `S₀` and `T₀`. -/
@[book "prop:tp-map-product"]
theorem tp_map_product (S : V →ₗ[F] V') (T : W →ₗ[F] W') (S' : V'' →ₗ[F] V)
    (T' : W'' →ₗ[F] W) :
    (∃! φ : V ⊗[F] W →ₗ[F] V' ⊗[F] W', ∀ v w, φ (v ⊗ₜ w) = S v ⊗ₜ T w) ∧
    TensorProduct.map S T ∘ₗ TensorProduct.map S' T' = TensorProduct.map (S ∘ₗ S') (T ∘ₗ T') ∧
    TensorProduct.map (LinearMap.id : V →ₗ[F] V) (LinearMap.id : W →ₗ[F] W) = LinearMap.id ∧
    ∀ (S₀ : V ≃ₗ[F] V') (T₀ : W ≃ₗ[F] W'),
      TensorProduct.map S₀.toLinearMap T₀.toLinearMap ∘ₗ
          TensorProduct.map S₀.symm.toLinearMap T₀.symm.toLinearMap = LinearMap.id ∧
      TensorProduct.map S₀.symm.toLinearMap T₀.symm.toLinearMap ∘ₗ
          TensorProduct.map S₀.toLinearMap T₀.toLinearMap = LinearMap.id := by
  refine ⟨⟨TensorProduct.map S T, fun v w => rfl, fun φ hφ => ?_⟩,
    (TensorProduct.map_comp S T S' T').symm, TensorProduct.map_id, fun S₀ T₀ => ⟨?_, ?_⟩⟩
  · exact TensorProduct.ext' fun v w => by rw [hφ, TensorProduct.map_tmul]
  · exact TensorProduct.ext' fun v w => by simp
  · exact TensorProduct.ext' fun v w => by simp

/-! ### The Kronecker product -/

/-- The Kronecker product of an `m × n` matrix `A = [a_ij]` and a `p × q` matrix `B` is the
`mp × nq` block matrix `A ⊗ B` with the blocks `a_ij B`.

In Lean: this is Mathlib's `A ⊗ₖ B`. Its rows are indexed by the pairs `(i, k)` and its columns
by the pairs `(j, l)`, and its entry at `((i, k), (j, l))` is `a_ij b_kl`. -/
@[book "def:tp-kronecker"]
abbrev tpKronecker {R l m n p : Type*} [Mul R] (A : Matrix l m R) (B : Matrix n p R) :
    Matrix (l × n) (m × p) R :=
  A ⊗ₖ B

theorem tpKronecker_apply {R l m n p : Type*} [Mul R] (A : Matrix l m R) (B : Matrix n p R)
    (i : l) (k : n) (j : m) (q : p) : tpKronecker A B (i, k) (j, q) = A i j * B k q :=
  rfl

/-- For matrices of sizes for which the products are defined,

1. `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`;
2. `(A ⊗ B)ᵀ = Aᵀ ⊗ Bᵀ`;
3. if `A` and `B` are invertible, `(A ⊗ B)⁻¹ = A⁻¹ ⊗ B⁻¹`;
4. if `A` and `B` are square, `tr(A ⊗ B) = tr A · tr B`.

In Lean: the entries lie in a field `F`. Part 3 holds for all square matrices, with Mathlib's
inverse that is `0` for a singular matrix. -/
@[book "prop:tp-kronecker-rules"]
theorem tp_kronecker_rules {l m n l' m' n' : Type*} [Fintype m] [Fintype m'] [Fintype l]
    [DecidableEq l] [Fintype l'] [DecidableEq l'] (A : Matrix l m F) (C : Matrix m n F)
    (B : Matrix l' m' F) (D : Matrix m' n' F) (A₀ : Matrix l l F) (B₀ : Matrix l' l' F) :
    A ⊗ₖ B * C ⊗ₖ D = (A * C) ⊗ₖ (B * D) ∧
    (A ⊗ₖ B).transpose = A.transpose ⊗ₖ B.transpose ∧
    (A₀ ⊗ₖ B₀)⁻¹ = A₀⁻¹ ⊗ₖ B₀⁻¹ ∧
    (A₀ ⊗ₖ B₀).trace = A₀.trace * B₀.trace :=
  ⟨(Matrix.mul_kronecker_mul A C B D).symm, (Matrix.kroneckerMap_transpose _ A B).symm,
    Matrix.inv_kronecker A₀ B₀, Matrix.trace_kronecker A₀ B₀⟩

/-- For an `n × n` matrix `A` and an `m × m` matrix `B` over `F`,
`det(A ⊗ B) = (det A)^m (det B)^n`. -/
@[book "prop:tp-kronecker-det"]
theorem tp_kronecker_det {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n F) (B : Matrix m m F) :
    (A ⊗ₖ B).det = A.det ^ Fintype.card m * B.det ^ Fintype.card n :=
  Matrix.det_kronecker A B

/-- For an `m × n` matrix `A`, an `n × p` matrix `X` and a `p × q` matrix `B`,
`vec(AXB) = (Bᵀ ⊗ A) vec X`.

In Lean: `Matrix.vec X` stacks the columns of `X`, and is indexed by the pairs (column, row). -/
@[book "prop:tp-vec"]
theorem tp_vec {m n p q : Type*} [Fintype n] [Fintype p] (A : Matrix m n F) (X : Matrix n p F)
    (B : Matrix p q F) : Matrix.vec (A * X * B) = (B.transpose ⊗ₖ A).mulVec (Matrix.vec X) := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Let `S : V → V'` have the `m × n` matrix `A` in the bases `e_1, ..., e_n` of `V` and
`e'_1, ..., e'_m` of `V'`, and let `T : W → W'` have the `p × q` matrix `B` in the bases
`f_1, ..., f_q` of `W` and `f'_1, ..., f'_p` of `W'`. Order the bases `e_j ⊗ f_l` of `V ⊗ W` and
`e'_i ⊗ f'_k` of `V' ⊗ W'` lexicographically. Then the matrix of `S ⊗ T` in these bases is
`A ⊗ B`.

In Lean: the bases `e_j ⊗ f_l` are Mathlib's `Basis.tensorProduct`, indexed by the pairs
`(j, l)`, and the lexicographic order of the book is the order of these pairs. The statement is
Mathlib's `TensorProduct.toMatrix_map`. -/
@[book "thm:tp-kronecker-matrix"]
theorem tp_kronecker_matrix {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Finite ι'] [Finite κ'] (e : Basis ι F V) (f : Basis κ F W)
    (e' : Basis ι' F V') (f' : Basis κ' F W') (S : V →ₗ[F] V') (T : W →ₗ[F] W') :
    LinearMap.toMatrix (e.tensorProduct f) (e'.tensorProduct f') (TensorProduct.map S T) =
      LinearMap.toMatrix e e' S ⊗ₖ LinearMap.toMatrix f f' T :=
  TensorProduct.toMatrix_map e f e' f' S T

/-! ### Linear maps as tensors, and contraction -/

/-- If `V` and `W` are finite-dimensional, the map `Φ : V^* ⊗ W → Hom(V, W)` with
`Φ(α ⊗ w)(v) = α(v) w` is an isomorphism. -/
@[book "thm:tp-hom"]
theorem tp_hom [FiniteDimensional F V] [FiniteDimensional F W] :
    ∃ Φ : Dual F V ⊗[F] W ≃ₗ[F] (V →ₗ[F] W), ∀ (α : Dual F V) (w : W) (v : V),
      Φ (α ⊗ₜ w) v = α v • w :=
  ⟨dualTensorHomEquiv F V W, fun _ _ _ => rfl⟩

/-- The tensor contraction of `V^* ⊗ V` is the linear map `c : V^* ⊗ V → F` with
`c(α ⊗ v) = α(v)`.

In Lean: this is Mathlib's `contractLeft F V`, and `tpContraction_tmul` gives the formula.

Partial: The contraction of two factors in a longer tensor product is left out. -/
@[book "def:tp-contraction"]
abbrev tpContraction (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Dual F V ⊗[F] V →ₗ[F] F :=
  contractLeft F V

theorem tpContraction_tmul (α : Dual F V) (v : V) : tpContraction F V (α ⊗ₜ v) = α v :=
  rfl

/-- Let `V` be finite-dimensional and `T ∈ End(V)`. Then `tr T = c(Φ⁻¹(T))`. -/
@[book "prop:tp-trace-contraction"]
theorem tp_trace_contraction [FiniteDimensional F V] (T : V →ₗ[F] V) :
    LinearMap.trace F V T = tpContraction F V ((dualTensorHomEquiv F V V).symm T) := by
  rw [LinearMap.trace_eq_contract']
  rfl

/-! ### Complexification -/

/-- The complexification of a real vector space `V` is the complex vector space
`V_ℂ = ℂ ⊗_ℝ V`. The complexification of a real linear map `T : V → W` is
`T_ℂ = id_ℂ ⊗ T : V_ℂ → W_ℂ`.

In Lean: `V_ℂ` is `ℂ ⊗[ℝ] V` with Mathlib's complex structure on the left factor, and `T_ℂ` is
`tpComplexifyMap T`, Mathlib's `LinearMap.baseChange ℂ T`. -/
@[book "def:tp-complexification"]
abbrev TpComplexification (E : Type*) [AddCommGroup E] [Module ℝ E] : Type _ :=
  ℂ ⊗[ℝ] E

/-- The complexification `T_ℂ = id_ℂ ⊗ T` of a real linear map `T`. -/
@[book "def:tp-complexification"]
noncomputable abbrev tpComplexifyMap {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (T : E →ₗ[ℝ] E') :
    TpComplexification E →ₗ[ℂ] TpComplexification E' :=
  T.baseChange ℂ

theorem tpComplexifyMap_tmul {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (T : E →ₗ[ℝ] E') (z : ℂ) (x : E) :
    tpComplexifyMap T (z ⊗ₜ x) = z ⊗ₜ T x :=
  rfl

/-! ### Strassen's identity -/

/-- Let `A` and `B` be `2 × 2` matrices with entries `A_ij`, `B_ij` in a ring, which need not be
commutative. Form the seven products `M_1, ..., M_7`. Then the entries of `C = AB` are
`C_11 = M_1 + M_4 - M_5 + M_7`, `C_12 = M_3 + M_5`, `C_21 = M_2 + M_4` and
`C_22 = M_1 - M_2 + M_3 + M_6`.

In Lean: the indices run over `Fin 2`, so `A 0 0` is `A_11`.

Partial: The bound on the rank of `⟨2, 2, 2⟩` is left out. -/
@[book "prop:tp-strassen"]
theorem tp_strassen {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    let M₁ := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
    let M₂ := (A 1 0 + A 1 1) * B 0 0
    let M₃ := A 0 0 * (B 0 1 - B 1 1)
    let M₄ := A 1 1 * (B 1 0 - B 0 0)
    let M₅ := (A 0 0 + A 0 1) * B 1 1
    let M₆ := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
    let M₇ := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
    (A * B) 0 0 = M₁ + M₄ - M₅ + M₇ ∧ (A * B) 0 1 = M₃ + M₅ ∧
      (A * B) 1 0 = M₂ + M₄ ∧ (A * B) 1 1 = M₁ - M₂ + M₃ + M₆ := by
  intro M₁ M₂ M₃ M₄ M₅ M₆ M₇
  simp only [Matrix.mul_apply, Fin.sum_univ_two, M₁, M₂, M₃, M₄, M₅, M₆, M₇]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

end Math3.A2
