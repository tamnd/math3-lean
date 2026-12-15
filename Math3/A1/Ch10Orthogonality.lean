/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.A1.Ch05Dimension

/-!
# A1 Chapter 10: Inner products and orthogonality

This module states and proves the results of Chapter 10 of the volume A1.

* `IsInnerProduct ip` lists the rules of an inner product on a real vector space. Mathlib's
  `InnerProductSpace ℝ V` obeys them, and each inner product gives a Mathlib
  `InnerProductSpace.Core`. From then on the module works in a Mathlib inner product space `V`,
  where `⟪u, v⟫_ℝ` is the inner product and `‖v‖` the length.
* `IsOrthogonalSet`, `IsOrthonormalList` and `IsOrthonormalBasis` are the lists of the book. They
  are Mathlib's `Orthonormal` and `OrthonormalBasis`.
* `orthComplement W` is the complement `W^⊥`, the set of Mathlib's `Wᗮ`. On `ℝ^n` with the dot
  product, `dotComplement W` is the complement and `IsDotProjection` the projection; the
  statements about all of `ℝ^n` use `EuclideanSpace ℝ (Fin n)`, which is `ℝ^n` with the dot
  product.
* `IsOrthProjection W b p` says that `p` is the orthogonal projection of `b` on `W`.
  `projMatrix A` is the projection matrix `A (Aᵀ A)⁻¹ Aᵀ`.
* `gsVec`, `gsQ` and `gsR` follow the Gram-Schmidt algorithm of the book: the vectors `v j`,
  the unit vectors `q j` and the numbers `r i j`. They agree with Mathlib's `gramSchmidt` and
  `gramSchmidtNormed`. `qrQ A` and `qrR A` are the factors of the QR factorization that the
  process gives on the columns of `A`.
* `IsOrthogonalMatrix Q` says `Qᵀ Q = I`, which is membership in Mathlib's `orthogonalGroup`.
  `householder v` is the Householder reflection `I - 2 v vᵀ / (vᵀ v)`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Matrix Module
open scoped InnerProductSpace

namespace Math3.A1

/-! ### Inner products -/

section Rules

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An inner product on a real vector space `V` assigns to each pair of vectors `u`, `v` a real
number `⟨u, v⟩` such that for all `u`, `v`, `w` in `V` and each real number `c`:
`⟨u, v⟩ = ⟨v, u⟩` (symmetry); `⟨u + w, v⟩ = ⟨u, v⟩ + ⟨w, v⟩` and `⟨c u, v⟩ = c ⟨u, v⟩`
(linearity); `⟨v, v⟩ ≥ 0`, and `⟨v, v⟩ = 0` only for `v = 0` (positivity). -/
@[book "def:inner-product"]
def IsInnerProduct (ip : V → V → ℝ) : Prop :=
  (∀ u v, ip u v = ip v u) ∧ (∀ u w v, ip (u + w) v = ip u v + ip w v) ∧
    (∀ (c : ℝ) u v, ip (c • u) v = c * ip u v) ∧ (∀ v, 0 ≤ ip v v) ∧ ∀ v, ip v v = 0 → v = 0

/-- An inner product of the book gives the core of a Mathlib inner product space. -/
@[reducible]
def IsInnerProduct.toCore {ip : V → V → ℝ} (h : IsInnerProduct ip) :
    InnerProductSpace.Core ℝ V where
  inner := ip
  conj_inner_symm u v := by simp [h.1 u v]
  re_inner_nonneg v := h.2.2.2.1 v
  add_left u w v := h.2.1 u w v
  smul_left u v c := by simp [h.2.2.1]
  definite v := h.2.2.2.2 v

end Rules

section Space

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inner product of a Mathlib inner product space is an inner product of the book. -/
theorem isInnerProduct_inner : IsInnerProduct (fun u v : V => ⟪u, v⟫_ℝ) :=
  ⟨fun u v => real_inner_comm v u, fun u w v => inner_add_left u w v,
    fun c u v => real_inner_smul_left u v c, fun _ => real_inner_self_nonneg,
    fun _ h => inner_self_eq_zero.mp h⟩

/-- In an inner product space, the length of a vector `v` is `‖v‖ = √⟨v, v⟩`. -/
@[book "def:inner-product-space"]
noncomputable def ipLength (v : V) : ℝ :=
  √⟪v, v⟫_ℝ

/-- The length of the book is the Mathlib norm. -/
theorem ipLength_eq_norm (v : V) : ipLength v = ‖v‖ :=
  (norm_eq_sqrt_real_inner v).symm

/-- In an inner product space, the distance from `u` to `v` is `‖u - v‖`. -/
@[book "def:inner-product-space"]
noncomputable def ipDist (u v : V) : ℝ :=
  ipLength (u - v)

/-- The distance of the book is the Mathlib distance. -/
theorem ipDist_eq_dist (u v : V) : ipDist u v = dist u v := by
  rw [ipDist, ipLength_eq_norm, dist_eq_norm]

/-- In an inner product space, `u` and `v` are orthogonal when `⟨u, v⟩ = 0`. -/
@[book "def:inner-product-space"]
def IsOrth (u v : V) : Prop :=
  ⟪u, v⟫_ℝ = 0

/-- Let `u` and `v` be vectors of an inner product space. Then
`‖u + v‖² = ‖u‖² + 2 ⟨u, v⟩ + ‖v‖²`. In particular, if `u` and `v` are orthogonal, then
`‖u + v‖² = ‖u‖² + ‖v‖²`. -/
@[book "prop:orth-pythagoras"]
theorem orth_pythagoras (u v : V) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 ∧
      (IsOrth u v → ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  refine ⟨norm_add_sq_real u v, fun h => ?_⟩
  rw [norm_add_sq_real, show ⟪u, v⟫_ℝ = 0 from h]
  ring

/-- Let `u` and `v` be vectors of an inner product space. Then `|⟨u, v⟩| ≤ ‖u‖ ‖v‖`, with
equality exactly when one of the two vectors is a multiple of the other. Also
`‖u + v‖ ≤ ‖u‖ + ‖v‖`. -/
@[book "thm:orth-cauchy-schwarz"]
theorem orth_cauchy_schwarz (u v : V) :
    |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ ∧
      (|⟪u, v⟫_ℝ| = ‖u‖ * ‖v‖ ↔ (∃ r : ℝ, u = r • v) ∨ ∃ r : ℝ, v = r • u) ∧
      ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  refine ⟨abs_real_inner_le_norm u v, ?_, norm_add_le u v⟩
  rcases eq_or_ne u 0 with rfl | hu
  · exact iff_of_true (by simp) (Or.inl ⟨0, by simp⟩)
  rcases eq_or_ne v 0 with rfl | hv
  · exact iff_of_true (by simp) (Or.inr ⟨0, by simp⟩)
  rw [← Real.norm_eq_abs, norm_inner_eq_norm_iff hu hv]
  constructor
  · rintro ⟨r, -, h⟩
    exact Or.inr ⟨r, h⟩
  · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · have hr : r ≠ 0 := by
        rintro rfl
        simp at hu
      exact ⟨r⁻¹, inv_ne_zero hr, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
    · exact ⟨r, fun h => hv (by simp [h]), rfl⟩

/-! ### Orthonormal bases -/

/-- A list `u 0, ..., u (k-1)` of vectors of an inner product space is an orthogonal set when
`⟨u i, u j⟩ = 0` for all `i ≠ j`. -/
@[book "def:orthogonal-set"]
def IsOrthogonalSet {k : ℕ} (u : Fin k → V) : Prop :=
  ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0

theorem isOrthogonalSet_iff {k : ℕ} (u : Fin k → V) :
    IsOrthogonalSet u ↔ Pairwise fun i j => ⟪u i, u j⟫_ℝ = 0 :=
  Iff.rfl

/-- A list `q 0, ..., q (k-1)` is orthonormal when it is an orthogonal set of unit vectors:
`⟨q i, q j⟩` is `1` if `i = j` and `0` if `i ≠ j`. -/
@[book "def:orthonormal"]
def IsOrthonormalList {k : ℕ} (q : Fin k → V) : Prop :=
  ∀ i j, ⟪q i, q j⟫_ℝ = if i = j then 1 else 0

/-- The orthonormal lists of the book are Mathlib's `Orthonormal`. -/
theorem isOrthonormalList_iff {k : ℕ} (q : Fin k → V) : IsOrthonormalList q ↔ Orthonormal ℝ q :=
  orthonormal_iff_ite.symm

/-- An orthonormal basis of an inner product space `V` is an orthonormal list that is a basis
of `V`. -/
@[book "def:orthonormal"]
def IsOrthonormalBasis {n : ℕ} (q : Fin n → V) : Prop :=
  IsOrthonormalList q ∧ IsBasis ℝ q

/-- An orthonormal basis of the book is a Mathlib `OrthonormalBasis`. -/
theorem IsOrthonormalBasis.exists_orthonormalBasis {n : ℕ} {q : Fin n → V}
    (h : IsOrthonormalBasis q) : ∃ b : OrthonormalBasis (Fin n) ℝ V, ⇑b = q :=
  ⟨OrthonormalBasis.mk ((isOrthonormalList_iff q).mp h.1) h.2.2.ge, OrthonormalBasis.coe_mk _ _⟩

/-- Each Mathlib `OrthonormalBasis` is an orthonormal basis of the book. -/
theorem isOrthonormalBasis_orthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V) :
    IsOrthonormalBasis ⇑b :=
  ⟨(isOrthonormalList_iff _).mpr b.orthonormal,
    (linIndep_iff _).mpr b.orthonormal.linearIndependent, by simpa using b.toBasis.span_eq⟩

/-- An orthogonal set `u 0, ..., u (k-1)` of nonzero vectors is linearly independent. In
particular, every orthonormal list is linearly independent, and an orthonormal list of `n`
vectors in a space of dimension `n` is an orthonormal basis. -/
@[book "thm:orthogonal-independent"]
theorem orthogonal_independent :
    (∀ {k : ℕ} (u : Fin k → V), IsOrthogonalSet u → (∀ i, u i ≠ 0) → LinIndep ℝ u) ∧
      (∀ {k : ℕ} (q : Fin k → V), IsOrthonormalList q → LinIndep ℝ q) ∧
      ∀ {n : ℕ} (q : Fin n → V), FiniteDimensional ℝ V → dim ℝ V = n → IsOrthonormalList q →
        IsOrthonormalBasis q := by
  have h2 : ∀ {k : ℕ} (q : Fin k → V), IsOrthonormalList q → LinIndep ℝ q := fun q hq =>
    (linIndep_iff q).mpr ((isOrthonormalList_iff q).mp hq).linearIndependent
  refine ⟨fun u hu h0 => (linIndep_iff u).mpr
    (linearIndependent_of_ne_zero_of_inner_eq_zero h0 hu), h2, fun q _ hV hq => ?_⟩
  exact ⟨hq, (n_vectors_basis hV q).1 (h2 q hq)⟩

/-- A vector lies in the complement of the span of a family exactly when it is orthogonal to
each vector of the family. -/
theorem mem_orthogonal_span_range_iff {ι : Type*} (u : ι → V) (v : V) :
    v ∈ (Submodule.span ℝ (Set.range u))ᗮ ↔ ∀ i, ⟪v, u i⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h i
    exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | zero => exact inner_zero_right v
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- A vector orthogonal to each vector of a spanning family is `0`. -/
theorem eq_zero_of_inner_eq_zero {ι : Type*} {u : ι → V}
    (hu : Submodule.span ℝ (Set.range u) = ⊤) {w : V} (h : ∀ i, ⟪w, u i⟫_ℝ = 0) : w = 0 := by
  have hw := (mem_orthogonal_span_range_iff u w).mpr h
  rwa [hu, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hw

/-- Let `u 0, ..., u (n-1)` be an orthogonal basis of `V` made of nonzero vectors. Then each `v`
in `V` is `v = ∑ i, (⟨v, u i⟩ / ⟨u i, u i⟩) u i`. If the basis `q 0, ..., q (n-1)` is
orthonormal, the formula becomes `v = ∑ i, ⟨v, q i⟩ q i`. -/
@[book "prop:orth-coordinates"]
theorem orth_coordinates {n : ℕ} :
    (∀ u : Fin n → V, IsOrthogonalSet u → (∀ i, u i ≠ 0) → IsBasis ℝ u →
      ∀ v, v = ∑ i, (⟪v, u i⟫_ℝ / ⟪u i, u i⟫_ℝ) • u i) ∧
      ∀ q : Fin n → V, IsOrthonormalBasis q → ∀ v, v = ∑ i, ⟪v, q i⟫_ℝ • q i := by
  have h1 : ∀ u : Fin n → V, IsOrthogonalSet u → (∀ i, u i ≠ 0) → IsBasis ℝ u →
      ∀ v, v = ∑ i, (⟪v, u i⟫_ℝ / ⟪u i, u i⟫_ℝ) • u i := by
    intro u hu h0 hb v
    rw [← sub_eq_zero]
    refine eq_zero_of_inner_eq_zero hb.2 fun j => ?_
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, div_mul_cancel₀ _ (inner_self_ne_zero.mpr (h0 j)), sub_self]
    · intro i _ hij
      rw [real_inner_smul_left, hu i j hij, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨h1, fun q hq v => ?_⟩
  have hqq : ∀ i, ⟪q i, q i⟫_ℝ = 1 := fun i => by rw [hq.1 i i, ite_eq_left rfl]
  have h := h1 q (fun i j hij => by rw [hq.1 i j, ite_eq_right hij])
    (fun i h0 => by simpa [h0] using hqq i) hq.2 v
  simp only [hqq, div_one] at h
  exact h

/-- Let `q 0, ..., q (n-1)` be an orthonormal basis of `V`, and let `v = ∑ a i q i` and
`w = ∑ b i q i`. Then `⟨v, w⟩ = a 0 b 0 + ... + a (n-1) b (n-1)` and
`‖v‖² = a 0 ² + ... + a (n-1) ²`. -/
@[book "prop:orth-parseval"]
theorem orth_parseval {n : ℕ} {q : Fin n → V} (hq : IsOrthonormalBasis q) (a b : Fin n → ℝ) :
    ⟪∑ i, a i • q i, ∑ i, b i • q i⟫_ℝ = ∑ i, a i * b i ∧
      ‖∑ i, a i • q i‖ ^ 2 = ∑ i, a i ^ 2 := by
  have key : ∀ b : Fin n → ℝ, ⟪∑ i, a i • q i, ∑ i, b i • q i⟫_ℝ = ∑ i, a i * b i := by
    intro b
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hq.1 i i, ite_eq_left rfl, mul_one]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, hq.1 i j, ite_eq_right hji.symm, mul_zero,
        mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine ⟨key b, ?_⟩
  rw [← real_inner_self_eq_norm_sq, key a]
  simp [sq]

/-! ### Orthogonal complements -/

/-- Let `W` be a subspace of an inner product space `V`. The orthogonal complement of `W` is the
set `W^⊥` of the `v` in `V` with `⟨v, w⟩ = 0` for every `w` in `W`. -/
@[book "def:orthogonal-complement"]
def orthComplement (W : Submodule ℝ V) : Set V :=
  {v | ∀ w ∈ W, ⟪v, w⟫_ℝ = 0}

/-- The complement of the book is the set of Mathlib's `Wᗮ`. -/
theorem orthComplement_eq (W : Submodule ℝ V) : orthComplement W = (Wᗮ : Set V) := by
  ext v
  exact (Submodule.mem_orthogonal' W v).symm

/-- Let `W` be a subspace of an inner product space `V`.

1. `W^⊥` is a subspace of `V`, and `W ∩ W^⊥ = {0}`.
2. If `W = span(w 0, ..., w (k-1))`, then a vector `v` lies in `W^⊥` exactly when
   `⟨v, w i⟩ = 0` for each `i`.
3. If `U ⊆ W`, then `W^⊥ ⊆ U^⊥`. Also `{0}^⊥ = V` and `V^⊥ = {0}`. -/
@[book "prop:orth-complement-subspace"]
theorem orth_complement_subspace (W : Submodule ℝ V) :
    (IsSubspace ℝ (orthComplement W) ∧ (W : Set V) ∩ orthComplement W = {0}) ∧
      (∀ {k : ℕ} (w : Fin k → V), Submodule.span ℝ (Set.range w) = W →
        ∀ v, v ∈ orthComplement W ↔ ∀ i, ⟪v, w i⟫_ℝ = 0) ∧
      (∀ U : Submodule ℝ V, U ≤ W → orthComplement W ⊆ orthComplement U) ∧
      orthComplement (⊥ : Submodule ℝ V) = Set.univ ∧
      orthComplement (⊤ : Submodule ℝ V) = {0} := by
  refine ⟨⟨⟨Wᗮ, (orthComplement_eq W).symm⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [orthComplement_eq, ← Submodule.coe_inf, W.inf_orthogonal_eq_bot, Submodule.bot_coe]
  · rintro k w rfl v
    rw [orthComplement_eq, SetLike.mem_coe, mem_orthogonal_span_range_iff]
  · intro U hUW
    rw [orthComplement_eq, orthComplement_eq]
    exact fun x hx => Submodule.orthogonal_le hUW hx
  · rw [orthComplement_eq, Submodule.bot_orthogonal_eq_top, Submodule.top_coe]
  · rw [orthComplement_eq, Submodule.top_orthogonal_eq_bot, Submodule.bot_coe]

end Space

section Dot

variable {m n : ℕ}

/-- The orthogonal complement of a subspace `W` of `ℝ^n` for the dot product: the vectors `v`
with `v ⬝ᵥ w = 0` for each `w` in `W`. -/
def dotComplement (W : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∀ w ∈ W, v ⬝ᵥ w = 0}
  add_mem' {u v} hu hv w hw := by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := zero_dotProduct w
  smul_mem' c v hv w hw := by rw [smul_dotProduct, hv w hw, smul_zero]

theorem mem_dotComplement_iff (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    v ∈ dotComplement W ↔ ∀ w ∈ W, v ⬝ᵥ w = 0 :=
  Iff.rfl

/-- The complement for the dot product is the complement of the book in `EuclideanSpace`. -/
theorem dotComplement_eq (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    v ∈ dotComplement W ↔
      toEuclidean v ∈ (W.comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)ᗮ := by
  rw [mem_dotComplement_iff, Submodule.mem_orthogonal']
  constructor
  · intro h w hw
    rw [show w = toEuclidean w.ofLp from rfl, inner_toEuclidean]
    exact h _ hw
  · intro h w hw
    have := h (toEuclidean w) hw
    rwa [inner_toEuclidean] at this

/-- For each `m × n` matrix `A`, `N(A) = C(Aᵀ)^⊥` in `ℝ^n` and `N(Aᵀ) = C(A)^⊥` in `ℝ^m`.

In Lean: the complement is taken for the dot product, as `dotComplement`. -/
@[book "prop:fundamental-orthogonality"]
theorem fundamental_orthogonality (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpace A = dotComplement (columnSpace Aᵀ) ∧
      nullSpace Aᵀ = dotComplement (columnSpace A) := by
  have key : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      nullSpace A = dotComplement (columnSpace Aᵀ) := by
    intro m n A
    ext x
    rw [mem_nullSpace_iff, mem_dotComplement_iff, (mem_columnSpace_iff Aᵀ 0).2]
    constructor
    · rintro h w ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, dotProduct_mulVec, vecMul_transpose, h, zero_dotProduct]
    · intro h
      have := h (Aᵀ *ᵥ (A *ᵥ x)) ⟨A *ᵥ x, rfl⟩
      rw [dotProduct_mulVec, vecMul_transpose] at this
      exact dotProduct_self_eq_zero.mp this
  exact ⟨key A, by simpa using key Aᵀ⟩

end Dot

/-- Let `W` be a subspace of `ℝ^n` with the dot product. Then `ℝ^n = W ⊕ W^⊥`,
`dim W + dim W^⊥ = n` and `(W^⊥)^⊥ = W`.

In Lean: `ℝ^n` with the dot product is `EuclideanSpace ℝ (Fin n)`, and `ℝ^n = W ⊕ W^⊥` is
`IsCompl W Wᗮ`, as in Chapter 4. -/
@[book "thm:complement"]
theorem complement {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsCompl W Wᗮ ∧ dim ℝ W + dim ℝ Wᗮ = n ∧ Wᗮᗮ = W :=
  ⟨W.isCompl_orthogonal, by simp [dim, W.finrank_add_finrank_orthogonal],
    W.orthogonal_orthogonal⟩

/-! ### Projections -/

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Let `W` be a subspace of an inner product space `V`, and let `b` be in `V`. A vector `p` is
the orthogonal projection of `b` on `W` when `p` lies in `W` and `b - p` lies in `W^⊥`. -/
@[book "def:orthogonal-projection"]
def IsOrthProjection (W : Submodule ℝ V) (b p : V) : Prop :=
  p ∈ W ∧ b - p ∈ Wᗮ

/-- A vector has at most one orthogonal projection on a subspace. -/
theorem IsOrthProjection.unique {W : Submodule ℝ V} {b p p' : V} (h : IsOrthProjection W b p)
    (h' : IsOrthProjection W b p') : p = p' := by
  have h2 : p - p' ∈ Wᗮ := by simpa using Wᗮ.sub_mem h'.2 h.2
  have : p - p' ∈ W ⊓ Wᗮ := ⟨W.sub_mem h.1 h'.1, h2⟩
  rwa [W.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at this

/-- When Mathlib has the projection on `W`, it is the projection of the book. -/
theorem isOrthProjection_iff (W : Submodule ℝ V) [W.HasOrthogonalProjection] (b p : V) :
    IsOrthProjection W b p ↔ p = W.starProjection b := by
  constructor
  · intro h
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h.1
      fun w hw => (Submodule.mem_orthogonal' W _).mp h.2 w hw).symm
  · rintro rfl
    exact ⟨W.starProjection_apply_mem b, Submodule.sub_starProjection_mem_orthogonal b⟩

/-- Let `q 0, ..., q (k-1)` be an orthonormal basis of a subspace `W` of `V`. For each `b` in
`V`, the orthogonal projection of `b` on `W` is `p = ∑ i, ⟨b, q i⟩ q i`. -/
@[book "prop:orth-projection-formula"]
theorem orth_projection_formula {k : ℕ} {W : Submodule ℝ V} {q : Fin k → V}
    (hq : IsOrthonormalList q) (hW : Submodule.span ℝ (Set.range q) = W) (b : V) :
    IsOrthProjection W b (∑ i, ⟪b, q i⟫_ℝ • q i) := by
  subst hW
  refine ⟨Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  rw [mem_orthogonal_span_range_iff]
  intro j
  rw [inner_sub_left, sum_inner, Finset.sum_eq_single j, real_inner_smul_left, hq j j,
    ite_eq_left rfl, mul_one, sub_self]
  · intro i _ hij
    rw [real_inner_smul_left, hq i j, ite_eq_right hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Let `W` be a subspace of an inner product space `V`, let `b` be in `V`, and let `p` be the
orthogonal projection of `b` on `W`. Then for each `w` in `W`,
`‖b - w‖² = ‖b - p‖² + ‖p - w‖²`. So `‖b - w‖ > ‖b - p‖` for each `w ≠ p` in `W`: the
projection is the one point of `W` nearest to `b`. -/
@[book "thm:best-approximation"]
theorem best_approximation {W : Submodule ℝ V} {b p : V} (hp : IsOrthProjection W b p) {w : V}
    (hw : w ∈ W) :
    ‖b - w‖ ^ 2 = ‖b - p‖ ^ 2 + ‖p - w‖ ^ 2 ∧ (w ≠ p → ‖b - p‖ < ‖b - w‖) := by
  have h0 : IsOrth (b - p) (p - w) := by
    rw [IsOrth, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (W.sub_mem hp.1 hw) hp.2
  have h1 : ‖b - w‖ ^ 2 = ‖b - p‖ ^ 2 + ‖p - w‖ ^ 2 := by
    rw [← (orth_pythagoras _ _).2 h0, sub_add_sub_cancel]
  refine ⟨h1, fun hwp => ?_⟩
  have hpos : 0 < ‖p - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hwp))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [h1]; nlinarith)

end Projection

section MatrixProjection

variable {m n : ℕ}

/-- `p` is the orthogonal projection of `b` on a subspace `W` of `ℝ^m` with the dot product:
`p` lies in `W` and `b - p` lies in `dotComplement W`. -/
def IsDotProjection (W : Submodule ℝ (Fin m → ℝ)) (b p : Fin m → ℝ) : Prop :=
  p ∈ W ∧ b - p ∈ dotComplement W

/-- Let `A` be an `m × n` matrix. Then `N(Aᵀ A) = N(A)`. So if the columns of `A` are
independent, the `n × n` matrix `Aᵀ A` is invertible, and the projection of `b` on `C(A)` is
`p = A (Aᵀ A)⁻¹ Aᵀ b`.

In Lean: the projection is for the dot product, as `IsDotProjection`. -/
@[book "prop:orth-gram-invertible"]
theorem orth_gram_invertible (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpace (Aᵀ * A) = nullSpace A ∧
      (LinIndep ℝ A.col → IsUnit (Aᵀ * A) ∧
        ∀ b, IsDotProjection (columnSpace A) b (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)))) := by
  have hN : nullSpace (Aᵀ * A) = nullSpace A := by
    ext x
    rw [mem_nullSpace_iff, mem_nullSpace_iff, ← mulVec_mulVec]
    constructor
    · intro h
      have := congrArg (x ⬝ᵥ ·) h
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_zero] at this
      exact dotProduct_self_eq_zero.mp this
    · intro h
      rw [h, mulVec_zero]
  refine ⟨hN, fun hA => ?_⟩
  have hU : IsUnit (Aᵀ * A) := by
    rw [← mulVec_injective_iff_isUnit]
    have h0 : nullSpace (Aᵀ * A) = ⊥ := by rw [hN]; exact (independence_test A).1.mp hA
    rw [nullSpace, LinearMap.ker_eq_bot] at h0
    exact h0
  have hd : IsUnit (Aᵀ * A).det := (isUnit_iff_isUnit_det _).mp hU
  refine ⟨hU, fun b => ⟨(mem_columnSpace_iff A _).1.mpr ⟨_, rfl⟩, ?_⟩⟩
  rw [mem_dotComplement_iff, (mem_columnSpace_iff A 0).2]
  rintro w ⟨z, rfl⟩
  rw [Matrix.mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, mulVec_mulVec,
    mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec, sub_self, zero_dotProduct]

/-- The projection matrix `P = A (Aᵀ A)⁻¹ Aᵀ` on the column space of `A`. -/
noncomputable def projMatrix (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

/-- Let `P` be the projection matrix on a subspace `W = C(A)` of `ℝ^m`. Then `P² = P` and
`Pᵀ = P`. The matrix `I - P` is the projection matrix on `W^⊥`, and `b = P b + (I - P) b` is
the splitting of `b` by `ℝ^m = W ⊕ W^⊥`.

In Lean: the columns of `A` are independent, as in the definition of `P`, and the projections
are for the dot product. -/
@[book "prop:orth-projection-matrix"]
theorem orth_projection_matrix (A : Matrix (Fin m) (Fin n) ℝ) (hA : LinIndep ℝ A.col) :
    projMatrix A * projMatrix A = projMatrix A ∧ (projMatrix A)ᵀ = projMatrix A ∧
      (∀ b, IsDotProjection (dotComplement (columnSpace A)) b ((1 - projMatrix A) *ᵥ b)) ∧
      ∀ b, IsDotProjection (columnSpace A) b (projMatrix A *ᵥ b) ∧
        b = projMatrix A *ᵥ b + (1 - projMatrix A) *ᵥ b := by
  obtain ⟨hU, hproj⟩ := (orth_gram_invertible A).2 hA
  have hd : IsUnit (Aᵀ * A).det := (isUnit_iff_isUnit_det _).mp hU
  have hP : ∀ b, projMatrix A *ᵥ b = A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) := fun b => by
    simp only [projMatrix, mulVec_mulVec, Matrix.mul_assoc]
  have hsplit : ∀ b, IsDotProjection (columnSpace A) b (projMatrix A *ᵥ b) := fun b => by
    rw [hP]
    exact hproj b
  refine ⟨?_, ?_, fun b => ⟨?_, ?_⟩, fun b => ⟨hsplit b, ?_⟩⟩
  · simp only [projMatrix]
    rw [show A * (Aᵀ * A)⁻¹ * Aᵀ * (A * (Aᵀ * A)⁻¹ * Aᵀ) =
      A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * (Aᵀ * A)⁻¹ * Aᵀ by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ hd, Matrix.mul_one]
  · simp [projMatrix, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  · rw [sub_mulVec, one_mulVec]
    exact (hsplit b).2
  · rw [sub_mulVec, one_mulVec, sub_sub_cancel, mem_dotComplement_iff]
    intro w hw
    rw [dotProduct_comm]
    exact hw _ (hsplit b).1
  · rw [sub_mulVec, one_mulVec, add_sub_cancel]

end MatrixProjection

/-! ### The Gram-Schmidt process -/

section GramSchmidt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

/-- The vectors `v j` of the Gram-Schmidt process on `a 0, ..., a (n-1)`:
`v j = a j - ∑_{i<j} ⟨a j, q i⟩ q i`, where `q i = v i / ‖v i‖`. -/
noncomputable def gsVec (a : Fin n → V) (j : Fin n) : V :=
  a j - ∑ i : {i : Fin n // i < j},
    ⟪a j, ‖gsVec a i‖⁻¹ • gsVec a i⟫_ℝ • (‖gsVec a i‖⁻¹ • gsVec a i)
termination_by j.val
decreasing_by exact i.2

/-- The unit vectors `q j = v j / r j j` of the Gram-Schmidt process, with `r j j = ‖v j‖`. -/
noncomputable def gsQ (a : Fin n → V) (j : Fin n) : V :=
  ‖gsVec a j‖⁻¹ • gsVec a j

/-- The numbers `r i j` of the Gram-Schmidt process: `r i j = ⟨a j, q i⟩` for `i < j`,
`r j j = ‖v j‖`, and `0` below the diagonal. -/
noncomputable def gsR (a : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i < j then ⟪a j, gsQ a i⟫_ℝ else if i = j then ‖gsVec a j‖ else 0

theorem gsVec_eq (a : Fin n → V) (j : Fin n) :
    gsVec a j = a j - ∑ i : {i : Fin n // i < j}, ⟪a j, gsQ a i⟫_ℝ • gsQ a i := by
  rw [gsVec]
  rfl

/-- The vectors `v j` of the book are Mathlib's `gramSchmidt`. -/
theorem gsVec_eq_gramSchmidt (a : Fin n → V) : gsVec a = InnerProductSpace.gramSchmidt ℝ a := by
  funext j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    rw [gsVec_eq, InnerProductSpace.gramSchmidt_def ℝ a j,
      Finset.sum_subtype (Finset.Iio j) (p := (· < j)) (F := inferInstance)
        (fun x => Finset.mem_Iio)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.starProjection_singleton, gsQ, ih i i.2, real_inner_smul_right, smul_smul,
      real_inner_comm]
    congr 1
    simp only [RCLike.ofReal_real_eq_id, id]
    field_simp

/-- The vectors `q j` of the book are Mathlib's `gramSchmidtNormed`. -/
theorem gsQ_eq_gramSchmidtNormed (a : Fin n → V) :
    gsQ a = InnerProductSpace.gramSchmidtNormed ℝ a := by
  funext j
  simp [gsQ, InnerProductSpace.gramSchmidtNormed, gsVec_eq_gramSchmidt]

/-- Let `a 0, ..., a (n-1)` be linearly independent vectors of an inner product space. Then each
`r j j` of the Gram-Schmidt algorithm is positive, the vectors `q 0, ..., q (n-1)` are
orthonormal, and `span(q 0, ..., q j) = span(a 0, ..., a j)` for each `j`. -/
@[book "thm:gram-schmidt"]
theorem gram_schmidt {a : Fin n → V} (ha : LinIndep ℝ a) :
    (∀ j, 0 < gsR a j j) ∧ IsOrthonormalList (gsQ a) ∧
      ∀ j : Fin n, Submodule.span ℝ (gsQ a '' Set.Iic j) = Submodule.span ℝ (a '' Set.Iic j) := by
  have hli := (linIndep_iff a).mp ha
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · simp only [gsR, of_apply, lt_irrefl, ite_false, ite_true, gsVec_eq_gramSchmidt]
    exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hli)
  · rw [isOrthonormalList_iff, gsQ_eq_gramSchmidtNormed]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal hli
  · rw [gsQ_eq_gramSchmidtNormed, InnerProductSpace.span_gramSchmidtNormed,
      InnerProductSpace.span_gramSchmidt_Iic]

/-- Each vector `a j` is `∑ i, r i j q i`: the Gram-Schmidt process writes the input in the new
basis with the numbers `r i j`. -/
theorem sum_gsR_smul_gsQ {a : Fin n → V} (ha : LinIndep ℝ a) (j : Fin n) :
    ∑ i, gsR a i j • gsQ a i = a j := by
  have hpos := (gram_schmidt ha).1 j
  have hv : ‖gsVec a j‖ ≠ 0 := by simpa [gsR] using hpos.ne'
  have hterm : ∀ i, gsR a i j • gsQ a i =
      (if i < j then ⟪a j, gsQ a i⟫_ℝ • gsQ a i else 0) +
        (if i = j then ‖gsVec a j‖ • gsQ a j else 0) := by
    intro i
    rcases lt_trichotomy i j with h | rfl | h
    · simp [gsR, h, h.ne]
    · simp [gsR]
    · simp [gsR, h.not_gt, h.ne']
  have hq : ‖gsVec a j‖ • gsQ a j = gsVec a j := by
    rw [gsQ, smul_smul, mul_inv_cancel₀ hv, one_smul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Fintype.sum_ite_eq', hq,
    ← Finset.sum_filter,
    Finset.sum_subtype _ (p := (· < j)) (F := inferInstance) (fun x => by simp), gsVec_eq,
    add_sub_cancel]

end GramSchmidt

/-! ### Orthonormal bases exist -/

section Exists

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Each finite-dimensional inner product space `V` has an orthonormal basis. Each orthonormal
list of `V` extends to an orthonormal basis of `V`.

In Lean: the list `q 0, ..., q (k-1)` is the start of the basis `q' 0, ..., q' (n-1)`. -/
@[book "cor:orth-basis-exists"]
theorem orth_basis_exists [FiniteDimensional ℝ V] :
    (∃ q : Fin (dim ℝ V) → V, IsOrthonormalBasis q) ∧
      ∀ {k : ℕ} (q : Fin k → V), IsOrthonormalList q →
        ∃ hk : k ≤ dim ℝ V, ∃ q' : Fin (dim ℝ V) → V, IsOrthonormalBasis q' ∧
          ∀ i, q' (Fin.castLE hk i) = q i := by
  refine ⟨⟨_, isOrthonormalBasis_orthonormalBasis (stdOrthonormalBasis ℝ V)⟩, fun {k} q hq => ?_⟩
  have hk : k ≤ dim ℝ V := by
    have := ((isOrthonormalList_iff q).mp hq).linearIndependent.fintype_card_le_finrank
    simpa [dim] using this
  let v : Fin (dim ℝ V) → V := fun i => if h : i.val < k then q ⟨i, h⟩ else 0
  have hvq : ∀ a : Fin k, v (Fin.castLE hk a) = q a := fun a => by simp [v]
  have hv : Orthonormal ℝ ((Set.range (Fin.castLE hk)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    simp only [Set.domRestrict_apply, hvq, hq a b]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [ite_eq_right hab,
        ite_eq_right fun h => hab (Fin.castLE_injective hk (congrArg Subtype.val h))]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  exact ⟨hk, ⇑b, isOrthonormalBasis_orthonormalBasis b, fun a => by rw [hb _ ⟨a, rfl⟩, hvq]⟩

/-- Let `W` be a subspace of a finite-dimensional inner product space `V`. Then each `b` in `V`
has an orthogonal projection on `W`, and `V = W ⊕ W^⊥`, `dim W + dim W^⊥ = dim V` and
`(W^⊥)^⊥ = W`.

In Lean: `V = W ⊕ W^⊥` is `IsCompl W Wᗮ`, as in Chapter 4. -/
@[book "cor:orth-complement-any"]
theorem orth_complement_any [FiniteDimensional ℝ V] (W : Submodule ℝ V) :
    (∀ b, ∃ p, IsOrthProjection W b p) ∧ IsCompl W Wᗮ ∧ dim ℝ W + dim ℝ Wᗮ = dim ℝ V ∧
      Wᗮᗮ = W :=
  ⟨fun b => ⟨W.starProjection b, (isOrthProjection_iff W b _).mpr rfl⟩, W.isCompl_orthogonal,
    W.finrank_add_finrank_orthogonal, W.orthogonal_orthogonal⟩

end Exists

/-! ### The factorization `A = QR` -/

section QR

variable {m n : ℕ}

/-- A QR factorization of an `m × n` matrix `A` is a product `A = QR` in which the `m × n`
matrix `Q` has orthonormal columns and the `n × n` matrix `R` is upper triangular.

In Lean: the columns of `Q` are orthonormal when `Qᵀ Q = I`, as
`isOrthonormalList_col_iff` shows. -/
@[book "def:qr-factorization"]
def IsQR (A Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A = Q * R ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular

/-- The columns of `Q` are orthonormal for the dot product exactly when `Qᵀ Q = I`. -/
theorem isOrthonormalList_col_iff (Q : Matrix (Fin m) (Fin n) ℝ) :
    IsOrthonormalList (fun j => toEuclidean (Q.col j)) ↔ Qᵀ * Q = 1 := by
  rw [← Matrix.ext_iff]
  simp [IsOrthonormalList, inner_toEuclidean, Matrix.mul_apply, Matrix.one_apply, dotProduct]

/-- An upper triangular matrix `D` with `Dᵀ D = I` is diagonal, with the entries `1` or `-1` on
the diagonal. -/
theorem eq_diagonal_of_orthogonal_upperTriangular {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : Dᵀ * D = 1) (hU : D.IsUpperTriangular) :
    (∀ i j, i ≠ j → D i j = 0) ∧ ∀ i, D i i = 1 ∨ D i i = -1 := by
  have hinv : D⁻¹ = Dᵀ := inv_eq_left_inv hD
  let := invertibleOfLeftInverse D Dᵀ hD
  have hT : Dᵀ.IsUpperTriangular := by
    rw [← hinv]
    exact blockTriangular_inv_of_blockTriangular hU
  have hoff : ∀ i j, i ≠ j → D i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hT h
    · exact hU h
  refine ⟨hoff, fun i => ?_⟩
  have h1 := congrFun (congrFun hD i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq, transpose_apply] at h1
  · exact mul_self_eq_one_iff.mp h1
  · intro k _ hk
    rw [transpose_apply, hoff k i hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Two factorizations `A = Q R` with positive numbers on the diagonal of `R` are equal. -/
theorem isQR_unique {A Q₁ Q₂ : Matrix (Fin m) (Fin n) ℝ} {R₁ R₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsQR A Q₁ R₁) (h₂ : IsQR A Q₂ R₂) (hp₁ : ∀ i, 0 < R₁ i i) (hp₂ : ∀ i, 0 < R₂ i i) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  obtain ⟨hA₁, hQ₁, hU₁⟩ := h₁
  obtain ⟨hA₂, hQ₂, hU₂⟩ := h₂
  have hdet : IsUnit R₁.det := by
    rw [det_of_isUpperTriangular hU₁]
    exact (Finset.prod_pos fun i _ => hp₁ i).ne'.isUnit
  let := invertibleOfIsUnitDet R₁ hdet
  obtain ⟨D, hD⟩ : ∃ D, D = R₂ * R₁⁻¹ := ⟨_, rfl⟩
  have hDR : D * R₁ = R₂ := by
    rw [hD, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hQD : Q₁ = Q₂ * D := by
    rw [hD, ← Matrix.mul_assoc, ← hA₂, hA₁, Matrix.mul_assoc, mul_nonsing_inv _ hdet,
      Matrix.mul_one]
  have hDU : D.IsUpperTriangular := by
    rw [hD]
    exact hU₂.mul (blockTriangular_inv_of_blockTriangular hU₁)
  have hDD : Dᵀ * D = 1 := by
    have := hQ₁
    rw [hQD, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂ᵀ, hQ₂, Matrix.one_mul]
      at this
    exact this
  obtain ⟨hoff, hdiag⟩ := eq_diagonal_of_orthogonal_upperTriangular hDD hDU
  have hD1 : ∀ i, D i i = 1 := by
    intro i
    have h := congrFun (congrFun hDR i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hoff i k hk.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    rcases hdiag i with h1 | h1
    · exact h1
    · have h2 := hp₂ i
      rw [← h, h1] at h2
      have h3 := hp₁ i
      linarith
  have hD : D = 1 := by
    ext i j
    by_cases hij : i = j
    · rw [hij, hD1, Matrix.one_apply_eq]
    · rw [hoff i j hij, Matrix.one_apply_ne hij]
  exact ⟨by rw [hQD, hD, Matrix.mul_one], by rw [← hDR, hD, Matrix.one_mul]⟩

/-- The columns of a matrix as vectors of `EuclideanSpace ℝ (Fin m)`, which is `ℝ^m` with the
dot product. -/
noncomputable def eucCols (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  toEuclidean (A.col j)

theorem linIndep_eucCols {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinIndep ℝ A.col) :
    LinIndep ℝ (eucCols A) := by
  rw [linIndep_iff] at hA ⊢
  exact hA.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

/-- The matrix `Q` of the Gram-Schmidt process on the columns of `A`: its columns are the
vectors `q j`. -/
noncomputable def qrQ (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => gsQ (eucCols A) j i

/-- The matrix `R` of the Gram-Schmidt process on the columns of `A`: its entries are the
numbers `r i j`. -/
noncomputable def qrR (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  gsR (eucCols A)

/-- Let `A` be an `m × n` matrix with linearly independent columns. Then there is exactly one
factorization `A = QR` in which `Q` is an `m × n` matrix with orthonormal columns and `R` is an
`n × n` upper triangular matrix with positive diagonal entries. The Gram-Schmidt process on the
columns of `A` gives it.

In Lean: the process gives `qrQ A` and `qrR A`. -/
@[book "thm:qr"]
theorem qr (A : Matrix (Fin m) (Fin n) ℝ) (hA : LinIndep ℝ A.col) :
    (∃! QR : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQR A QR.1 QR.2 ∧ ∀ i, 0 < QR.2 i i) ∧
      IsQR A (qrQ A) (qrR A) ∧ ∀ i, 0 < qrR A i i := by
  have ha := linIndep_eucCols hA
  have hgs := gram_schmidt ha
  have hex : IsQR A (qrQ A) (qrR A) ∧ ∀ i, 0 < qrR A i i := by
    refine ⟨⟨?_, ?_, fun i j h => ?_⟩, hgs.1⟩
    · ext i j
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x i) (sum_gsR_smul_gsQ ha j)
      simp only [eucCols, toEuclidean, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h
      rw [Matrix.mul_apply, show A i j = A.col j i from rfl, ← h]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · rw [← isOrthonormalList_col_iff]
      exact hgs.2.1
    · have h' : j < i := h
      simp [qrR, gsR, h'.not_gt, h'.ne']
  refine ⟨⟨(qrQ A, qrR A), hex, fun QR hQR => ?_⟩, hex⟩
  obtain ⟨h1, h2⟩ := isQR_unique hQR.1 hex.1 hQR.2 hex.2
  exact Prod.ext h1 h2

end QR

/-! ### Orthogonal matrices -/

section OrthogonalMatrix

variable {n : ℕ}

/-- An orthogonal matrix is a square `n × n` matrix `Q` with `Qᵀ Q = I`. -/
@[book "def:orthogonal-matrix"]
def IsOrthogonalMatrix (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ * Q = 1

/-- The orthogonal matrices of the book form Mathlib's `orthogonalGroup`. -/
theorem isOrthogonalMatrix_iff_mem (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsOrthogonalMatrix Q ↔ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).symm

/-- For a square `n × n` matrix `Q` these are equivalent:
1. `Qᵀ Q = I`;
2. `Q Qᵀ = I`, that is, `Q` is invertible and `Q⁻¹ = Qᵀ`;
3. `‖Q x‖ = ‖x‖` for every `x` in `ℝ^n`;
4. `(Q x) · (Q y) = x · y` for all `x`, `y` in `ℝ^n`. -/
@[book "prop:orthogonal-matrix"]
theorem orthogonal_matrix (Q : Matrix (Fin n) (Fin n) ℝ) :
    [Qᵀ * Q = 1, Q * Qᵀ = 1 ∧ IsUnit Q ∧ Q⁻¹ = Qᵀ, ∀ x, length (Q *ᵥ x) = length x,
      ∀ x y, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y].TFAE := by
  tfae_have 1 → 2 := fun h =>
    ⟨mul_eq_one_comm.mp h, (isUnit_iff_isUnit_det Q).mpr (isUnit_det_of_left_inverse h),
      inv_eq_left_inv h⟩
  tfae_have 2 → 1 := fun h => mul_eq_one_comm.mp h.1
  tfae_have 1 → 4 := fun h x y => by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, h, vecMul_one]
  tfae_have 4 → 3 := fun h x => by
    rw [length, length, h]
  tfae_have 3 → 4 := fun h x y => by
    have hsq : ∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := fun x => by
      rw [← length_sq, ← length_sq, h]
    have := hsq (x + y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsq] at this
    rw [dotProduct_comm (Q *ᵥ y) (Q *ᵥ x), dotProduct_comm y x] at this
    linarith
  tfae_have 4 → 1 := fun h => by
    ext i j
    have h1 := h (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one] at h1
    rw [show (Qᵀ * Q) i j = Q.col i ⬝ᵥ Q.col j from rfl, h1]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij, Ne.symm hij]
  tfae_finish

/-- Let `Q`, `Q₁` and `Q₂` be orthogonal `n × n` matrices. Then `Q₁ Q₂` and `Q⁻¹ = Qᵀ` are
orthogonal, and `det Q = 1` or `det Q = -1`. -/
@[book "prop:orth-matrix-group"]
theorem orth_matrix_group {Q Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthogonalMatrix Q)
    (h₁ : IsOrthogonalMatrix Q₁) (h₂ : IsOrthogonalMatrix Q₂) :
    IsOrthogonalMatrix (Q₁ * Q₂) ∧ Q⁻¹ = Qᵀ ∧ IsOrthogonalMatrix Q⁻¹ ∧
      (Q.det = 1 ∨ Q.det = -1) := by
  have hinv : Q⁻¹ = Qᵀ := inv_eq_left_inv hQ
  refine ⟨?_, hinv, ?_, ?_⟩
  · rw [IsOrthogonalMatrix, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, h₁,
      Matrix.one_mul, h₂]
  · rw [IsOrthogonalMatrix, hinv, transpose_transpose]
    exact mul_eq_one_comm.mp hQ
  · apply mul_self_eq_one_iff.mp
    have := congrArg det hQ
    rwa [det_mul, det_transpose, det_one] at this

/-- Real numbers `a`, `b` with `a² + b² = 1` are `cos θ` and `sin θ` for some angle `θ`. -/
theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linear_combination h
  have hz0 : (⟨a, b⟩ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hz
  exact ⟨Complex.arg ⟨a, b⟩, by rw [Complex.cos_arg hz0, hz, div_one],
    by rw [Complex.sin_arg, hz, div_one]⟩

/-- Each orthogonal `2 × 2` matrix is one of `[[cos θ, -sin θ], [sin θ, cos θ]]` (with
`det = 1`) or `[[cos θ, sin θ], [sin θ, -cos θ]]` (with `det = -1`) for some angle `θ`. The
first is the rotation by `θ`. The second is the reflection across the line through the origin
at the angle `θ/2`.

In Lean: the rotation takes the vector `r (cos φ, sin φ)` to `r (cos (φ + θ), sin (φ + θ))`. The
reflection keeps `u = (cos (θ/2), sin (θ/2))` and turns over `u' = (-sin (θ/2), cos (θ/2))`,
which is orthogonal to `u`. -/
@[book "prop:orth-two-by-two"]
theorem orth_two_by_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : IsOrthogonalMatrix Q) :
    (∃ θ : ℝ, (Q = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] ∧ Q.det = 1) ∨
      (Q = !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ] ∧ Q.det = -1)) ∧
      (∀ θ φ r : ℝ, !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] *ᵥ
        ![r * Real.cos φ, r * Real.sin φ] = ![r * Real.cos (φ + θ), r * Real.sin (φ + θ)]) ∧
      ∀ θ : ℝ, !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ] *ᵥ
          ![Real.cos (θ / 2), Real.sin (θ / 2)] = ![Real.cos (θ / 2), Real.sin (θ / 2)] ∧
        !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ] *ᵥ
          ![-Real.sin (θ / 2), Real.cos (θ / 2)] = -![-Real.sin (θ / 2), Real.cos (θ / 2)] := by
  refine ⟨?_, fun θ φ r => ?_, fun θ => ?_⟩
  · have e00 : Q 0 0 * Q 0 0 + Q 1 0 * Q 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 0
    have e01 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 1
    have e11 : Q 0 1 * Q 0 1 + Q 1 1 * Q 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 1) 1
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin (a := Q 0 0) (b := Q 1 0) (by linear_combination e00)
    have hb : Q 0 1 = -(Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * Q 1 0 := by
      linear_combination (-Q 0 1) * e00 + Q 0 0 * e01
    have hd : Q 1 1 = (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * Q 0 0 := by
      linear_combination (-Q 1 1) * e00 + Q 1 0 * e01
    have hl : (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) = 1 := by
      linear_combination (Q 0 1 ^ 2 + Q 1 1 ^ 2) * e00 + e11 -
        (Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1) * e01
    refine ⟨θ, ?_⟩
    rw [det_fin_two]
    rcases mul_self_eq_one_iff.mp hl with h | h
    · rw [h] at hb hd
      refine Or.inl ⟨?_, h⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hs, hb, hd]
    · rw [h] at hb hd
      refine Or.inr ⟨?_, h⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hs, hb, hd]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_add, Real.sin_add]
      <;> ring
  · have h := Real.sin_sq_add_cos_sq (θ / 2)
    have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr 1
      ring
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    rw [hc, hs]
    constructor
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · linear_combination (2 * Real.cos (θ / 2)) * h
      · ring
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linear_combination (-2 * Real.cos (θ / 2)) * h

end OrthogonalMatrix

/-! ### Householder reflections -/

section Householder

variable {m : ℕ}

/-- Let `v` be a nonzero vector of `ℝ^m`. The Householder reflection with the normal `v` is the
`m × m` matrix `H = I - 2 v vᵀ / (vᵀ v)`.

In Lean: the formula is defined for each `v`; the statements about it ask for `v ≠ 0`. -/
@[book "def:householder-reflection"]
noncomputable def householder (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

/-- The reflection subtracts twice the part along `v`: `H x = x - (2 (v · x) / (v · v)) v`. -/
theorem householder_mulVec (v x : Fin m → ℝ) :
    householder v *ᵥ x = x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v := by
  rw [householder, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]
  congr 2
  ring

/-- Let `H` be the Householder reflection with the normal `v`. Then `Hᵀ = H`, `Hᵀ H = H² = I`,
`H v = -v`, and `H w = w` for each `w` orthogonal to `v`. In particular `H` is orthogonal. -/
@[book "prop:orth-householder"]
theorem orth_householder {v : Fin m → ℝ} (hv : v ≠ 0) :
    (householder v)ᵀ = householder v ∧ (householder v)ᵀ * householder v = 1 ∧
      householder v * householder v = 1 ∧ householder v *ᵥ v = -v ∧
      (∀ w, v ⬝ᵥ w = 0 → householder v *ᵥ w = w) ∧ IsOrthogonalMatrix (householder v) := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
  have hT : (householder v)ᵀ = householder v := by
    simp [householder, transpose_sub, transpose_smul, transpose_vecMulVec]
  have hHH : householder v * householder v = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, one_mulVec]
    set x : Fin m → ℝ := Pi.single i 1
    rw [householder_mulVec, householder_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_sub, ← add_smul]
    have hc : 2 * (v ⬝ᵥ x) / (v ⬝ᵥ v) +
        2 * (v ⬝ᵥ x - 2 * (v ⬝ᵥ x) / (v ⬝ᵥ v) * (v ⬝ᵥ v)) / (v ⬝ᵥ v) = 0 := by
      field_simp
      ring
    rw [hc, zero_smul, sub_zero]
  refine ⟨hT, by rw [hT, hHH], hHH, ?_, fun w hw => ?_, by rw [IsOrthogonalMatrix, hT, hHH]⟩
  · rw [householder_mulVec, mul_div_assoc, div_self hvv, mul_one, two_smul]
    abel
  · rw [householder_mulVec, hw, mul_zero, zero_div, zero_smul, sub_zero]

/-- Let `x ≠ y` be vectors of `ℝ^m` with `‖x‖ = ‖y‖`, and let `H` be the Householder
reflection with the normal `v = x - y`. Then `H x = y`. -/
@[book "prop:orth-householder-target"]
theorem orth_householder_target {x y : Fin m → ℝ} (hne : x ≠ y) (h : length x = length y) :
    householder (x - y) *ᵥ x = y := by
  have hxy : x ⬝ᵥ x = y ⬝ᵥ y := by rw [← length_sq, ← length_sq, h]
  have hv : (x - y) ⬝ᵥ (x - y) ≠ 0 := fun h0 =>
    hne (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0))
  have hvx : (x - y) ⬝ᵥ (x - y) = 2 * ((x - y) ⬝ᵥ x) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
    linarith
  rw [householder_mulVec, ← hvx, div_self hv, one_smul, sub_sub_cancel]

end Householder

end Math3.A1
