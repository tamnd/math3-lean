/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Math3.Core

/-!
# A1 Chapter 1: Vectors

The statements of Chapter 1 of A1 Linear Algebra. A vector with `n` entries is a function
`Fin n → ℝ` (`Math3.A1.Vec n`). The dot product is `dotProduct` of Mathlib, written `u ⬝ᵥ v`,
and the cross product is `crossProduct` of Mathlib, written `u ⨯₃ v`.

Mathlib puts the sup norm on `Fin n → ℝ`, which is not the length of the book. So the book has
its own `Math3.A1.length v := √(v ⬝ᵥ v)`, and `length_eq_norm` proves that it is the norm of the
same vector in `EuclideanSpace ℝ (Fin n)`. The proofs of Cauchy-Schwarz, of the triangle
inequality and of the angle go through that bridge to the theorems of Mathlib on inner product
spaces.
-/

namespace Math3.A1

open Matrix

/-- A vector with `n` entries is a list of `n` real numbers: a function from `Fin n` to `ℝ`.
The type `Vec n` is the set `ℝ^n` of the book. -/
@[book "def:vector"]
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- The sum of two vectors of the book: `u + v = (u_1 + v_1, ..., u_n + v_n)`. -/
@[book "def:sum-and-multiple"]
def vecAdd (u v : Vec n) : Vec n :=
  fun i => u i + v i

/-- The scalar multiple of the book: `c v = (c v_1, ..., c v_n)`. -/
@[book "def:sum-and-multiple"]
def vecSmul (c : ℝ) (v : Vec n) : Vec n :=
  fun i => c * v i

/-- The sum of the book is the sum `u + v` of Mathlib. -/
theorem vecAdd_eq (u v : Vec n) : vecAdd u v = u + v :=
  rfl

/-- The scalar multiple of the book is the multiple `c • v` of Mathlib. -/
theorem vecSmul_eq (c : ℝ) (v : Vec n) : vecSmul c v = c • v :=
  rfl

/-- The sum and the scalar multiple act entry by entry. -/
theorem add_apply_and_smul_apply (u v : Vec n) (c : ℝ) (i : Fin n) :
    (u + v) i = u i + v i ∧ (c • v) i = c * v i :=
  ⟨rfl, rfl⟩

/-- The eight rules of vector arithmetic, in the order of the book. -/
@[book "prop:vector-arithmetic"]
theorem vector_arithmetic (u v w : Vec n) (c d : ℝ) :
    u + v = v + u ∧ (u + v) + w = u + (v + w) ∧ v + 0 = v ∧ v + -v = 0 ∧
      (1 : ℝ) • v = v ∧ (c * d) • v = c • d • v ∧ c • (u + v) = c • u + c • v ∧
      (c + d) • v = c • v + d • v :=
  ⟨add_comm u v, add_assoc u v w, add_zero v, add_neg_cancel v, one_smul ℝ v, mul_smul c d v,
    smul_add c u v, add_smul c d v⟩

/-! ## Linear combinations and span -/

/-- The linear combination `c 0 • v 0 + ⋯ + c (k - 1) • v (k - 1)` of the vectors `v i` with the
weights `c i`. -/
@[book "def:linear-combination"]
def linComb {k : ℕ} (c : Fin k → ℝ) (v : Fin k → Vec n) : Vec n :=
  ∑ i, c i • v i

/-- The span of the vectors `v i`: the set of all their linear combinations. -/
@[book "def:span"]
def span {k : ℕ} (v : Fin k → Vec n) : Set (Vec n) :=
  {x | ∃ c : Fin k → ℝ, linComb c v = x}

/-- The span of the book is the span `Submodule.span` of Mathlib. -/
theorem span_eq_submoduleSpan {k : ℕ} (v : Fin k → Vec n) :
    span v = (Submodule.span ℝ (Set.range v) : Set (Vec n)) := by
  ext x
  simp only [span, linComb, Set.mem_ofPred_eq, SetLike.mem_coe,
    Submodule.mem_span_range_iff_exists_fun]

/-- A span contains `0` and each of its vectors, and it is closed under sums and multiples. -/
@[book "prop:span-closed"]
theorem span_closed {k : ℕ} (v : Fin k → Vec n) :
    (0 : Vec n) ∈ span v ∧ (∀ i, v i ∈ span v) ∧
      (∀ x y, x ∈ span v → y ∈ span v → x + y ∈ span v) ∧
      (∀ (c : ℝ) x, x ∈ span v → c • x ∈ span v) := by
  simp only [span_eq_submoduleSpan, SetLike.mem_coe]
  exact ⟨Submodule.zero_mem _, fun i => Submodule.subset_span ⟨i, rfl⟩,
    fun _ _ => Submodule.add_mem _, fun c _ => Submodule.smul_mem _ c⟩

/-! ## The dot product and length -/

/-- The dot product of the book: `u · v = u_1 v_1 + u_2 v_2 + ... + u_n v_n`. -/
@[book "def:dot-product"]
def dot (u v : Vec n) : ℝ :=
  ∑ i, u i * v i

/-- The dot product of the book is `dotProduct` of Mathlib, written `u ⬝ᵥ v`. -/
theorem dot_eq_dotProduct (u v : Vec n) : dot u v = u ⬝ᵥ v :=
  rfl

/-- The dot product `dotProduct` of Mathlib is the sum of the products of the entries. -/
theorem dotProduct_eq_sum (u v : Vec n) : u ⬝ᵥ v = ∑ i, u i * v i :=
  rfl

/-- The dot product of a vector with itself is not negative. -/
theorem dot_self_nonneg (v : Vec n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The rules of the dot product: symmetry, linearity in the first vector, and positivity. -/
@[book "prop:dot-product-rules"]
theorem dot_rules (u v w : Vec n) (c : ℝ) :
    u ⬝ᵥ v = v ⬝ᵥ u ∧ (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w ∧ (c • u) ⬝ᵥ v = c * (u ⬝ᵥ v) ∧
      0 ≤ v ⬝ᵥ v ∧ (v ⬝ᵥ v = 0 ↔ v = 0) :=
  ⟨dotProduct_comm u v, add_dotProduct u v w, by rw [smul_dotProduct, smul_eq_mul],
    dot_self_nonneg v, dotProduct_self_eq_zero⟩

/-- The length of a vector: the square root of its dot product with itself. -/
@[book "def:length"]
noncomputable def length (v : Vec n) : ℝ :=
  √(v ⬝ᵥ v)

theorem length_nonneg (v : Vec n) : 0 ≤ length v :=
  Real.sqrt_nonneg _

theorem length_sq (v : Vec n) : length v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dot_self_nonneg v)

/-- The same vector in `EuclideanSpace ℝ (Fin n)`, where the norm is the length of the book. -/
abbrev toEuclidean (v : Vec n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 v

theorem toEuclidean_add (u v : Vec n) : toEuclidean (u + v) = toEuclidean u + toEuclidean v :=
  rfl

theorem toEuclidean_smul (c : ℝ) (v : Vec n) : toEuclidean (c • v) = c • toEuclidean v :=
  rfl

theorem toEuclidean_injective : Function.Injective (toEuclidean (n := n)) :=
  WithLp.toLp_injective 2

/-- The inner product of `EuclideanSpace ℝ (Fin n)` is the dot product. -/
theorem inner_toEuclidean (u v : Vec n) : inner ℝ (toEuclidean u) (toEuclidean v) = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

/-- The length of the book is the norm of `EuclideanSpace ℝ (Fin n)`. -/
theorem length_eq_norm (v : Vec n) : length v = ‖toEuclidean v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_toEuclidean, length]

/-- The length of `c • v` is `|c|` times the length of `v`, and only `0` has length `0`. -/
@[book "prop:length-rules"]
theorem length_rules (v : Vec n) (c : ℝ) :
    length (c • v) = |c| * length v ∧ (length v = 0 ↔ v = 0) := by
  refine ⟨?_, ?_⟩
  · rw [length_eq_norm, length_eq_norm, toEuclidean_smul, norm_smul, Real.norm_eq_abs]
  · rw [length, Real.sqrt_eq_zero (dot_self_nonneg v), dotProduct_self_eq_zero]

/-- Two vectors are orthogonal when their dot product is `0`. -/
@[book "def:orthogonal"]
def Orthogonal (u v : Vec n) : Prop :=
  u ⬝ᵥ v = 0

/-- Pythagoras for vectors. -/
@[book "prop:pythagoras"]
theorem pythagoras {u v : Vec n} (h : Orthogonal u v) :
    length (u + v) ^ 2 = length u ^ 2 + length v ^ 2 := by
  rw [length_sq, length_sq, length_sq, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm v u, show u ⬝ᵥ v = 0 from h]
  ring

/-! ## Cauchy-Schwarz, the angle and the triangle inequality -/

/-- The Cauchy-Schwarz inequality, with its case of equality: equality holds exactly when one of
the two vectors is a multiple of the other. -/
@[book "thm:cauchy-schwarz"]
theorem cauchy_schwarz (u v : Vec n) :
    |u ⬝ᵥ v| ≤ length u * length v ∧
      (|u ⬝ᵥ v| = length u * length v ↔ (∃ r : ℝ, u = r • v) ∨ ∃ r : ℝ, v = r • u) := by
  refine ⟨?_, ?_⟩
  · rw [length_eq_norm, length_eq_norm, ← inner_toEuclidean]
    exact abs_real_inner_le_norm _ _
  rcases eq_or_ne u 0 with rfl | hu
  · exact iff_of_true (by simp [length]) (Or.inl ⟨0, by simp⟩)
  rcases eq_or_ne v 0 with rfl | hv
  · exact iff_of_true (by simp [length]) (Or.inr ⟨0, by simp⟩)
  have h := norm_inner_eq_norm_iff (𝕜 := ℝ) (x := toEuclidean u) (y := toEuclidean v)
    (fun h => hu (toEuclidean_injective h)) (fun h => hv (toEuclidean_injective h))
  rw [Real.norm_eq_abs, inner_toEuclidean, ← length_eq_norm, ← length_eq_norm] at h
  have e : ∀ r : ℝ, toEuclidean v = r • toEuclidean u ↔ v = r • u := fun r => by
    rw [← toEuclidean_smul]
    exact toEuclidean_injective.eq_iff
  simp only [e] at h
  rw [h]
  constructor
  · rintro ⟨r, -, hr⟩
    exact Or.inr ⟨r, hr⟩
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · have hr0 : r ≠ 0 := by
        rintro rfl
        exact hu (by simpa using hr)
      refine ⟨r⁻¹, inv_ne_zero hr0, ?_⟩
      rw [hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    · have hr0 : r ≠ 0 := by
        rintro rfl
        exact hv (by simpa using hr)
      exact ⟨r, hr0, hr⟩

/-- The angle between two vectors: the number in `[0, π]` whose cosine is
`(u ⬝ᵥ v) / (length u * length v)`. -/
@[book "def:angle"]
noncomputable def angle (u v : Vec n) : ℝ :=
  Real.arccos (u ⬝ᵥ v / (length u * length v))

/-- The angle of the book is the angle `InnerProductGeometry.angle` of Mathlib. -/
theorem angle_eq_innerProductGeometry_angle (u v : Vec n) :
    angle u v = InnerProductGeometry.angle (toEuclidean u) (toEuclidean v) := by
  rw [angle, InnerProductGeometry.angle, inner_toEuclidean, length_eq_norm, length_eq_norm]

theorem cos_angle (u v : Vec n) : Real.cos (angle u v) = u ⬝ᵥ v / (length u * length v) := by
  rw [angle_eq_innerProductGeometry_angle, InnerProductGeometry.cos_angle, inner_toEuclidean,
    length_eq_norm, length_eq_norm]

theorem angle_nonneg (u v : Vec n) : 0 ≤ angle u v :=
  Real.arccos_nonneg _

theorem angle_le_pi (u v : Vec n) : angle u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The triangle inequality. -/
@[book "thm:triangle-inequality"]
theorem triangle_inequality (u v : Vec n) : length (u + v) ≤ length u + length v := by
  rw [length_eq_norm, length_eq_norm, length_eq_norm, toEuclidean_add]
  exact norm_add_le _ _

/-- The parallelogram law. -/
@[book "prop:parallelogram-law"]
theorem parallelogram_law (u v : Vec n) :
    length (u + v) ^ 2 + length (u - v) ^ 2 = 2 * length u ^ 2 + 2 * length v ^ 2 := by
  simp only [length_sq, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm v u]
  ring

/-! ## Lines and planes -/

/-- The line through `p` in the direction `d`. The book asks `d ≠ 0`; for `d = 0` the set is the
point `p`. -/
@[book "def:line"]
def line (p d : Vec n) : Set (Vec n) :=
  {x | ∃ t : ℝ, x = p + t • d}

/-- The plane with the normal equation `nv ⬝ᵥ x = c`. The book asks `nv ≠ 0`. -/
@[book "def:plane"]
def plane (nv : Vec 3) (c : ℝ) : Set (Vec 3) :=
  {x | nv ⬝ᵥ x = c}

/-- The distance from a point `q` to a plane: the point `f` lies in the plane, it is the point
of the plane nearest to `q`, and its distance to `q` is `|nv ⬝ᵥ q - c| / length nv`. -/
@[book "prop:point-plane-distance"]
theorem point_plane_distance {nv : Vec 3} (hn : nv ≠ 0) (c : ℝ) (q f : Vec 3)
    (hf : f = q - ((nv ⬝ᵥ q - c) / length nv ^ 2) • nv) :
    f ∈ plane nv c ∧ (∀ x ∈ plane nv c, length (q - f) ≤ length (q - x)) ∧
      length (q - f) = |nv ⬝ᵥ q - c| / length nv := by
  have hpos : 0 < nv ⬝ᵥ nv :=
    lt_of_le_of_ne (dot_self_nonneg nv) fun h => hn (dotProduct_self_eq_zero.mp h.symm)
  have hL : 0 < length nv := Real.sqrt_pos.mpr hpos
  have hqf : q - f = ((nv ⬝ᵥ q - c) / length nv ^ 2) • nv := by
    rw [hf, sub_sub_cancel]
  have hfc : nv ⬝ᵥ f = c := by
    rw [hf, dotProduct_sub, dotProduct_smul, smul_eq_mul, length_sq]
    field_simp
    ring
  refine ⟨hfc, fun x hx => ?_, ?_⟩
  · have hx' : nv ⬝ᵥ x = c := hx
    have horth : (q - f) ⬝ᵥ (f - x) = 0 := by
      rw [hqf, smul_dotProduct, dotProduct_sub, hfc, hx', sub_self, smul_zero]
    have hsplit : q - x = (q - f) + (f - x) := by abel
    apply Real.sqrt_le_sqrt
    rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm (f - x) (q - f), horth]
    linarith [dot_self_nonneg (f - x)]
  · rw [hqf, (length_rules nv _).1, abs_div, abs_of_pos (pow_pos hL 2)]
    field_simp

/-! ## The cross product -/

/-- The cross product of the book:
`u × v = (u_2 v_3 - u_3 v_2, u_3 v_1 - u_1 v_3, u_1 v_2 - u_2 v_1)`. The entries of the book are
numbered from 1, those of `Fin 3` from 0. -/
@[book "def:cross-product"]
def cross (u v : Vec 3) : Vec 3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The cross product of the book is `crossProduct` of Mathlib, written `u ⨯₃ v`. -/
theorem cross_eq_crossProduct (u v : Vec 3) : cross u v = u ⨯₃ v :=
  (cross_apply u v).symm

/-- The cross product `crossProduct` of Mathlib has the entries of the book. -/
theorem cross_def (u v : Vec 3) :
    u ⨯₃ v = ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] :=
  cross_apply u v

/-- The rules of the cross product: it changes sign when the factors change places, and it is
linear in the first factor. -/
@[book "prop:cross-rules"]
theorem cross_rules (u v w : Vec 3) (c : ℝ) :
    v ⨯₃ u = -(u ⨯₃ v) ∧ u ⨯₃ u = 0 ∧ (u + v) ⨯₃ w = u ⨯₃ w + v ⨯₃ w ∧
      (c • u) ⨯₃ v = c • (u ⨯₃ v) :=
  ⟨(cross_anticomm u v).symm, cross_self u, by rw [map_add, LinearMap.add_apply],
    by rw [map_smul, LinearMap.smul_apply]⟩

/-- The cross product is orthogonal to its two factors, its length satisfies Lagrange's identity,
and its length is `length u * length v * sin θ`, the area of the parallelogram on `u` and `v`. -/
@[book "prop:cross-orthogonal"]
theorem cross_orthogonal (u v : Vec 3) :
    (u ⨯₃ v) ⬝ᵥ u = 0 ∧ (u ⨯₃ v) ⬝ᵥ v = 0 ∧
      length (u ⨯₃ v) ^ 2 = length u ^ 2 * length v ^ 2 - (u ⬝ᵥ v) ^ 2 ∧
      length (u ⨯₃ v) = length u * length v * Real.sin (angle u v) := by
  refine ⟨by rw [dotProduct_comm, dot_self_cross], by rw [dotProduct_comm, dot_cross_self], ?_, ?_⟩
  · rw [length_sq, length_sq, length_sq, cross_dot_cross, dotProduct_comm v u]
    ring
  · have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm (toEuclidean u) (toEuclidean v)
    rw [← angle_eq_innerProductGeometry_angle, inner_toEuclidean, inner_toEuclidean,
      inner_toEuclidean, ← length_eq_norm, ← length_eq_norm] at h
    rw [mul_comm (length u * length v), h, length, cross_dot_cross, dotProduct_comm v u]

/-- The triple product: its six terms, and its value under a cyclic change of the factors. It is
the determinant of the three vectors (`triple_product_eq_det` of Mathlib), which Chapter 7 proves
again. -/
@[book "prop:triple-product"]
theorem triple_product (u v w : Vec 3) :
    u ⬝ᵥ v ⨯₃ w = u 0 * v 1 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 0 * v 2 * w 1
        - u 1 * v 0 * w 2 - u 2 * v 1 * w 0 ∧
      u ⬝ᵥ v ⨯₃ w = v ⬝ᵥ w ⨯₃ u ∧ u ⬝ᵥ v ⨯₃ w = w ⬝ᵥ u ⨯₃ v := by
  refine ⟨?_, triple_product_permutation u v w, ?_⟩
  · rw [cross_apply, vec3_dotProduct]
    norm_num
    ring
  · rw [triple_product_permutation, triple_product_permutation]

/-- The triple product is the determinant of the matrix with the rows `u`, `v`, `w`. -/
theorem triple_product_eq_det' (u v w : Vec 3) : u ⬝ᵥ v ⨯₃ w = Matrix.det ![u, v, w] :=
  triple_product_eq_det u v w

end Math3.A1
