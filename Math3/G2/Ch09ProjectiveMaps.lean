/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Math3.G2.Ch08ProjectivePlane

/-!
# G2 Chapter 9: Projective maps, the cross ratio and the fundamental theorem

The statements of Chapter 9 of G2 Classical Geometry. The projective space of `V` is
Mathlib's `ℙ F V`, and `PGL_n(F)` is Mathlib's `Matrix.ProjGenLinGroup (Fin n) F`, the
quotient of `GL_n(F)` by its center, which is the group of the scalar matrices. A point of a
line is given by a vector of `F²` in a basis of the line, the bracket `|u v|` is `det2 u v`,
and a projective map of lines is an invertible `2 × 2` matrix. Collineations, perspectivities
and projectivities are stated in an abstract plane with the points `P`, the lines `L` and the
incidence `p ∈ l`, as in Chapter 8.

Not stated: affine maps as projective maps (`prop:pmap-affine-maps`), the matrices that give
the same map (`prop:pmap-pgl-kernel`), frames fix projective maps (`thm:pmap-frame`), the
fundamental theorem (`thm:pmap-fundamental`), the six values of the cross ratio
(`thm:pmap-six-values`), the complete quadrangle (`prop:pmap-complete-quadrilateral`),
perspectivities are projective (`prop:pmap-perspectivity-projective`), three points fix a map of
lines (`thm:pmap-three-points`), maps of lines as products of perspectivities
(`thm:pmap-perspectivity-product`), the normal form and the parametrization of a conic
(`thm:pmap-conic-normal-form`, `prop:pmap-conic-parametrization`), Steiner's construction
(`thm:pmap-steiner`), polars and tangent lines (`prop:pmap-polar-symmetry`), and the theorems of
Pascal and Brianchon (`thm:pmap-pascal`, `thm:pmap-brianchon`). They need the coordinates of
the points of `ℙ² F` as classes of vectors, the order of `ℝ` for the fundamental theorem, and
the intersection of lines and conics, and they are left for a later pass.
-/

namespace Math3.G2

open Module Matrix
open scoped LinearAlgebra.Projectivization MatrixGroups

/-! ### Projective transformations -/

/-- The projective transformation `[v] ↦ [A v]` of an invertible linear map `A`. -/
@[book "def:pmap-projective-transformation"]
def projTrans {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] (A : V ≃ₗ[F] V) :
    ℙ F V → ℙ F V :=
  Projectivization.map (A : V →ₗ[F] V) A.injective

/-- The projective linear group `PGL_n(F)`: the quotient of `GL_n(F)` by its center. -/
@[book "def:pmap-pgl"]
abbrev ProjLinGroup (n : ℕ) (F : Type*) [Field F] : Type _ := Matrix.ProjGenLinGroup (Fin n) F

/-- The center of `GL_n(F)`, by which `PGL_n(F)` is the quotient, is the group of the scalar
matrices `λ I` with `λ ≠ 0`. -/
theorem center_GL_eq_scalars (n : ℕ) (F : Type*) [Field F] :
    Subgroup.center (GL (Fin n) F) = (Matrix.GeneralLinearGroup.scalar (Fin n)).range :=
  Matrix.GeneralLinearGroup.center_eq_range_scalar

/-- A collineation of a plane: a bijection of the points that maps each line onto a line. -/
@[book "def:pmap-collineation"]
def IsCollineation {P : Type*} (L : Type*) [Membership P L] (f : P → P) : Prop :=
  Function.Bijective f ∧ ∀ l : L, ∃ m : L, f '' {p | p ∈ l} = {p | p ∈ m}

/-- A projective frame of `ℙⁿ F`: `n + 2` points such that any `n + 1` of them are spanned by
linearly independent vectors. -/
@[book "def:pmap-frame"]
def IsProjFrame {F : Type*} [Field F] {n : ℕ} (P : Fin (n + 2) → ℙ F (Fin (n + 1) → F)) :
    Prop :=
  ∀ i : Fin (n + 2), LinearIndependent F (fun j : {j // j ≠ i} => (P j).rep)

/-! ### The cross ratio -/

section CrossRatio

variable {F : Type*} [Field F]

/-- The bracket `|u v|`: the determinant with the columns `u` and `v`. -/
def det2 (u v : Fin 2 → F) : F := u 0 * v 1 - u 1 * v 0

/-- The cross ratio `(A, B; C, D) = |c a| |d b| / (|c b| |d a|)` of the points `[a]`, `[b]`,
`[c]`, `[d]` of a line. -/
@[book "def:pmap-cross-ratio"]
def crossRatio (a b c d : Fin 2 → F) : F := det2 c a * det2 d b / (det2 c b * det2 d a)

theorem det2_smul (r s : F) (u v : Fin 2 → F) : det2 (r • u) (s • v) = r * s * det2 u v := by
  simp only [det2, Pi.smul_apply, smul_eq_mul]
  ring

theorem det2_mulVec (M : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    det2 (M *ᵥ u) (M *ᵥ v) = M.det * det2 u v := by
  simp only [det2, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

theorem crossRatio_scale {k : F} (hk : k ≠ 0) (a b c d : Fin 2 → F) (x y z w : F)
    (h1 : det2 c a * det2 d b * k = x * y) (h2 : det2 c b * det2 d a * k = z * w) :
    x * y / (z * w) = crossRatio a b c d := by
  rw [crossRatio, ← h1, ← h2, mul_div_mul_right _ _ hk]

/-- The cross ratio does not depend on the vectors that give the points or on the basis of the
line. In the coordinate `t ↦ [t : 1]` it is `(c - a)(d - b) / ((c - b)(d - a))`, and when one
point is `∞ = [1 : 0]` the factors that contain it are left out. -/
@[book "lem:pmap-cross-ratio-coordinates"]
theorem crossRatio_coordinates :
    (∀ (a b c d : Fin 2 → F) (r s t u : F), r ≠ 0 → s ≠ 0 → t ≠ 0 → u ≠ 0 →
      crossRatio (r • a) (s • b) (t • c) (u • d) = crossRatio a b c d) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) F) (a b c d : Fin 2 → F), M.det ≠ 0 →
      crossRatio (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) (M *ᵥ d) = crossRatio a b c d) ∧
    (∀ a b c d : F, crossRatio ![a, 1] ![b, 1] ![c, 1] ![d, 1] =
      (c - a) * (d - b) / ((c - b) * (d - a))) ∧
    (∀ b c d : F, crossRatio ![1, 0] ![b, 1] ![c, 1] ![d, 1] = (d - b) / (c - b)) ∧
    (∀ a c d : F, crossRatio ![a, 1] ![1, 0] ![c, 1] ![d, 1] = (c - a) / (d - a)) ∧
    (∀ a b d : F, crossRatio ![a, 1] ![b, 1] ![1, 0] ![d, 1] = (d - b) / (d - a)) ∧
    (∀ a b c : F, crossRatio ![a, 1] ![b, 1] ![c, 1] ![1, 0] = (c - a) / (c - b)) := by
  refine ⟨fun a b c d r s t u hr hs ht hu => ?_, fun M a b c d hM => ?_, fun a b c d => ?_,
    fun b c d => ?_, fun a c d => ?_, fun a b d => ?_, fun a b c => ?_⟩
  · have hk : r * s * t * u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) ht) hu
    rw [crossRatio, det2_smul, det2_smul, det2_smul, det2_smul]
    refine crossRatio_scale hk a b c d _ _ _ _ ?_ ?_ <;> ring
  · rw [crossRatio, det2_mulVec, det2_mulVec, det2_mulVec, det2_mulVec]
    refine crossRatio_scale (pow_ne_zero 2 hM) a b c d _ _ _ _ ?_ ?_ <;> ring
  · simp [crossRatio, det2]
  · rw [crossRatio]
    simp only [det2, cons_val_zero, cons_val_one, mul_one, mul_zero, sub_zero, zero_sub,
      one_mul]
    rw [mul_comm (-1 : F), mul_comm (c - b), mul_div_mul_right _ _ (neg_ne_zero.2 one_ne_zero)]
  · rw [crossRatio]
    simp only [det2, cons_val_zero, cons_val_one, mul_one, mul_zero, sub_zero, zero_sub,
      one_mul]
    rw [mul_div_mul_left _ _ (neg_ne_zero.2 one_ne_zero)]
  · rw [crossRatio]
    simp only [det2, cons_val_zero, cons_val_one, mul_one, mul_zero, sub_zero, zero_sub,
      one_mul]
  · rw [crossRatio]
    simp only [det2, cons_val_zero, cons_val_one, mul_one, mul_zero, sub_zero, zero_sub,
      one_mul]

/-- A projective map of lines, given by an invertible `2 × 2` matrix, keeps the cross ratio. -/
@[book "thm:pmap-cross-ratio-invariant"]
theorem crossRatio_mulVec (M : Matrix (Fin 2) (Fin 2) F) (hM : M.det ≠ 0)
    (a b c d : Fin 2 → F) :
    crossRatio (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) (M *ᵥ d) = crossRatio a b c d :=
  crossRatio_coordinates.2.1 M a b c d hM

/-- Four distinct points of a line form a harmonic quadruple when their cross ratio is `-1`.
Two points `[u]`, `[v]` are distinct when `|u v| ≠ 0`. -/
@[book "def:pmap-harmonic"]
def IsHarmonic (a b c d : Fin 2 → F) : Prop :=
  det2 a b ≠ 0 ∧ det2 a c ≠ 0 ∧ det2 a d ≠ 0 ∧ det2 b c ≠ 0 ∧ det2 b d ≠ 0 ∧ det2 c d ≠ 0 ∧
    crossRatio a b c d = -1

end CrossRatio

/-! ### Perspectivities -/

section Perspectivity

variable {P : Type*} (L : Type*) [Membership P L]

/-- The perspectivity from `ℓ` to `m` with the centre `O`, for distinct lines `ℓ`, `m` and a
point `O` on neither: the map `f` that sends each point `X` of `ℓ` to the point of `m` on the
line `OX`. -/
@[book "def:pmap-perspectivity"]
def IsPerspectivity (ℓ m : L) (O : P) (f : P → P) : Prop :=
  ℓ ≠ m ∧ O ∉ ℓ ∧ O ∉ m ∧ ∀ X, X ∈ ℓ → f X ∈ m ∧ Collinear3 L O X (f X)

/-- A chain of perspectivities `ℓ = ℓ₀ → ℓ₁ → ⋯ → ℓₖ = m` and the product of its maps. -/
inductive PerspChain : L → L → (P → P) → Prop
  | refl (ℓ : L) : PerspChain ℓ ℓ id
  | step {ℓ m n : L} {f g : P → P} {O : P} :
      PerspChain ℓ m f → IsPerspectivity L m n O g → PerspChain ℓ n (g ∘ f)

/-- A projectivity from `ℓ` to `m`: on the points of `ℓ`, a product of finitely many
perspectivities. -/
@[book "def:pmap-projectivity"]
def IsProjectivity (ℓ m : L) (f : P → P) : Prop :=
  ∃ g, PerspChain L ℓ m g ∧ ∀ X, X ∈ ℓ → f X = g X

end Perspectivity

/-! ### Projective conics -/

section Conic

variable {F : Type*} [Field F]

/-- The projective conic `C_S = {[x] : xᵀ S x = 0}` of a `3 × 3` matrix `S`. -/
@[book "def:pmap-projective-conic"]
def projConic (S : Matrix (Fin 3) (Fin 3) F) : Set (ℙ F (Fin 3 → F)) :=
  {p | p.rep ⬝ᵥ (S *ᵥ p.rep) = 0}

/-- The conditions of a projective conic: `S` is symmetric and invertible and `C_S` is not
empty. -/
def IsProjConic (S : Matrix (Fin 3) (Fin 3) F) : Prop :=
  S.IsSymm ∧ S.det ≠ 0 ∧ (projConic S).Nonempty

/-- The polar of the point `P = [p]` with respect to `C_S`: the points `[x]` with
`pᵀ S x = 0`. -/
@[book "def:pmap-polar"]
def polar (S : Matrix (Fin 3) (Fin 3) F) (p : ℙ F (Fin 3 → F)) : Set (ℙ F (Fin 3 → F)) :=
  {x | p.rep ⬝ᵥ (S *ᵥ x.rep) = 0}

end Conic

end Math3.G2
