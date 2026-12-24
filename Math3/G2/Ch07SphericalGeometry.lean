/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith
import Math3.Core

/-!
# G2 Chapter 7: Spherical geometry

The statements of Chapter 7 of G2 Classical Geometry. The sphere `S²` is the set of the unit
vectors of `𝔼³ = EuclideanSpace ℝ (Fin 3)`, and a point of `S²` is a vector `x` with `‖x‖ = 1`.
The spherical distance is `arccos ⟪x, y⟫`, which for unit vectors is Mathlib's `angle x y`. The
angle of a triangle at `C` is the angle between the tangent vectors `A - ⟪A, C⟫ C` and
`B - ⟪B, C⟫ C` of the arcs `CA` and `CB`. The lune is stated at the pole `N = e₃`, between the
half great circles of the longitudes `0` and `θ`; each other lune is its image under an isometry.
The triangle inequality is stated without its case of equality.

Not stated: the points of two great circles (`prop:sph-great-circles-meet`), the isometries of
the sphere as the group `O(3)` (`thm:sph-isometries`), the three reflections
(`thm:sph-three-reflections`), polar duality and the dual law of cosines
(`prop:sph-polar-duality`, `thm:sph-dual-law-cosines`), the law of sines (`thm:sph-law-sines`),
small triangles (`prop:sph-small-triangles`), the areas of lunes and triangles
(`prop:sph-lune-area`, `thm:sph-girard`, `cor:sph-no-similar`), Euler's formula
(`thm:sph-legendre-euler`), the images of circles under the stereographic projection and its
angles (`thm:sph-stereographic-circles`, `thm:sph-stereographic-conformal`), and the lines of the
elliptic plane (`prop:sph-elliptic-lines`). They need the cross product, the extension of an
isometry of `S²` to a linear map, the surface measure of `S²`, polyhedra and the derivative of the
projection, and they are left for a later pass.
-/

namespace Math3.G2

open InnerProductGeometry Real

open scoped RealInnerProductSpace

local notation "𝔼³" => EuclideanSpace ℝ (Fin 3)

/-! ### Great circles and the spherical distance -/

/-- The great circle with the pole `n`: the unit vectors `x` with `⟪n, x⟫ = 0`. -/
@[book "def:sph-great-circle"]
def greatCircle (n : 𝔼³) : Set 𝔼³ :=
  {x | ‖x‖ = 1 ∧ ⟪n, x⟫ = 0}

/-- The antipode `-x` of a point `x` of the sphere. -/
@[book "def:sph-antipodal"]
def antipode (x : 𝔼³) : 𝔼³ :=
  -x

theorem norm_antipode (x : 𝔼³) : ‖antipode x‖ = ‖x‖ :=
  norm_neg x

/-- The spherical distance `d(x, y) = arccos ⟪x, y⟫`. -/
@[book "def:sph-distance"]
noncomputable def sphDist (x y : 𝔼³) : ℝ :=
  arccos ⟪x, y⟫

theorem inner_bounds {x y : 𝔼³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at h
  exact abs_le.1 h

theorem sphDist_eq_angle {x y : 𝔼³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : sphDist x y = angle x y := by
  rw [sphDist, angle, hx, hy, mul_one, div_one]

/-- The triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)` on the sphere.

Partial: The case of equality is left out: when `d(x, y) + d(y, z) ≤ π`, equality holds exactly
when `y` lies on the arc `xz`. -/
@[book "thm:sph-triangle-inequality"]
theorem sphDist_triangle {x y z : 𝔼³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    sphDist x z ≤ sphDist x y + sphDist y z := by
  rw [sphDist_eq_angle hx hz, sphDist_eq_angle hx hy, sphDist_eq_angle hy hz]
  exact angle_le_angle_add_angle x y z

/-! ### Isometries and reflections -/

/-- An isometry of the sphere: a map that sends `S²` to `S²` and keeps the spherical distance. -/
@[book "def:sph-isometry"]
def IsSphIsometry (f : 𝔼³ → 𝔼³) : Prop :=
  (∀ x, ‖x‖ = 1 → ‖f x‖ = 1) ∧
    ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → sphDist (f x) (f y) = sphDist x y

/-- The reflection `σ(x) = x - 2 ⟪x, n⟫ n` in the great circle with the pole `n`. -/
@[book "def:sph-reflection"]
noncomputable def sphRefl (n x : 𝔼³) : 𝔼³ :=
  x - (2 * ⟪x, n⟫) • n

theorem sphRefl_neg (n x : 𝔼³) : sphRefl (-n) x = sphRefl n x := by
  simp [sphRefl, inner_neg_right]

theorem sphRefl_swap_left {x y : 𝔼³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    sphRefl (‖x - y‖⁻¹ • (x - y)) x = y := by
  have hd0 : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  have hd : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫) := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  have hi : ⟪x, x - y⟫ = 1 - ⟪x, y⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]
    ring
  have hc : 2 * (‖x - y‖⁻¹ * (1 - ⟪x, y⟫)) * ‖x - y‖⁻¹ = 1 := by
    have e : 2 * (‖x - y‖⁻¹ * (1 - ⟪x, y⟫)) * ‖x - y‖⁻¹ = 2 * (1 - ⟪x, y⟫) / ‖x - y‖ ^ 2 := by
      ring
    rw [e, ← hd, div_self (pow_ne_zero 2 hd0)]
  rw [sphRefl, real_inner_smul_right, hi, smul_smul, hc, one_smul, sub_sub_cancel]

/-- For `x ≠ y` on the sphere, the reflection in the great circle `C` with the pole
`(x - y) / |x - y|` swaps `x` and `y`, and a point `z` has `d(z, x) = d(z, y)` exactly when it
lies on `C`. -/
@[book "lem:sph-swap"]
theorem sphRefl_swap {x y : 𝔼³} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    sphRefl (‖x - y‖⁻¹ • (x - y)) x = y ∧ sphRefl (‖x - y‖⁻¹ • (x - y)) y = x ∧
      ∀ z : 𝔼³, ‖z‖ = 1 →
        (sphDist z x = sphDist z y ↔ z ∈ greatCircle (‖x - y‖⁻¹ • (x - y))) := by
  have hd0 : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  refine ⟨sphRefl_swap_left hx hy hxy, ?_, fun z hz => ?_⟩
  · have e : ‖x - y‖⁻¹ • (x - y) = -(‖y - x‖⁻¹ • (y - x)) := by
      rw [norm_sub_rev, ← smul_neg, neg_sub]
    rw [e, sphRefl_neg]
    exact sphRefl_swap_left hy hx hxy.symm
  · obtain ⟨b1, b2⟩ := inner_bounds hz hx
    obtain ⟨b3, b4⟩ := inner_bounds hz hy
    rw [sphDist, sphDist, arccos_inj b1 b2 b3 b4, greatCircle, Set.mem_ofPred_eq,
      real_inner_smul_left, inner_sub_left, real_inner_comm z x, real_inner_comm z y, mul_eq_zero,
      sub_eq_zero]
    simp [hz, hd0]

/-! ### Spherical triangles -/

/-- A spherical triangle `ABC`: three points of the sphere that do not lie on one great circle,
that is, three linearly independent unit vectors. -/
@[book "def:sph-triangle"]
def IsSphTriangle (A B C : 𝔼³) : Prop :=
  ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧ LinearIndependent ℝ ![A, B, C]

/-- The angle at `C` of the arcs `CA` and `CB`: the angle between their tangent vectors. -/
noncomputable def sphAngle (C A B : 𝔼³) : ℝ :=
  angle (A - ⟪A, C⟫ • C) (B - ⟪B, C⟫ • C)

theorem norm_tangent {A C : 𝔼³} (hA : ‖A‖ = 1) (hC : ‖C‖ = 1) :
    ‖A - ⟪A, C⟫ • C‖ = √(1 - ⟪A, C⟫ ^ 2) := by
  have h : ‖A - ⟪A, C⟫ • C‖ ^ 2 = 1 - ⟪A, C⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hC, real_inner_smul_right, hA, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem inner_tangent {A B C : 𝔼³} (hC : ‖C‖ = 1) :
    ⟪A - ⟪A, C⟫ • C, B - ⟪B, C⟫ • C⟫ = ⟪A, B⟫ - ⟪A, C⟫ * ⟪B, C⟫ := by
  have hCC : ⟪C, C⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hC, one_pow]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hCC,
    real_inner_comm B C]
  ring

theorem law_cosines_aux (X a b p q : ℝ) (h : X - a * b = 0 ∨ p * q ≠ 0) :
    X = b * a + q * p * ((X - a * b) / (p * q)) := by
  rcases h with h | h
  · rw [h, zero_div, mul_zero, add_zero]
    linarith
  · have e : q * p * ((X - a * b) / (p * q)) = (X - a * b) * ((p * q) / (p * q)) := by ring
    rw [e, div_self h]
    ring

/-- The spherical law of cosines `cos c = cos a cos b + sin a sin b cos C`, with
`a = d(B, C)`, `b = d(C, A)`, `c = d(A, B)` and the angle `C` at the corner `C`. -/
@[book "thm:sph-law-cosines"]
theorem sph_law_cosines {A B C : 𝔼³} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) :
    cos (sphDist A B) = cos (sphDist B C) * cos (sphDist C A) +
      sin (sphDist B C) * sin (sphDist C A) * cos (sphAngle C A B) := by
  have key : ⟪A, B⟫ - ⟪A, C⟫ * ⟪B, C⟫ = 0 ∨ √(1 - ⟪A, C⟫ ^ 2) * √(1 - ⟪B, C⟫ ^ 2) ≠ 0 := by
    by_cases h : √(1 - ⟪A, C⟫ ^ 2) * √(1 - ⟪B, C⟫ ^ 2) = 0
    · left
      rw [← norm_tangent hA hC, ← norm_tangent hB hC, mul_eq_zero, norm_eq_zero,
        norm_eq_zero] at h
      rw [← inner_tangent hC]
      rcases h with h | h <;> simp [h]
    · exact Or.inr h
  obtain ⟨h1, h2⟩ := inner_bounds hA hB
  obtain ⟨h3, h4⟩ := inner_bounds hB hC
  obtain ⟨h5, h6⟩ := inner_bounds hC hA
  simp only [sphDist, sphAngle]
  rw [cos_arccos h1 h2, cos_arccos h3 h4, cos_arccos h5 h6, sin_arccos, sin_arccos,
    InnerProductGeometry.cos_angle, inner_tangent hC, norm_tangent hA hC, norm_tangent hB hC,
    real_inner_comm A C]
  exact law_cosines_aux _ _ _ _ _ key

/-- The polar triangle `A'B'C'` of `ABC`: `A'` is the unit vector orthogonal to `B` and `C` with
`⟪A', A⟫ > 0`, and so on. -/
@[book "def:sph-polar-triangle"]
def IsPolarTriangle (A B C A' B' C' : 𝔼³) : Prop :=
  (‖A'‖ = 1 ∧ ⟪A', B⟫ = 0 ∧ ⟪A', C⟫ = 0 ∧ 0 < ⟪A', A⟫) ∧
    (‖B'‖ = 1 ∧ ⟪B', C⟫ = 0 ∧ ⟪B', A⟫ = 0 ∧ 0 < ⟪B', B⟫) ∧
      (‖C'‖ = 1 ∧ ⟪C', A⟫ = 0 ∧ ⟪C', B⟫ = 0 ∧ 0 < ⟪C', C⟫)

/-! ### Area -/

/-- The lune with the angle `θ` at the pole `N = e₃`: the points of the sphere between the half
great circles of the longitudes `0` and `θ`. -/
@[book "def:sph-lune"]
def lune (θ : ℝ) : Set 𝔼³ :=
  {x | ‖x‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ ∃ φ ∈ Set.Icc 0 θ, x 0 = r * cos φ ∧ x 1 = r * sin φ}

/-- The spherical excess `A + B + C - π` of a triangle with the angles `A`, `B`, `C`. -/
@[book "def:sph-excess"]
noncomputable def sphExcess (α β γ : ℝ) : ℝ :=
  α + β + γ - π

/-! ### Stereographic projection and the elliptic plane -/

/-- The stereographic projection `s(x) = (x₁, x₂) / (1 - x₃)` from the pole `N = e₃`. -/
@[book "def:sph-stereographic"]
noncomputable def stereo (x : 𝔼³) : ℝ × ℝ :=
  (x 0 / (1 - x 2), x 1 / (1 - x 2))

/-- Two points of the sphere are equivalent when they are equal or antipodal. -/
def antipodalSetoid : Setoid (Metric.sphere (0 : 𝔼³) 1) where
  r x y := (y : 𝔼³) = x ∨ (y : 𝔼³) = -x
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, fun h => ?_, fun h1 h2 => ?_⟩
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- The elliptic plane: its points are the pairs `{x, -x}` of antipodal points of the sphere. -/
@[book "def:sph-elliptic-plane"]
def EllipticPlane : Type :=
  Quotient antipodalSetoid

/-- The distance `arccos |⟪x, y⟫|` of the points `{x, -x}` and `{y, -y}` of the elliptic plane. -/
noncomputable def ellipticDist (x y : 𝔼³) : ℝ :=
  arccos |⟪x, y⟫|

/-- A line of the elliptic plane: the set of the pairs `{x, -x}` in a great circle. -/
def ellipticLine (n : 𝔼³) : Set EllipticPlane :=
  {p | ∃ x : Metric.sphere (0 : 𝔼³) 1, (x : 𝔼³) ∈ greatCircle n ∧ p = Quotient.mk antipodalSetoid x}

end Math3.G2
