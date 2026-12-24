/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.FieldSimp
import Math3.Core

/-!
# G2 Chapter 11: The Poincaré disc and the half-plane, built with inversion

The statements of Chapter 11 of G2 Classical Geometry. The plane is `ℂ`, and
`ℂ ∪ {∞}` is `OnePoint ℂ`. The inversion in a circle is Mathlib's `EuclideanGeometry.inversion`.
A vector of `ℝ³` is a map `Fin 3 → ℝ`, as in Chapter 10. The distance in the half-plane is the
distance of Mathlib's `UpperHalfPlane`.

Not stated: inversion maps circles to circles (`thm:pdh-inversion-circles`), inversion keeps
angles (`thm:pdh-inversion-angles`), orthogonal circles and the power of a point
(`lem:pdh-power-of-point`), orthogonal circles are fixed (`thm:pdh-orthogonal-fixed`), the
inversive group and the Möbius maps (`def:pdh-inversive-group`, `thm:pdh-inversive-mobius`),
three points fix a Möbius map (`prop:pdh-three-points`), the distance in the disc
(`prop:pdh-distance-disc`), reflections are inversions (`thm:pdh-disc-isometric`), the
isometries of the disc and of the half-plane (`thm:pdh-disc-isometries`,
`thm:pdh-half-plane-isometries`), the Cayley map (`prop:pdh-cayley-map`), the distance and the
cross ratio (`prop:pdh-distance-cross-ratio`), segments are shortest
(`thm:pdh-geodesics-shortest`), area and defect (`thm:pdh-area-defect`), hyperbolic circles
(`thm:pdh-circles`), circumference and area of a circle (`prop:pdh-circumference`), horocycles
and equidistant curves (`def:pdh-horocycle`, `def:pdh-equidistant`), the area of ideal
triangles (`prop:pdh-ideal-area`), and regular tilings (`def:pdh-regular-tiling`,
`thm:pdh-tilings`). They need the action of the Möbius maps on `OnePoint ℂ`, the transport of
the distance of `H²` to the disc and the half-plane, and the integrals of length and area, and
they are left for a later pass.
-/

namespace Math3.G2

open Complex ComplexConjugate MeasureTheory

/-! ### Inversion -/

/-- The inversion in the circle with the centre `O` and the radius `r`: it maps `P ≠ O` to the
point `P'` on the ray from `O` through `P` with `OP · OP' = r²`. -/
@[book "def:pdh-inversion"]
noncomputable abbrev inversion {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (O : P) (r : ℝ) : P → P :=
  EuclideanGeometry.inversion O r

/-- The inversion in the circle with the centre `a` and the radius `r` is
`z ↦ a + r² / (z̄ - ā)`. -/
@[book "prop:pdh-inversion-complex"]
theorem inversion_complex (a : ℂ) (r : ℝ) {z : ℂ} (hz : z ≠ a) :
    inversion a r z = a + (r : ℂ) ^ 2 / (conj z - conj a) := by
  have hw : z - a ≠ 0 := sub_ne_zero.2 hz
  have hn : ((‖z - a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  have hc : conj z - conj a = ((‖z - a‖ : ℝ) : ℂ) ^ 2 / (z - a) := by
    rw [← map_sub, eq_div_iff hw, mul_comm, Complex.mul_conj']
  rw [inversion, EuclideanGeometry.inversion, dist_eq_norm, vsub_eq_sub, vadd_eq_add,
    Complex.real_smul, hc]
  push_cast
  field_simp
  ring

/-! ### Generalized circles -/

/-- A generalized circle `A |z|² + B̄ z + B z̄ + C = 0`, with `A`, `C` real, `B` complex and
`|B|² > A C`. Its points are given by `GenCircle.points`. -/
@[book "def:pdh-generalized-circle"]
structure GenCircle where
  /-- The coefficient of `|z|²`. -/
  A : ℝ
  /-- The coefficient of `z̄`. -/
  B : ℂ
  /-- The constant. -/
  C : ℝ
  cond : A * C < normSq B

/-- The points of a generalized circle in `ℂ ∪ {∞}`, with `∞` when `A = 0`. -/
def GenCircle.points (c : GenCircle) : Set (OnePoint ℂ) :=
  OnePoint.some '' {z : ℂ | (c.A : ℂ) * (normSq z : ℂ) + conj c.B * z + c.B * conj z + c.C = 0} ∪
    {p | p = OnePoint.infty ∧ c.A = 0}

/-- Two circles with the centres `c₁`, `c₂` and the radii `r₁`, `r₂` are orthogonal when they
meet at a point `P` where their tangents are perpendicular, that is, where the radii `P - c₁` and
`P - c₂` are perpendicular. -/
@[book "def:pdh-orthogonal-circles"]
def CirclesOrthogonal (c₁ c₂ : ℂ) (r₁ r₂ : ℝ) : Prop :=
  ∃ P : ℂ, dist P c₁ = r₁ ∧ dist P c₂ = r₂ ∧ ((P - c₁) * conj (P - c₂)).re = 0

/-- A line through `p` with the direction `v ≠ 0` and a circle with the centre `c` are
orthogonal when the line passes through `c`. -/
def LineCircleOrthogonal (p v c : ℂ) : Prop := v ≠ 0 ∧ ∃ t : ℝ, c = p + t * v

/-! ### The disc and the half-plane -/

/-- The map `σ : H² → 𝔻`, `σ(x) = (x₁ + i x₂) / (1 + x₃)`. The Poincaré disc is the unit disc
with the distance `d(σ x, σ y) = d(x, y)` and the images of the hyperbolic lines. -/
@[book "def:pdh-disc"]
noncomputable def toDisc (x : Fin 3 → ℝ) : ℂ := (x 0 + x 1 * I) / (1 + x 2)

/-- The Cayley map `ψ(z) = i (1 + z) / (1 - z)`. The half-plane model is
`U = {z : Im z > 0}` with the distance `d(ψ z, ψ w) = d(z, w)` of the disc and the images of
the lines of the disc. -/
@[book "def:pdh-half-plane"]
noncomputable def cayley (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

/-- The hyperbolic length `∫ₐᵇ |γ'(t)| / Im γ(t) dt` of a curve `γ` in the half-plane. -/
@[book "def:pdh-length"]
noncomputable def hypLength (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv γ t‖ / (γ t).im

/-- The hyperbolic area `∬_R dx dy / y²` of a region `R` of the half-plane. -/
@[book "def:pdh-area"]
noncomputable def hypArea (R : Set ℂ) : ENNReal :=
  ∫⁻ z in R, ENNReal.ofReal (1 / z.im ^ 2)

/-- An ideal triangle in the half-plane: three distinct ideal points of `ℝ ∪ {∞}` as its
vertices, joined by three lines as its sides. -/
@[book "def:pdh-ideal-triangle"]
structure IdealTriangle where
  /-- The vertices. -/
  v : Fin 3 → OnePoint ℝ
  injective : Function.Injective v

/-- The distance in the half-plane: `cosh d(z, w) = 1 + |z - w|² / (2 Im z Im w)`. This is
Mathlib's `UpperHalfPlane.cosh_dist`.

Partial: The distance is the distance of Mathlib's `UpperHalfPlane`. That it is the distance
carried over from the disc by the map `ψ` of the book is left out. -/
@[book "thm:pdh-distance-half-plane"]
theorem cosh_dist_halfPlane (z w : UpperHalfPlane) :
    Real.cosh (dist z w) = 1 + dist (z : ℂ) w ^ 2 / (2 * z.im * w.im) :=
  UpperHalfPlane.cosh_dist z w

end Math3.G2
