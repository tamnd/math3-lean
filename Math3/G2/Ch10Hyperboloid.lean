/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Math3.Core

/-!
# G2 Chapter 10: The hyperboloid model and the Lorentz group

The statements of Chapter 10 of G2 Classical Geometry. A vector of `ℝ³` is a map
`Fin 3 → ℝ`, with the coordinates `x 0`, `x 1`, `x 2` for `x₁`, `x₂`, `x₃`. The Lorentz form
is `lorentz x y`, a hyperbolic line is given by a plane `W` through `0`, and an isometry of
`O⁺(2,1)` is a `3 × 3` matrix.

Not stated: the reversed Cauchy-Schwarz inequality (`thm:hyb-reverse-cauchy-schwarz`), the
normals of lines (`prop:hyb-line-normal`), the line through two points
(`prop:hyb-unique-line`), the triangle inequality (`thm:hyb-triangle-inequality`), keeping the
sheet (`lem:hyb-keep-sheet`), the transitive action (`lem:hyb-transitive`), the reflection that
swaps two points (`lem:hyb-swap`), the isometries and the three reflections
(`thm:hyb-isometries`, `thm:hyb-three-reflections`), the fixed vector (`lem:hyb-fixed-vector`),
the classification by the trace (`thm:hyb-classification`), the laws of cosines and sines
(`thm:hyb-law-cosines`, `thm:hyb-pythagoras`, `thm:hyb-law-sines`,
`thm:hyb-dual-law-cosines`), the angle sum (`thm:hyb-angle-sum`), two lines and two reflections
(`prop:hyb-two-reflections`), the distance to a line (`prop:hyb-distance-to-line`), many
parallels (`prop:hyb-many-parallels`), the angle of parallelism and Lobachevsky's formula
(`def:hyb-angle-of-parallelism`, `thm:hyb-angle-of-parallelism`), and the Hilbert plane without
Playfair's axiom (`thm:hyb-independence`). They need the reversed Cauchy-Schwarz inequality and
the hyperbolic trigonometry built on it, and they are left for a later pass.
-/

namespace Math3.G2

open Module Matrix Real

/-! ### The Lorentz form -/

/-- The Lorentz form `⟨x, y⟩ = x₁ y₁ + x₂ y₂ - x₃ y₃` on `ℝ³`. -/
@[book "def:hyb-lorentz-form"]
def lorentz (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 - x 2 * y 2

/-- The matrix `J = diag(1, 1, -1)` of the Lorentz form. -/
def lorentzJ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]

/-- A vector `x ≠ 0` is timelike when `⟨x, x⟩ < 0`. -/
@[book "def:hyb-timelike"]
def IsTimelike (x : Fin 3 → ℝ) : Prop := x ≠ 0 ∧ lorentz x x < 0

/-- A vector `x ≠ 0` is spacelike when `⟨x, x⟩ > 0`. -/
def IsSpacelike (x : Fin 3 → ℝ) : Prop := x ≠ 0 ∧ 0 < lorentz x x

/-- A vector `x ≠ 0` is lightlike when `⟨x, x⟩ = 0`. -/
def IsLightlike (x : Fin 3 → ℝ) : Prop := x ≠ 0 ∧ lorentz x x = 0

/-- The light cone: the vectors `x` with `⟨x, x⟩ = 0`. -/
@[book "def:hyb-light-cone"]
def lightCone : Set (Fin 3 → ℝ) := {x | lorentz x x = 0}

theorem lorentz_smul_add (a : ℝ) (x z y : Fin 3 → ℝ) :
    lorentz (a • x + z) y = a * lorentz x y + lorentz z y := by
  simp only [lorentz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem lorentz_comm (x y : Fin 3 → ℝ) : lorentz x y = lorentz y x := by
  simp only [lorentz]
  ring

/-- Let `x` be timelike. Then `⟨y, y⟩ > 0` for each `y ≠ 0` with `⟨x, y⟩ = 0`, and each vector
`v` is `a x + z` for exactly one number `a` and one `z` with `⟨x, z⟩ = 0`. -/
@[book "lem:hyb-complement"]
theorem timelike_complement {x : Fin 3 → ℝ} (hx : IsTimelike x) :
    (∀ y, lorentz x y = 0 → y ≠ 0 → 0 < lorentz y y) ∧
    ∀ v, ∃! p : ℝ × (Fin 3 → ℝ), lorentz x p.2 = 0 ∧ v = p.1 • x + p.2 := by
  have hX : lorentz x x ≠ 0 := hx.2.ne
  have hxx : x 0 * x 0 + x 1 * x 1 - x 2 * x 2 < 0 := hx.2
  refine ⟨fun y hxy hy => ?_, fun v => ?_⟩
  · simp only [lorentz] at hxy ⊢
    have hXlt : x 0 ^ 2 + x 1 ^ 2 < x 2 ^ 2 := by nlinarith
    have hx2 : 0 < x 2 ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    by_cases h : y 0 = 0 ∧ y 1 = 0
    · exfalso
      apply hy
      have h2 : x 2 * y 2 = 0 := by rw [h.1, h.2] at hxy; linarith
      have hy2 : y 2 = 0 := by
        rcases mul_eq_zero.1 h2 with h' | h'
        · rw [h'] at hx2; norm_num at hx2
        · exact h'
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
      · exact hy2
    · have hY : 0 < y 0 ^ 2 + y 1 ^ 2 := by
        by_contra hY
        apply h
        have h0 : y 0 ^ 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        have h1 : y 1 ^ 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        exact ⟨(pow_eq_zero_iff two_ne_zero).1 h0, (pow_eq_zero_iff two_ne_zero).1 h1⟩
      have cs : (y 0 * x 0 + y 1 * x 1) ^ 2 ≤ (y 0 ^ 2 + y 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
        nlinarith [sq_nonneg (y 0 * x 1 - y 1 * x 0)]
      have e : x 2 * y 2 = y 0 * x 0 + y 1 * x 1 := by linarith
      have h3 := mul_lt_mul_of_pos_left hXlt hY
      have key : y 2 ^ 2 * x 2 ^ 2 < (y 0 ^ 2 + y 1 ^ 2) * x 2 ^ 2 := by
        have e2 : (x 2 * y 2) ^ 2 = y 2 ^ 2 * x 2 ^ 2 := by ring
        rw [← e2, e]
        linarith
      have := lt_of_mul_lt_mul_right key hx2.le
      nlinarith
  · refine ⟨(lorentz v x / lorentz x x, v - (lorentz v x / lorentz x x) • x), ⟨?_, ?_⟩, ?_⟩
    · have e : lorentz x (v - (lorentz v x / lorentz x x) • x) =
          lorentz v x - lorentz v x / lorentz x x * lorentz x x := by
        simp only [lorentz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      change lorentz x (v - (lorentz v x / lorentz x x) • x) = 0
      rw [e, div_mul_cancel₀ _ hX, sub_self]
    · simp
    · rintro ⟨a, z⟩ h
      obtain ⟨hz, hv⟩ : lorentz x z = 0 ∧ v = a • x + z := h
      have ha : a = lorentz v x / lorentz x x := by
        rw [eq_div_iff hX, hv, lorentz_smul_add, lorentz_comm z, hz, add_zero]
      simp only [Prod.mk.injEq]
      refine ⟨ha, ?_⟩
      rw [← ha, hv, add_sub_cancel_left]

/-! ### The hyperboloid model -/

/-- The hyperboloid model `H² = {x : ⟨x, x⟩ = -1, x₃ > 0}`. -/
@[book "def:hyb-hyperboloid"]
def hyperboloid : Set (Fin 3 → ℝ) := {x | lorentz x x = -1 ∧ 0 < x 2}

/-- The distance `d(x, y) ≥ 0` of two points of `H²`, with `cosh d(x, y) = -⟨x, y⟩`. -/
@[book "def:hyb-distance"]
noncomputable def hypDist (x y : Fin 3 → ℝ) : ℝ := arcosh (-lorentz x y)

/-- The hyperbolic line `H² ∩ W` of a plane `W` through `0`. -/
def hypLine (W : Submodule ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) := {x | x ∈ hyperboloid ∧ x ∈ W}

/-- A hyperbolic line: a nonempty set `H² ∩ W`, where `W` is a plane through `0`. -/
@[book "def:hyb-line"]
def IsHypLine (S : Set (Fin 3 → ℝ)) : Prop :=
  ∃ W : Submodule ℝ (Fin 3 → ℝ), finrank ℝ W = 2 ∧ S = hypLine W ∧ S.Nonempty

/-- The direction from `y` to `x`: the unit vector `u` along `x + ⟨x, y⟩ y`, which is
orthogonal to `y`. -/
noncomputable def hypDir (y x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (√(lorentz (x + lorentz x y • y) (x + lorentz x y • y)))⁻¹ • (x + lorentz x y • y)

/-- The angle at `y` between the segments to `x` and to `z`: the number `θ` in `[0, π]` with
`cos θ = ⟨u, v⟩` for the directions `u`, `v` from `y`. -/
@[book "def:hyb-angle"]
noncomputable def hypAngle (y x z : Fin 3 → ℝ) : ℝ := arccos (lorentz (hypDir y x) (hypDir y z))

/-! ### The Lorentz group -/

/-- The Lorentz group `O(2,1)`: the matrices `A` with `Aᵀ J A = J`. -/
@[book "def:hyb-lorentz-group"]
def lorentzGroup : Set (Matrix (Fin 3) (Fin 3) ℝ) := {A | Aᵀ * lorentzJ * A = lorentzJ}

/-- The subset `O⁺(2,1)` of the matrices `A` of `O(2,1)` with `A(H²) = H²`. -/
def lorentzPlus : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A | A ∈ lorentzGroup ∧ (fun x => A *ᵥ x) '' hyperboloid = hyperboloid}

/-- A hyperbolic isometry: a map `f : H² → H²` with `d(f x, f y) = d(x, y)`. -/
@[book "def:hyb-isometry"]
def IsHypIsometry (f : hyperboloid → hyperboloid) : Prop :=
  ∀ x y, hypDist (f x) (f y) = hypDist x y

/-- The hyperbolic reflection `r_n(x) = x - 2 ⟨x, n⟩ n` in the line with the unit normal `n`. -/
@[book "def:hyb-reflection"]
def hypRefl (n x : Fin 3 → ℝ) : Fin 3 → ℝ := x - (2 * lorentz x n) • n

/-- An elliptic isometry: `A ≠ I` in `O⁺(2,1)` with `det A = 1`, whose fixed vectors are
timelike. -/
@[book "def:hyb-elliptic"]
def IsEllipticIso (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A ∈ lorentzPlus ∧ Matrix.det A = 1 ∧ A ≠ 1 ∧ ∀ m, m ≠ 0 → A *ᵥ m = m → IsTimelike m

/-- A parabolic isometry: `A ≠ I` in `O⁺(2,1)` with `det A = 1`, whose fixed vectors are
lightlike. -/
@[book "def:hyb-parabolic"]
def IsParabolicIso (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A ∈ lorentzPlus ∧ Matrix.det A = 1 ∧ A ≠ 1 ∧ ∀ m, m ≠ 0 → A *ᵥ m = m → IsLightlike m

/-- A hyperbolic translation: `A ≠ I` in `O⁺(2,1)` with `det A = 1`, whose fixed vectors are
spacelike. -/
@[book "def:hyb-translation"]
def IsHypTranslation (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A ∈ lorentzPlus ∧ Matrix.det A = 1 ∧ A ≠ 1 ∧ ∀ m, m ≠ 0 → A *ᵥ m = m → IsSpacelike m

/-! ### Triangles and parallels -/

/-- A hyperbolic triangle: three points of `H²` that do not lie on one line. -/
@[book "def:hyb-triangle"]
def IsHypTriangle (A B C : Fin 3 → ℝ) : Prop :=
  A ∈ hyperboloid ∧ B ∈ hyperboloid ∧ C ∈ hyperboloid ∧
    ¬ ∃ W : Submodule ℝ (Fin 3 → ℝ), finrank ℝ W = 2 ∧ A ∈ W ∧ B ∈ W ∧ C ∈ W

/-- The defect `π - (α + β + γ)` of the triangle `ABC`. -/
@[book "def:hyb-defect"]
noncomputable def hypDefect (A B C : Fin 3 → ℝ) : ℝ :=
  π - (hypAngle A B C + hypAngle B C A + hypAngle C A B)

/-- An ideal point: the ray `{t ℓ : t > 0}` of a lightlike vector `ℓ` with `ℓ₃ > 0`. -/
@[book "def:hyb-ideal-point"]
def IsIdealPoint (R : Set (Fin 3 → ℝ)) : Prop :=
  ∃ l : Fin 3 → ℝ, IsLightlike l ∧ 0 < l 2 ∧ R = {x | ∃ t : ℝ, 0 < t ∧ x = t • l}

/-- The ideal point `R` is an end of the line `H² ∩ W` when the ray `R` lies in `W`. -/
def IsEnd (W : Submodule ℝ (Fin 3 → ℝ)) (R : Set (Fin 3 → ℝ)) : Prop :=
  IsIdealPoint R ∧ R ⊆ W

/-- Two distinct lines `H² ∩ W`, `H² ∩ W'` are limiting parallel if they do not meet and have a
common ideal point. -/
@[book "def:hyb-limiting-parallel"]
def LimitingParallel (W W' : Submodule ℝ (Fin 3 → ℝ)) : Prop :=
  IsHypLine (hypLine W) ∧ IsHypLine (hypLine W') ∧ hypLine W ≠ hypLine W' ∧
    Disjoint (hypLine W) (hypLine W') ∧ ∃ R, IsEnd W R ∧ IsEnd W' R

/-- Two lines `H² ∩ W`, `H² ∩ W'` are ultraparallel if they do not meet and have no common ideal
point. -/
@[book "def:hyb-ultraparallel"]
def Ultraparallel (W W' : Submodule ℝ (Fin 3 → ℝ)) : Prop :=
  IsHypLine (hypLine W) ∧ IsHypLine (hypLine W') ∧ Disjoint (hypLine W) (hypLine W') ∧
    ¬ ∃ R, IsEnd W R ∧ IsEnd W' R

end Math3.G2
