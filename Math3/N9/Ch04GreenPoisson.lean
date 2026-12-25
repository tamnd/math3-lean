/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Math3.N9.Ch03Laplace

/-!
# N9 Chapter 4: Green's functions and Poisson's formula

The statements of Chapter 4 of N9 Partial Differential Equations. The space `ℝⁿ` is
`EuclideanSpace ℝ (Fin n)`, and `ω_n` is the volume of its unit ball.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open InnerProductSpace Metric Set MeasureTheory Real Filter Topology

variable {n : ℕ}

/-- The volume `ω_n` of the unit ball in `ℝⁿ`. -/
noncomputable def pgnOmega (n : ℕ) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The fundamental solution of the Laplacian: `Φ(x) = -(1/2π) log |x|` for `n = 2` and
`Φ(x) = |x|^{2-n} / (n (n - 2) ω_n)` for `n ≥ 3`. -/
@[book "def:pgn-phi"]
noncomputable def pgnPhi (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if n = 2 then -(1 / (2 * π)) * log ‖x‖
  else ‖x‖ ^ ((2 : ℤ) - n) / (n * (n - 2) * pgnOmega n)

/-- The Newtonian potential `u(x) = ∫ Φ(x - y) f(y) dy` of `f`.

In Lean: the conditions on `f` (continuous, `0` outside a ball) are not part of the definition.

Partial: The second form `∫ Φ(z) f(x - z) dz` is left out. -/
@[book "def:pgn-newtonian"]
noncomputable def pgnNewtonian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, pgnPhi n (x - y) * f y

/-- The functions `h_x` of a Green's function for `U`: for each `x ∈ U`, `h_x` is continuous on
`Ū`, harmonic on `U`, and equal to `Φ(y - x)` for `y ∈ ∂U`. -/
def PgnCorrector (U : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ContinuousOn (h x) (closure U) ∧ HarmonicOnNhd (h x) U ∧
    ∀ y ∈ frontier U, h x y = pgnPhi n (y - x)

/-- The Green's function of the Laplacian, `G(x, y) = Φ(y - x) - h_x(y)`.

In Lean: the functions `h_x` are given as `h x`, and the condition on them is `PgnCorrector U h`.
The boundedness of `U` is not part of the definition. -/
@[book "def:pgn-green"]
noncomputable def pgnGreen (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pgnPhi n (y - x) - h x y

/-- The Poisson kernel for the ball `B(0, r)`:
`K(x, y) = (r² - |x|²) / (n ω_n r |x - y|ⁿ)`.

In Lean: the conditions `|x| < r` and `|y| = r` are not part of the definition. -/
@[book "def:pgn-poisson-ball"]
noncomputable def pgnPoissonKernel (n : ℕ) (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (r ^ 2 - ‖x‖ ^ 2) / (n * pgnOmega n * r * ‖x - y‖ ^ n)

/-- The Kelvin transform `𝒦u(x) = |x|^{2-n} u(x / |x|²)`.

In Lean: the function is defined on all of `ℝⁿ`, and the book takes it on the open set `U°` only. -/
@[book "def:pgn-kelvin"]
noncomputable def pgnKelvin (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ ((2 : ℤ) - n) * u ((‖x‖ ^ 2)⁻¹ • x)

/-- The Kelvin transform is an involution: `𝒦(𝒦u) = u` away from `0`.

In Lean: only the last claim, `𝒦(𝒦u) = u`, at each `x ≠ 0`.

Partial: The formula `Δ(𝒦u)(x) = |x|^{-n-2} (Δu)(x / |x|²)`, and that `𝒦u` is harmonic if and only
if `u` is, are left out. -/
theorem pgn_kelvin (u : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) : pgnKelvin n (pgnKelvin n u) x = u x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
    rw [norm_smul, norm_inv, norm_pow, norm_norm, pow_two, mul_inv, mul_assoc,
      inv_mul_cancel₀ hx'.ne', mul_one]
  have hyx : ((‖x‖⁻¹) ^ 2)⁻¹ • ((‖x‖ ^ 2)⁻¹ • x) = x := by
    rw [smul_smul, inv_pow, inv_inv, mul_inv_cancel₀ (pow_pos hx' 2).ne', one_smul]
  simp only [pgnKelvin, hy, hyx]
  rw [← mul_assoc, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hx'.ne'), one_mul]

/-- The family `S_g` of Perron's method: the functions `v` that are continuous on `Ū`,
subharmonic on `U`, and at most `g` on `∂U`. -/
def PgnPerronFamily (U : Set (EuclideanSpace ℝ (Fin n))) (g v : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ContinuousOn v (closure U) ∧ PlpSubharmonic v U ∧ ∀ y ∈ frontier U, v y ≤ g y

/-- The Perron solution `u_g(x) = sup {v(x) : v ∈ S_g}`.

In Lean: the family `S_g` is `PgnPerronFamily U g`. -/
@[book "def:pgn-perron"]
noncomputable def pgnPerron (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨆ v : {v // PgnPerronFamily U g v}, v.1 x

/-- A regular boundary point `x₀` of `U`: `u_g(x) → g(x₀)` as `x → x₀` in `U`, for each `g`
continuous on `∂U`.

In Lean: the conditions that `U` is bounded and open and that `x₀ ∈ ∂U` are not part of the
definition. -/
@[book "def:pgn-regular"]
def PgnRegular (U : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn g (frontier U) →
    Tendsto (pgnPerron U g) (𝓝[U] x₀) (𝓝 (g x₀))

end Math3.N9
