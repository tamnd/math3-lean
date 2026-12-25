/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 8: Sturm-Liouville theory

The Lean form of the definitions and results of Chapter 8 of N4 Ordinary Differential Equations.
The problem is `-(p y')' + q y = λ w y` on `[a, b]` with the separated conditions
`cos α y(a) - sin α p(a) y'(a) = 0` and `cos β y(b) - sin β p(b) y'(b) = 0`. Mathlib has no
Sturm-Liouville theory, so the definitions are made here. A solution comes with its derivative `y'`,
and the derivatives are within `[a, b]`.

These statements are not stated here: the reality of the eigenvalues in
`thm:strm-real-orthogonal`, the simple eigenvalues `prop:strm-simple`, the comparison theorem
`thm:strm-comparison`, the separation theorem `thm:strm-separation`, the comparison of angles
`lem:strm-angle-comparison`, the monotone Prüfer angle `prop:strm-pruefer-monotone`, the
oscillation theorem `thm:strm-oscillation`, the operator of Green `prop:strm-green-compact`, the
expansion theorem `thm:strm-expansion`, and the Rayleigh quotient `thm:strm-rayleigh`.
-/

namespace Math3.N4

open Set Real

/-! ### Sturm-Liouville problems -/

/-- Let `p`, `q` and `w` be real functions on `[a, b]`. A Sturm-Liouville problem is the eigenvalue
problem `-(p y')' + q y = λ w y` on `[a, b]`, with `cos α y(a) - sin α p(a) y'(a) = 0` and
`cos β y(b) - sin β p(b) y'(b) = 0`, where `0 ≤ α < π` and `0 < β ≤ π`. A number `λ` is an
eigenvalue when the problem has a solution `y ≠ 0`, an eigenfunction for `λ`.

In Lean: the property of `y` to be an eigenfunction for `λ`, for real `λ` and real `y`, with some
derivative `y'` within `[a, b]`. `y ≠ 0` means that `y` is not zero at some point of `[a, b]`. The
bounds on `α` and `β` are not part of the definition. -/
@[book "def:strm-problem"]
def IsSLEigenfunctionBook (p q w : ℝ → ℝ) (α β a b l : ℝ) (y : ℝ → ℝ) : Prop :=
  (∃ t ∈ Icc a b, y t ≠ 0) ∧ ∃ y' : ℝ → ℝ,
    (∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt (fun t => p t * y' t) ((q t - l * w t) * y t) (Icc a b) t) ∧
    cos α * y a - sin α * (p a * y' a) = 0 ∧ cos β * y b - sin β * (p b * y' b) = 0

/-- The number `λ` is an eigenvalue: it has an eigenfunction. -/
@[book "def:strm-problem"]
def IsSLEigenvalueBook (p q w : ℝ → ℝ) (α β a b l : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, IsSLEigenfunctionBook p q w α β a b l y

/-- A Sturm-Liouville problem is regular when `[a, b]` is a bounded closed interval, `p` is of class
`C^1` with `p > 0` on `[a, b]`, and `q` and `w` are continuous with `w > 0` on `[a, b]`. Otherwise
it is singular.

In Lean: the bounded closed interval is `Icc a b` with `a < b`. -/
@[book "def:strm-regular"]
def IsRegularSLBook (p q w : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 p (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < p t) ∧ ContinuousOn q (Icc a b) ∧
    ContinuousOn w (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < w t

/-- Let `w` be continuous with `w > 0` on `[a, b]`. The weighted inner product of two continuous
functions `f` and `g` on `[a, b]` is `⟨f, g⟩_w = ∫_a^b f(t) conj(g(t)) w(t) dt`, with the norm
`‖f‖_w = ⟨f, f⟩_w^{1/2}`.

In Lean: the functions have complex values. The conditions on `w`, `f` and `g` are not part of the
definition. -/
@[book "def:strm-weighted"]
noncomputable def weightedInnerBook (w : ℝ → ℝ) (a b : ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ t in a..b, f t * starRingEnd ℂ (g t) * (w t : ℂ)

/-- The weighted norm `‖f‖_w = ⟨f, f⟩_w^{1/2}`. The number `⟨f, f⟩_w` is real, and the norm is the
square root of its real part. -/
@[book "def:strm-weighted"]
noncomputable def weightedNormBook (w : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℂ) : ℝ :=
  √(weightedInnerBook w a b f f).re

/-! ### The identity of Lagrange -/

/-- Let `y` and `z` be of class `C^2` on `[a, b]` and let `L y = -(p y')' + q y` with real `p` and
`q`. Then `z L y - y L z = -(p (y' z - y z'))'`, and
`∫_a^b (z L y - y L z) dt = [p (y z' - y' z)]_a^b`. If `y` and `z` both meet the conditions, the
right side is `0`.

In Lean: the first identity at a point `t`, for real functions on `ℝ`. Here `u'` and `v'` are the
derivatives of `p y'` and `p z'`, so `L y = -u' + q y` and `L z = -v' + q z`.

Partial: That the right side of the second identity is `0` when `y` and `z` both meet the boundary
conditions is left out. -/
@[book "prop:strm-lagrange"]
theorem lagrange_identity_book {p q y y' z z' u' v' : ℝ → ℝ} {t : ℝ}
    (hy : HasDerivAt y (y' t) t) (hz : HasDerivAt z (z' t) t)
    (hu : HasDerivAt (fun s => p s * y' s) (u' t) t)
    (hv : HasDerivAt (fun s => p s * z' s) (v' t) t) :
    HasDerivAt (fun s => -(p s * y' s * z s - y s * (p s * z' s)))
      (z t * (-u' t + q t * y t) - y t * (-v' t + q t * z t)) t := by
  refine ((hu.mul hz).sub (hy.mul hv)).neg.congr_deriv ?_
  ring

/-- The second identity, `∫_a^b (z L y - y L z) dt = [p (y z' - y' z)]_a^b`, for functions on `ℝ`
with continuous `L y` and `L z`. -/
@[book "prop:strm-lagrange"]
theorem lagrange_green_book {p q y y' z z' u' v' : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ t, HasDerivAt y (y' t) t) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hu : ∀ t, HasDerivAt (fun s => p s * y' s) (u' t) t)
    (hv : ∀ t, HasDerivAt (fun s => p s * z' s) (v' t) t)
    (hc : Continuous fun t => z t * (-u' t + q t * y t) - y t * (-v' t + q t * z t)) :
    ∫ t in a..b, (z t * (-u' t + q t * y t) - y t * (-v' t + q t * z t)) =
      p b * (y b * z' b - y' b * z b) - p a * (y a * z' a - y' a * z a) := by
  have h : ∫ t in a..b, (z t * (-u' t + q t * y t) - y t * (-v' t + q t * z t)) =
      -(p b * y' b * z b - y b * (p b * z' b)) - -(p a * y' a * z a - y a * (p a * z' a)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => lagrange_identity_book (hy t) (hz t) (hu t) (hv t)) (hc.intervalIntegrable _ _)
  rw [h]
  ring

/-- The last part: if `y` and `z` both meet the condition `cos α y - sin α p y' = 0` at one end,
then `p (y z' - y' z) = 0` there. Here `Y = y`, `P = p y'`, `Z = z` and `Q = p z'` at that end. -/
theorem lagrange_boundary_book {α Y P Z Q : ℝ} (hy : cos α * Y - sin α * P = 0)
    (hz : cos α * Z - sin α * Q = 0) : P * Z - Y * Q = 0 := by
  linear_combination (-(cos α * Q + sin α * Z)) * hy + (cos α * P + sin α * Y) * hz +
    (Y * Q - P * Z) * Real.sin_sq_add_cos_sq α

/-- For a regular Sturm-Liouville problem every eigenvalue is real. If `y` and `z` are
eigenfunctions for eigenvalues `λ ≠ μ`, then `⟨y, z⟩_w = 0`.

In Lean: the second part, for real eigenvalues and real eigenfunctions, where
`⟨y, z⟩_w = ∫_a^b y z w`. The function `p (y' z - y z')` has the derivative `(μ - λ) y z w`, and it
is `0` at both ends.

Partial: The first part, that every eigenvalue is real, is left out. -/
theorem sl_orthogonal_book {p q w y z : ℝ → ℝ} {α β a b l m : ℝ}
    (hreg : IsRegularSLBook p q w a b) (hy : IsSLEigenfunctionBook p q w α β a b l y)
    (hz : IsSLEigenfunctionBook p q w α β a b m z) (hlm : l ≠ m) :
    ∫ t in a..b, y t * z t * w t = 0 := by
  obtain ⟨-, y', hy1, hy2, hya, hyb⟩ := hy
  obtain ⟨-, z', hz1, hz2, hza, hzb⟩ := hz
  have hab := hreg.1.le
  have hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => p t * y' t * z t - y t * (p t * z' t))
      ((m - l) * (y t * z t * w t)) (Icc a b) t := by
    intro t ht
    refine (((hy2 t ht).mul (hz1 t ht)).sub ((hy1 t ht).mul (hz2 t ht))).congr_deriv ?_
    ring
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy1 t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz1 t ht).continuousWithinAt
  have hint : IntervalIntegrable (fun t => (m - l) * (y t * z t * w t)) MeasureTheory.volume a
      b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul ((hyc.mul hzc).mul hreg.2.2.2.2.1)
  have h : ∫ t in a..b, (m - l) * (y t * z t * w t) =
      (p b * y' b * z b - y b * (p b * z' b)) - (p a * y' a * z a - y a * (p a * z' a)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (hF t ht).continuousWithinAt)
      (fun t ht => (hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  rw [intervalIntegral.integral_const_mul] at h
  have h0 : (m - l) * ∫ t in a..b, y t * z t * w t = 0 := by
    rw [h, lagrange_boundary_book hya hza, lagrange_boundary_book hyb hzb, sub_self]
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hlm.symm)

/-! ### Oscillation and the Prüfer transformation -/

/-- The equation `(p y')' + Q y = 0` on `[t₀, ∞)` is oscillatory when one of its solutions `y ≠ 0`
has infinitely many zeros. Otherwise it is nonoscillatory.

In Lean: the solution comes with its derivative `y'`, and the derivatives are within `[t₀, ∞)`. -/
@[book "def:strm-oscillatory"]
def IsOscillatoryBook (p Q : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ y y' : ℝ → ℝ, (∀ t ∈ Ici t₀, HasDerivWithinAt y (y' t) (Ici t₀) t) ∧
    (∀ t ∈ Ici t₀, HasDerivWithinAt (fun t => p t * y' t) (-(Q t * y t)) (Ici t₀) t) ∧
    (∃ t ∈ Ici t₀, y t ≠ 0) ∧ {t | t ∈ Ici t₀ ∧ y t = 0}.Infinite

/-- Let `y ≠ 0` be a real solution of `(p y')' + Q y = 0` on `[a, b]`. Its Prüfer transformation is
the pair of functions `ρ > 0` and `θ`, continuous on `[a, b]`, with `y = ρ sin θ` and
`p y' = ρ cos θ`. The function `θ` is the Prüfer angle of `y`.

In Lean: the property of `(ρ, θ)` to be a Prüfer transformation of `y` with the derivative `y'`.
The conditions that `y` solves the equation and that `y ≠ 0` are not part of the definition. -/
@[book "def:strm-pruefer"]
def IsPrueferBook (p y y' ρ θ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn ρ (Icc a b) ∧ ContinuousOn θ (Icc a b) ∧
    ∀ t ∈ Icc a b, 0 < ρ t ∧ y t = ρ t * sin (θ t) ∧ p t * y' t = ρ t * cos (θ t)

end Math3.N4
