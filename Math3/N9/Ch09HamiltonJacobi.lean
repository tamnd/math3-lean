/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Math3.Core

/-!
# N9 Chapter 9: Hamilton-Jacobi equations

The statements of Chapter 9 of N9 Partial Differential Equations. The space `ℝⁿ` is
`EuclideanSpace ℝ (Fin n)`, and `∇u(x)` is `gradient u x`. The distance `d_K(x)` to a set `K` is
`Metric.infDist x K`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The distance function `d_K` is Lipschitz with the constant `1`.

In Lean: the first claim only.

Partial: That `|∇d_K(x)| = 1` where `d_K` is differentiable outside `K`, and the formula for the
gradient with the nearest point, are left out. -/
theorem phj_distance (K : Set (EuclideanSpace ℝ (Fin n))) :
    LipschitzWith 1 (fun x => infDist x K) :=
  lipschitz_infDist_pt K

/-- The eikonal equation `|∇u(x)| = 1 / c(x)` on `U` with the speed `c`, for a function `u` that
is differentiable at each point of `U`.

In Lean: the conditions that `c` is positive and continuous and that `U` is open are hypotheses
of the results that use it, not part of the definition. -/
@[book "def:phj-eikonal"]
def PhjEikonal (c : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ u x ∧ ‖gradient u x‖ = 1 / c x

/-- A characteristic strip of `F(∇u, u, x) = 0` on the set of parameters `I`: the curves
`x(s)`, `z(s)`, `p(s)` solve `x' = D_pF`, `z' = p · D_pF`, `p' = -D_xF - pF_z`, with the
derivatives of `F` taken at `(p(s), z(s), x(s))`, and `F(p(s), z(s), x(s)) = 0`. Here `D_pF`,
`F_z` and `D_xF` are the partial derivatives of `F p z x` in `p`, `z` and `x`. -/
@[book "def:phj-strip"]
def PhjStrip (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ s ∈ I,
    HasDerivAt x (gradient (fun q => F q (z s) (x s)) (p s)) s ∧
    HasDerivAt z ⟪p s, gradient (fun q => F q (z s) (x s)) (p s)⟫ s ∧
    HasDerivAt p (-gradient (fun y => F (p s) (z s) y) (x s) -
      deriv (fun w => F (p s) w (x s)) (z s) • p s) s ∧
    F (p s) (z s) (x s) = 0

/-- Rademacher's theorem: a Lipschitz function on `ℝᵐ` is differentiable at almost every
point. -/
@[book "prop:phj-rademacher"]
theorem phj_rademacher {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {C : NNReal}
    (hf : LipschitzWith C f) : ∀ᵐ x, DifferentiableAt ℝ f x :=
  hf.ae_differentiableAt

/-- A continuous function `f` on `ℝⁿ` is semiconcave with the constant `C ≥ 0` if
`f(x + z) - 2f(x) + f(x - z) ≤ C|z|²` for all `x` and `z`. -/
@[book "def:phj-semiconcave"]
def PhjSemiconcave (C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous f ∧ 0 ≤ C ∧ ∀ x z, f (x + z) - 2 * f x + f (x - z) ≤ C * ‖z‖ ^ 2

end Math3.N9
