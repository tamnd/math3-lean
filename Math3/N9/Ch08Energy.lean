/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Math3.Core

/-!
# N9 Chapter 8: Energy methods

The statements of Chapter 8 of N9 Partial Differential Equations. The space `ℝⁿ` is
`EuclideanSpace ℝ (Fin n)`, and `|∇v(x)|` is the norm of the derivative `fderiv ℝ v x`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Set MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- The Dirichlet integral `D(v) = ∫_U |∇v|² dx ∈ [0, ∞]`.

In Lean: the condition that `v` is of class `C¹` on `U` is not part of the definition. -/
@[book "def:pne-dirichlet-integral"]
noncomputable def pneDirichletIntegral (U : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2)

/-- The energy of a wave `u` at the time `t`:
`E(t) = (1/2) ∫_U (u_t² + c² |∇u|²) dx`.

In Lean: the condition that `u` solves `u_tt = c² Δu` is not part of the definition. -/
@[book "def:pne-wave-energy"]
noncomputable def pneWaveEnergy (c : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * ∫ x in U, (deriv (fun s => u x s) t ^ 2 + c ^ 2 * ‖fderiv ℝ (fun y => u y t) x‖ ^ 2)

/-- Backward uniqueness of a problem of evolution on `[0, T]`: two solutions that agree at the
time `T` agree at all times `0 ≤ t ≤ T`.

In Lean: a solution is a path `t ↦ u(t)` in a state space `X`, and the problem is the set
`S` of its solutions. -/
@[book "def:pne-backward"]
def PneBackwardUniqueness {X : Type*} (S : Set (ℝ → X)) (T : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u T = v T → ∀ t ∈ Icc 0 T, u t = v t

end Math3.N9
