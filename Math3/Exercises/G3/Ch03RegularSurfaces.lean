/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch03RegularSurfaces`.
-/

namespace Math3.Exercises.G3

open Real

/-- **Exercise (two surfaces in Lean).** The stereographic chart maps into `S^2`, and the ruled
surface `(cos t - w sin t, sin t + w cos t, w)` lies on the hyperboloid `x^2 + y^2 - z^2 = 1`. Prove
both facts. The tactic `field_simp` clears denominators that are not `0`. -/
@[book "exr:rsf-lean"]
def RsfLean : Prop :=
  ∀ u v : ℝ,
    (2 * u / (u ^ 2 + v ^ 2 + 1)) ^ 2 + (2 * v / (u ^ 2 + v ^ 2 + 1)) ^ 2
      + ((u ^ 2 + v ^ 2 - 1) / (u ^ 2 + v ^ 2 + 1)) ^ 2 = 1 ∧
    ∀ t w : ℝ, (cos t - w * sin t) ^ 2 + (sin t + w * cos t) ^ 2 - w ^ 2 = 1

/-- Replace `sorry` by your proof. -/
theorem rsfLean : RsfLean := by
  sorry

end Math3.Exercises.G3
