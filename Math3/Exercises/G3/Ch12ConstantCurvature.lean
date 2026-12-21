/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 12: exercises

The Lean form of the exercises of Chapter 12 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch12ConstantCurvature`.
-/

namespace Math3.Exercises.G3

open Real

/-- **Exercise (angles of the net in Lean).** The proof of the area of a quadrilateral of the net
ends with an inequality for four angles between `0` and `π`, and the kink uses the half-angle
formula for the sine. Complete the proof of both facts. The lemma `Real.sin_two_mul` gives the
formula for the sine of a double angle. -/
@[book "exr:ccs-lean"]
def CcsLean : Prop :=
  ∀ a b c d : ℝ, 0 < a → a < Real.pi → 0 < b → b < Real.pi → 0 < c → c < Real.pi → 0 < d →
    d < Real.pi →
    -(2 * Real.pi) < a - b - c + d ∧ a - b - c + d < 2 * Real.pi ∧
      ∀ x : ℝ, 2 * Real.sin (x / 2) * Real.cos (x / 2) = Real.sin x

/-- Replace `sorry` by your proof. -/
theorem ccsLean : CcsLean := by
  sorry

end Math3.Exercises.G3
