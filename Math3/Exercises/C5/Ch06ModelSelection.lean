/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# C5 Data Analysis, Chapter 6: exercises

The Lean form of the Lean exercise of Chapter 6 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch06ModelSelection`.
-/

namespace Math3.Exercises.C5

/-- **Exercise (the bias-variance identity in Lean).** Prove in Lean, with Mathlib, the identity of
the proof of the bias-variance decomposition. For all real numbers `y`, `c` and `m`, the identity
`(y - c)² = (y - m)² + 2 (y - m)(m - c) + (m - c)²` holds. -/
@[book "exr:msel-lean"]
def MselLean : Prop :=
  ∀ y c m : ℝ, (y - c) ^ 2 = (y - m) ^ 2 + 2 * (y - m) * (m - c) + (m - c) ^ 2

/-- Replace `sorry` by your proof. -/
theorem mselLean : MselLean := by
  sorry

end Math3.Exercises.C5
