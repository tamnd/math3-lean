/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Math3.Core

/-!
# G12 Lie Groups, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch02ExponentialMap`.
-/

universe u

namespace Math3.Exercises.G12

/-- **Exercise (the exponential of commuting matrices in Lean).** Show that
$e^{A + B} = e^A e^B$ for two complex $n \times n$ matrices that commute. Prove it in Lean with
Mathlib. -/
@[book "exr:gexp-lean"]
def GexpLean : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ), A * B = B * A →
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B

/-- Replace `sorry` by your proof. -/
theorem gexpLean : GexpLean.{u} := by
  sorry

end Math3.Exercises.G12
