/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Core

/-!
# N4 Ordinary Differential Equations, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of N4 Ordinary Differential Equations. The exercise
is a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry`
for you to fill in. The solution is in `Math3.Solutions.N4.Ch08SturmLiouville`.
-/

namespace Math3.Exercises.N4

open Real

/-- **Exercise (Sturm-Liouville theory in Lean).** The function `y = sin(nπt)` is an eigenfunction
of `-y'' = λ y` on `[0, 1]` with Dirichlet conditions. Prove in Lean, with `HasDerivAt`, that its
derivative is `nπ cos(nπt)`, that the derivative of `nπ cos(nπt)` is `-(nπ)² sin(nπt)`, and that
`sin(nπ · 0) = sin(nπ · 1) = 0` for a natural number `n`. -/
@[book "exr:strm-lean"]
def StrmLean : Prop :=
  (∀ n t : ℝ, HasDerivAt (fun t => sin (n * π * t)) (n * π * cos (n * π * t)) t) ∧
    (∀ n t : ℝ, HasDerivAt (fun t => n * π * cos (n * π * t))
      (-(n * π) ^ 2 * sin (n * π * t)) t) ∧
    ∀ n : ℕ, sin ((n : ℝ) * π * 0) = 0 ∧ sin ((n : ℝ) * π * 1) = 0

/-- Replace `sorry` by your proof. -/
theorem strmLean : StrmLean := by
  sorry

end Math3.Exercises.N4
