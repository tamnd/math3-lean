/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Norm
import Math3.Core

/-!
# C3 Numerical Linear Algebra, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of C3 Numerical Linear Algebra. Each exercise is
a `def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.C3.Ch11Gmres`.
-/

namespace Math3.Exercises.C3

/-- **Exercise (the residual polynomial of a disc).** In Lean with Mathlib, prove that
$\lVert (1 - z / 2)^k \rVert \le (1/2)^k$ for every complex $z$ with $\lVert z - 2 \rVert \le 1$
and every $k \in \mathbb{N}$. This is the step of the disc bound with $c = 2$ and $\rho = 1$. -/
@[book "exr:gmr-lean"]
def GmrLean : Prop :=
  ∀ (z : ℂ) (k : ℕ), ‖z - 2‖ ≤ 1 → ‖(1 - z / 2) ^ k‖ ≤ (1 / 2 : ℝ) ^ k

/-- Replace `sorry` by your proof. -/
theorem gmrLean : GmrLean := by
  sorry

end Math3.Exercises.C3
