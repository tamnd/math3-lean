/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Matrix.Spectrum
import Math3.Core

/-!
# C5 Data Analysis, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch03PrincipalComponents`.
-/

namespace Math3.Exercises.C5

open Matrix

/-- **Exercise (the trace in Lean).** In Lean with Mathlib, prove that the trace of a real symmetric
matrix is the sum of its eigenvalues. Applied to `S`, this says that the total variance `tr S` is
the sum of the variances `λ_j` of the components.

In Lean: the index type of the matrix is any finite type in `Type`. -/
@[book "exr:eym-lean-trace"]
def EymLeanTrace : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (hS : S.IsHermitian),
    S.trace = ∑ i, hS.eigenvalues i

/-- Replace `sorry` by your proof. -/
theorem eymLeanTrace : EymLeanTrace := by
  sorry

end Math3.Exercises.C5
