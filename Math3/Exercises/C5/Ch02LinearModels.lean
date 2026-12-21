/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Math3.Core

/-!
# C5 Data Analysis, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch02LinearModels`.
-/

namespace Math3.Exercises.C5

open scoped InnerProductSpace

/-- **Exercise (the residual in Lean).** In Lean with Mathlib, let `K` be a subspace of a real inner
product space `E` with an orthogonal projection. State and prove that for every `y` the residual `y
- K.starProjection y` lies in `Kᗮ` and is orthogonal to every `w ∈ K`. Find the lemma of Mathlib
that gives it. -/
@[book "exr:linm-lean"]
def LinmLean : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (y : E),
    y - K.starProjection y ∈ Kᗮ ∧ ∀ w ∈ K, ⟪w, y - K.starProjection y⟫_ℝ = 0

/-- Replace `sorry` by your proof. -/
theorem linmLean : LinmLean := by
  sorry

end Math3.Exercises.C5
