/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Average
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch07BMO`.
-/

universe u

namespace Math3.Exercises.N13

open MeasureTheory

/-- **Exercise (the oscillation about the mean in Lean).** Let $\mu$ be a finite measure, $f$ a
real integrable function with the mean $m$, and $c$ a real number. Prove in Lean that
$\int |f - m| \, d\mu \le 2 \int |f - c| \, d\mu$. Is $\mu \ne 0$ needed? -/
@[book "exr:hbm-lean"]
def HbmLean : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ),
    Integrable f μ → ∀ c : ℝ, ∫ x, |f x - ⨍ y, f y ∂μ| ∂μ ≤ 2 * ∫ x, |f x - c| ∂μ

/-- Replace `sorry` by your proof. -/
theorem hbmLean : HbmLean.{u} := by
  sorry

end Math3.Exercises.N13
