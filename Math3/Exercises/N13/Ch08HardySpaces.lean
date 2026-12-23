/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of N13 Harmonic Analysis. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.N13.Ch08HardySpaces`.
-/

universe u v

namespace Math3.Exercises.N13

open MeasureTheory

/-- **Exercise (sums of atoms in Lean).** Let $\mu$ be a measure, and let $a_1, \dots, a_m$ be
integrable with $\int a_j \, d\mu = 0$ and $\int |a_j| \, d\mu \le 1$. Prove in Lean that
$\sum_j c_j a_j$ has the integral $0$ and a norm in $L^1$ of at most $\sum_j |c_j|$. In
Mathlib the integral of a function that is not integrable is $0$. Can one leave out the word
integrable? -/
@[book "exr:hhs-lean"]
def HhsLean : Prop :=
  ∀ (α : Type u) (ι : Type v) [MeasurableSpace α] (μ : Measure α) (s : Finset ι) (c : ι → ℂ)
    (a : ι → α → ℂ), (∀ j ∈ s, Integrable (a j) μ) → (∀ j ∈ s, ∫ x, a j x ∂μ = 0) →
    (∀ j ∈ s, ∫ x, ‖a j x‖ ∂μ ≤ 1) →
      ∫ x, ∑ j ∈ s, c j * a j x ∂μ = 0 ∧ ∫ x, ‖∑ j ∈ s, c j * a j x‖ ∂μ ≤ ∑ j ∈ s, ‖c j‖

/-- Replace `sorry` by your proof. -/
theorem hhsLean : HhsLean.{u, v} := by
  sorry

end Math3.Exercises.N13
