/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Math3.Core

/-!
# T5 Local Fields, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch05Extensions`.
-/

namespace Math3.Exercises.T5

/-- **Exercise (the spectral norm in Lean).** In Lean with Mathlib, let `K` be a nonarchimedean
normed field and `L` an algebraic extension. If `K` is complete, the function
`spectralNorm K L` is the absolute value of the theorem on the extension. Prove that it has the
given values on `K`, and that an element `a : L` with `a ^ 2 = algebraMap K L c` has the size
`‖c‖ ^ (1 / 2 : ℝ)`. -/
@[book "exr:lext-lean-spectral"]
def LextLeanSpectral : Prop :=
  ∀ (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
    (∀ x : K, spectralNorm K L (algebraMap K L x) = ‖x‖) ∧
      ∀ (a : L) (c : K), a ^ 2 = algebraMap K L c → spectralNorm K L a = ‖c‖ ^ (1 / 2 : ℝ)

/-- Replace `sorry` by your proof. -/
theorem lextLeanSpectral : LextLeanSpectral := by
  sorry

end Math3.Exercises.T5
