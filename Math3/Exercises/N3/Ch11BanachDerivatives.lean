/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Math3.Core

/-!
# N3 Real Analysis, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of N3 Real Analysis. The exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.N3.Ch11BanachDerivatives`.
-/

namespace Math3.Exercises.N3

/-- **Exercise (the derivative of a bilinear map in Lean).** Mathlib writes
`IsBoundedBilinearMap 𝕜 b` for a bounded bilinear map `b : E × F → G`, and `h.deriv p` for its
derivative at `p`. Prove in Lean that a bounded bilinear map has the derivative `h.deriv p` at each
point `p`, and that the product `q ↦ q.1 * q.2` of real numbers has at `p` the derivative
`h ↦ p.1 * h.2 + h.1 * p.2`. -/
@[book "exr:bder-lean"]
def BderLean : Prop :=
  (∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (b : E × F → G)
      (h : IsBoundedBilinearMap ℝ b) (p : E × F), HasFDerivAt b (h.deriv p) p) ∧
    ∀ p : ℝ × ℝ, ∃ D : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2) D p ∧
      ∀ h : ℝ × ℝ, D h = p.1 * h.2 + h.1 * p.2

/-- Replace `sorry` by your proof. -/
theorem bderLean : BderLean := by
  sorry

end Math3.Exercises.N3
