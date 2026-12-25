/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch05BaireAtWork`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (the open mapping theorem in Lean).** In Lean with Mathlib, let `E` and `F` be real
Banach spaces, and let `T : E →L[ℝ] F` be onto. Prove `IsOpenMap T`, as in `thm:omap-open-mapping`.
Then let `T` be one to one too, and build `S : F →L[ℝ] E` with `T (S y) = y` for all `y`, as in
`thm:omap-bounded-inverse`. -/
@[book "exr:omap-lean"]
def OmapLean : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F),
    Function.Surjective T →
      IsOpenMap T ∧ (Function.Injective T → ∃ S : F →L[ℝ] E, ∀ y, T (S y) = y)

/-- Replace `sorry` by your proof. -/
theorem omapLean : OmapLean := by
  sorry

end Math3.Exercises.N7
