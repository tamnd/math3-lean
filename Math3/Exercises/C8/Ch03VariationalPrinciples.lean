/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch03VariationalPrinciples`.
-/

namespace Math3.Exercises.C8

/-- **Exercise (a minimum is stationary, in Lean).** Prove in Lean that a minimum of a functional is
stationary. Here `S` is a function on a real vector space of curves, and `h` is a direction. Mathlib
has `IsLocalMin.hasDerivAt_eq_zero`. -/
@[book "exr:varp-lean-stationary"]
def VarpLeanStationary : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (S : E → ℝ) (q h : E) (d : ℝ),
    IsLocalMin (fun s : ℝ => S (q + s • h)) 0 →
      HasDerivAt (fun s : ℝ => S (q + s • h)) d 0 → d = 0

/-- Replace `sorry` by your proof. -/
theorem varpLeanStationary : VarpLeanStationary := by
  sorry

end Math3.Exercises.C8
