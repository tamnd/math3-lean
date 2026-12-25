/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch03BoundedOperators

/-!
# N7 Functional Analysis, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch03BoundedOperators`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:bop-lean`.
In Mathlib, `E →L[ℝ] F` is the space of bounded linear maps, with the operator norm
`ContinuousLinearMap.opNorm`. The lemma `le_opNorm` is its defining bound. A functional `f :
StrongDual ℝ E` is a map `E →L[ℝ] ℝ`, so the same lemma applies. -/
@[book "exr:bop-lean"]
theorem bopLean : BopLean := by
  delta BopLean
  intro E F _ _ _ _
  exact ⟨fun T x => T.le_opNorm x, fun f x => f.le_opNorm x⟩

end Math3.Solutions.N7
