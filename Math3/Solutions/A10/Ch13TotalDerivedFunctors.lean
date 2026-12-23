/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch13TotalDerivedFunctors

/-!
# A10 Homological Algebra, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch13TotalDerivedFunctors`. The proof here is complete.
-/

universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:tdrf-lean`.
The class says that $\alpha$ makes `RF` the left Kan extension of $F$ along the
localization functor `L`. The isomorphism is the one that the universal property gives, as
`Functor.rightDerivedUnique`. -/
@[book "exr:tdrf-lean"]
theorem tdrfLean : TdrfLean.{u, v} := by
  delta TdrfLean
  intro C D H _ _ _ F L W _ RF RF' α β _ _
  exact ⟨Functor.rightDerivedUnique RF RF' α β W⟩

end Math3.Solutions.A10
