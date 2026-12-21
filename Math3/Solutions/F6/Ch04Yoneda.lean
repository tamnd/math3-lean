/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Yoneda
import Math3.Exercises.F6.Ch04Yoneda

/-!
# F6 Category Theory, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch04Yoneda`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:yon-lean-iso`. A fully faithful functor reflects
isomorphisms: `Yoneda.fullyFaithful.preimageIso` turns `e` into an isomorphism `X ≅ Y`. -/
@[book "exr:yon-lean-iso"]
theorem yonLeanIso : YonLeanIso := by
  intro C _ X Y e
  exact ⟨Yoneda.fullyFaithful.preimageIso e⟩

end Math3.Solutions.F6
