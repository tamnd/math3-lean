/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Math3.Exercises.F6.Ch05Limits

/-!
# F6 Category Theory, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch05Limits`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Limits Math3.Exercises.F6

/-- Solution of the exercise `exr:lim-lean-terminal`. The morphisms are `hT'.from T` and
`hT.from T'`, and each composite is the identity, since a terminal object has one endomorphism.
Mathlib has this as `IsTerminal.uniqueUpToIso`. -/
@[book "exr:lim-lean-terminal"]
theorem limLeanTerminal : LimLeanTerminal := by
  intro C _ T T' hT hT'
  exact ⟨{ hom := hT'.from T
           inv := hT.from T'
           hom_inv_id := hT.hom_ext _ _
           inv_hom_id := hT'.hom_ext _ _ }⟩

end Math3.Solutions.F6
