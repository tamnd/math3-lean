/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Adjunction.Basic
import Math3.Exercises.F6.Ch06Adjunctions

/-!
# F6 Category Theory, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch06Adjunctions`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:adj-lean-triangle`. The first part is the field
`right_triangle_components`. By `Adjunction.homEquiv_unit` the transpose of `ε_Y` is
`η_{G(Y)} ≫ G(ε_Y)`, which is the first part again. -/
@[book "exr:adj-lean-triangle"]
theorem adjLeanTriangle : AdjLeanTriangle := by
  intro C D _ _ F G adj Y
  exact ⟨adj.right_triangle_components Y, by
    rw [adj.homEquiv_unit]
    exact adj.right_triangle_components Y⟩

end Math3.Solutions.F6
