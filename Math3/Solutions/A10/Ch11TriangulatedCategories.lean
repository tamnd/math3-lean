/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch11TriangulatedCategories

/-!
# A10 Homological Algebra, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch11TriangulatedCategories`. The proof here is complete.
-/

universe u v

open CategoryTheory Limits Pretriangulated

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:tria-lean`.
The contractible triangle of the first object is distinguished. The morphism of
triangles that starts with the identity and the first morphism of the triangle gives a third
morphism, and its square says that the composite factors through $0$. Mathlib has the claim as
`comp_distTriang_mor_zero₁₂`. -/
@[book "exr:tria-lean"]
theorem triaLean : TriaLean.{u, v} := by
  delta TriaLean
  intro C _ _ _ _ _ _ T hT
  have h := contractible_distinguished T.obj₁
  obtain ⟨c, hc, _⟩ :=
    complete_distinguished_triangle_morphism _ _ h hT (𝟙 _) T.mor₁ rfl
  exact hc.symm.trans zero_comp

end Math3.Solutions.A10
