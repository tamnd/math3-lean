/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch02LongExactSequences

/-!
# A10 Homological Algebra, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch02LongExactSequences`. The proof here is complete.
-/

universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:lexh-lean-cone`.
In the homotopy category the quasi-isomorphisms are the morphisms with an acyclic cone,
and Mathlib states this for distinguished triangles. -/
@[book "exr:lexh-lean-cone"]
theorem lexhLeanCone : LexhLeanCone.{u, v} := by
  delta LexhLeanCone
  intro V _ _ A B f h
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ObjectProperty.trW.mk _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
    ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2 h)

end Math3.Solutions.A10
