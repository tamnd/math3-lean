/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch06GroupCohomology

/-!
# A10 Homological Algebra, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch06GroupCohomology`. The proof here is complete.
-/

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:grco-lean-hilbert`.
The hypothesis and the claim are the definitions of `IsMulCocycle₁` and
`IsMulCoboundary₁`. -/
@[book "exr:grco-lean-hilbert"]
theorem grcoLeanHilbert : GrcoLeanHilbert := by
  delta GrcoLeanHilbert
  intro K L _ _ _ _ f hf
  exact groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf

end Math3.Solutions.A10
