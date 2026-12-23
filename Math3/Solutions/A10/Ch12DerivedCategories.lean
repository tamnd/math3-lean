/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch12DerivedCategories

/-!
# A10 Homological Algebra, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch12DerivedCategories`. The proof here is complete.
-/

universe u v w

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:dcat-lean-localization`.
Mathlib has the statement in both directions as `DerivedCategory.isIso_Q_map_iff_quasiIso`. -/
@[book "exr:dcat-lean-localization"]
theorem dcatLeanLocalization : DcatLeanLocalization.{u, v, w} := by
  delta DcatLeanLocalization
  intro C _ _ _ K L f _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  infer_instance

end Math3.Solutions.A10
