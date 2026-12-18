/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch12Exterior

/-!
# A2 Advanced Linear Algebra, Chapter 12: solutions

The solutions of the Lean exercises of Chapter 12 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch12Exterior`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Math3.Exercises.A2

/-- Solution of the exercise `exr:wedge-lean-finrank`: `finrank` of `⋀[ℚ]^2 ℚ⁴` is `C(4, 2)`, and
`C(4, 2) = 6`. This checks the formula `dim Λ^k V = C(n, k)` of the book in one case, but not
that the `e_S` form a basis. -/
@[book "exr:wedge-lean-finrank"]
theorem wedgeLeanFinrank : WedgeLeanFinrank := by
  rw [WedgeLeanFinrank, exteriorPower.finrank_eq, Module.finrank_fin_fun]
  rfl

/-- Solution of the exercise `exr:wedge-lean-dependent`: this is Mathlib's
`AlternatingMap.map_linearDependent`, part 4 of the rules for alternating maps in the book. -/
@[book "exr:wedge-lean-dependent"]
theorem wedgeLeanDependent : WedgeLeanDependent := by
  intro M N _ _ _ _ f v h
  exact f.map_linearDependent v h

end Math3.Solutions.A2
