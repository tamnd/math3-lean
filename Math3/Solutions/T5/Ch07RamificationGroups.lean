/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch07RamificationGroups

/-!
# T5 Local Fields, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch07RamificationGroups`. The proof here is complete.
-/

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lrmg-lean-inertia`.
The inertia group is the kernel of a homomorphism, so it is normal. For the conjugate,
`(h * g * h⁻¹) • x - x = h • (g • y - y)` with `y = h⁻¹ • x`. -/
@[book "exr:lrmg-lean-inertia"]
theorem lrmgLeanInertia : LrmgLeanInertia := by
  delta LrmgLeanInertia
  refine ⟨fun K L _ _ _ A => MonoidHom.normal_ker _, fun G R _ _ _ I hI g h hg x => ?_⟩
  have := hI h _ (hg (h⁻¹ • x))
  rwa [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at this

end Math3.Solutions.T5
