/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Math3.Exercises.N3.Ch11BanachDerivatives

/-!
# N3 Real Analysis, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch11BanachDerivatives`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:bder-lean`. The first part is
`IsBoundedBilinearMap.hasFDerivAt`. For the second part, `isBoundedBilinearMap_mul` makes the
product a bounded bilinear map, and `IsBoundedBilinearMap.deriv_apply` holds by definition. -/
@[book "exr:bder-lean"]
theorem bderLean : BderLean :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ h p => h.hasFDerivAt p,
    fun p => ⟨_, (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℝ)).hasFDerivAt p, fun _ => rfl⟩⟩

end Math3.Solutions.N3
