/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch03Resolutions

/-!
# A10 Homological Algebra, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch03Resolutions`. The proof here is complete.
-/

universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:resl-lean`.
The equivalence is in Mathlib as `ProjectiveResolution.homotopyEquiv`. -/
@[book "exr:resl-lean"]
theorem reslLean : ReslLean.{u, v} := by
  delta ReslLean
  intro C _ _ X P Q
  exact ⟨ProjectiveResolution.homotopyEquiv P Q⟩

end Math3.Solutions.A10
