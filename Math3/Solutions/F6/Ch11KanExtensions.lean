/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Math3.Exercises.F6.Ch11KanExtensions

/-!
# F6 Category Theory, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch11KanExtensions`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:kan-lean`. The adjunction is Mathlib's `L.lanAdjunction H`. -/
@[book "exr:kan-lean"]
theorem kanLean : KanLean :=
  fun _ _ _ _ H _ L _ => ⟨L.lanAdjunction H⟩

end Math3.Solutions.F6
