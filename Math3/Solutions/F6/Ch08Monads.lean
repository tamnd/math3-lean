/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.CategoryTheory.Monad.Adjunction
import Math3.Exercises.F6.Ch08Monads

/-!
# F6 Category Theory, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of F6 Category Theory, stated in
`Math3.Exercises.F6.Ch08Monads`. The proof here is complete.
-/

namespace Math3.Solutions.F6

open CategoryTheory Math3.Exercises.F6

/-- Solution of the exercise `exr:mnd-lean`. Mathlib builds `adj.toMonad` with the functor
`F ⋙ G`, the unit `adj.unit` and the multiplication `G` applied to the counit at `F.obj X`, so
both parts hold by definition. -/
@[book "exr:mnd-lean"]
theorem mndLean : MndLean :=
  fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

end Math3.Solutions.F6
