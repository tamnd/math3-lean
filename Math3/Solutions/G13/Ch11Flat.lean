/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch11Flat

/-!
# G13 Schemes, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch11Flat`. The proof here is complete.
-/

open TensorProduct

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:flm-lean`.
Mathlib has the theorem `Module.Flat.baseChange`. We use it for $A \to B$ and then
for $B \to C$. -/
@[book "exr:flm-lean"]
theorem flmLean : FlmLean := by
  delta FlmLean
  intro A B C M _ _ _ _ _ _ _ _
  have : Module.Flat B (B ⊗[A] M) := Module.Flat.baseChange A B M
  exact Module.Flat.baseChange B C (B ⊗[A] M)

end Math3.Solutions.G13
