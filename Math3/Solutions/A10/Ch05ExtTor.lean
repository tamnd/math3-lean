/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch05ExtTor

/-!
# A10 Homological Algebra, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch05ExtTor`. The proof here is complete.
-/

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:exto-lean`.
The group `ZMod n` is cyclic, and Mathlib counts the kernel of multiplication by $m$ on
a finite cyclic group. The rest is the size of `ZMod n` and the order of the two numbers in the
gcd. -/
@[book "exr:exto-lean"]
theorem extoLean : ExtoLean := by
  delta ExtoLean
  intro m n _
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod n) m
  rw [Nat.card_zmod] at h
  rw [Nat.gcd_comm, ← h]
  rfl

end Math3.Solutions.A10
