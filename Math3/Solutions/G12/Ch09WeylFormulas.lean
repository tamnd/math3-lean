/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Tauto
import Math3.Exercises.G12.Ch09WeylFormulas

/-!
# G12 Lie Groups, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch09WeylFormulas`. The proof here is complete.
-/

namespace Math3.Solutions.G12

open Math3.Exercises.G12

/-- Solution of the exercise `exr:wint-even`.
If `a` or `b` is odd, then `a + 1` or `b + 1` is even. If both are even, then `a + b + 2` is
even. -/
@[book "exr:wint-even"]
theorem wintEven : WintEven := by
  delta WintEven
  intro a b
  have h : Even 2 := ⟨1, rfl⟩
  simp only [Nat.even_mul, Nat.even_add, Nat.not_even_one, h]
  tauto

end Math3.Solutions.G12
