/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch05Polynomials

/-!
# A2 Advanced Linear Algebra, Chapter 5: solutions

The solutions of the Lean exercises of Chapter 5 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch05Polynomials`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Math3.Exercises.A2 Polynomial

/-- Solution of the exercise `exr:minp-lean`: the characteristic polynomial of `A` is
`x^2 - (tr A) x + det A`, and `A` is a root of it by the Cayley-Hamilton theorem. -/
@[book "exr:minp-lean"]
theorem minpLean : MinpLean := by
  intro A
  have h := A.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  exact h

end Math3.Solutions.A2
