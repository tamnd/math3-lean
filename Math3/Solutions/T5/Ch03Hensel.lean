/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch03Hensel

/-!
# T5 Local Fields, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch03Hensel`. The proof here is complete.
-/

open Polynomial

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lhen-lean-simple-root`.
Since `‖f'(a)‖ = 1`, the hypothesis of `hensels_lemma` is `‖f(a)‖ < 1`. -/
@[book "exr:lhen-lean-simple-root"]
theorem lhenLeanSimpleRoot : LhenLeanSimpleRoot := by
  delta LhenLeanSimpleRoot
  intro p _ f a h1 h2
  obtain ⟨z, hz, hza, -⟩ := hensels_lemma (F := f) (a := a)
    (by simpa only [coe_aeval_eq_eval, h2, one_pow] using h1)
  simp only [coe_aeval_eq_eval, h2] at hz hza
  exact ⟨z, hz, hza⟩

end Math3.Solutions.T5
