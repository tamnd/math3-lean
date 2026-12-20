/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Math3.Exercises.N4.Ch06SeriesSolutions

/-!
# N4 Ordinary Differential Equations, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch06SeriesSolutions`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open Math3.Exercises.N4

/-- Solution of the exercise `exr:frob-lean`. `hasDerivAt_pow` with `HasDerivAt.const_mul`,
`HasDerivAt.sub_const` and `HasDerivAt.div_const` gives the first derivative `3s` at every
point, and `HasDerivAt.deriv` turns it into a statement on `deriv`. The second derivative `3`
follows by `simp`, and `ring` checks the identity. -/
@[book "exr:frob-lean"]
theorem frobLean : FrobLean := by
  intro t
  have h1 : deriv (fun s : ℝ => (3 * s ^ 2 - 1) / 2) = fun s => 3 * s := by
    funext s
    have h : HasDerivAt (fun s : ℝ => (3 * s ^ 2 - 1) / 2) (3 * s) s := by
      have h0 := HasDerivAt.div_const (((hasDerivAt_pow 2 s).const_mul 3).sub_const 1) (2 : ℝ)
      convert h0 using 1
      norm_num
      ring
    exact h.deriv
  have h2 : deriv (fun s : ℝ => 3 * s) t = 3 := by
    simp
  rw [h1, h2]
  ring

end Math3.Solutions.N4
