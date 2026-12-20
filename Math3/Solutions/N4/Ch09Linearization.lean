/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Exercises.N4.Ch09Linearization

/-!
# N4 Ordinary Differential Equations, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of N4 Ordinary Differential Equations, stated in
`Math3.Exercises.N4.Ch09Linearization`. The proof here is complete.
-/

namespace Math3.Solutions.N4

open ContinuousLinearMap Math3.Exercises.N4

/-- Solution of the exercise `exr:lzn-lean`. The first component has the derivative `snd` by
`hasFDerivAt_snd`. For the second, the chain rule `HasDerivAt.comp_hasFDerivAt` with
`Real.hasDerivAt_sin` and `hasFDerivAt_fst` gives `cos 0 • fst`, and `cos 0 = 1` removes the factor.
`HasFDerivAt.prodMk` puts the two components together, and `HasFDerivAt.fderiv` evaluates `fderiv`.
-/
@[book "exr:lzn-lean"]
theorem lznLean : LznLean := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => Real.sin p.1)
      (Real.cos ((0 : ℝ), (0 : ℝ)).1 • fst ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt _ hasFDerivAt_fst
  simp only [Real.cos_zero, one_smul] at h1
  have h : HasFDerivAt (fun p : ℝ × ℝ => (p.2, -Real.sin p.1))
      ((snd ℝ ℝ ℝ).prod (-(fst ℝ ℝ ℝ))) ((0 : ℝ), (0 : ℝ)) :=
    HasFDerivAt.prodMk hasFDerivAt_snd h1.neg
  refine ⟨h, fun y => ?_⟩
  rw [h.fderiv]
  simp

end Math3.Solutions.N4
