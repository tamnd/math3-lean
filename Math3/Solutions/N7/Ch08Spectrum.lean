/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch08Spectrum

/-!
# N7 Functional Analysis, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch08Spectrum`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:sptr-lean`.
The membership `z ∈ spectrum ℂ a` is by definition the statement `¬ IsUnit (algebraMap ℂ A z - a)`.
The algebra `X →L[ℂ] X` has `1 ≠ 0` exactly when `X ≠ {0}`, which gives `[Nontrivial A]`, and it is
complete when `X` is complete, which gives `[CompleteSpace A]`. -/
@[book "exr:sptr-lean"]
theorem sptrLean : SptrLean := by
  delta SptrLean
  refine ⟨?_, ?_⟩
  · intro A _ _ _ _ a
    obtain ⟨z, hz⟩ := spectrum.nonempty a
    exact ⟨z, hz⟩
  · intro X _ _ _ _ T
    exact spectrum.nonempty T

end Math3.Solutions.N7
