/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch04FirstFundamentalForm

/-!
# G3 Curves and Surfaces, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch04FirstFundamentalForm`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Real Matrix Math3.Exercises.G3

/-- Solution of the exercise `exr:ffm-lean`: the first part is `det_fin_two_of` and `ring`. The
second part uses `cosh^2 v = sinh^2 v + 1` and `sin^2 u + cos^2 u = 1`. -/
@[book "exr:ffm-lean"]
theorem ffmLean : FfmLean := by
  intro a b u v
  refine ⟨?_, ?_⟩
  · rw [det_fin_two_of]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  · linear_combination (sin u ^ 2 + cos u ^ 2) * cosh_sq (x := v) + sin_sq_add_cos_sq u

end Math3.Solutions.G3
