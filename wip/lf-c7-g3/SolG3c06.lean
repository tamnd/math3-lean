/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch06GaussCurvature

/-!
# G3 Curves and Surfaces, Chapter 6: solutions

The solutions of the Lean exercises of Chapter 6 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch06GaussCurvature`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Real Matrix Math3.Exercises.G3

/-- Solution of the exercise `exr:gcv-lean`: the first part writes both determinants with their
entries and ends with `ring`. The second part is `H^2 - (√(H^2 - K))^2 = K`. -/
@[book "exr:gcv-lean"]
theorem gcvLean : GcvLean := by
  intro a b c d t H K hK
  refine ⟨?_, ?_⟩
  · rw [det_fin_two, trace_fin_two, det_fin_two_of]
    simp
    ring
  · linear_combination -Real.sq_sqrt (sub_nonneg.2 hK)

end Math3.Solutions.G3
