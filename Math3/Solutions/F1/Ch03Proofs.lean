/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F1.Ch03Proofs

/-!
# F1 Proofs, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:sum-of-two-evens`. Write $m = r + r$ and $n = s + s$; then
$m + n = (r + s) + (r + s)$. -/
@[book "exr:sum-of-two-evens"]
theorem sumOfTwoEvens : Math3.Exercises.F1.SumOfTwoEvens := by
  rintro m n ⟨r, rfl⟩ ⟨s, rfl⟩
  exact ⟨r + s, by omega⟩

end Math3.Solutions.F1
