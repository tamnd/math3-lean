/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch08ComputablyEnumerable

/-!
# F5 Computability, Chapter 8: solutions

The solution of the Lean exercise of Chapter 8 of F5 Computability, stated in
`Math3.Exercises.F5.Ch08ComputablyEnumerable`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- Solution of the exercise `exr:cenum-lean`. This is the complement theorem,
`ComputablePred.computable_iff_re_compl_re`. -/
@[book "exr:cenum-lean"]
theorem cenumLean : CenumLean := by
  delta CenumLean
  intro p _ h1 h2
  exact ComputablePred.computable_iff_re_compl_re.2 ⟨h1, h2⟩

end Math3.Solutions.F5
