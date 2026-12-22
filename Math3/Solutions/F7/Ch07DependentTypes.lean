/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch07DependentTypes

/-!
# F7 Type Theory, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch07DependentTypes`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:dept-lean-sigma`. The term `p.snd` has the type `Fin (p.fst + 1)`,
by the rule ΣE₂. So the second statement is an equality in that type, and the numeral `2` is
elaborated as a term of `Fin (p.fst + 1)`. Once `p` is replaced by the pair, both proofs are `rfl`,
so the kernel decides each by conversion: it contracts the projection of the pair, so `p.fst`
becomes `3`, and the type of `2` becomes `Fin (3 + 1)`, which computes to `Fin 4`. -/
@[book "exr:dept-lean-sigma"]
theorem deptLeanSigma : DeptLeanSigma :=
  by
    delta DeptLeanSigma
    rintro p rfl
    exact ⟨rfl, rfl⟩

end Math3.Solutions.F7
