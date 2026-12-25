/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N7.Ch10CompactSpectralTheorem

/-!
# N7 Functional Analysis, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of N7 Functional Analysis, stated in
`Math3.Exercises.N7.Ch10CompactSpectralTheorem`. The proof here is complete.
-/

namespace Math3.Solutions.N7

open Math3.Exercises.N7

/-- Solution of the exercise `exr:cst-lean`.
The first statement is part 3 of `thm:cst-spectral`: the kernel of `T` is the eigenspace of `0`, so
the space is the closure of the sum of all eigenspaces. The second is the case of the proof where
the process stops at once: if the first eigenvalue is `0`, then `‖T‖ = 0`. -/
@[book "exr:cst-lean"]
theorem cstLean : CstLean := by
  delta CstLean
  intro E _ _ _ T hT hs
  exact ⟨Submodule.topologicalClosure_eq_top_iff.mpr
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs),
    fun h => (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hT hs).mp h⟩

end Math3.Solutions.N7
