/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N3.Ch07NormedSpaces

/-!
# N3 Real Analysis, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch07NormedSpaces`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Math3.Exercises.N3

/-- Solution of the exercise `exr:nsp-lean`. The parts are `le_opNorm`, `opNorm_le_bound`,
`opNorm_comp_le` and `Summable.of_norm`. -/
@[book "exr:nsp-lean"]
theorem nspLean : NspLean :=
  fun _ _ _ _ _ _ _ _ _ => ⟨fun T x => T.le_opNorm x, fun T _ hM h => T.opNorm_le_bound hM h,
    fun S T => S.opNorm_comp_le T, fun _ _ h => h.of_norm⟩

end Math3.Solutions.N3
