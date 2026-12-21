/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C5.Ch09SpectralClustering

/-!
# C5 Data Analysis, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of C5 Data Analysis, stated in
`Math3.Exercises.C5.Ch09SpectralClustering`. The proof here is complete.
-/

namespace Math3.Solutions.C5

open Math3.Exercises.C5
open Matrix

/-- Solution of the exercise `exr:spc-lean-ones`. After `ext i`, the goal is row `i` of `L 1`. The
row formula turns it into `∑_{j ∼ i} (1 - 1)`, which `simp` reduces to `0`. -/
@[book "exr:spc-lean-ones"]
theorem spcLeanOnes : SpcLeanOnes :=
  by
    delta SpcLeanOnes
    intro V _ _ G _
    ext i
    rw [SimpleGraph.lapMatrix_mulVec_apply']
    simp

end Math3.Solutions.C5
