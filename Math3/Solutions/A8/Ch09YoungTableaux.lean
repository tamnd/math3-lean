/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A8.Ch09YoungTableaux

/-!
# A8 Representations of Finite Groups, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of A8 Representations of Finite Groups, stated in
`Math3.Exercises.A8.Ch09YoungTableaux`. The proof here is complete.
-/

namespace Math3.Solutions.A8

open Math3.Exercises.A8

/-- Solution of the exercise `exr:ytab-lean-transpose`.
Take the conjugate of both sides and use `YoungDiagram.transpose_transpose`. -/
@[book "exr:ytab-lean-transpose"]
theorem ytabLeanTranspose : YtabLeanTranspose := by
  delta YtabLeanTranspose
  intro μ ν h
  rw [← YoungDiagram.transpose_transpose μ, h, YoungDiagram.transpose_transpose]

end Math3.Solutions.A8
