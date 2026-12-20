/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch10GlobalGaussBonnet

/-!
# G3 Curves and Surfaces, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch10GlobalGaussBonnet`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Int Math3.Exercises.G3

/-- Solution of the exercise `exr:ggb-lean`: the two linear equations give `E = 3V` by `omega`. Then
`6V ≤ V(V - 1)` with `V > 0` gives `V ≥ 7` by `nlinarith`. -/
@[book "exr:ggb-lean"]
theorem ggbLean : GgbLean := by
  intro V E F hV hF hχ hK
  have hE : E = 3 * V := by omega
  refine ⟨hE, ?_⟩
  subst hE
  nlinarith

end Math3.Solutions.G3
