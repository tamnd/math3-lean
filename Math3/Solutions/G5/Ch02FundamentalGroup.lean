/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch02FundamentalGroup

/-!
# G5 Algebraic Topology, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch02FundamentalGroup`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5

/-- Solution of the exercise `exr:fgrp-lean-circle`.
Mathlib's isomorphism `AddCircle.windingNumberIso` gives the answer at each point. -/
@[book "exr:fgrp-lean-circle"]
theorem fgrpLeanCircle : FgrpLeanCircle := by
  delta FgrpLeanCircle
  exact fun x => ⟨AddCircle.windingNumberIso x⟩

end Math3.Solutions.G5
