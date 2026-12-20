/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch09Tychonoff

/-!
# G1 Topology, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of G1 Topology, stated in
`Math3.Exercises.G1.Ch09Tychonoff`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:tych-lean`.
The first part is `isCompact_univ_pi`, and the second part is an instance of Mathlib. -/
@[book "exr:tych-lean"]
theorem tychLean : TychLean :=
  ⟨fun _ _ _ _ h => isCompact_univ_pi h, fun _ _ _ _ => inferInstance⟩

end Math3.Solutions.G1
