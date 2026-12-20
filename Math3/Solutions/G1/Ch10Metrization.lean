/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch10Metrization

/-!
# G1 Topology, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of G1 Topology, stated in
`Math3.Exercises.G1.Ch10Metrization`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:metz-lean`.
The three parts are instances of Mathlib. -/
@[book "exr:metz-lean"]
theorem metzLean : MetzLean :=
  ⟨fun _ _ _ _ => inferInstance, fun _ _ => inferInstance, fun _ _ _ _ => inferInstance⟩

end Math3.Solutions.G1
