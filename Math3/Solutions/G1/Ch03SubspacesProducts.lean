/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch03SubspacesProducts

/-!
# G1 Topology, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of G1 Topology, stated in
`Math3.Exercises.G1.Ch03SubspacesProducts`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:spq-lean`. The two
parts are `continuous_pi_iff` and `continuous_quot_mk`. -/
@[book "exr:spq-lean"]
theorem spqLean : SpqLean :=
  ⟨fun _ _ _ _ _ _ => continuous_pi_iff, fun _ _ _ => continuous_quot_mk⟩

end Math3.Solutions.G1
