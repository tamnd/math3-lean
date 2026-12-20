/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch01SpacesBases

/-!
# G1 Topology, Chapter 1: solutions

The solution of the Lean exercise of Chapter 1 of G1 Topology, stated in
`Math3.Exercises.G1.Ch01SpacesBases`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:tsp-lean`. The two
parts are `isOpen_iff_mem_nhds` and `closure_union`. -/
@[book "exr:tsp-lean"]
theorem tspLean : TspLean :=
  ⟨fun _ _ _ => isOpen_iff_mem_nhds, fun _ _ _ _ => closure_union⟩

end Math3.Solutions.G1
