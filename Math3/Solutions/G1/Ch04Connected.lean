/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch04Connected

/-!
# G1 Topology, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of G1 Topology, stated in
`Math3.Exercises.G1.Ch04Connected`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:tcon-lean`. The two
parts are `IsConnected.image` and `isConnected_univ_pi`. -/
@[book "exr:tcon-lean"]
theorem tconLean : TconLean :=
  ⟨fun _ _ _ _ _ f hs hf => hs.image f hf.continuousOn,
    fun _ _ _ _ h => isConnected_univ_pi.mpr h⟩

end Math3.Solutions.G1
