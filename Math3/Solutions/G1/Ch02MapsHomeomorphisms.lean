/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch02MapsHomeomorphisms

/-!
# G1 Topology, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of G1 Topology, stated in
`Math3.Exercises.G1.Ch02MapsHomeomorphisms`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:tmap-lean`. The two
parts are `continuous_iff_isClosed` and `Continuous.comp`. -/
@[book "exr:tmap-lean"]
theorem tmapLean : TmapLean :=
  ⟨fun _ _ _ _ _ => continuous_iff_isClosed, fun _ _ _ _ _ _ _ _ hf hg => hg.comp hf⟩

end Math3.Solutions.G1
