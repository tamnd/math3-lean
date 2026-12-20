/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch06CountabilitySeparation

/-!
# G1 Topology, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of G1 Topology, stated in
`Math3.Exercises.G1.Ch06CountabilitySeparation`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:sax-lean`.
The two parts are `Set.Finite.isClosed` and `Topology.IsClosedEmbedding.normalSpace`. -/
@[book "exr:sax-lean"]
theorem saxLean : SaxLean :=
  ⟨fun _ _ _ _ h => h.isClosed, fun _ _ _ _ _ _ hf => hf.normalSpace⟩

end Math3.Solutions.G1
