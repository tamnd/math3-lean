/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G1.Ch11CompleteBaire

/-!
# G1 Topology, Chapter 11: solutions

The solution of the Lean exercise of Chapter 11 of G1 Topology, stated in
`Math3.Exercises.G1.Ch11CompleteBaire`. The proof here is complete.
-/

namespace Math3.Solutions.G1

open Math3.Exercises.G1

/-- Solution of the exercise `exr:cplt-lean`.
The two parts are `dense_iInter_of_isOpen` and `IsGδ.polishSpace`. -/
@[book "exr:cplt-lean"]
theorem cpltLean : CpltLean :=
  ⟨fun _ _ _ _ ho hd => dense_iInter_of_isOpen ho hd, fun _ _ _ _ hs => hs.polishSpace⟩

end Math3.Solutions.G1
