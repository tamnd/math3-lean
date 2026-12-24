/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G5.Ch05CWComplexesSurfaces

/-!
# G5 Algebraic Topology, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of G5 Algebraic Topology, stated in
`Math3.Exercises.G5.Ch05CWComplexesSurfaces`. The proof here is complete.
-/

namespace Math3.Solutions.G5

open Math3.Exercises.G5 Topology

/-- Solution of the exercise `exr:cw-lean-closed-cell`.
A closed cell is the image of a closed ball under the characteristic map, and Mathlib's lemma
`RelCWComplex.isCompact_closedCell` states that it is compact. -/
@[book "exr:cw-lean-closed-cell"]
theorem cwLeanClosedCell : CwLeanClosedCell := by
  delta CwLeanClosedCell
  intro X _ C _ n i
  exact RelCWComplex.isCompact_closedCell

end Math3.Solutions.G5
