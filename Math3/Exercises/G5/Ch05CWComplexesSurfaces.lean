/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch05CWComplexesSurfaces`.
-/

namespace Math3.Exercises.G5

open Topology

universe u

/-- **Exercise (closed cells are compact in Lean).** Prove in Lean that each closed cell of a CW
complex is compact. In Mathlib a CW complex is a set `C` in a topological space with an instance
`CWComplex C`. The type `RelCWComplex.cell C n` indexes its $n$-cells, and
`RelCWComplex.closedCell n i` is the closed cell of the cell `i`. -/
@[book "exr:cw-lean-closed-cell"]
def CwLeanClosedCell : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (C : Set X) [CWComplex C] (n : ℕ)
    (i : RelCWComplex.cell C n), IsCompact (RelCWComplex.closedCell n i)

/-- Replace `sorry` by your proof. -/
theorem cwLeanClosedCell : CwLeanClosedCell := by
  sorry

end Math3.Exercises.G5
