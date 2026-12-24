/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch03VanKampen`.
-/

namespace Math3.Exercises.G5

open FreeGroup

/-- **Exercise (a commutator in the free group in Lean).** Prove in Lean that the commutator of
the two generators of the free group on two letters is not $1$. In Mathlib, `FreeGroup (Fin 2)` is
the free group on the letters $0$ and $1$, and `of i` is the letter $i$. Equality in this group is
decidable, by the reduced words of `FreeGroup.toWord`. -/
@[book "exr:svk-lean-commutator"]
def SvkLeanCommutator : Prop :=
  (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ : FreeGroup (Fin 2)) ≠ 1

/-- Replace `sorry` by your proof. -/
theorem svkLeanCommutator : SvkLeanCommutator := by
  sorry

end Math3.Exercises.G5
