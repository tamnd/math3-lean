/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch04CoveringSpaces`.
-/

namespace Math3.Exercises.G5

/-- **Exercise (the line covers the circle in Lean).** Prove in Lean that the map
$\mathbb{R} \to \mathbb{R} / \mathbb{Z}$ is a covering map. In Mathlib, `AddCircle (1 : ℝ)` is the
quotient of $\mathbb{R}$ by the subgroup $\mathbb{Z}$, the coercion `(↑)` is the quotient map, and
`IsCoveringMap` is the covering map of the book. -/
@[book "exr:covr-lean-line"]
def CovrLeanLine : Prop :=
  IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ))

/-- Replace `sorry` by your proof. -/
theorem covrLeanLine : CovrLeanLine := by
  sorry

end Math3.Exercises.G5
