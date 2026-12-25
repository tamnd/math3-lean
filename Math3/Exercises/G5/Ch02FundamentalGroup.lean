/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch02FundamentalGroup`.
-/

namespace Math3.Exercises.G5

/-- **Exercise (the fundamental group of the circle in Lean).** Prove in Lean that the
fundamental group of the circle is $\mathbb{Z}$. In Mathlib the circle is `AddCircle (1 : ℝ)`, the
line modulo $1$, and the fundamental group at `x` is `FundamentalGroup (AddCircle (1 : ℝ)) x`. It
is a multiplicative group, so $\mathbb{Z}$ appears as `Multiplicative ℤ`. -/
@[book "exr:fgrp-lean-circle"]
def FgrpLeanCircle : Prop :=
  ∀ x : AddCircle (1 : ℝ),
    Nonempty (FundamentalGroup (AddCircle (1 : ℝ)) x ≃* Multiplicative ℤ)

/-- Replace `sorry` by your proof. -/
theorem fgrpLeanCircle : FgrpLeanCircle := by
  sorry

end Math3.Exercises.G5
