/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Instances.Real.Lemmas
import Math3.Core

/-!
# C8 Classical Mechanics, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of C8 Classical Mechanics. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C8.Ch10LiouvilleArnold`.
-/

namespace Math3.Exercises.C8

/-- **Exercise (a subgroup of the line is cyclic or dense, in Lean).** A discrete subgroup of `ℝ` is
cyclic (`prop:larn-discrete-subgroups` with `n = 1`). Prove in Lean that a subgroup of `ℝ` that is
not cyclic is dense. Look for `AddSubgroup.dense_or_isCyclic` in Mathlib. -/
@[book "exr:larn-lean"]
def LarnLean : Prop :=
  ∀ G : AddSubgroup ℝ, ¬ IsAddCyclic G → Dense (G : Set ℝ)

/-- Replace `sorry` by your proof. -/
theorem larnLean : LarnLean := by
  sorry

end Math3.Exercises.C8
