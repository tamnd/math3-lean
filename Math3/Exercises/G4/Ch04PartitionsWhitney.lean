/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Math3.Core

/-!
# G4 Manifolds, Chapter 4: exercises

The Lean form of the Lean exercise of Chapter 4 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch04PartitionsWhitney`.
-/

namespace Math3.Exercises.G4

open Set
open scoped Manifold ContDiff

/-- **Exercise (a smooth Urysohn function in Lean).** Prove in Lean that for disjoint closed sets
`s` and `t` of `ℝ` there is a smooth function that is `0` on `s`, `1` on `t`, and takes values in
`[0, 1]`. -/
@[book "exr:pou-lean"]
def PouLean : Prop :=
  ∀ s t : Set ℝ, IsClosed s → IsClosed t → Disjoint s t →
    ∃ f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯, EqOn f 0 s ∧ EqOn f 1 t ∧ ∀ x, f x ∈ Icc 0 1

/-- Replace `sorry` by your proof. -/
theorem pouLean : PouLean := by
  sorry

end Math3.Exercises.G4
