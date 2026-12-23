/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Algebra.Group.Basic
import Math3.Core

/-!
# G12 Lie Groups, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch03ClosedSubgroups`.
-/

universe u

namespace Math3.Exercises.G12

/-- **Exercise (open subgroups are closed in Lean).** Prove in Lean that an open subgroup of a
topological group is closed. -/
@[book "exr:gsub-lean"]
def GsubLean : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G),
    IsOpen (H : Set G) → IsClosed (H : Set G)

/-- Replace `sorry` by your proof. -/
theorem gsubLean : GsubLean.{u} := by
  sorry

end Math3.Exercises.G12
