/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Basic
import Math3.Core

/-!
# G12 Lie Groups, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch07PeterWeyl`.
-/

universe u

namespace Math3.Exercises.G12

/-- **Exercise (the mean of a matrix coefficient over a finite group in Lean).** Let `G` be a
finite group with a representation `ρ` on a complex space `V` in which only `0` is fixed by all
`g`. Prove in Lean that `∑_g f(ρ(g)v) = 0` for each linear form `f` and each `v ∈ V`. -/
@[book "exr:pewe-lean"]
def PeweLean : Prop :=
  ∀ (G V : Type u) [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V), (∀ w, (∀ g, ρ g w = w) → w = 0) →
      ∀ (f : V →ₗ[ℂ] ℂ) (v : V), ∑ g, f (ρ g v) = 0

/-- Replace `sorry` by your proof. -/
theorem peweLean : PeweLean.{u} := by
  sorry

end Math3.Exercises.G12
