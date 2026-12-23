/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Transfer
import Math3.Core

/-!
# G12 Lie Groups, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of G12 Lie Groups. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G12.Ch08MaximalTori`.
-/

universe u

namespace Math3.Exercises.G12

/-- **Exercise (conjugate elements of an abelian Sylow subgroup in Lean).** Let `P` be an abelian
Sylow subgroup of a finite group `G`, and let `s, t ∈ P` be conjugate in `G`. Show that
`t = nsn⁻¹` with an `n` that normalizes `P`. Prove it in Lean. -/
@[book "exr:mtor-lean"]
def MtorLean : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) → ∀ s t g : G, s ∈ P → t ∈ P → t = g * s * g⁻¹ →
      ∃ n ∈ Subgroup.normalizer (P : Set G), t = n * s * n⁻¹

/-- Replace `sorry` by your proof. -/
theorem mtorLean : MtorLean.{u} := by
  sorry

end Math3.Exercises.G12
