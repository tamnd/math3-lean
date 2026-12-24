/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Character
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch05InductionReciprocity`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (the character of a tensor product in Lean).** Mathlib writes the tensor product
of representations $\rho$ and $\sigma$ as `ρ.tprod σ`. Show that its character is the product
of the characters, with `Representation.char_tensor`. -/
@[book "exr:indr-lean-char-tensor"]
def IndrLeanCharTensor : Prop :=
  ∀ (k G V W : Type u) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) (g : G),
      (ρ.tprod σ).character g = ρ.character g * σ.character g

/-- Replace `sorry` by your proof. -/
theorem indrLeanCharTensor : IndrLeanCharTensor.{u} := by
  sorry

end Math3.Exercises.A8
