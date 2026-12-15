/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Function.Basic
import Math3.Core

/-!
# F1 Proofs, Chapter 5: exercises

The Lean form of the exercises of Chapter 5 of F1 Proofs. Each exercise is a `def` of type `Prop`
that carries the label of the book, and next to it a stub with `sorry` for you to fill in. The
solutions are in `Math3.Solutions.F1.Ch05Functions`.
-/

namespace Math3.Exercises.F1

/-- **Exercise (a composite of surjections in Lean).** If `f : α → β` and `g : β → γ` are
surjective, then `g ∘ f` is surjective. -/
@[book "exr:fun-lean-surjective-comp"]
def FunLeanSurjectiveComp : Prop :=
  ∀ (α β γ : Type) (f : α → β) (g : β → γ),
    Function.Surjective f → Function.Surjective g → Function.Surjective (g ∘ f)

/-- Replace `sorry` by your proof. Start with `intro α β γ f g hf hg c`, then
`obtain ⟨b, hb⟩ := hg c`. -/
theorem funLeanSurjectiveComp : FunLeanSurjectiveComp := by
  sorry

/-- **Exercise (a left inverse gives an injection, in Lean).** If `g : β → α` is a left inverse of
`f : α → β`, then `f` is injective. -/
@[book "exr:fun-lean-left-inverse"]
def FunLeanLeftInverse : Prop :=
  ∀ (α β : Type) (f : α → β) (g : β → α), Function.LeftInverse g f → Function.Injective f

/-- Replace `sorry` by your proof. After the hypotheses, start with `intro a b hab`. -/
theorem funLeanLeftInverse : FunLeanLeftInverse := by
  sorry

end Math3.Exercises.F1
