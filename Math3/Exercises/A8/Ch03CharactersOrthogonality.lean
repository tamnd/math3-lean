/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Character
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch03CharactersOrthogonality`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (the degree of a character in Lean).** Mathlib defines the character of a
representation $\rho$ of finite dimension as `ρ.character`, the function
$g \mapsto \operatorname{tr}\rho(g)$. Prove $\chi(1) = \dim V$ with
`Representation.char_one`, or by unfolding the definition. -/
@[book "exr:chor-lean-char-one"]
def ChorLeanCharOne : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V),
      ρ.character 1 = Module.finrank k V

/-- Replace `sorry` by your proof. -/
theorem chorLeanCharOne : ChorLeanCharOne.{u} := by
  sorry

end Math3.Exercises.A8
