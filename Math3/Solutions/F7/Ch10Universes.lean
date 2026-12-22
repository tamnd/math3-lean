/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch10Universes

/-!
# F7 Type Theory, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch10Universes`. The proofs here are complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:univ-lean-prop`. The type `∀ p : Prop, p → p` is a Π-type over
`Prop : Type` into a proposition, so it lives in `Sort (imax 1 0)`, which is `Prop`. So the equation
is an equation at the type `Prop`, between two terms of `Prop`, and `rfl` proves it. The type `∀ α :
Type, α → α` is a Π-type over `Type : Type 1` into `Type`, so it lives in `Sort (imax 2 1)`, which
is `Sort 2`, that is `Type 1`, and not in `Type`. Lean accepts both by `rfl`. -/
@[book "exr:univ-lean-prop"]
theorem univLeanProp : UnivLeanProp :=
  by
    delta UnivLeanProp
    exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Solution of the exercise `exr:univ-lean-lift`. Lean is not cumulative, so `α : Type` is not a
term of `Type 1`. The repair is `ULift.{1} α : Type 1`, with the maps `ULift.up` and `ULift.down`,
which undo each other by `rfl`. The proofs `h₁` and `h₂` are equal by `proof_irrel h₁ h₂`, and also
by `rfl`, since Lean has definitional proof irrelevance: `fun _ _ _ => rfl` proves the statement as
well. -/
@[book "exr:univ-lean-lift"]
theorem univLeanLift : UnivLeanLift :=
  by
    delta UnivLeanLift
    exact ⟨fun α => ⟨ULift.{1} α, ULift.up, ULift.down, fun _ => rfl, fun _ => rfl⟩,
      fun _ h₁ h₂ => proof_irrel h₁ h₂⟩

end Math3.Solutions.F7
