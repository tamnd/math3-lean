/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch11Identity
import Math3.Core

/-!
# F7 Type Theory, Chapter 11: exercises

The Lean form of the Lean exercises of Chapter 11 of F7 Type Theory. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F7.Ch11Identity`.
-/

namespace Math3.Exercises.F7

open Math3.F7

/-- **Exercise (univalence fails for every type with a nontrivial equivalence).** Generalise the
theorem that univalence is false in Lean: let `α : Type` have an equivalence `e : α ≃ α` with `e ≠
Equiv.refl α`, and let `ua` satisfy `Equiv.cast (ua e) = e` for every `e`. Prove `False`, on paper
and in Lean.

In Lean: the proof on paper is left out, and `ua` is a map `(α ≃ α) → α = α`. -/
@[book "exr:idty-not-lean-general"]
def IdtyNotLeanGeneral : Prop :=
  ∀ (α : Type) (e : α ≃ α), e ≠ Equiv.refl α →
    ∀ ua : (α ≃ α) → α = α, (∀ e, Equiv.cast (ua e) = e) → False

/-- Replace `sorry` by your proof. -/
theorem idtyNotLeanGeneral : IdtyNotLeanGeneral := by
  sorry

/-- **Exercise (transport in Lean).** In Lean, define `transport P h u` by `Eq.rec` with the motive
`fun x _ => P x`. Prove `transport P rfl u = u` by `rfl`, prove the second law of the laws of
transport, and show that `transport P h u = h ▸ u` holds by `rfl`.

In Lean: `transport` is `transportIdty` of the chapter, which is this definition, and the three
statements are given for a family `P : α → Type`. -/
@[book "exr:idty-lean-transport"]
def IdtyLeanTransport : Prop :=
  ∀ (α : Type) (P : α → Type) (x y z : α) (u : P x) (h : x = y) (k : y = z),
    transportIdty P rfl u = u ∧
      transportIdty P (h.trans k) u = transportIdty P k (transportIdty P h u) ∧
        transportIdty P h u = h ▸ u

/-- Replace `sorry` by your proof. -/
theorem idtyLeanTransport : IdtyLeanTransport := by
  sorry

/-- **Exercise (the loops of Bool).** In Lean, use `Equiv.ext` and the theorem `bool_equivs` to
prove `e.trans e = Equiv.refl Bool` for each `e : Bool ≃ Bool`. What does this say about the two
loops of the figure of `Bool ≃ Bool`?

In Lean: `bool_equivs` is `boolEquivsIdty`, and the question on the figure is left out. -/
@[book "exr:idty-lean-bool"]
def IdtyLeanBool : Prop :=
  ∀ e : Bool ≃ Bool, e.trans e = Equiv.refl Bool

/-- Replace `sorry` by your proof. -/
theorem idtyLeanBool : IdtyLeanBool := by
  sorry

end Math3.Exercises.F7
