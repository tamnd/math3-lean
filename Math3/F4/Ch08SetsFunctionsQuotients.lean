/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Logic.Equiv.Defs
import Math3.Core

/-!
# F4 Chapter 8: sets, functions and quotients

This module states and proves the results of Chapter 8 of the volume F4.

* The laws of images and preimages.
* A bijection gives an equivalence.
* The pigeonhole principle for finsets.
* The universal property of the quotient.
* Function extensionality from `Quot.sound`, with no use of `funext`.

The definitions of the chapter name structures and constants of Mathlib and of Lean core: `Set`,
`Equiv`, `Finset`, `Setoid`, `Quotient`, `Quotient.lift`, `funext` and `propext`. They are
declarations of the library, so they have no tie here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F4

/-- **Theorem (Laws of images and preimages).** Let `f : α → β`, let `s s₁ s₂ : Set α`, and let
`t t₁ t₂ : Set β`. Then: (1) `f '' (f ⁻¹' t) ⊆ t` and `s ⊆ f ⁻¹' (f '' s)`; (2)
`f ⁻¹' (t₁ ∪ t₂) = f ⁻¹' t₁ ∪ f ⁻¹' t₂` and `f ⁻¹' (t₁ ∩ t₂) = f ⁻¹' t₁ ∩ f ⁻¹' t₂`; (3)
`f ⁻¹' tᶜ = (f ⁻¹' t)ᶜ`; (4) `f '' (s₁ ∪ s₂) = f '' s₁ ∪ f '' s₂`; (5)
`f '' (s₁ ∩ s₂) ⊆ f '' s₁ ∩ f '' s₂`. -/
@[book "thm:sfq-image-preimage"]
theorem image_preimage_laws {α β : Type*} (f : α → β) (s s₁ s₂ : Set α) (t t₁ t₂ : Set β) :
    (f '' (f ⁻¹' t) ⊆ t ∧ s ⊆ f ⁻¹' (f '' s)) ∧
      (f ⁻¹' (t₁ ∪ t₂) = f ⁻¹' t₁ ∪ f ⁻¹' t₂ ∧ f ⁻¹' (t₁ ∩ t₂) = f ⁻¹' t₁ ∩ f ⁻¹' t₂) ∧
      f ⁻¹' tᶜ = (f ⁻¹' t)ᶜ ∧ f '' (s₁ ∪ s₂) = f '' s₁ ∪ f '' s₂ ∧
      f '' (s₁ ∩ s₂) ⊆ f '' s₁ ∩ f '' s₂ := by
  refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hx
  · intro x hx
    exact ⟨x, hx, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
  · rintro y ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩

/-- **Theorem (A bijection gives an equivalence).** Let `f : α → β` be bijective. Then there is
an `e : α ≃ β` with `e a = f a` for all `a`. The inverse sends `b` to the point that `f` sends to
`b`, which exists by surjectivity and is unique by injectivity. -/
@[book "thm:sfq-bijective-equiv"]
theorem exists_equiv_of_bijective {α β : Type*} (f : α → β) (hf : Function.Bijective f) :
    ∃ e : α ≃ β, ∀ a, e a = f a := by
  choose g hg using hf.2
  refine ⟨⟨f, g, fun a => hf.1 (hg (f a)), hg⟩, fun _ => rfl⟩

/-- **Proposition (Pigeonhole for finsets).** Let `s : Finset α` and `t : Finset β` with
`t.card < s.card`, and let `f : α → β` send each element of `s` into `t`. Then there are `x ≠ y`
in `s` with `f x = f y`. -/
@[book "prop:sfq-pigeonhole"]
theorem pigeonhole {α β : Type*} {s : Finset α} {t : Finset β} (hc : t.card < s.card)
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y :=
  Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf

/-- **Theorem (The universal property of the quotient).** Let `f : α → β` be constant on the
classes of `s`. Then there is exactly one `g : Quotient s → β` with `g ⟦a⟧ = f a` for all
`a : α`. -/
@[book "thm:sfq-lift"]
theorem lift_unique {α β : Type*} (s : Setoid α) (f : α → β)
    (h : ∀ a b, a ≈ b → f a = f b) : ∃! g : Quotient s → β, ∀ a, g ⟦a⟧ = f a := by
  refine ⟨Quotient.lift f h, fun _ => rfl, fun g hg => ?_⟩
  funext q
  induction q using Quotient.ind with
  | _ a => exact hg a

/-- **Proposition (Function extensionality from quotients).** `Quot.sound` and the rule of
computation of `Quot.lift` prove function extensionality. The proof uses neither `funext` nor the
tactic `funext`: it maps the class of `f` and the class of `g` under the relation "agree at each
point" to `f` and `g`. -/
@[book "prop:sfq-funext-from-quot"]
theorem funext' {α : Sort*} {β : α → Sort*} {f g : (x : α) → β x} (h : ∀ x, f x = g x) :
    f = g := by
  let r : ((x : α) → β x) → ((x : α) → β x) → Prop := fun f g => ∀ x, f x = g x
  let app : Quot r → (x : α) → β x := fun q x => Quot.lift (fun k => k x) (fun _ _ hk => hk x) q
  have hq : Quot.mk r f = Quot.mk r g := Quot.sound h
  exact congrArg app hq

end Math3.F4
