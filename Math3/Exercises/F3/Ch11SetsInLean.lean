/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.ZFC.Ordinal
import Math3.Core

/-!
# F3 Set Theory, Chapter 11: exercises

The Lean form of the exercises of Chapter 11 of F3 Set Theory. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.F3.Ch11SetsInLean`. As in the book, the statements use
`open Cardinal Ordinal`.
-/

namespace Math3.Exercises.F3

open Cardinal Ordinal

/-- **Exercise (read Lean).** State each Lean statement in words, and name the theorem of this
volume that it is: `A ∩ B ⊆ A`, `#(Set ℕ) = 2 ^ ℵ₀`, and `c < 2 ^ c` for each cardinal `c`. -/
@[book "exr:stl-read"]
def StlRead : Prop :=
  (∀ (α : Type) (A B : Set α), A ∩ B ⊆ A) ∧ #(Set ℕ) = 2 ^ ℵ₀ ∧ ∀ c : Cardinal.{0}, c < 2 ^ c

/-- Replace `sorry` by your proof. -/
theorem stlRead : StlRead := by
  sorry

/-- **Exercise (Mathlib names).** Find the Mathlib name of each result: Cantor's theorem, the
Schröder-Bernstein theorem, `κ · κ = κ` for an infinite cardinal `κ`, and the fact that
`Ordinal.{0}` is not small. -/
@[book "exr:stl-names"]
def StlNames : Prop :=
  (∀ c : Cardinal.{0}, c < 2 ^ c) ∧
    (∀ (α β : Type) (f : α → β) (g : β → α), Function.Injective f → Function.Injective g →
      ∃ h : α → β, Function.Bijective h) ∧
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ * κ = κ) ∧ ¬Small.{0} Ordinal.{0}

/-- Replace `sorry` by your proof. -/
theorem stlNames : StlNames := by
  sorry

/-- The set of the even numbers. -/
def evens' : Set ℕ := {n | n % 2 = 0}

/-- **Exercise (set operations).** Define the set `threes` of the multiples of `3` in `ℕ`, with
set-builder notation. Then prove that `6 ∈ evens' ∩ threes`, `4 ∉ evens' ∩ threes` and
`3 ∈ evens' ∪ threes`.

In Lean: the statement holds for the set `threes = {n | n % 3 = 0}`. -/
@[book "exr:stl-set-ops"]
def StlSetOps : Prop :=
  ∀ threes : Set ℕ, threes = {n | n % 3 = 0} →
    6 ∈ evens' ∩ threes ∧ 4 ∉ evens' ∩ threes ∧ 3 ∈ evens' ∪ threes

/-- Replace `sorry` by your proof. -/
theorem stlSetOps : StlSetOps := by
  sorry

/-- **Exercise (the cardinal of `Bool`).** Prove that `Bool` has the cardinal `2`, and that
`Fin 2` and `Bool` have the same cardinal. -/
@[book "exr:stl-card-bool"]
def StlCardBool : Prop :=
  #Bool = 2 ∧ #(Fin 2) = #Bool

/-- Replace `sorry` by your proof. -/
theorem stlCardBool : StlCardBool := by
  sorry

/-- **Exercise (extensionality for sets).** Prove the distributive law
`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)` and De Morgan's law `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ` with `ext` and
`simp`. -/
@[book "exr:stl-set-ext"]
def StlSetExt : Prop :=
  ∀ (α : Type) (A B C : Set α), A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) ∧ (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ

/-- Replace `sorry` by your proof. -/
theorem stlSetExt : StlSetExt := by
  sorry

/-- **Exercise (the difference of sets).** Prove that `A \ B ⊆ A` and `(A \ B) ∩ B = ∅`. -/
@[book "exr:stl-set-diff"]
def StlSetDiff : Prop :=
  ∀ (α : Type) (A B : Set α), A \ B ⊆ A ∧ (A \ B) ∩ B = ∅

/-- Replace `sorry` by your proof. -/
theorem stlSetDiff : StlSetDiff := by
  sorry

/-- **Exercise (the cardinal of `Fin n`).** Prove that `Fin n` has `n` members, as a cardinal,
and compute the cardinal of `Fin 3 × Fin 4`. -/
@[book "exr:stl-card-fin"]
def StlCardFin : Prop :=
  (∀ n : ℕ, #(Fin n) = n) ∧ #(Fin 3 × Fin 4) = 12

/-- Replace `sorry` by your proof. -/
theorem stlCardFin : StlCardFin := by
  sorry

/-- **Exercise (aleph zero).** Prove that `ℵ₀ + ℵ₀ = ℵ₀` and `ℵ₀ · ℵ₀ = ℵ₀` with Mathlib. Give
two proofs of the second: one with a lemma about `ℵ₀`, and one with part 1 of the milestone. -/
@[book "exr:stl-aleph0"]
def StlAleph0 : Prop :=
  (ℵ₀ + ℵ₀ : Cardinal.{0}) = ℵ₀ ∧ (ℵ₀ * ℵ₀ : Cardinal.{0}) = ℵ₀

/-- Replace `sorry` by your proof. -/
theorem stlAleph0 : StlAleph0 := by
  sorry

/-- **Exercise (the power set of `ℕ`).** Prove that `#𝒫(ℕ) = 2^ℵ₀`, and that `ℕ` is smaller than
its power set. -/
@[book "exr:stl-card-set-nat"]
def StlCardSetNat : Prop :=
  #(Set ℕ) = 2 ^ ℵ₀ ∧ #ℕ < #(Set ℕ)

/-- Replace `sorry` by your proof. -/
theorem stlCardSetNat : StlCardSetNat := by
  sorry

/-- **Exercise (the continuum is not `ℵ_{ω+ω}`).** Prove that `2^ℵ₀ ≠ ℵ_{ω+ω}`. First compute the
cofinality of `ℵ_{ω+ω}`, then follow the proof of `continuum_ne_aleph_omega`. -/
@[book "exr:stl-continuum-omega-omega"]
def StlContinuumOmegaOmega : Prop :=
  (ℵ_ (ω + ω) : Cardinal.{0}).ord.cof = ℵ₀ ∧ (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ_ (ω + ω)

/-- Replace `sorry` by your proof. -/
theorem stlContinuumOmegaOmega : StlContinuumOmegaOmega := by
  sorry

/-- **Exercise (`ZFSet.omega` is transitive).** Prove that `ZFSet.omega` is transitive. First
prove, by induction on `n`, that each member of the set of `PSet.ofNat n` is in `ZFSet.omega`. -/
@[book "exr:stl-omega-transitive"]
def StlOmegaTransitive : Prop :=
  (∀ (n : ℕ) (z : ZFSet.{0}), z ∈ ZFSet.mk (PSet.ofNat n) → z ∈ ZFSet.omega) ∧
    ZFSet.omega.{0}.IsTransitive

/-- Replace `sorry` by your proof. -/
theorem stlOmegaTransitive : StlOmegaTransitive := by
  sorry

/-- **Exercise (`Ordinal` is not small).** Prove that `Ordinal.{0}` is not small, and then that no
type of `Type 0` is equivalent to it. -/
@[book "exr:stl-not-small"]
def StlNotSmall : Prop :=
  ¬Small.{0} Ordinal.{0} ∧ ¬∃ α : Type, Nonempty (Ordinal.{0} ≃ α)

/-- Replace `sorry` by your proof. -/
theorem stlNotSmall : StlNotSmall := by
  sorry

/-- **Exercise (equal pre-sets).** The pre-set `PSet.mk Bool (fun _ => ∅)` has two children. Prove
that it gives the `ZFSet` `{∅}`, with extensionality. -/
@[book "exr:stl-pset-equal"]
def StlPsetEqual : Prop :=
  ZFSet.mk (PSet.mk Bool (fun _ => ∅)) = {∅}

/-- Replace `sorry` by your proof. -/
theorem stlPsetEqual : StlPsetEqual := by
  sorry

/-- **Exercise (the axioms of Lean).** Run `#print axioms` on the theorem `2^ℵ₀ ≠ ℵ₀`, and on two
theorems of your choice from the Lean sections of this volume. Which of them use
`Classical.choice`?

In Lean: the exercise asks for the proof of the theorem; the rest is to read the output of
`#print axioms`. -/
@[book "exr:stl-axioms"]
def StlAxioms : Prop :=
  (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ₀

/-- Replace `sorry` by your proof. -/
theorem stlAxioms : StlAxioms := by
  sorry

/-- The continuum hypothesis for `Cardinal.{0}`. -/
def CH : Prop := (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1

/-- **Exercise (the continuum hypothesis in Lean).** The continuum hypothesis for `Cardinal.{0}` is
a statement of Lean. Write it as a definition, and check that it says `2^ℵ₀ = ℵ_1`. -/
@[book "exr:stl-ch-formal"]
def StlChFormal : Prop :=
  CH ↔ (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1

/-- Replace `sorry` by your proof. -/
theorem stlChFormal : StlChFormal := by
  sorry

end Math3.Exercises.F3
