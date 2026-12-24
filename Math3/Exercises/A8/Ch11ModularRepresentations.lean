/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch11ModularRepresentations`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (the Frobenius map in Lean).** Mathlib proves $(x + y)^p = x^p + y^p$ in
characteristic $p$ as `add_pow_char`, and $p = 0$ in $\mathbb{Z}/p$ as `ZMod.natCast_self`.
Prove the three claims below. -/
@[book "exr:modr-frobenius-lean"]
def ModrFrobeniusLean : Prop :=
  (∀ (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
    (x + y) ^ p = x ^ p + y ^ p) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x y : ZMod p), (x + y) ^ p = x ^ p + y ^ p) ∧
      ∀ p : ℕ, (p : ZMod p) = 0

/-- Replace `sorry` by your proof. -/
theorem modrFrobeniusLean : ModrFrobeniusLean.{u} := by
  sorry

end Math3.Exercises.A8
