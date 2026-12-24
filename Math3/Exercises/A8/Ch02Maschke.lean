/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Maschke
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 2: exercises

The Lean form of the Lean exercise of Chapter 2 of A8 Representations of Finite Groups. Each
exercise is a `def` of type `Prop` that carries the label of the book, and next to it a stub with
`sorry` for you to fill in. The solution is in `Math3.Solutions.A8.Ch02Maschke`.
-/

universe u

namespace Math3.Exercises.A8

/-- **Exercise (Maschke's theorem in Lean).** Mathlib states Maschke's theorem for a module `V`
over the group algebra `MonoidAlgebra k G`. The hypothesis `NeZero (Nat.card G : k)` says that
$|G| \neq 0$ in $k$. Prove the statement with `MonoidAlgebra.Submodule.exists_isCompl`. -/
@[book "exr:msk-lean"]
def MskLean : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [AddCommGroup V] [Module (MonoidAlgebra k G) V] (p : Submodule (MonoidAlgebra k G) V),
      ∃ q : Submodule (MonoidAlgebra k G) V, IsCompl p q

/-- Replace `sorry` by your proof. -/
theorem mskLean : MskLean.{u} := by
  sorry

end Math3.Exercises.A8
