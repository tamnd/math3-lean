/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Flat.Stability
import Math3.Core

/-!
# G13 Schemes, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch11Flat`.
-/

open TensorProduct

namespace Math3.Exercises.G13

/-- **Exercise (flat in two steps).** Prove in Lean that a flat module stays flat after a base
change, and use it for two steps $A \to B \to C$. -/
@[book "exr:flm-lean"]
def FlmLean : Prop :=
  ∀ (A B C M : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
    [AddCommGroup M] [Module A M] [Module.Flat A M], Module.Flat C (C ⊗[B] (B ⊗[A] M))

/-- Replace `sorry` by your proof. -/
theorem flmLean : FlmLean := by
  sorry

end Math3.Exercises.G13
