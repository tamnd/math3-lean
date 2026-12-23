/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Identities
import Math3.Core

/-!
# T5 Local Fields, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of T5 Local Fields. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.T5.Ch09WittVectors`.
-/

namespace Math3.Exercises.T5

/-- **Exercise (Witt vectors of a prime field in Lean).** In Lean with Mathlib, state that
`WittVector p (ZMod p)` and `ℤ_[p]` are isomorphic rings, and prove it with `WittVector.equiv`.
Then prove that this isomorphism takes `verschiebung x` to `p` times the image of `x`. -/
@[book "exr:lwit-lean"]
def LwitLean : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ e : WittVector p (ZMod p) ≃+* ℤ_[p],
    ∀ x : WittVector p (ZMod p), e (WittVector.verschiebung x) = (p : ℤ_[p]) * e x

/-- Replace `sorry` by your proof. -/
theorem lwitLean : LwitLean := by
  sorry

end Math3.Exercises.T5
