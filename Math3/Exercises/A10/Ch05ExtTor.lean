/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 5: exercises

The Lean form of the Lean exercise of Chapter 5 of A10 Homological Algebra. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for
you to fill in. The solution is in `Math3.Solutions.A10.Ch05ExtTor`.
-/

namespace Math3.Exercises.A10

/-- **Exercise (the kernel of $m$ on $\mathbb{Z}/n$ in Lean).** The group
$\operatorname{Tor}_1^{\mathbb{Z}}(\mathbb{Z}/m, \mathbb{Z}/n)$ is the kernel of $m$ on
$\mathbb{Z}/n$. State and prove in Lean that this kernel has $\gcd(m, n)$ elements for
$n \geq 1$. -/
@[book "exr:exto-lean"]
def ExtoLean : Prop :=
  ∀ (m n : ℕ) [NeZero n], Nat.card {x : ZMod n // m • x = 0} = Nat.gcd m n

/-- Replace `sorry` by your proof. -/
theorem extoLean : ExtoLean := by
  sorry

end Math3.Exercises.A10
