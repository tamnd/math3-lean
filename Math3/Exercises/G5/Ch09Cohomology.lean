/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ZMod.Basic
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 9: exercises

The Lean form of the Lean exercise of Chapter 9 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch09Cohomology`.
-/

namespace Math3.Exercises.G5

/-- **Exercise (homomorphisms from Z/2 to Z in Lean).** Prove in Lean that each homomorphism from
$\mathbb{Z}/2$ to $\mathbb{Z}$ is $0$. In Mathlib an additive homomorphism is a term of type
`ZMod 2 →+ ℤ`. -/
@[book "exr:coh-lean-hom"]
def CohLeanHom : Prop :=
  ∀ f : ZMod 2 →+ ℤ, f = 0

/-- Replace `sorry` by your proof. -/
theorem cohLeanHom : CohLeanHom := by
  sorry

end Math3.Exercises.G5
