/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 1: exercises

The Lean form of the Lean exercise of Chapter 1 of G5 Algebraic Topology. Each exercise is a
`def` of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you
to fill in. The solution is in `Math3.Solutions.G5.Ch01Homotopy`.
-/

namespace Math3.Exercises.G5

/-- **Exercise (euclidean space is contractible in Lean).** Prove in Lean that $\mathbb{R}^n$ is
contractible. In Mathlib, `EuclideanSpace ℝ (Fin n)` is $\mathbb{R}^n$, and `ContractibleSpace X`
says that $X$ has the homotopy type of a point. -/
@[book "exr:htpy-lean-contractible"]
def HtpyLeanContractible : Prop :=
  ∀ n : ℕ, ContractibleSpace (EuclideanSpace ℝ (Fin n))

/-- Replace `sorry` by your proof. -/
theorem htpyLeanContractible : HtpyLeanContractible := by
  sorry

end Math3.Exercises.G5
