/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Math3.Core

/-!
# C5 Data Analysis, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of C5 Data Analysis. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.C5.Ch10RandomProjections`.
-/

namespace Math3.Exercises.C5

open ProbabilityTheory

/-- **Exercise (the normal moment generating function in Lean).** In Lean with Mathlib,
`gaussianReal μ v` is the normal law on `ℝ` with the mean `μ` and the variance `v ≥ 0`. The term
`mgf id P t` is the moment generating function of the law `P` at `t`. Prove that the moment
generating function of the normal law is `exp(μ t + v t² / 2)`, and then the case of the standard
normal law, which is part 1 of the proposition on normal and bounded variables with equality. Use
the lemma `mgf_id_gaussianReal` of Mathlib. -/
@[book "exr:jll-lean-mgf"]
def JllLeanMgf : Prop :=
  (∀ (μ : ℝ) (v : NNReal) (t : ℝ),
      mgf id (gaussianReal μ v) t = Real.exp (μ * t + v * t ^ 2 / 2)) ∧
    ∀ t : ℝ, mgf id (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2)

/-- Replace `sorry` by your proof. -/
theorem jllLeanMgf : JllLeanMgf := by
  sorry

end Math3.Exercises.C5
