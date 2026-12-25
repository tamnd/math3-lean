/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Math3.Core

/-!
# N7 Functional Analysis, Chapter 10: exercises

The Lean form of the Lean exercise of Chapter 10 of N7 Functional Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it is a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N7.Ch10CompactSpectralTheorem`.
-/

namespace Math3.Exercises.N7

/-- **Exercise (the eigenspaces of a compact symmetric operator in Lean).** In Lean with Mathlib,
let `T : E →L[ℂ] E` be compact on a complex Hilbert space `E`, with `(T : E →ₗ[ℂ] E).IsSymmetric`.
Show that the closure of the sum of the eigenspaces of `T` is the whole space. Use
`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot` and
`Submodule.topologicalClosure_eq_top_iff`. Then show that `T = 0` if each eigenvalue of `T` is `0`,
with `ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero`. Which part of `thm:cst-spectral`
do these state? -/
@[book "exr:cst-lean"]
def CstLean : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E),
    IsCompactOperator T → (T : E →ₗ[ℂ] E).IsSymmetric →
      (⨆ μ, Module.End.eigenspace (T : Module.End ℂ E) μ).topologicalClosure = ⊤ ∧
      ((∀ μ, Module.End.HasEigenvalue (T : Module.End ℂ E) μ → μ = 0) → T = 0)

/-- Replace `sorry` by your proof. -/
theorem cstLean : CstLean := by
  sorry

end Math3.Exercises.N7
