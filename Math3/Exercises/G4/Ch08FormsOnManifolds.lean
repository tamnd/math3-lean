/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Math3.Core

/-!
# G4 Manifolds, Chapter 8: exercises

The Lean form of the Lean exercise of Chapter 8 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch08FormsOnManifolds`.
-/

namespace Math3.Exercises.G4

/-- **Exercise (`d ∘ d = 0` in Lean).** In Mathlib, a `k`-form on a normed space `E` is a map
`E → E [⋀^Fin k]→L[ℝ] ℝ`, and `extDeriv` is its exterior derivative. Prove in Lean that
`d (d ω) = 0` for a form `ω` of class `C²`. -/
@[book "exr:dfm-lean"]
def DfmLean : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (ω : E → E [⋀^Fin k]→L[ℝ] ℝ), ContDiff ℝ 2 ω → extDeriv (extDeriv ω) = 0

/-- Replace `sorry` by your proof. -/
theorem dfmLean : DfmLean := by
  sorry

end Math3.Exercises.G4
