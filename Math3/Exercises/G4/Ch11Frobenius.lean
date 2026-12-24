/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.VectorField
import Math3.Core

/-!
# G4 Manifolds, Chapter 11: exercises

The Lean form of the Lean exercise of Chapter 11 of G4 Manifolds. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G4.Ch11Frobenius`.
-/

namespace Math3.Exercises.G4

open VectorField

/-- **Exercise (the Jacobi identity in Lean).** The Jacobi identity in the form
`[U, [V, W]] = [[U, V], W] + [V, [U, W]]` says that the bracket with `U` is a derivation of the
bracket. In Mathlib this is `VectorField.leibniz_identity_lieBracket`, for fields `E → E` on a
normed space. Prove it with that lemma for fields of class `C²` at `x`. -/
@[book "exr:frb-lean"]
def FrbLean : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U V W : E → E) (x : E),
    ContDiffAt ℝ 2 U x → ContDiffAt ℝ 2 V x → ContDiffAt ℝ 2 W x →
    lieBracket ℝ U (lieBracket ℝ V W) x =
      lieBracket ℝ (lieBracket ℝ U V) W x + lieBracket ℝ V (lieBracket ℝ U W) x

/-- Replace `sorry` by your proof. -/
theorem frbLean : FrbLean := by
  sorry

end Math3.Exercises.G4
