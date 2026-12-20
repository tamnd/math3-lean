/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 8: exercises

The Lean form of the exercises of Chapter 8 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch08Geodesics`.
-/

namespace Math3.Exercises.G3

open InnerProductSpace

/-- **Exercise (constant length in Lean).** The proof that a parallel field has constant length uses
`⟨w, w⟩' = 2⟨w', w⟩`, and the proof that parallel transport keeps inner products uses the same rule
for two fields. Complete the two proofs for curves in `ℝ^3` whose derivatives are known. The lemmas
`HasDerivAt.inner`, `is_const_of_deriv_eq_zero`, `real_inner_self_eq_norm_sq` and `sq_eq_sq₀` help.
-/
@[book "exr:geo-lean"]
def GeoLean : Prop :=
  (∀ v a : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt v (a t) t) →
      (∀ t, inner ℝ (v t) (a t) = 0) → ∀ s t : ℝ, ‖v s‖ = ‖v t‖) ∧
    ∀ v w a b : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt v (a t) t) →
      (∀ t, HasDerivAt w (b t) t) → (∀ t, inner ℝ (a t) (w t) + inner ℝ (v t) (b t) = 0) →
      ∀ s t : ℝ, inner ℝ (v s) (w s) = inner ℝ (v t) (w t)

/-- Replace `sorry` by your proof. -/
theorem geoLean : GeoLean := by
  sorry

end Math3.Exercises.G3
