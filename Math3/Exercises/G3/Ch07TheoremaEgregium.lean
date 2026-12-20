/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Math3.Core

/-!
# G3 Curves and Surfaces, Chapter 7: exercises

The Lean form of the exercises of Chapter 7 of G3 Curves and Surfaces. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solutions are in `Math3.Solutions.G3.Ch07TheoremaEgregium`.
-/

namespace Math3.Exercises.G3

open Matrix

/-- **Exercise (two identities in Lean).** The proof of the Gauss equation uses two identities of
the Weingarten coefficients, and the proof of `K` in orthogonal coordinates expands two determinants
with `F = 0`. Prove them. Write `D = EG - F^2` and use the coefficients `a_ij` of the equations of
Weingarten. The tactics `field_simp` and `ring` and the lemma `Matrix.det_fin_three` help. -/
@[book "exr:egr-lean"]
def EgrLean : Prop :=
  (∀ E F G e f g : ℝ, E * G - F ^ 2 ≠ 0 →
      e * ((f * F - g * E) / (E * G - F ^ 2)) - f * ((e * F - f * E) / (E * G - F ^ 2))
          = -E * ((e * g - f ^ 2) / (E * G - F ^ 2)) ∧
        e * ((g * F - f * G) / (E * G - F ^ 2)) - f * ((f * F - e * G) / (E * G - F ^ 2))
          = F * ((e * g - f ^ 2) / (E * G - F ^ 2))) ∧
    ∀ E G Eu Ev Gu Gv Evv Guu : ℝ,
      det !![-Evv / 2 - Guu / 2, Eu / 2, -Ev / 2; -Gu / 2, E, 0; Gv / 2, 0, G]
          - det !![0, Ev / 2, Gu / 2; Ev / 2, E, 0; Gu / 2, 0, G]
        = -(Evv + Guu) * E * G / 2 + (Eu * Gu * G + Ev * Gv * E + Ev ^ 2 * G + Gu ^ 2 * E) / 4

/-- Replace `sorry` by your proof. -/
theorem egrLean : EgrLean := by
  sorry

end Math3.Exercises.G3
