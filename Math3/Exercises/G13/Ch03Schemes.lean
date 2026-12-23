/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import Math3.Core

/-!
# G13 Schemes, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch03Schemes`.
-/

universe u

open AlgebraicGeometry

namespace Math3.Exercises.G13

/-- **Exercise (an affine open set that is everything).** Let $U$ be an affine open set of a
scheme $X$ with $U = X$ as sets. Show in Lean that $X$ is an affine scheme. -/
@[book "exr:schm-lean"]
def SchmLean : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens), IsAffineOpen U → U = ⊤ → IsAffine X

/-- Replace `sorry` by your proof. -/
theorem schmLean : SchmLean.{u} := by
  sorry

end Math3.Exercises.G13
