/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Laurent
import Math3.Core

/-!
# G13 Schemes, Chapter 12: exercises

The Lean form of the Lean exercise of Chapter 12 of G13 Schemes. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.G13.Ch12FunctorOfPoints`.
-/

open LaurentPolynomial

namespace Math3.Exercises.G13

/-- **Exercise (the Laurent polynomials represent the units).** Prove in Lean that each unit $u$
of a ring $A$ is the image of $T$ under exactly one homomorphism
$\mathbb{Z}[T, T^{-1}] \to A$. -/
@[book "exr:fop-lean"]
def FopLean : Prop :=
  ∀ (A : Type) [CommRing A] (u : Aˣ), ∃! f : ℤ[T;T⁻¹] →+* A, f (T 1) = u

/-- Replace `sorry` by your proof. -/
theorem fopLean : FopLean := by
  sorry

end Math3.Exercises.G13
