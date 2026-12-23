/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch12FunctorOfPoints

/-!
# G13 Schemes, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch12FunctorOfPoints`. The proof here is complete.
-/

open LaurentPolynomial

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:fop-lean`.
The homomorphism `LaurentPolynomial.eval₂` gives the existence. The ring
$\mathbb{Z}[T, T^{-1}]$ is the localization of $\mathbb{Z}[T]$ at the powers of $T$, so
`IsLocalization.ringHom_ext` gives the uniqueness. -/
@[book "exr:fop-lean"]
theorem fopLean : FopLean := by
  delta FopLean
  intro A _ u
  refine ⟨eval₂ (Int.castRingHom A) u, by simp, fun g hg => ?_⟩
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ)) ?_
  refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
  simp [hg]

end Math3.Solutions.G13
