/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Math3.Core

/-!
# N5 Complex Analysis, Chapter 13: exercises

The Lean form of the Lean exercise of Chapter 13 of N5 Complex Analysis. The exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.N5.Ch13Elliptic`.
-/

namespace Math3.Exercises.N5

/-- **Exercise (`℘` in Lean).** In Mathlib a lattice is given by a `PeriodPair` `L`, and
`L.weierstrassP` and `L.derivWeierstrassP` are `℘` and `℘'`. Prove that `℘` is even, and that
`℘'(ω₁/2) = 0`. Use `PeriodPair.weierstrassP_neg`, `PeriodPair.derivWeierstrassP_neg` and
`PeriodPair.derivWeierstrassP_add_coe`. -/
@[book "exr:ell-lean"]
def EllLean : Prop :=
  ∀ L : PeriodPair, (∀ z, L.weierstrassP (-z) = L.weierstrassP z) ∧
    L.derivWeierstrassP (L.ω₁ / 2) = 0

/-- Replace `sorry` by your proof. -/
theorem ellLean : EllLean := by
  sorry

end Math3.Exercises.N5
