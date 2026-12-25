/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A7.Ch13GroebnerBases

/-!
# A7 Commutative Algebra, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of A7 Commutative Algebra, stated in
`Math3.Exercises.A7.Ch13GroebnerBases`. The proof here is complete.
-/

namespace Math3.Solutions.A7

open Math3.Exercises.A7

/-- Solution of the exercise `exr:grob-lean`.
The library theorem asks that the leading coefficients are units, which holds in a field. It gives
the quotients as a function with finite support, and `Finsupp.linearCombination` is the sum of the
products. -/
@[book "exr:grob-lean"]
theorem grobLean : GrobLean := by
  delta GrobLean
  intro F σ _ m s b hb f
  have hu : ∀ i, IsUnit (m.leadingCoeff (b i)) := fun i =>
    (m.leadingCoeff_ne_zero_iff.mpr (hb i)).isUnit
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hu f
  refine ⟨q, r, ?_, hq, hr⟩
  rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

end Math3.Solutions.A7
