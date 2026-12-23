/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch10GrothendieckSpectralSequence

/-!
# A10 Homological Algebra, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch10GrothendieckSpectralSequence`. The proof here is complete.
-/

universe u

open CategoryTheory Limits groupCohomology

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:grss-lean-restriction`.
The lemma `H1InfRes_exact` says that the short complex is exact. A morphism from a zero
object is $0$, and an exact short complex with first map $0$ has a mono as its second map. -/
@[book "exr:grss-lean-restriction"]
theorem grssLeanRestriction : GrssLeanRestriction.{u} := by
  delta GrssLeanRestriction
  intro k G _ _ A S _ h
  exact (H1InfRes_exact A S).mono_g (h.eq_of_src _ _)

end Math3.Solutions.A10
