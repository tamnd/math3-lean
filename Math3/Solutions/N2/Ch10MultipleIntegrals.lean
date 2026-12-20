/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch10MultipleIntegrals

/-!
# N2 Multivariable Calculus, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch10MultipleIntegrals`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open MeasureTheory Math3.Exercises.N2

/-- Solution of the exercise `exr:mult-fubini-lean`: a continuous function on a compact set is
integrable. Then `setIntegral_prod` gives the first equality. The lemma `Measure.prod_restrict`
rewrites the measure on the rectangle as the product of the measures on the two sides, which is the
form that `integral_integral_swap` needs. -/
@[book "exr:mult-fubini-lean"]
theorem multFubiniLean : MultFubiniLean := by
  intro f hf a b c d
  have hi : IntegrableOn f (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨setIntegral_prod f hi, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  exact integral_integral_swap hi

end Math3.Solutions.N2
