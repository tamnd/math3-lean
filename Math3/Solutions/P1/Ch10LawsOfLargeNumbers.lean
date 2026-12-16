/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.P1.Ch10LawsOfLargeNumbers

/-!
# P1 Probability, Chapter 10: solutions

The solutions of the Lean exercises of Chapter 10 of P1 Probability. Each proof here is complete.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace Math3.Solutions.P1

/-- Solution of the exercise `exr:lln-lean-strong-law`. The theorem
`ProbabilityTheory.strong_law_ae_real` takes the three conditions in the order of the
statement. -/
@[book "exr:lln-lean-strong-law"]
theorem llnLeanStrongLaw : Math3.Exercises.P1.LlnLeanStrongLaw.{u} :=
  fun _ _ _ _ X hint hindep hident => strong_law_ae_real X hint hindep hident

end Math3.Solutions.P1
