/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N2.Ch04TotalDerivative

/-!
# N2 Multivariable Calculus, Chapter 4: solutions

The solutions of the Lean exercises of Chapter 4 of N2 Multivariable Calculus, stated in
`Math3.Exercises.N2.Ch04TotalDerivative`. Each proof here is complete.
-/

namespace Math3.Solutions.N2

open Math3.Exercises.N2

/-- Solution of the exercise `exr:tot-product-lean`: the projections have the derivatives
`fst` and `snd` by `hasFDerivAt_fst` and `hasFDerivAt_snd`, and the product rule
`HasFDerivAt.mul` gives `p_1 snd + p_2 fst`. The value on `(h, k)` follows by `simp`. -/
@[book "exr:tot-product-lean"]
theorem totProductLean : TotProductLean := fun _ =>
  ⟨hasFDerivAt_fst.mul hasFDerivAt_snd, fun h k => by simp⟩

end Math3.Solutions.N2
