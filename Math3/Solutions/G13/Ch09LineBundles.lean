/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch09LineBundles

/-!
# G13 Schemes, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch09LineBundles`. The proof here is complete.
-/

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:lbd-lean`.
This is the lemma `IsDiscreteValuationRing.addVal_mul`. On paper $a = u\varpi^m$ and
$b = v\varpi^n$ give $ab = uv\varpi^{m + n}$. -/
@[book "exr:lbd-lean"]
theorem lbdLean : LbdLean := by
  delta LbdLean
  intro R _ _ _ a b
  exact IsDiscreteValuationRing.addVal_mul

end Math3.Solutions.G13
