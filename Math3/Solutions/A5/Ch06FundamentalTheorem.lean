/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A5.Ch06FundamentalTheorem

/-!
# A5 Galois Theory, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of A5 Galois Theory, stated in
`Math3.Exercises.A5.Ch06FundamentalTheorem`. The proof here is complete.
-/

universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

/-- Solution of the exercise `exr:ftgt-lean-card-aut`.
For a finite Galois extension the number of automorphisms is the degree, by
`IsGalois.card_aut_eq_finrank`. -/
@[book "exr:ftgt-lean-card-aut"]
theorem ftgtLeanCardAut : FtgtLeanCardAut.{u} := by
  delta FtgtLeanCardAut
  intro K L _ _ _ _ _ h
  rw [IsGalois.card_aut_eq_finrank, h]

end Math3.Solutions.A5
