/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.N5.Ch13Elliptic

/-!
# N5 Complex Analysis, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch13Elliptic`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:ell-lean`. Evenness is `PeriodPair.weierstrassP_neg`. Since
`℘'` is odd and has the period `ω₁`, `℘'(ω₁/2) = ℘'(-ω₁/2 + ω₁) = ℘'(-ω₁/2) = -℘'(ω₁/2)`. -/
@[book "exr:ell-lean"]
theorem ellLean : EllLean := by
  intro L
  refine ⟨L.weierstrassP_neg, ?_⟩
  have h := L.derivWeierstrassP_add_coe (-(L.ω₁ / 2)) ⟨L.ω₁, L.ω₁_mem_lattice⟩
  change L.derivWeierstrassP (-(L.ω₁ / 2) + L.ω₁) = L.derivWeierstrassP (-(L.ω₁ / 2)) at h
  rw [show -(L.ω₁ / 2) + L.ω₁ = L.ω₁ / 2 by ring, L.derivWeierstrassP_neg] at h
  linear_combination h / 2

end Math3.Solutions.N5
