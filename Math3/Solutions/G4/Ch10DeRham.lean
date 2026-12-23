/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G4.Ch10DeRham

/-!
# G4 Manifolds, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of G4 Manifolds, stated in
`Math3.Exercises.G4.Ch10DeRham`. The proof here is complete.
-/

namespace Math3.Solutions.G4

open Math3.Exercises.G4

/-- Solution of the exercise `exr:drc-lean`.
Mathlib's `IsOpen.is_const_of_deriv_eq_zero` applies directly. -/
@[book "exr:drc-lean"]
theorem drcLean : DrcLean := by
  delta DrcLean
  intro f s hs hc hf h0 x y hx hy
  exact hs.is_const_of_deriv_eq_zero hc hf (fun z hz ↦ h0 z hz) hx hy

end Math3.Solutions.G4
