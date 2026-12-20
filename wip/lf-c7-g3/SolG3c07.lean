/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch07TheoremaEgregium

/-!
# G3 Curves and Surfaces, Chapter 7: solutions

The solutions of the Lean exercises of Chapter 7 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch07TheoremaEgregium`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open Matrix Math3.Exercises.G3

/-- Solution of the exercise `exr:egr-lean`: the identities clear the denominator `D` with
`field_simp` and end with `ring`. The determinants expand with `det_fin_three`. -/
@[book "exr:egr-lean"]
theorem egrLean : EgrLean := by
  refine ⟨fun E F G e f g hD => ⟨?_, ?_⟩, fun E G Eu Ev Gu Gv Evv Guu => ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · simp [det_fin_three]
    ring

end Math3.Solutions.G3
