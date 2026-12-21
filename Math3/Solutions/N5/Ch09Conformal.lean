/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Schwarz
import Math3.Exercises.N5.Ch09Conformal

/-!
# N5 Complex Analysis, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch09Conformal`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5

/-- Solution of the exercise `exr:conf-lean`. The two Mathlib lemmas give the two parts. The
second one needs the image in the closed disc about `f 0`, and `f 0 = 0`. -/
@[book "exr:conf-lean"]
theorem confLean : ConfLean :=
  fun _ hd h_maps h₀ => ⟨fun _ hz => Complex.norm_le_norm_of_mapsTo_ball hd h_maps h₀ hz,
    Complex.norm_deriv_le_one_of_mapsTo_ball hd (by rwa [h₀]) one_pos⟩

end Math3.Solutions.N5
