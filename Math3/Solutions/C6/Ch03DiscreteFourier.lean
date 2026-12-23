/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.C6.Ch03DiscreteFourier

/-!
# C6 Signal Processing, Chapter 3: solutions

The solution of the Lean exercise of Chapter 3 of C6 Signal Processing, stated in
`Math3.Exercises.C6.Ch03DiscreteFourier`. The proof here is complete.
-/

namespace Math3.Solutions.C6

open Math3.Exercises.C6

/-- Solution of the exercise `exr:fftp-lean`. The lemma `ZMod.dft_dft` is the first statement, and
the second uses it twice. If `λ` is an eigenvalue of the transform, then `λ^4 = N^2`, so `λ` is
one of `√N`, `-√N`, `i√N` and `-i√N`. -/
@[book "exr:fftp-lean"]
theorem fftpLean : FftpLean := by
  delta FftpLean
  intro N _ x
  refine ⟨ZMod.dft_dft x, ?_⟩
  rw [ZMod.dft_dft, ZMod.dft_dft]
  funext n
  simp [pow_two, mul_assoc]

end Math3.Solutions.C6
