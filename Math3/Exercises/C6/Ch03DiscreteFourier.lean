/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.ZMod
import Math3.Core

/-!
# C6 Signal Processing, Chapter 3: exercises

The Lean form of the Lean exercise of Chapter 3 of C6 Signal Processing. Each exercise is a `def`
of type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to
fill in. The solution is in `Math3.Solutions.C6.Ch03DiscreteFourier`.
-/

namespace Math3.Exercises.C6

/-- **Exercise (the transform of the transform in Lean).** In Mathlib the transform of
`x : ZMod N → ℂ` is `ZMod.dft x`, the sum of the book without a factor. Prove in Lean that the
transform of the transform is `N x (-n)`, by the lemma `ZMod.dft_dft`. Deduce that four
transforms in a row give `N^2 x`. What are the possible eigenvalues of the matrix of the
transform? -/
@[book "exr:fftp-lean"]
def FftpLean : Prop :=
  ∀ (N : ℕ) [NeZero N] (x : ZMod N → ℂ),
    ZMod.dft (ZMod.dft x) = (fun n => (N : ℂ) • x (-n)) ∧
      ZMod.dft (ZMod.dft (ZMod.dft (ZMod.dft x))) = fun n => (N : ℂ) ^ 2 • x n

/-- Replace `sorry` by your proof. -/
theorem fftpLean : FftpLean := by
  sorry

end Math3.Exercises.C6
