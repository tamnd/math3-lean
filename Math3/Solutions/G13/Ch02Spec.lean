/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch02Spec

/-!
# G13 Schemes, Chapter 2: solutions

The solution of the Lean exercise of Chapter 2 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch02Spec`. The proof here is complete.
-/

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:aff-lean`.
If `f` or `g` is in the prime `x.asIdeal`, then so is `f * g`, because it is an
ideal. If `f * g` is in it, then `f` or `g` is, because it is prime. -/
@[book "exr:aff-lean"]
theorem affLean : AffLean := by
  delta AffLean
  intro R _ f g
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf,
    PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen]
  constructor
  · intro h
    exact ⟨fun hf => h (x.asIdeal.mul_mem_right g hf),
      fun hg => h (x.asIdeal.mul_mem_left f hg)⟩
  · rintro ⟨hf, hg⟩ h
    exact (x.isPrime.mem_or_mem h).elim hf hg

end Math3.Solutions.G13
