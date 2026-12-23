/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Math3.Exercises.N13.Ch10Oscillatory

/-!
# N13 Harmonic Analysis, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of N13 Harmonic Analysis, stated in
`Math3.Exercises.N13.Ch10Oscillatory`. The proof here is complete.
-/

namespace Math3.Solutions.N13

open Math3.Exercises.N13

/-- Solution of the exercise `exr:hos-lean`.
All points of the disc lie in the square `|x|, |y| ≤ 10`. So the set is a finite set that Lean can
count; the kernel does the count. -/
@[book "exr:hos-lean"]
theorem hosLean : HosLean := by
  delta HosLean
  have h : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 ≤ 100} =
      ↑((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter
        (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ 100)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro hxy
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hxy⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · exact fun hxy => hxy.2
  rw [h, Set.ncard_coe_finset]
  decide +kernel

end Math3.Solutions.N13
