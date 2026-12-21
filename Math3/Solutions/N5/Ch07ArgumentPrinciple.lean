/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Math3.Exercises.N5.Ch07ArgumentPrinciple

/-!
# N5 Complex Analysis, Chapter 7: solutions

The solution of the Lean exercise of Chapter 7 of N5 Complex Analysis, stated in
`Math3.Exercises.N5.Ch07ArgumentPrinciple`. The proof here is complete.
-/

namespace Math3.Solutions.N5

open Math3.Exercises.N5 Set

/-- Solution of the exercise `exr:argp-lean`. An entire function is analytic on `ℂ`, so by
`AnalyticOnNhd.is_constant_or_isOpen` on the connected set `univ` it is constant or it maps open
sets to open sets. It is not constant, and its range is the image of the open set `univ`. -/
@[book "exr:argp-lean"]
theorem argpLean : ArgpLean := by
  intro f hf hne
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  rcases ha.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · exact (hne ⟨w, fun z => hw z (mem_univ z)⟩).elim
  · rw [← image_univ]
    exact h univ subset_rfl isOpen_univ

end Math3.Solutions.N5
