/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Math3.Exercises.N3.Ch12BoundedVariation

/-!
# N3 Real Analysis, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of N3 Real Analysis, stated in
`Math3.Exercises.N3.Ch12BoundedVariation`. The proof here is complete.
-/

namespace Math3.Solutions.N3

open Set Math3.Exercises.N3

/-- Solution of the exercise `exr:bv-lean`. `LocallyBoundedVariationOn f s` gives bounded
variation on `s ∩ [a, b]` for `a, b ∈ s`, and here `s ∩ [a, b] = [a, b]`. The parts are
`MonotoneOn.locallyBoundedVariationOn`, `MonotoneOn.eVariationOn_eq` and
`LipschitzOnWith.locallyBoundedVariationOn`. For `b < a` the interval is empty. -/
@[book "exr:bv-lean"]
theorem bvLean : BvLean := by
  refine ⟨fun f a b hab hf => ?_, fun f a b hab hf => ?_, fun f a b L hf => ?_⟩
  · have h := hf.locallyBoundedVariationOn a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rwa [inter_self] at h
  · have h := hf.eVariationOn_eq (a := a) (b := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rwa [inter_self] at h
  · rcases le_or_gt a b with hab | hab
    · have h := hf.locallyBoundedVariationOn a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      rwa [inter_self] at h
    · rw [Icc_eq_empty hab.not_ge]
      exact BoundedVariationOn.of_subsingleton subsingleton_empty

end Math3.Solutions.N3
