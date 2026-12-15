/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F1.Ch05Functions

/-!
# F1 Proofs, Chapter 5: solutions

The solutions of the Lean exercises of Chapter 5 of F1 Proofs. Each proof here is complete.
-/

namespace Math3.Solutions.F1

/-- Solution of the exercise `exr:fun-lean-surjective-comp`. For `c`, the surjection `g` gives
`b` with `g b = c`, and `f` gives `a` with `f a = b`. Then `(g ∘ f) a = g (f a) = g b = c`. -/
@[book "exr:fun-lean-surjective-comp"]
theorem funLeanSurjectiveComp : Math3.Exercises.F1.FunLeanSurjectiveComp := by
  intro α β γ f g hf hg c
  obtain ⟨b, hb⟩ := hg c
  obtain ⟨a, ha⟩ := hf b
  exact ⟨a, by rw [Function.comp_apply, ha, hb]⟩

/-- Solution of the exercise `exr:fun-lean-left-inverse`. If `f a = f b`, then
`a = g (f a) = g (f b) = b`. Mathlib's one line proof is `h.injective`. -/
@[book "exr:fun-lean-left-inverse"]
theorem funLeanLeftInverse : Math3.Exercises.F1.FunLeanLeftInverse := by
  intro α β f g h a b hab
  rw [← h a, ← h b, hab]

end Math3.Solutions.F1
