/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch03Duality

/-!
# A2 Advanced Linear Algebra, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch03Duality`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Math3.Exercises.A2

/-- Solution of the exercise `exr:dual-lean`: the lemma `b.dualBasis_apply_self`, the
formula of the dual map, which holds by `rfl`, and the dimension formula of Mathlib for an
annihilator. -/
@[book "exr:dual-lean"]
theorem dualLean (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : DualLean K V W :=
  ⟨fun _ _ _ b i j => b.dualBasis_apply_self i j, fun _ _ _ => rfl,
    fun h U => by
      have : Module.Finite K V := h
      exact Subspace.finrank_add_finrank_dualAnnihilator_eq U⟩

end Math3.Solutions.A2
