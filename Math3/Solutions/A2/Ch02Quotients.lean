/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch02Quotients

/-!
# A2 Advanced Linear Algebra, Chapter 2: solutions

The solutions of the Lean exercises of Chapter 2 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch02Quotients`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open Math3.Exercises.A2

/-- Solution of the exercise `exr:quo-lean-first-iso`: the isomorphism `f.quotKerEquivRange`,
its formula, which holds by `rfl`, and the dimension formula of Mathlib. -/
@[book "exr:quo-lean-first-iso"]
theorem quoLeanFirstIso (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : QuoLeanFirstIso K V W :=
  ⟨fun f => ⟨f.quotKerEquivRange⟩, fun _ _ => rfl,
    fun h U => by
      have : Module.Finite K V := h
      exact Submodule.finrank_quotient_add_finrank U⟩

end Math3.Solutions.A2
