/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch13Strength

/-!
# F7 Type Theory, Chapter 13: solutions

The solution of the Lean exercise of Chapter 13 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch13Strength`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:tstr-lean-zfset`. `ZFSet.{u}` is a quotient of the type
`PSet.{u}`, whose members are indexed by types in `Type u`, so `ZFSet.{u} : Type (u + 1)`; for `u =
0` it lives in `Type 1`. The theorem `Cardinal.IsInaccessible.univ` says that `Cardinal.univ.{u,
v}`, the cardinal of `Type u` taken in `Cardinal.{max (u + 1) v}`, is inaccessible; for `u = 0` and
`v = 1` this is the cardinal of the universe `Type`. By `Cardinal.mk_cardinal` it is the cardinal of
the type `Cardinal.{0}`. It is the inaccessible `κ₀` at which the universe `Type` stands in the set
model. -/
@[book "exr:tstr-lean-zfset"]
theorem tstrLeanZfset : TstrLeanZfset :=
  by
    delta TstrLeanZfset
    exact ⟨⟨_, rfl⟩, Cardinal.IsInaccessible.univ, Cardinal.mk_cardinal⟩

end Math3.Solutions.F7
