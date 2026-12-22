/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch11Identity

/-!
# F7 Type Theory, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch11Identity`. The proofs here are complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:idty-not-lean-general`. The path `ua e : α = α` is a proof of a
proposition, so it is equal to `rfl`, and transport along it is the identity: `cast (ua e) a = a`
for each `a` (`cast_eq`). So `Equiv.cast (ua e)` is `Equiv.refl α` by `Equiv.ext`. The hypothesis on
`ua` says that `Equiv.cast (ua e)` is `e`, so `e = Equiv.refl α`, which contradicts `e ≠ Equiv.refl
α`. For `α = Bool` and `e = notEquivIdty` this is `notUnivalenceBoolIdty`. -/
@[book "exr:idty-not-lean-general"]
theorem idtyNotLeanGeneral : IdtyNotLeanGeneral :=
  by
    delta IdtyNotLeanGeneral
    intro α e he ua h
    exact he ((h e).symm.trans (Equiv.ext fun a => cast_eq (ua e) a))

/-- Solution of the exercise `exr:idty-lean-transport`. The first law is the computation rule of
`Eq.rec`, so `rfl` proves it. For the second, induction on `h` and then on `k` reduces both sides to
`u`, and `rfl` proves the base case. The term `h ▸ u` elaborates to the same application of `Eq.rec`
with the motive `fun x _ => P x`, so the third equation holds by `rfl`. -/
@[book "exr:idty-lean-transport"]
theorem idtyLeanTransport : IdtyLeanTransport :=
  by
    delta IdtyLeanTransport
    intro α P x y z u h k
    refine ⟨rfl, ?_, rfl⟩
    cases h
    cases k
    rfl

/-- Solution of the exercise `exr:idty-lean-bool`. By `boolEquivsIdty`, `e` is `Equiv.refl Bool` or
`notEquivIdty`. In both cases `e (e b) = b` for `b = true` and `b = false`, by computation, and
`Equiv.ext` gives `e.trans e = Equiv.refl Bool`. So each of the two loops, composed with itself, is
the trivial loop: the group of the loops is the group with two elements. -/
@[book "exr:idty-lean-bool"]
theorem idtyLeanBool : IdtyLeanBool :=
  by
    delta IdtyLeanBool
    intro e
    rcases boolEquivsIdty.1 e with rfl | rfl <;> exact Equiv.ext fun b => by cases b <;> rfl

end Math3.Solutions.F7
