/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch09CIC

/-!
# F7 Type Theory, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch09CIC`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:cic-lean`. `Nat.rec` takes the motive, the case for `Nat.zero`,
the case for `Nat.succ`, and the major premise. `Nat.add` recurses on its second argument, so
`Nat.add n 0` reduces to `n` by an ι-step, and `rfl` proves the first equation by conversion. In
`Nat.add 0 n` the second argument is the variable `n`, so the recursor is stuck, and `Nat.add 0 n`
and `n` are different normal forms; `rfl` fails. The proof by `Nat.rec` has the motive `fun m =>
Nat.add 0 m = m`: the case for zero is `rfl`, and the case for `m + 1` turns the hypothesis `ih`
into `Nat.succ (Nat.add 0 m) = Nat.succ m` by `congrArg Nat.succ`, which is the goal by conversion.
-/
@[book "exr:cic-lean"]
theorem cicLean : CicLean :=
  by
    delta CicLean
    exact ⟨fun _ => rfl, fun n =>
      Nat.rec (motive := fun m => Nat.add 0 m = m) rfl (fun _ ih => congrArg Nat.succ ih) n⟩

end Math3.Solutions.F7
