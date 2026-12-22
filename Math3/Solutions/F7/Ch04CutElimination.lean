/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F7.Ch04CutElimination

/-!
# F7 Type Theory, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of F7 Type Theory, stated in
`Math3.Exercises.F7.Ch04CutElimination`. The proof here is complete.
-/

namespace Math3.Solutions.F7

open Math3.Exercises.F7
open Math3.F7

/-- Solution of the exercise `exr:cutel-lean-term`. The proof is a term; `itauto` proves it as well,
and in both cases `#print axioms` prints that it does not depend on any axioms. In the term, `h`
refutes `¬¬A → A`. To reach `False`, apply `h` to a function that takes `nna : ¬¬A` to a proof of
`A`. That proof applies `nna` to a refutation of `A`: given `a : A`, the constant function to `a` is
a proof of `¬¬A → A`, and `h` refutes it. The result is a proof of `False`, and `.elim` turns it
into a proof of `A`. On formula 20, `itauto` fails: the formula has no intuitionistic proof, though
it is a classical tautology. -/
@[book "exr:cutel-lean-term"]
theorem cutelLeanTerm : CutelLeanTerm :=
  by
    delta CutelLeanTerm
    exact fun A h => h (fun nna => (nna (fun a => h (fun _ => a))).elim)

end Math3.Solutions.F7
