/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Function.Basic
import Math3.Core

/-!
# The fixture of the golden test of bookexport

Each declaration here carries `@[book]` and shows one case of `book.json`: a definition, a
theorem, a statement without a proof, a theorem that proves that statement, a theorem with
`sorry`, a theorem that uses an axiom beyond the standard ones, and a long statement that
`bookexport` prints in lines of at most 80 columns, with `open Function`. The golden file
`tests/golden/fixture.json` holds the expected output of
`lake exe bookexport --no-git --out build/fixture.json Math3Test.Fixture`.

This module is a test. It is not part of a main library, so it may hold `sorry` and `axiom`.
-/

namespace Math3Test

/-- **Definition (double).** The double of a natural number $n$ is $2n$. -/
@[book "def:double"]
def double (n : Nat) : Nat := 2 * n

/-- **Theorem (double of a sum).** For natural numbers $m$ and $n$,
$2(m + n) = 2m + 2n$. -/
@[book "thm:double-add"]
theorem double_add (m n : Nat) : double (m + n) = double m + double n := by
  unfold double
  omega

/-- **Proposition (no largest number).** For each natural number $n$ there is a larger one. -/
@[book "prop:no-largest"]
def NoLargest : Prop :=
  ∀ n : Nat, ∃ m, n < m

/-- The proof of the statement `NoLargest`. -/
@[book "prop:no-largest"]
theorem noLargest : NoLargest :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

/-- **Lemma (an open case).** A theorem whose proof is not written yet. -/
@[book "lem:open-case"]
theorem open_case (n : Nat) : double n = n + n := by
  sorry

/-- An axiom for the test only. -/
axiom fixtureAxiom : ∀ n : Nat, double n ≠ 1

/-- **Corollary (double of three).** A theorem that uses an axiom beyond the standard ones. -/
@[book "cor:double-ne-one"]
theorem double_ne_one : double 3 ≠ 1 :=
  fixtureAxiom 3

/-- **Proposition (facts on the double).** The double is injective, it is $n + n$, and the double
of $0$ is $0$. -/
@[book "prop:double-facts"]
theorem double_facts :
    Function.Injective double ∧ (∀ m n : Nat, double m = double n → m = n) ∧
      (∀ n : Nat, double n = n + n) ∧ double 0 = 0 := by
  refine ⟨fun a b h => ?_, fun m n h => ?_, fun n => ?_, rfl⟩ <;> unfold double at * <;> omega

/-- **Algorithm (double by addition).** The double of $n$, computed as $n + n$. -/
@[book "alg:double-by-addition"]
def doubleByAddition (n : Nat) : Nat := n + n

end Math3Test
