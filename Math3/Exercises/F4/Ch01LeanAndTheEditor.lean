/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 1: exercises

The Lean form of the exercises of Chapter 1 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch01LeanAndTheEditor`.

Many exercises of this chapter ask you to run a command and read the infoview. The statements
below hold the facts that the commands show; the questions in words are not part of them.
-/

namespace Math3.Exercises.F4

open Finset

/-- **Exercise (first run).** Run `#eval 2 + 2`, `#eval 2 ^ 100`, `#check 2 ^ 100` and
`#eval "Lean" ++ " " ++ "4"`, and write down what the infoview shows. Why is the answer to
`2 ^ 100` exact, though it has 31 digits?

In Lean: the statement holds the three values that `#eval` prints. -/
@[book "exr:ide-first-run"]
def IdeFirstRun : Prop :=
  2 + 2 = 4 ∧ (2 : ℕ) ^ 100 = 1267650600228229401496703205376 ∧ "Lean" ++ " " ++ "4" = "Lean 4"

/-- Replace `sorry` by your proof. -/
theorem ideFirstRun : IdeFirstRun := by
  sorry

/-- **Exercise (type the symbols).** Type the three lines below, and write the first line in words,
as a statement about the function `f` and the point `a`.

`#check fun (f : ℝ → ℝ) (a : ℝ) ↦ ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε`,
`#check ∀ s t : Set ℕ, s ∩ t ⊆ s ∪ t` and `#check fun (x : ℝ) ↦ x⁻¹`.

In Lean: the first line says that `f` is continuous at `a`, and the second line is a true
statement. -/
@[book "exr:ide-type-symbols"]
def IdeTypeSymbols : Prop :=
  (∀ (f : ℝ → ℝ) (a : ℝ),
    (∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε) ↔ ContinuousAt f a) ∧
    ∀ s t : Set ℕ, s ∩ t ⊆ s ∪ t

/-- Replace `sorry` by your proof. -/
theorem ideTypeSymbols : IdeTypeSymbols := by
  sorry

/-- **Exercise (predict the output).** Guess what each line prints, then run it:
`#eval (7 : ℕ) / 2`, `#eval (7 : ℚ) / 2`, `#eval (7 : ℤ) % 3`, `#eval (-7 : ℤ) % 3`,
`#eval (2 : ℕ) - 3 + 3` and `#check (1 : ℚ) < 2`.

In Lean: the statement holds the five values, and the last line as a true statement. -/
@[book "exr:ide-predict"]
def IdePredict : Prop :=
  (7 : ℕ) / 2 = 3 ∧ (7 : ℚ) / 2 = 7 / 2 ∧ (7 : ℤ) % 3 = 1 ∧ (-7 : ℤ) % 3 = 2 ∧
    (2 : ℕ) - 3 + 3 = 3 ∧ (1 : ℚ) < 2

/-- Replace `sorry` by your proof. -/
theorem idePredict : IdePredict := by
  sorry

/-- **Exercise (the goal after each step).** Write down the goal after each line of the proof that
`a ∣ b` and `b ∣ c` give `a ∣ c`, with `obtain`, `use`, `rw` and `ring`. Then check each goal in
the infoview. -/
@[book "exr:ide-goal-steps"]
def IdeGoalSteps : Prop :=
  ∀ a b c : ℕ, a ∣ b → b ∣ c → a ∣ c

/-- Replace `sorry` by your proof. -/
theorem ideGoalSteps : IdeGoalSteps := by
  sorry

/-- **Exercise (fix five files).** Each of five files has one error: a proof term of the wrong
type, an unknown lemma, a failed rewrite, an unsolved goal and a failed `linarith`. Name the kind
of each error, and fix the file.

In Lean: the statement holds the five statements of the files. -/
@[book "exr:ide-fix-five"]
def IdeFixFive : Prop :=
  (∀ a b : ℝ, a < b → a ≤ b) ∧ (∀ a b c : ℕ, a * (b + c) = a * b + a * c) ∧
    (∀ x : ℕ, x + 0 = 5 → x = 5) ∧ (∀ p q : Prop, p → q → q ∧ p) ∧
    ∀ x : ℝ, 2 ≤ x → 4 ≤ x ^ 2

/-- Replace `sorry` by your proof. -/
theorem ideFixFive : IdeFixFive := by
  sorry

/-- **Exercise (hunt the sorry).** A file has the theorem `t1 (n : ℕ) : n ≤ n * n` with the proof
`sorry`, and three theorems `t2`, `t3` and `t4`, two of which use `t1`. Say which theorems get a
warning and which have `sorryAx` in the answer of `#print axioms`. Then replace the `sorry` by a
proof.

In Lean: the statement is that of `t1`. -/
@[book "exr:ide-sorry-hunt"]
def IdeSorryHunt : Prop :=
  ∀ n : ℕ, n ≤ n * n

/-- Replace `sorry` by your proof. -/
theorem ideSorryHunt : IdeSorryHunt := by
  sorry

/-- **Exercise (bullets).** Rewrite the proof of `p ∧ (q ∧ r)` from `hp`, `hq` and `hr` with a dot
`·` for each goal, so that the shape of the proof shows its three parts. -/
@[book "exr:ide-bullets"]
def IdeBullets : Prop :=
  ∀ p q r : Prop, p → q → r → p ∧ (q ∧ r)

/-- Replace `sorry` by your proof. -/
theorem ideBullets : IdeBullets := by
  sorry

/-- The function `u n = 3n + 1` of the exercise `exr:ide-mwe`. -/
def ideU (n : ℕ) : ℕ := 3 * n + 1

/-- **Exercise (a minimal working example).** With `u n = 3n + 1`, the proof of `u n ≤ u n ^ 2` by
`linarith` fails. Make a minimal working example of the failure, with no definition of your own,
and find a tactic that proves the statement.

In Lean: the statement holds the minimal example `x ≤ x ^ 2` and the statement about `u`. -/
@[book "exr:ide-mwe"]
def IdeMwe : Prop :=
  (∀ x : ℕ, x ≤ x ^ 2) ∧ ∀ n : ℕ, ideU n ≤ ideU n ^ 2

/-- Replace `sorry` by your proof. -/
theorem ideMwe : IdeMwe := by
  sorry

/-- **Exercise (read the documentation).** Run `#check @Finset.sum_range_succ`,
`#check @Nat.lt_two_pow_self` and `#check @Nat.lt_add_one_of_le`, and write the statement of each
lemma in words. Then find the first lemma in the documentation of Mathlib.

In Lean: the statement holds the three lemmas, the first one for functions to `ℕ`. -/
@[book "exr:ide-read-docs"]
def IdeReadDocs : Prop :=
  (∀ (f : ℕ → ℕ) (n : ℕ), ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n) ∧
    (∀ n : ℕ, n < 2 ^ n) ∧ ∀ n m : ℕ, n ≤ m → n < m + 1

/-- Replace `sorry` by your proof. -/
theorem ideReadDocs : IdeReadDocs := by
  sorry

/-- The sum `1 + 3 + ⋯ + (2n - 1)` of the first `n` odd numbers, from the first file of the
chapter. -/
def oddSum (n : ℕ) : ℕ := ∑ i ∈ range n, (2 * i + 1)

/-- **Exercise (a project of your own).** Make a Lake project with Mathlib and two files. The first
holds the definition `oddSum` and the theorem `oddSum_eq : oddSum n = n ^ 2`. The second imports
the first and proves `oddSum 100 = 10000` with `oddSum_eq`, not by computation. What happens when
the first file also imports the second?

In Lean: the statement holds the two theorems of the two files. -/
@[book "exr:ide-project"]
def IdeProject : Prop :=
  (∀ n : ℕ, oddSum n = n ^ 2) ∧ oddSum 100 = 10000

/-- Replace `sorry` by your proof. -/
theorem ideProject : IdeProject := by
  sorry

/-- **Exercise (twice a sum).** Prove that twice the sum `0 + 1 + ⋯ + n` is `n(n + 1)`. Why is the
statement written with the factor 2, and not as a division by 2? -/
@[book "exr:ide-twice-sum"]
def IdeTwiceSum : Prop :=
  ∀ n : ℕ, 2 * ∑ i ∈ range (n + 1), i = n * (n + 1)

/-- Replace `sorry` by your proof. -/
theorem ideTwiceSum : IdeTwiceSum := by
  sorry

/-- **Exercise (read the source).** Open the source of the lemma `Finset.sum_range_succ`. In which
file of Mathlib is it? The line that the editor shows is about products, not sums. Read the line
above it, and guess why.

In Lean: the statement holds the lemma and the product version that the editor shows, both for
functions to `ℕ`. -/
@[book "exr:ide-source"]
def IdeSource : Prop :=
  (∀ (f : ℕ → ℕ) (n : ℕ), ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n) ∧
    ∀ (f : ℕ → ℕ) (n : ℕ), ∏ x ∈ range (n + 1), f x = (∏ x ∈ range n, f x) * f n

/-- Replace `sorry` by your proof. -/
theorem ideSource : IdeSource := by
  sorry

end Math3.Exercises.F4
