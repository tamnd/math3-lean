/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 5: exercises

The Lean form of the exercises of Chapter 5 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch05MathlibLayout`.

The exercises of this chapter ask you to guess, read or repair the names of Mathlib. The
statements below hold the facts that the names stand for, and the solutions prove each fact with
the theorem of Mathlib that has the right name.
-/

namespace Math3.Exercises.F4

/-- **Exercise (guess ten names).** Guess the names of these ten facts from the conventions of
Section 5.5, then check each guess with `#check`: `a + b = b + a`; `a * (b * c) = (a * b) * c`;
`a + 0 = a`; `a * 0 = 0`; `a - a = 0`; `a < b → b < c → a < c`; `a ≤ b → b ≤ a → a = b`;
`0 ≤ |a|`; `0 < a → 0 < b → 0 < a + b`; `¬(a < a)`.

In Lean: the statement holds the ten facts for real numbers. -/
@[book "exr:mlib-guess-ten"]
def MlibGuessTen : Prop :=
  ∀ a b c : ℝ, a + b = b + a ∧ a * (b * c) = (a * b) * c ∧ a + 0 = a ∧ a * 0 = 0 ∧ a - a = 0 ∧
    (a < b → b < c → a < c) ∧ (a ≤ b → b ≤ a → a = b) ∧ 0 ≤ |a| ∧ (0 < a → 0 < b → 0 < a + b) ∧
    ¬(a < a)

/-- Replace `sorry` by your proof. -/
theorem mlibGuessTen : MlibGuessTen := by
  sorry

/-- **Exercise (read the dots).** Let `h : a ≤ b` and `h' : b ≤ c` for real numbers, and let
`hp : p.Prime` for a natural number `p`. Say what each term stands for, then check it with
`#check`: `h.trans h'`, `h.antisymm`, `hp.two_le`, `hp.pos`, `p.succ`.

In Lean: the statement holds the types of the five terms. -/
@[book "exr:mlib-dot-read"]
def MlibDotRead : Prop :=
  ∀ (a b c : ℝ) (p : ℕ), a ≤ b → b ≤ c → p.Prime →
    a ≤ c ∧ (b ≤ a → a = b) ∧ 2 ≤ p ∧ 0 < p ∧ p.succ = p + 1

/-- Replace `sorry` by your proof. -/
theorem mlibDotRead : MlibDotRead := by
  sorry

/-- **Exercise (from names to statements).** Write the statements of these five theorems from
their names, then compare with `#check`: `mul_self_nonneg`, `Nat.lt_succ_iff`, `neg_add_cancel`,
`abs_sub_comm`, `Nat.le_of_lt_succ`.

In Lean: the statement holds the five statements, for real numbers where the name has no type. -/
@[book "exr:mlib-names-to-statements"]
def MlibNamesToStatements : Prop :=
  (∀ a : ℝ, 0 ≤ a * a) ∧ (∀ m n : ℕ, m < n.succ ↔ m ≤ n) ∧ (∀ a : ℝ, -a + a = 0) ∧
    (∀ a b : ℝ, |a - b| = |b - a|) ∧ ∀ m n : ℕ, m < n.succ → m ≤ n

/-- Replace `sorry` by your proof. -/
theorem mlibNamesToStatements : MlibNamesToStatements := by
  sorry

/-- **Exercise (a file with a namespace).** Write a file with a namespace `F4.Seq` that defines
`/-- The sum of the first n odd numbers. -/ def oddSum : ℕ → ℕ` by recursion, and proves
`oddSum n = n ^ 2` as a theorem `oddSum_eq_sq`. Use the theorem outside the namespace twice: once
with its full name, and once after `open F4.Seq in`.

In Lean: the statement holds for each function with the two equations of the recursion. -/
@[book "exr:mlib-namespace-file"]
def MlibNamespaceFile : Prop :=
  ∀ oddSum : ℕ → ℕ, oddSum 0 = 0 → (∀ n, oddSum (n + 1) = oddSum n + (2 * n + 1)) →
    ∀ n, oddSum n = n ^ 2

/-- Replace `sorry` by your proof. -/
theorem mlibNamespaceFile : MlibNamespaceFile := by
  sorry

/-- **Exercise (section variables).** State three facts about a linear order in one section with
`variable {α : Type*} [LinearOrder α] (a b c : α)`: `min a b ≤ a`, `min a b = min b a`, and
`max a b ≤ c ↔ a ≤ c ∧ b ≤ c`. Prove each with a theorem of Mathlib. Then `#check` each theorem
after the end of the section, and say which variables each one took. -/
@[book "exr:mlib-section-variables"]
def MlibSectionVariables : Prop :=
  ∀ (α : Type) [LinearOrder α] (a b c : α),
    min a b ≤ a ∧ min a b = min b a ∧ (max a b ≤ c ↔ a ≤ c ∧ b ≤ c)

/-- Replace `sorry` by your proof. -/
theorem mlibSectionVariables : MlibSectionVariables := by
  sorry

/-- The square `n * n`, the definition `sq` of the file that the exercise `exr:mlib-lint-repair`
repairs. -/
def lintSq (n : ℕ) : ℕ :=
  n * n

/-- **Exercise (repair a file).** The file of the book, with a definition `sq` and three theorems
`sq_pos`, `sq_add_zero` and `sq_le`, has four faults that `#lint` or the linters of Lean find. Find
them, and repair the file so that `#lint` passes.

In Lean: the definition `sq` is `lintSq`, and the statement holds the three theorems of the
repaired file. -/
@[book "exr:mlib-lint-repair"]
def MlibLintRepair : Prop :=
  (∀ n : ℕ, 0 < n → 0 < lintSq n) ∧ (∀ n : ℕ, lintSq n = n * n) ∧ ∀ n : ℕ, n ≤ lintSq n

/-- Replace `sorry` by your proof. -/
theorem mlibLintRepair : MlibLintRepair := by
  sorry

/-- **Exercise (rename).** These theorems are correct, but their names break the conventions of
Section 5.5: `positive_product`, `SquareNonneg`, `le_from_lt`, `two_times` and `prime_ge_2`. Give
each a name that Mathlib would give, and check with `#check` whether Mathlib already has it.

In Lean: the statement holds the five statements. -/
@[book "exr:mlib-rename"]
def MlibRename : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → 0 < a * b) ∧ (∀ a : ℝ, 0 ≤ a * a) ∧
    (∀ a b : ℕ, a < b → a ≤ b) ∧ (∀ n : ℕ, n + n = 2 * n) ∧ ∀ p : ℕ, p.Prime → 2 ≤ p

/-- Replace `sorry` by your proof. -/
theorem mlibRename : MlibRename := by
  sorry

end Math3.Exercises.F4
