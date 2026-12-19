/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Prime.Defs
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 7: exercises

The Lean form of the exercises of Chapter 7 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch07Automation`.

The exercises of this chapter ask you to choose and run the tactics of automation. The statements
below hold the goals of each exercise, and the solutions prove them with the tactics that the book
names.
-/

namespace Math3.Exercises.F4

/-- **Exercise (one tactic for each goal).** Prove each goal with one tactic of this chapter. Say
for each which tactic you chose and why: `(x + 1) ^ 2 = x ^ 2 + 2 * x + 1`; `7 / 2 - 1 / 2 = 3`;
`n % 4 = 3 → n % 2 = 1` for `n : ℕ`; `x < y → y < z → x < z + 1`; `0 < exp x + x ^ 2`;
`p ∧ q → q ∧ p`; the continuity of `fun x => exp x * x`; `Nat.Prime 101`; `1 / x * x = 1` for
`x ≠ 0`; `a ≤ b → a + c ≤ b + c`.

In Lean: the statement holds the ten goals, with real variables unless the goal says otherwise. -/
@[book "exr:auto-one-tactic"]
def AutoOneTactic : Prop :=
  (∀ x : ℝ, (x + 1) ^ 2 = x ^ 2 + 2 * x + 1) ∧ (7 : ℝ) / 2 - 1 / 2 = 3 ∧
    (∀ n : ℕ, n % 4 = 3 → n % 2 = 1) ∧ (∀ x y z : ℝ, x < y → y < z → x < z + 1) ∧
    (∀ x : ℝ, 0 < Real.exp x + x ^ 2) ∧ (∀ p q : Prop, p ∧ q → q ∧ p) ∧
    Continuous (fun x : ℝ => Real.exp x * x) ∧ Nat.Prime 101 ∧
    (∀ x : ℝ, x ≠ 0 → 1 / x * x = 1) ∧ ∀ a b c : ℝ, a ≤ b → a + c ≤ b + c

/-- Replace `sorry` by your proof. -/
theorem autoOneTactic : AutoOneTactic := by
  sorry

/-- **Exercise (ask `simp?`).** Before you run `simp?` on these goals, guess which lemmas it will
print. Then run it and compare: `xs ++ [] = xs` for a list `xs`; `(a * 1 + 0) ^ 1 = a`;
`0 < n + 1`; `s ∩ s = s` for a set `s`; `¬(a ≠ b) ↔ a = b`.

In Lean: the statement holds the five goals, with natural numbers for the variables. -/
@[book "exr:auto-simp-question"]
def AutoSimpQuestion : Prop :=
  (∀ xs : List ℕ, xs ++ [] = xs) ∧ (∀ a : ℕ, (a * 1 + 0) ^ 1 = a) ∧ (∀ n : ℕ, 0 < n + 1) ∧
    (∀ (α : Type) (s : Set α), s ∩ s = s) ∧ ∀ a b : ℕ, ¬(a ≠ b) ↔ a = b

/-- Replace `sorry` by your proof. -/
theorem autoSimpQuestion : AutoSimpQuestion := by
  sorry

/-- **Exercise (which tactic).** For each goal, say which of `ring`, `linarith`, `omega` and
`positivity` prove it, with a reason for each answer. Then check your answers in Lean. For the
goal that none of them proves, find a tactic that does.

In Lean: the statement holds the ten goals. -/
@[book "exr:auto-which-tactic"]
def AutoWhichTactic : Prop :=
  (∀ a b : ℝ, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2) ∧ (∀ x y : ℝ, x ≤ y → 2 * x ≤ x + y) ∧
    (∀ n : ℕ, n - 3 ≤ n) ∧ (∀ x y : ℝ, 0 ≤ x ^ 2 + y ^ 2) ∧
    (∀ n : ℤ, n % 2 = 0 ∨ n % 2 = 1) ∧ (∀ x : ℤ, x < 3 → x ≤ 2) ∧ (∀ n : ℕ, 0 < 2 ^ n) ∧
    (∀ a : ℝ, a / 2 + a / 2 = a) ∧ (∀ x : ℝ, 0 ≤ x ^ 2 - 2 * x + 1) ∧ ∀ n : ℕ, n * 0 + 5 = 5

/-- Replace `sorry` by your proof. -/
theorem autoWhichTactic : AutoWhichTactic := by
  sorry

/-- **Exercise (a simp lemma).** Define `F4.triple (n : ℕ) : ℕ := 3 * n`. State and prove the
lemma `F4.triple_add` that `F4.triple (a + b) = F4.triple a + F4.triple b`, and tag it with
`@[simp]`. Then prove `F4.triple (a + b + c) = F4.triple a + F4.triple b + F4.triple c` with
`simp`, and read the line that `simp?` prints. Why is this direction of the lemma the right one
for `simp`, and what would go wrong with the other direction in the same simp set?

In Lean: the statement holds the two equations for each function with the equation of the
definition. -/
@[book "exr:auto-simp-lemma"]
def AutoSimpLemma : Prop :=
  ∀ triple : ℕ → ℕ, (∀ n, triple n = 3 * n) →
    (∀ a b, triple (a + b) = triple a + triple b) ∧
      ∀ a b c, triple (a + b + c) = triple a + triple b + triple c

/-- Replace `sorry` by your proof. -/
theorem autoSimpLemma : AutoSimpLemma := by
  sorry

/-- **Exercise (`linear_combination`).** Find the coefficients and prove each goal with
`linear_combination`. (a) From `x + 2 * y = 5` and `3 * x - y = 1`, prove `x = 1`. (b) From
`a = b + 1` and `b ^ 2 = 4`, prove `a ^ 2 - 2 * a + 1 = 4`. In (b) a coefficient is not a
number.

In Lean: the statement holds the two goals for real numbers. -/
@[book "exr:auto-linear-combination"]
def AutoLinearCombination : Prop :=
  (∀ x y : ℝ, x + 2 * y = 5 → 3 * x - y = 1 → x = 1) ∧
    ∀ a b : ℝ, a = b + 1 → b ^ 2 = 4 → a ^ 2 - 2 * a + 1 = 4

/-- Replace `sorry` by your proof. -/
theorem autoLinearCombination : AutoLinearCombination := by
  sorry

/-- **Exercise (casts).** Prove each statement for `n : ℕ`. (a) `((n * (n + 1) : ℕ) : ℝ) =
(n : ℝ) ^ 2 + n`. (b) `((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1` with the hypothesis `1 ≤ n`, once with
`push_cast` and once with `omega`. (c) Show that (b) is false without the hypothesis. (d) From
`h : ((n : ℝ) - 1) ^ 2 = 0`, prove `n = 1`.

In Lean: the statement holds the four parts. -/
@[book "exr:auto-casts"]
def AutoCasts : Prop :=
  (∀ n : ℕ, ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) ^ 2 + n) ∧
    (∀ n : ℕ, 1 ≤ n → ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1) ∧
    ¬(∀ n : ℕ, ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1) ∧ ∀ n : ℕ, ((n : ℝ) - 1) ^ 2 = 0 → n = 1

/-- Replace `sorry` by your proof. -/
theorem autoCasts : AutoCasts := by
  sorry

/-- **Exercise (`gcongr`).** Prove with `gcongr`: (a) `x ^ 3 + 1 ≤ y ^ 3 + 1` from `0 ≤ x` and
`x ≤ y`; (b) `1 / c ≤ 1 / b` from `0 < b` and `b ≤ c`; (c) `exp x ≤ exp y` from `x ≤ y`. In (b),
remove the hypothesis `0 < b` and read the goal that `gcongr` leaves. Is the statement still true
without it?

In Lean: the statement holds the three goals for real numbers, and the answer to the question. -/
@[book "exr:auto-gcongr"]
def AutoGcongr : Prop :=
  (∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ 3 + 1 ≤ y ^ 3 + 1) ∧
    (∀ b c : ℝ, 0 < b → b ≤ c → 1 / c ≤ 1 / b) ∧
    (∀ x y : ℝ, x ≤ y → Real.exp x ≤ Real.exp y) ∧ ¬(∀ b c : ℝ, b ≤ c → 1 / c ≤ 1 / b)

/-- Replace `sorry` by your proof. -/
theorem autoGcongr : AutoGcongr := by
  sorry

/-- **Exercise (congruence by hand).** Let `f : ℕ → ℕ` with `f (f (f a)) = a` and
`f (f (f (f (f a)))) = a`. Prove `f a = a` on paper, with only the rule that equal arguments give
equal values. Then prove it with `grind`, and once more with two rewrites. -/
@[book "exr:auto-congruence-by-hand"]
def AutoCongruenceByHand : Prop :=
  ∀ (f : ℕ → ℕ) (a : ℕ), f (f (f a)) = a → f (f (f (f (f a)))) = a → f a = a

/-- Replace `sorry` by your proof. -/
theorem autoCongruenceByHand : AutoCongruenceByHand := by
  sorry

/-- **Exercise (two certificates of Farkas).** (a) Find nonnegative coefficients that give a
contradiction `c ≤ 0` with `c > 0` from `2 * x ≥ 3` and `x ≤ 1`. (b) Do the same for
`x + y ≥ 4`, `x - y ≤ 0` and `y ≤ 1`. (c) Eliminate `y` from the system (b) by the method of
Fourier and Motzkin, by hand, and see the contradiction in `x`. Check (a) and (b) with
`linarith`.

In Lean: the statement holds the identities of the two certificates, with the coefficients
`1, 2` and `1, 1, 2`, and the two systems with no solution. -/
@[book "exr:auto-farkas-two"]
def AutoFarkasTwo : Prop :=
  (∀ x : ℝ, (3 - 2 * x) + 2 * (x - 1) = 1) ∧
    (∀ x y : ℝ, (4 - x - y) + (x - y) + 2 * (y - 1) = 2) ∧
    (∀ x : ℝ, 2 * x ≥ 3 → x ≤ 1 → False) ∧
    ∀ x y : ℝ, x + y ≥ 4 → x - y ≤ 0 → y ≤ 1 → False

/-- Replace `sorry` by your proof. -/
theorem autoFarkasTwo : AutoFarkasTwo := by
  sorry

/-- **Exercise (a loop of `simp`).** The lemma `add_comm` rewrites `a + b` to `b + a`, so it seems
to make `simp [add_comm]` loop. Check that `simp [add_comm]` proves `a + b = b + a` for natural
numbers, and explain why it stops. Then explain why this does not help with `F4.f_eq` and
`F4.g_eq` of Section 7.1, and prove `F4.f n = n` with `simp` and a set of lemmas that does not
loop.

In Lean: the statement holds the commutative law, and `f n = n` for each pair of functions with
`f n = g n` and `g n = n`, the equation of the definition of `F4.g`. -/
@[book "exr:auto-simp-loop"]
def AutoSimpLoop : Prop :=
  (∀ a b : ℕ, a + b = b + a) ∧
    ∀ f g : ℕ → ℕ, (∀ n, f n = g n) → (∀ n, g n = n) → ∀ n, f n = n

/-- Replace `sorry` by your proof. -/
theorem autoSimpLoop : AutoSimpLoop := by
  sorry

/-- **Exercise (`omega` and `linarith`).** Try both `omega` and `linarith` on each goal for
natural numbers `a, b`: (a) `a ≤ (a - b) + b`; (b) `(a - b) + b = a` with the hypothesis
`b ≤ a`; (c) `a - (a - b) = min a b`. Explain the results from what each tactic knows about the
subtraction of natural numbers. Which lemma of Mathlib proves (b) in one step?

In Lean: the statement holds the three goals. -/
@[book "exr:auto-omega-linarith"]
def AutoOmegaLinarith : Prop :=
  (∀ a b : ℕ, a ≤ a - b + b) ∧ (∀ a b : ℕ, b ≤ a → a - b + b = a) ∧
    ∀ a b : ℕ, a - (a - b) = min a b

/-- Replace `sorry` by your proof. -/
theorem autoOmegaLinarith : AutoOmegaLinarith := by
  sorry

/-- **Exercise (hints for `nlinarith`).** Prove each inequality for real numbers with `nlinarith`
and as few hints as you can. Write the identity behind each hint. (a)
`a * b ≤ ((a + b) / 2) ^ 2`. (b) `a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2`. (c)
`a ^ 3 + b ^ 3 ≥ a ^ 2 * b + a * b ^ 2` for `a, b ≥ 0`. Check that (b) fails without hints.

In Lean: the statement holds the three inequalities. -/
@[book "exr:auto-nlinarith-hints"]
def AutoNlinarithHints : Prop :=
  (∀ a b : ℝ, a * b ≤ ((a + b) / 2) ^ 2) ∧
    (∀ a b c : ℝ, a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2) ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 3 + b ^ 3 ≥ a ^ 2 * b + a * b ^ 2

/-- Replace `sorry` by your proof. -/
theorem autoNlinarithHints : AutoNlinarithHints := by
  sorry

/-- The odd numbers as an inductive predicate, the predicate `F4.Od` of the exercise
`exr:auto-aesop-rule`. -/
inductive Od : ℕ → Prop
  | one : Od 1
  | step (n : ℕ) : Od n → Od (n + 2)

/-- **Exercise (a rule for `aesop`).** Define the odd numbers as an inductive predicate `F4.Od`
with the constructors `one : F4.Od 1` and `step (n : ℕ) : F4.Od n → F4.Od (n + 2)`. Show that
`aesop` does not prove `F4.Od 5`, and read its message. Make it succeed with the clause
`(add safe constructors F4.Od)`, and read the script that `aesop?` prints. Why is a constructor of
this predicate a safe rule?

In Lean: the predicate is `Od` above, and the statement is the goal. -/
@[book "exr:auto-aesop-rule"]
def AutoAesopRule : Prop :=
  Od 5

/-- Replace `sorry` by your proof. -/
theorem autoAesopRule : AutoAesopRule := by
  sorry

end Math3.Exercises.F4
