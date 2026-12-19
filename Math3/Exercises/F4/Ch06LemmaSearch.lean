/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 6: exercises

The Lean form of the exercises of Chapter 6 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch06LemmaSearch`.

The exercises of this chapter ask you to find lemmas with `exact?`, `apply?`, `rw?` and the search
services. The statements below hold the goals of each exercise. A search finds the proof, and the
solutions give the line that the search prints.
-/

namespace Math3.Exercises.F4

/-- **Exercise (ten goals for `exact?`).** Find a lemma for each goal with `exact?`, then replace
`exact?` by the line it prints. The variables are real numbers unless the goal says otherwise.
(a) `|a * b| = |a| * |b|`. (b) `a ≤ |a|`. (c) `0 < exp x`. (d) `a < b → exp a < exp b`.
(e) `0 ≤ √x`. (f) `log 1 = 0`. (g) for `n : ℕ`, `n < n + 1`. (h) for `m n : ℕ`,
`gcd m n ∣ m`. (i) for a finite set `s` of natural numbers, `s ⊆ t → #s ≤ #t`.
(j) `min a b ≤ a`.

In Lean: the statement holds the ten goals. -/
@[book "exr:srch-exact-ten"]
def SrchExactTen : Prop :=
  (∀ a b : ℝ, |a * b| = |a| * |b|) ∧ (∀ a : ℝ, a ≤ |a|) ∧ (∀ x : ℝ, 0 < Real.exp x) ∧
    (∀ a b : ℝ, a < b → Real.exp a < Real.exp b) ∧ (∀ x : ℝ, 0 ≤ Real.sqrt x) ∧
    Real.log 1 = 0 ∧ (∀ n : ℕ, n < n + 1) ∧ (∀ m n : ℕ, Nat.gcd m n ∣ m) ∧
    (∀ s t : Finset ℕ, s ⊆ t → s.card ≤ t.card) ∧ ∀ a b : ℝ, min a b ≤ a

/-- Replace `sorry` by your proof. -/
theorem srchExactTen : SrchExactTen := by
  sorry

/-- **Exercise (guess the neighbours).** The lemma `Real.add_one_le_exp` states `x + 1 ≤ exp x`.
Guess the names of these neighbours, and check each guess with `#check`: (a) `x + 1 < exp x` for
`x ≠ 0`; (b) `0 < exp x`; (c) `exp a ≤ exp b ↔ a ≤ b`; (d) `exp a < exp b ↔ a < b`.

In Lean: the statement holds the four facts. -/
@[book "exr:srch-guess-family"]
def SrchGuessFamily : Prop :=
  (∀ x : ℝ, x ≠ 0 → x + 1 < Real.exp x) ∧ (∀ x : ℝ, 0 < Real.exp x) ∧
    (∀ a b : ℝ, Real.exp a ≤ Real.exp b ↔ a ≤ b) ∧ ∀ a b : ℝ, Real.exp a < Real.exp b ↔ a < b

/-- Replace `sorry` by your proof. -/
theorem srchGuessFamily : SrchGuessFamily := by
  sorry

/-- **Exercise (choose a rewrite).** Run `rw?` on the goal `(a + b) * c = c * (a + b)` for real
numbers. Which lemma does it suggest, and why is it an odd choice? Which rewrite would you write
yourself?

In Lean: the statement is the goal. -/
@[book "exr:srch-rw-choose"]
def SrchRwChoose : Prop :=
  ∀ a b c : ℝ, (a + b) * c = c * (a + b)

/-- Replace `sorry` by your proof. -/
theorem srchRwChoose : SrchRwChoose := by
  sorry

/-- **Exercise (the steps of F1).** The proof of F1 that there are infinitely many primes takes a
prime factor `p` of `n ! + 1` and shows `p > n`. Find with the methods of this chapter a lemma for
each step, and prove each goal in one line: `0 < n !`; `n ! + 1 ≠ 1`; `m ≠ 1 → (minFac m).Prime`;
`minFac m ∣ m`; `0 < p → p ≤ n → p ∣ n !`.

In Lean: the statement holds the five goals, with `n.factorial` for `n !`. -/
@[book "exr:srch-f1-steps"]
def SrchF1Steps : Prop :=
  (∀ n : ℕ, 0 < n.factorial) ∧ (∀ n : ℕ, n.factorial + 1 ≠ 1) ∧
    (∀ m : ℕ, m ≠ 1 → (Nat.minFac m).Prime) ∧ (∀ m : ℕ, Nat.minFac m ∣ m) ∧
    ∀ p n : ℕ, 0 < p → p ≤ n → p ∣ n.factorial

/-- Replace `sorry` by your proof. -/
theorem srchF1Steps : SrchF1Steps := by
  sorry

/-- **Exercise (a missing fact in the style of Mathlib).** Show that the fact `0 < x ^ 2 + x + 1`
for real `x` is not in Mathlib, by `exact?` and by a Loogle query. Prove it with `nlinarith` and a
sum of squares. Then state it in the style of Mathlib: in its most general type, with the name of
the conventions, a docstring, and in your own namespace.

In Lean: the statement holds the fact for the real numbers and for each strictly ordered
commutative ring. -/
@[book "exr:srch-missing-style"]
def SrchMissingStyle : Prop :=
  (∀ x : ℝ, 0 < x ^ 2 + x + 1) ∧
    ∀ (α : Type) [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] (x : α),
      0 < x ^ 2 + x + 1

/-- Replace `sorry` by your proof. -/
theorem srchMissingStyle : SrchMissingStyle := by
  sorry

/-- **Exercise (read the suggestions of `apply?`).** Run `apply?` on the goal
`a ^ 2 + 1 < b ^ 2 + 1` for natural numbers with `h : a < b`. Among the first ten suggestions, mark
those that leave a false goal. Choose one that leaves only true goals, and finish the proof.

In Lean: the statement is the goal. -/
@[book "exr:srch-apply-read"]
def SrchApplyRead : Prop :=
  ∀ a b : ℕ, a < b → a ^ 2 + 1 < b ^ 2 + 1

/-- Replace `sorry` by your proof. -/
theorem srchApplyRead : SrchApplyRead := by
  sorry

/-- **Exercise (the worked example with the exponential).** N1 proves `log (1 + x) < x` from
`exp x > 1 + x`. Follow this route in Lean. Start from `Real.add_one_lt_exp`, and find with a
search the lemma that turns `1 + x < exp x` into `log (1 + x) < x` for `1 + x > 0`. Compare the
length of your proof with that of Section 6.6.

In Lean: the statement is the inequality for `-1 < x` and `x ≠ 0`. -/
@[book "exr:srch-worked-exp"]
def SrchWorkedExp : Prop :=
  ∀ x : ℝ, -1 < x → x ≠ 0 → Real.log (1 + x) < x

/-- Replace `sorry` by your proof. -/
theorem srchWorkedExp : SrchWorkedExp := by
  sorry

/-- **Exercise (from words to Lean).** Write each fact as a Lean statement, find its lemma by any
method, and give the name. (a) The composite of two injective functions is injective. (b) A prime
divides a product of two natural numbers if and only if it divides one of them. (c) The square
root of `x ^ 2` is `|x|`. (d) The sum of two continuous functions from `ℝ` to `ℝ` is continuous.

In Lean: the statement holds the four facts. -/
@[book "exr:srch-words-translate"]
def SrchWordsTranslate : Prop :=
  (∀ (α β γ : Type) (f : β → γ) (g : α → β), Function.Injective f → Function.Injective g →
      Function.Injective (f ∘ g)) ∧
    (∀ p m n : ℕ, p.Prime → (p ∣ m * n ↔ p ∣ m ∨ p ∣ n)) ∧
    (∀ x : ℝ, Real.sqrt (x ^ 2) = |x|) ∧
    ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Continuous (fun x => f x + g x)

/-- Replace `sorry` by your proof. -/
theorem srchWordsTranslate : SrchWordsTranslate := by
  sorry

/-- **Exercise (a fact of A1).** A1 proves that a linear map `T : V → V` on a space of finite
dimension is injective if and only if it is surjective. Find this fact in Mathlib by search,
without the name. Write down each query you tried and its result, then state the fact in Lean for
a field `K` and a space `V`, and prove it with the lemma.

In Lean: the statement is the fact. -/
@[book "exr:srch-a1-fact"]
def SrchA1Fact : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] V), Function.Injective f ↔ Function.Surjective f

/-- Replace `sorry` by your proof. -/
theorem srchA1Fact : SrchA1Fact := by
  sorry

/-- **Exercise (time the imports).** Time the first `exact?` in a file on the goal
`a + c ≤ b + c` for natural numbers, once with `import Mathlib` and once with
`import Mathlib.Order.Basic`. Then put a second `exact?` with another goal in each file. Explain
why the second search costs less than the first, with the steps of Section 6.2.

In Lean: the statement holds the three goals of the timed file of the solution. The times are not
a statement. -/
@[book "exr:srch-time-imports"]
def SrchTimeImports : Prop :=
  (∀ a b c : ℕ, a ≤ b → a + c ≤ b + c) ∧ (∀ a b : ℕ, a < b → a ≤ b) ∧ ∀ a b : ℕ, a + b = b + a

/-- Replace `sorry` by your proof. -/
theorem srchTimeImports : SrchTimeImports := by
  sorry

/-- **Exercise (generalize a lemma).** Prove `2 * a * b ≤ a ^ 2 + b ^ 2` for real numbers. Then
find the most general type in which your proof works, state the lemma there with a name by the
conventions, and search for it in Mathlib. If it is there, compare its name and its classes with
yours.

In Lean: the statement holds the fact for the real numbers and for each strictly ordered
commutative ring. -/
@[book "exr:srch-generalize"]
def SrchGeneralize : Prop :=
  (∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2) ∧
    ∀ (α : Type) [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] (a b : α),
      2 * a * b ≤ a ^ 2 + b ^ 2

/-- Replace `sorry` by your proof. -/
theorem srchGeneralize : SrchGeneralize := by
  sorry

end Math3.Exercises.F4
