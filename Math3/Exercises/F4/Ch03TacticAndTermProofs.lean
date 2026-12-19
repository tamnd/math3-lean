/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 3: exercises

The Lean form of the exercises of Chapter 3 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch03TacticAndTermProofs`.

Many exercises of this chapter ask for a proof in a given form: with given tactics, as a term, or
both. A statement of Lean cannot fix the form of its proof, so the statements below hold only the
facts. When an exercise has a list of examples, its statement is the conjunction of the examples.
-/

namespace Math3.Exercises.F4

/-- **Exercise (ten facts twice).** Prove each fact of F1, Chapter 1 twice: once in tactic mode,
and once as a term with no `by`. -/
@[book "exr:tac-ten-facts"]
def TacTenFacts : Prop :=
  (∀ p q : Prop, p → q → q ∧ p) ∧ (∀ p q : Prop, p ∧ q → p) ∧ (∀ p q : Prop, p → p ∨ q) ∧
    (∀ p q : Prop, p ∨ q → q ∨ p) ∧ (∀ p q r : Prop, (p → q) → (q → r) → p → r) ∧
    (∀ p q : Prop, (p → q) → ¬q → ¬p) ∧ (∀ p : Prop, p → ¬¬p) ∧
    (∀ p q : Prop, p ∧ q ↔ q ∧ p) ∧ (∀ P : ℕ → Prop, (∀ n, P n) → P 5) ∧
    ∀ P Q : ℕ → Prop, (∃ n, P n ∧ Q n) → ∃ n, Q n

/-- Replace `sorry` by your proof. -/
theorem tacTenFacts : TacTenFacts := by
  sorry

/-- **Exercise (intro, apply and exact).** Prove each statement with `intro`, `apply` and `exact`
only. Then print the term with `#print`, and match each part of it to a tactic. -/
@[book "exr:tac-intro-apply"]
def TacIntroApply : Prop :=
  (∀ p q r : Prop, (p → q → r) → (p → q) → p → r) ∧
    (∀ P Q : ℕ → Prop, (∀ n, P n → Q n) → (∀ n, P n) → ∀ n, Q n) ∧
    ∀ p q : Prop, (p → ¬q) → q → ¬p

/-- Replace `sorry` by your proof. -/
theorem tacIntroApply : TacIntroApply := by
  sorry

/-- **Exercise (one obtain).** Prove each statement with one `obtain` and a few more tactics. -/
@[book "exr:tac-rcases"]
def TacRcases : Prop :=
  (∀ P Q : ℕ → Prop, (∃ x, P x ∧ Q x) → ∃ x, Q x ∧ P x) ∧
    (∀ p q r : Prop, (p ∧ q) ∨ (p ∧ r) → p) ∧ ((∃ n : ℕ, 0 < n ∧ n < 1) → False)

/-- Replace `sorry` by your proof. -/
theorem tacRcases : TacRcases := by
  sorry

/-- **Exercise (read the term).** Put `show_term` in front of each tactic block of the book, and
read the term that it prints. For each, say which part of the term each tactic wrote. The five
blocks are `obtain` and `exact`, `intro` and `exact`, `rcases` with two cases, `rfl`, and
`rw [h]`.

In Lean: the statement holds the five facts that the blocks prove. -/
@[book "exr:tac-show-term"]
def TacShowTerm : Prop :=
  (∀ p q : Prop, p ∧ q → q ∧ p) ∧ (∀ p q : Prop, q → p → q) ∧
    (∀ p q : Prop, p ∨ q → ¬p → q) ∧ (∀ n : ℕ, n + 0 = n) ∧ ∀ a b : ℕ, a = b → b = a

/-- Replace `sorry` by your proof. -/
theorem tacShowTerm : TacShowTerm := by
  sorry

/-- **Exercise (calc chains).** Prove each inequality with a `calc` chain. Give each step its own
proof. -/
@[book "exr:tac-calc"]
def TacCalc : Prop :=
  (∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → a ^ 3 ≤ b ^ 3

/-- Replace `sorry` by your proof. -/
theorem tacCalc : TacCalc := by
  sorry

/-- **Exercise (extensionality).** Prove the statement of F1, Chapter 5 that the preimage of an
intersection is the intersection of the preimages. Start with `ext x`, and use `constructor` and
`rintro`. -/
@[book "exr:tac-ext"]
def TacExt : Prop :=
  ∀ (f : ℕ → ℕ) (A B : Set ℕ), f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B

/-- Replace `sorry` by your proof. -/
theorem tacExt : TacExt := by
  sorry

/-- **Exercise (a rewrite as a term).** Prove the statement with a term that uses `Eq.mpr` and
`congrArg`, and no tactic. Then prove it with `rw [h]`, and compare your term with the term that
`show_term` prints. -/
@[book "exr:tac-rw-term"]
def TacRwTerm : Prop :=
  ∀ a b : ℕ, a = b → a * 2 = b * 2

/-- Replace `sorry` by your proof. -/
theorem tacRwTerm : TacRwTerm := by
  sorry

/-- **Exercise (show the structure).** The proof in the book is correct, but its structure is not
visible. Rewrite it with focus dots. Then write it as a term with `match`. -/
@[book "exr:tac-structure"]
def TacStructure : Prop :=
  ∀ p q r : Prop, p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r)

/-- Replace `sorry` by your proof. -/
theorem tacStructure : TacStructure := by
  sorry

/-- **Exercise (term or tactic).** Write the first proof of the book in tactic mode and the second
as a term. Which form is clearer for each, and why? -/
@[book "exr:tac-term-or-tactic"]
def TacTermOrTactic : Prop :=
  (∀ p q r : Prop, (p ∧ q → r) → p → q → r) ∧
    ∀ P : ℕ → Prop, (∀ n, P n → P (n + 1)) → P 0 → P 2

/-- Replace `sorry` by your proof. -/
theorem tacTermOrTactic : TacTermOrTactic := by
  sorry

/-- **Exercise (a proof by contradiction).** Prove with `by_contra` and `push Not`: a real number
`x` that is at most `y + ε` for each `ε > 0` is at most `y`. Write the proof on paper first, as in
F1. -/
@[book "exr:tac-push-neg"]
def TacPushNeg : Prop :=
  ∀ x y : ℝ, (∀ ε > 0, x ≤ y + ε) → x ≤ y

/-- Replace `sorry` by your proof. -/
theorem tacPushNeg : TacPushNeg := by
  sorry

/-- **Exercise (the sum of odd numbers).** Prove the formula of F1, Chapter 7 for the sum of the
first `n` odd numbers, by induction. Draw the tree of goals of your proof. -/
@[book "exr:tac-odd-sum"]
def TacOddSum : Prop :=
  ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2

/-- Replace `sorry` by your proof. -/
theorem tacOddSum : TacOddSum := by
  sorry

/-- **Exercise (Bernoulli's inequality).** Prove Bernoulli's inequality `1 + n x ≤ (1 + x) ^ n` for
`x ≥ -1` by induction on `n`. Write the step of induction as a `calc` chain. -/
@[book "exr:tac-bernoulli"]
def TacBernoulli : Prop :=
  ∀ x : ℝ, -1 ≤ x → ∀ n : ℕ, 1 + n * x ≤ (1 + x) ^ n

/-- Replace `sorry` by your proof. -/
theorem tacBernoulli : TacBernoulli := by
  sorry

/-- **Exercise (Diaconescu in Lean).** Prove the excluded middle from the axioms of Lean, by
Diaconescu's argument. Let `U x` be `x = True ∨ p` and `V x` be `x = False ∨ p`, for `x : Prop`.
Both are true of some `x`, so `Classical.choose` picks a `u` with `U u` and a `v` with `V v`.
(a) Show `u ≠ v ∨ p` from the two facts. (b) Show that `p` gives `U = V` by `funext` and
`propext`, and so `u = v`. (c) Conclude `p ∨ ¬p`. Check with `#print axioms` that your proof uses
the three axioms.

In Lean: the statement is the excluded middle. Do not use `Classical.em` or a lemma that uses it
in your proof. -/
@[book "exr:tac-diaconescu"]
def TacDiaconescu : Prop :=
  ∀ p : Prop, p ∨ ¬p

/-- Replace `sorry` by your proof. -/
theorem tacDiaconescu : TacDiaconescu := by
  sorry

/-- **Exercise (native_decide).** Prove `Nat.Prime 1000003` with `native_decide` and with
`norm_num`, and compare the output of `#print axioms` for the two proofs. Then try `decide`.
Explain what goes wrong with `decide`, and why the kernel cannot check the proof by
`native_decide` itself. What must you trust to accept the proof by `native_decide`?

In Lean: the statement is the fact. A proof by `native_decide` adds an axiom, so the solution
uses `norm_num`. -/
@[book "exr:tac-native-decide"]
def TacNativeDecide : Prop :=
  Nat.Prime 1000003

/-- Replace `sorry` by your proof. -/
theorem tacNativeDecide : TacNativeDecide := by
  sorry

end Math3.Exercises.F4
