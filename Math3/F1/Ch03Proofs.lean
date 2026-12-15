/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# F1 Chapter 3: Proofs

This module states and proves the results of Chapter 3 of the volume F1.

* A proof is a finite list of statements `l : List Prop` that ends with the statement. Each step
  is a premise (an axiom, a definition, a theorem proved before or a hypothesis) or follows from
  the earlier steps. `IsProof.sound` shows that the last step of a proof holds when the premises
  hold.
* An integer is even or odd in the sense of the book: `IsEven n` and `IsOdd n` ask for a witness
  `k` with `n = 2 * k` or `n = 2 * k + 1`. They agree with Mathlib's `Even n` and `Odd n`.
* The parity results of the chapter (even or odd, odd plus odd, odd times odd, even squares and
  two consecutive integers) have the proofs of the book: direct, by contrapositive and by cases.
* A real number is rational in the sense of the book when it is `p / q` with integers `p` and
  `q ≠ 0`. `IsIrrational x` agrees with Mathlib's `Irrational x`.
* No rational number has square 2. The proof is the one of the book, by contradiction, with the
  integers `p` and `q` made smaller by a descent in place of "not both even".

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

/-! ### What a proof is -/

/-- A proof of a statement is a finite list of statements that ends with the statement. Each
statement of the list is an axiom, a definition, a theorem proved before, a hypothesis of the
statement, or it follows from statements earlier in the list by a rule of logic.

In Lean: the axioms, definitions, theorems proved before and hypotheses are a set `Γ` of
premises. A step follows from the earlier steps when it holds each time all the earlier steps
hold. -/
@[book "def:proof"]
def IsProof (Γ : Set Prop) (l : List Prop) (P : Prop) : Prop :=
  l.getLast? = some P ∧
    ∀ i (hi : i < l.length), l[i] ∈ Γ ∨ ((∀ j (hj : j < i), l[j]) → l[i])

/-- A proof is sound: if each premise holds, then each step of a proof holds, and so does the
statement that it proves. -/
theorem IsProof.sound {Γ : Set Prop} {l : List Prop} {P : Prop} (h : IsProof Γ l P)
    (hΓ : ∀ Q ∈ Γ, Q) : P := by
  have key : ∀ i (hi : i < l.length), l[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases h.2 i hi with hmem | himp
      · exact hΓ _ hmem
      · exact himp fun j hj => ih j hj (hj.trans hi)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_getLast? h.1)
  exact key i hi

/-! ### Even and odd integers -/

/-- An integer `n` is an even integer if there is an integer `k` with `n = 2k`. -/
@[book "def:even"]
def IsEven (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k

/-- The even integers of the book are Mathlib's `Even`, which asks for `r` with `n = r + r`. -/
theorem isEven_iff_even (n : ℤ) : IsEven n ↔ Even n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, two_mul k⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, (two_mul r).symm⟩

/-- An integer `n` is an odd integer if there is an integer `k` with `n = 2k + 1`. -/
@[book "def:odd"]
def IsOdd (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k + 1

/-- The odd integers of the book are Mathlib's `Odd`, with the same definition. -/
theorem isOdd_iff_odd (n : ℤ) : IsOdd n ↔ Odd n :=
  Iff.rfl

/-- Each integer is even or odd, and no integer is both. -/
@[book "prop:even-or-odd"]
theorem even_or_odd (n : ℤ) : (IsEven n ∨ IsOdd n) ∧ ¬(IsEven n ∧ IsOdd n) := by
  refine ⟨?_, ?_⟩
  · rcases Int.emod_two_eq_zero_or_one n with h | h
    · exact Or.inl ⟨n / 2, by omega⟩
    · exact Or.inr ⟨n / 2, by omega⟩
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    omega

/-- An integer is not even exactly when it is odd. -/
theorem not_isEven_iff_isOdd (n : ℤ) : ¬IsEven n ↔ IsOdd n := by
  have h := even_or_odd n
  tauto

/-- The sum of two odd integers is even. -/
@[book "prop:sum-of-odds-even"]
theorem sum_of_odds_even (m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsEven (m + n) := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hn
  exact ⟨k + l + 1, by ring⟩

/-- The product of two odd integers is odd. -/
@[book "prop:pf-odd-product"]
theorem odd_product (m n : ℤ) (hm : IsOdd m) (hn : IsOdd n) : IsOdd (m * n) := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hn
  exact ⟨2 * k * l + k + l, by ring⟩

/-! ### Proof by contrapositive -/

/-- Let `n` be an integer. Then `n²` is even if and only if `n` is even. -/
@[book "prop:square-even-iff"]
theorem square_even_iff (n : ℤ) : IsEven (n ^ 2) ↔ IsEven n := by
  constructor
  · rw [← not_imp_not, not_isEven_iff_isOdd, not_isEven_iff_isOdd]
    intro h
    rw [sq]
    exact odd_product n n h h
  · rintro ⟨k, rfl⟩
    exact ⟨2 * k ^ 2, by ring⟩

/-! ### Proof by contradiction -/

/-- A real number `x` is a rational number if there are integers `p` and `q` with `q ≠ 0` and
`x = p / q`. A real number that is not rational is an irrational number. We write `ℚ` for the
set of the rational numbers. -/
@[book "def:pf-rational"]
def IsRational (x : ℝ) : Prop :=
  ∃ p q : ℤ, q ≠ 0 ∧ x = p / q

/-- A real number that is not rational is an irrational number. -/
@[book "def:pf-rational"]
def IsIrrational (x : ℝ) : Prop :=
  ¬IsRational x

/-- The rational numbers of the book are the images of Mathlib's rational numbers `ℚ` in `ℝ`. -/
theorem isRational_iff_mem_range (x : ℝ) :
    IsRational x ↔ x ∈ Set.range ((↑) : ℚ → ℝ) := by
  constructor
  · rintro ⟨p, q, -, rfl⟩
    exact ⟨p / q, by push_cast; rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r.num, r.den, by exact_mod_cast r.den_nz, ?_⟩
    rw [Rat.cast_def]
    norm_cast

/-- The irrational numbers of the book are Mathlib's `Irrational`. -/
theorem isIrrational_iff_irrational (x : ℝ) : IsIrrational x ↔ Irrational x := by
  rw [IsIrrational, isRational_iff_mem_range, Irrational]

/-- The step of the descent: if `p² = 2q²` with integers `p` and `q ≠ 0`, then `p = 2k` and
`q = 2m` with `k² = 2m²`, and `m` is smaller than `q`. So there are no such integers. -/
theorem no_int_sq_eq_two_mul_sq : ∀ (N : ℕ) (p q : ℤ), q.natAbs = N → q ≠ 0 →
    p ^ 2 ≠ 2 * q ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p q hN hq h
    obtain ⟨k, rfl⟩ := (square_even_iff p).1 ⟨q ^ 2, h⟩
    have h' : q ^ 2 = 2 * k ^ 2 := by linarith
    obtain ⟨m, rfl⟩ := (square_even_iff q).1 ⟨k ^ 2, h'⟩
    exact ih m.natAbs (by omega) k m rfl (by omega) (by linarith)

/-- There is no rational number `x` with `x² = 2`. So `√2` is irrational. -/
@[book "thm:no-rational-square-two"]
theorem no_rational_square_two :
    (¬∃ x : ℝ, IsRational x ∧ x ^ 2 = 2) ∧ IsIrrational √2 := by
  have h : ¬∃ x : ℝ, IsRational x ∧ x ^ 2 = 2 := by
    rintro ⟨x, ⟨p, q, hq, rfl⟩, hx⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have hpq : (p : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by
      field_simp at hx
      linarith
    exact no_int_sq_eq_two_mul_sq _ p q rfl hq (by exact_mod_cast hpq)
  refine ⟨h, fun hr => h ⟨√2, hr, ?_⟩⟩
  exact Real.sq_sqrt (by norm_num)

/-- The book's theorem gives Mathlib's `irrational_sqrt_two`. -/
theorem irrational_sqrt_two' : Irrational √2 :=
  (isIrrational_iff_irrational _).1 no_rational_square_two.2

/-! ### Proof by cases -/

/-- For each integer `n`, the product `n(n + 1)` is even. -/
@[book "prop:pf-consecutive-product"]
theorem consecutive_product_even (n : ℤ) : IsEven (n * (n + 1)) := by
  rcases (even_or_odd n).1 with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

end Math3.F1
