/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FinCases
import Math3.F8.Ch04Elimination

/-!
# F8 Chapter 4: no elimination over the rational numbers

This module proves that over the ordered field of the rational numbers no quantifier-free formula
says when `x ^ 2 + b x + c = 0` has a solution, from Chapter 4 of the volume F8.

The proof is the one of the book. Put `b = 0` and `c = -t`. The truth of an atomic formula is the
same for all large `t`, because it compares the values of two polynomials in `t`. So the same is
true for a quantifier-free formula. But there are arbitrarily large squares `t = n ^ 2`, and the
numbers `t = 2 n ^ 2` are not squares.

Each theorem that states a labeled result of the book has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter

universe u

/-- The function symbols `0`, `1`, `-`, `+` and `·` of the language of ordered fields. -/
inductive QelmFieldFunc : ℕ → Type
  | zero : QelmFieldFunc 0
  | one : QelmFieldFunc 0
  | neg : QelmFieldFunc 1
  | add : QelmFieldFunc 2
  | mul : QelmFieldFunc 2

/-- The relation symbol `<` of the language of ordered fields. -/
inductive QelmFieldRel : ℕ → Type
  | lt : QelmFieldRel 2

/-- The language of ordered fields `{+, -, ·, 0, 1, <}`. -/
def qelmFieldLang : Language.{0, 0} :=
  ⟨QelmFieldFunc, QelmFieldRel⟩

/-- An ordered field, or any ring with a relation `<`, is a structure for the language of ordered
fields. -/
instance qelmFieldStructure (K : Type u) [Ring K] [LT K] : qelmFieldLang.Structure K where
  funMap
    | QelmFieldFunc.zero, _ => 0
    | QelmFieldFunc.one, _ => 1
    | QelmFieldFunc.neg, x => -x 0
    | QelmFieldFunc.add, x => x 0 + x 1
    | QelmFieldFunc.mul, x => x 0 * x 1
  RelMap
    | QelmFieldRel.lt, x => x 0 < x 1

/-- If the variables are polynomials in `t`, the value of a term is a polynomial in `t`. -/
theorem qelm_field_term {α : Type*} (s : α → Polynomial ℚ) (t : qelmFieldLang.Term α) :
    ∃ p : Polynomial ℚ, ∀ c : ℚ, t.realize (fun i => (s i).eval c) = p.eval c := by
  induction t with
  | var i => exact ⟨s i, fun _ => rfl⟩
  | func f ts ih =>
    choose p hp using ih
    cases f with
    | zero => exact ⟨0, fun c => (Polynomial.eval_zero (x := c)).symm⟩
    | one => exact ⟨1, fun c => (Polynomial.eval_one (x := c)).symm⟩
    | neg =>
      refine ⟨-p 0, fun c => ?_⟩
      rw [Polynomial.eval_neg, ← hp]
      rfl
    | add =>
      refine ⟨p 0 + p 1, fun c => ?_⟩
      rw [Polynomial.eval_add, ← hp, ← hp]
      rfl
    | mul =>
      refine ⟨p 0 * p 1, fun c => ?_⟩
      rw [Polynomial.eval_mul, ← hp, ← hp]
      rfl

/-- The sign of a polynomial is the same for all large arguments. -/
theorem qelm_polynomial_sign (p : Polynomial ℚ) :
    (∀ᶠ t in atTop, p.eval t = 0) ∨ (∀ᶠ t in atTop, 0 < p.eval t) ∨
      ∀ᶠ t in atTop, p.eval t < 0 := by
  obtain hd | hd := le_or_gt p.degree 0
  · rw [Polynomial.eq_C_of_degree_le_zero hd]
    simp only [Polynomial.eval_C]
    obtain h | h | h := lt_trichotomy (p.coeff 0) 0
    · exact Or.inr (Or.inr (Eventually.of_forall fun _ => h))
    · exact Or.inl (Eventually.of_forall fun _ => h)
    · exact Or.inr (Or.inl (Eventually.of_forall fun _ => h))
  · obtain h | h := le_total 0 p.leadingCoeff
    · exact Or.inr (Or.inl
        ((p.tendsto_atTop_of_leadingCoeff_nonneg hd h).eventually_gt_atTop 0))
    · exact Or.inr (Or.inr
        ((p.tendsto_atBot_of_leadingCoeff_nonpos hd h).eventually_lt_atBot 0))

/-- If the variables are polynomials in `t`, the truth of a quantifier-free formula is the same for
all large `t`. -/
theorem qelm_field_eventually {α : Type*} {n : ℕ} {θ : qelmFieldLang.BoundedFormula α n}
    (hθ : θ.IsQF) (s : α → Polynomial ℚ) (r : Fin n → Polynomial ℚ) :
    (∀ᶠ t : ℚ in atTop, θ.Realize (fun i => (s i).eval t) fun i => (r i).eval t) ∨
      ∀ᶠ t : ℚ in atTop, ¬ θ.Realize (fun i => (s i).eval t) fun i => (r i).eval t := by
  have hterm : ∀ t : qelmFieldLang.Term (α ⊕ Fin n), ∃ p : Polynomial ℚ, ∀ c : ℚ,
      t.realize (Sum.elim (fun i => (s i).eval c) fun i => (r i).eval c) = p.eval c := fun t => by
    obtain ⟨p, hp⟩ := qelm_field_term (Sum.elim s r) t
    refine ⟨p, fun c => (congrArg (fun v => t.realize v) ?_).trans (hp c)⟩
    funext i
    cases i <;> rfl
  induction hθ with
  | falsum => exact Or.inr (Eventually.of_forall fun _ h => h)
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨p, hp⟩ := hterm t₁
      obtain ⟨q, hq⟩ := hterm t₂
      have h1 : ∀ c : ℚ, (t₁.bdEqual t₂).Realize (fun i => (s i).eval c)
          (fun i => (r i).eval c) ↔ (p - q).eval c = 0 := fun c => by
        rw [BoundedFormula.realize_bdEqual, hp, hq, Polynomial.eval_sub, sub_eq_zero]
      simp only [h1]
      obtain h | h | h := qelm_polynomial_sign (p - q)
      · exact Or.inl h
      · exact Or.inr (h.mono fun _ h => h.ne')
      · exact Or.inr (h.mono fun _ h => h.ne)
    | rel R ts =>
      cases R with
      | lt =>
        obtain ⟨p, hp⟩ := hterm (ts 0)
        obtain ⟨q, hq⟩ := hterm (ts 1)
        have h1 : ∀ c : ℚ, (Relations.boundedFormula (L := qelmFieldLang) QelmFieldRel.lt
            ts).Realize (fun i => (s i).eval c) (fun i => (r i).eval c) ↔
              0 < (q - p).eval c := fun c => by
          refine BoundedFormula.realize_rel.trans ?_
          rw [Polynomial.eval_sub, sub_pos, ← hp, ← hq]
          rfl
        simp only [h1]
        obtain h | h | h := qelm_polynomial_sign (q - p)
        · exact Or.inr (h.mono fun _ h => h.not_gt)
        · exact Or.inl h
        · exact Or.inr (h.mono fun _ h => h.not_gt)
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp]
    obtain h1 | h1 := ih₁
    · obtain h2 | h2 := ih₂
      · exact Or.inl (h2.mono fun _ h _ => h)
      · exact Or.inr ((h1.and h2).mono fun _ h h3 => h.2 (h3 h.1))
    · exact Or.inl (h1.mono fun _ h h3 => absurd h3 h)

/-- **No elimination over the rational numbers.** In the ordered field `(ℚ, +, -, ·, 0, 1, <)` no
formula without quantifiers, even with parameters, defines the set `S` of the pairs `(b, c)` such
that `x ^ 2 + b x + c = 0` has a solution.

In Lean: the formula `θ` has variables for `m` parameters and for `b` and `c`, and `a` is the
tuple of the parameters. -/
@[book "prop:qelm-rational-squares"]
theorem qelm_rational_squares :
    ¬ ∃ (m : ℕ) (a : Fin m → ℚ) (θ : qelmFieldLang.Formula (Fin m ⊕ Fin 2)),
      BoundedFormula.IsQF θ ∧
        ∀ b c : ℚ, θ.Realize (Sum.elim a ![b, c]) ↔ ∃ x : ℚ, x ^ 2 + b * x + c = 0 := by
  rintro ⟨m, a, θ, hθ, h⟩
  let s : Fin m ⊕ Fin 2 → Polynomial ℚ :=
    Sum.elim (fun i => Polynomial.C (a i)) ![0, -Polynomial.X]
  have h1 : ∀ t : ℚ, BoundedFormula.Realize θ (fun i => (s i).eval t)
      (fun i : Fin 0 => ((default : Fin 0 → Polynomial ℚ) i).eval t) ↔ ∃ x : ℚ, x ^ 2 = t := by
    intro t
    have h2 : (fun i => (s i).eval t) = Sum.elim a ![0, -t] := by
      funext i
      obtain i | i := i
      · exact Polynomial.eval_C
      · fin_cases i
        · exact Polynomial.eval_zero
        · exact (Polynomial.eval_neg _ _).trans (congrArg _ Polynomial.eval_X)
    have h4 : θ.Realize (Sum.elim a ![0, -t]) ↔ ∃ x : ℚ, x ^ 2 = t := by
      rw [h]
      refine exists_congr fun x => ?_
      rw [zero_mul, add_zero, ← sub_eq_add_neg, sub_eq_zero]
    rw [h2]
    exact (iff_of_eq (congrArg (BoundedFormula.Realize θ _) (Subsingleton.elim _ _))).trans h4
  obtain h2 | h2 := qelm_field_eventually hθ s default
  · obtain ⟨u, hu⟩ := eventually_atTop.1 h2
    obtain ⟨n, hn⟩ := exists_nat_ge (max u 1)
    have hn1 : (1 : ℚ) ≤ n := (le_max_right _ _).trans hn
    have hnu : u ≤ n := (le_max_left _ _).trans hn
    obtain ⟨x, hx⟩ := (h1 _).1 (hu (2 * (n : ℚ) ^ 2) (by nlinarith))
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    have h3 : (x / n) ^ 2 = 2 := by
      rw [div_pow, hx, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn0)]
    refine irrational_sqrt_two ⟨|x / n|, ?_⟩
    have h4 : ((x / n : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast h3
    rw [← h4, Real.sqrt_sq_eq_abs, Rat.cast_abs]
  · obtain ⟨u, hu⟩ := eventually_atTop.1 h2
    obtain ⟨n, hn⟩ := exists_nat_ge (max u 1)
    have hn1 : (1 : ℚ) ≤ n := (le_max_right _ _).trans hn
    have hnu : u ≤ n := (le_max_left _ _).trans hn
    exact hu ((n : ℚ) ^ 2) (by nlinarith) ((h1 _).2 ⟨n, rfl⟩)

end Math3.F8
