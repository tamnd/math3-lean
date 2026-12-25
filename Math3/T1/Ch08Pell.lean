/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.Pell
import Math3.T1.Ch07ContinuedFractions

/-!
# T1 Chapter 8: Pell's Equation

The statements of Chapter 8 of T1 Elementary Number Theory. A solution `(x, y)` of
`x^2 - d y^2 = 1` is Mathlib's `Pell.Solution₁ d`, a unit `x + y √d` of norm `1` in `ℤ√d`. The
product of two solutions is the product in `ℤ√d`, so `ε^n` is the power in the group
`Pell.Solution₁ d`.

These statements are not stated here: `lem:pell-sizes`, `lem:pell-convergent`,
`lem:pell-norm-q`, `lem:pell-q-one`, `thm:pell-from-cf`, the chakravala step
`prop:pell-chakravala`, the negative Pell equation `thm:pell-negative` and
`prop:pell-general-classes`.
-/

namespace Math3.T1

open Pell

/-! ### The equation and its solutions -/

/-- Pell's equation `x^2 - d y^2 = 1`, to be solved in integers `x` and `y`. The book asks that
`d` is positive and not a square. -/
@[book "def:pell-equation"]
def IsPellSolutionBook (d x y : ℤ) : Prop :=
  x ^ 2 - d * y ^ 2 = 1

/-- The solutions of Pell's equation, as a group.

In Lean: Mathlib's `Pell.Solution₁ d`. -/
@[book "def:pell-equation"]
abbrev PellSolutionBook (d : ℤ) : Type :=
  Solution₁ d

/-- **Proposition (Brahmagupta's composition).**
`(x^2 - d y^2)(u^2 - d v^2) = (xu + dyv)^2 - d(xv + yu)^2`. -/
@[book "prop:pell-composition"]
theorem brahmagupta_composition (d x y u v : ℤ) :
    (x ^ 2 - d * y ^ 2) * (u ^ 2 - d * v ^ 2) =
      (x * u + d * y * v) ^ 2 - d * (x * v + y * u) ^ 2 := by
  ring

/-- **Theorem (Lagrange).** Pell's equation has a positive solution for every positive `d` that
is not a square.

In Lean: Mathlib's `Pell.Solution₁.exists_pos_of_not_isSquare`. -/
@[book "thm:pell-existence"]
theorem pell_existence {d : ℤ} (h₀ : 0 < d) (hd : ¬ IsSquare d) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsPellSolutionBook d x y := by
  obtain ⟨a, hx, hy⟩ := Solution₁.exists_pos_of_not_isSquare h₀ hd
  exact ⟨a.x, a.y, by omega, hy, a.prop⟩

/-- The fundamental solution is the positive solution with the least `y`.

In Lean: Mathlib's `Pell.IsFundamental`, the solution with `y > 0` and the least `x > 1`. For
positive solutions `x` grows with `y`, so the two agree. -/
@[book "def:pell-fundamental"]
abbrev IsFundamentalBook {d : ℤ} (a : Solution₁ d) : Prop :=
  IsFundamental a

/-- **Theorem (all solutions are powers).** Let `ε` be the fundamental solution. The integer
solutions of `x^2 - d y^2 = 1` are exactly the pairs `(x, y)` with `x + y √d = ±ε^n` for an
integer `n`. Different pairs `(±1, n)` give different solutions, and the positive solutions are
those with the sign `+` and `n ≥ 1`.

In Lean: from Mathlib's `Pell.IsFundamental.eq_zpow_or_neg_zpow`, `zpow_ne_neg_zpow`,
`y_strictMono` and `eq_pow_of_nonneg`. -/
@[book "thm:pell-all-solutions"]
theorem pell_all_solutions {d : ℤ} {ε : Solution₁ d} (h : IsFundamentalBook ε) :
    (∀ a : Solution₁ d, ∃ n : ℤ, a = ε ^ n ∨ a = -ε ^ n) ∧
      (∀ m n : ℤ, ε ^ m = ε ^ n ∨ -ε ^ m = -ε ^ n → m = n) ∧ (∀ m n : ℤ, ε ^ m ≠ -ε ^ n) ∧
      ∀ a : Solution₁ d, (0 < a.x ∧ 0 < a.y ↔ ∃ n : ℕ, 1 ≤ n ∧ a = ε ^ n) := by
  refine ⟨h.eq_zpow_or_neg_zpow, fun m n hmn => ?_, fun m n => h.zpow_ne_neg_zpow,
    fun a => ⟨fun ⟨hx, hy⟩ => ?_, ?_⟩⟩
  · rw [neg_inj, or_self] at hmn
    exact h.y_strictMono.injective (congrArg Solution₁.y hmn)
  · obtain ⟨n, rfl⟩ := h.eq_pow_of_nonneg hx hy.le
    refine ⟨n, ?_, rfl⟩
    rcases n with _ | n
    · simp at hy
    · omega
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨Solution₁.x_pow_pos h.x_pos _, Solution₁.y_pow_succ_pos h.x_pos h.2.1 _⟩

/-- **Proposition (the recurrence).** If `ε^n = x_n + y_n √d`, then
`x_{n+1} = x_1 x_n + d y_1 y_n` and `y_{n+1} = x_1 y_n + y_1 x_n`, and both sequences satisfy
`u_{n+1} = 2 x_1 u_n - u_{n-1}`.

In Lean: the second recurrence is written for `u_{n+2}`, with `n ≥ 0`. -/
@[book "prop:pell-recurrence"]
theorem pell_recurrence {d : ℤ} (ε : Solution₁ d) (n : ℕ) :
    (ε ^ (n + 1)).x = ε.x * (ε ^ n).x + d * (ε.y * (ε ^ n).y) ∧
      (ε ^ (n + 1)).y = ε.x * (ε ^ n).y + ε.y * (ε ^ n).x ∧
      (ε ^ (n + 2)).x = 2 * ε.x * (ε ^ (n + 1)).x - (ε ^ n).x ∧
      (ε ^ (n + 2)).y = 2 * ε.x * (ε ^ (n + 1)).y - (ε ^ n).y := by
  have h1 : ∀ m : ℕ, (ε ^ (m + 1)).x = ε.x * (ε ^ m).x + d * (ε.y * (ε ^ m).y) ∧
      (ε ^ (m + 1)).y = ε.x * (ε ^ m).y + ε.y * (ε ^ m).x := fun m => by
    rw [pow_succ']
    exact ⟨Solution₁.x_mul _ _, Solution₁.y_mul _ _⟩
  obtain ⟨hx1, hy1⟩ := h1 n
  obtain ⟨hx2, hy2⟩ := h1 (n + 1)
  have hp := ε.prop
  refine ⟨hx1, hy1, ?_, ?_⟩
  · rw [hx2, hx1, hy1]; linear_combination (-(ε ^ n).x) * hp
  · rw [hy2, hx1, hy1]; linear_combination (-(ε ^ n).y) * hp

end Math3.T1
