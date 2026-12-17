/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Math3.Core

/-!
# D11 Chapter 10: combinatorial geometry

This module states and proves a result of Chapter 10 of the volume D11.

* A lattice point `(a, b) ≠ (0, 0)` is visible from the origin exactly when `gcd(a, b) = 1`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D11

/-! ### Lattice points -/

/-- The lattice point `(a, b)` is visible from the origin when no lattice point `(x, y)` lies on
the open segment from the origin to `(a, b)`, that is, `(x, y) = t (a, b)` with `0 < t < 1`. -/
def CgeoVisible (a b : ℤ) : Prop :=
  ∀ x y : ℤ, ∀ t : ℝ, 0 < t → t < 1 → (x : ℝ) = t * a → (y : ℝ) = t * b → False

/-- **Proposition (Visible lattice points).** A lattice point `(a, b) ≠ (0, 0)` is visible from
the origin exactly when `gcd(a, b) = 1`. -/
@[book "prop:cgeo-visible"]
theorem cgeo_visible (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : CgeoVisible a b ↔ Int.gcd a b = 1 := by
  constructor
  · intro hv
    by_contra hg
    set d := Int.gcd a b with hd
    have hd0 : d ≠ 0 := by
      rw [hd, Ne, Int.gcd_eq_zero_iff]
      tauto
    have hd1 : 1 < d := by omega
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (a := a) (b := b)
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right (a := a) (b := b)
    have hdR : (1 : ℝ) < d := by exact_mod_cast hd1
    have hdR' : (d : ℝ) ≠ 0 := by positivity
    refine hv a' b' (1 / d) (by positivity) ?_ ?_ ?_
    · rw [div_lt_one (by linarith)]
      exact hdR
    · rw [ha']
      push_cast
      rw [← mul_assoc, one_div_mul_cancel hdR', one_mul]
    · rw [hb']
      push_cast
      rw [← mul_assoc, one_div_mul_cancel hdR', one_mul]
  · intro hg x y t ht0 ht1 hx hy
    have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hg
    have hxy : x * b = y * a := by
      have : (x : ℝ) * b = y * a := by rw [hx, hy]; ring
      exact_mod_cast this
    have key : ∃ k : ℤ, t = k := by
      rcases hab with ha | hb
      · obtain ⟨k, hk⟩ : a ∣ x := hcop.dvd_of_dvd_mul_right ⟨y, by rw [hxy]; ring⟩
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
        refine ⟨k, mul_right_cancel₀ haR ?_⟩
        rw [← hx, hk]
        push_cast
        ring
      · obtain ⟨k, hk⟩ : b ∣ y := hcop.symm.dvd_of_dvd_mul_right ⟨x, by rw [← hxy]; ring⟩
        have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
        refine ⟨k, mul_right_cancel₀ hbR ?_⟩
        rw [← hy, hk]
        push_cast
        ring
    obtain ⟨k, rfl⟩ := key
    have h0 : (0 : ℤ) < k := by exact_mod_cast ht0
    have h1 : k < 1 := by exact_mod_cast ht1
    omega

end Math3.D11
