/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Math3.Exercises.G12.Ch12Lattices

/-!
# G12 Lie Groups, Chapter 12: solutions

The solution of the Lean exercise of Chapter 12 of G12 Lie Groups, stated in
`Math3.Exercises.G12.Ch12Lattices`. The proof here is complete.
-/

namespace Math3.Solutions.G12

open Math3.Exercises.G12

/-- `3` divides `x` and `y` if `x² + y² = 3z²`. -/
theorem three_dvd {x y z : ℤ} (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) :
    x % 3 = 0 ∧ y % 3 = 0 := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have h' : (x ^ 2 + y ^ 2) % 3 = 0 := by rw [h]; exact Int.mul_emod_right 3 _
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h' ⊢

/-- If `x² + y² = 3z²` and `|z| ≤ n`, then `z = 0`. -/
theorem descent (n : ℕ) :
    ∀ x y z : ℤ, z.natAbs ≤ n → x ^ 2 + y ^ 2 = 3 * z ^ 2 → z = 0 := by
  induction n with
  | zero => intro x y z hz _; omega
  | succ n ih =>
    intro x y z hz h
    obtain ⟨hx, hy⟩ := three_dvd h
    obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero hx
    obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero hy
    have hz3 : z % 3 = 0 := by
      have h2 : (z ^ 2) % 3 = 0 := by
        rw [show z ^ 2 = 3 * (a ^ 2 + b ^ 2) by linarith]; exact Int.mul_emod_right 3 _
      have hc : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hc with hc | hc | hc <;> simp [pow_two, Int.mul_emod, hc] at h2 ⊢
    obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero hz3
    have hc : c = 0 := ih a b c (by omega) (by linarith)
    omega

/-- Solution of the exercise `exr:mahl-lean`.
A square has the remainder `0` or `1` on division by `3`, so `three_dvd` finds that `3` divides
`x` and `y`. Then `3` divides `z` too, and `(x/3, y/3, z/3)` is a solution. An induction on a
bound `n` for `|z|`, in `descent`, shows that `z = 0`. What is left is `x² + y² = 0`. -/
@[book "exr:mahl-lean"]
theorem mahlLean : MahlLean := by
  delta MahlLean
  intro x y z h
  obtain rfl := descent z.natAbs x y z le_rfl h
  have hx : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hx, pow_eq_zero_iff two_ne_zero |>.mp hy, rfl⟩

end Math3.Solutions.G12
