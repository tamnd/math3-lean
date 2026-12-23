/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.F5.Ch05LambdaCalculus

/-!
# F5 Computability, Chapter 5: solutions

The solution of the Lean exercise of Chapter 5 of F5 Computability, stated in
`Math3.Exercises.F5.Ch05LambdaCalculus`. The proof here is complete.
-/

namespace Math3.Solutions.F5

open Math3.Exercises.F5

/-- The Church numeral of `n` applies `f` to `x` `n` times. -/
theorem churchOfNat_apply {α : Type} (n : ℕ) (f : α → α) (x : α) :
    Church.ofNat n f x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (Church.ofNat n f x) = f^[n + 1] x
    rw [ih, Function.iterate_succ_apply']

/-- Solution of the exercise `exr:lcalc-lean`. Both sides of `2 · 3 = 6` reduce to `λ f x. f^6 x`.
The numeral of `n` applies `f` `n` times, by `churchOfNat_apply`, and `f^[m] ∘ f^[n] = f^[m + n]`.
-/
@[book "exr:lcalc-lean"]
theorem lcalcLean : LcalcLean := by
  delta LcalcLean
  refine ⟨fun _ => rfl, fun α m n => ?_⟩
  funext f x
  change Church.ofNat m f (Church.ofNat n f x) = Church.ofNat (m + n) f x
  simp only [churchOfNat_apply, Function.iterate_add_apply]

end Math3.Solutions.F5
