/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch10PositiveCharacteristic

/-!
# T5 Local Fields, Chapter 10: solutions

The solution of the Lean exercise of Chapter 10 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch10PositiveCharacteristic`. The proof here is complete.
-/

open MvPolynomial

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lpos-lean`.
The zero vector is a zero of the form. If it were the only zero, the number of zeros would
be 1, but by `char_dvd_card_solutions` the characteristic divides it. -/
@[book "exr:lpos-lean"]
theorem lposLean : LposLean := by
  delta LposLean
  classical
  intro K _ _ d n hd hn f hf
  have := Fintype.ofFinite K
  by_contra hcon
  push Not at hcon
  by_cases hf0 : f = 0
  · refine hcon (fun _ => 1) (fun h => ?_) (by simp [hf0])
    have := congrFun h ⟨0, by omega⟩
    simp at this
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have hdeg : f.totalDegree < Fintype.card (Fin n) := by
    rw [hf.totalDegree hf0, Fintype.card_fin]
    exact hn
  have hdvd := char_dvd_card_solutions (ringChar K) hdeg
  have h1 : Fintype.card { x : Fin n → K // eval x f = 0 } = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, ?_⟩, ?_⟩
    · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      exact hf.coeff_eq_zero (by simpa using (show (0 : ℕ) ≠ d by omega))
    · rintro ⟨y, hy⟩
      rw [Subtype.mk.injEq]
      by_contra hne
      exact hcon y hne hy
  rw [h1] at hdvd
  exact hp.ne_one (Nat.dvd_one.mp hdvd)

end Math3.Solutions.T5
