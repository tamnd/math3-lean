/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.T5.Ch04CompleteDvrs

/-!
# T5 Local Fields, Chapter 4: solutions

The solution of the Lean exercise of Chapter 4 of T5 Local Fields, stated in
`Math3.Exercises.T5.Ch04CompleteDvrs`. The proof here is complete.
-/

namespace Math3.Solutions.T5

open Math3.Exercises.T5

/-- Solution of the exercise `exr:lcdv-lean-dvr`.
The unit is `PadicInt.unitCoeff`, and `p` is irreducible, so the factorization gives a
discrete valuation ring. -/
@[book "exr:lcdv-lean-dvr"]
theorem lcdvLeanDvr : LcdvLeanDvr := by
  delta LcdvLeanDvr
  intro p _
  have h : ∀ x : ℤ_[p], x ≠ 0 → ∃ (u : ℤ_[p]ˣ) (n : ℕ), x = u * (p : ℤ_[p]) ^ n :=
    fun x hx => ⟨PadicInt.unitCoeff hx, x.valuation, PadicInt.unitCoeff_spec hx⟩
  refine ⟨h, IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p, PadicInt.irreducible_p, fun {x} hx => ?_⟩⟩
  obtain ⟨u, n, hu⟩ := h x hx
  exact ⟨n, u, by rw [hu, mul_comm]⟩

end Math3.Solutions.T5
