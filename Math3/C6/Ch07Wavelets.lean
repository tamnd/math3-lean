/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Math3.C6.Ch01LtiSystems

/-!
# C6 Chapter 7: Wavelets

The statements of Chapter 7 of C6 Signal Processing. A sequence is a function `ℤ → ℂ`, or `ℤ → α`
for an additive group `α` in the lifting scheme. The Haar functions are indicator functions on
`ℝ`, and the moments of a function are Bochner integrals.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Complex ComplexConjugate MeasureTheory

/-- One step of averages and differences: with `a k = (x (2k) + x (2k+1)) / √2` and
`d k = (x (2k) - x (2k+1)) / √2`, the energy is kept in each pair, and
`x (2k) = (a k + d k) / √2`, `x (2k+1) = (a k - d k) / √2`.

In Lean: the inverse formulas and `|a k|² + |d k|² = |x (2k)|² + |x (2k+1)|²` for each `k`.

Partial: The sums over `k`, the norms in `ℓ²`, and the unitary map are left out. -/
@[book "prop:wvlt-haar-step"]
theorem wvlt_haar_step (x : ℤ → ℂ) (k : ℤ) :
    let a := (x (2 * k) + x (2 * k + 1)) / Real.sqrt 2
    let d := (x (2 * k) - x (2 * k + 1)) / Real.sqrt 2
    ‖a‖ ^ 2 + ‖d‖ ^ 2 = ‖x (2 * k)‖ ^ 2 + ‖x (2 * k + 1)‖ ^ 2 ∧
      x (2 * k) = (a + d) / Real.sqrt 2 ∧ x (2 * k + 1) = (a - d) / Real.sqrt 2 := by
  intro a d
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [a, d, ← normSq_eq_norm_sq, map_div₀, normSq_ofReal,
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im]
    ring
  · simp only [a, d]
    rw [← add_div, div_div, ← pow_two, h2]
    ring
  · simp only [a, d]
    rw [← sub_div, div_div, ← pow_two, h2]
    ring

/-- The Haar wavelet `ψ = 1_{[0, 1/2)} - 1_{[1/2, 1)}`, with the scaling function
`φ = 1_{[0, 1)}` (`wvltHaarScaling`). The Haar functions are `wvltHaarFunction`. -/
@[book "def:wvlt-haar"]
noncomputable def wvltHaar : ℝ → ℝ :=
  (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 - (Set.Ico (1 / 2 : ℝ) 1).indicator 1

/-- The Haar scaling function `φ = 1_{[0, 1)}`. -/
noncomputable def wvltHaarScaling : ℝ → ℝ :=
  (Set.Ico (0 : ℝ) 1).indicator 1

/-- The Haar functions `ψ_{j,k} x = 2^{j/2} ψ (2^j x - k)`. -/
noncomputable def wvltHaarFunction (j k : ℤ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) / 2) * wvltHaar ((2 : ℝ) ^ j * x - k)

/-- A conjugate mirror filter: `m₀ = ĥ / √2` has `|m₀ ω|² + |m₀ (ω + π)|² = 1`.

In Lean: for `h ∈ ℓ¹`, where `ĥ` is the sum `ltisTransform h` and is continuous, so that the
condition holds for every `ω`.

Partial: The filters in `ℓ²` that are not in `ℓ¹` are left out. -/
@[book "def:wvlt-conjugate-mirror"]
def WvltConjugateMirror (h : LtisSignal) : Prop :=
  Summable (fun n => ‖h n‖) ∧ ∀ ω : ℝ,
    ‖ltisTransform h ω / Real.sqrt 2‖ ^ 2 + ‖ltisTransform h (ω + Real.pi) / Real.sqrt 2‖ ^ 2 = 1

/-- The function `ψ` with bounded support has `p` vanishing moments:
`∫ x, x^m ψ x = 0` for `m = 0, 1, …, p - 1`. -/
@[book "def:wvlt-vanishing-moments"]
def WvltVanishingMoments (p : ℕ) (ψ : ℝ → ℝ) : Prop :=
  Bornology.IsBounded (Function.support ψ) ∧ ∀ m < p, ∫ x, x ^ m * ψ x = 0

/-- One lifting step: `e k = x (2k)`, `o k = x (2k+1)`, `d = o - P e` and `s = e + U d`. The
result is the pair `(s, d)`. -/
def wvltLift {α : Type*} [AddCommGroup α] (P U : (ℤ → α) → ℤ → α) (x : ℤ → α) :
    (ℤ → α) × (ℤ → α) :=
  let e : ℤ → α := fun k => x (2 * k)
  let o : ℤ → α := fun k => x (2 * k + 1)
  (e + U (o - P e), o - P e)

/-- The inverse of the lifting step: `e = s - U d`, `o = d + P e`, and `x` is put together from
the even samples `e` and the odd samples `o`. -/
def wvltUnlift {α : Type*} [AddCommGroup α] (P U : (ℤ → α) → ℤ → α) (sd : (ℤ → α) × (ℤ → α)) :
    ℤ → α :=
  let e := sd.1 - U sd.2
  let o := sd.2 + P e
  fun n => if n % 2 = 0 then e (n / 2) else o (n / 2)

/-- Lifting: for any maps `P` and `U`, the map `x ↦ (s, d)` is one to one and onto, with the
inverse `e = s - U d`, `o = d + P e`.

In Lean: for sequences with values in any additive group `α`. With `α = ℤ` this is the case of
sequences of integers, for maps `P` and `U` of sequences of integers. -/
@[book "prop:wvlt-lifting"]
theorem wvlt_lifting {α : Type*} [AddCommGroup α] (P U : (ℤ → α) → ℤ → α) :
    Function.LeftInverse (wvltUnlift P U) (wvltLift P U) ∧
      Function.RightInverse (wvltUnlift P U) (wvltLift P U) := by
  refine ⟨fun x => funext fun n => ?_, fun sd => ?_⟩
  · simp only [wvltUnlift, wvltLift, add_sub_cancel_right, sub_add_cancel]
    split_ifs with h
    · congr 1
      omega
    · congr 1
      omega
  · obtain ⟨s, d⟩ := sd
    have he : (fun k => wvltUnlift P U (s, d) (2 * k)) = s - U d := by
      funext k
      simp only [wvltUnlift]
      rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]
    have ho : (fun k => wvltUnlift P U (s, d) (2 * k + 1)) = d + P (s - U d) := by
      funext k
      simp only [wvltUnlift]
      rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
    simp only [wvltLift, he, ho, add_sub_cancel_right, sub_add_cancel]

end Math3.C6
