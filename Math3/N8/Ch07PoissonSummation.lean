/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Math3.Core

/-!
# N8 Chapter 7: Poisson summation

The statements of Chapter 7 of N8 Fourier Analysis. The Fourier transform of `f : ℝ → ℂ` is
Mathlib's `𝓕 f`, and `L²(ℝ)` is Mathlib's `Lp ℂ 2 volume` with the transform `𝓕` of Chapter 6.
A sum `∑_{n ∈ ℤ}` is Mathlib's `∑' n : ℤ`, which is `0` when the series is not summable.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform SchwartzMap RealInnerProductSpace

/-! ### Periodization and the summation formula -/

/-- The periodization `f_per(x) = ∑_{n ∈ ℤ} f(x + n)` of a function on the line. The value is
`0` at the points where the series is not summable. -/
@[book "def:psum-periodization"]
noncomputable def psumPeriodization (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, f (x + n)

/-- The Poisson summation formula `∑_n f(x + n) = ∑_k f̂(k) e^{2πikx}`, for a continuous `f` such
that `f` and `f̂` are `O(|x|^{-b})` at infinity for some `b > 1`, and for every Schwartz function.

For a continuous `f` the bound `O(|x|^{-b})` at infinity is the bound `C (1 + |x|)^{-1-δ}` of the
book, with `b = 1 + δ`.

Partial: The absolute convergence of the two series is left out. -/
@[book "thm:psum-poisson"]
theorem psum_poisson :
    (∀ {f : ℝ → ℂ}, Continuous f → ∀ {b : ℝ}, 1 < b →
      f =O[cocompact ℝ] (fun x => |x| ^ (-b)) → 𝓕 f =O[cocompact ℝ] (fun x => |x| ^ (-b)) →
      ∀ x : ℝ, ∑' n : ℤ, f (x + n) = ∑' k : ℤ, 𝓕 f k * cexp (2 * π * I * k * x)) ∧
    (∀ (f : 𝓢(ℝ, ℂ)) (x : ℝ),
      ∑' n : ℤ, f (x + n) = ∑' k : ℤ, 𝓕 f k * cexp (2 * π * I * k * x)) := by
  refine ⟨fun hf b hb h1 h2 x => ?_, fun f x => ?_⟩
  · rw [Real.tsum_eq_tsum_fourier_of_rpow_decay hf hb h1 h2 x]
    refine tsum_congr fun k => ?_
    rw [fourier_coe_apply, ofReal_one, div_one]
  · rw [SchwartzMap.tsum_eq_tsum_fourier f x]
    refine tsum_congr fun k => ?_
    rw [fourier_coe_apply, ofReal_one, div_one]

/-! ### Theta functions -/

/-- The theta function `ϑ(t) = ∑_{n ∈ ℤ} e^{-πn²t}`. -/
noncomputable def psumTheta (t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-π * n ^ 2 * t)

/-- The transformation law `ϑ(1/t) = √t ϑ(t)` of the theta function `psumTheta`. -/
@[book "thm:psum-theta"]
theorem psum_theta {t : ℝ} (ht : 0 < t) : psumTheta (1 / t) = Real.sqrt t * psumTheta t := by
  have h := Real.tsum_exp_neg_mul_int_sq (one_div_pos.mpr ht)
  have e1 : (fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * (1 / t))) =
      fun n : ℤ => Real.exp (-π * (1 / t) * (n : ℝ) ^ 2) := by
    ext n
    congr 1
    ring
  have e2 : (fun n : ℤ => Real.exp (-π / (1 / t) * (n : ℝ) ^ 2)) =
      fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * t) := by
    ext n
    congr 1
    rw [div_div_eq_mul_div, div_one]
    ring
  have e3 : (1 : ℝ) / (1 / t) ^ (1 / 2 : ℝ) = Real.sqrt t := by
    rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow, one_div_one_div, Real.sqrt_eq_rpow]
  rw [psumTheta, psumTheta, e1, h, e2, e3]

/-- The transformation law in two variables: for `x ∈ ℂ` and `Re z > 0`,
`∑_n e^{-πz(x + n)²} = z^{-1/2} ∑_k e^{-πk²/z} e^{2πikx}`, with the principal square root.

Partial: The form of the law with the function `ϑ(x, z)` is left out. -/
@[book "prop:psum-theta-two"]
theorem psum_theta_two {z : ℂ} (hz : 0 < z.re) (x : ℂ) :
    ∑' n : ℤ, cexp (-π * z * (x + n) ^ 2) =
      1 / z ^ (1 / 2 : ℂ) * ∑' k : ℤ, cexp (-π * k ^ 2 / z) * cexp (2 * π * I * k * x) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have harg : z.arg ≠ π := by
    intro h
    have := (Complex.arg_eq_pi_iff.mp h).1
    linarith
  have ha : 0 < (z⁻¹).re := by
    rw [inv_re]
    exact div_pos hz (normSq_pos.mpr hz0)
  have hc : z ^ (1 / 2 : ℂ) ≠ 0 := fun h => hz0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have h := Complex.tsum_exp_neg_quadratic ha (I * x)
  have hI : I * (I * x) = -x := by
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  have e1 : (fun k : ℤ => cexp (-π * k ^ 2 / z) * cexp (2 * π * I * k * x)) =
      fun k : ℤ => cexp (-π * z⁻¹ * k ^ 2 + 2 * π * (I * x) * k) := by
    ext k
    rw [← Complex.exp_add]
    congr 1
    ring
  have e2 : (fun n : ℤ => cexp (-π / z⁻¹ * (n + I * (I * x)) ^ 2)) =
      fun n : ℤ => cexp (-π * z * (x + ((-n : ℤ) : ℂ)) ^ 2) := by
    ext n
    congr 1
    rw [hI, div_inv_eq_mul]
    push_cast
    ring
  have hconst : 1 / z ^ (1 / 2 : ℂ) * (1 / z⁻¹ ^ (1 / 2 : ℂ)) = 1 := by
    rw [Complex.inv_cpow _ _ harg, div_inv_eq_mul, one_mul, one_div_mul_cancel hc]
  rw [e1, h, e2, ← mul_assoc, hconst, one_mul]
  exact ((Equiv.neg ℤ).tsum_eq fun n : ℤ => cexp (-π * z * (x + n) ^ 2)).symm

/-! ### Lattices and sampling -/

/-- The dual lattice `L* = {w : w · v ∈ ℤ for all v ∈ L}` of a lattice `L` in `V`. -/
@[book "def:psum-lattice-dual"]
def psumLatticeDual {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Submodule ℤ V) : Set V :=
  {w | ∀ v ∈ L, ∃ k : ℤ, ⟪w, v⟫ = k}

/-- A function `f ∈ L²(ℝ)` is band-limited to `[-W/2, W/2]` if `f̂(ξ) = 0` for almost every `ξ`
with `|ξ| > W/2`. Its Nyquist rate is `psumNyquistRate f`. -/
@[book "def:psum-band-limited"]
def PsumBandLimited (W : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ξ ∂volume, W / 2 < |ξ| → (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0

/-- The Nyquist rate of `f ∈ L²(ℝ)`, the least `W ≥ 0` such that `f` is band-limited to
`[-W/2, W/2]`. It is `0` when there is no such `W`. -/
noncomputable def psumNyquistRate (f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  sInf {W | 0 ≤ W ∧ PsumBandLimited W f}

end Math3.N8
