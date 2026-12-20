/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ZetaValues
import Math3.N5.Ch05Laurent

/-!
# N5 Chapter 6: The Residue Theorem

The statements of Chapter 6 of N5 Complex Analysis. The residue is the Laurent coefficient
`c₋₁` of Chapter 5, that is the circle integral of `f` divided by `2πi`. The upper half circle
`S_R` is the curve `circleMap 0 R` on `[0, π]`.

These statements are not stated here: the residues at simple poles `prop:res-simple-pole` and at
poles of higher order `prop:res-higher-pole`, the residue theorem `thm:res-residue-theorem`, the
sum of all residues `thm:res-sphere-sum`, the trigonometric integrals `prop:res-trigonometric`,
the integrals of rational functions `prop:res-rational`, Jordan's lemma `thm:res-jordan-lemma`,
the small half circle `lem:res-small-arc`, the Dirichlet integral `prop:res-dirichlet-integral`,
the beta integral `prop:res-keyhole`, the bound for the cotangent `lem:res-cot-bound`, the sums by
residues `thm:res-series-sum`, and the Fresnel integrals `prop:res-fresnel`.
-/

namespace Math3.N5

open Set Filter Topology MeasureTheory

/-! ### Residues -/

/-- The residue `Res(f, a)` is the Laurent coefficient `c₋₁` of `f` at `a`. For each `ρ` with
`0 < ρ < r` it is `(2πi)⁻¹ ∮_{C(a, ρ)} f(z) dz`, see `residueBook_eq`. -/
@[book "def:res-residue"]
noncomputable def residueBook (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) : ℂ :=
  laurentCoeffBook f a ρ (-1)

/-- The residue is the circle integral of `f` divided by `2πi`. -/
theorem residueBook_eq (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) :
    residueBook f a ρ = (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(a, ρ), f z := by
  rw [residueBook, laurentCoeffBook, neg_add_cancel]
  simp only [zpow_zero, div_one]

/-- The residue at `∞` of a function `f` holomorphic on `|z| > R` is
`Res(f, ∞) = -(2πi)⁻¹ ∮_{C(0, ρ)} f(z) dz` for `ρ > R`. -/
@[book "def:res-residue-infinity"]
noncomputable def residueInftyBook (f : ℂ → ℂ) (ρ : ℝ) : ℂ :=
  -((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, ρ), f z)

/-! ### Real integrals -/

/-- **Proposition (the integral over a large half circle).** Let `|f| ≤ M(R)` on the upper half
circle `S_R` for all large `R`, and let `R M(R) → 0` as `R → ∞`. Then `∫_{S_R} f(z) dz → 0`.

In Lean: the bound `|∫_{S_R} f| ≤ π R M(R)` with Mathlib's
`intervalIntegral.norm_integral_le_of_norm_le_const`. -/
@[book "prop:res-arc-estimate"]
theorem arc_estimate {f : ℂ → ℂ} {M : ℝ → ℝ}
    (hM : ∀ᶠ R in atTop, ∀ t ∈ Icc 0 Real.pi, ‖f (circleMap 0 R t)‖ ≤ M R)
    (hlim : Tendsto (fun R => R * M R) atTop (𝓝 0)) :
    Tendsto (fun R => contourIntegralBook f (circleMap 0 R) 0 Real.pi) atTop (𝓝 0) := by
  have hb : ∀ᶠ R in atTop,
      ‖contourIntegralBook f (circleMap 0 R) 0 Real.pi‖ ≤ Real.pi * (R * M R) := by
    filter_upwards [hM, eventually_ge_atTop 0] with R hR hR0
    unfold contourIntegralBook
    calc ‖∫ t in (0 : ℝ)..Real.pi, deriv (circleMap 0 R) t • f (circleMap 0 R t)‖
        ≤ R * M R * |Real.pi - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          rw [uIoc_of_le Real.pi_pos.le] at ht
          rw [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, Complex.norm_I,
            mul_one, abs_of_nonneg hR0]
          exact mul_le_mul_of_nonneg_left (hR t (Ioc_subset_Icc_self ht)) hR0
      _ = Real.pi * (R * M R) := by
          rw [sub_zero, abs_of_pos Real.pi_pos]
          ring
  have hl : Tendsto (fun R => Real.pi * (R * M R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul Real.pi
  exact squeeze_zero_norm' hb hl

/-- A function `f` on `ℝ` has the principal value `I` on `ℝ` when `∫_{-R}^{R} f(x) dx → I` as
`R → ∞`. The principal value at a point `c` is `HasPrincipalValueAtBook`. -/
@[book "def:res-principal-value"]
def HasPrincipalValueBook (f : ℝ → ℂ) (I : ℂ) : Prop :=
  Tendsto (fun R => ∫ x in -R..R, f x) atTop (𝓝 I)

/-- A function `f` on `[a, b]` has the principal value `I` at `c ∈ (a, b)` when
`∫_a^{c - ε} f + ∫_{c + ε}^b f → I` as `ε → 0⁺`. -/
def HasPrincipalValueAtBook (f : ℝ → ℂ) (a b c : ℝ) (I : ℂ) : Prop :=
  Tendsto (fun ε => (∫ x in a..c - ε, f x) + ∫ x in c + ε..b, f x) (𝓝[>] 0) (𝓝 I)

/-- **Proposition (the Fourier transform of the Gaussian).** For each real `ξ`,
`∫ e^{-x²} e^{-iξx} dx = √π e^{-ξ²/4}`.

In Lean: Mathlib's `fourierIntegral_gaussian` with `b = 1` and `t = -ξ`. -/
@[book "prop:res-gaussian-fourier"]
theorem gaussian_fourier (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-Complex.I * ξ * x) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(ξ : ℂ) ^ 2 / 4) := by
  have h := fourierIntegral_gaussian (b := 1) (by simp) (-(ξ : ℂ))
  have hs : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  calc (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-Complex.I * ξ * x))
      = ∫ x : ℝ, Complex.exp (Complex.I * -(ξ : ℂ) * x) * Complex.exp (-1 * (x : ℂ) ^ 2) := by
        congr 1
        funext x
        rw [mul_comm]
        congr 2 <;> ring
    _ = _ := by
        rw [h, hs]
        congr 2
        ring

/-- **Proposition (the sum of the reciprocal squares).** `∑_{n ≥ 1} 1 / n² = π² / 6`.

In Lean: Mathlib's `hasSum_zeta_two`. The sum runs over all `n : ℕ`, and the term `n = 0` is
`1 / 0 = 0` in Lean. -/
@[book "prop:res-basel"]
theorem basel : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
  hasSum_zeta_two

end Math3.N5
