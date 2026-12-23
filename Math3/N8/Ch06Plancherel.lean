/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Math3.Core

/-!
# N8 Chapter 6: Plancherel's theorem

The statements of Chapter 6 of N8 Fourier Analysis. As in Chapter 5, `ℝⁿ` is a finite dimensional
real inner product space `V` with its Lebesgue measure. The space `L²(V)` is Mathlib's
`Lp ℂ 2 volume`, written `Lp (α := V) ℂ 2`, and Mathlib's Fourier transform `𝓕` on it is the
Fourier-Plancherel transform of the book.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex MeasureTheory Filter
open scoped Real ComplexConjugate FourierTransform SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Plancherel's theorem -/

/-- Plancherel's theorem on the Schwartz space: `∫ conj f̂ ĝ = ∫ conj f g`, and so
`‖f̂‖₂ = ‖f‖₂`. -/
@[book "thm:plch-schwartz"]
theorem plch_schwartz (f g : 𝓢(V, ℂ)) :
    ∫ ξ, conj (𝓕 f ξ) * 𝓕 g ξ = ∫ x, conj (f x) * g x ∧
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  refine ⟨?_, SchwartzMap.integral_norm_sq_fourier f⟩
  simpa only [RCLike.inner_apply'] using SchwartzMap.integral_inner_fourier_fourier f g

/-- The Fourier-Plancherel transform `ℱ : L² → L²`, the continuous map with `ℱ f = f̂` for `f` in
the Schwartz space, by `plch_transform_schwartz`. It is a linear isometry onto `L²`. -/
@[book "def:plch-transform-l2"]
noncomputable def plchTransform : Lp (α := V) ℂ 2 ≃ₗᵢ[ℂ] Lp (α := V) ℂ 2 :=
  Lp.fourierTransformₗᵢ V ℂ

theorem plch_transform_schwartz (f : 𝓢(V, ℂ)) :
    plchTransform (f.toLp 2) = (𝓕 f).toLp 2 :=
  SchwartzMap.toLp_fourier_eq f

/-- Plancherel's theorem: `ℱ` is a linear map of `L²` onto itself with `⟪ℱ f, ℱ g⟫ = ⟪f, g⟫` and
`‖ℱ f‖₂ = ‖f‖₂`, and its inverse extends `g ↦ ǧ` from the Schwartz space.

Partial: That `ℱ f = f̂` almost everywhere for `f ∈ L¹ ∩ L²` is left out. -/
@[book "thm:plch-plancherel"]
theorem plch_plancherel :
    Function.Surjective (plchTransform (V := V)) ∧
    (∀ f g : Lp (α := V) ℂ 2, inner ℂ (plchTransform f) (plchTransform g) = inner ℂ f g) ∧
    (∀ f : Lp (α := V) ℂ 2, ‖plchTransform f‖ = ‖f‖) ∧
    (∀ f : 𝓢(V, ℂ), plchTransform.symm (f.toLp 2) = (𝓕⁻ f).toLp 2) :=
  ⟨plchTransform.surjective, fun f g => LinearIsometryEquiv.inner_map_map plchTransform f g,
    plchTransform.norm_map,
    SchwartzMap.toLp_fourierInv_eq⟩

/-! ### Hermite functions -/

/-- The Hermite polynomial `H_n(y) = (-1)^n e^{y²} dⁿ/dyⁿ e^{-y²}`, by Rodrigues' formula. -/
noncomputable def plchHermitePoly (n : ℕ) (y : ℝ) : ℝ :=
  (-1) ^ n * Real.exp (y ^ 2) * iteratedDeriv n (fun y => Real.exp (-y ^ 2)) y

/-- The `n`-th Hermite function `h_n(x) = H_n(√(2π) x) e^{-πx²}`, with the Hermite polynomial
`plchHermitePoly n`. -/
@[book "def:plch-hermite"]
noncomputable def plchHermite (n : ℕ) (x : ℝ) : ℝ :=
  plchHermitePoly n (Real.sqrt (2 * π) * x) * Real.exp (-π * x ^ 2)

/-! ### The Hilbert transform -/

/-- The multiplier `m(ξ) = -i sgn(ξ)` of the Hilbert transform. -/
noncomputable def plchHilbertMultiplier (ξ : ℝ) : ℂ :=
  if 0 < ξ then -I else if ξ < 0 then I else 0

theorem plch_hilbert_multiplier_measurable : Measurable plchHilbertMultiplier :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem plch_hilbert_multiplier_norm_le (ξ : ℝ) : ‖plchHilbertMultiplier ξ‖ ≤ 1 := by
  unfold plchHilbertMultiplier
  split_ifs <;> simp

theorem plch_hilbert_memLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun ξ => plchHilbertMultiplier ξ * (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 := by
  refine (Lp.memLp (𝓕 f)).of_le ?_ (Eventually.of_forall fun ξ => ?_)
  · exact plch_hilbert_multiplier_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (plch_hilbert_multiplier_norm_le ξ)

/-- The Hilbert transform `H f = ℱ⁻¹ (m ℱ f)` of `f ∈ L²(ℝ)`, with `m(ξ) = -i sgn(ξ)`. -/
@[book "def:plch-hilbert"]
noncomputable def plchHilbert (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  𝓕⁻ (MemLp.toLp _ (plch_hilbert_memLp f))

end Math3.N8
