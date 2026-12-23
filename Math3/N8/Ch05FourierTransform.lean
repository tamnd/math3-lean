/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Math3.Core

/-!
# N8 Chapter 5: The Fourier transform

The statements of Chapter 5 of N8 Fourier Analysis. The space `ℝⁿ` is a finite dimensional real
inner product space `V` with its Lebesgue measure `volume`, and `x · ξ` is the inner product
`⟪x, ξ⟫`. The Fourier transform of `f : V → ℂ` is Mathlib's `𝓕 f`, which is the integral of the
book for every `f` (it is `0` when `f` is not integrable), and `𝓕⁻ g` is the inverse transform.
The Schwartz space is Mathlib's `𝓢(V, ℂ)`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex MeasureTheory Filter Topology
open scoped Real ComplexConjugate FourierTransform RealInnerProductSpace SchwartzMap ContDiff
  ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The transform of an integrable function -/

/-- The Fourier transform `f̂(ξ) = ∫ f(x) e^{-2πi x · ξ} dx`.

In Lean: it is Mathlib's `𝓕 f`, by `ftr_fourier_transform_eq`. -/
@[book "def:ftr-fourier-transform"]
noncomputable def ftrFourierTransform (f : V → ℂ) (ξ : V) : ℂ :=
  ∫ x, f x * cexp (↑(-2 * π * ⟪x, ξ⟫) * I)

theorem ftr_fourier_transform_eq (f : V → ℂ) : ftrFourierTransform f = 𝓕 f := by
  ext ξ
  rw [ftrFourierTransform, Real.fourier_eq']
  congr 1
  ext x
  rw [smul_eq_mul, mul_comm]

/-- The Riemann-Lebesgue lemma: for `f ∈ L¹`, `|f̂(ξ)| ≤ ‖f‖₁`, `f̂` is continuous and
`f̂(ξ) → 0` as `|ξ| → ∞`.

Partial: The uniform continuity of `f̂` is left out, only its continuity is there. -/
@[book "thm:ftr-riemann-lebesgue"]
theorem ftr_riemann_lebesgue {f : V → ℂ} (hf : Integrable f) :
    (∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖) ∧ Continuous (𝓕 f) ∧
      Tendsto (𝓕 f) (cocompact V) (𝓝 0) :=
  ⟨Real.norm_fourier_le_integral_norm f,
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf,
    tendsto_integral_exp_inner_smul_cocompact f⟩

/-- Translation, modulation, reflection and conjugation: the transform of `f(x - h)` is
`e^{-2πi h · ξ} f̂(ξ)`, that of `e^{2πi x · η} f(x)` is `f̂(ξ - η)`, that of `f(-x)` is `f̂(-ξ)`
and that of `conj f` is `conj (f̂(-ξ))`.

Partial: The transform of `f(Ax)` for an invertible matrix `A`, and so of the dilations `f(δx)`, is
left out. -/
@[book "prop:ftr-rules"]
theorem ftr_rules (f : V → ℂ) (h η ξ : V) :
    𝓕 (fun x => f (x - h)) ξ = cexp (↑(-2 * π * ⟪h, ξ⟫) * I) * 𝓕 f ξ ∧
    𝓕 (fun x => cexp (↑(2 * π * ⟪x, η⟫) * I) * f x) ξ = 𝓕 f (ξ - η) ∧
    𝓕 (fun x => f (-x)) ξ = 𝓕 f (-ξ) ∧
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Real.fourier_eq', smul_eq_mul]
    rw [← integral_add_right_eq_self _ h, ← integral_const_mul]
    congr 1
    ext x
    rw [add_sub_cancel_right, inner_add_left, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp only [Real.fourier_eq', smul_eq_mul]
    congr 1
    ext x
    rw [← mul_assoc, ← Complex.exp_add, inner_sub_right]
    congr 2
    push_cast
    ring
  · exact Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) f ξ
  · simp only [Real.fourier_eq', smul_eq_mul]
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_right]
    congr 2
    push_cast
    ring

/-- If `f` is radial, that is `f(x)` depends only on `|x|`, then `f̂` is radial. -/
@[book "prop:ftr-radial"]
theorem ftr_radial (f : V → ℂ) (hf : ∀ x y : V, ‖x‖ = ‖y‖ → f x = f y) (ξ η : V)
    (h : ‖ξ‖ = ‖η‖) : 𝓕 f ξ = 𝓕 f η := by
  have hA : Submodule.reflection (ℝ ∙ (ξ - η))ᗮ ξ = η := Submodule.reflection_sub h
  have hfR : f ∘ Submodule.reflection (ℝ ∙ (ξ - η))ᗮ = f :=
    funext fun x => hf _ _ (LinearIsometryEquiv.norm_map _ x)
  rw [← hA, ← Real.fourier_comp_linearIsometry, hfR]

/-- The convolution theorem: for `f, g ∈ L¹`, the transform of `f * g` is `f̂ ĝ`. -/
@[book "thm:ftr-convolution"]
theorem ftr_convolution {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 (convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) ξ = 𝓕 f ξ * 𝓕 g ξ :=
  Real.fourier_mul_convolution_eq hf hg ξ

/-- Derivatives and moments on the line: if `f` and `f'` are integrable then the transform of `f'`
is `2πiξ f̂(ξ)`, and if `x f(x)` is integrable then `f̂` has the derivative the transform of
`-2πix f(x)`.

Partial: The case of `ℝⁿ` with `n > 1` and the partial derivatives is left out. -/
@[book "prop:ftr-derivative"]
theorem ftr_derivative {f : ℝ → ℂ} (hf : Integrable f) :
    (Differentiable ℝ f → Integrable (deriv f) →
      ∀ ξ : ℝ, 𝓕 (deriv f) ξ = 2 * π * I * ξ * 𝓕 f ξ) ∧
    (Integrable (fun x : ℝ => x * f x) →
      ∀ ξ : ℝ, HasDerivAt (𝓕 f) (𝓕 (fun x : ℝ => -2 * π * I * x * f x) ξ) ξ) := by
  refine ⟨fun hd hd' ξ => ?_, fun hx ξ => ?_⟩
  · simpa only [smul_eq_mul] using congrFun (Real.fourier_deriv hf hd hd') ξ
  · have hx' : Integrable (fun x : ℝ => x • f x) := by
      simpa only [Complex.real_smul] using hx
    simpa only [smul_eq_mul] using Real.hasDerivAt_fourier hf hx' ξ

/-- The Gaussian `e^{-πx²}` on the line is its own transform, and on `ℝⁿ` the transform of
`e^{-πδ|x|²}` is `δ^{-n/2} e^{-π|ξ|²/δ}`, with `n` the dimension of `V`. -/
@[book "thm:ftr-gaussian"]
theorem ftr_gaussian :
    (𝓕 fun x : ℝ => cexp (-π * x ^ 2)) = (fun ξ : ℝ => cexp (-π * ξ ^ 2)) ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ ξ : V, 𝓕 (fun x : V => cexp (-π * δ * ‖x‖ ^ 2)) ξ =
      ((δ : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ))⁻¹ * cexp (-π * ‖ξ‖ ^ 2 / δ) := by
  refine ⟨?_, fun {δ} hδ ξ => ?_⟩
  · simpa using fourier_gaussian_pi (b := 1) (by simp)
  · have hb : 0 < ((π : ℂ) * δ).re := by
      rw [← ofReal_mul, ofReal_re]
      positivity
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
    have e1 : (fun x : V => cexp (-π * δ * ‖x‖ ^ 2)) =
        fun x : V => cexp (-((π : ℂ) * δ) * ‖x‖ ^ 2) := by
      ext x
      congr 1
      ring
    have h1 : ((π : ℂ) / (π * δ)) ^ (Module.finrank ℝ V / 2 : ℂ) =
        ((δ : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ))⁻¹ := by
      rw [div_mul_eq_div_div, div_self hπ, one_div, Complex.inv_cpow _ _ (by
        rw [arg_ofReal_of_nonneg hδ.le]
        exact Real.pi_pos.ne)]
    have h2 : -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (π * δ) = -π * (‖ξ‖ : ℂ) ^ 2 / δ := by
      rw [div_eq_div_iff (mul_ne_zero hπ hδ') hδ']
      ring
    rw [e1, fourier_gaussian_innerProductSpace hb ξ, h1, h2]

/-! ### The Schwartz space -/

/-- A rapidly decreasing function: `f` is smooth and `|x|^k |D^n f(x)|` is bounded for all `k` and
`n`. These are the functions of Mathlib's Schwartz space `𝓢(V, ℂ)`, by
`ftr_rapidly_decreasing_iff`.

The bounds use the norm `|x|^k` and the full derivative `D^n f` of order `n` in place of the
monomials `x^α` and the partial derivatives `∂^β`; they give the same functions and the same
topology. The convergence in `𝓢` is the topology of Mathlib's `𝓢(V, ℂ)`. -/
@[book "def:ftr-schwartz"]
def FtrRapidlyDecreasing (f : V → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k n : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ftr_rapidly_decreasing_iff (f : V → ℂ) :
    FtrRapidlyDecreasing f ↔ ∃ g : 𝓢(V, ℂ), ⇑g = f :=
  ⟨fun h => ⟨⟨f, h.1, h.2⟩, rfl⟩, by
    rintro ⟨g, rfl⟩
    exact ⟨g.smooth', g.decay'⟩⟩

/-- The transform keeps the Schwartz space: `f ↦ f̂` is a continuous linear map of `𝓢` into
itself.

Partial: The formula for `ξ^α ∂^β f̂` is left out. -/
@[book "thm:ftr-schwartz-invariant"]
theorem ftr_schwartz_invariant :
    ∃ T : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ), ∀ f : 𝓢(V, ℂ), ⇑(T f) = 𝓕 (f : V → ℂ) :=
  ⟨SchwartzMap.fourierTransformCLM ℂ, fun _ => rfl⟩

/-- For `1 ≤ p < ∞` the Schwartz space is dense in `Lᵖ`: the map `𝓢 → Lᵖ` has a dense range.

Partial: The density of `C_c^∞` is left out. -/
@[book "prop:ftr-schwartz-dense"]
theorem ftr_schwartz_dense {p : ℝ≥0∞} (hp : p ≠ ⊤) [Fact (1 ≤ p)] :
    DenseRange (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure V)) :=
  SchwartzMap.denseRange_toLpCLM hp

/-! ### Inversion -/

/-- The inverse transform `ǧ(x) = ∫ g(ξ) e^{2πi x · ξ} dξ`.

In Lean: it is Mathlib's `𝓕⁻ g`, by `ftr_inverse_eq`. -/
@[book "def:ftr-inverse"]
noncomputable def ftrInverse (g : V → ℂ) (x : V) : ℂ :=
  ∫ ξ, g ξ * cexp (↑(2 * π * ⟪ξ, x⟫) * I)

theorem ftr_inverse_eq (g : V → ℂ) : ftrInverse g = 𝓕⁻ g := by
  ext x
  rw [ftrInverse, Real.fourierInv_eq']
  congr 1
  ext ξ
  rw [smul_eq_mul, mul_comm]

/-- The multiplication formula `∫ f̂ g = ∫ f ĝ` for `f, g ∈ L¹`. -/
@[book "thm:ftr-multiplication"]
theorem ftr_multiplication {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ y, 𝓕 f y * g y = ∫ x, f x * 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V) (μ := volume)
    (ν := volume) Real.continuous_fourierChar continuous_inner hf hg
  rw [flip_innerₗ] at h
  simp only [smul_eq_mul] at h
  exact h

/-- Fourier inversion: on the Schwartz space `𝓕⁻ (𝓕 f) = f`, and `𝓕` is a bijection of `𝓢` onto
itself with the inverse `𝓕⁻`; for `f ∈ L¹` with `f̂ ∈ L¹`, `𝓕⁻ f̂ = f` at each point where `f` is
continuous.

The continuity of the two maps of `𝓢` is `ftr_schwartz_invariant`.

Partial: The equality almost everywhere for `f, f̂ ∈ L¹` is left out. -/
@[book "thm:ftr-inversion"]
theorem ftr_inversion :
    (∀ f : 𝓢(V, ℂ), 𝓕⁻ (𝓕 (f : V → ℂ)) = f) ∧
    Function.Bijective (fun f : 𝓢(V, ℂ) => 𝓕 f) ∧
    (∀ {f : V → ℂ}, Integrable f → Integrable (𝓕 f) → ∀ x, ContinuousAt f x →
      𝓕⁻ (𝓕 f) x = f x) :=
  ⟨fun f => f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable,
    (FourierTransform.fourierEquiv ℂ 𝓢(V, ℂ)).bijective,
    fun hf hf' _ hx => hf.fourierInv_fourier_eq hf' hx⟩

end Math3.N8
