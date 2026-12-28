/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Math3.P1.Ch09GeneratingFunctions

/-!
# P3 Chapter 6: Characteristic functions and their moments

This module states and proves results of Chapter 6 of the volume P3.

* The complex exponential, complex random variables, and the bound of the modulus of a mean.
* The characteristic function of a random variable and of a law, and its basic properties.
* Sums of independent variables, and products of numbers in the unit disc.
* The uniqueness theorem.
* The Taylor bound for `e^{ix}`, and the moments as derivatives of the characteristic function.
* The tail bound.
* A law with a finite moment generating function near `0` is fixed by it.

The module `Math3.P3.Ch06LevyContinuity` has Lévy's continuity theorem and its uses, and the module
`Math3.P3.Ch06Inversion` has the inversion formula and the results that rest on it.

Not stated here: `alg:chf-empirical` and `alg:chf-inversion`, which are programs. The Go tests of
the handbook check them. The module `Math3.P3.Ch06CommonLaws` has the table of the
characteristic functions of common laws, and the module `Math3.P3.Ch06Bochner` has Bochner's
theorem.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

section ComplexExp

/-- **Lemma (the complex exponential).** For complex `z, w` and real `θ`: 1. `e^{z+w} = e^z e^w`;
2. `e^{iθ} = cos θ + i sin θ`, the conjugate of `e^{iθ}` is `e^{-iθ}` and `|e^{iθ}| = 1`;
3. `e^{x+iy} = e^x (cos y + i sin y)` for real `x, y`, so `|e^z| = e^{Re z}`; 4. the function
`x ↦ e^{zx}` of a real `x` has the derivative `z e^{zx}`. -/
@[book "lem:chf-complex-exp"]
theorem chf_complex_exp :
    (∀ z w : ℂ, Complex.exp (z + w) = Complex.exp z * Complex.exp w) ∧
    (∀ θ : ℝ, Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) ∧
      conj (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ)) ∧
      ‖Complex.exp (Complex.I * θ)‖ = 1) ∧
    ((∀ x y : ℝ, Complex.exp (x + Complex.I * y) =
        (Real.exp x : ℂ) * ((Real.cos y : ℂ) + Complex.I * (Real.sin y : ℂ))) ∧
      ∀ z : ℂ, ‖Complex.exp z‖ = Real.exp z.re) ∧
    ∀ (z : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => Complex.exp (z * x)) (z * Complex.exp (z * x))
      x := by
  have h1 : ∀ θ : ℝ, Complex.exp (Complex.I * θ) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := fun θ => by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_comm _ Complex.I]
  refine ⟨Complex.exp_add, fun θ => ⟨h1 θ, ?_, ?_⟩, ⟨fun x y => ?_, Complex.norm_exp⟩,
    fun z x => ?_⟩
  · rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  · rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  · rw [Complex.exp_add, h1, Complex.ofReal_exp]
  · have h : HasDerivAt (fun y : ℝ => z * (y : ℂ)) z x := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul z).comp_ofReal
    exact h.cexp.congr_deriv (mul_comm _ _)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition (complex random variable).** A complex random variable is a map `Z = U + iV` from
a probability space to `ℂ` whose real part `U` and imaginary part `V` are random variables. -/
@[book "def:chf-complex-expectation"]
structure chfComplexVariable (Z : Ω → ℂ) : Prop where
  /-- The real part is a random variable. -/
  re : Measurable fun ω => (Z ω).re
  /-- The imaginary part is a random variable. -/
  im : Measurable fun ω => (Z ω).im

/-- **Definition (integrable complex random variable).** A complex random variable `Z` is
integrable if `E|Z| < ∞`. -/
@[book "def:chf-complex-expectation"]
def chfIntegrable (P : Measure Ω) (Z : Ω → ℂ) : Prop := ∫⁻ ω, ‖Z ω‖ₑ ∂P < ∞

/-- **Definition (the mean of a complex random variable).** The mean of an integrable complex
random variable `Z = U + iV` is `E[Z] = E[U] + i E[V]`. -/
@[book "def:chf-complex-expectation"]
noncomputable def chfMean (P : Measure Ω) (Z : Ω → ℂ) : ℂ :=
  ((∫ ω, (Z ω).re ∂P : ℝ) : ℂ) + Complex.I * ((∫ ω, (Z ω).im ∂P : ℝ) : ℂ)

/-- A complex random variable is a measurable map to `ℂ`. -/
theorem chfComplexVariable.measurable {Z : Ω → ℂ} (hZ : chfComplexVariable Z) : Measurable Z :=
  measurable_of_re_im hZ.re hZ.im

/-- An integrable complex random variable is integrable in the sense of Mathlib. -/
theorem chfComplexVariable.integrable {P : Measure Ω} {Z : Ω → ℂ} (hZ : chfComplexVariable Z)
    (hi : chfIntegrable P Z) : Integrable Z P :=
  ⟨hZ.measurable.aestronglyMeasurable, hi⟩

/-- The mean is the integral of the complex function. -/
theorem chfMean_eq_integral {P : Measure Ω} {Z : Ω → ℂ} (hi : Integrable Z P) :
    chfMean P Z = ∫ ω, Z ω ∂P := by
  have h := integral_re_add_im (𝕜 := ℂ) hi
  rw [chfMean, mul_comm]
  exact h

/-- **Lemma (the modulus of a mean).** If `Z` is an integrable complex random variable, then
`|E[Z]| ≤ E|Z|`. -/
@[book "lem:chf-modulus"]
theorem chf_modulus {P : Measure Ω} {Z : Ω → ℂ} (hZ : chfComplexVariable Z)
    (hi : chfIntegrable P Z) : ‖chfMean P Z‖ ≤ ∫ ω, ‖Z ω‖ ∂P := by
  rw [chfMean_eq_integral (hZ.integrable hi)]
  exact norm_integral_le_integral_norm _

end ComplexExp

section Definition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- **Definition (characteristic function).** The characteristic function of a random variable `X`
is the function `φ_X(t) = E[e^{itX}]`.

In Lean: the forms `E[cos tX] + i E[sin tX]` and `∫ e^{itx} dμ(x)` with the law `μ` of `X` are the
theorems `chf_eq_cos_add_sin` and `chf_eq_law`. -/
@[book "def:chf-characteristic"]
noncomputable def chf (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * t * X ω) ∂P

/-- **Definition (characteristic function of a law).** The characteristic function of a law `μ` on
`ℝ` is `φ_μ(t) = ∫ e^{itx} dμ(x)`. -/
@[book "def:chf-characteristic"]
noncomputable def chfLaw (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, Complex.exp (Complex.I * t * x) ∂μ

/-- The number `e^{itx}` has the modulus `1`. -/
theorem chf_norm_exp (t x : ℝ) : ‖Complex.exp (Complex.I * t * x)‖ = 1 := by
  rw [show Complex.I * t * x = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The variable `e^{itX}` is integrable. -/
theorem chf_integrable [IsFiniteMeasure P] (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω => Complex.exp (Complex.I * t * X ω)) P :=
  Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun ω => (chf_norm_exp t (X ω)).le)

/-- The characteristic function depends only on the law: `φ_X(t) = ∫ e^{itx} dμ(x)`. -/
@[book "def:chf-characteristic"]
theorem chf_eq_law (hX : Measurable X) : chf P X = chfLaw (P.map X) := by
  funext t
  exact (integral_map (f := fun x : ℝ => Complex.exp (Complex.I * t * x)) hX.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))).symm

/-- The function `φ_μ` is Mathlib's characteristic function of the measure `μ`. -/
theorem chfLaw_eq_charFun (μ : Measure ℝ) : chfLaw μ = charFun μ := by
  funext t
  rw [charFun_apply_real]
  exact integral_congr_ae (ae_of_all _ fun x => congrArg Complex.exp (by ring))

/-- The function `φ_X` is Mathlib's characteristic function of the law of `X`. -/
theorem chf_eq_charFun (hX : Measurable X) : chf P X = charFun (P.map X) := by
  rw [chf_eq_law hX, chfLaw_eq_charFun]

/-- The form `φ_X(t) = E[cos tX] + i E[sin tX]`. -/
@[book "def:chf-characteristic"]
theorem chf_eq_cos_add_sin [IsFiniteMeasure P] (hX : Measurable X) (t : ℝ) :
    chf P X t = ((∫ ω, Real.cos (t * X ω) ∂P : ℝ) : ℂ) +
      Complex.I * ((∫ ω, Real.sin (t * X ω) ∂P : ℝ) : ℂ) := by
  have h1 : Integrable (fun ω => ((Real.cos (t * X ω) : ℝ) : ℂ)) P :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun ω => by
        rw [Complex.norm_real]
        exact Real.abs_cos_le_one _)
  have h2 : Integrable (fun ω => ((Real.sin (t * X ω) : ℝ) : ℂ)) P :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun ω => by
        rw [Complex.norm_real]
        exact Real.abs_sin_le_one _)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add h1 (h2.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have h3 := (chf_complex_exp.2.1 (t * X ω)).1
  rw [show Complex.I * ((t * X ω : ℝ) : ℂ) = Complex.I * t * X ω by push_cast; ring] at h3
  exact h3

/-- **Proposition (basic properties).** Let `φ` be the characteristic function of `X`. Then:
1. `φ(0) = 1` and `|φ(t)| ≤ 1` for each `t`; 2. `φ(-t)` is the conjugate of `φ(t)`, and this is the
characteristic function of `-X` at `t`; 3. `φ` is uniformly continuous on `ℝ`;
4. `φ_{aX+b}(t) = e^{itb} φ_X(at)` for real `a` and `b`. -/
@[book "prop:chf-basic"]
theorem chf_basic [IsProbabilityMeasure P] (hX : Measurable X) :
    (chf P X 0 = 1 ∧ ∀ t, ‖chf P X t‖ ≤ 1) ∧
    (∀ t, chf P X (-t) = conj (chf P X t) ∧
      chf P (fun ω => -X ω) t = conj (chf P X t)) ∧
    UniformContinuous (chf P X) ∧
    ∀ a b t : ℝ, chf P (fun ω => a * X ω + b) t =
      Complex.exp (Complex.I * t * b) * chf P X (a * t) := by
  have hneg : ∀ t, chf P X (-t) = conj (chf P X t) := fun t => by
    rw [chf, chf, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    exact congrArg Complex.exp (by ring)
  refine ⟨⟨by simp [chf], fun t => ?_⟩, fun t => ⟨hneg t, ?_⟩, ?_, fun a b t => ?_⟩
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [chf_norm_exp, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · rw [← hneg t]
    refine integral_congr_ae (ae_of_all _ fun ω => congrArg Complex.exp ?_)
    push_cast
    ring
  · let D : ℝ → ℝ := fun h => ∫ ω, ‖Complex.exp (Complex.I * h * X ω) - 1‖ ∂P
    have hD : Continuous D := by
      refine continuous_of_dominated (bound := fun _ => 2)
        (fun h => Measurable.aestronglyMeasurable (by fun_prop)) (fun h => ae_of_all _ fun ω => ?_)
        (integrable_const _) (ae_of_all _ fun ω => by fun_prop)
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      rw [chf_norm_exp, norm_one]
      norm_num
    have hD0 : D 0 = 0 := by simp [D]
    refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hD 0 ε hε
    refine ⟨δ, hδ, fun {s t} hst => ?_⟩
    have h1 : ‖chf P X s - chf P X t‖ ≤ D (s - t) := by
      rw [chf, chf, ← integral_sub (chf_integrable hX s) (chf_integrable hX t)]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun ω => ?_))
      have h2 : Complex.exp (Complex.I * s * X ω) - Complex.exp (Complex.I * t * X ω) =
          Complex.exp (Complex.I * t * X ω) *
            (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ) * X ω) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      simp only [h2, norm_mul, chf_norm_exp, one_mul]
    have h3 := h (s - t) (by rwa [Real.dist_eq, sub_zero, ← Real.dist_eq])
    rw [hD0, Real.dist_eq, sub_zero] at h3
    rw [dist_eq_norm]
    exact h1.trans_lt ((le_abs_self _).trans_lt h3)
  · rw [chf, chf, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [← Complex.exp_add]
    refine congrArg Complex.exp ?_
    push_cast
    ring

/-- The characteristic function of a law is continuous. -/
theorem chfLaw_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (chfLaw μ) :=
  (chf_basic (P := μ) (X := id) measurable_id).2.2.1.continuous

/-- The characteristic function of a law is at most `1` in modulus. -/
theorem chfLaw_norm_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : ‖chfLaw μ t‖ ≤ 1 :=
  (chf_basic (P := μ) (X := id) measurable_id).1.2 t

/-- **Proposition (sums multiply characteristic functions).** If `X` and `Y` are independent, then
`φ_{X+Y} = φ_X φ_Y`. For independent `X_1, …, X_n`, the characteristic function of
`X_1 + ⋯ + X_n` is the product of the `φ_{X_k}`. -/
@[book "prop:chf-sum"]
theorem chf_sum [IsProbabilityMeasure P] :
    (∀ X Y : Ω → ℝ, Measurable X → Measurable Y → IndepFun X Y P →
      ∀ t, chf P (fun ω => X ω + Y ω) t = chf P X t * chf P Y t) ∧
    ∀ (n : ℕ) (X : Fin n → Ω → ℝ), (∀ k, Measurable (X k)) → iIndepFun X P →
      ∀ t, chf P (fun ω => ∑ k, X k ω) t = ∏ k, chf P (X k) t := by
  constructor
  · intro X Y hX hY h t
    rw [chf_eq_charFun (X := fun ω => X ω + Y ω) (hX.add hY), chf_eq_charFun hX,
      chf_eq_charFun hY]
    exact congrFun (h.charFun_map_add_eq_mul hX.aemeasurable hY.aemeasurable) t
  · intro n X hX h t
    rw [chf_eq_charFun (Finset.measurable_fun_sum _ fun k _ => hX k),
      h.charFun_map_fun_sum_eq_prod fun k => (hX k).aemeasurable, Finset.prod_apply]
    exact Finset.prod_congr rfl fun k _ => by rw [chf_eq_charFun (hX k)]

/-- The gap of two products of numbers in the unit disc. -/
theorem chf_prod_gap {ι : Type*} (s : Finset ι) {a b : ι → ℂ} (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hA : ‖∏ j ∈ s, a j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j hj =>
        ha j (Finset.mem_insert_of_mem hj)
    have h1 := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) fun j hj =>
      hb j (Finset.mem_insert_of_mem hj)
    have hbi := hb i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine add_le_add ?_ ?_
    · exact mul_le_of_le_one_right (norm_nonneg _) hA
    · exact (mul_le_of_le_one_left (norm_nonneg _) hbi).trans h1

/-- **Lemma (products of numbers in the unit disc).** Let `a_1, …, a_n` and `b_1, …, b_n` be
complex numbers with the modulus at most `1`. Then `|∏ a_k - ∏ b_k| ≤ ∑ |a_k - b_k|`. In
particular `|a^n - b^n| ≤ n |a - b|` when `|a|, |b| ≤ 1`. -/
@[book "lem:chf-power-gap"]
theorem chf_power_gap (n : ℕ) :
    (∀ a b : Fin n → ℂ, (∀ k, ‖a k‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) →
      ‖∏ k, a k - ∏ k, b k‖ ≤ ∑ k, ‖a k - b k‖) ∧
    ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  constructor
  · intro a b ha hb
    exact chf_prod_gap _ (fun k _ => ha k) fun k _ => hb k
  · intro a b ha hb
    have h := chf_prod_gap (Finset.univ : Finset (Fin n)) (a := fun _ => a) (b := fun _ => b)
      (fun _ _ => ha) fun _ _ => hb
    simpa using h

/-- **Theorem (the characteristic function fixes the law).** If two probabilities `μ` and `ν` on
`ℝ` have the same characteristic function, then `μ = ν`. So two random variables with the same
characteristic function have the same law. -/
@[book "thm:chf-uniqueness"]
theorem chf_uniqueness :
    (∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      chfLaw μ = chfLaw ν → μ = ν) ∧
    ∀ (Ω₁ Ω₂ : Type*) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (P₁ : Measure Ω₁)
      (P₂ : Measure Ω₂) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ), IsProbabilityMeasure P₁ →
      IsProbabilityMeasure P₂ → Measurable X → Measurable Y → chf P₁ X = chf P₂ Y →
      P₁.map X = P₂.map Y := by
  have h1 : ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      chfLaw μ = chfLaw ν → μ = ν := fun μ ν _ _ h => by
    rw [chfLaw_eq_charFun, chfLaw_eq_charFun] at h
    exact Measure.ext_of_charFun h
  refine ⟨h1, fun Ω₁ Ω₂ _ _ P₁ P₂ X Y _ _ hX hY h => ?_⟩
  rw [chf_eq_law hX, chf_eq_law hY] at h
  exact h1 _ _ inferInstance inferInstance h

end Definition

section Taylor

/-- The rest `R_n(x) = e^{ix} - ∑_{k ≤ n} (ix)^k / k!` of the Taylor sum of `e^{ix}`. -/
noncomputable def chfTaylorRest (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * x) - ∑ k ∈ Finset.range (n + 1), (Complex.I * x) ^ k / k.factorial

theorem chfTaylorRest_neg (n : ℕ) (x : ℝ) :
    chfTaylorRest n (-x) = conj (chfTaylorRest n x) := by
  simp only [chfTaylorRest, map_sub, map_sum, map_div₀, map_pow, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, ← Complex.exp_conj, map_natCast, mul_neg, neg_mul]

theorem chf_norm_term (x : ℝ) (k : ℕ) :
    ‖(Complex.I * x) ^ k / (k.factorial : ℂ)‖ = |x| ^ k / k.factorial := by
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs]

theorem chfTaylorRest_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (chfTaylorRest (n + 1)) (Complex.I * chfTaylorRest n x) x := by
  have h0 : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I x := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul Complex.I).comp_ofReal
  have h1 := chf_complex_exp.2.2.2 Complex.I x
  have h2 := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (n + 1 + 1)) =>
    (h0.fun_pow k).div_const (k.factorial : ℂ)
  refine (h1.fun_sub h2).congr_deriv ?_
  rw [Finset.sum_range_succ', chfTaylorRest, mul_sub, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h4 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem chfTaylorRest_le (n : ℕ) (x : ℝ) :
    ‖chfTaylorRest n x‖ ≤ |x| ^ (n + 1) / (n + 1).factorial := by
  induction n generalizing x with
  | zero =>
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    simpa [chfTaylorRest] using h
  | succ n ih =>
    have hpos : ∀ y : ℝ, 0 ≤ y →
        ‖chfTaylorRest (n + 1) y‖ ≤ y ^ (n + 1 + 1) / (n + 1 + 1).factorial := fun y hy => by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := chfTaylorRest (n + 1)) (f' := fun z => Complex.I * chfTaylorRest n z)
        (a := 0) (b := y) (B := fun z => z ^ (n + 1 + 1) / (n + 1 + 1).factorial)
        (B' := fun z => z ^ (n + 1) / (n + 1).factorial)
        (fun z _ => (chfTaylorRest_hasDerivAt n z).continuousAt.continuousWithinAt)
        (fun z _ => (chfTaylorRest_hasDerivAt n z).hasDerivWithinAt) ?_ (fun z => ?_)
        (fun z hz => ?_) ⟨hy, le_rfl⟩
      · simp [chfTaylorRest, Finset.sum_range_succ']
      · refine ((hasDerivAt_pow (n + 1 + 1) z).div_const _).congr_deriv ?_
        have h4 : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
        rw [Nat.factorial_succ (n + 1), Nat.add_sub_cancel]
        push_cast
        field_simp
      · rw [norm_mul, Complex.norm_I, one_mul]
        exact (ih z).trans_eq (by rw [abs_of_nonneg hz.1])
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact hpos x hx
    · have h := hpos (-x) (by linarith)
      rw [chfTaylorRest_neg, RCLike.norm_conj] at h
      rwa [abs_of_nonpos hx]

/-- **Proposition (the Taylor bound for `e^{ix}`).** For real `x` and `n ≥ 0`,
`|R_n(x)| ≤ min(|x|^{n+1} / (n+1)!, 2 |x|^n / n!)`, where `R_n(x) = e^{ix} - ∑_{k ≤ n} (ix)^k / k!`.

In Lean: `R_n` is `chfTaylorRest n`. -/
@[book "prop:chf-taylor-bound"]
theorem chf_taylor_bound (n : ℕ) (x : ℝ) :
    ‖chfTaylorRest n x‖ ≤
      min (|x| ^ (n + 1) / (n + 1).factorial) (2 * |x| ^ n / n.factorial) := by
  refine le_min (chfTaylorRest_le n x) ?_
  cases n with
  | zero =>
    have h : chfTaylorRest 0 x = Complex.exp (Complex.I * x) - 1 := by simp [chfTaylorRest]
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    rw [(chf_complex_exp.2.1 x).2.2, norm_one]
    norm_num
  | succ n =>
    have h : chfTaylorRest (n + 1) x = chfTaylorRest n x -
        (Complex.I * x) ^ (n + 1) / (n + 1).factorial := by
      rw [chfTaylorRest, Finset.sum_range_succ, chfTaylorRest]
      ring
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    rw [chf_norm_term]
    refine (add_le_add (chfTaylorRest_le n x) le_rfl).trans_eq ?_
    ring

end Taylor

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The mean of `min(|t| |X|^{n+1} / (n+1)!, 2 |X|^n / n!)`, which bounds the rest of the expansion
of the characteristic function. -/
noncomputable def chfMomentRest (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ ω, min (|t| * |X ω| ^ (n + 1) / (n + 1).factorial) (2 * |X ω| ^ n / n.factorial) ∂P

theorem chf_min_nonneg (n : ℕ) (t x : ℝ) :
    0 ≤ min (|t| * |x| ^ (n + 1) / (n + 1).factorial) (2 * |x| ^ n / n.factorial) :=
  le_min (by positivity) (by positivity)

theorem chfMomentRest_continuous (hX : Measurable X) {n : ℕ}
    (h : Integrable (fun ω => |X ω| ^ n) P) : Continuous (chfMomentRest P X n) := by
  refine continuous_of_dominated (bound := fun ω => 2 * |X ω| ^ n / n.factorial)
    (fun t => Measurable.aestronglyMeasurable (by fun_prop)) (fun t => ae_of_all _ fun ω => ?_)
    ((h.const_mul 2).div_const _) (ae_of_all _ fun ω => by fun_prop)
  rw [Real.norm_of_nonneg (chf_min_nonneg n t (X ω))]
  exact min_le_right _ _

theorem chf_integrable_pow [IsProbabilityMeasure P] (hX : Measurable X) {n : ℕ}
    (h : Integrable (fun ω => |X ω| ^ n) P) {k : ℕ} (hk : k ≤ n) :
    Integrable (fun ω => X ω ^ k) P := by
  refine ((integrable_const (1 : ℝ)).add h).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, Pi.add_apply]
  rcases le_total |X ω| 1 with h1 | h1
  · exact (pow_le_one₀ (abs_nonneg _) h1).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h1 hk).trans (le_add_of_nonneg_left zero_le_one)

/-- The rest of the expansion of the characteristic function is the mean of `R_n(tX)`. -/
theorem chf_sub_sum_eq [IsProbabilityMeasure P] (hX : Measurable X) {n : ℕ}
    (h : Integrable (fun ω => |X ω| ^ n) P) (t : ℝ) :
    chf P X t - ∑ k ∈ Finset.range (n + 1),
        (Complex.I * t) ^ k / k.factorial * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ) =
      ∫ ω, chfTaylorRest n (t * X ω) ∂P := by
  have h1 : ∀ k ∈ Finset.range (n + 1), Integrable (fun ω =>
      (Complex.I * t) ^ k / (k.factorial : ℂ) * ((X ω ^ k : ℝ) : ℂ)) P := fun k hk =>
    (chf_integrable_pow hX h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).ofReal.const_mul _
  have h2 : ∀ k ∈ Finset.range (n + 1),
      (Complex.I * t) ^ k / (k.factorial : ℂ) * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ) =
        ∫ ω, (Complex.I * t) ^ k / (k.factorial : ℂ) * ((X ω ^ k : ℝ) : ℂ) ∂P := fun k _ => by
    rw [integral_const_mul, integral_complex_ofReal]
  rw [Finset.sum_congr rfl h2, ← integral_finsetSum _ h1, chf,
    ← integral_sub (chf_integrable hX t) (integrable_finsetSum _ h1)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [chfTaylorRest]
  congr 1
  · exact congrArg Complex.exp (by push_cast; ring)
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

/-- The bound of the rest of the expansion of the characteristic function. -/
theorem chf_moment_bound [IsProbabilityMeasure P] (hX : Measurable X) {n : ℕ}
    (h : Integrable (fun ω => |X ω| ^ n) P) (t : ℝ) :
    ‖chf P X t - ∑ k ∈ Finset.range (n + 1),
        (Complex.I * t) ^ k / k.factorial * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ)‖ ≤
      |t| ^ n * chfMomentRest P X n t := by
  rw [chf_sub_sum_eq hX h, chfMomentRest, ← integral_const_mul]
  have hi : Integrable (fun ω => |t| ^ n * min (|t| * |X ω| ^ (n + 1) / (n + 1).factorial)
      (2 * |X ω| ^ n / n.factorial)) P := by
    have hd : Integrable (fun ω => 2 * |X ω| ^ n / n.factorial) P := (h.const_mul 2).div_const _
    have ha : Measurable fun ω => |X ω| := continuous_abs.measurable.comp hX
    have hm : Measurable fun ω => min (|t| * |X ω| ^ (n + 1) / (n + 1).factorial)
        (2 * |X ω| ^ n / n.factorial) :=
      (((ha.pow_const _).const_mul _).div_const _).min (((ha.pow_const _).const_mul _).div_const _)
    have hb : Integrable (fun ω => min (|t| * |X ω| ^ (n + 1) / (n + 1).factorial)
        (2 * |X ω| ^ n / n.factorial)) P := by
      refine hd.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (chf_min_nonneg n t (X ω))]
      exact min_le_right _ _
    exact hb.const_mul _
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun ω => ?_)
  refine (chf_taylor_bound n _).trans_eq ?_
  rw [mul_min_of_nonneg _ _ (by positivity), abs_mul]
  congr 1
  · rw [mul_pow]
    ring
  · rw [mul_pow]
    ring

/-- The rest of the expansion is of smaller order than `|t|^n`. -/
theorem chf_moment_isLittleO [IsProbabilityMeasure P] (hX : Measurable X) {n : ℕ}
    (h : Integrable (fun ω => |X ω| ^ n) P) :
    (fun t : ℝ => chf P X t - ∑ k ∈ Finset.range (n + 1),
        (Complex.I * t) ^ k / k.factorial * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ)) =o[𝓝 0]
      fun t : ℝ => |t| ^ n := by
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have h0 : chfMomentRest P X n 0 = 0 := by
    have h1 : ∀ x : ℝ, min (|(0 : ℝ)| * |x| ^ (n + 1) / (n + 1).factorial)
        (2 * |x| ^ n / n.factorial) = 0 := fun x => by
      rw [abs_zero, zero_mul, zero_div]
      exact min_eq_left (by positivity)
    simp only [chfMomentRest, h1, integral_zero]
  have h2 := (chfMomentRest_continuous hX h).tendsto 0
  rw [h0] at h2
  filter_upwards [h2.eventually (gt_mem_nhds hc)] with t ht
  refine (chf_moment_bound hX h t).trans ?_
  rw [Real.norm_of_nonneg (by positivity), mul_comm c]
  exact mul_le_mul_of_nonneg_left ht.le (by positivity)

/-- **Theorem (moments and the derivatives of the characteristic function).** Let `n ≥ 1` and
`E|X|^n < ∞`. Then: 1. `φ` has `n` continuous derivatives, and `φ^{(k)}(t) = E[(iX)^k e^{itX}]` for
`k ≤ n`, so `φ^{(k)}(0) = i^k E X^k`; 2. as `t → 0`,
`φ(t) = ∑_{k ≤ n} (it)^k / k! · E X^k + o(|t|^n)`; 3. more precisely, for all real `t`,
`|φ(t) - ∑_{k ≤ n} (it)^k / k! · E X^k| ≤ |t|^n E[min(|t| |X|^{n+1} / (n+1)!, 2 |X|^n / n!)]`. -/
@[book "thm:chf-moments"]
theorem chf_moments [IsProbabilityMeasure P] (hX : Measurable X) {n : ℕ} (hn : 1 ≤ n)
    (h : Integrable (fun ω => |X ω| ^ n) P) :
    (ContDiff ℝ n (chf P X) ∧ ∀ k ≤ n,
      (∀ t : ℝ, iteratedDeriv k (chf P X) t =
        ∫ ω, (Complex.I * X ω) ^ k * Complex.exp (Complex.I * t * X ω) ∂P) ∧
      iteratedDeriv k (chf P X) 0 = Complex.I ^ k * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ)) ∧
    (fun t : ℝ => chf P X t - ∑ k ∈ Finset.range (n + 1),
        (Complex.I * t) ^ k / k.factorial * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ)) =o[𝓝 0]
      (fun t : ℝ => |t| ^ n) ∧
    ∀ t : ℝ, ‖chf P X t - ∑ k ∈ Finset.range (n + 1),
        (Complex.I * t) ^ k / k.factorial * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ)‖ ≤
      |t| ^ n * ∫ ω, min (|t| * |X ω| ^ (n + 1) / (n + 1).factorial)
        (2 * |X ω| ^ n / n.factorial) ∂P := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hL : MemLp X n P := by
    refine (integrable_norm_rpow_iff hX.aestronglyMeasurable hn0 (ENNReal.natCast_ne_top n)).1 ?_
    simpa using h
  have hLm : ∀ k ≤ n, MemLp id k (P.map X) := fun k hk =>
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2
      (hL.mono_exponent (by exact_mod_cast hk))
  have hd : ∀ k ≤ n, ∀ t : ℝ, iteratedDeriv k (chf P X) t =
      ∫ ω, (Complex.I * X ω) ^ k * Complex.exp (Complex.I * t * X ω) ∂P := fun k hk t => by
    rw [chf_eq_charFun hX, iteratedDeriv_charFun (hLm k hk),
      integral_map hX.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [mul_pow, mul_assoc]
    congr 3
    ring
  refine ⟨⟨?_, fun k hk => ⟨hd k hk, ?_⟩⟩, chf_moment_isLittleO hX h, chf_moment_bound hX h⟩
  · rw [chf_eq_charFun hX]
    exact contDiff_charFun (hLm n le_rfl)
  · rw [hd k hk 0, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [mul_pow]

/-- **Corollary (the second-order expansion).** If `E X = 0` and `E X² = σ² < ∞`, then
`φ(t) = 1 - σ² t² / 2 + o(t²)` as `t → 0`, and
`|φ(t) - 1 + σ² t² / 2| ≤ t² E[min(|t| |X|³ / 6, X²)]` for all `t`. -/
@[book "cor:chf-second-order"]
theorem chf_second_order [IsProbabilityMeasure P] (hX : Measurable X) {σ : ℝ}
    (h : Integrable (fun ω => X ω ^ 2) P) (h1 : ∫ ω, X ω ∂P = 0)
    (h2 : ∫ ω, X ω ^ 2 ∂P = σ ^ 2) :
    (fun t : ℝ => chf P X t - (1 - (σ : ℂ) ^ 2 * t ^ 2 / 2)) =o[𝓝 0] (fun t : ℝ => t ^ 2) ∧
    ∀ t : ℝ, ‖chf P X t - 1 + (σ : ℂ) ^ 2 * t ^ 2 / 2‖ ≤
      t ^ 2 * ∫ ω, min (|t| * |X ω| ^ 3 / 6) (X ω ^ 2) ∂P := by
  have h' : Integrable (fun ω => |X ω| ^ 2) P := by simpa only [sq_abs] using h
  have e : ∀ t : ℝ, ∑ k ∈ Finset.range (2 + 1),
      (Complex.I * t) ^ k / k.factorial * ((∫ ω, X ω ^ k ∂P : ℝ) : ℂ) =
        1 - (σ : ℂ) ^ 2 * t ^ 2 / 2 := fun t => by
    have e0 : ∫ ω, X ω ^ 0 ∂P = 1 := by simp
    have e1 : ∫ ω, X ω ^ 1 ∂P = 0 := by simpa only [pow_one] using h1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      e0, e1, h2, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      mul_pow Complex.I (t : ℂ) 2, Complex.I_sq]
    push_cast
    ring
  constructor
  · have h3 := chf_moment_isLittleO hX h'
    simp only [e, sq_abs] at h3
    exact h3
  · intro t
    have h3 := chf_moment_bound hX h' t
    rw [e] at h3
    have e2 : chf P X t - 1 + (σ : ℂ) ^ 2 * t ^ 2 / 2 =
        chf P X t - (1 - (σ : ℂ) ^ 2 * t ^ 2 / 2) := by ring
    rw [e2]
    refine h3.trans_eq ?_
    rw [sq_abs, chfMomentRest]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Nat.factorial, sq_abs]
    norm_num

end Moments

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- **Proposition (the tail bound).** Let `X` have the characteristic function `φ`, and let
`u > 0`. Then `(1/u) ∫_{-u}^u (1 - φ(t)) dt` is real, and
`P(|X| > 2/u) ≤ (1/u) ∫_{-u}^u (1 - φ(t)) dt = 2 E[1 - sin(uX) / (uX)]`, where `sin(uX) / (uX)` is
`1` when `X = 0`.

In Lean: `sin(y) / y` with the value `1` at `0` is `Real.sinc y`. -/
@[book "prop:chf-tail-bound"]
theorem chf_tail_bound [IsProbabilityMeasure P] (hX : Measurable X) {u : ℝ} (hu : 0 < u) :
    1 / (u : ℂ) * ∫ t in -u..u, (1 - chf P X t) =
      ((2 * ∫ ω, (1 - Real.sinc (u * X ω)) ∂P : ℝ) : ℂ) ∧
    P.real {ω | 2 / u < |X ω|} ≤ 2 * ∫ ω, (1 - Real.sinc (u * X ω)) ∂P := by
  have hs : Integrable (fun ω => Real.sinc (u * X ω)) P :=
    Integrable.of_bound (Measurable.aestronglyMeasurable
      (Real.continuous_sinc.measurable.comp (by fun_prop))) 1
      (ae_of_all _ fun ω => Real.abs_sinc_le_one _)
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  constructor
  · have hc : Continuous (chf P X) := (chf_basic hX).2.2.1.continuous
    have h1 : ∫ t in -u..u, chf P X t = 2 * u * ((∫ ω, Real.sinc (u * X ω) ∂P : ℝ) : ℂ) := by
      rw [chf_eq_charFun hX, integral_charFun_Icc hu, integral_map (f := fun x => Real.sinc (u * x))
        hX.aemeasurable (Real.continuous_sinc.comp (by fun_prop)).aestronglyMeasurable]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), h1,
      intervalIntegral.integral_const, integral_sub (integrable_const _) hs]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, sub_neg_eq_add]
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hm : MeasurableSet {ω | 2 / u < |X ω|} := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hX)
    rw [← integral_indicator_one hm, ← integral_const_mul]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hm)
      (((integrable_const _).sub hs).const_mul 2) fun ω => ?_
    have h1 := Real.sinc_le_one (u * X ω)
    by_cases hω : ω ∈ {ω | 2 / u < |X ω|}
    · rw [indicator_of_mem hω, Pi.one_apply]
      have h2 : 2 < |u * X ω| := by
        rw [abs_mul, abs_of_pos hu, mul_comm]
        exact (div_lt_iff₀ hu).1 hω
      have h3 : u * X ω ≠ 0 := fun h => by
        rw [h, abs_zero] at h2
        linarith
      have h4 := Real.sinc_le_inv_abs h3
      have h5 : |u * X ω|⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h2.le
      beta_reduce
      linarith
    · rw [indicator_of_notMem hω]
      beta_reduce
      linarith

end Tail

section Mgf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- The Taylor series of the characteristic function at `t₀` converges to it on an interval of the
half length `h`, when the moment generating function is finite on `(-h, h)`. -/
theorem chf_hasSum_taylor [IsProbabilityMeasure P] (hX : Measurable X) {h : ℝ}
    (hf : ∀ t : ℝ, |t| < h → P1.GfMgfFinite P X t) (t₀ y : ℝ) (hy : |y| < h) :
    HasSum (fun k : ℕ => iteratedDeriv k (chf P X) t₀ * (y : ℂ) ^ k / k.factorial)
      (chf P X (t₀ + y)) := by
  have hsub : Ioo (-h) h ⊆ interior (integrableExpSet X P) := by
    rw [← isOpen_Ioo.interior_eq]
    exact interior_mono fun t ht => hf t (abs_lt.2 ht)
  have h0 : 0 ∈ interior (integrableExpSet X P) :=
    hsub ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩
  have hball : Metric.ball ((t₀ : ℂ) * Complex.I) h ⊆
      {z : ℂ | z.re ∈ interior (integrableExpSet X P)} := fun z hz => by
    refine hsub (abs_lt.1 ?_)
    have h1 := Complex.abs_re_le_norm (z - t₀ * Complex.I)
    have h2 : (z - t₀ * Complex.I).re = z.re := by simp
    rw [h2] at h1
    exact h1.trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
  have hz : ((t₀ + y : ℝ) : ℂ) * Complex.I ∈ Metric.ball ((t₀ : ℂ) * Complex.I) h := by
    rw [Metric.mem_ball, dist_eq_norm, show ((t₀ + y : ℝ) : ℂ) * Complex.I - t₀ * Complex.I =
      (y : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact hy
  have h1 := Complex.hasSum_taylorSeries_on_ball
    (differentiableOn_complexMGF.mono hball) hz
  rw [complexMGF_mul_I hX.aemeasurable, ← chf_eq_charFun hX] at h1
  refine HasSum.congr_fun h1 fun k => Eq.symm ?_
  have hL : MemLp id k (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2 (by
      simpa using memLp_of_mem_interior_integrableExpSet h0 (k : ℝ≥0))
  have ht : (t₀ * Complex.I : ℂ).re ∈ interior (integrableExpSet X P) := by simpa using h0
  rw [iteratedDeriv_complexMGF ht, chf_eq_charFun hX, iteratedDeriv_charFun hL,
    integral_map hX.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    show ((t₀ + y : ℝ) : ℂ) * Complex.I - t₀ * Complex.I = (y : ℂ) * Complex.I by push_cast; ring]
  have e : ∫ ω, (X ω : ℂ) ^ k * Complex.exp (t₀ * Complex.I * X ω) ∂P =
      ∫ ω, (X ω : ℂ) ^ k * Complex.exp (t₀ * X ω * Complex.I) ∂P :=
    integral_congr_ae (ae_of_all _ fun ω =>
      congrArg (fun z => (X ω : ℂ) ^ k * Complex.exp z) (by ring))
  rw [e, smul_eq_mul, smul_eq_mul, mul_pow]
  ring

/-- **Proposition (the mgf fixes the law).** Let `h > 0`, and let `M_X(t) = E e^{tX} < ∞` for
`|t| < h`. Then: 1. at every real `t₀`, `φ_X` is the sum of its Taylor series,
`φ_X(t₀ + y) = ∑_k φ_X^{(k)}(t₀) y^k / k!` for `|y| < h`; 2. if also `M_Y = M_X` on `(-h, h)`, then
`X` and `Y` have the same law. -/
@[book "prop:chf-mgf-uniqueness"]
theorem chf_mgf_uniqueness [IsProbabilityMeasure P] (hX : Measurable X) {h : ℝ} (hh : 0 < h)
    (hf : ∀ t : ℝ, |t| < h → P1.GfMgfFinite P X t) :
    (∀ t₀ y : ℝ, |y| < h →
      HasSum (fun k : ℕ => iteratedDeriv k (chf P X) t₀ * (y : ℂ) ^ k / k.factorial)
        (chf P X (t₀ + y))) ∧
    ∀ (Ω' : Type*) [MeasurableSpace Ω'] (P' : Measure Ω') (Y : Ω' → ℝ), IsProbabilityMeasure P' →
      Measurable Y → (∀ t : ℝ, |t| < h → P1.GfMgfFinite P' Y t ∧ P1.gfMgf P' Y t = P1.gfMgf P X t) →
      P.map X = P'.map Y :=
  ⟨chf_hasSum_taylor hX hf, fun _ _ _ _ _ hY hM =>
    (P1.gf_mgf_uniqueness hX hY hh (fun t ht => hf t (abs_lt.2 ht))
      (fun t ht => (hM t (abs_lt.2 ht)).1) fun t ht => (hM t (abs_lt.2 ht)).2.symm).1⟩

end Mgf

end Math3.P3
