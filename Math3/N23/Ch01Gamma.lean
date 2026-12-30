/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Math3.Core

/-!
# N23 Chapter 1: The gamma function and the beta function

The statements of Chapter 1 of N23 Special Functions, Asymptotics and Approximation that have a
Lean form: log-convex functions, the theorem of Bohr and Mollerup, the bounds of Gauss, the digamma
function with its reflection formula, the product of the sines, the incomplete gamma functions and
the error functions.

The other statements of the chapter with a Lean form are in the modules `Ch01Wielandt`,
`Ch01LogGamma`, `Ch01Digamma`, `Ch01GaussDigamma`, `Ch01Multiplication`, `Ch01Dirichlet`,
`Ch01PBalls` and `Ch01CauchyBeta` of this folder.

Not stated here: Hankel's integral, and the algorithm that computes `Γ` by the shift. The handbook
gives the reasons.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real Nat

/-! ## Log-convex functions -/

/-- Let `I` be an interval. A function `f : I → (0, ∞)` is a *log-convex function* if `ln f` is
convex on `I`. The function is given on `ℝ`, and only its values on `I` matter. That `I` is an
interval is a part of `ConvexOn`. The inequality of the book is `isLogConvexOn_iff`. -/
@[book "def:gmfn-log-convex"]
def IsLogConvexOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ I, 0 < f x) ∧ ConvexOn ℝ I fun x => Real.log (f x)

/-- A positive function on an interval is log-convex if and only if
`f (λ x + (1 - λ) y) ≤ f(x) ^ λ * f(y) ^ (1 - λ)` for all `x, y ∈ I` and `0 ≤ λ ≤ 1`. -/
theorem isLogConvexOn_iff {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} (hf : ∀ x ∈ I, 0 < f x) :
    IsLogConvexOn I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      f (l * x + (1 - l) * y) ≤ f x ^ l * f y ^ (1 - l) := by
  have key (x) (hx : x ∈ I) (y) (hy : y ∈ I) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
      f (l * x + (1 - l) * y) ≤ f x ^ l * f y ^ (1 - l) ↔
        Real.log (f (l * x + (1 - l) * y)) ≤ l * Real.log (f x) + (1 - l) * Real.log (f y) := by
    have hz : l * x + (1 - l) * y ∈ I := hI hx hy h0 (sub_nonneg.2 h1) (by ring)
    have hx' := Real.rpow_pos_of_pos (hf x hx) l
    have hy' := Real.rpow_pos_of_pos (hf y hy) (1 - l)
    rw [← Real.log_le_log_iff (hf _ hz) (mul_pos hx' hy'), Real.log_mul hx'.ne' hy'.ne',
      Real.log_rpow (hf x hx), Real.log_rpow (hf y hy)]
  constructor
  · intro h x hx y hy l h0 h1
    exact (key x hx y hy l h0 h1).2 (h.2.2 hx hy h0 (sub_nonneg.2 h1) (by ring))
  · intro h
    refine ⟨hf, hI, fun x hx y hy a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    exact (key x hx y hy a ha (by linarith)).1 (h x hx y hy a ha (by linarith))

/-- The function `Γ` is log-convex on `(0, ∞)`. -/
@[book "prop:gmfn-gamma-log-convex"]
theorem gmfn_gamma_log_convex : IsLogConvexOn (Ioi 0) Real.Gamma :=
  ⟨fun _ hx => Real.Gamma_pos_of_pos hx, Real.convexOn_log_Gamma⟩

/-- *Bohr and Mollerup.* Let `f : (0, ∞) → (0, ∞)` be a log-convex function with `f 1 = 1` and
`f (x + 1) = x f(x)` for all `x > 0`. Then `f = Γ` on `(0, ∞)`. -/
@[book "thm:gmfn-bohr-mollerup"]
theorem gmfn_bohr_mollerup {f : ℝ → ℝ} (hf : IsLogConvexOn (Ioi 0) f) (h1 : f 1 = 1)
    (hr : ∀ x : ℝ, 0 < x → f (x + 1) = x * f x) : ∀ x : ℝ, 0 < x → f x = Real.Gamma x :=
  fun _ hx => Real.eq_Gamma_of_log_convex hf.2 (fun {y} hy => hr y hy)
    (fun {y} hy => hf.1 y hy) h1 hx

/-- The quotient of Gauss `L_n(x) = n ^ x n! / (x (x + 1) ⋯ (x + n))`. -/
noncomputable def gaussQuotient (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) ^ x * n ! / ∏ j ∈ Finset.range (n + 1), (x + j)

/-- The quotient of Gauss is the exponential of the sequence `Real.BohrMollerup.logGammaSeq` of
Mathlib. -/
theorem gaussQuotient_eq_exp {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    gaussQuotient n x = Real.exp (Real.BohrMollerup.logGammaSeq x n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj (j : ℕ) : 0 < x + j := by positivity
  rw [gaussQuotient, Real.BohrMollerup.logGammaSeq, Real.exp_sub, Real.exp_add, Real.exp_sum,
    Real.exp_log (by positivity), mul_comm x, ← Real.rpow_def_of_pos hn']
  simp only [Real.exp_log (hj _)]

/-- *Bounds for the gamma function.* For `0 < x ≤ 1` and each integer `n ≥ 1`,
`L_n(x) ≤ Γ(x) ≤ L_n(x) (1 + 1 / n) ^ x`. -/
@[book "cor:gmfn-gauss-bounds"]
theorem gmfn_gauss_bounds {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    gaussQuotient n x ≤ Real.Gamma x ∧
      Real.Gamma x ≤ gaussQuotient n x * (1 + 1 / n) ^ x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hG := Real.Gamma_pos_of_pos hx
  have hr : ∀ {y : ℝ}, 0 < y →
      (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
    intro y hy
    simp only [Function.comp_apply]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have lo := Real.BohrMollerup.ge_logGammaSeq Real.convexOn_log_Gamma hr hx
    (Nat.one_le_iff_ne_zero.1 hn)
  have hi := Real.BohrMollerup.le_logGammaSeq Real.convexOn_log_Gamma hr hx hx1 n
  simp only [Function.comp_apply, Real.Gamma_one, Real.log_one, zero_add] at lo hi
  rw [gaussQuotient_eq_exp hn hx]
  refine ⟨(Real.le_log_iff_exp_le hG).1 lo, ?_⟩
  have h2 : (1 + 1 / (n : ℝ)) ^ x = Real.exp (x * Real.log (n + 1) - x * Real.log n) := by
    have h3 : 1 + 1 / (n : ℝ) = (n + 1) / n := by field_simp
    rw [h3, Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) hn'.ne']
    ring_nf
  rw [h2, ← Real.exp_add, ← Real.log_le_iff_le_exp hG]
  linarith

/-! ## The digamma function -/

/-- The *digamma function* is `ψ(z) = Γ'(z) / Γ(z)`, for `z ∈ ℂ \ {0, -1, -2, …}`. It is
`Complex.digamma` of Mathlib, a function on `ℂ` whose values at the poles have no meaning.

Partial: This is the function `ψ`. The polygamma functions, with the trigamma function `ψ'`, are
left out here, they have no definition of their own. They are the derivatives
`iteratedDeriv m digamma`. -/
@[book "def:gmfn-digamma"]
noncomputable def digamma : ℂ → ℂ := Complex.digamma

/-- The definition as a quotient. -/
theorem digamma_apply (z : ℂ) : digamma z = deriv Complex.Gamma z / Complex.Gamma z := by
  rw [digamma, Complex.digamma_def, logDeriv_apply]

/-- *Reflection for the digamma function.* For `z ∈ ℂ \ ℤ`, `ψ(1 - z) - ψ(z) = π cot (π z)`. -/
@[book "prop:gmfn-digamma-reflection"]
theorem gmfn_digamma_reflection {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    digamma (1 - z) - digamma z = π * Complex.cot (π * z) := by
  rw [digamma, Complex.digamma_one_sub hz, add_sub_cancel_left]

/-! ## The product of the sines -/

/-- *A product of sines.* For each integer `m ≥ 1`,
`∏_{k = 1}^{m - 1} sin (π k / m) = m / 2 ^ (m - 1)`. -/
@[book "lem:gmfn-sine-product"]
theorem gmfn_sine_product {m : ℕ} (hm : 1 ≤ m) :
    ∏ k ∈ Finset.Ico 1 m, Real.sin (π * k / m) = m / 2 ^ (m - 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz := Complex.isPrimitiveRoot_exp m (by lia)
  set z := Complex.exp (2 * π * Complex.I / m) with hzdef
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
  have h1 : ∏ k ∈ Finset.range n, (1 - z ^ (k + 1)) = (n + 1 : ℕ) := by
    have := hz.prod_one_sub_pow_eq_order
    simpa using this
  have h2 (k : ℕ) (hk : k ∈ Finset.range n) :
      ‖1 - z ^ (k + 1)‖ = 2 * Real.sin (π * (k + 1 : ℕ) / (n + 1 : ℕ)) := by
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by
      have : k + 1 ≤ n + 1 := by
        have := Finset.mem_range.1 hk
        lia
      exact_mod_cast this
    have h3 : z ^ (k + 1) =
        Complex.exp (Complex.I * (2 * π * (k + 1 : ℕ) / (n + 1 : ℕ) : ℝ)) := by
      rw [hzdef, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h4 : 0 ≤ Real.sin (π * (k + 1 : ℕ) / (n + 1 : ℕ)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [div_le_iff₀ hm']
      exact mul_le_mul_of_nonneg_left hk' Real.pi_pos.le
    rw [norm_sub_rev, h3, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * π * (k + 1 : ℕ) / (n + 1 : ℕ) / 2 = π * (k + 1 : ℕ) / (n + 1 : ℕ) by ring,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h5 : (2 : ℝ) ^ n * ∏ k ∈ Finset.range n, Real.sin (π * (k + 1 : ℕ) / (n + 1 : ℕ)) =
      (n + 1 : ℕ) := by
    have h6 := congrArg norm h1
    rw [norm_prod, Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Complex.norm_natCast] at h6
    exact h6
  rw [Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  rw [eq_div_iff (by positivity), mul_comm]
  exact h5

/-! ## The incomplete gamma functions -/

/-- The lower *incomplete gamma function* `γ(a, x) = ∫_0^x e ^ (-t) t ^ (a - 1) dt`, for
`Re a > 0` and `x > 0`. It is `Complex.partialGamma` of Mathlib.

Partial: This is the lower function. The upper one is left out here, it is `upperGamma`. -/
@[book "def:gmfn-incomplete"]
noncomputable def lowerGamma (a : ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)

/-- The upper *incomplete gamma function* `Γ(a, x) = ∫_x^∞ e ^ (-t) t ^ (a - 1) dt`, for `a ∈ ℂ`
and `x > 0`.

Partial: This is the upper function. The lower one is left out here, it is `lowerGamma`. -/
@[book "def:gmfn-incomplete"]
noncomputable def upperGamma (a : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi x, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)

/-- The lower function is `Complex.partialGamma` of Mathlib. -/
theorem lowerGamma_eq_partialGamma (a : ℂ) (x : ℝ) : lowerGamma a x = Complex.partialGamma a x := by
  simp only [lowerGamma, Complex.partialGamma, Complex.ofReal_exp, Complex.ofReal_neg]

/-- For `Re a > 0` the two incomplete functions add up to `Γ(a)`. -/
theorem lowerGamma_add_upperGamma {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    lowerGamma a x + upperGamma a x = Complex.Gamma a := by
  have hi := Complex.GammaIntegral_convergent ha
  rw [Complex.Gamma_eq_integral ha, Complex.GammaIntegral, lowerGamma, upperGamma,
    intervalIntegral.integral_of_le hx.le,
    ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hx.le)),
    Ioc_union_Ioi_eq_Ioi hx.le]

/-- For `Re a > 0` the factorials satisfy `(Re a) n! ≤ |a (a + 1) ⋯ (a + n)|`. -/
theorem re_mul_factorial_le_norm_ascPochhammer {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    a.re * n ! ≤ ‖(ascPochhammer ℂ (n + 1)).eval a‖ := by
  induction n with
  | zero => simpa using Complex.re_le_norm a
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ]
    have h : ((n + 1 : ℕ) : ℝ) ≤ ‖a + (n + 1 : ℕ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp [ha.le]
    calc a.re * ((n + 1) * n ! : ℕ) = a.re * n ! * (n + 1 : ℕ) := by push_cast; ring
      _ ≤ _ := mul_le_mul ih h (by positivity) (norm_nonneg _)

/-- The lower function after `N` steps of the rule `a γ(a, x) = γ(a + 1, x) + e ^ (-x) x ^ a`. -/
theorem lowerGamma_eq_sum_add {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    lowerGamma a x = (x : ℂ) ^ a * Real.exp (-x) *
        ∑ n ∈ Finset.range N, (x : ℂ) ^ n / (ascPochhammer ℂ (n + 1)).eval a +
      lowerGamma (a + N) x / (ascPochhammer ℂ N).eval a := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hne (n : ℕ) : (ascPochhammer ℂ (n + 1)).eval a ≠ 0 := by
    have := re_mul_factorial_le_norm_ascPochhammer ha n
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) this)
  induction N with
  | zero => simp
  | succ N ih =>
    have hre : 0 < (a + N).re := by
      rw [Complex.add_re, Complex.natCast_re]
      positivity
    have hs := Complex.partialGamma_add_one hre hx.le
    simp only [← lowerGamma_eq_partialGamma] at hs
    have haN : a + N ≠ 0 := fun h => by simp [h] at hre
    have hP := ascPochhammer_succ_eval N a
    have h1 := hne N
    rw [hP] at h1
    have hP0 : (ascPochhammer ℂ N).eval a ≠ 0 := left_ne_zero_of_mul h1
    rw [ih, Finset.sum_range_succ, hP]
    push_cast
    rw [← add_assoc a, hs, Complex.cpow_add _ _ hx', Complex.cpow_natCast]
    push_cast
    field_simp
    ring

/-- *Series for the lower function.* For `Re a > 0` and `x > 0`,
`γ(a, x) = x ^ a e ^ (-x) ∑_n x ^ n / (a)_{n + 1}`. -/
@[book "prop:gmfn-incomplete-series"]
theorem gmfn_incomplete_series {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => (x : ℂ) ^ a * Real.exp (-x) *
      ((x : ℂ) ^ n / (ascPochhammer ℂ (n + 1)).eval a)) (lowerGamma a x) := by
  have hexp := Real.summable_pow_div_factorial x
  have hb (n : ℕ) : ‖(x : ℂ) ^ n / (ascPochhammer ℂ (n + 1)).eval a‖ ≤
      (a.re)⁻¹ * (x ^ n / n !) := by
    have h := re_mul_factorial_le_norm_ascPochhammer ha n
    rw [norm_div, norm_pow, Complex.norm_of_nonneg hx.le]
    calc x ^ n / ‖(ascPochhammer ℂ (n + 1)).eval a‖ ≤ x ^ n / (a.re * n !) := by gcongr
      _ = _ := by field_simp
  have hsum : Summable fun n : ℕ => (x : ℂ) ^ a * Real.exp (-x) *
      ((x : ℂ) ^ n / (ascPochhammer ℂ (n + 1)).eval a) :=
    (Summable.of_norm_bounded (hexp.mul_left _) hb).mul_left _
  rw [hsum.hasSum_iff_tendsto_nat]
  have hrem : Tendsto (fun N : ℕ => lowerGamma (a + (N + 1 : ℕ)) x /
      (ascPochhammer ℂ (N + 1)).eval a) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => x ^ a.re * x * (a.re)⁻¹ * (x ^ N / N !)) atTop (𝓝 0) := by
      simpa using hexp.tendsto_atTop_zero.const_mul (x ^ a.re * x * (a.re)⁻¹)
    refine squeeze_zero_norm (fun N => ?_) hlim
    have h1 : ‖lowerGamma (a + (N + 1 : ℕ)) x‖ ≤ x ^ (a.re + N) * |x - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le hx.le] at ht
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      have h2 : (a + (N + 1 : ℕ) - 1).re = a.re + N := by
        rw [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
        push_cast
        ring
      rw [h2]
      calc Real.exp (-t) * t ^ (a.re + N) ≤ 1 * x ^ (a.re + N) := by
            refine mul_le_mul (Real.exp_le_one_iff.2 (by linarith [ht.1])) ?_ ?_ zero_le_one
            · exact Real.rpow_le_rpow ht.1.le ht.2 (by positivity)
            · exact Real.rpow_nonneg ht.1.le _
        _ = _ := one_mul _
    have h := re_mul_factorial_le_norm_ascPochhammer ha N
    rw [sub_zero, abs_of_pos hx, Real.rpow_add hx, Real.rpow_natCast] at h1
    rw [norm_div]
    calc _ ≤ x ^ a.re * x ^ N * x / (a.re * N !) := by gcongr
      _ = _ := by field_simp
  have h3 : Tendsto (fun N : ℕ => lowerGamma a x - lowerGamma (a + (N + 1 : ℕ)) x /
      (ascPochhammer ℂ (N + 1)).eval a) atTop (𝓝 (lowerGamma a x)) := by
    simpa using hrem.const_sub (lowerGamma a x)
  refine (tendsto_add_atTop_iff_nat 1).1 (h3.congr fun N => ?_)
  rw [← Finset.mul_sum, sub_eq_iff_eq_add]
  exact lowerGamma_eq_sum_add ha hx (N + 1)

/-! ## The error functions -/

/-- For `x ∈ ℝ` the *error function* is `erf x = 2 / √π * ∫_0^x e ^ (-t ^ 2) dt`.

Partial: This is the function `erf`. The complementary function is left out here, it is `erfc`. -/
@[book "def:gmfn-erf"]
noncomputable def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- The complementary error function `erfc x = 1 - erf x`.

Partial: This is the complementary function, as `1 - erf x`. Two parts are left out here: the
function `erf`, and the form with the integral over `(x, ∞)`, which is `erfc_eq_integral`. -/
@[book "def:gmfn-erf"]
noncomputable def erfc (x : ℝ) : ℝ := 1 - erf x

/-- The Gauss function is integrable on the line. -/
theorem integrable_exp_neg_sq : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
  simpa using integrable_exp_neg_mul_sq one_pos

/-- `erfc x = 2 / √π * ∫_x^∞ e ^ (-t ^ 2) dt`. -/
theorem erfc_eq_integral (x : ℝ) : erfc x = 2 / √π * ∫ t in Ioi x, Real.exp (-t ^ 2) := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have h2 := intervalIntegral.integral_Ioi_sub_Ioi' (f := fun t : ℝ => Real.exp (-t ^ 2)) (a := 0)
    (b := x) (μ := volume) integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn
  have hp : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [erfc, erf, ← h2, h1]
  field_simp
  ring

/-- The derivative of `erfc`. -/
theorem hasDerivAt_erfc (x : ℝ) : HasDerivAt erfc (-(2 / √π * Real.exp (-x ^ 2))) x := by
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop
  exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul _).const_sub 1

/-- `erfc x → 0` as `x → ∞`. -/
theorem tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hp : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 := intervalIntegral_tendsto_integral_Ioi 0
    (integrable_exp_neg_sq.integrableOn (s := Ioi 0)) tendsto_id
  rw [h1] at h2
  have h3 := (h2.const_mul (2 / √π)).const_sub 1
  have h4 : 1 - 2 / √π * (√π / 2) = 0 := by
    field_simp
    ring
  rw [h4] at h3
  exact h3

/-- A function on `(0, ∞)` with a negative derivative and the limit `0` at `∞` is positive. -/
theorem pos_of_deriv_neg_of_tendsto_zero {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x) (hf' : ∀ x : ℝ, 0 < x → f' x < 0)
    (hl : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have ha : StrictAntiOn f (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hf y hy).deriv]
    exact hf' y hy
  have h1 : 0 ≤ f (x + 1) := by
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact ha.antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hy
  exact h1.trans_lt (ha (mem_Ioi.2 hx) (mem_Ioi.2 (by linarith)) (by linarith))

/-- *Bounds for the complementary error function.* For all `x > 0`,
`x e ^ (-x ^ 2) / (√π (x ^ 2 + 1 / 2)) < erfc x < e ^ (-x ^ 2) / (x √π)`. -/
@[book "prop:gmfn-erfc-bounds"]
theorem gmfn_erfc_bounds {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-x ^ 2) / (√π * (x ^ 2 + 1 / 2)) < erfc x ∧
      erfc x < Real.exp (-x ^ 2) / (x * √π) := by
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have he (y : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2))
      (Real.exp (-y ^ 2) * (-(2 * y))) y := by
    simpa using ((hasDerivAt_pow 2 y).neg).exp
  have hlim : Tendsto (fun y : ℝ => Real.exp (-y ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
  constructor
  · rw [← sub_pos]
    refine pos_of_deriv_neg_of_tendsto_zero
      (f := fun y => erfc y - y * Real.exp (-y ^ 2) / (√π * (y ^ 2 + 1 / 2)))
      (f' := fun y => -(Real.exp (-y ^ 2) / (√π * (y ^ 2 + 1 / 2) ^ 2)))
      (fun y hy => ?_) (fun y hy => ?_) ?_ hx
    · have hd : √π * (y ^ 2 + 1 / 2) ≠ 0 := by positivity
      refine ((hasDerivAt_erfc y).sub (((hasDerivAt_id y).mul (he y)).div
        (((hasDerivAt_pow 2 y).add_const (1 / 2 : ℝ)).const_mul √π) hd)).congr_deriv ?_
      have h2 : y ^ 2 + 1 / 2 ≠ 0 := by positivity
      simp only [id, Pi.mul_apply]
      field_simp
      ring
    · have : 0 < Real.exp (-y ^ 2) / (√π * (y ^ 2 + 1 / 2) ^ 2) := by positivity
      linarith
    · have h0 : Tendsto (fun y : ℝ => y * Real.exp (-y ^ 2) / (√π * (y ^ 2 + 1 / 2))) atTop
          (𝓝 0) := by
        have hl2 : Tendsto (fun y : ℝ => 1 / √π * Real.exp (-y ^ 2)) atTop (𝓝 0) := by
          simpa using hlim.const_mul (1 / √π)
        refine squeeze_zero' ?_ ?_ hl2
        · filter_upwards [eventually_gt_atTop 0] with y hy
          positivity
        · filter_upwards [eventually_gt_atTop 0] with y hy
          have h3 : y ≤ y ^ 2 + 1 / 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
          rw [div_le_iff₀ (by positivity)]
          have h4 : 1 / √π * Real.exp (-y ^ 2) * (√π * (y ^ 2 + 1 / 2)) =
              (y ^ 2 + 1 / 2) * Real.exp (-y ^ 2) := by field_simp
          rw [h4]
          gcongr
      simpa using tendsto_erfc_atTop.sub h0
  · rw [← sub_pos]
    refine pos_of_deriv_neg_of_tendsto_zero
      (f := fun y => Real.exp (-y ^ 2) / (y * √π) - erfc y)
      (f' := fun y => -(Real.exp (-y ^ 2) / (√π * y ^ 2)))
      (fun y hy => ?_) (fun y hy => ?_) ?_ hx
    · have hd : y * √π ≠ 0 := by positivity
      refine (((he y).div ((hasDerivAt_id y).mul_const √π) hd).sub
        (hasDerivAt_erfc y)).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    · have : 0 < Real.exp (-y ^ 2) / (√π * y ^ 2) := by positivity
      linarith
    · have h0 : Tendsto (fun y : ℝ => Real.exp (-y ^ 2) / (y * √π)) atTop (𝓝 0) :=
        hlim.div_atTop (tendsto_id.atTop_mul_const hp)
      simpa using h0.sub tendsto_erfc_atTop

end Math3.N23
