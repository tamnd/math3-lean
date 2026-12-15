/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Math3.Core
import Math3.N1.Ch06Intervals

/-!
# N1 Chapter 11: The fundamental theorem of calculus

This module states and proves the results of Chapter 11 of the volume N1.

* The integral is Mathlib's interval integral `∫ x in a..b, f x`, and "integrable on `[a, b]`"
  is Mathlib's `IntervalIntegrable f volume a b`. For the functions of the chapter this integral
  agrees with the Riemann integral of Chapter 10. Derivatives are Mathlib's `HasDerivAt` and
  `HasDerivWithinAt`; a derivative on `[a, b]` with one-sided derivatives at the ends is
  `HasDerivWithinAt _ _ (Set.Icc a b) x` at each `x ∈ [a, b]`.
* The integral function, its Lipschitz bound and its uniform continuity.
* The first form of the fundamental theorem, and its corollary for continuous integrands.
* Antiderivatives, their existence for continuous functions, uniqueness up to a constant on an
  interval, and the second form of the fundamental theorem.
* Integration by parts, substitution and linear substitutions.
* The logarithm `ℓ(x) = ∫₁ˣ dt/t` and its rules.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology MeasureTheory

/-! ### The integral as a function of its upper end -/

/-- Integral function: let `f` be integrable on `[a, b]`. The integral function of `f` with the
base point `a` is the function `F : [a, b] → ℝ` with `F(x) = ∫ₐˣ f(t) dt`. In particular
`F(a) = 0`.

In Lean: `F` is defined on all of `ℝ` with Mathlib's interval integral `∫ t in a..x, f t`, which
agrees with the Riemann integral of the book for the functions of the chapter. For `x < a` it is
`-∫ t in x..a, f t`, the orientation convention of Chapter 10. -/
@[book "def:integral-function"]
noncomputable def ftcIntegralFunction (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun x => ∫ t in a..x, f t

theorem ftcIntegralFunction_apply (f : ℝ → ℝ) (a x : ℝ) :
    ftcIntegralFunction f a x = ∫ t in a..x, f t :=
  rfl

/-- The integral function vanishes at its base point: `F(a) = 0`. -/
theorem ftcIntegralFunction_base (f : ℝ → ℝ) (a : ℝ) : ftcIntegralFunction f a a = 0 :=
  intervalIntegral.integral_same

/-- The integral function is continuous: let `f` be integrable on `[a, b]`, with `|f(t)| ≤ B`
for all `t ∈ [a, b]`, and let `F` be its integral function. Then `|F(y) - F(x)| ≤ B |y - x|`
for all `x, y ∈ [a, b]`. In particular `F` is uniformly continuous on `[a, b]`.

In Lean: the integral is Mathlib's interval integral, which agrees with the Riemann integral of
the book for the functions of the chapter. Uniform continuity is `IvlUniformlyContinuous` of
Chapter 6. -/
@[book "prop:integral-function-continuous"]
theorem ftc_integral_function_continuous {f : ℝ → ℝ} {a b B : ℝ}
    (hf : IntervalIntegrable f volume a b) (hB : ∀ t ∈ Icc a b, |f t| ≤ B) :
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |ftcIntegralFunction f a y - ftcIntegralFunction f a x| ≤ B * |y - x|) ∧
    IvlUniformlyContinuous (ftcIntegralFunction f a) (Icc a b) := by
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |ftcIntegralFunction f a y - ftcIntegralFunction f a x| ≤ B * |y - x| := by
    intro x hx y hy
    have hax : IntervalIntegrable f volume a x :=
      hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx))
    have hay : IntervalIntegrable f volume a y :=
      hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hy))
    rw [ftcIntegralFunction_apply, ftcIntegralFunction_apply,
      intervalIntegral.integral_interval_sub_left hay hax, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact hB t (uIcc_subset_Icc hx hy (uIoc_subset_uIcc ht))
  refine ⟨hlip, fun ε hε => ⟨ε / (|B| + 1), by positivity, fun x hx y hy hxy => ?_⟩⟩
  have h1 := hlip y hy x hx
  have h2 : B * |x - y| ≤ |B| * |x - y| :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _)
  have h3 : |B| * |x - y| ≤ |B| * (ε / (|B| + 1)) :=
    mul_le_mul_of_nonneg_left hxy.le (abs_nonneg _)
  have h4 : |B| * (ε / (|B| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg B]
  linarith

/-! ### The first form of the fundamental theorem -/

/-- Fundamental theorem of calculus, first form: let `f` be integrable on `[a, b]`, and let
`F(x) = ∫ₐˣ f` be its integral function. If `f` is continuous at a point `c ∈ [a, b]`, then `F`
is differentiable at `c` and `F'(c) = f(c)`. At `c = a` and `c = b` the derivative is the
one-sided derivative.

In Lean: the integral is Mathlib's interval integral, which agrees with the Riemann integral of
the book for the functions of the chapter. Continuity of `f : [a, b] → ℝ` at `c` is
`ContinuousWithinAt f (Icc a b) c`. The derivative on `[a, b]` is `HasDerivWithinAt` for the set
`Icc a b`, which is one-sided at the ends; the second part says that it is the two-sided
derivative `HasDerivAt` at the inner points. -/
@[book "thm:ftc-first"]
theorem ftc_first {f : ℝ → ℝ} {a b c : ℝ} (hf : IntervalIntegrable f volume a b)
    (hc : c ∈ Icc a b) (hcont : ContinuousWithinAt f (Icc a b) c) :
    HasDerivWithinAt (ftcIntegralFunction f a) (f c) (Icc a b) c ∧
      (c ∈ Ioo a b → HasDerivAt (ftcIntegralFunction f a) (f c) c) := by
  have hab : a ≤ b := hc.1.trans hc.2
  have hint : IntegrableOn f (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf
  have hac : IntervalIntegrable f volume a c :=
    hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hc))
  have : Fact (c ∈ Icc a b) := ⟨hc⟩
  have hmeas : StronglyMeasurableAtFilter f (𝓝[Icc a b] c) volume :=
    ⟨Icc a b, self_mem_nhdsWithin, hint.aestronglyMeasurable⟩
  have h : HasDerivWithinAt (ftcIntegralFunction f a) (f c) (Icc a b) c :=
    intervalIntegral.integral_hasDerivWithinAt_right hac hmeas hcont
  exact ⟨h, fun hc' => h.hasDerivAt (Icc_mem_nhds hc'.1 hc'.2)⟩

/-- Continuous integrands: if `f` is continuous on `[a, b]`, then its integral function `F` is
differentiable on `[a, b]`, and `F' = f`.

In Lean: the integral is Mathlib's interval integral, which agrees with the Riemann integral of
the book for continuous functions. The derivative on `[a, b]` is `HasDerivWithinAt` for the set
`Icc a b`, one-sided at the ends. -/
@[book "cor:ftc-continuous"]
theorem ftc_continuous {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt (ftcIntegralFunction f a) (f x) (Icc a b) x := by
  intro x hx
  have hint : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable_of_Icc (hx.1.trans hx.2)
  exact (ftc_first hint hx (hf x hx)).1

/-! ### Antiderivatives and the second form -/

/-- Antiderivative: let `f` be a function on an interval `I`. A function `G` on `I` is an
antiderivative of `f` on `I` when `G` is differentiable on `I` and `G'(x) = f(x)` for all
`x ∈ I`. If `I` contains an end point, the derivative there is one-sided.

In Lean: the derivative on `I` is `HasDerivWithinAt G (f x) I x`, which is one-sided at an end
point of `I` and the usual derivative at an inner point. -/
@[book "def:antiderivative"]
def FtcIsAntiderivative (G f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt G (f x) I x

/-- On an open set, an antiderivative is a function with the derivative `f` in Mathlib's sense
`HasDerivAt`. -/
theorem ftcIsAntiderivative_iff_of_isOpen {G f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) :
    FtcIsAntiderivative G f I ↔ ∀ x ∈ I, HasDerivAt G (f x) x :=
  ⟨fun h x hx => (h x hx).hasDerivAt (hI.mem_nhds hx),
    fun h x hx => (h x hx).hasDerivWithinAt⟩

/-- Continuous functions have antiderivatives: each continuous function `f` on `[a, b]` has an
antiderivative on `[a, b]`, namely its integral function `F(x) = ∫ₐˣ f`.

In Lean: the integral is Mathlib's interval integral, which agrees with the Riemann integral of
the book for continuous functions. -/
@[book "cor:ftc-antiderivative-exists"]
theorem ftc_antiderivative_exists {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    FtcIsAntiderivative (ftcIntegralFunction f a) f (Icc a b) :=
  ftc_continuous hf

/-- Antiderivatives differ by a constant: let `G` and `H` be antiderivatives of the same function
`f` on an interval `I`. Then there is a constant `C` with `G(x) = H(x) + C` for all `x ∈ I`.

In Lean: an interval is a set with `Set.OrdConnected`. -/
@[book "prop:antiderivatives-differ-by-constant"]
theorem ftc_antiderivatives_differ_by_constant {G H f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hG : FtcIsAntiderivative G f I) (hH : FtcIsAntiderivative H f I) :
    ∃ C : ℝ, ∀ x ∈ I, G x = H x + C := by
  have hD : ∀ x ∈ I, HasDerivWithinAt (fun y => G y - H y) 0 I x := by
    intro x hx
    have h := (hG x hx).sub (hH x hx)
    rw [sub_self] at h
    exact h
  have key : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → G y - H y = G x - H x := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ I := hI.out hx hy
    have hcont : ContinuousOn (fun y => G y - H y) (Icc x y) := fun z hz =>
      (hD z (hsub hz)).continuousWithinAt.mono hsub
    have hderiv : ∀ z ∈ Ico x y, HasDerivWithinAt (fun y => G y - H y) 0 (Ici z) z :=
      fun z hz => (hD z (hsub (Ico_subset_Icc_self hz))).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hz.2) ((Icc_subset_Icc_left hz.1).trans hsub))
    exact constant_of_has_deriv_right_zero hcont hderiv y (right_mem_Icc.mpr hxy)
  rcases I.eq_empty_or_nonempty with hI0 | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp [hI0]⟩
  · refine ⟨G x₀ - H x₀, fun x hx => ?_⟩
    rcases le_total x x₀ with h | h
    · linarith [key x hx x₀ hx₀ h]
    · linarith [key x₀ hx₀ x hx h]

/-- Fundamental theorem of calculus, second form: let `G` be differentiable on `[a, b]`, and let
its derivative `G'` be integrable on `[a, b]`. Then `∫ₐᵇ G'(x) dx = G(b) - G(a)`.

In Lean: the derivative `G'` is a function `g` with `FtcIsAntiderivative G g (Icc a b)`, one-sided
at the ends. The integral is Mathlib's interval integral, which agrees with the Riemann integral
of the book for Riemann integrable functions. -/
@[book "thm:ftc-second"]
theorem ftc_second {G g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : FtcIsAntiderivative G g (Icc a b)) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, g x = G b - G a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hG x hx).continuousWithinAt)
    (fun x hx => (hG x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hg

/-! ### Integration by parts -/

/-- Integration by parts: let `f` and `g` be differentiable on `[a, b]`, with `f'` and `g'`
integrable on `[a, b]`. Then `∫ₐᵇ f(x) g'(x) dx = [f g]ₐᵇ - ∫ₐᵇ f'(x) g(x) dx`.

In Lean: the derivatives are functions `f'` and `g'` with `FtcIsAntiderivative f f' (Icc a b)`
and `FtcIsAntiderivative g g' (Icc a b)`, one-sided at the ends, and `[f g]ₐᵇ` is
`f b * g b - f a * g a`. The integral is Mathlib's interval integral, which agrees with the
Riemann integral of the book for Riemann integrable functions. -/
@[book "thm:integration-by-parts"]
theorem ftc_integration_by_parts {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : FtcIsAntiderivative f f' (Icc a b)) (hg : FtcIsAntiderivative g g' (Icc a b))
    (hf' : IntervalIntegrable f' volume a b) (hg' : IntervalIntegrable g' volume a b) :
    ∫ x in a..b, f x * g' x = (f b * g b - f a * g a) - ∫ x in a..b, f' x * g x := by
  rw [← uIcc_of_le hab] at hf hg
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hf hg hf' hg'

/-! ### Substitution -/

/-- Substitution: let `g` be differentiable on `[a, b]` with a continuous derivative `g'`. Let
`f` be continuous on an interval `J` that contains `g([a, b])`. Then
`∫ₐᵇ f(g(x)) g'(x) dx = ∫_{g(a)}^{g(b)} f(u) du`.

In Lean: the derivative `g'` is a function with `FtcIsAntiderivative g g' (Icc a b)`, one-sided
at the ends. The set `J` may be any set that contains `g([a, b])`; the proof does not need it
to be an interval. The integral is Mathlib's interval integral, which agrees with the Riemann
integral of the book for continuous functions. -/
@[book "thm:substitution"]
theorem ftc_substitution {f g g' : ℝ → ℝ} {a b : ℝ} {J : Set ℝ} (hab : a ≤ b)
    (hg : FtcIsAntiderivative g g' (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hf : ContinuousOn f J) (hJ : g '' Icc a b ⊆ J) :
    ∫ x in a..b, f (g x) * g' x = ∫ u in g a..g b, f u := by
  have hcont : ContinuousOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (hg x hx).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt g (g' x) (Ioi x) x := by
    intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact ((hg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  have hg'' : ContinuousOn g' (uIcc a b) := by
    rwa [uIcc_of_le hab]
  have hf' : ContinuousOn f (g '' uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf.mono hJ
  exact intervalIntegral.integral_comp_mul_deriv'' hcont hderiv hg'' hf'

/-- Linear substitutions: let `f` be continuous on an interval that contains the points
`c a + d` and `c b + d` and all points between them, and let `c ≠ 0`. Then
`∫ₐᵇ f(c x + d) dx = (1/c) ∫_{ca+d}^{cb+d} f(u) du`. In particular
`∫ₐᵇ f(x + d) dx = ∫_{a+d}^{b+d} f(u) du` (a shift) and
`∫ₐᵇ f(c x) dx = (1/c) ∫_{ca}^{cb} f(u) du` (a stretch).

In Lean: Mathlib's interval integral satisfies these rules for every function `f`, so the
statement has no hypothesis on `f`. For continuous `f` this integral agrees with the Riemann
integral of the book. -/
@[book "cor:ftc-linear-substitution"]
theorem ftc_linear_substitution (f : ℝ → ℝ) (a b d : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∫ x in a..b, f (c * x + d) = c⁻¹ * ∫ u in c * a + d..c * b + d, f u) ∧
    (∫ x in a..b, f (x + d) = ∫ u in a + d..b + d, f u) ∧
    (∫ x in a..b, f (c * x) = c⁻¹ * ∫ u in c * a..c * b, f u) :=
  ⟨intervalIntegral.integral_comp_mul_add f hc d, intervalIntegral.integral_comp_add_right f d,
    intervalIntegral.integral_comp_mul_left f hc⟩

/-! ### The logarithm as an integral -/

/-- The function `ℓ(x) = ∫₁ˣ dt/t` for `x > 0`, with the orientation convention for `x < 1`.

In Lean: the integral is Mathlib's interval integral, which agrees with the Riemann integral of
the book for the continuous function `1/t` on intervals of `(0, ∞)`. -/
noncomputable def ftcLog (x : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..x, t⁻¹

/-- For `x > 0`, the function `ℓ` is Mathlib's natural logarithm `Real.log`. -/
theorem ftcLog_eq_log {x : ℝ} (hx : 0 < x) : ftcLog x = Real.log x := by
  rw [ftcLog, integral_inv_of_pos one_pos hx, div_one]

/-- The rules of the logarithm: the function `ℓ : (0, ∞) → ℝ`, `ℓ(x) = ∫₁ˣ dt/t`, has the
following properties.

1. `ℓ(1) = 0`, and `ℓ` is differentiable on `(0, ∞)` with `ℓ'(x) = 1/x`.
2. `ℓ` is strictly increasing.
3. `ℓ(ab) = ℓ(a) + ℓ(b)` for all `a, b > 0`.
4. `ℓ(1/a) = -ℓ(a)`, and `ℓ(aⁿ) = n ℓ(a)` for all `a > 0` and all integers `n`.
5. `1/2 ≤ ℓ(2) ≤ 1`, and `ℓ` maps `(0, ∞)` onto `ℝ`.

In Lean: `ℓ` is `ftcLog`, and strictly increasing is `IvlStrictlyIncreasing` of Chapter 6 on
`Set.Ioi 0`. The proof goes through `ftcLog_eq_log` and the rules of Mathlib's `Real.log`. -/
@[book "prop:ftc-log-properties"]
theorem ftc_log_properties :
    (ftcLog 1 = 0 ∧ ∀ x : ℝ, 0 < x → HasDerivAt ftcLog x⁻¹ x) ∧
    IvlStrictlyIncreasing ftcLog (Ioi 0) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → ftcLog (a * b) = ftcLog a + ftcLog b) ∧
    (∀ a : ℝ, 0 < a → ftcLog a⁻¹ = -ftcLog a ∧ ∀ n : ℤ, ftcLog (a ^ n) = n * ftcLog a) ∧
    ((1 / 2 : ℝ) ≤ ftcLog 2 ∧ ftcLog 2 ≤ 1) ∧ ftcLog '' Ioi 0 = univ := by
  refine ⟨⟨intervalIntegral.integral_same, fun x hx => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ftcLog =ᶠ[𝓝 x] Real.log :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => ftcLog_eq_log hy
    exact (Real.hasDerivAt_log hx.ne').congr_of_eventuallyEq h
  · intro x hx y hy hxy
    rw [ftcLog_eq_log hx, ftcLog_eq_log hy]
    exact Real.log_lt_log hx hxy
  · intro a b ha hb
    rw [ftcLog_eq_log (mul_pos ha hb), ftcLog_eq_log ha, ftcLog_eq_log hb,
      Real.log_mul ha.ne' hb.ne']
  · intro a ha
    refine ⟨?_, fun n => ?_⟩
    · rw [ftcLog_eq_log (inv_pos.mpr ha), ftcLog_eq_log ha, Real.log_inv]
    · rw [ftcLog_eq_log (zpow_pos ha n), ftcLog_eq_log ha, Real.log_zpow]
  · rw [ftcLog_eq_log two_pos]
    have h1 := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    constructor
    · linarith [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num]
    · linarith
  · refine eq_univ_of_forall fun y => ⟨Real.exp y, Real.exp_pos y, ?_⟩
    rw [ftcLog_eq_log (Real.exp_pos y), Real.log_exp]

end Math3.N1
