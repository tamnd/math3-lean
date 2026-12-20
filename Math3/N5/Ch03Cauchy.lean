/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.N5.Ch01Holomorphic

/-!
# N5 Chapter 3: Cauchy's Theorem

The statements of Chapter 3 of N5 Complex Analysis. A curve is a function `γ : ℝ → ℂ` on an
interval `[a, b]`, and the contour integral is `∫_a^b γ'(t) f(γ(t)) dt` with Mathlib's `deriv γ`.
At the finitely many corners of a piecewise smooth curve `deriv γ` has the value `0`, and these
points do not change the integral. The integral over the circle `C(c, R)` is Mathlib's
`∮ z in C(c, R), f z`, which is this integral for the curve `circleMap c R` on `[0, 2π]`.

These statements are not stated here: the rules of the contour integral
`prop:cint-reparametrization`, the uniform limits `prop:cint-uniform-limit`, the difference
quotient `lem:cint-derivative-integral`, the existence of primitives `thm:cint-primitive-exists`,
the primitives on star-shaped sets `cor:cint-primitive-star`, the form of Cauchy's theorem by
Green's theorem `prop:cint-green`, the properties of the index `thm:cint-index-integer`, Cauchy's
theorem for homotopic curves `thm:cint-homotopy` and for simply connected regions
`thm:cint-simply-connected`, and the general form `thm:cint-general`.
-/

namespace Math3.N5

open Set Filter Topology MeasureTheory Interval

/-! ### Contour integrals -/

/-- The contour integral of `f` along `γ : [a, b] → ℂ` is `∫_a^b f(γ(t)) γ'(t) dt`.

In Lean: the integral of `γ'(t) • f(γ(t))`, in the form of Mathlib's `circleIntegral`, see
`circleIntegral_eq_contourIntegralBook`. -/
@[book "def:cint-contour-integral"]
noncomputable def contourIntegralBook (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, deriv γ t • f (γ t)

/-- The integral over a circle is the contour integral along `circleMap c R` on `[0, 2π]`. -/
theorem circleIntegral_eq_contourIntegralBook (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), f z) = contourIntegralBook f (circleMap c R) 0 (2 * Real.pi) :=
  rfl

/-- **Proposition (integrals of powers over circles).** `∮_{C(c, r)} (z - c)^n dz` is `2πi` for
`n = -1` and `0` for the other integers `n`. -/
@[book "prop:cint-circle-powers"]
theorem circle_integral_powers (c : ℂ) {r : ℝ} (hr : 0 < r) (n : ℤ) :
    (∮ z in C(c, r), (z - c) ^ n) = if n = -1 then 2 * Real.pi * Complex.I else 0 := by
  split_ifs with h
  · subst h
    simp only [zpow_neg_one]
    exact circleIntegral.integral_sub_center_inv c hr.ne'
  · exact circleIntegral.integral_sub_zpow_of_ne h c c r

/-- **Lemma (the modulus of an integral).** `|∫_a^b g| ≤ ∫_a^b |g|`. -/
@[book "lem:cint-modulus-integral"]
theorem norm_integral_le {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, g t‖ ≤ ∫ t in a..b, ‖g t‖ :=
  intervalIntegral.norm_integral_le_integral_norm hab

/-- **Theorem (the length estimate).** If `|f| ≤ M` on the trace of `γ`, then
`|∫_γ f dz| ≤ M L(γ)`.

In Lean: the length is `∫_a^b |γ'(t)| dt`, which is assumed integrable. -/
@[book "thm:cint-estimate"]
theorem contour_estimate {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hγ : IntervalIntegrable (fun t => ‖deriv γ t‖) volume a b)
    (hf : ∀ t ∈ Icc a b, ‖f (γ t)‖ ≤ M) :
    ‖contourIntegralBook f γ a b‖ ≤ M * ∫ t in a..b, ‖deriv γ t‖ := by
  rw [contourIntegralBook, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht => ?_)
    (hγ.const_mul M)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf t (Ioc_subset_Icc_self ht)) (norm_nonneg _)

/-- **Theorem (the length estimate).** The form for a circle, of length `2πR`. -/
@[book "thm:cint-estimate"]
theorem circle_estimate {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖∮ z in C(c, R), f z‖ ≤ 2 * Real.pi * R * M :=
  circleIntegral.norm_integral_le_of_norm_le_const hR hf

/-! ### Primitives -/

/-- A primitive of `f` on an open set `U` is a holomorphic function `F` on `U` with `F' = f`.

In Lean: `F` has the derivative `f z` at each `z ∈ U`. This is Mathlib's
`∃ F, ∀ z ∈ U, HasDerivAt F (f z) z`, the condition `Complex.IsExactOn f U`. -/
@[book "def:cint-primitive"]
def IsPrimitiveBook (F f : ℂ → ℂ) (U : Set ℂ) : Prop := ∀ z ∈ U, HasDerivAt F (f z) z

/-- **Theorem (integrals of derivatives).** If `F` is a primitive of `f` on `U` and `γ` is a curve
in `U`, then `∫_γ f dz = F(γ(b)) - F(γ(a))`.

In Lean: for a curve `γ` that is differentiable at each point of `[a, b]`, with an integrable
integrand. -/
@[book "thm:cint-primitive-integral"]
theorem integral_of_primitive {F f : ℂ → ℂ} {U : Set ℂ} (hF : IsPrimitiveBook F f U)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
    (hU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hint : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b) :
    contourIntegralBook f γ a b = F (γ b) - F (γ a) := by
  rw [contourIntegralBook]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ) (fun t ht => ?_) hint
  have h := (hF _ (hU t ht)).comp t (hγ t ht).hasDerivAt
  rw [smul_eq_mul, mul_comm]
  exact h

/-- **Theorem (Goursat's theorem).** The integral of a holomorphic function over the boundary of
a triangle in `U` is `0`.

In Lean: Mathlib's form for the boundary of a rectangle with the corners `z` and `w`, as the sum of
its four sides. -/
@[book "thm:cint-goursat"]
theorem goursat_rect (f : ℂ → ℂ) (z w : ℂ)
    (H : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
        (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
      Complex.I • (∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in z.im..w.im, f (z.re + y * Complex.I)) = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w H

/-- **Theorem (Cauchy's theorem for star-shaped sets).** A holomorphic function on a disc has a
primitive there.

In Lean: the case of an open disc. -/
@[book "thm:cint-cauchy-disc"]
theorem cauchy_disc_primitive {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) : ∃ F, IsPrimitiveBook F f (Metric.ball c r) :=
  hf.isExactOn_ball

/-- **Theorem (Cauchy's theorem for star-shaped sets).** The integral of a holomorphic function on
a disc along a closed curve in the disc is `0`.

In Lean: for a curve that is differentiable at each point of `[a, b]`, with an integrable
integrand. -/
@[book "thm:cint-cauchy-disc"]
theorem cauchy_disc {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball c r))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
    (hU : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball c r)
    (hint : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b) (hab : γ a = γ b) :
    contourIntegralBook f γ a b = 0 := by
  obtain ⟨F, hF⟩ := cauchy_disc_primitive hf
  rw [integral_of_primitive hF hγ hU hint, hab, sub_self]

/-- **Theorem (Cauchy's theorem for star-shaped sets).** The integral over a circle of a function
that is continuous on the closed disc and holomorphic on the open disc without one point `p` is
`0`. -/
@[book "thm:cint-cauchy-disc"]
theorem cauchy_circle {f : ℂ → ℂ} {c p : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : ContinuousOn f (Metric.closedBall c R))
    (hd : ∀ z ∈ Metric.ball c R \ {p}, DifferentiableAt ℂ f z) : (∮ z in C(c, R), f z) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR (countable_singleton p) hc hd

/-! ### The index and homotopy -/

/-- The index of a closed curve `γ` about `w` is `(2πi)⁻¹ ∮_γ dz / (z - w)`. -/
@[book "def:cint-index"]
noncomputable def indexBook (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * contourIntegralBook (fun z => (z - w)⁻¹) γ a b

/-- The circle `C(c, R)` has the index `1` about each point of the disc `D(c, R)`. -/
theorem indexBook_circle {c w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball c R) :
    indexBook (circleMap c R) 0 (2 * Real.pi) w = 1 := by
  have h : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [indexBook, ← circleIntegral_eq_contourIntegralBook,
    circleIntegral.integral_sub_inv_of_mem_ball hw, inv_mul_cancel₀ h]

/-- A homotopy of closed curves from `γ₀` to `γ₁` in `U` is a continuous map
`H : [0, 1] × [0, 1] → U` with `H(s, 0) = γ₀(s)`, `H(s, 1) = γ₁(s)` and `H(0, t) = H(1, t)`.

In Lean: a function on `ℝ × ℝ` with the conditions on the square. -/
@[book "def:cint-homotopy"]
def IsLoopHomotopyBook (U : Set ℂ) (γ₀ γ₁ : ℝ → ℂ) (H : ℝ × ℝ → ℂ) : Prop :=
  ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧ MapsTo H (Icc 0 1 ×ˢ Icc 0 1) U ∧
    ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = γ₀ s ∧ H (s, 1) = γ₁ s ∧ H (0, s) = H (1, s)

/-- Two closed curves are homotopic in `U` if there is a homotopy of closed curves between them
in `U`. -/
@[book "def:cint-homotopy"]
def AreHomotopicLoopsBook (U : Set ℂ) (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  ∃ H, IsLoopHomotopyBook U γ₀ γ₁ H

/-- A closed curve is null-homotopic in `U` if it is homotopic in `U` to a constant curve. -/
@[book "def:cint-homotopy"]
def IsNullHomotopicBook (U : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ c, AreHomotopicLoopsBook U γ fun _ => c

/-- A region `U` is simply connected if each closed curve in `U` is null-homotopic in `U`.

In Lean: the closed curves are the continuous maps on `[0, 1]` with `γ(0) = γ(1)`. Mathlib has
the form `IsSimplyConnected U` with the fundamental groupoid. -/
@[book "def:cint-simply-connected"]
def IsSimplyConnectedRegionBook (U : Set ℂ) : Prop :=
  IsRegionBook U ∧ ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) U → γ 0 = γ 1 →
    IsNullHomotopicBook U γ

/-- **Corollary (logarithms and roots).** On a simply connected region, a function `f` with no
zeros has a logarithm `g` with `e^g = f`, and an `m`-th root `h` with `h^m = f`.

In Lean: for a continuous `f` on an open set `U` with Mathlib's `IsSimplyConnected U`, there are
continuous `g` and `h`. That `g` and `h` are holomorphic when `f` is, is not stated. -/
@[book "cor:cint-log-simply-connected"]
theorem exists_log_root {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (h0 : 0 ∉ f '' U) :
    (∃ g : ℂ → ℂ, ContinuousOn g U ∧ ∀ z ∈ U, Complex.exp (g z) = f z) ∧
      ∀ m : ℕ, m ≠ 0 → ∃ h : ℂ → ℂ, ContinuousOn h U ∧ ∀ z, h z ^ m = f z := by
  refine ⟨?_, fun m hm => Complex.exists_continuousOn_pow_eq hUc hUo hf h0 hm⟩
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hf h0
  exact ⟨g, hg, fun z hz => he hz⟩

end Math3.N5
