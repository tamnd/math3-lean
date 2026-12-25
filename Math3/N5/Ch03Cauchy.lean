/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.N5.Ch01Holomorphic

/-!
# N5 Chapter 3: Cauchy's Theorem

The statements of Chapter 3 of N5 Complex Analysis. A curve is a function `γ : ℝ → ℂ` on an
interval `[a, b]`, and the contour integral is `∫_a^b γ'(t) f(γ(t)) dt` with Mathlib's `deriv γ`.
At the finitely many corners of a piecewise smooth curve `deriv γ` has the value `0`, and these
points do not change the integral. The integral over the circle `C(c, R)` is Mathlib's
`∮ z in C(c, R), f z`, which is this integral for the curve `circleMap c R` on `[0, 2π]`.

These statements are not stated here: the existence of primitives `thm:cint-primitive-exists`,
the properties of the index `thm:cint-index-integer`, Cauchy's theorem for homotopic curves
`thm:cint-homotopy` and for simply connected regions `thm:cint-simply-connected`, and the general
form `thm:cint-general`. The form of Cauchy's theorem by Green's theorem `prop:cint-green` is
stated only for rectangles.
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

/-- **Proposition (rules of the contour integral).** Let `γ`, `γ₁` and `γ₂` be piecewise smooth
curves, and let `f` and `g` be continuous on their traces. (1) The integral is linear: `∫_γ (αf
+ βg) dz = α ∫_γ f dz + β ∫_γ g dz`. (2) A reparametrization does not change the integral. (3)
The reversed curve changes its sign. (4) If `γ₁` ends where `γ₂` starts, then `∫_{γ₁ + γ₂} f dz
= ∫_{γ₁} f dz + ∫_{γ₂} f dz`.

In Lean: the first rule, for integrable integrands. The other rules are `contour_reparam`,
`contour_reverse` and `contour_concat`. -/
@[book "prop:cint-reparametrization"]
theorem contour_linear {f g : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} (α β : ℂ)
    (hf : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b)
    (hg : IntervalIntegrable (fun t => deriv γ t • g (γ t)) volume a b) :
    contourIntegralBook (fun z => α * f z + β * g z) γ a b =
      α * contourIntegralBook f γ a b + β * contourIntegralBook g γ a b := by
  have h := intervalIntegral.integral_add (hf.const_mul α) (hg.const_mul β)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [contourIntegralBook]
  rw [← h]
  congr 1
  funext t
  simp only [smul_eq_mul]
  ring

/-- **Proposition (rules of the contour integral).** A reparametrization does not change the
integral.

In Lean: the second rule, for a continuous `f`, a `C¹` curve `γ` and a `C¹` change of parameter
`φ : [c, d] → ℝ`. The integral along `γ ∘ φ` on `[c, d]` is the integral along `γ` on `[φ c, φ
d]`.

Partial: In rule 2 the function `f` is continuous on `ℂ` and the curve `γ` is continuously
differentiable. The case of a piecewise smooth curve in rule 2 is left out. -/
@[book "prop:cint-reparametrization"]
theorem contour_reparam {f : ℂ → ℂ} {γ : ℝ → ℂ} {φ φ' : ℝ → ℝ} {c d : ℝ}
    (hf : Continuous f) (hγ : ContDiff ℝ 1 γ)
    (hφ : ∀ t ∈ [[c, d]], HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' [[c, d]]) :
    contourIntegralBook f (γ ∘ φ) c d = contourIntegralBook f γ (φ c) (φ d) := by
  have hg : Continuous fun s => deriv γ s • f (γ s) :=
    (hγ.continuous_deriv le_rfl).smul (hf.comp hγ.continuous)
  have hφc : ContinuousOn φ [[c, d]] := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t => φ' t • (deriv γ (φ t) • f (γ (φ t)))) volume c d :=
    (hφ'.smul (hg.comp_continuousOn hφc)).intervalIntegrable
  have key : ∫ t in c..d, φ' t • (deriv γ (φ t) • f (γ (φ t))) =
      ∫ x in φ c..φ d, deriv γ x • f (γ x) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => ∫ x in φ c..φ t, deriv γ x • f (γ x))
      (fun t ht => (hg.integral_hasStrictDerivAt (φ c) (φ t)).hasDerivAt.scomp t (hφ t ht)) hint
    simpa using h
  rw [contourIntegralBook, contourIntegralBook, ← key]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hd : deriv (γ ∘ φ) t = φ' t • deriv γ (φ t) :=
    (((hγ.differentiable one_ne_zero) (φ t)).hasDerivAt.scomp t (hφ t ht)).deriv
  simp only [Function.comp_apply]
  rw [hd, smul_assoc]

/-- **Proposition (rules of the contour integral).** The reversed curve changes its sign:
`∫_{-γ} f dz = -∫_γ f dz`.

In Lean: the third rule. The reversed curve of `γ` on `[a, b]` is `t ↦ γ(a + b - t)`. -/
@[book "prop:cint-reparametrization"]
theorem contour_reverse (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    contourIntegralBook f (fun t => γ (a + b - t)) a b = -contourIntegralBook f γ a b := by
  simp only [contourIntegralBook, deriv_comp_const_sub, neg_smul]
  have h := intervalIntegral.integral_comp_sub_left (fun t => deriv γ t • f (γ t)) (a + b)
    (a := a) (b := b)
  simp only [add_sub_cancel_right, add_sub_cancel_left] at h
  rw [intervalIntegral.integral_neg, h]

/-- **Proposition (rules of the contour integral).** If `γ₁` ends where `γ₂` starts, then `∫_{γ₁
+ γ₂} f dz = ∫_{γ₁} f dz + ∫_{γ₂} f dz`.

In Lean: the fourth rule, with the sum of the curves as one curve `γ` on `[a, c]` that is `γ₁`
on `[a, b]` and `γ₂` on `[b, c]`. -/
@[book "prop:cint-reparametrization"]
theorem contour_concat {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b c : ℝ}
    (h1 : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b)
    (h2 : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume b c) :
    contourIntegralBook f γ a b + contourIntegralBook f γ b c = contourIntegralBook f γ a c :=
  intervalIntegral.integral_add_adjacent_intervals h1 h2

/-- The integrand of a contour integral is integrable when `γ` is continuous, `γ'` is integrable
and `f` is continuous on the trace. -/
theorem contourIntegralBook_intervalIntegrable {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hd : IntervalIntegrable (deriv γ) volume a b)
    (hf : ContinuousOn f (γ '' Icc a b)) :
    IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b := by
  have hc : ContinuousOn (fun t => f (γ t)) [[a, b]] := by
    rw [uIcc_of_le hab]
    exact hf.comp hγ (mapsTo_image _ _)
  simpa [smul_eq_mul] using hd.mul_continuousOn hc

/-- **Proposition (uniform limits).** Let `γ` be a piecewise smooth curve, and let `fₙ` be
continuous functions on `γ*` that converge uniformly on `γ*` to `f`. Then `∫_γ fₙ dz → ∫_γ f
dz`. If the series `∑ gₙ` of continuous functions converges uniformly on `γ*`, then `∫_γ ∑ gₙ dz
= ∑ ∫_γ gₙ dz`.

In Lean: the first part, for a continuous curve `γ` on `[a, b]` with an integrable `γ'`. The
series is `contour_uniform_series`. -/
@[book "prop:cint-uniform-limit"]
theorem contour_uniform_limit {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hd : IntervalIntegrable (deriv γ) volume a b)
    (hF : ∀ n, ContinuousOn (F n) (γ '' Icc a b))
    (hu : TendstoUniformlyOn F f atTop (γ '' Icc a b)) :
    Tendsto (fun n => contourIntegralBook (F n) γ a b) atTop
      (𝓝 (contourIntegralBook f γ a b)) := by
  have hfc : ContinuousOn f (γ '' Icc a b) :=
    hu.continuousOn (Frequently.of_forall hF)
  have hsub : ∀ n, contourIntegralBook (F n) γ a b - contourIntegralBook f γ a b =
      contourIntegralBook (fun w => F n w - f w) γ a b := by
    intro n
    simp only [contourIntegralBook, smul_sub]
    exact (intervalIntegral.integral_sub
      (contourIntegralBook_intervalIntegrable hab hγ hd (hF n))
      (contourIntegralBook_intervalIntegrable hab hγ hd hfc)).symm
  have hL : 0 ≤ ∫ t in a..b, ‖deriv γ t‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * ((∫ t in a..b, ‖deriv γ t‖) + 1)) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hε'] with n hn
  rw [dist_eq_norm, hsub]
  calc ‖contourIntegralBook (fun w => F n w - f w) γ a b‖
      ≤ ε / (2 * ((∫ t in a..b, ‖deriv γ t‖) + 1)) * ∫ t in a..b, ‖deriv γ t‖ :=
        contour_estimate hab hd.norm fun t ht => by
          show ‖F n (γ t) - f (γ t)‖ ≤ _
          rw [← dist_eq_norm, dist_comm]
          exact (hn _ (mem_image_of_mem γ ht)).le
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Proposition (uniform limits).** If the series `∑ gₙ` of continuous functions converges
uniformly on `γ*`, then `∫_γ ∑ gₙ dz = ∑ ∫_γ gₙ dz`.

In Lean: the second part, with the sum of the series given as the uniform limit `G` of the
partial sums. The sum of the integrals is the limit of the partial sums. -/
@[book "prop:cint-uniform-limit"]
theorem contour_uniform_series {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hd : IntervalIntegrable (deriv γ) volume a b)
    (hg : ∀ n, ContinuousOn (g n) (γ '' Icc a b))
    (hu : TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N, g n w) G atTop
      (γ '' Icc a b)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, contourIntegralBook (g n) γ a b) atTop
      (𝓝 (contourIntegralBook G γ a b)) := by
  have e : ∀ N, contourIntegralBook (fun w => ∑ n ∈ Finset.range N, g n w) γ a b =
      ∑ n ∈ Finset.range N, contourIntegralBook (g n) γ a b := by
    intro N
    simp only [contourIntegralBook, Finset.smul_sum]
    exact intervalIntegral.integral_finsetSum fun n _ =>
      contourIntegralBook_intervalIntegrable hab hγ hd (hg n)
  simp only [← e]
  exact contour_uniform_limit hab hγ hd (fun N => continuousOn_finsetSum _ fun n _ => hg n) hu

/-! ### Primitives -/

/-- A primitive of `f` on an open set `U` is a holomorphic function `F` on `U` with `F' = f`.

In Lean: `F` has the derivative `f z` at each `z ∈ U`. This is Mathlib's
`∃ F, ∀ z ∈ U, HasDerivAt F (f z) z`, the condition `Complex.IsExactOn f U`. -/
@[book "def:cint-primitive"]
def IsPrimitiveBook (F f : ℂ → ℂ) (U : Set ℂ) : Prop := ∀ z ∈ U, HasDerivAt F (f z) z

/-- **Theorem (integrals of derivatives).** If `F` is a primitive of `f` on `U` and `γ` is a curve
in `U`, then `∫_γ f dz = F(γ(b)) - F(γ(a))`. In particular `∮_γ f dz = 0` for each closed curve
`γ` in `U`.

In Lean: for a curve `γ` that is differentiable at each point of `[a, b]`, with an integrable
integrand.

Partial: Piecewise smooth curves with corners are left out. -/
@[book "thm:cint-primitive-integral"]
theorem integral_of_primitive {F f : ℂ → ℂ} {U : Set ℂ} (hF : IsPrimitiveBook F f U)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
    (hU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hint : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b) :
    contourIntegralBook f γ a b = F (γ b) - F (γ a) ∧
      (γ a = γ b → contourIntegralBook f γ a b = 0) := by
  have key : contourIntegralBook f γ a b = F (γ b) - F (γ a) := by
    rw [contourIntegralBook]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ γ) (fun t ht => ?_) hint
    have h := (hF _ (hU t ht)).comp t (hγ t ht).hasDerivAt
    rw [smul_eq_mul, mul_comm]
    exact h
  exact ⟨key, fun hab => by rw [key, hab, sub_self]⟩

/-- The integral of a holomorphic function over the boundary of a rectangle is `0`.

This is Mathlib's form for the boundary of the rectangle with the corners `z` and `w`, as the sum
of its four sides. -/
theorem goursat_rect (f : ℂ → ℂ) (z w : ℂ)
    (H : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
        (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
      Complex.I • (∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in z.im..w.im, f (z.re + y * Complex.I)) = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w H

/-- **Theorem (Cauchy's theorem for star-shaped sets).** A holomorphic function on a disc has a
primitive there.

In Lean: the case of an open disc.

Partial: The case of a star-shaped open set that is not a disc, and the case of a piecewise smooth
curve with corners, are left out. -/
theorem cauchy_disc_primitive {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) : ∃ F, IsPrimitiveBook F f (Metric.ball c r) :=
  hf.isExactOn_ball

/-- **Theorem (Cauchy's theorem for star-shaped sets).** The integral of a holomorphic function on
a disc along a closed curve in the disc is `0`.

In Lean: for a curve that is differentiable at each point of `[a, b]`, with an integrable
integrand. -/
theorem cauchy_disc {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball c r))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
    (hU : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball c r)
    (hint : IntervalIntegrable (fun t => deriv γ t • f (γ t)) volume a b) (hab : γ a = γ b) :
    contourIntegralBook f γ a b = 0 := by
  obtain ⟨F, hF⟩ := cauchy_disc_primitive hf
  exact (integral_of_primitive hF hγ hU hint).2 hab

/-- **Theorem (Cauchy's theorem for star-shaped sets).** The integral over a circle of a function
that is continuous on the closed disc and holomorphic on the open disc without one point `p` is
`0`. -/
theorem cauchy_circle {f : ℂ → ℂ} {c p : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : ContinuousOn f (Metric.closedBall c R))
    (hd : ∀ z ∈ Metric.ball c R \ {p}, DifferentiableAt ℂ f z) : (∮ z in C(c, R), f z) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR (countable_singleton p) hc hd

/-- The integral along the segment `[z, z + h]` is `h ∫₀¹ f(z + th) dt`. -/
theorem contourIntegralBook_segment (f : ℂ → ℂ) (z h : ℂ) :
    contourIntegralBook f (fun t : ℝ => z + t * h) 0 1 =
      h * ∫ t in (0 : ℝ)..1, f (z + t * h) := by
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => z + t * h) t = h := fun t => by
    have := ((hasDerivAt_id t).ofReal_comp.mul_const h).const_add z
    simpa using this.deriv
  simp only [contourIntegralBook, hd, smul_eq_mul]
  exact intervalIntegral.integral_const_mul h _

/-- The integral along the segment `[p, q]` is minus the integral along `[q, p]`. -/
theorem contourIntegralBook_segment_reverse (f : ℂ → ℂ) (p q : ℂ) :
    contourIntegralBook f (fun t : ℝ => p + t * (q - p)) 0 1 =
      -contourIntegralBook f (fun t : ℝ => q + t * (p - q)) 0 1 := by
  rw [contourIntegralBook_segment, contourIntegralBook_segment]
  have e := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => f (q + t * (p - q))) (1 : ℝ) (a := 0) (b := 1)
  have e2 : ∀ x : ℝ, q + ((1 - x : ℝ) : ℂ) * (p - q) = p + x * (q - p) := fun x => by
    push_cast
    ring
  simp only [sub_self, sub_zero, e2] at e
  rw [e]
  ring

/-- **Lemma (a difference quotient).** Let `f` be continuous on an open set `U`, let `z ∈ U`,
and let `D(z, δ) ⊆ U`. Suppose that `F : U → ℂ` satisfies `F(z + h) - F(z) = ∫_{[z, z + h]} f(w)
dw` for `|h| < δ`. Then `F'(z) = f(z)`.

In Lean: `f` is continuous on the disc `D(z, δ)`, and the segment `[z, z + h]` is the curve `t ↦
z + th` on `[0, 1]`. -/
@[book "lem:cint-derivative-integral"]
theorem derivative_integral {f F : ℂ → ℂ} {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Metric.ball z δ))
    (hF : ∀ h : ℂ, ‖h‖ < δ →
      F (z + h) - F z = contourIntegralBook f (fun t : ℝ => z + t * h) 0 1) :
    HasDerivAt F (f z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨η, hη, hfη⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (Metric.ball_mem_nhds z hδ)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ hη)] with h hh
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hh
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖z + t * h - z‖ ≤ ‖h‖ := by
    intro t ht
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg h, ht.2]
  have hint : IntervalIntegrable (fun t : ℝ => f (z + t * h)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    refine hf.comp (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hn t ht).trans_lt hh.1
  rw [hF h hh.1, contourIntegralBook_segment, smul_eq_mul]
  have e : (h * ∫ t in (0 : ℝ)..1, f (z + t * h)) - h * f z =
      h * ∫ t in (0 : ℝ)..1, (f (z + t * h) - f z) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, mul_sub]
  rw [e, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε)
    (f := fun t : ℝ => f (z + t * h) - f z) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [← dist_eq_norm]
      refine (hfη ?_).le
      rw [dist_eq_norm]
      exact (hn t (Ioc_subset_Icc_self ht)).trans_lt hh.2)
  simpa using hb

/-- **Corollary (primitives on star-shaped sets).** Let `U` be open and star-shaped about `c`,
and let `f` be continuous on `U`. Suppose that `∮_{∂T} f(z) dz = 0` for each triangle `T ⊆ U`
with `c` as one vertex. Then `F(z) = ∫_{[c, z]} f(w) dw` is a primitive of `f` on `U`.

In Lean: the triangle `T` with the vertices `c`, `z`, `w` is the convex hull of the three
points, and `∂T` is the sum of its three sides. -/
@[book "cor:cint-primitive-star"]
theorem primitive_star {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsOpen U)
    (hs : StarConvex ℝ c U) (hf : ContinuousOn f U)
    (hT : ∀ z w, convexHull ℝ {c, z, w} ⊆ U →
      contourIntegralBook f (fun t : ℝ => c + t * (z - c)) 0 1 +
        contourIntegralBook f (fun t : ℝ => z + t * (w - z)) 0 1 +
        contourIntegralBook f (fun t : ℝ => w + t * (c - w)) 0 1 = 0) :
    IsPrimitiveBook (fun z => contourIntegralBook f (fun t : ℝ => c + t * (z - c)) 0 1) f U := by
  intro z hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  refine derivative_integral hδ (hf.mono hball) fun h hh => ?_
  have hzh : z + h ∈ Metric.ball z δ := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hseg : segment ℝ z (z + h) ⊆ U :=
    ((convex_ball z δ).segment_subset (Metric.mem_ball_self hδ) hzh).trans hball
  have htri : convexHull ℝ {c, z, z + h} ⊆ U := by
    rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left]
    exact iUnion₂_subset fun p hp => hs.segment_subset (hseg hp)
  have h0 := hT z (z + h) htri
  rw [contourIntegralBook_segment_reverse f (z + h) c] at h0
  simp only [add_sub_cancel_left] at h0
  linear_combination -h0

/-- **Proposition (Cauchy's theorem by Green's theorem).** Let `D` be a bounded region whose
boundary `∂D` consists of finitely many piecewise smooth closed curves. Let `f` have continuous
partial derivatives on an open set that contains `D` and `∂D`. Then `∮_{∂D} f(z) dz = 2i ∬_D
∂f/∂z̄ dA`. If `f` is holomorphic, the integral is `0`.

In Lean: for a rectangle `D`, with the boundary integral written as in `goursat_rect`. The case of a
holomorphic `f` is `goursat_rect`.

Partial: Each region `D` that is not a rectangle is left out. -/
theorem green_rect {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (z w : ℂ)
    (hR : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
        (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
      Complex.I • (∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in z.im..w.im, f (z.re + y * Complex.I)) =
      2 * Complex.I * ∫ x : ℝ in z.re..w.re, ∫ y : ℝ in z.im..w.im,
        wirtingerZbarBook f (x + y * Complex.I) := by
  have hcf : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hK : IsCompact ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    isCompact_uIcc.reProdIm isCompact_uIcc
  have h1 : ContinuousOn (fun p => fderiv ℝ f p 1) ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    (hcf.mono hR).clm_apply continuousOn_const
  have h2 : ContinuousOn (fun p => fderiv ℝ f p Complex.I) ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    (hcf.mono hR).clm_apply continuousOn_const
  have hc : ContinuousOn (fun p => Complex.I • fderiv ℝ f p 1 - fderiv ℝ f p Complex.I)
      ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    simp only [smul_eq_mul]
    exact (continuousOn_const.mul h1).sub h2
  rw [Complex.integral_boundary_rect_of_differentiableOn_real f z w
    ((hf.differentiableOn one_ne_zero).mono hR) (hc.integrableOn_compact hK)]
  have e : ∀ p : ℂ, Complex.I • fderiv ℝ f p 1 - fderiv ℝ f p Complex.I =
      2 * Complex.I * wirtingerZbarBook f p := by
    intro p
    simp only [wirtingerZbarBook, smul_eq_mul]
    linear_combination (-fderiv ℝ f p Complex.I) * Complex.I_sq
  simp_rw [e, intervalIntegral.integral_const_mul]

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
continuous `g` and `h`.

Partial: That `g` and `h` are holomorphic when `f` is holomorphic is left out. -/
@[book "cor:cint-log-simply-connected"]
theorem exists_log_root {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (h0 : 0 ∉ f '' U) :
    (∃ g : ℂ → ℂ, ContinuousOn g U ∧ ∀ z ∈ U, Complex.exp (g z) = f z) ∧
      ∀ m : ℕ, m ≠ 0 → ∃ h : ℂ → ℂ, ContinuousOn h U ∧ ∀ z, h z ^ m = f z := by
  refine ⟨?_, fun m hm => Complex.exists_continuousOn_pow_eq hUc hUo hf h0 hm⟩
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hf h0
  exact ⟨g, hg, fun z hz => he hz⟩

end Math3.N5
