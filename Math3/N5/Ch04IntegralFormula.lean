/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Math3.N5.Ch03Cauchy

/-!
# N5 Chapter 4: Cauchy's Integral Formula

The statements of Chapter 4 of N5 Complex Analysis. A function is holomorphic on `U` when it is
`DifferentiableOn ℂ` on `U`. Most statements are in Mathlib, and the theorems here restate them in
the form of the book.

These statements are not stated here: the integrals with a holomorphic parameter
`prop:cif-integral-holomorphic`, the general form of Cauchy's theorem `thm:cif-general-formula`,
the continuity of the difference quotient in `lem:cif-difference-quotient`, and the error of the
discrete formula `prop:cif-trapezoid-error`.
-/

namespace Math3.N5

open Set Filter Topology Metric Bornology

/-! ### Cauchy's formula and its consequences -/

/-- **Theorem (Cauchy's integral formula).** Let `f` be holomorphic on the closed disc
`D̄(a, r)`. Then `f(z) = (2πi)⁻¹ ∮_{C(a, r)} f(ζ) / (ζ - z) dζ` for each `z` with `|z - a| < r`.

In Lean: Mathlib's `DifferentiableOn.circleIntegral_sub_inv_smul`. -/
@[book "thm:cif-integral-formula"]
theorem integral_formula {f : ℂ → ℂ} {a z : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall a r)) (hz : z ∈ ball a r) :
    f z = (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(a, r), f ζ / (ζ - z) := by
  calc f z = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi * Complex.I) * f z) := by
        rw [← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
    _ = _ := by
        rw [← smul_eq_mul (2 * Real.pi * Complex.I) (f z), ← hf.circleIntegral_sub_inv_smul hz]
        simp only [smul_eq_mul, div_eq_inv_mul]

/-- **Proposition (mean value property).** Let `f` be holomorphic on the closed disc `D̄(a, r)`
with `r > 0`. Then `f(a) = (2π)⁻¹ ∫_0^{2π} f(a + r e^{it}) dt`.

In Lean: Mathlib's `DiffContOnCl.circleAverage`. The point `a + r e^{it}` is `circleMap a r t`.
The form for the real and the imaginary parts is not stated here. -/
@[book "prop:cif-mean-value"]
theorem mean_value {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall a r)) :
    f a = (2 * Real.pi)⁻¹ • ∫ t in 0..2 * Real.pi, f (circleMap a r t) := by
  have h : DiffContOnCl ℂ f (ball a |r|) := by
    rw [abs_of_pos hr]
    exact (hf.mono closure_ball_subset_closedBall).diffContOnCl
  rw [← h.circleAverage, Real.circleAverage_def]

/-- **Theorem (holomorphic functions are analytic).** Let `f` be holomorphic on the disc
`D(a, R)`. Then `f(z) = ∑ aₙ (z - a)^n` for `|z - a| < R`, with `aₙ = f⁽ⁿ⁾(a) / n!`.

In Lean: Mathlib's `Complex.hasSum_taylorSeries_on_ball`. The form of `aₙ` as a circle integral
is not stated here. -/
@[book "thm:cif-analytic"]
theorem holomorphic_analytic {f : ℂ → ℂ} {a z : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball a R)) (hz : z ∈ ball a R) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f a * (z - a) ^ n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 2 with n
  rw [smul_eq_mul, smul_eq_mul]
  ring

/-- **Corollary (derivatives of all orders).** A holomorphic function on an open set `U` has
complex derivatives of all orders on `U`, and each of them is holomorphic on `U`.

In Lean: Mathlib's `AnalyticOnNhd.iterated_deriv` for the analytic function of
`DifferentiableOn.analyticOnNhd`. The statement on the real and imaginary parts is not stated
here. -/
@[book "cor:cif-smooth"]
theorem holomorphic_smooth {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) : DifferentiableOn ℂ (deriv^[n] f) U :=
  ((hf.analyticOnNhd hU).iterated_deriv n).differentiableOn

/-- **Theorem (Cauchy's estimates).** Let `f` be holomorphic on the closed disc `D̄(a, r)` with
`r > 0`, and let `|f| ≤ M` on the circle `C(a, r)`. Then `|f⁽ⁿ⁾(a)| ≤ n! M / r^n`.

In Lean: Mathlib's `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`. -/
@[book "thm:cif-estimates"]
theorem cauchy_estimates {f : ℂ → ℂ} {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall a r)) (hM : ∀ z ∈ sphere a r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f a‖ ≤ n.factorial * M / r ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.mono closure_ball_subset_closedBall).diffContOnCl hM

/-- **Theorem (Liouville's theorem).** A bounded entire function is constant.

In Lean: Mathlib's `Differentiable.apply_eq_apply_of_bounded`. -/
@[book "thm:cif-liouville"]
theorem liouville {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M)
    (z w : ℂ) : f z = f w :=
  hf.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩) z w

/-- **Theorem (fundamental theorem of algebra).** Each complex polynomial of degree at least `1`
has a root in `ℂ`.

In Lean: Mathlib's `Complex.exists_root`. The factorization into linear factors follows by
induction on the degree, and is not stated here. -/
@[book "thm:cif-fta"]
theorem fundamental_theorem_algebra {p : Polynomial ℂ} (hp : 0 < p.degree) :
    ∃ z, p.IsRoot z :=
  Complex.exists_root hp

/-- **Theorem (Morera's theorem).** Let `f` be continuous on a disc, and let the integral of `f`
over the boundary of each closed figure in the disc be `0`. Then `f` is holomorphic on the disc.

In Lean: the figures are the rectangles of Mathlib's `Complex.IsConservativeOn`, and the proof is
Mathlib's `Complex.IsConservativeOn.isExactOn_ball` with `holomorphic_smooth`. Holomorphy is a
local property, so the form on a disc gives the form on each open set. -/
@[book "thm:cif-morera"]
theorem morera {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hc : ContinuousOn f (ball c r))
    (hf : Complex.IsConservativeOn f (ball c r)) : DifferentiableOn ℂ f (ball c r) := by
  obtain ⟨g, hg⟩ := hf.isExactOn_ball hc
  have hgd : DifferentiableOn ℂ g (ball c r) := fun z hz =>
    (hg z hz).differentiableAt.differentiableWithinAt
  exact (holomorphic_smooth isOpen_ball hgd 1).congr fun z hz => ((hg z hz).deriv).symm

/-- **Theorem (Cauchy's formula for derivatives).** Let `f` be holomorphic on an open set that
contains `D̄(a, r)`. Then for each `n ≥ 0` and each `z` with `|z - a| < r`, `f^{(n)}(z) =
n!/(2πi) ∮_{C(a, r)} f(ζ)/(ζ - z)^{n+1} dζ`.

In Lean: `f` is only assumed to be holomorphic on the closed disc `D̄(a, r)`, a weaker
hypothesis. -/
@[book "thm:cif-derivative-formula"]
theorem derivative_formula {f : ℂ → ℂ} {a z : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall a r)) (hz : z ∈ ball a r) (n : ℕ) :
    iteratedDeriv n f z = n.factorial / (2 * Real.pi * Complex.I) *
      ∮ ζ in C(a, r), f ζ / (ζ - z) ^ (n + 1) := by
  have h := hf.circleIntegral_one_div_sub_pow_smul n hz
  have e : (fun ζ => (1 / (ζ - z) ^ (n + 1)) • f ζ) = fun ζ => f ζ / (ζ - z) ^ (n + 1) := by
    funext ζ
    rw [smul_eq_mul, one_div, div_eq_mul_inv, mul_comm]
  rw [e] at h
  rw [h, smul_eq_mul]
  have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [Complex.two_pi_I_ne_zero]

/-- **Proposition (entire functions of polynomial growth).** Let `f` be entire, and suppose
there are constants `A`, `B` and an integer `N ≥ 0` with `|f(z)| ≤ A + B|z|^N` for all `z`. Then
`f` is a polynomial of degree at most `N`. -/
@[book "prop:cif-polynomial-growth"]
theorem polynomial_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A B : ℝ} {N : ℕ}
    (h : ∀ z, ‖f z‖ ≤ A + B * ‖z‖ ^ N) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧ ∀ z, f z = p.eval z := by
  have hD : ∀ n, N < n → iteratedDeriv n f 0 = 0 := by
    intro n hn
    have hle : ∀ R : ℝ, 1 ≤ R →
        ‖iteratedDeriv n f 0‖ ≤ n.factorial * (|A| + |B|) / R := by
      intro R hR
      have hR0 : 0 < R := by linarith
      have hRN : 1 ≤ R ^ N := one_le_pow₀ hR
      have hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ (|A| + |B|) * R ^ N := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        have h1 : |A| * 1 ≤ |A| * R ^ N := mul_le_mul_of_nonneg_left hRN (abs_nonneg A)
        calc ‖f z‖ ≤ A + B * ‖z‖ ^ N := h z
          _ ≤ |A| + |B| * R ^ N := by
              rw [hz]
              exact add_le_add (le_abs_self A)
                (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
          _ ≤ (|A| + |B|) * R ^ N := by linarith
      have hc := cauchy_estimates hR0 hf.differentiableOn hM n
      have hpow : R ^ N * R ≤ R ^ n := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hR hn
      calc ‖iteratedDeriv n f 0‖ ≤ n.factorial * ((|A| + |B|) * R ^ N) / R ^ n := hc
        _ ≤ n.factorial * ((|A| + |B|) * R ^ N) / (R ^ N * R) := by gcongr
        _ = n.factorial * (|A| + |B|) / R := by field_simp
    have ht : Tendsto (fun R : ℝ => n.factorial * (|A| + |B|) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h0 : ‖iteratedDeriv n f 0‖ ≤ 0 := ge_of_tendsto ht ((eventually_ge_atTop 1).mono hle)
    exact norm_le_zero_iff.mp h0
  refine ⟨∑ n ∈ Finset.range (N + 1),
    Polynomial.C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * Polynomial.X ^ n, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  · intro z
    rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf,
      tsum_eq_sum (s := Finset.range (N + 1))]
    · simp [Polynomial.eval_finsetSum]
    · intro n hn
      rw [hD n (by simpa using hn), mul_zero, zero_mul]

/-! ### Locally uniform limits -/

/-- A sequence `fₙ` has locally uniform convergence to `f` on `U` when it converges uniformly to
`f` on each compact set `K ⊆ U`.

In Lean: for an open set `U` this is Mathlib's `TendstoLocallyUniformlyOn` along `atTop`, see
`locallyUniformBook_iff`. -/
@[book "def:cif-locally-uniform"]
def LocallyUniformBook (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f atTop K

/-- On an open set, the definition of the book is Mathlib's `TendstoLocallyUniformlyOn`. -/
theorem locallyUniformBook_iff {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    LocallyUniformBook F f U ↔ TendstoLocallyUniformlyOn F f atTop U :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).symm

/-- **Theorem (Weierstrass's theorem on limits).** Let `fₙ` be holomorphic on an open set `U`,
and let `fₙ → f` locally uniformly on `U`. Then `f` is holomorphic on `U`, and for each `k` the
derivatives `fₙ⁽ᵏ⁾` converge to `f⁽ᵏ⁾` locally uniformly on `U`.

In Lean: Mathlib's `TendstoLocallyUniformlyOn.differentiableOn` and
`TendstoLocallyUniformlyOn.deriv`. -/
@[book "thm:cif-weierstrass"]
theorem weierstrass {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hf : LocallyUniformBook F f U) :
    DifferentiableOn ℂ f U ∧
      ∀ k, LocallyUniformBook (fun n => deriv^[k] (F n)) (deriv^[k] f) U := by
  have h0 := (locallyUniformBook_iff hU).1 hf
  refine ⟨h0.differentiableOn (Eventually.of_forall hF) hU, fun k => ?_⟩
  rw [locallyUniformBook_iff hU]
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h := ih.deriv (Eventually.of_forall fun n => holomorphic_smooth hU (hF n) k) hU
    simpa only [Function.iterate_succ', Function.comp_def] using h

/-- **Corollary (series of holomorphic functions).** Let `fₙ` be holomorphic on an open set `U`,
with `|fₙ| ≤ uₙ` on `U` and `∑ uₙ < ∞`. Then `∑ fₙ` is holomorphic on `U`, and its derivative is
`∑ fₙ'`.

In Lean: Mathlib's `Complex.differentiableOn_tsum_of_summable_norm` and
`Complex.hasSum_deriv_of_summable_norm`. The book asks for the bound only on a closed disc about
each point: apply this form on the open disc. The derivatives of higher order follow by
induction, and are not stated here. -/
@[book "cor:cif-series"]
theorem series_holomorphic {F : ℕ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℝ}
    (hu : Summable u) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hle : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ u n) :
    DifferentiableOn ℂ (fun z => ∑' n, F n z) U ∧
      ∀ z ∈ U, HasSum (fun n => deriv (F n) z) (deriv (fun w => ∑' n, F n w) z) :=
  ⟨Complex.differentiableOn_tsum_of_summable_norm hu hF hU hle,
    fun _ hz => Complex.hasSum_deriv_of_summable_norm hu hF hU hle hz⟩

/-! ### Zeros -/

/-- The order of a zero of `f` at `a` is the least `m` with `f⁽ᵐ⁾(a) ≠ 0`.

In Lean: Mathlib's `analyticOrderAt`, with values in `ℕ∞`. It is `⊤` when `f` is `0` near `a`,
and it is the exponent `m` of the factorization `f(z) = (z - a)^m g(z)` with `g(a) ≠ 0`, see
`factor_zero`. -/
@[book "def:cif-order-of-zero"]
noncomputable abbrev orderOfZeroBook (f : ℂ → ℂ) (a : ℂ) : ℕ∞ :=
  analyticOrderAt f a

/-- **Proposition (factoring out a zero).** Let `f` have a zero of order `m` at `a`. Then
`f(z) = (z - a)^m g(z)` near `a` with `g` analytic at `a` and `g(a) ≠ 0`, and `f` has no zero
near `a` other than `a`.

In Lean: Mathlib's `AnalyticAt.analyticOrderAt_eq_natCast`. -/
@[book "prop:cif-factor"]
theorem factor_zero {f : ℂ → ℂ} {a : ℂ} {m : ℕ} (hf : AnalyticAt ℂ f a)
    (hm : orderOfZeroBook f a = m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧ (∀ᶠ z in 𝓝 a, f z = (z - a) ^ m * g z) ∧
      ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
  obtain ⟨g, hg, hga, h⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  have hfg : ∀ᶠ z in 𝓝 a, f z = (z - a) ^ m * g z := h.mono fun z hz => by
    rwa [smul_eq_mul] at hz
  refine ⟨g, hg, hga, hfg, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hfg.and (hg.continuousAt.eventually_ne hga)),
    self_mem_nhdsWithin] with z hz hza
  rw [hz.1]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hza)) hz.2

/-- **Proposition (zeros are isolated).** Let `f` be holomorphic on a region `U`, and not `0` at
some point of `U`. Then each point of `U` has a punctured neighbourhood with no zero of `f`, so
the set of zeros has no limit point in `U`.

In Lean: Mathlib's `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` and
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`. -/
@[book "prop:cif-zeros-isolated"]
theorem zeros_isolated {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hne : ∃ z ∈ U, f z ≠ 0) :
    ∀ b ∈ U, ∀ᶠ z in 𝓝[≠] b, f z ≠ 0 := by
  intro b hb
  rcases (hf.analyticOnNhd hU b hb).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨z, hz, hfz⟩ := hne
    exact (hfz ((hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hb h
      hz)).elim
  · exact h

/-- **Theorem (identity theorem).** Let `f` and `g` be holomorphic on a region `U`, and let
`f = g` on a set with a limit point `a ∈ U`. Then `f = g` on `U`.

In Lean: Mathlib's `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`. The limit point is
the condition that `f z = g z` for points `z ≠ a` as near to `a` as we like. -/
@[book "thm:cif-identity"]
theorem identity_theorem {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {a : ℂ} (ha : a ∈ U)
    (hfg : ∃ᶠ z in 𝓝[≠] a, f z = g z) : EqOn f g U :=
  (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hc ha hfg

/-! ### The maximum modulus principle -/

/-- **Theorem (maximum modulus principle).** Let `f` be holomorphic on a region `U`. If `|f|`
has a local maximum at `a ∈ U`, then `f` is constant on `U`.

In Lean: Mathlib's `Complex.eventually_eq_of_isLocalMax_norm` near `a`, and the identity theorem
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on `U`. -/
@[book "thm:cif-maximum-modulus"]
theorem maximum_modulus {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) {a : ℂ} (ha : a ∈ U) (hmax : IsLocalMax (norm ∘ f) a) :
    EqOn f (fun _ => f a) U := by
  have hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z :=
    (hU.eventually_mem ha).mono fun z hz => hf.differentiableAt (hU.mem_nhds hz)
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc ha
    (Complex.eventually_eq_of_isLocalMax_norm hd hmax)

/-- **Corollary (the maximum is on the boundary).** Let `U` be a bounded nonempty open set, and
let `f` be continuous on `Ū` and holomorphic on `U`. Then `|f|` takes its largest value on `Ū`
at a point of the boundary `∂U`.

In Lean: Mathlib's `Complex.exists_mem_frontier_isMaxOn_norm`, with `DiffContOnCl` for the
conditions on `f`. The second statement of the book follows from `maximum_modulus`. -/
@[book "cor:cif-maximum-boundary"]
theorem maximum_boundary {f : ℂ → ℂ} {U : Set ℂ} (hb : IsBounded U) (hne : U.Nonempty)
    (hf : DiffContOnCl ℂ f U) : ∃ z ∈ frontier U, IsMaxOn (norm ∘ f) (closure U) z :=
  Complex.exists_mem_frontier_isMaxOn_norm hb hne hf

/-- **Corollary (minimum modulus principle).** Let `f` be holomorphic on a region `U` with no
zero in `U`. If `|f|` has a local minimum at `a ∈ U`, then `f` is constant on `U`.

In Lean: `maximum_modulus` for `1 / f`. -/
@[book "cor:cif-minimum-modulus"]
theorem minimum_modulus {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, f z ≠ 0) {a : ℂ} (ha : a ∈ U)
    (hmin : IsLocalMin (norm ∘ f) a) : EqOn f (fun _ => f a) U := by
  have hmax : IsLocalMax (norm ∘ fun z => (f z)⁻¹) a := by
    refine Eventually.mono hmin fun z hz => ?_
    simp only [Function.comp_apply, norm_inv] at hz ⊢
    exact inv_anti₀ (norm_pos_iff.2 (h0 a ha)) hz
  intro z hz
  exact inv_inj.mp (maximum_modulus hU hc (hf.inv h0) ha hmax hz)

/-- **Lemma (the difference quotient is continuous).** Let `f` be holomorphic on `U`, and define
`g` on `U × U` by `g(ζ, z) = (f(ζ) - f(z))/(ζ - z)` for `ζ ≠ z` and `g(z, z) = f'(z)`. The
function `g` is continuous on `U × U`. For each fixed `ζ ∈ U`, the function `z ↦ g(ζ, z)` is
holomorphic on `U`.

In Lean: `U` is open, and `g(ζ, z)` is Mathlib's `dslope f ζ z`. Only the second part is stated;
the continuity of `g` on `U × U` is not. -/
@[book "lem:cif-difference-quotient"]
theorem difference_quotient {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {ζ : ℂ} (hζ : ζ ∈ U) :
    (∀ z, z ≠ ζ → dslope f ζ z = (f ζ - f z) / (ζ - z)) ∧ dslope f ζ ζ = deriv f ζ ∧
      DifferentiableOn ℂ (dslope f ζ) U := by
  refine ⟨fun z hz => ?_, dslope_same f ζ,
    (Complex.differentiableOn_dslope (hU.mem_nhds hζ)).mpr hf⟩
  rw [dslope_of_ne f hz, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]

end Math3.N5
