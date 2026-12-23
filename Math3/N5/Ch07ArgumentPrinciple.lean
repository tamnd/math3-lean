/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.OpenMapping
import Math3.N5.Ch06Residues

/-!
# N5 Chapter 7: The Argument Principle

The statements of Chapter 7 of N5 Complex Analysis. The logarithmic derivative is Mathlib's
`logDeriv`, and the open mapping theorem is Mathlib's `AnalyticOnNhd.is_constant_or_isOpen`.

These statements are not stated here: the residues of `f'/f` at zeros and poles (parts 1 and 2 of
`prop:argp-log-derivative-residues`), the argument principle `thm:argp-argument-principle`,
Rouché's theorem `thm:argp-rouche`, the continuity of roots `cor:argp-roots-continuous`, part 2
of the local form `thm:argp-local-form`, the derivative and the inverse of a univalent function
`prop:argp-univalent-derivative` and `thm:argp-inverse`, part 1 of Hurwitz's theorem
`thm:argp-hurwitz` and its corollary `cor:argp-univalent-limits`, the sums over the zeros
`thm:argp-power-sums`, the argument along the imaginary axis `prop:argp-imaginary-axis`, and the
criteria of Routh and Hurwitz `thm:argp-routh-hurwitz` and of Nyquist `thm:argp-nyquist`.
-/

namespace Math3.N5

open Set

/-- The logarithmic derivative of `f` is `f' / f`.

In Lean: Mathlib's `logDeriv`. -/
@[book "def:argp-log-derivative"]
noncomputable abbrev logDerivBook (f : ℂ → ℂ) : ℂ → ℂ :=
  logDeriv f

/-- **Proposition (residues of `f'/f`), part 3.** If `f` is holomorphic at `a` with `f(a) ≠ 0`,
then `f'/f` is holomorphic at `a`.

In Lean: Mathlib's `AnalyticAt.deriv` and `AnalyticAt.div`.

Partial: Parts 1 and 2, on the residues of `f'/f` at the zeros and the poles of `f`, are left
out. -/
theorem logDeriv_analyticAt {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (ha : f a ≠ 0) :
    AnalyticAt ℂ (logDerivBook f) a :=
  hf.deriv.div hf ha

/-- **Theorem (open mapping theorem).** Let `f` be holomorphic and not constant on a region `U`.
Then `f(V)` is open for each open set `V ⊆ U`.

In Lean: Mathlib's `AnalyticOnNhd.is_constant_or_isOpen`. -/
@[book "thm:argp-open-mapping"]
theorem open_mapping {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hne : ¬∃ w, ∀ z ∈ U, f z = w) {V : Set ℂ} (hV : V ⊆ U)
    (hVo : IsOpen V) : IsOpen (f '' V) :=
  ((hf.analyticOnNhd hU).is_constant_or_isOpen hc).resolve_left hne V hV hVo

/-- A univalent function on an open set `U` is a holomorphic function on `U` that is injective
on `U`. -/
@[book "def:argp-univalent"]
def IsUnivalentBook (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ InjOn f U

/-! ### The local form and Hurwitz's theorem -/

section LocalForm

open Metric Filter Topology

/-- **Theorem (local form of a holomorphic function).** Let `f` be holomorphic near `a`, and let
`f - f(a)` have a zero of order `m ≥ 1` at `a`.
1. There are a disc `D(a, ρ)` and a holomorphic `φ` on it with `φ(a) = 0`, `φ'(a) ≠ 0` and
   `f(z) = f(a) + φ(z)^m`.
2. There are `ε > 0` and `δ > 0` such that each `w` with `0 < |w - f(a)| < δ` has exactly `m`
   preimages in `D(a, ε)`, and `f' ≠ 0` at each of them.

In Lean: part 1, with the order of the zero given by Mathlib's `analyticOrderAt`.

Partial: Part 2, on the `m` preimages of each `w` near `f(a)`, is left out. -/
@[book "thm:argp-local-form"]
theorem local_form {f : ℂ → ℂ} {a : ℂ} {m : ℕ} (hf : AnalyticAt ℂ f a) (hm : 1 ≤ m)
    (ho : analyticOrderAt (fun z => f z - f a) a = m) :
    ∃ ρ > 0, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball a ρ) ∧ φ a = 0 ∧ deriv φ a ≠ 0 ∧
      ∀ z ∈ ball a ρ, f z = f a + φ z ^ m := by
  obtain ⟨g, hga, hg0, hfg⟩ := (hf.sub analyticAt_const).analyticOrderAt_eq_natCast.1 ho
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ m = g a :=
    ⟨g a ^ ((m : ℂ)⁻¹), Complex.cpow_nat_inv_pow _ (by omega)⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hg0 (by rw [← hc, zero_pow (by omega)])
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hslit : ∀ᶠ z in 𝓝 a, g z / g a ∈ Complex.slitPlane := by
    refine (hga.continuousAt.div_const (g a)).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [div_self hg0]
    exact Complex.one_mem_slitPlane
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((hga.eventually_analyticAt.and hslit).and hfg)
  set h : ℂ → ℂ := fun z => c * Complex.exp (Complex.log (g z / g a) / m) with hh
  have hhd : ∀ z ∈ ball a ρ, DifferentiableAt ℂ h z := fun z hz =>
    ((((hball z hz).1.1.differentiableAt.div_const (g a)).clog (hball z hz).1.2).div_const
      _).cexp.const_mul c
  have hpow : ∀ z ∈ ball a ρ, h z ^ m = g z := fun z hz => by
    have hs := Complex.slitPlane_ne_zero (hball z hz).1.2
    have hmm : (m : ℂ) * (Complex.log (g z / g a) / m) = Complex.log (g z / g a) := by
      field_simp
    rw [hh, mul_pow, ← Complex.exp_nat_mul, hmm, Complex.exp_log hs, hc]
    field_simp
  have hha : h a = c := by
    simp [hh, div_self hg0]
  refine ⟨ρ, hρ, fun z => (z - a) * h z, fun z hz =>
    ((differentiableAt_id.sub_const a).mul (hhd z hz)).differentiableWithinAt, by simp, ?_,
    fun z hz => ?_⟩
  · have hd : HasDerivAt (fun z => (z - a) * h z) (1 * h a + (a - a) * deriv h a) a :=
      ((hasDerivAt_id' a).sub_const a).mul (hhd a (mem_ball_self hρ)).hasDerivAt
    rw [hd.deriv]
    simp [hha, hc0]
  · have h2 := (hball z hz).2
    simp only [Pi.sub_apply, smul_eq_mul] at h2
    rw [mul_pow, hpow z hz]
    linear_combination h2

end LocalForm

section Hurwitz

open Metric Filter Topology

/-- **Theorem (Hurwitz's theorem).** Let `U` be a region, and let `f_n` be holomorphic on `U`
with `f_n → f` locally uniformly on `U`. Suppose that `f` is not identically `0`.
1. If `D̄(a, r) ⊆ U` and `f` has no zero on `C(a, r)`, then there is `N` such that for `n ≥ N`
   the functions `f_n` and `f` have the same number of zeros in `D(a, r)`, counted with their
   orders.
2. If no `f_n` has a zero in `U`, then `f` has no zero in `U`.

In Lean: part 2, for a preconnected open set `U`, with Mathlib's `TendstoLocallyUniformlyOn`.

Partial: Part 1, that `fₙ` and `f` have the same number of zeros in `D(a, r)` for all large `n`, is
left out. -/
theorem hurwitz_no_zeros {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hlim : TendstoLocallyUniformlyOn F f atTop U) (hf0 : ∃ z ∈ U, f z ≠ 0)
    (hz : ∀ n, ∀ z ∈ U, F n z ≠ 0) : ∀ z ∈ U, f z ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hlim.differentiableOn (Eventually.of_forall hF) hU
  have hfa : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  intro a ha hfa0
  have hiso : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
    rcases (hfa a ha).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨b, hb, hfb⟩ := hf0
      exact absurd (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ha h hb) hfb
    · exact h
  obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.1 hU a ha
  obtain ⟨r1, hr1, hball1⟩ :=
    Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hiso)
  set r := min r0 r1 / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrr0 : r < r0 := by
    have := min_le_left r0 r1
    linarith
  have hrr1 : r < r1 := by
    have := min_le_right r0 r1
    linarith
  have hcl : closedBall a r ⊆ U := (closedBall_subset_ball hrr0).trans hr0U
  have hne : ∀ z ∈ sphere a r, f z ≠ 0 := fun z hz =>
    hball1 z (sphere_subset_ball hrr1 hz) (ne_of_mem_sphere hz hr.ne')
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le)
    (hfd.continuousOn.mono (sphere_subset_closedBall.trans hcl)).norm
  set δ := ‖f z0‖ with hδ_def
  have hδ : 0 < δ := norm_pos_iff.2 (hne z0 hz0)
  have hunif : TendstoUniformlyOn F f atTop (closedBall a r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim _ hcl (isCompact_closedBall a r)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (δ / 2) (half_pos hδ)).exists
  have hd : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball a r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hr.ne']
    exact ((hF n).mono hcl).inv fun z hz' => hz n z (hcl hz')
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := (δ / 2)⁻¹)
    (fun z hz' => by
      rw [frontier_ball a hr.ne'] at hz'
      have h1 : δ ≤ ‖f z‖ := hmin hz'
      have h2 := hn z (sphere_subset_closedBall hz')
      rw [dist_eq_norm] at h2
      have h3 : δ / 2 ≤ ‖F n z‖ := by linarith [norm_sub_norm_le (f z) (F n z)]
      rw [norm_inv]
      exact inv_anti₀ (half_pos hδ) h3)
    (subset_closure (mem_ball_self hr))
  have h1 : ‖F n a‖ < δ / 2 := by
    have := hn a (mem_closedBall_self hr.le)
    rwa [hfa0, dist_zero_left] at this
  rw [norm_inv] at hle
  exact absurd hle (not_le.2 (inv_strictAnti₀ (norm_pos_iff.2 (hz n a ha)) h1))

end Hurwitz

end Math3.N5
