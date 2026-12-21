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
Rouché's theorem `thm:argp-rouche`, the continuity of roots `cor:argp-roots-continuous`, the local
form `thm:argp-local-form`, the derivative and the inverse of a univalent function
`prop:argp-univalent-derivative` and `thm:argp-inverse`, Hurwitz's theorem `thm:argp-hurwitz`
and its corollary `cor:argp-univalent-limits`, the sums over the zeros `thm:argp-power-sums`, the
argument along the imaginary axis `prop:argp-imaginary-axis`, and the criteria of Routh and
Hurwitz `thm:argp-routh-hurwitz` and of Nyquist `thm:argp-nyquist`.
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

In Lean: Mathlib's `AnalyticAt.deriv` and `AnalyticAt.div`. Parts 1 and 2, on the residues at
zeros and poles, are not stated here. -/
@[book "prop:argp-log-derivative-residues"]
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

end Math3.N5
