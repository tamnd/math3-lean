/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Math3.N1.Ch05Continuity
import Math3.N1.Ch06Intervals

/-!
# N1 Chapter 8: The mean value theorem

This module states and proves the results of Chapter 8 of the volume N1.

* Derivatives are Mathlib's `HasDerivAt`, `deriv` and `DifferentiableOn`. A one-sided derivative
  at `c` is a derivative within `Set.Ici c` or `Set.Iic c`. An interval is a set with
  `Set.OrdConnected`, as in Chapter 6, and its inner points are its `interior`.
* Local maxima and minima, and Fermat's rule.
* Rolle's theorem, the mean value theorem and Cauchy's mean value theorem.
* Functions with zero or equal derivatives, the sign of the derivative and monotonicity, and the
  bound `|f(x) - f(y)| ≤ M |x - y|`.
* Darboux's theorem, the limit of the derivative, and the absence of jumps in derivatives.
* L'Hôpital's rule at an end point from either side and at an inner point.
* Convex functions, the slopes of chords, convexity and derivatives, and Jensen's inequality.
* Inflection points.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology

/-! ### Local extrema and Fermat's rule -/

/-- Local maximum: let `f : D → ℝ` and `c ∈ D`. The function `f` has a local maximum at `c` when
there is a `δ > 0` with `f(x) ≤ f(c)` for all `x ∈ D` with `|x - c| < δ`. -/
@[book "def:local-maximum"]
def MvtLocalMax (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) : Prop :=
  c ∈ D ∧ ∃ δ > 0, ∀ x ∈ D, |x - c| < δ → f x ≤ f c

/-- Local minimum: let `f : D → ℝ` and `c ∈ D`. The function `f` has a local minimum at `c` when
there is a `δ > 0` with `f(x) ≥ f(c)` for all `x ∈ D` with `|x - c| < δ`. -/
@[book "def:local-minimum"]
def MvtLocalMin (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) : Prop :=
  c ∈ D ∧ ∃ δ > 0, ∀ x ∈ D, |x - c| < δ → f c ≤ f x

/-- A local maximum of the book is Mathlib's `IsLocalMaxOn` at a point of `D`. -/
theorem mvtLocalMax_iff (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) :
    MvtLocalMax f D c ↔ c ∈ D ∧ IsLocalMaxOn f D c := by
  rw [MvtLocalMax, IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff,
    Metric.eventually_nhds_iff]
  simp only [Real.dist_eq]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h _ hx hxD => h _ hxD hx, fun h _ hxD hx => h hx hxD⟩

/-- A local minimum of the book is Mathlib's `IsLocalMinOn` at a point of `D`. -/
theorem mvtLocalMin_iff (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) :
    MvtLocalMin f D c ↔ c ∈ D ∧ IsLocalMinOn f D c := by
  rw [MvtLocalMin, IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff,
    Metric.eventually_nhds_iff]
  simp only [Real.dist_eq]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h _ hx hxD => h _ hxD hx, fun h _ hxD hx => h hx hxD⟩

/-- Fermat's rule: let `f` be defined on an open interval that contains `c`. If `f` has a local
extremum at `c` and `f` is differentiable at `c`, then `f'(c) = 0`.

In Lean: the open interval is `(a, b)`, and the derivative of `f` at `c` is `f'`. -/
@[book "thm:fermat-extremum"]
theorem mvt_fermat_extremum {f : ℝ → ℝ} {a b c f' : ℝ} (hc : c ∈ Ioo a b)
    (hext : MvtLocalMax f (Ioo a b) c ∨ MvtLocalMin f (Ioo a b) c) (hf : HasDerivAt f f' c) :
    f' = 0 := by
  have hI : Ioo a b ∈ 𝓝 c := Ioo_mem_nhds hc.1 hc.2
  rcases hext with h | h
  · exact (((mvtLocalMax_iff f _ c).1 h).2.isLocalMax hI).hasDerivAt_eq_zero hf
  · exact (((mvtLocalMin_iff f _ c).1 h).2.isLocalMin hI).hasDerivAt_eq_zero hf

/-! ### Rolle's theorem and the mean value theorem -/

/-- Rolle's theorem: let `f` be continuous on `[a, b]` and differentiable on `(a, b)`, with
`a < b` and `f(a) = f(b)`. Then there is a `c ∈ (a, b)` with `f'(c) = 0`. -/
@[book "thm:rolle"]
theorem mvt_rolle {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b)) (hfab : f a = f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 := by
  obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope f hab hfc hfd
  exact ⟨c, hc, by rw [h, hfab, sub_self, zero_div]⟩

/-- Mean value theorem: let `f` be continuous on `[a, b]` and differentiable on `(a, b)`, with
`a < b`. Then there is a `c ∈ (a, b)` with `f'(c) = (f(b) - f(a)) / (b - a)`. -/
@[book "thm:mean-value"]
theorem mvt_mean_value {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hfc hfd

/-- Cauchy's mean value theorem: let `f` and `g` be continuous on `[a, b]` and differentiable on
`(a, b)`, with `a < b`. Then there is a `c ∈ (a, b)` with
`(f(b) - f(a)) g'(c) = (g(b) - g(a)) f'(c)`. If moreover `g'(x) ≠ 0` for all `x ∈ (a, b)`, then
`g(b) ≠ g(a)`, and `(f(b) - f(a)) / (g(b) - g(a)) = f'(c) / g'(c)`. -/
@[book "thm:cauchy-mean-value"]
theorem mvt_cauchy_mean_value {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hgc : ContinuousOn g (Icc a b)) (hgd : DifferentiableOn ℝ g (Ioo a b)) :
    ∃ c ∈ Ioo a b, (f b - f a) * deriv g c = (g b - g a) * deriv f c ∧
      ((∀ x ∈ Ioo a b, deriv g x ≠ 0) →
        g b ≠ g a ∧ (f b - f a) / (g b - g a) = deriv f c / deriv g c) := by
  obtain ⟨c, hc, h⟩ := exists_ratio_deriv_eq_ratio_slope f hab hfc hfd g hgc hgd
  refine ⟨c, hc, h.symm, fun hg' => ?_⟩
  have hne : g b ≠ g a := by
    intro hgab
    obtain ⟨d, hd, hd0⟩ := mvt_rolle hab hgc hgd hgab.symm
    exact hg' d hd hd0
  refine ⟨hne, ?_⟩
  rw [div_eq_div_iff (sub_ne_zero.2 hne) (hg' c hc)]
  linear_combination -h

/-! ### Consequences of the mean value theorem -/

/-- Zero derivative: let `f` be continuous on an interval `I` and differentiable with
`f'(x) = 0` at each inner point `x` of `I`. Then `f` is constant on `I`.

In Lean: `I` is a set with `Set.OrdConnected`, its inner points are its `interior`, and
"constant" says `f(x) = f(y)` for all `x, y ∈ I`. -/
@[book "prop:zero-derivative-constant"]
theorem mvt_zero_derivative_constant {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hfc : ContinuousOn f I) (hf' : ∀ x ∈ interior I, HasDerivAt f 0 x) :
    ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  have hconv : Convex ℝ I := hI.convex
  have hd : DifferentiableOn ℝ f (interior I) := fun x hx =>
    (hf' x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f I :=
    monotoneOn_of_deriv_nonneg hconv hfc hd fun x hx => (hf' x hx).deriv.ge
  have hanti : AntitoneOn f I :=
    antitoneOn_of_deriv_nonpos hconv hfc hd fun x hx => (hf' x hx).deriv.le
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hxy) (hmono hy hx hxy)

/-- Equal derivatives: if `f` and `g` are differentiable on an interval `I` with `f' = g'`, then
`f - g` is constant on `I`.

In Lean: `f` and `g` both have the derivative `f'` within `I` at each point of `I`, which is the
one-sided derivative at an end point of `I` that lies in `I`. -/
@[book "cor:mvt-same-derivative"]
theorem mvt_same_derivative {f g f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x)
    (hg : ∀ x ∈ I, HasDerivWithinAt g (f' x) I x) :
    ∀ x ∈ I, ∀ y ∈ I, f x - g x = f y - g y := by
  refine mvt_zero_derivative_constant (f := fun x => f x - g x) hI
    (fun x hx => ((hf x hx).sub (hg x hx)).continuousWithinAt) fun x hx => ?_
  have hn : I ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  simpa using ((hf x (interior_subset hx)).hasDerivAt hn).fun_sub
    ((hg x (interior_subset hx)).hasDerivAt hn)

/-- The sign of the derivative: let `f` be continuous on an interval `I` and differentiable at
each inner point of `I`.

1. If `f' ≥ 0` at the inner points, then `f` is increasing on `I`; if `f' > 0` there, then `f`
   is strictly increasing on `I`.
2. If `f' ≤ 0` at the inner points, then `f` is decreasing on `I`; if `f' < 0` there, then `f`
   is strictly decreasing on `I`.
3. If `f` is increasing on `I`, then `f'(x) ≥ 0` at each inner point `x`.

In Lean: increasing and decreasing are `MonotoneOn` and `AntitoneOn`; strictly increasing and
strictly decreasing are those of Chapter 6. -/
@[book "prop:derivative-sign-monotone"]
theorem mvt_derivative_sign_monotone {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hfc : ContinuousOn f I) (hfd : ∀ x ∈ interior I, DifferentiableAt ℝ f x) :
    ((∀ x ∈ interior I, 0 ≤ deriv f x) → MonotoneOn f I) ∧
    ((∀ x ∈ interior I, 0 < deriv f x) → IvlStrictlyIncreasing f I) ∧
    ((∀ x ∈ interior I, deriv f x ≤ 0) → AntitoneOn f I) ∧
    ((∀ x ∈ interior I, deriv f x < 0) → IvlStrictlyDecreasing f I) ∧
    (MonotoneOn f I → ∀ x ∈ interior I, 0 ≤ deriv f x) := by
  have hconv : Convex ℝ I := hI.convex
  have hdo : DifferentiableOn ℝ f (interior I) := fun x hx => (hfd x hx).differentiableWithinAt
  refine ⟨monotoneOn_of_deriv_nonneg hconv hfc hdo, fun h => ?_,
    antitoneOn_of_deriv_nonpos hconv hfc hdo, fun h => ?_, fun h x hx => ?_⟩
  · exact (ivlStrictlyIncreasing_iff f I).2 (strictMonoOn_of_deriv_pos hconv hfc h)
  · exact (ivlStrictlyDecreasing_iff f I).2 (strictAntiOn_of_deriv_neg hconv hfc h)
  · rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)]
    exact h.derivWithin_nonneg

/-- A bound on the derivative: let `f` be continuous on an interval `I` and differentiable at its
inner points, with `|f'(x)| ≤ M` there. Then `|f(x) - f(y)| ≤ M |x - y|` for all `x, y ∈ I`. -/
@[book "prop:mvt-lipschitz"]
theorem mvt_lipschitz {f : ℝ → ℝ} {I : Set ℝ} {M : ℝ} (hI : I.OrdConnected)
    (hfc : ContinuousOn f I) (hfd : ∀ x ∈ interior I, DifferentiableAt ℝ f x)
    (hM : ∀ x ∈ interior I, |deriv f x| ≤ M) :
    ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ M * |x - y| := by
  have hconv : Convex ℝ I := hI.convex
  have hlin : ContinuousOn (fun x : ℝ => M * x) I :=
    (continuous_const.mul continuous_id).continuousOn
  have h1 : MonotoneOn (fun x => M * x - f x) I := by
    refine monotoneOn_of_deriv_nonneg hconv (hlin.sub hfc)
      (fun x hx => ((differentiableAt_id.const_mul M).sub (hfd x hx)).differentiableWithinAt)
      fun x hx => ?_
    have hd : HasDerivAt (fun x => M * x - f x) (M - deriv f x) x := by
      simpa using ((hasDerivAt_id' x).const_mul M).fun_sub (hfd x hx).hasDerivAt
    rw [hd.deriv]
    linarith [(abs_le.1 (hM x hx)).2]
  have h2 : MonotoneOn (fun x => M * x + f x) I := by
    refine monotoneOn_of_deriv_nonneg hconv (hlin.add hfc)
      (fun x hx => ((differentiableAt_id.const_mul M).add (hfd x hx)).differentiableWithinAt)
      fun x hx => ?_
    have hd : HasDerivAt (fun x => M * x + f x) (M + deriv f x) x := by
      simpa using ((hasDerivAt_id' x).const_mul M).fun_add (hfd x hx).hasDerivAt
    rw [hd.deriv]
    linarith [(abs_le.1 (hM x hx)).1]
  have key : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → |f x - f y| ≤ M * |x - y| := by
    intro x hx y hy hxy
    have a1 := h1 hx hy hxy
    have a2 := h2 hx hy hxy
    simp only at a1 a2
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le]
    constructor <;> linarith
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact key y hy x hx hxy

/-! ### Derivatives cannot jump -/

/-- Darboux's theorem: let `f` be differentiable on `[a, b]`, with one-sided derivatives at `a`
and `b`, and let `k` be a number strictly between `f'(a)` and `f'(b)`. Then there is a
`c ∈ (a, b)` with `f'(c) = k`.

In Lean: `f'(x)` is the derivative of `f` within `[a, b]` at each `x ∈ [a, b]`, which is the
one-sided derivative at `a` and at `b`. -/
@[book "prop:darboux"]
theorem mvt_darboux {f f' : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hk : (f' a < k ∧ k < f' b) ∨ (f' b < k ∧ k < f' a)) :
    ∃ c ∈ Ioo a b, f' c = k := by
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact exists_hasDerivWithinAt_eq_of_gt_of_lt hab hf h1 h2
  · exact exists_hasDerivWithinAt_eq_of_lt_of_gt hab hf h2 h1

/-- The limit of the derivative: let `f` be continuous on `[c, c + δ)` and differentiable on
`(c, c + δ)`. If `f'(x) → L` as `x → c⁺`, then the right derivative `f'₊(c)` exists and equals
`L`. The same holds from the left.

In Lean: the right derivative at `c` is the derivative within `Set.Ici c`, the left derivative
the one within `Set.Iic c`. The limits are Mathlib's `Tendsto` along `𝓝[>] c` and `𝓝[<] c`. -/
@[book "prop:mvt-derivative-limit"]
theorem mvt_derivative_limit {f : ℝ → ℝ} {c δ L : ℝ} (hδ : 0 < δ) :
    (ContinuousOn f (Ico c (c + δ)) → DifferentiableOn ℝ f (Ioo c (c + δ)) →
      Tendsto (deriv f) (𝓝[>] c) (𝓝 L) → HasDerivWithinAt f L (Ici c) c) ∧
    (ContinuousOn f (Ioc (c - δ) c) → DifferentiableOn ℝ f (Ioo (c - δ) c) →
      Tendsto (deriv f) (𝓝[<] c) (𝓝 L) → HasDerivWithinAt f L (Iic c) c) := by
  constructor
  · intro hfc hfd hL
    refine hasDerivWithinAt_Ici_of_tendsto_deriv hfd ?_ (Ioo_mem_nhdsGT (by linarith)) hL
    exact (hfc c (left_mem_Ico.2 (by linarith))).mono Ioo_subset_Ico_self
  · intro hfc hfd hL
    refine hasDerivWithinAt_Iic_of_tendsto_deriv hfd ?_ (Ioo_mem_nhdsLT (by linarith)) hL
    exact (hfc c (right_mem_Ioc.2 (by linarith))).mono Ioo_subset_Ioc_self

/-- Derivatives have no jumps: let `f` be differentiable on an open interval `I`, and let
`c ∈ I`. If `f'` has a limit `L` from the right at `c`, then `L = f'(c)`, and the same holds from
the left. So `f'` has no jump and no removable discontinuity in `I`.

In Lean: `I` is the open interval `(a, b)`. The one-sided limits in the first two parts are
Mathlib's `Tendsto`; jumps and removable discontinuities are those of Chapter 5. -/
@[book "cor:mvt-no-jump"]
theorem mvt_no_jump {f : ℝ → ℝ} {a b c : ℝ} (hf : DifferentiableOn ℝ f (Ioo a b))
    (hc : c ∈ Ioo a b) :
    (∀ L, Tendsto (deriv f) (𝓝[>] c) (𝓝 L) → L = deriv f c) ∧
    (∀ L, Tendsto (deriv f) (𝓝[<] c) (𝓝 L) → L = deriv f c) ∧
    (∀ L M, ¬ContIsJump (Ioo a b) (deriv f) c L M) ∧
    ¬ContIsRemovable (Ioo a b) (deriv f) c := by
  have hn : Ioo a b ∈ 𝓝 c := Ioo_mem_nhds hc.1 hc.2
  have hdc : HasDerivAt f (deriv f c) c := ((hf c hc).differentiableAt hn).hasDerivAt
  have hR : ∀ L, Tendsto (deriv f) (𝓝[>] c) (𝓝 L) → L = deriv f c := by
    intro L hL
    have h1 : HasDerivWithinAt f L (Ici c) c :=
      hasDerivWithinAt_Ici_of_tendsto_deriv hf (hf.continuousOn c hc)
        (mem_nhdsWithin_of_mem_nhds hn) hL
    exact (uniqueDiffWithinAt_Ici c).eq_deriv _ h1 hdc.hasDerivWithinAt
  have hL : ∀ L, Tendsto (deriv f) (𝓝[<] c) (𝓝 L) → L = deriv f c := by
    intro L hL
    have h1 : HasDerivWithinAt f L (Iic c) c :=
      hasDerivWithinAt_Iic_of_tendsto_deriv hf (hf.continuousOn c hc)
        (mem_nhdsWithin_of_mem_nhds hn) hL
    exact (uniqueDiffWithinAt_Iic c).eq_deriv _ h1 hdc.hasDerivWithinAt
  have hGT : 𝓝[Ioo a b ∩ Ioi c] c = 𝓝[>] c :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hn)
  have hLT : 𝓝[Ioo a b ∩ Iio c] c = 𝓝[<] c :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hn)
  refine ⟨hR, hL, ?_, ?_⟩
  · rintro L M ⟨hl, hr, hne⟩
    have e1 := hL L (by rw [← hLT]; exact (contLeftLimit_iff _ _ _ _).1 hl)
    have e2 := hR M (by rw [← hGT]; exact (contRightLimit_iff _ _ _ _).1 hr)
    exact hne (e1.trans e2.symm)
  · rintro ⟨L, hlim, hne⟩
    have ht := (contLimit_iff _ _ _ _).1 hlim
    have hle : 𝓝[>] c ≤ 𝓝[Ioo a b \ {c}] c := by
      rw [← hGT]
      exact nhdsWithin_mono _ fun x hx => ⟨hx.1, (mem_Ioi.1 hx.2).ne'⟩
    exact hne (hR L (ht.mono_left hle)).symm

/-! ### L'Hôpital's rule -/

/-- If `g(x) → 0` as `x → a⁺` and `g' ≠ 0` on `(a, b)`, then `g ≠ 0` on `(a, b)`. -/
theorem mvt_ne_zero_of_tendsto_right {g g' : ℝ → ℝ} {a b : ℝ}
    (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hga : Tendsto g (𝓝[>] a) (𝓝 0)) : ∀ x ∈ Ioo a b, g x ≠ 0 := by
  intro x hx hgx
  have hsub : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo_right hx.2.le
  have hgx' : Tendsto g (𝓝[<] x) (𝓝 0) := by
    rw [← hgx]
    exact (hgg' x hx).continuousAt.continuousWithinAt.tendsto
  obtain ⟨c, hc, hc0⟩ :=
    exists_hasDerivAt_eq_zero' hx.1 hga hgx' fun y hy => hgg' y (hsub hy)
  exact hg' c (hsub hc) hc0

/-- If `g(x) → 0` as `x → b⁻` and `g' ≠ 0` on `(a, b)`, then `g ≠ 0` on `(a, b)`. -/
theorem mvt_ne_zero_of_tendsto_left {g g' : ℝ → ℝ} {a b : ℝ}
    (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0)
    (hgb : Tendsto g (𝓝[<] b) (𝓝 0)) : ∀ x ∈ Ioo a b, g x ≠ 0 := by
  intro x hx hgx
  have hsub : Ioo x b ⊆ Ioo a b := Ioo_subset_Ioo_left hx.1.le
  have hgx' : Tendsto g (𝓝[>] x) (𝓝 0) := by
    rw [← hgx]
    exact (hgg' x hx).continuousAt.continuousWithinAt.tendsto
  obtain ⟨c, hc, hc0⟩ :=
    exists_hasDerivAt_eq_zero' hx.2 hgx' hgb fun y hy => hgg' y (hsub hy)
  exact hg' c (hsub hc) hc0

/-- L'Hôpital's rule: let `f` and `g` be differentiable on `(a, b)`, with `g'(x) ≠ 0` for all
`x ∈ (a, b)`. Suppose that `f(x) → 0` and `g(x) → 0` as `x → a⁺`, and that
`f'(x) / g'(x) → L` as `x → a⁺`. Then `g(x) ≠ 0` for `x ∈ (a, b)`, and `f(x) / g(x) → L` as
`x → a⁺`. The same holds for `x → b⁻`, for two-sided limits at an inner point, and for `L = ∞`
or `L = -∞`.

In Lean: this is the limit as `x → a⁺`; `mvt_lhopital_left` and `mvt_lhopital_two_sided` give the
other two cases. The derivatives of `f` and `g` are `f'` and `g'`. The limit is any filter `l`,
which covers `𝓝 L`, `atTop` for `∞` and `atBot` for `-∞`. -/
@[book "thm:lhopital"]
theorem mvt_lhopital {f g f' g' : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0)) (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[>] a) l) :
    (∀ x ∈ Ioo a b, g x ≠ 0) ∧ Tendsto (fun x => f x / g x) (𝓝[>] a) l :=
  ⟨mvt_ne_zero_of_tendsto_right hgg' hg' hga,
    HasDerivAt.lhopital_zero_right_on_Ioo hab hff' hgg' hg' hfa hga hdiv⟩

/-- L'Hôpital's rule as `x → b⁻`: the same statement with the limits taken from the left at
`b`. -/
@[book "thm:lhopital"]
theorem mvt_lhopital_left {f g f' g' : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ} (hab : a < b)
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgg' : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) (hfb : Tendsto f (𝓝[<] b) (𝓝 0))
    (hgb : Tendsto g (𝓝[<] b) (𝓝 0)) (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[<] b) l) :
    (∀ x ∈ Ioo a b, g x ≠ 0) ∧ Tendsto (fun x => f x / g x) (𝓝[<] b) l :=
  ⟨mvt_ne_zero_of_tendsto_left hgg' hg' hgb,
    HasDerivAt.lhopital_zero_left_on_Ioo hab hff' hgg' hg' hfb hgb hdiv⟩

/-- L'Hôpital's rule for two-sided limits at an inner point `c` of `(a, b)`: the same statement
with `f` and `g` differentiable on `(a, b)` except perhaps at `c`, and limits as `x → c`,
`x ≠ c`. -/
@[book "thm:lhopital"]
theorem mvt_lhopital_two_sided {f g f' g' : ℝ → ℝ} {a b c : ℝ} {l : Filter ℝ}
    (hc : c ∈ Ioo a b) (hff' : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (f' x) x)
    (hgg' : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Ioo a b, x ≠ c → g' x ≠ 0) (hfc : Tendsto f (𝓝[≠] c) (𝓝 0))
    (hgc : Tendsto g (𝓝[≠] c) (𝓝 0)) (hdiv : Tendsto (fun x => f' x / g' x) (𝓝[≠] c) l) :
    (∀ x ∈ Ioo a b, x ≠ c → g x ≠ 0) ∧ Tendsto (fun x => f x / g x) (𝓝[≠] c) l := by
  have hlt : 𝓝[<] c ≤ 𝓝[≠] c := nhdsWithin_mono _ fun _ hx => ne_of_lt hx
  have hgt : 𝓝[>] c ≤ 𝓝[≠] c := nhdsWithin_mono _ fun _ hx => ne_of_gt hx
  have hL := mvt_lhopital_left hc.1
    (fun x hx => hff' x ⟨hx.1, hx.2.trans hc.2⟩ hx.2.ne)
    (fun x hx => hgg' x ⟨hx.1, hx.2.trans hc.2⟩ hx.2.ne)
    (fun x hx => hg' x ⟨hx.1, hx.2.trans hc.2⟩ hx.2.ne)
    (hfc.mono_left hlt) (hgc.mono_left hlt) (hdiv.mono_left hlt)
  have hR := mvt_lhopital hc.2
    (fun x hx => hff' x ⟨hc.1.trans hx.1, hx.2⟩ hx.1.ne')
    (fun x hx => hgg' x ⟨hc.1.trans hx.1, hx.2⟩ hx.1.ne')
    (fun x hx => hg' x ⟨hc.1.trans hx.1, hx.2⟩ hx.1.ne')
    (hfc.mono_left hgt) (hgc.mono_left hgt) (hdiv.mono_left hgt)
  refine ⟨fun x hx hxc => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hxc with h | h
    · exact hL.1 x ⟨hx.1, h⟩
    · exact hR.1 x ⟨h, hx.2⟩
  · rw [← nhdsLT_sup_nhdsGT]
    exact hL.2.sup hR.2

/-! ### Convex functions -/

/-- Convex function: let `I` be an interval. A function `f : I → ℝ` is convex when
`f(t x + (1 - t) y) ≤ t f(x) + (1 - t) f(y)` for all `x, y ∈ I` and all `t ∈ [0, 1]`.

In Lean: `f` is a function on `ℝ`, and only its values on `I` count. -/
@[book "def:convex-function"]
def MvtConvex (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Icc (0 : ℝ) 1, f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y

/-- The function `f` is concave on `I` when `-f` is convex on `I`. -/
@[book "def:convex-function"]
def MvtConcave (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  MvtConvex (fun x => -f x) I

/-- The function `f` is strictly convex on `I` when the inequality is strict for `x ≠ y` and
`0 < t < 1`. -/
@[book "def:convex-function"]
def MvtStrictConvex (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∀ t ∈ Ioo (0 : ℝ) 1,
    f (t * x + (1 - t) * y) < t * f x + (1 - t) * f y

/-- On an interval, convexity of the book is Mathlib's `ConvexOn`. -/
theorem mvtConvex_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    MvtConvex f I ↔ ConvexOn ℝ I f := by
  constructor
  · intro h
    refine ⟨hI.convex, fun x hx y hy s t hs _ hst => ?_⟩
    obtain rfl : t = 1 - s := by linarith
    simpa only [smul_eq_mul] using h x hx y hy s ⟨hs, by linarith⟩
  · rintro ⟨_, h⟩ x hx y hy t ⟨h0, h1⟩
    simpa only [smul_eq_mul] using h hx hy h0 (sub_nonneg.2 h1) (by ring)

/-- On an interval, concavity of the book is Mathlib's `ConcaveOn`. -/
theorem mvtConcave_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    MvtConcave f I ↔ ConcaveOn ℝ I f :=
  (mvtConvex_iff hI).trans neg_convexOn_iff

/-- On an interval, strict convexity of the book is Mathlib's `StrictConvexOn`. -/
theorem mvtStrictConvex_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    MvtStrictConvex f I ↔ StrictConvexOn ℝ I f := by
  constructor
  · intro h
    refine ⟨hI.convex, fun x hx y hy hxy s t hs ht hst => ?_⟩
    obtain rfl : t = 1 - s := by linarith
    simpa only [smul_eq_mul] using h x hx y hy hxy s ⟨hs, by linarith⟩
  · rintro ⟨_, h⟩ x hx y hy hxy t ⟨h0, h1⟩
    simpa only [smul_eq_mul] using h hx hy hxy h0 (sub_pos.2 h1) (by ring)

/-- The slope `s(x, y) = (f(y) - f(x)) / (y - x)` of the chord of `f` from `x` to `y`. -/
noncomputable def mvtChordSlope (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f y - f x) / (y - x)

/-- Slopes of chords: let `f` be convex on `I`, and let `x < z < y` be points of `I`. Then
`s(x, z) ≤ s(x, y) ≤ s(z, y)`. Conversely, if `s(x, z) ≤ s(z, y)` for all such points, then `f`
is convex.

In Lean: `I` is a set with `Set.OrdConnected`, and `s` is `mvtChordSlope f`. -/
@[book "lem:mvt-three-chords"]
theorem mvt_three_chords {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    (MvtConvex f I → ∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ I, x < z → z < y →
      mvtChordSlope f x z ≤ mvtChordSlope f x y ∧ mvtChordSlope f x y ≤ mvtChordSlope f z y) ∧
    ((∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ I, x < z → z < y → mvtChordSlope f x z ≤ mvtChordSlope f z y) →
      MvtConvex f I) := by
  constructor
  · intro h x hx _ _ y hy hxz hzy
    have hc := (mvtConvex_iff hI).1 h
    exact ⟨hc.secant_mono_aux2 hx hy hxz hzy, hc.secant_mono_aux3 hx hy hxz hzy⟩
  · intro h
    rw [mvtConvex_iff hI]
    exact convexOn_of_slope_mono_adjacent hI.convex fun hx hz hxy hyz =>
      h _ hx _ (hI.out hx hz ⟨hxy.le, hyz.le⟩) _ hz hxy hyz

/-- Convexity and derivatives: let `f` be differentiable on an open interval `I`.

1. `f` is convex on `I` if and only if `f'` is increasing on `I`.
2. If `f` is twice differentiable on `I`, then `f` is convex on `I` if and only if `f''(x) ≥ 0`
   for all `x ∈ I`.
3. If `f` is convex on `I`, then `f(x) ≥ f(c) + f'(c)(x - c)` for all `x, c ∈ I`: the graph lies
   above each tangent line.

In Lean: an open interval is an open set with `Set.OrdConnected`. "Twice differentiable" says
that `f'` is differentiable on `I`, and `f''` is `deriv (deriv f)`. -/
@[book "prop:convex-second-derivative"]
theorem mvt_convex_second_derivative {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hIo : IsOpen I) (hf : DifferentiableOn ℝ f I) :
    (MvtConvex f I ↔ MonotoneOn (deriv f) I) ∧
    (DifferentiableOn ℝ (deriv f) I → (MvtConvex f I ↔ ∀ x ∈ I, 0 ≤ deriv (deriv f) x)) ∧
    (MvtConvex f I → ∀ x ∈ I, ∀ c ∈ I, f c + deriv f c * (x - c) ≤ f x) := by
  have hconv : Convex ℝ I := hI.convex
  have hint : interior I = I := hIo.interior_eq
  have hfd : ∀ x ∈ I, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (hIo.mem_nhds hx)
  have h1 : MvtConvex f I ↔ MonotoneOn (deriv f) I := by
    rw [mvtConvex_iff hI]
    refine ⟨fun h => h.monotoneOn_deriv hfd, fun h => ?_⟩
    exact MonotoneOn.convexOn_of_deriv hconv hf.continuousOn (by rwa [hint]) (by rwa [hint])
  refine ⟨h1, fun hf2 => ?_, fun h x hx c hc => ?_⟩
  · rw [h1]
    have hd2 : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x := fun x hx =>
      (hf2 x hx).differentiableAt (hIo.mem_nhds hx)
    have hs := mvt_derivative_sign_monotone (f := deriv f) hI hf2.continuousOn (by rwa [hint])
    rw [hint] at hs
    exact ⟨hs.2.2.2.2, hs.1⟩
  · have hc' := (mvtConvex_iff hI).1 h
    rcases lt_trichotomy x c with hxc | rfl | hcx
    · have hs := hc'.slope_le_deriv hx hc hxc (hfd c hc)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxc)] at hs
      linarith
    · simp
    · have hs := hc'.deriv_le_slope hc hx hcx (hfd c hc)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hcx)] at hs
      linarith

/-- Jensen's inequality: let `f` be convex on an interval `I`. Let `x₁, ..., xₙ ∈ I`, and let
`t₁, ..., tₙ ≥ 0` with `t₁ + ... + tₙ = 1`. Then `f(∑ tᵢ xᵢ) ≤ ∑ tᵢ f(xᵢ)`.

In Lean: the indices run over `Fin n`. -/
@[book "prop:jensen-finite"]
theorem mvt_jensen_finite {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : MvtConvex f I)
    {n : ℕ} (x t : Fin n → ℝ) (hx : ∀ i, x i ∈ I) (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i = 1) :
    f (∑ i, t i * x i) ≤ ∑ i, t i * f (x i) := by
  simpa only [smul_eq_mul] using
    ((mvtConvex_iff hI).1 hf).map_sum_le (t := Finset.univ) (fun i _ => ht i) hsum
      (fun i _ => hx i)

/-! ### Curve sketching -/

/-- Inflection point: let `f` be differentiable on an open interval that contains `c`. The point
`c` is an inflection point of `f` when there is a `δ > 0` such that `f` is convex on
`(c - δ, c]` and concave on `[c, c + δ)`, or concave on the first and convex on the second.

In Lean: the definition has a meaning for each function `f`, and the book uses it for a
differentiable `f`. -/
@[book "def:mvt-inflection-point"]
def MvtInflection (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, (MvtConvex f (Ioc (c - δ) c) ∧ MvtConcave f (Ico c (c + δ))) ∨
    (MvtConcave f (Ioc (c - δ) c) ∧ MvtConvex f (Ico c (c + δ)))

/-- An inflection point in terms of Mathlib's `ConvexOn` and `ConcaveOn`. -/
theorem mvtInflection_iff (f : ℝ → ℝ) (c : ℝ) :
    MvtInflection f c ↔ ∃ δ > 0,
      (ConvexOn ℝ (Ioc (c - δ) c) f ∧ ConcaveOn ℝ (Ico c (c + δ)) f) ∨
      (ConcaveOn ℝ (Ioc (c - δ) c) f ∧ ConvexOn ℝ (Ico c (c + δ)) f) :=
  exists_congr fun _ => and_congr_right fun _ => or_congr
    (and_congr (mvtConvex_iff ordConnected_Ioc) (mvtConcave_iff ordConnected_Ico))
    (and_congr (mvtConcave_iff ordConnected_Ioc) (mvtConvex_iff ordConnected_Ico))

end Math3.N1
