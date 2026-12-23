/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.MeanInequalities
import Math3.N2.Ch04TotalDerivative
import Math3.N2.Ch08InverseImplicit

/-!
# N2 Chapter 9: Lagrange multipliers

This module states and proves the results of Chapter 9 of the volume N2.

* Constrained extrema `LagConstrainedExtr`, with their link to `IsLocalExtrOn`, and the zero
  derivative along a curve in the constraint set.
* The curves with a given velocity in a level set, from the implicit function theorem of
  Chapter 8.
* The rule of Lagrange for one constraint and for several constraints, from the weak forms
  `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d` and
  `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt` of Mathlib.
* The Lagrange function `lagFunction`, and the multiplier as a rate.
* The inequality of the means, the extreme values of the Rayleigh quotient, and the sign of the
  multiplier on the boundary of a set `g ≤ c`.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`. The derivative `Df(a)` of a real function is
`fderiv ℝ f a`, a linear map to `ℝ`. The rule `∇f(a) = λ ∇g(a)` is stated in the equal form
`Df(a) = λ Dg(a)`, and `∇g(a) ≠ 0` is `Dg(a) ≠ 0`. The maps are defined on all of `ℝ^n`; an open
set `U` of the book is a hypothesis where it is needed.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open Filter Topology Set Metric
open scoped InnerProductSpace

variable {n m : ℕ}

/-! ### Constrained extrema -/

/-- Constrained extremum: let `S` be a subset of `ℝ^n`, let `f` be a real function defined on a set
that contains `S`, and let `a` be a point of `S`. Then `f` has a local maximum on `S` at `a` if
there is an `r > 0` such that `f(x) ≤ f(a)` for all `x` in `S ∩ B(a, r)`. A local minimum on `S`
has `f(x) ≥ f(a)` instead. Both are constrained extrema.

In Lean: by `lagConstrainedExtr_iff`, this is `IsLocalExtrOn f S a` of Mathlib. -/
@[book "def:constrained-extremum"]
def LagConstrainedExtr (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ r > 0, ∀ x ∈ S ∩ ball a r, f x ≤ f a) ∨ (∃ r > 0, ∀ x ∈ S ∩ ball a r, f a ≤ f x)

/-- A constrained extremum is a local extremum on `S` in the sense of Mathlib. -/
theorem lagConstrainedExtr_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)} :
    LagConstrainedExtr f S a ↔ IsLocalExtrOn f S a := by
  have key : ∀ p : EuclideanSpace ℝ (Fin n) → Prop,
      (∃ r > 0, ∀ x ∈ S ∩ ball a r, p x) ↔ ∀ᶠ x in 𝓝[S] a, p x := by
    intro p
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    constructor
    · rintro ⟨r, hr, h⟩
      refine ⟨r, hr, ?_⟩
      intro x hx hxS
      exact h x ⟨hxS, hx⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, fun x hx => h (mem_ball.1 hx.2) hx.1⟩
  unfold LagConstrainedExtr IsLocalExtrOn IsExtrFilter IsMinFilter IsMaxFilter
  exact or_comm.trans (or_congr (key _) (key _))

/-- Extrema along a curve: let `U` be an open set of `ℝ^n`, let `f : U → ℝ` be differentiable,
and let `S ⊆ U`. Suppose that `f` has a local extremum on `S` at `a`. Let
`γ : (-δ, δ) → ℝ^n` be a curve with values in `S` that is differentiable at 0, with `γ(0) = a`.
Then `∇f(a) · γ'(0) = 0`.

In Lean: `f` is differentiable at `a`, and `v` is the velocity `γ'(0)`. -/
@[book "prop:lag-curve-velocity"]
theorem lag_curve_velocity {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f a) (hext : IsLocalExtrOn f S a)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ) (hS : ∀ t ∈ Ioo (-δ) δ, γ t ∈ S)
    (h0 : γ 0 = a) {v : EuclideanSpace ℝ (Fin n)} (hγ : HasDerivAt γ v 0) :
    ⟪totGradient f a, v⟫_ℝ = 0 := by
  have hfa : HasFDerivAt f (fderiv ℝ f a) (γ 0) := by
    rw [h0]
    exact hf.hasFDerivAt
  have hd : HasDerivAt (f ∘ γ) (fderiv ℝ f a v) 0 := hfa.comp_hasDerivAt 0 hγ
  rw [← h0] at hext
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hδ) hS
  have ht : Tendsto γ (𝓝 0) (𝓝[S] (γ 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto, hmem⟩
  have hloc : IsLocalExtr (f ∘ γ) 0 := IsExtrFilter.comp_of_tendsto hext ht
  rw [← lineDeriv_eq_inner_totGradient hf, hf.lineDeriv_eq_fderiv]
  exact hloc.hasDerivAt_eq_zero hd

/-- Curves with a given velocity: let `U` be an open set of `ℝ^n`, let `g : U → ℝ^m` be of class
`C^1` with `m < n`, let `S = {x ∈ U : g(x) = c}`, and let `a` be a point of `S` where `Dg(a)` has
rank `m`. Then for each `v` with `Dg(a) v = 0`, there are a `δ > 0` and a `C^1` curve
`γ : (-δ, δ) → S` with `γ(0) = a` and `γ'(0) = v`.

In Lean: the rank condition is `InvRegularPoint g a` of Chapter 8, and the bound `m < n` is not
needed. The proof is `mem_invTangentSpace_of_ker`, from the implicit function theorem. -/
@[book "lem:lag-tangent-curves"]
theorem lag_tangent_curves {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hg : ContDiffOn ℝ 1 g U)
    {c : EuclideanSpace ℝ (Fin m)} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (hac : g a = c)
    (hreg : InvRegularPoint g a) {v : EuclideanSpace ℝ (Fin n)} (hv : fderiv ℝ g a v = 0) :
    ∃ δ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 γ (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo (-δ) δ, γ t ∈ U ∩ {x | g x = c}) ∧ γ 0 = a ∧ HasDerivAt γ v 0 := by
  subst hac
  exact mem_invTangentSpace_of_ker hU hg ha hreg hv

/-! ### The rule of Lagrange -/

/-- A function of class `C^1` on an open set has a strict derivative at each point of the set. -/
theorem lag_hasStrictFDerivAt {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U) {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ U) : HasStrictFDerivAt f (fderiv ℝ f a) a := by
  have h := hf.contDiffAt (hU.mem_nhds ha)
  exact h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero

/-- Lagrange, one constraint: let `U` be an open set of `ℝ^n`, let `f` and `g` be functions of
class `C^1` on `U`, let `c` be a number, and let `S = {x ∈ U : g(x) = c}`. Suppose that `f` has a
local extremum on `S` at `a`, and that `∇g(a) ≠ 0`. Then there is exactly one number `λ` with
`∇f(a) = λ ∇g(a)`.

In Lean: the rule is `Df(a) = λ Dg(a)`, and `a ∈ S` is `a ∈ U` with `g(a) = c`. -/
@[book "thm:lagrange-one-constraint"]
theorem lagrange_one_constraint {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    {c : ℝ} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (hga : g a = c)
    (hext : IsLocalExtrOn f (U ∩ {x | g x = c}) a) (hg0 : fderiv ℝ g a ≠ 0) :
    ∃! l : ℝ, fderiv ℝ f a = l • fderiv ℝ g a := by
  subst hga
  have hext' : IsLocalExtrOn f {x | g x = g a} a := by
    have h := hext
    unfold IsLocalExtrOn at h ⊢
    rwa [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ha))] at h
  obtain ⟨μ, ν, hne, h⟩ := hext'.exists_multipliers_of_hasStrictFDerivAt_1d
    (lag_hasStrictFDerivAt hU hg ha) (lag_hasStrictFDerivAt hU hf ha)
  have hν : ν ≠ 0 := by
    rintro rfl
    have hμ : μ ≠ 0 := by
      intro hμ
      exact hne (by simp [hμ])
    rw [zero_smul, add_zero] at h
    exact hg0 ((smul_eq_zero.mp h).resolve_left hμ)
  have hex : fderiv ℝ f a = -(μ / ν) • fderiv ℝ g a := by
    have h2 : ν • fderiv ℝ f a = -(μ • fderiv ℝ g a) := eq_neg_of_add_eq_zero_right h
    calc fderiv ℝ f a = ν⁻¹ • (ν • fderiv ℝ f a) := by
          rw [smul_smul, inv_mul_cancel₀ hν, one_smul]
      _ = -(μ / ν) • fderiv ℝ g a := by
        rw [h2, smul_neg, smul_smul, div_eq_inv_mul]
        exact (neg_smul _ _).symm
  exact ⟨-(μ / ν), hex, fun l hl => smul_left_injective ℝ hg0 (hl.symm.trans hex)⟩

/-- The number `λ` is a Lagrange multiplier of `f` and `g` at `a`: `Df(a) = λ Dg(a)`. -/
def IsLagMultiplier (f g : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    Prop :=
  fderiv ℝ f a = l • fderiv ℝ g a

/-- Lagrange multiplier and Lagrange function: the number `λ` of the rule `∇f(a) = λ ∇g(a)` is the
Lagrange multiplier of `a`. The Lagrange function of `f` and the constraint `g = c` is
`L(x, λ) = f(x) - λ (g(x) - c)`, a function of the `n + 1` variables `(x, λ)`.

In Lean: the multipliers are `IsLagMultiplier`. -/
@[book "def:lagrange-multiplier"]
def lagFunction (f g : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (l : ℝ) : ℝ :=
  f x - l * (g x - c)

/-- On the constraint set, the Lagrange function is `f`. -/
theorem lagFunction_of_eq {f g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : g x = c) (l : ℝ) : lagFunction f g c x l = f x := by
  simp [lagFunction, hx]

/-- The multiplier as a rate, at one point. -/
theorem lag_multiplier_rate_at {f g : EuclideanSpace ℝ (Fin n) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {a : ℝ → EuclideanSpace ℝ (Fin n)} {c l : ℝ} (hc : c ∈ I) {a' : EuclideanSpace ℝ (Fin n)}
    (ha : HasDerivAt a a' c) (hgI : ∀ t ∈ I, g (a t) = t) (hf : DifferentiableAt ℝ f (a c))
    (hg : DifferentiableAt ℝ g (a c)) (hl : fderiv ℝ f (a c) = l • fderiv ℝ g (a c)) :
    HasDerivAt (fun t => f (a t)) l c := by
  have h1 : HasDerivAt (g ∘ a) (fderiv ℝ g (a c) a') c := hg.hasFDerivAt.comp_hasDerivAt c ha
  have h2 : HasDerivAt (g ∘ a) 1 c :=
    (hasDerivAt_id c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hc) fun t ht => hgI t ht)
  have h3 : fderiv ℝ g (a c) a' = 1 := h1.unique h2
  have h4 : HasDerivAt (f ∘ a) (fderiv ℝ f (a c) a') c := hf.hasFDerivAt.comp_hasDerivAt c ha
  have h5 : fderiv ℝ f (a c) a' = l := by
    rw [hl]
    change l • fderiv ℝ g (a c) a' = l
    rw [h3, smul_eq_mul, mul_one]
  rw [h5] at h4
  exact h4

/-- The multiplier as a rate: let `f` and `g` be of class `C^1` on an open set `U` of `ℝ^n`. Let
`a(c)`, for `c` in an open interval, be a differentiable curve in `U` with `g(a(c)) = c`, such that
`∇f(a(c)) = λ(c) ∇g(a(c))` for each `c`. Then `d/dc f(a(c)) = λ(c)`.

In Lean: the interval is an open set `I` of `ℝ`, and `f` and `g` are differentiable at the points
of the curve. -/
@[book "prop:lag-multiplier-rate"]
theorem lag_multiplier_rate {f g : EuclideanSpace ℝ (Fin n) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {a a' : ℝ → EuclideanSpace ℝ (Fin n)} {l : ℝ → ℝ} (ha : ∀ t ∈ I, HasDerivAt a (a' t) t)
    (hgI : ∀ t ∈ I, g (a t) = t) (hf : ∀ t ∈ I, DifferentiableAt ℝ f (a t))
    (hg : ∀ t ∈ I, DifferentiableAt ℝ g (a t))
    (hl : ∀ t ∈ I, fderiv ℝ f (a t) = l t • fderiv ℝ g (a t)) :
    ∀ t ∈ I, HasDerivAt (fun s => f (a s)) (l t) t := fun t ht =>
  lag_multiplier_rate_at hI ht (ha t ht) hgI (hf t ht) (hg t ht) (hl t ht)

/-- Lagrange, several constraints: let `U` be an open set of `ℝ^n`, let `f : U → ℝ` and
`g = (g_1, ..., g_m) : U → ℝ^m` be of class `C^1`, and let `S = {x ∈ U : g(x) = c}`. Suppose that
`f` has a local extremum on `S` at `a`, and that the gradients `∇g_1(a), ..., ∇g_m(a)` are linearly
independent. Then there are unique numbers `λ_1, ..., λ_m` with
`∇f(a) = λ_1 ∇g_1(a) + ... + λ_m ∇g_m(a)`.

In Lean: the constraints are `m` real functions `g i`, and the derivatives `Dg_i(a)` take the place
of the gradients. -/
@[book "thm:lagrange-several-constraints"]
theorem lagrange_several_constraints {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ∀ i, ContDiffOn ℝ 1 (g i) U) {c : Fin m → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (hga : ∀ i, g i a = c i)
    (hext : IsLocalExtrOn f (U ∩ {x | ∀ i, g i x = c i}) a)
    (hli : LinearIndependent ℝ fun i => fderiv ℝ (g i) a) :
    ∃! l : Fin m → ℝ, fderiv ℝ f a = ∑ i, l i • fderiv ℝ (g i) a := by
  have hc : c = fun i => g i a := funext fun i => (hga i).symm
  subst hc
  have hext' : IsLocalExtrOn f {x | ∀ i, g i x = g i a} a := by
    have h := hext
    unfold IsLocalExtrOn at h ⊢
    rwa [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ha))] at h
  obtain ⟨Λ, Λ₀, hne, h⟩ := hext'.exists_multipliers_of_hasStrictFDerivAt
    (fun i => lag_hasStrictFDerivAt hU (hg i) ha) (lag_hasStrictFDerivAt hU hf ha)
  have hli' := Fintype.linearIndependent_iff.1 hli
  have hΛ₀ : Λ₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at h
    exact hne (Prod.ext (funext fun i => hli' Λ h i) rfl)
  have hex : fderiv ℝ f a = ∑ i, (-(Λ i / Λ₀)) • fderiv ℝ (g i) a := by
    have h2 : Λ₀ • fderiv ℝ f a = -∑ i, Λ i • fderiv ℝ (g i) a := eq_neg_of_add_eq_zero_right h
    calc fderiv ℝ f a = Λ₀⁻¹ • (Λ₀ • fderiv ℝ f a) := by
          rw [smul_smul, inv_mul_cancel₀ hΛ₀, one_smul]
      _ = ∑ i, (-(Λ i / Λ₀)) • fderiv ℝ (g i) a := by
        rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← neg_smul, div_eq_inv_mul]
  refine ⟨fun i => -(Λ i / Λ₀), hex, fun l hl => funext fun i => ?_⟩
  have h3 : ∑ i, (l i - (-(Λ i / Λ₀))) • fderiv ℝ (g i) a = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hl, ← hex, sub_self]
  exact sub_eq_zero.1 (hli' _ h3 i)

/-! ### Applications -/

/-- Inequality of the means: for all positive numbers `x_1, ..., x_n`,
`(x_1 x_2 ... x_n)^{1/n} ≤ (x_1 + ... + x_n) / n`, with equality only when
`x_1 = x_2 = ... = x_n`.

In Lean: the proof uses the weighted inequality `Real.geom_mean_le_arith_mean_weighted` of Mathlib,
with the weights `1/n`. -/
@[book "prop:lag-am-gm"]
theorem lag_am_gm (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (∏ i, x i) ^ (1 / (n : ℝ)) ≤ (∑ i, x i) / n ∧
      ((∏ i, x i) ^ (1 / (n : ℝ)) = (∑ i, x i) / n ↔ ∀ i j, x i = x j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) < 1 / n := fun _ _ => one_div_pos.2 hn'
  have hw' : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hn'.ne'
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i := fun i _ => (hx i).le
  have hP : ∏ i, x i ^ (1 / (n : ℝ)) = (∏ i, x i) ^ (1 / (n : ℝ)) :=
    Real.finsetProd_rpow _ _ hz _
  have hS : ∑ i, 1 / (n : ℝ) * x i = (∑ i, x i) / n := by
    rw [← Finset.mul_sum]
    ring
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (n : ℝ)) x
    (fun i hi => (hw i hi).le) hw' hz
  have h2 := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ (fun _ => 1 / (n : ℝ)) x
    hw hw' hz
  simp only [hP, hS] at h1 h2
  exact ⟨h1, h2.trans ⟨fun h i j => h i (Finset.mem_univ _) j (Finset.mem_univ _),
    fun h i _ j _ => h i j⟩⟩

/-- The quadratic form `Q(x) = x · T x` of a linear map `T` of `ℝ^n`. -/
noncomputable def lagQuadForm (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, T x⟫_ℝ

/-- The form `Q` is the function `reApplyInnerSelf` of Mathlib. -/
theorem lagQuadForm_eq (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : lagQuadForm T x = T.reApplyInnerSelf x := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  exact real_inner_comm _ _

/-- An eigenvalue of a unit eigenvector `p` is the value `Q(p)`. -/
theorem lag_eigen_eq {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ = 1) {μ : ℝ} (h : T p = μ • p) :
    μ = lagQuadForm T p := by
  unfold lagQuadForm
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
  ring

/-- Extreme values of the Rayleigh quotient: let `A` be a real symmetric `n × n` matrix, and let
`Q(x) = x · Ax`. On the unit sphere `‖x‖ = 1`, the form `Q` has a largest value `λ_max` and a
smallest value `λ_min`. Each point where one of them is taken is an eigenvector of `A`, with the
eigenvalue `λ_max` or `λ_min`. Every real eigenvalue of `A` lies between `λ_min` and `λ_max`.

In Lean: the matrix is a self-adjoint linear map `T` of `ℝ^n` with `n > 0`, and `Q` is
`lagQuadForm T`. The proof of the eigenvectors uses `IsSelfAdjoint.hasEigenvector_of_isMaxOn` of
Mathlib. -/
@[book "prop:rayleigh-quotient-extremum"]
theorem rayleigh_quotient_extremum (hn : 0 < n)
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hT : IsSelfAdjoint T) :
    (∃ p ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsMaxOn (lagQuadForm T) (sphere 0 1) p) ∧
    (∃ q ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsMinOn (lagQuadForm T) (sphere 0 1) q) ∧
    (∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsMaxOn (lagQuadForm T) (sphere 0 1) p →
      T p = lagQuadForm T p • p) ∧
    (∀ q ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsMinOn (lagQuadForm T) (sphere 0 1) q →
      T q = lagQuadForm T q • q) ∧
    ∀ p q : EuclideanSpace ℝ (Fin n), IsMaxOn (lagQuadForm T) (sphere 0 1) p →
      IsMinOn (lagQuadForm T) (sphere 0 1) q → ∀ (μ : ℝ) (v : EuclideanSpace ℝ (Fin n)),
        v ≠ 0 → T v = μ • v → lagQuadForm T q ≤ μ ∧ μ ≤ lagQuadForm T p := by
  have hcont : Continuous (lagQuadForm T) := continuous_id.inner T.continuous
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  have hfun : lagQuadForm T = T.reApplyInnerSelf := funext (lagQuadForm_eq T)
  have hnorm : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖p‖ = 1 :=
    fun p hp => mem_sphere_zero_iff_norm.1 hp
  have hp0 : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, p ≠ 0 := fun p hp h0 => by
    have := hnorm p hp
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine ⟨(isCompact_sphere 0 1).exists_isMaxOn hne hcont.continuousOn,
    (isCompact_sphere 0 1).exists_isMinOn hne hcont.continuousOn, fun p hp h => ?_,
    fun q hq h => ?_, fun p q hp hq μ v hv hTv => ?_⟩
  · have h' : IsMaxOn T.reApplyInnerSelf (sphere 0 ‖p‖) p := by
      rw [hnorm p hp, ← hfun]
      exact h
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, T p = μ • p :=
      ⟨_, (hT.hasEigenvector_of_isMaxOn (hp0 p hp) h').apply_eq_smul⟩
    rw [← lag_eigen_eq (hnorm p hp) hμ]
    exact hμ
  · have h' : IsMinOn T.reApplyInnerSelf (sphere 0 ‖q‖) q := by
      rw [hnorm q hq, ← hfun]
      exact h
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, T q = μ • q :=
      ⟨_, (hT.hasEigenvector_of_isMinOn (hp0 q hq) h').apply_eq_smul⟩
    rw [← lag_eigen_eq (hnorm q hq) hμ]
    exact hμ
  · have hu : ‖(‖v‖⁻¹ • v)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have hTu : T (‖v‖⁻¹ • v) = μ • (‖v‖⁻¹ • v) := by
      rw [map_smul, hTv, smul_comm]
    have hμ := lag_eigen_eq hu hTu
    have hmem : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      mem_sphere_zero_iff_norm.2 hu
    rw [hμ]
    exact ⟨hq hmem, hp hmem⟩

/-- The sign of the multiplier at a local maximum on the set `g ≤ c`. -/
theorem lag_boundary_sign_max {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    {c : ℝ} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (hga : g a = c)
    (hg0 : fderiv ℝ g a ≠ 0) (hmax : IsLocalMaxOn f (U ∩ {x | g x ≤ c}) a) :
    ∃ l : ℝ, fderiv ℝ f a = l • fderiv ℝ g a ∧ 0 ≤ l := by
  have hsub : U ∩ {x | g x = c} ⊆ U ∩ {x | g x ≤ c} :=
    inter_subset_inter_right U fun x (hx : g x = c) => le_of_eq hx
  have hS : IsLocalExtrOn f (U ∩ {x | g x = c}) a :=
    Or.inr (hmax.filter_mono (nhdsWithin_mono a hsub))
  obtain ⟨l, hl, -⟩ := lagrange_one_constraint hU hf hg ha hga hS hg0
  refine ⟨l, hl, ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g a v ≠ 0 := by
    by_contra h
    refine hg0 (ContinuousLinearMap.ext fun v => ?_)
    have h' : fderiv ℝ g a v = 0 := by
      by_contra hv
      exact h ⟨v, hv⟩
    simpa using h'
  obtain ⟨y, hd⟩ : ∃ y, fderiv ℝ g a y < 0 := by
    refine ⟨-(fderiv ℝ g a v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, neg_mul, neg_lt_zero]
    exact mul_self_pos.2 hv
  have hline : HasDerivAt (fun t : ℝ => a + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add a
  have hlim : Tendsto (fun t : ℝ => a + t • y) (𝓝 0) (𝓝 a) := by
    have := hline.continuousAt.tendsto
    simpa using this
  have hfd : DifferentiableAt ℝ f a :=
    (hf.contDiffAt (hU.mem_nhds ha)).differentiableAt one_ne_zero
  have hgd : DifferentiableAt ℝ g a :=
    (hg.contDiffAt (hU.mem_nhds ha)).differentiableAt one_ne_zero
  have hψ : HasDerivAt (fun t : ℝ => g (a + t • y)) (fderiv ℝ g a y) 0 :=
    hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hφ : HasDerivAt (fun t : ℝ => f (a + t • y)) (fderiv ℝ f a y) 0 :=
    hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h1 := hψ.tendsto_slope_zero_right.eventually_lt_const hd
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t • y ∈ U ∩ {x | g x ≤ c} := by
    filter_upwards [h1, eventually_mem_nhdsWithin,
      (hlim.mono_left nhdsWithin_le_nhds).eventually (hU.eventually_mem ha)] with t ht ht0 htU
    refine ⟨htU, ?_⟩
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have ht0' : (0 : ℝ) < t := ht0
    have hpos : 0 < t⁻¹ := inv_pos.2 ht0'
    change g (a + t • y) ≤ c
    refine not_lt.1 fun hX => ?_
    have := mul_pos hpos (show 0 < g (a + t • y) - g a by linarith)
    linarith
  have htend : Tendsto (fun t : ℝ => a + t • y) (𝓝[>] 0) (𝓝[U ∩ {x | g x ≤ c}] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left nhdsWithin_le_nhds, hin⟩
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (a + t • y) ≤ f a :=
    htend.eventually (p := fun x => f x ≤ f a) hmax
  have hD : fderiv ℝ f a y ≤ 0 := by
    refine le_of_tendsto hφ.tendsto_slope_zero_right ?_
    filter_upwards [hle, eventually_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have ht0' : (0 : ℝ) < t := ht0
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 ht0').le (sub_nonpos.2 ht)
  have hDl : fderiv ℝ f a y = l * fderiv ℝ g a y := by
    rw [hl]
    rfl
  refine not_lt.1 fun hneg => ?_
  rw [hDl] at hD
  exact absurd hD (not_le.2 (mul_pos_of_neg_of_neg hneg hd))

/-- The sign of the multiplier: let `f` and `g` be of class `C^1` on an open set `U` of `ℝ^n`, and
let `D = {x ∈ U : g(x) ≤ c}`. Suppose that `f` has a local maximum on `D` at a point `a` with
`g(a) = c` and `∇g(a) ≠ 0`. Then `∇f(a) = λ ∇g(a)` with `λ ≥ 0`. At a local minimum on `D` the same
holds with `λ ≤ 0`. -/
@[book "prop:lag-boundary-sign"]
theorem lag_boundary_sign {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    {c : ℝ} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) (hga : g a = c)
    (hg0 : fderiv ℝ g a ≠ 0) :
    (IsLocalMaxOn f (U ∩ {x | g x ≤ c}) a →
      ∃ l : ℝ, fderiv ℝ f a = l • fderiv ℝ g a ∧ 0 ≤ l) ∧
    (IsLocalMinOn f (U ∩ {x | g x ≤ c}) a →
      ∃ l : ℝ, fderiv ℝ f a = l • fderiv ℝ g a ∧ l ≤ 0) := by
  refine ⟨lag_boundary_sign_max hU hf hg ha hga hg0, fun hmin => ?_⟩
  obtain ⟨l, hl, hl0⟩ := lag_boundary_sign_max hU hf.neg hg ha hga hg0 hmin.neg
  rw [fderiv_fun_neg] at hl
  refine ⟨-l, ?_, by linarith⟩
  rw [neg_smul, ← hl, neg_neg]

end Math3.N2
