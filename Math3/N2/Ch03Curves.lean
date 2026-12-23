/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Math3.Core

/-!
# N2 Chapter 3: curves

This module states and proves the results of Chapter 3 of the volume N2.

* Parametrized curves `CurIsCurve`, the velocity `curVelocity`, regular curves `CurRegular` and
  the unit tangent `curUnitTangent`.
* The arc length `curArcLength` as a supremum over inscribed polygons, rectifiable curves, the
  additivity of the arc length, the bound of the norm of an integral, and the arc length of a
  curve of class `C^1` as the integral of its speed.
* Reparametrizations `CurReparam`, the invariance of the arc length under a monotone change of
  parameter, and unit speed curves `CurUnitSpeed`.
* The curvature `curCurvature` and the principal normal `curNormal` of a unit speed curve, the
  osculating circle, the Frenet frame, the torsion and the first Frenet equation.
* The unit circle `curCircle` and the length of its arcs.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`. A curve is a map `γ : ℝ → ℝ^n`, and only its values
on the interval of the parameter count.

Not stated here: the reparametrization by arc length (`thm:arc-length-parametrization`), the
curvature from any parameter (`prop:curvature-plane-formula`) and the planar curves of zero
torsion (`prop:cur-torsion-zero-planar`). The second and third Frenet equations are not stated
either. The algorithm `alg:arc-length` is not formalized.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open scoped InnerProductSpace ENNReal Matrix
open Set Filter Topology

variable {n : ℕ}

/-! ### Parametrized curves -/

/-- Parametrized curve: a parametrized curve in `ℝ^n` is a continuous map `γ : I → ℝ^n` on an
interval `I` of `ℝ`. Its coordinates are the functions `γ_1, ..., γ_n : I → ℝ` with
`γ(t) = (γ_1(t), ..., γ_n(t))`. The set `γ(I)` is the trace of the curve.

In Lean: an interval is a set `I` with `I.OrdConnected`, and the map is `γ : ℝ → ℝ^n`,
continuous on `I`. The coordinates are `fun t => γ t i`, and the trace is `γ '' I`. By
`curIsCurve_iff`, the curve is continuous on `I` if and only if each coordinate is. -/
@[book "def:parametrized-curve"]
def CurIsCurve (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  I.OrdConnected ∧ ContinuousOn γ I

/-- A curve is continuous if and only if each coordinate is continuous. -/
theorem curIsCurve_iff (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    CurIsCurve I γ ↔ I.OrdConnected ∧ ∀ i, ContinuousOn (fun t => γ t i) I := by
  rw [CurIsCurve]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h => ?_⟩
  · have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) => y i := by fun_prop
    exact hc.comp_continuousOn h
  · have h1 : ContinuousOn (fun t => WithLp.ofLp (γ t)) I := continuousOn_pi.2 h
    have hc : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
      fun_prop
    simpa [Function.comp_def] using hc.comp_continuousOn h1

/-- Velocity: the curve `γ` is differentiable at `t ∈ I` if each coordinate `γ_i` is
differentiable at `t`. Then the velocity of `γ` at `t` is the vector
`γ'(t) = lim_{h → 0} (γ(t + h) - γ(t)) / h = (γ_1'(t), ..., γ_n'(t))`, and its norm `‖γ'(t)‖` is
the speed.

In Lean: the velocity is `deriv γ t` of Mathlib. By `curVelocity_apply`, its coordinates are the
derivatives of the coordinates of `γ`. -/
@[book "def:cur-velocity"]
noncomputable def curVelocity (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  deriv γ t

/-- The coordinates of the velocity are the derivatives of the coordinates of the curve. -/
theorem curVelocity_apply {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (i : Fin n) :
    curVelocity γ t i = deriv (fun s => γ s i) t := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivAt t
    hγ.hasDerivAt
  exact h.deriv.symm

/-- Regular curve: a curve `γ : I → ℝ^n` of class `C^1` is regular if `γ'(t) ≠ 0` for each
`t ∈ I`.

In Lean: the velocity at `t ∈ I` is the derivative `derivWithin γ I t` within `I`. By
`curRegular_iff_of_isOpen`, on an open interval it is `curVelocity γ t`. -/
@[book "def:regular-curve"]
def CurRegular (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0

/-- On an open interval, the velocity within the interval is `curVelocity`. -/
theorem curRegular_iff_of_isOpen {I : Set ℝ} (hI : IsOpen I) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    CurRegular I γ ↔ ContDiffOn ℝ 1 γ I ∧ ∀ t ∈ I, curVelocity γ t ≠ 0 := by
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [derivWithin_of_isOpen hI ht, curVelocity]

/-- Regular curve: the unit tangent vector of a regular curve at `t` is
`T(t) = γ'(t) / ‖γ'(t)‖`.

In Lean: the vector is `‖γ'(t)‖⁻¹ • γ'(t)` with the velocity `curVelocity γ t`. By
`norm_curUnitTangent`, it has norm `1` when `γ'(t) ≠ 0`. -/
@[book "def:regular-curve"]
noncomputable def curUnitTangent (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ‖curVelocity γ t‖⁻¹ • curVelocity γ t

/-- The unit tangent is a unit vector. -/
theorem norm_curUnitTangent {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (h : curVelocity γ t ≠ 0) : ‖curUnitTangent γ t‖ = 1 :=
  norm_smul_inv_norm h

/-! ### Arc length -/

/-- Arc length: the arc length of a curve `γ : [a, b] → ℝ^n` is `L(γ) = sup_P ℓ(γ, P)`, the
supremum over all partitions `P` of `[a, b]`, where `ℓ(γ, P) = ∑ ‖γ(t_i) - γ(t_{i-1})‖` is the
length of the inscribed polygon.

In Lean: a partition is a monotone sequence `u` of points of `[a, b]` with its first `m + 1`
terms, and the length is a value in `ℝ≥0∞`. Repeated points add nothing, so the supremum is the
one of the book. By `curArcLength_eq_eVariationOn`, it is the variation
`eVariationOn γ (Set.Icc a b)` of Mathlib. -/
@[book "def:arc-length"]
noncomputable def curArcLength (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b},
    ∑ i ∈ Finset.range p.1, ENNReal.ofReal ‖γ (p.2.1 (i + 1)) - γ (p.2.1 i)‖

/-- The arc length is the variation of Mathlib on `[a, b]`. -/
theorem curArcLength_eq_eVariationOn (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    curArcLength γ a b = eVariationOn γ (Icc a b) := by
  simp only [curArcLength, eVariationOn, edist_dist, dist_eq_norm]

/-- Arc length: the curve is rectifiable if `L(γ)` is finite.

In Lean: by `curRectifiable_iff`, this is `BoundedVariationOn γ (Set.Icc a b)` of Mathlib. -/
@[book "def:arc-length"]
def CurRectifiable (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : Prop :=
  curArcLength γ a b ≠ ∞

/-- A curve is rectifiable if and only if it has bounded variation on `[a, b]`. -/
theorem curRectifiable_iff (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    CurRectifiable γ a b ↔ BoundedVariationOn γ (Icc a b) := by
  rw [CurRectifiable, curArcLength_eq_eVariationOn, BoundedVariationOn]

/-- Arc length adds up: let `γ : [a, b] → ℝ^n` be a curve and let `a < c < b`. Then the length of
`γ` on `[a, b]` is the sum of its lengths on `[a, c]` and on `[c, b]`.

In Lean: it holds for `a ≤ c ≤ b`, and the curve need not be continuous. -/
@[book "prop:cur-length-additive"]
theorem cur_length_additive (γ : ℝ → EuclideanSpace ℝ (Fin n)) {a b c : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) : curArcLength γ a b = curArcLength γ a c + curArcLength γ c b := by
  simp only [curArcLength_eq_eVariationOn]
  have h := eVariationOn.Icc_add_Icc γ (s := univ) hac hcb (mem_univ c)
  simpa only [univ_inter] using h.symm

/-- The norm of an integral: for a continuous `f : [a, b] → ℝ^n`,
`‖∫_a^b f(t) dt‖ ≤ ∫_a^b ‖f(t)‖ dt`.

In Lean: `f` need not be continuous. -/
@[book "lem:cur-integral-norm"]
theorem cur_integral_norm (f : ℝ → EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, ‖f t‖ :=
  intervalIntegral.norm_integral_le_integral_norm hab

/-! ### Arc length as an integral -/

/-- An upper bound for the arc length: if `G` is monotone on `[x, y]` and
`‖γ(t) - γ(s)‖ ≤ G(t) - G(s)` for `x ≤ s ≤ t ≤ y`, then the length of `γ` on `[x, y]` is at most
`G(y) - G(x)`. -/
theorem curArcLength_le_of_norm_sub_le {γ : ℝ → EuclideanSpace ℝ (Fin n)} {G : ℝ → ℝ}
    {x y : ℝ} (hG : MonotoneOn G (Icc x y))
    (h : ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, s ≤ t → ‖γ t - γ s‖ ≤ G t - G s) :
    curArcLength γ x y ≤ ENNReal.ofReal (G y - G x) := by
  refine iSup_le fun p => ?_
  obtain ⟨m, u, hu, hmem⟩ := p
  have hxy : x ≤ y := (hmem 0).1.trans (hmem 0).2
  have h1 : G (u m) ≤ G y := hG (hmem m) (right_mem_Icc.2 hxy) (hmem m).2
  have h2 : G x ≤ G (u 0) := hG (left_mem_Icc.2 hxy) (hmem 0) (hmem 0).1
  calc ∑ i ∈ Finset.range m, ENNReal.ofReal ‖γ (u (i + 1)) - γ (u i)‖
      ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (G (u (i + 1)) - G (u i)) :=
        Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal
          (h _ (hmem i) _ (hmem (i + 1)) (hu (Nat.le_succ i)))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range m, (G (u (i + 1)) - G (u i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ =>
          sub_nonneg.2 (hG (hmem i) (hmem (i + 1)) (hu (Nat.le_succ i)))).symm
    _ ≤ ENNReal.ofReal (G y - G x) := by
        rw [Finset.sum_range_sub (fun i => G (u i))]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The chord is at most the arc: `‖γ(y) - γ(x)‖ ≤ L(γ)` on `[x, y]`. -/
theorem norm_sub_le_curArcLength (γ : ℝ → EuclideanSpace ℝ (Fin n)) {x y : ℝ} (hxy : x ≤ y) :
    ENNReal.ofReal ‖γ y - γ x‖ ≤ curArcLength γ x y := by
  rw [curArcLength_eq_eVariationOn, ← dist_eq_norm, ← edist_dist]
  exact eVariationOn.edist_le γ (right_mem_Icc.2 hxy) (left_mem_Icc.2 hxy)

/-- Arc length as an integral: a curve `γ : [a, b] → ℝ^n` of class `C^1` is rectifiable, and its
length is the integral of its speed, `L(γ) = ∫_a^b ‖γ'(t)‖ dt`.

In Lean: the curve has the derivative `γ'(t)` within `[a, b]` at each `t ∈ [a, b]`, and `γ'` is
continuous on `[a, b]`. The proof shows that `t ↦ L(γ|[a, t])` has the right derivative
`‖γ'(t)‖`. -/
@[book "thm:arc-length-integral"]
theorem arc_length_integral {γ γ' : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hγ' : ContinuousOn γ' (Icc a b)) :
    CurRectifiable γ a b ∧ curArcLength γ a b = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  set G : ℝ → ℝ := fun t => ∫ s in a..t, ‖γ' s‖ with hGdef
  have hn : ContinuousOn (fun t => ‖γ' t‖) (Icc a b) := hγ'.norm
  have hint : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      IntervalIntegrable (fun t => ‖γ' t‖) MeasureTheory.volume s t :=
    fun s hs t ht => (hn.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hGsub : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, G t - G s = ∫ u in s..t, ‖γ' u‖ :=
    fun s hs t ht =>
      intervalIntegral.integral_interval_sub_left (hint a ha t ht) (hint a ha s hs)
  have hGmono : MonotoneOn G (Icc a b) := fun s hs t ht hst => by
    have h1 := hGsub s hs t ht
    have h0 : 0 ≤ ∫ u in s..t, ‖γ' u‖ :=
      intervalIntegral.integral_nonneg hst fun u _ => norm_nonneg _
    linarith
  have hγc : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousWithinAt
  have hchord : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖γ t - γ s‖ ≤ G t - G s := by
    intro s hs t ht hst
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hftc : ∫ u in s..t, γ' u = γ t - γ s :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst (hγc.mono hsub)
        (fun u hu => ((hγ u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
          (Icc_mem_nhds (hs.1.trans_lt hu.1) (hu.2.trans_le ht.2))).hasDerivWithinAt)
        (hγ'.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
    rw [hGsub s hs t ht, ← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  have hloc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      curArcLength γ s t ≤ ENNReal.ofReal (G t - G s) := fun s hs t ht _ =>
    curArcLength_le_of_norm_sub_le (hGmono.mono (Icc_subset_Icc hs.1 ht.2))
      fun u hu v hv huv =>
        hchord u (Icc_subset_Icc hs.1 ht.2 hu) v (Icc_subset_Icc hs.1 ht.2 hv) huv
  have hfin : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → curArcLength γ s t ≠ ∞ :=
    fun s hs t ht hst => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hloc s hs t ht hst)
  set V : ℝ → ℝ := fun t => (curArcLength γ a t).toReal with hVdef
  have hV : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖γ t - γ s‖ ≤ V t - V s ∧ V t - V s ≤ G t - G s := by
    intro s hs t ht hst
    have hd : V t - V s = (curArcLength γ s t).toReal := by
      change (curArcLength γ a t).toReal - (curArcLength γ a s).toReal = _
      rw [cur_length_additive γ hs.1 hst,
        ENNReal.toReal_add (hfin a ha s hs hs.1) (hfin s hs t ht hst)]
      ring
    rw [hd]
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal (hfin s hs t ht hst)).1
        (norm_sub_le_curArcLength γ hst),
      ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (hGmono hs ht hst)) (hloc s hs t ht hst)⟩
  have hVG : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (V t) (V s) ≤ dist (G t) (G s) := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · obtain ⟨h1, h2⟩ := hV s hs t ht hst
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg ((norm_nonneg _).trans h1),
        abs_of_nonneg ((norm_nonneg _).trans (h1.trans h2))]
      exact h2
    · obtain ⟨h1, h2⟩ := hV t ht s hs hts
      rw [dist_comm, dist_comm (G t), Real.dist_eq, Real.dist_eq,
        abs_of_nonneg ((norm_nonneg _).trans h1),
        abs_of_nonneg ((norm_nonneg _).trans (h1.trans h2))]
      exact h2
  have hGc : ContinuousOn G (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hint a ha b hb)
      (left_mem_uIcc (a := a) (b := b))
    rw [uIcc_of_le hab] at h
    exact h
  have hVc : ContinuousOn V (Icc a b) := fun x hx => by
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hGc x hx) ε hε
    exact ⟨δ, hδ, fun {y} hy hd => (hVG x hx y hy).trans_lt (h hy hd)⟩
  have hVd : ∀ x ∈ Ioo a b, HasDerivWithinAt V ‖γ' x‖ (Ioi x) x := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hnx : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hγx : HasDerivAt γ (γ' x) x := (hγ x hxI).hasDerivAt hnx
    have hGx : HasDerivAt G ‖γ' x‖ x :=
      intervalIntegral.integral_hasDerivAt_right (hint a ha x hxI)
        ((hn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hn.continuousAt hnx)
    have hlow : Tendsto (fun y => ‖slope γ x y‖) (𝓝[>] x) (𝓝 ‖γ' x‖) :=
      (hasDerivAt_iff_tendsto_slope.1 hγx).norm.mono_left (nhdsGT_le_nhdsNE x)
    have hup : Tendsto (slope G x) (𝓝[>] x) (𝓝 ‖γ' x‖) :=
      (hasDerivAt_iff_tendsto_slope.1 hGx).mono_left (nhdsGT_le_nhdsNE x)
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_ <;>
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    · have hyx : 0 < y - x := sub_pos.2 hy.1
      obtain ⟨h1, -⟩ := hV x hxI y (Ioo_subset_Icc_self ⟨hx.1.trans hy.1, hy.2⟩) hy.1.le
      rw [slope_def_module, slope_def_field, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hyx, inv_mul_eq_div]
      exact (div_le_div_iff_of_pos_right hyx).2 h1
    · have hyx : 0 < y - x := sub_pos.2 hy.1
      obtain ⟨-, h2⟩ := hV x hxI y (Ioo_subset_Icc_self ⟨hx.1.trans hy.1, hy.2⟩) hy.1.le
      rw [slope_def_field, slope_def_field]
      exact (div_le_div_iff_of_pos_right hyx).2 h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hVc hVd
    (hint a ha b hb)
  have hVa : V a = 0 := by
    change (curArcLength γ a a).toReal = 0
    rw [curArcLength_eq_eVariationOn, Icc_self,
      eVariationOn.subsingleton _ subsingleton_singleton, ENNReal.toReal_zero]
  refine ⟨hfin a ha b hb hab, ?_⟩
  rw [hftc, hVa, sub_zero]
  exact (ENNReal.ofReal_toReal (hfin a ha b hb hab)).symm

/-! ### Reparametrization and unit speed -/

/-- Reparametrization: let `γ : I → ℝ^n` be a curve of class `C^1` and let `φ : J → I` be a
bijection between intervals, of class `C^1`, with `φ'(u) ≠ 0` for each `u ∈ J`. The curve
`δ = γ ∘ φ : J → ℝ^n` is a reparametrization of `γ`.

In Lean: the derivative of `φ` at `u ∈ J` is `derivWithin φ J u`. By `CurReparam.image_eq`, the
two curves have the same trace. -/
@[book "def:reparametrization"]
def CurReparam (I J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ) : Prop :=
  I.OrdConnected ∧ J.OrdConnected ∧ ContDiffOn ℝ 1 γ I ∧ BijOn φ J I ∧ ContDiffOn ℝ 1 φ J ∧
    ∀ u ∈ J, derivWithin φ J u ≠ 0

/-- A reparametrization has the same trace as the curve. -/
theorem CurReparam.image_eq {I J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    (h : CurReparam I J γ φ) : (γ ∘ φ) '' J = γ '' I := by
  rw [image_comp, h.2.2.2.1.image_eq]

/-- Length does not depend on the parameter: a reparametrization `δ = γ ∘ φ` of a curve `γ` of
class `C^1` on a closed interval has the same length as `γ`.

In Lean: the change of parameter `φ` is monotone or antitone on `[c, d]` and maps it onto
`[a, b]`. No derivative is needed. -/
@[book "prop:cur-length-invariant"]
theorem cur_length_invariant (γ : ℝ → EuclideanSpace ℝ (Fin n)) {φ : ℝ → ℝ} {a b c d : ℝ}
    (hφ : MonotoneOn φ (Icc c d) ∨ AntitoneOn φ (Icc c d)) (himage : φ '' Icc c d = Icc a b) :
    curArcLength (γ ∘ φ) c d = curArcLength γ a b := by
  rw [curArcLength_eq_eVariationOn, curArcLength_eq_eVariationOn, ← himage]
  rcases hφ with hφ | hφ
  · exact eVariationOn.comp_eq_of_monotoneOn γ φ hφ
  · exact eVariationOn.comp_eq_of_antitoneOn γ φ hφ

/-- Unit speed: a curve `β` of class `C^1` has unit speed, or is parametrized by arc length, if
`‖β'(s)‖ = 1` for each `s`.

In Lean: the curve is defined on an interval `I`, and its velocity at `s ∈ I` is
`derivWithin β I s`. By `CurUnitSpeed.curRegular`, a unit speed curve is regular. -/
@[book "def:unit-speed"]
def CurUnitSpeed (I : Set ℝ) (β : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 β I ∧ ∀ s ∈ I, ‖derivWithin β I s‖ = 1

/-- A unit speed curve is regular. -/
theorem CurUnitSpeed.curRegular {I : Set ℝ} {β : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : CurUnitSpeed I β) : CurRegular I β :=
  ⟨h.1, fun s hs h0 => by simpa [h0] using h.2 s hs⟩

/-! ### Curvature, the Frenet frame and the torsion -/

/-- Curvature: the curvature of a unit speed curve `β` of class `C^2` is
`κ(s) = ‖β''(s)‖ = ‖T'(s)‖`.

In Lean: the curvature of a unit speed curve `β : ℝ → ℝ^n`, with the derivatives `deriv` of Mathlib.
By `curCurvature_eq_norm_deriv_unitTangent`, it is `‖T'(s)‖`.

Partial: The curvature of a regular curve, by its reparametrization by arc length, is left out. -/
@[book "def:curvature"]
noncomputable def curCurvature (β : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  ‖deriv (deriv β) s‖

/-- For a unit speed curve, the curvature is the norm of the derivative of the unit tangent. -/
theorem curCurvature_eq_norm_deriv_unitTangent {β : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ : ∀ s, ‖deriv β s‖ = 1) (s : ℝ) :
    curCurvature β s = ‖deriv (curUnitTangent β) s‖ := by
  have hT : curUnitTangent β = deriv β := funext fun t => by
    simp [curUnitTangent, curVelocity, hβ t]
  rw [curCurvature, hT]

/-- The principal normal `N = T' / κ` of a unit speed curve. -/
noncomputable def curNormal (β : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (curCurvature β s)⁻¹ • deriv (deriv β) s

/-- The principal normal is a unit vector where the curvature is positive. -/
theorem norm_curNormal {β : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ} (hκ : 0 < curCurvature β s) :
    ‖curNormal β s‖ = 1 := by
  rw [curNormal, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hκ]
  exact inv_mul_cancel₀ hκ.ne'

/-- Osculating circle: let `γ` be a regular curve of class `C^2` in the plane with curvature
`κ(t) > 0`, and let `N(t) = T'/κ`. The osculating circle of `γ` at `t` is the circle with the
radius `ρ = 1/κ(t)` and the centre `γ(t) + ρ N(t)`.

In Lean: for a unit speed curve `β : ℝ → ℝ^n`, with the curvature `curCurvature` and the normal
`curNormal`. The circle is the sphere `Metric.sphere (β s + ρ • N s) ρ`. By
`mem_curOsculatingCircle`, it passes through `β s`.

Partial: A curve that does not have unit speed is left out. -/
@[book "def:osculating-circle"]
noncomputable def curOsculatingCircle (β : ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere (β s + (curCurvature β s)⁻¹ • curNormal β s) (curCurvature β s)⁻¹

/-- The osculating circle passes through the point of the curve. -/
theorem mem_curOsculatingCircle {β : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hκ : 0 < curCurvature β s) : β s ∈ curOsculatingCircle β s := by
  have h : β s - (β s + (curCurvature β s)⁻¹ • curNormal β s) =
      -((curCurvature β s)⁻¹ • curNormal β s) := by abel
  rw [curOsculatingCircle, Metric.mem_sphere, dist_eq_norm, h, norm_neg, norm_smul,
    norm_curNormal hκ, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos hκ]

/-- The binormal `B = T × N` of a unit speed curve in `ℝ^3`. -/
noncomputable def curBinormal (β : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp (deriv β s) ⨯₃ WithLp.ofLp (curNormal β s))

/-- Frenet frame: the Frenet frame of `β` at `s` is the triple of vectors `T = β'`,
`N = T' / κ` and `B = T × N`, all taken at `s`.

In Lean: the curve is `β : ℝ → ℝ^3`, and `B` is the cross product `⨯₃` of Mathlib on
`Fin 3 → ℝ`. By `curFrenetFrame_dotProduct`, `B` is orthogonal to `T`. -/
@[book "def:frenet-frame"]
noncomputable def curFrenetFrame (β : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (deriv β s, curNormal β s, curBinormal β s)

/-- The binormal is orthogonal to the tangent. -/
theorem curFrenetFrame_dotProduct (β : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    WithLp.ofLp (curFrenetFrame β s).1 ⬝ᵥ WithLp.ofLp (curFrenetFrame β s).2.2 = 0 :=
  dot_self_cross _ _

/-- Torsion: the torsion of `β` at `s` is the number `τ(s)` with `B'(s) = -τ(s) N(s)`.

In Lean: the number is `-⟪B'(s), N(s)⟫`. By `curTorsion_spec`, if `B'(s)` is a multiple of the
unit vector `N(s)`, then `B'(s) = -τ(s) N(s)`. -/
@[book "def:torsion"]
noncomputable def curTorsion (β : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  -⟪deriv (curBinormal β) s, curNormal β s⟫_ℝ

/-- If `B'(s)` is a multiple of the unit vector `N(s)`, then `B'(s) = -τ(s) N(s)`. -/
theorem curTorsion_spec {β : ℝ → EuclideanSpace ℝ (Fin 3)} {s c : ℝ}
    (hN : ‖curNormal β s‖ = 1) (hB : deriv (curBinormal β) s = c • curNormal β s) :
    deriv (curBinormal β) s = -curTorsion β s • curNormal β s := by
  rw [curTorsion, hB, real_inner_smul_left, real_inner_self_eq_norm_sq, hN]
  simp

/-- Frenet equations: let `β` be a unit speed curve in `ℝ^3` of class `C^3` with `κ > 0`. Then
`T' = κ N`, `N' = -κ T + τ B` and `B' = -τ N`.

In Lean: the first equation, which holds wherever `κ > 0`.

Partial: The equations `N' = -κ T + τ B` and `B' = -τ N` are left out. -/
theorem frenet_equations {β : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hκ : 0 < curCurvature β s) :
    deriv (deriv β) s = curCurvature β s • curNormal β s := by
  rw [curNormal, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]

/-! ### The unit circle -/

/-- The unit circle `c(t) = (cos t, sin t)` in the plane. -/
noncomputable def curCircle (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- The velocity of the unit circle is `c'(t) = (-sin t, cos t)`. -/
theorem hasDerivAt_curCircle (t : ℝ) :
    HasDerivAt curCircle (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t := by
  have hg : HasDerivAt (fun s => ![Real.cos s, Real.sin s]) ![-Real.sin t, Real.cos t] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![Real.cos t, Real.sin t]).comp_hasDerivAt t hg

/-- Arc length on the unit circle: for `0 ≤ θ ≤ 2π`, the arc of the unit circle
`c(t) = (cos t, sin t)`, `0 ≤ t ≤ θ`, from `(1, 0)` to `(cos θ, sin θ)` has length `θ`. In
particular, the unit circle has circumference `2π`.

In Lean: the circle is `curCircle`, and the length is `θ` for each `θ ≥ 0`. -/
@[book "prop:circle-arc-length"]
theorem circle_arc_length {θ : ℝ} (hθ : 0 ≤ θ) :
    curArcLength curCircle 0 θ = ENNReal.ofReal θ ∧
      curArcLength curCircle 0 (2 * Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
  have hspeed : ∀ t : ℝ,
      ‖(WithLp.toLp 2 ![-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    intro t
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sin_sq_add_cos_sq]
  have hc : Continuous fun t : ℝ =>
      (WithLp.toLp 2 ![-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2)) := by
    have h1 : Continuous fun t : ℝ => ![-Real.sin t, Real.cos t] :=
      continuous_pi fun i => by
        fin_cases i
        · simpa using Real.continuous_sin.neg
        · simpa using Real.continuous_cos
    have h2 : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by
      fun_prop
    exact h2.comp h1
  have hlen : ∀ x : ℝ, 0 ≤ x → curArcLength curCircle 0 x = ENNReal.ofReal x := by
    intro x hx
    rw [(arc_length_integral hx (fun t _ => (hasDerivAt_curCircle t).hasDerivWithinAt)
      hc.continuousOn).2]
    simp [hspeed]
  exact ⟨hlen θ hθ, hlen _ (by positivity)⟩

end Math3.N2
