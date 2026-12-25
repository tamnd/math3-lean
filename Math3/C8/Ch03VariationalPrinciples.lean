/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Math3.Core
import Math3.C8.Ch02LagrangianMechanics

/-!
# C8 Chapter 3: Variational principles

The statements of Chapter 3 of C8 Classical Mechanics. The chapter finds the first variation of a
functional `S(q) = ∫ L(q, q', t) dt` and the Euler-Lagrange equation. It proves the rule of
multipliers, studies when a motion of the oscillator makes the action least, and proves the law of
refraction.

In Lean a curve of class `C¹` on `[a, b]` is a function `q` with its derivative `v`, as in the
structure `IsC1`. At the ends of `[a, b]` the derivatives are one-sided. The derivatives `L_q` and
`L_v` are linear forms on the space `E` of the coordinates.

Not stated here:

* `prop:varp-brachistochrone`: the proof that the cycloid is the fastest curve needs a change of
  variables for curves that are not smooth at the start.
* `thm:varp-hamilton-principle`: it joins variations in several charts of `Q` along one curve.
* `prop:varp-semicircle`: it needs the arc length of a regular curve as a new parameter.
* `prop:varp-free-motion`, `thm:varp-jacobi-metric`: they use geodesics of a Riemannian metric,
  which Mathlib does not have.
* `thm:varp-maupertuis`, `cor:varp-maupertuis-jacobi`: they vary the time interval together with
  the curve on a manifold.
-/

namespace Math3.C8

open MeasureTheory Function Set Filter Topology
open scoped ContDiff Interval Manifold

/-! ### Integrals with a parameter -/

section Param

variable {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

theorem hasFDerivAt_param {F : H → ℝ → G} {F' : H → ℝ → H →L[ℝ] G} {a b : ℝ} (hab : a ≤ b)
    {u : Set H} {x₀ : H} (hu : u ∈ 𝓝 x₀) (hF : ContinuousOn (uncurry F) (u ×ˢ Icc a b))
    (hd : ∀ x ∈ u, ∀ t ∈ Icc a b, HasFDerivAt (fun y => F y t) (F' x t) x)
    (hF' : ContinuousOn (uncurry F') (u ×ˢ Icc a b)) :
    HasFDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have h1 := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
    (f := F) (a := a) (b := b) hu (by rwa [uIcc_of_le hab])
    (fun t ht x hx => (hd x hx t (by rwa [uIcc_of_le hab] at ht)).differentiableAt
      |>.differentiableWithinAt)
    (by
      rw [uIcc_of_le hab]
      exact hF'.congr fun z hz => (hd z.1 hz.1 z.2 hz.2).fderiv)
  refine h1.congr_fderiv (intervalIntegral.integral_congr fun t ht => ?_)
  exact (hd x₀ (mem_of_mem_nhds hu) t (by rwa [uIcc_of_le hab] at ht)).fderiv

theorem continuousOn_param {F : H → ℝ → G} {a b : ℝ} (hab : a ≤ b) {u : Set H} (hu : IsOpen u)
    (hF : ContinuousOn (uncurry F) (u ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..b, F x t) u := by
  have h1 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) (uncurry F) (u ×ˢ [[a, b]]) := by
    rw [uIcc_of_le hab]
    exact contDiffOn_zero.mpr hF
  exact (ContDiffOn.parametric_intervalIntegral (μ := volume) hu h1).continuousOn

theorem hasDerivAt_param {F F' : ℝ → ℝ → G} {a b : ℝ} (hab : a ≤ b) {u : Set ℝ} {s₀ : ℝ}
    (hu : u ∈ 𝓝 s₀) (hF : ContinuousOn (uncurry F) (u ×ˢ Icc a b))
    (hd : ∀ s ∈ u, ∀ t ∈ Icc a b, HasDerivAt (fun y => F y t) (F' s t) s)
    (hF' : ContinuousOn (uncurry F') (u ×ˢ Icc a b)) :
    HasDerivAt (fun s => ∫ t in a..b, F s t) (∫ t in a..b, F' s₀ t) s₀ := by
  have hc : ContinuousOn (uncurry fun s t =>
      ContinuousLinearMap.smulRightL ℝ ℝ G (1 : ℝ →L[ℝ] ℝ) (F' s t)) (u ×ˢ Icc a b) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ G (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hF'
  have h1 := hasFDerivAt_param (F := F) hab hu hF (fun s hs t ht =>
    (hd s hs t ht).hasFDerivAt.congr_fderiv (g' := ContinuousLinearMap.smulRightL ℝ ℝ G
      (1 : ℝ →L[ℝ] ℝ) (F' s t)) (by ext; simp)) hc
  have h2 := h1.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply] at h2
  · refine h2.congr_deriv (intervalIntegral.integral_congr fun t _ => ?_)
    simp
  · refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact hc.comp (f := fun t : ℝ => (s₀, t)) (by fun_prop)
      fun t ht => ⟨mem_of_mem_nhds hu, ht⟩

omit [NormedSpace ℝ H] in
/-- If a family of curves over the compact interval `[a, b]` is continuous and its member at `x₀`
runs in the open set `W`, then so do the members close to `x₀`. -/
theorem eventually_forall_mem {Y : Type*} [TopologicalSpace Y] {Z : H × ℝ → Y} {a b : ℝ}
    {u : Set H} {x₀ : H} (hu : u ∈ 𝓝 x₀) (hZ : ContinuousOn Z (u ×ˢ Icc a b)) {W : Set Y}
    (hW : IsOpen W) (h₀ : ∀ t ∈ Icc a b, Z (x₀, t) ∈ W) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a b, Z (x, t) ∈ W := by
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc a b, t ∈ Icc a b → Z (x, t) ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 := (hZ (x₀, t) ⟨mem_of_mem_nhds hu, ht⟩).preimage_mem_nhdsWithin
      (hW.mem_nhds (h₀ t ht))
    have h3 := mem_nhdsWithin_iff_eventually.mp h2
    have h4 : ∀ᶠ z : H × ℝ in 𝓝 (x₀, t), z.1 ∈ u := continuousAt_fst.eventually hu
    filter_upwards [h3, h4] with z h5 h6 h7
    exact h5 ⟨h6, h7⟩
  exact h1.mono fun x hx t ht => hx t ht ht

end Param

/-! ### Functionals and variations -/

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `q` is of class `C¹` on `[a, b]` and has the derivative `v`. -/
structure IsC1 (a b : ℝ) (q v : ℝ → E) : Prop where
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt q (v t) (Icc a b) t
  cont : ContinuousOn v (Icc a b)

theorem IsC1.continuousOn {a b : ℝ} {q v : ℝ → E} (h : IsC1 a b q v) : ContinuousOn q (Icc a b) :=
  fun t ht => (h.deriv t ht).continuousWithinAt

theorem IsC1.hasDerivAt {a b : ℝ} {q v : ℝ → E} (h : IsC1 a b q v) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt q (v t) t :=
  (h.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem IsC1.mono {a b c d : ℝ} {q v : ℝ → E} (h : IsC1 a b q v) (hs : Icc c d ⊆ Icc a b) :
    IsC1 c d q v :=
  ⟨fun t ht => (h.deriv t (hs ht)).mono hs, h.cont.mono hs⟩

theorem IsC1.add {a b : ℝ} {q v q' v' : ℝ → E} (h : IsC1 a b q v) (h' : IsC1 a b q' v') :
    IsC1 a b (fun t => q t + q' t) fun t => v t + v' t :=
  ⟨fun t ht => (h.deriv t ht).add (h'.deriv t ht), h.cont.add h'.cont⟩

theorem IsC1.sub {a b : ℝ} {q v q' v' : ℝ → E} (h : IsC1 a b q v) (h' : IsC1 a b q' v') :
    IsC1 a b (fun t => q t - q' t) fun t => v t - v' t :=
  ⟨fun t ht => (h.deriv t ht).sub (h'.deriv t ht), h.cont.sub h'.cont⟩

theorem IsC1.const_smul {a b : ℝ} {q v : ℝ → E} (h : IsC1 a b q v) (c : ℝ) :
    IsC1 a b (fun t => c • q t) fun t => c • v t :=
  ⟨fun t ht => (h.deriv t ht).const_smul c, h.cont.const_smul c⟩

theorem IsC1.unique {a b : ℝ} (hab : a < b) {q q' v v' : ℝ → E} (h : IsC1 a b q v)
    (h' : IsC1 a b q' v') (he : EqOn q q' (Icc a b)) : EqOn v v' (Icc a b) := fun t ht =>
  (uniqueDiffOn_Icc hab t ht).eq_deriv _ (h.deriv t ht)
    ((h'.deriv t ht).congr he (he ht))

theorem isC1_of_contDiff {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (a b : ℝ) : IsC1 a b g (deriv g) :=
  ⟨fun _ _ => (hg.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt,
    (hg.continuous_deriv (by simp)).continuousOn⟩

/-- The Lagrangian `L(q, v, t)` is continuous on `W` and has the continuous partial derivatives
`Lq` and `Lv`. -/
structure HasPartials (L : E × E × ℝ → ℝ) (Lq Lv : E × E × ℝ → E →L[ℝ] ℝ)
    (W : Set (E × E × ℝ)) : Prop where
  cont : ContinuousOn L W
  deriv : ∀ z ∈ W, HasFDerivAt (fun p : E × E => L (p.1, p.2, z.2.2)) ((Lq z).coprod (Lv z))
    (z.1, z.2.1)
  cont_q : ContinuousOn Lq W
  cont_v : ContinuousOn Lv W

/-- **Definition (functional of a Lagrangian).** For a `C¹` curve `q` with
`(q(t), q'(t), t) ∈ W` for all `t`, let `S(q) = ∫ L(q(t), q'(t), t) dt` over `[a, b]`. In Lean the
derivative `v` of `q` is a second argument. -/
@[book "def:varp-functional"]
noncomputable def functional (L : E × E × ℝ → ℝ) (a b : ℝ) (q v : ℝ → E) : ℝ :=
  ∫ t in a..b, L (q t, v t, t)

/-- The admissible curves of the functional are the `C¹` curves with `(q(t), q'(t), t) ∈ W`. -/
@[book "def:varp-functional"]
def Admissible (W : Set (E × E × ℝ)) (a b : ℝ) (q v : ℝ → E) : Prop :=
  IsC1 a b q v ∧ ∀ t ∈ Icc a b, (q t, v t, t) ∈ W

/-- **Definition (variation).** A variation of `q` is a family of curves `Q(s, ·)` for `|s| < ε`
with `Q(0, ·) = q` that has continuous partial derivatives `∂ₛQ`, `∂ₜQ` and `∂ₛ∂ₜQ`. Its variation
field is `h(t) = ∂ₛQ(0, t)`. The continuity of `Q` itself follows from this, and it is a field of
the structure in Lean. -/
@[book "def:varp-variation"]
structure Variation (a b : ℝ) (q : ℝ → E) where
  /-- The bound for the parameter `s`. -/
  ε : ℝ
  pos : 0 < ε
  /-- The family of curves. -/
  Q : ℝ → ℝ → E
  /-- The partial derivative `∂ₛQ`. -/
  Qs : ℝ → ℝ → E
  /-- The partial derivative `∂ₜQ`. -/
  Qt : ℝ → ℝ → E
  /-- The partial derivative `∂ₛ∂ₜQ`. -/
  Qst : ℝ → ℝ → E
  zero : ∀ t ∈ Icc a b, Q 0 t = q t
  deriv_s : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Icc a b, HasDerivAt (fun r => Q r t) (Qs s t) s
  deriv_t : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Icc a b, HasDerivWithinAt (Q s) (Qt s t) (Icc a b) t
  deriv_st : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Icc a b, HasDerivAt (fun r => Qt r t) (Qst s t) s
  cont : ContinuousOn (uncurry Q) (Ioo (-ε) ε ×ˢ Icc a b)
  cont_s : ContinuousOn (uncurry Qs) (Ioo (-ε) ε ×ˢ Icc a b)
  cont_t : ContinuousOn (uncurry Qt) (Ioo (-ε) ε ×ˢ Icc a b)
  cont_st : ContinuousOn (uncurry Qst) (Ioo (-ε) ε ×ˢ Icc a b)

/-- The variation has fixed ends if `Q(s, a) = q(a)` and `Q(s, b) = q(b)` for all `s`. -/
@[book "def:varp-variation"]
def Variation.FixedEnds {a b : ℝ} {q : ℝ → E} (X : Variation a b q) : Prop :=
  ∀ s ∈ Ioo (-X.ε) X.ε, X.Q s a = q a ∧ X.Q s b = q b

variable {a b : ℝ} {q v h h' : ℝ → E}

theorem Variation.zero_mem (X : Variation a b q) : (0 : ℝ) ∈ Ioo (-X.ε) X.ε :=
  ⟨neg_lt_zero.mpr X.pos, X.pos⟩

theorem Variation.slice (X : Variation a b q) {F : ℝ → ℝ → E}
    (hF : ContinuousOn (uncurry F) (Ioo (-X.ε) X.ε ×ˢ Icc a b)) {s : ℝ}
    (hs : s ∈ Ioo (-X.ε) X.ε) : ContinuousOn (F s) (Icc a b) :=
  hF.comp (f := fun t : ℝ => (s, t)) (by fun_prop) fun _ ht => ⟨hs, ht⟩

theorem Variation.isC1 (X : Variation a b q) {s : ℝ} (hs : s ∈ Ioo (-X.ε) X.ε) :
    IsC1 a b (X.Q s) (X.Qt s) :=
  ⟨X.deriv_t s hs, X.slice X.cont_t hs⟩

theorem Variation.velocity (X : Variation a b q) (hab : a < b) (hq : IsC1 a b q v) :
    EqOn (X.Qt 0) v (Icc a b) :=
  (X.isC1 X.zero_mem).unique hab hq X.zero

/-- The variation field of a variation with fixed ends is `0` at the ends. -/
theorem Variation.FixedEnds.field_eq_zero {X : Variation a b q} (hX : X.FixedEnds) (hab : a ≤ b) :
    X.Qs 0 a = 0 ∧ X.Qs 0 b = 0 := by
  have h1 : Ioo (-X.ε) X.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds X.zero_mem.1 X.zero_mem.2
  have h2 : ∀ t c, t ∈ Icc a b → (∀ s ∈ Ioo (-X.ε) X.ε, X.Q s t = c) → X.Qs 0 t = 0 :=
    fun t c ht hc => (X.deriv_s 0 X.zero_mem t ht).unique
      ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq (by
        filter_upwards [h1] with s hs using hc s hs))
  exact ⟨h2 a _ ⟨le_rfl, hab⟩ fun s hs => (hX s hs).1, h2 b _ ⟨hab, le_rfl⟩ fun s hs => (hX s hs).2⟩

theorem integral_eq_sub_of_isC1 [CompleteSpace E] (hab : a ≤ b) (hq : IsC1 a b q v) :
    ∫ t in a..b, v t = q b - q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hq.continuousOn
    (fun _ ht => hq.hasDerivAt ht) (hq.cont.intervalIntegrable_of_Icc hab)

/-- The variation field is of class `C¹`, and its derivative is `∂ₛ∂ₜQ(0, ·)`. -/
theorem Variation.field_isC1 [CompleteSpace E] (X : Variation a b q) (hab : a < b) :
    IsC1 a b (X.Qs 0) (X.Qst 0) := by
  have hc := X.slice X.cont_st X.zero_mem
  have hg : Continuous fun t => X.Qst 0 (projIcc a b hab.le t) :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => Subtype.prop _
  have key : ∀ t ∈ Icc a b,
      X.Qs 0 t = X.Qs 0 a + ∫ r in a..t, X.Qst 0 (projIcc a b hab.le r) := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hn : Ioo (-X.ε) X.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds X.zero_mem.1 X.zero_mem.2
    have h1 : HasDerivAt (fun s => ∫ r in a..t, X.Qt s r) (∫ r in a..t, X.Qst 0 r) 0 :=
      hasDerivAt_param ht.1 hn (X.cont_t.mono (prod_mono_right hsub))
        (fun s hs r hr => X.deriv_st s hs r (hsub hr)) (X.cont_st.mono (prod_mono_right hsub))
    have h2 : HasDerivAt (fun s => ∫ r in a..t, X.Qt s r) (X.Qs 0 t - X.Qs 0 a) 0 := by
      refine ((X.deriv_s 0 X.zero_mem t ht).sub
        (X.deriv_s 0 X.zero_mem a ha)).congr_of_eventuallyEq ?_
      filter_upwards [hn] with s hs
      exact integral_eq_sub_of_isC1 ht.1 ((X.isC1 hs).mono hsub)
    have h3 := h2.unique h1
    have h4 : ∫ r in a..t, X.Qst 0 r = ∫ r in a..t, X.Qst 0 (projIcc a b hab.le r) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht.1] at hr
      rw [projIcc_of_mem hab.le (hsub hr)]
    rw [← h4, ← h3, add_sub_cancel]
  refine ⟨fun t ht => ?_, hc⟩
  have h1 := ((hg.integral_hasStrictDerivAt a t).hasDerivAt.const_add
    (X.Qs 0 a)).hasDerivWithinAt (s := Icc a b)
  rw [projIcc_of_mem hab.le ht] at h1
  exact h1.congr key (key t ht)

/-- The first variation `∫ (L_q · h + L_v · h') dt`. -/
noncomputable def firstVar (Lq Lv : E × E × ℝ → E →L[ℝ] ℝ) (a b : ℝ) (q v h h' : ℝ → E) : ℝ :=
  ∫ t in a..b, (Lq (q t, v t, t) (h t) + Lv (q t, v t, t) (h' t))

/-- Integration by parts for a curve of linear forms. -/
theorem integral_parts (hab : a ≤ b) {P P' : ℝ → E →L[ℝ] ℝ} (hP : IsC1 a b P P')
    (hh : IsC1 a b h h') :
    ∫ t in a..b, (P' t (h t) + P t (h' t)) = P b (h b) - P a (h a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => P t (h t)) hab
    (hP.continuousOn.clm_apply hh.continuousOn)
    (fun _ ht => (hP.hasDerivAt ht).clm_apply (hh.hasDerivAt ht))
    (((hP.cont.clm_apply hh.continuousOn).add
      (hP.continuousOn.clm_apply hh.cont)).intervalIntegrable_of_Icc hab)

variable {L : E × E × ℝ → ℝ} {Lq Lv : E × E × ℝ → E →L[ℝ] ℝ} {W : Set (E × E × ℝ)}

theorem Admissible.state_continuousOn (hq : Admissible W a b q v) :
    ContinuousOn (fun t => (q t, v t, t)) (Icc a b) :=
  hq.1.continuousOn.prodMk (hq.1.cont.prodMk continuousOn_id)

theorem Admissible.cont_q (hq : Admissible W a b q v) (hL : HasPartials L Lq Lv W) :
    ContinuousOn (fun t => Lq (q t, v t, t)) (Icc a b) :=
  hL.cont_q.comp hq.state_continuousOn hq.2

theorem Admissible.cont_v (hq : Admissible W a b q v) (hL : HasPartials L Lq Lv W) :
    ContinuousOn (fun t => Lv (q t, v t, t)) (Icc a b) :=
  hL.cont_v.comp hq.state_continuousOn hq.2

theorem firstVar_parts (hab : a ≤ b) (hL : HasPartials L Lq Lv W) (hq : Admissible W a b q v)
    {P' : ℝ → E →L[ℝ] ℝ} (hP : IsC1 a b (fun t => Lv (q t, v t, t)) P') (hh : IsC1 a b h h') :
    firstVar Lq Lv a b q v h h' = (∫ t in a..b, (Lq (q t, v t, t) - P' t) (h t))
      + (Lv (q b, v b, b) (h b) - Lv (q a, v a, a) (h a)) := by
  have h1 := integral_parts hab hP hh
  have h2 : IntervalIntegrable (fun t => (Lq (q t, v t, t) - P' t) (h t)) volume a b :=
    (((hq.cont_q hL).sub hP.cont).clm_apply hh.continuousOn).intervalIntegrable_of_Icc hab
  have h3 : IntervalIntegrable (fun t => P' t (h t) + Lv (q t, v t, t) (h' t)) volume a b :=
    ((hP.cont.clm_apply hh.continuousOn).add
      (hP.continuousOn.clm_apply hh.cont)).intervalIntegrable_of_Icc hab
  rw [← h1, ← intervalIntegral.integral_add h2 h3]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change Lq (q t, v t, t) (h t) + Lv (q t, v t, t) (h' t)
    = Lq (q t, v t, t) (h t) - P' t (h t) + (P' t (h t) + Lv (q t, v t, t) (h' t))
  ring

/-- **Theorem (first variation).** Let `Q(s, ·)` be a variation of an admissible curve `q` with the
variation field `h`, not necessarily with fixed ends. For small `|s|` the curves `Q(s, ·)` are
admissible, `S(Q(s, ·))` is differentiable at `s = 0`, and its derivative there is
`δS(q)[h] = ∫ (L_q · h + L_v · h') dt`. If `t ↦ L_v(q(t), q'(t), t)` is `C¹`, then
`δS(q)[h] = ∫ (L_q - d/dt L_v) · h dt + [L_v · h]`. -/
@[book "thm:varp-first-variation"]
theorem first_variation [CompleteSpace E] (hab : a < b) (hW : IsOpen W)
    (hL : HasPartials L Lq Lv W) (hq : Admissible W a b q v) (X : Variation a b q) :
    (∀ᶠ s in 𝓝 0, Admissible W a b (X.Q s) (X.Qt s)) ∧ IsC1 a b (X.Qs 0) (X.Qst 0) ∧
    HasDerivAt (fun s => functional L a b (X.Q s) (X.Qt s))
      (firstVar Lq Lv a b q v (X.Qs 0) (X.Qst 0)) 0 ∧
    ∀ P' : ℝ → E →L[ℝ] ℝ, IsC1 a b (fun t => Lv (q t, v t, t)) P' →
      firstVar Lq Lv a b q v (X.Qs 0) (X.Qst 0)
        = (∫ t in a..b, (Lq (q t, v t, t) - P' t) (X.Qs 0 t))
          + (Lv (q b, v b, b) (X.Qs 0 b) - Lv (q a, v a, a) (X.Qs 0 a)) := by
  have hn : Ioo (-X.ε) X.ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds X.zero_mem.1 X.zero_mem.2
  have hvel := X.velocity hab hq.1
  set Z : ℝ × ℝ → E × E × ℝ := fun p => (X.Q p.1 p.2, X.Qt p.1 p.2, p.2) with hZ
  have hZc : ContinuousOn Z (Ioo (-X.ε) X.ε ×ˢ Icc a b) :=
    X.cont.prodMk (X.cont_t.prodMk continuousOn_snd)
  have hZ0 : ∀ t ∈ Icc a b, Z (0, t) = (q t, v t, t) := fun t ht => by
    change (X.Q 0 t, X.Qt 0 t, t) = _
    rw [X.zero t ht, hvel ht]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, Z (s, t) ∈ W :=
    eventually_forall_mem hn hZc hW fun t ht => by
      rw [hZ0 t ht]
      exact hq.2 t ht
  refine ⟨?_, X.field_isC1 hab, ?_, fun P' hP =>
    firstVar_parts hab.le hL hq hP (X.field_isC1 hab)⟩
  · filter_upwards [hn, hev] with s hs h1 using ⟨X.isC1 hs, h1⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = Ioo (-X.ε) X.ε ∩ {s | ∀ t ∈ Icc a b, Z (s, t) ∈ W} := ⟨_, rfl⟩
    have hun : u ∈ 𝓝 (0 : ℝ) := hu ▸ inter_mem hn hev
    have hu1 : u ×ˢ Icc a b ⊆ Ioo (-X.ε) X.ε ×ˢ Icc a b :=
      prod_mono_left (hu ▸ inter_subset_left)
    have hmaps : MapsTo Z (u ×ˢ Icc a b) W := fun p hp => by
      have h1 := hp.1
      rw [hu] at h1
      exact h1.2 p.2 hp.2
    have hZu := hZc.mono hu1
    have h1 := hasDerivAt_param (F := fun s t => L (Z (s, t)))
      (F' := fun s t => Lq (Z (s, t)) (X.Qs s t) + Lv (Z (s, t)) (X.Qst s t)) hab.le hun
      (hL.cont.comp hZu hmaps) (fun s hs t ht => ?_)
      (((hL.cont_q.comp hZu hmaps).clm_apply (X.cont_s.mono hu1)).add
        ((hL.cont_v.comp hZu hmaps).clm_apply (X.cont_st.mono hu1)))
    · refine h1.congr_deriv (intervalIntegral.integral_congr fun t ht => ?_)
      rw [uIcc_of_le hab.le] at ht
      rw [hZ0 t ht]
    · have hs' := (hu1 (mk_mem_prod hs ht)).1
      exact HasFDerivAt.comp_hasDerivAt s (l := fun p : E × E => L (p.1, p.2, t))
        (f := fun r => (X.Q r t, X.Qt r t)) (hL.deriv _ (hmaps (mk_mem_prod hs ht)))
        ((X.deriv_s s hs' t ht).prodMk (X.deriv_st s hs' t ht))

/-- **Definition (stationary curve).** An admissible curve `q` is a stationary curve of `S` if
`δS(q)[h] = 0` for each `C¹` field `h` with `h(a) = h(b) = 0`. The theorem
`isStationary_iff_variation` shows that this is the same as the derivative `0` of `S(q_s)` at
`s = 0` for each variation with fixed ends. -/
@[book "def:varp-stationary"]
def IsStationary (Lq Lv : E × E × ℝ → E →L[ℝ] ℝ) (a b : ℝ) (q v : ℝ → E) : Prop :=
  ∀ h h' : ℝ → E, IsC1 a b h h' → h a = 0 → h b = 0 → firstVar Lq Lv a b q v h h' = 0

/-- The variation `q + s h + u(s) k` for a function `u` of class `C¹` with `u(0) = 0`. -/
def planeVariation (hq : IsC1 a b q v) (hh : IsC1 a b h h') {k k' : ℝ → E} (hk : IsC1 a b k k')
    {ε : ℝ} (hε : 0 < ε) {u u' : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu : ∀ s ∈ Ioo (-ε) ε, HasDerivAt u (u' s) s) (hu' : ContinuousOn u' (Ioo (-ε) ε)) :
    Variation a b q where
  ε := ε
  pos := hε
  Q s t := q t + s • h t + u s • k t
  Qs s t := h t + u' s • k t
  Qt s t := v t + s • h' t + u s • k' t
  Qst s t := h' t + u' s • k' t
  zero t _ := by rw [zero_smul, hu0, zero_smul, add_zero, add_zero]
  deriv_s s hs t _ := by
    have h1 := (((hasDerivAt_id s).smul_const (h t)).const_add (q t)).add
      ((hu s hs).smul_const (k t))
    rwa [one_smul] at h1
  deriv_t s _ t ht :=
    ((hq.deriv t ht).add ((hh.deriv t ht).const_smul s)).add ((hk.deriv t ht).const_smul (u s))
  deriv_st s hs t _ := by
    have h1 := (((hasDerivAt_id s).smul_const (h' t)).const_add (v t)).add
      ((hu s hs).smul_const (k' t))
    rwa [one_smul] at h1
  cont := by
    have huc : ContinuousOn u (Ioo (-ε) ε) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
    exact ((hq.continuousOn.comp continuousOn_snd mapsTo_snd_prod).add
      (continuousOn_fst.smul (hh.continuousOn.comp continuousOn_snd mapsTo_snd_prod))).add
      ((huc.comp continuousOn_fst mapsTo_fst_prod).smul
        (hk.continuousOn.comp continuousOn_snd mapsTo_snd_prod))
  cont_s := (hh.continuousOn.comp continuousOn_snd mapsTo_snd_prod).add
    ((hu'.comp continuousOn_fst mapsTo_fst_prod).smul
      (hk.continuousOn.comp continuousOn_snd mapsTo_snd_prod))
  cont_t := by
    have huc : ContinuousOn u (Ioo (-ε) ε) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
    exact ((hq.cont.comp continuousOn_snd mapsTo_snd_prod).add
      (continuousOn_fst.smul (hh.cont.comp continuousOn_snd mapsTo_snd_prod))).add
      ((huc.comp continuousOn_fst mapsTo_fst_prod).smul
        (hk.cont.comp continuousOn_snd mapsTo_snd_prod))
  cont_st := (hh.cont.comp continuousOn_snd mapsTo_snd_prod).add
    ((hu'.comp continuousOn_fst mapsTo_fst_prod).smul
      (hk.cont.comp continuousOn_snd mapsTo_snd_prod))

/-- The variation `q + s h`. -/
def lineVariation (hq : IsC1 a b q v) (hh : IsC1 a b h h') : Variation a b q :=
  planeVariation hq hh hh one_pos (u := fun _ => 0) (u' := fun _ => 0) rfl
    (fun s _ => hasDerivAt_const s 0) continuousOn_const

theorem isStationary_iff_variation [CompleteSpace E] (hab : a < b) (hW : IsOpen W)
    (hL : HasPartials L Lq Lv W) (hq : Admissible W a b q v) :
    IsStationary Lq Lv a b q v ↔ ∀ X : Variation a b q, X.FixedEnds →
      HasDerivAt (fun s => functional L a b (X.Q s) (X.Qt s)) 0 0 := by
  constructor
  · intro hst X hX
    obtain ⟨-, h1, h2, -⟩ := first_variation hab hW hL hq X
    obtain ⟨h3, h4⟩ := hX.field_eq_zero hab.le
    exact h2.congr_deriv (hst _ _ h1 h3 h4)
  · intro hX h h' hh h0 h1
    have h2 := hX (lineVariation hq.1 hh) fun s _ => by
      change q a + s • h a + (0 : ℝ) • h a = q a ∧ q b + s • h b + (0 : ℝ) • h b = q b
      rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero, add_zero, add_zero]
      exact ⟨rfl, rfl⟩
    have h3 := (first_variation hab hW hL hq (lineVariation hq.1 hh)).2.2.1.unique h2
    rw [← h3]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change _ = Lq (q t, v t, t) (h t + (0 : ℝ) • h t) + Lv (q t, v t, t) (h' t + (0 : ℝ) • h' t)
    rw [zero_smul, zero_smul, add_zero, add_zero]

/-- **Lemma (fundamental lemma).** Let `f` be continuous on `[a, b]` with `∫ f · h dt = 0` for each
smooth `h` that vanishes near `a` and near `b`. Then `f = 0`. In Lean `f(t)` is a linear form, and
`f · h` is its value on the vector `h(t)`. -/
@[book "lem:varp-fundamental"]
theorem fundamental_lemma (hab : a < b) {f : ℝ → E →L[ℝ] ℝ} (hf : ContinuousOn f (Icc a b))
    (hint : ∀ g : ℝ → E, ContDiff ℝ ∞ g → tsupport g ⊆ Ioo a b → ∫ t in a..b, f t (g t) = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  ext w
  have hw : ContinuousOn (fun t => f t w) (Icc a b) := hf.clm_apply continuousOn_const
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo a b → f x w = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hw.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun g hg _ hs => ?_
    have h2 := hint (fun x => g x • w) (hg.smul contDiff_const)
      ((closure_mono (support_smul_subset_left g fun _ => w)).trans hs)
    rw [intervalIntegral.integral_eq_integral_of_support_subset] at h2
    · rw [← h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change g x • f x w = f x (g x • w)
      rw [map_smul]
    · intro x hx
      have h3 : g x ≠ 0 := fun h0 => hx (by
        change f x (g x • w) = 0
        rw [h0, zero_smul, map_zero])
      exact Ioo_subset_Ioc_self (hs (subset_tsupport g h3))
  have h2 : (fun x => f x w) =ᵐ[volume.restrict (Icc a b)] fun _ => 0 := by
    rw [← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr h1
  exact Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne h2 hw continuousOn_const ht

/-- The curve `q` solves the Euler-Lagrange equation `d/dt L_v = L_q` on `[a, b]`. -/
def SolvesEL (Lq Lv : E × E × ℝ → E →L[ℝ] ℝ) (a b : ℝ) (q v : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => Lv (q s, v s, s)) (Lq (q t, v t, t)) (Icc a b) t

/-- **Theorem (Euler-Lagrange equation).** Let `q` be an admissible curve for which
`t ↦ L_v(q(t), q'(t), t)` is `C¹`. Then `q` is a stationary curve of `S` if and only if
`d/dt ∂L/∂vⁱ(q, q', t) = ∂L/∂qⁱ(q, q', t)` for `a ≤ t ≤ b`.

In Lean: the lemma `momentum_isC1` below shows that `t ↦ dv L(q(t), q'(t), t)` is `C¹` when `L`
and `q` are `C²`, for the derivative `dv L` of `L`.

Partial: That the condition holds when `L` and `q` are `C²` is left out, as the derivative `dv L`
of `momentum_isC1` is not tied to the `L_v` of `HasPartials`. -/
@[book "thm:varp-euler-lagrange"]
theorem euler_lagrange (hab : a < b) (hL : HasPartials L Lq Lv W) (hq : Admissible W a b q v)
    (hP : ∃ P', IsC1 a b (fun t => Lv (q t, v t, t)) P') :
    IsStationary Lq Lv a b q v ↔ SolvesEL Lq Lv a b q v := by
  obtain ⟨P', hP⟩ := hP
  constructor
  · intro hst t ht
    have h1 := fundamental_lemma hab (f := fun t => Lq (q t, v t, t) - P' t)
      ((hq.cont_q hL).sub hP.cont) (fun g hg hs => by
        have hz : ∀ x ∉ Ioo a b, g x = 0 := fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
        have ha := hz a fun h => lt_irrefl a h.1
        have hb := hz b fun h => lt_irrefl b h.2
        have h2 := hst g (deriv g) (isC1_of_contDiff hg a b) ha hb
        rw [firstVar_parts hab.le hL hq hP (isC1_of_contDiff hg a b), ha, hb, map_zero, map_zero,
          sub_zero, add_zero] at h2
        exact h2) t ht
    rw [sub_eq_zero.mp h1]
    exact hP.deriv t ht
  · intro hel h h' hh h0 h1
    rw [firstVar_parts hab.le hL hq hP hh, h0, h1, map_zero, map_zero, sub_zero, add_zero]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hab.le] at ht
    have h2 := (uniqueDiffOn_Icc hab t ht).eq_deriv _ (hel t ht) (hP.deriv t ht)
    change (Lq (q t, v t, t) - P' t) (h t) = 0
    rw [h2, sub_self]
    rfl

/-! ### Lagrangians of class `C²` -/

theorem hasPartials_of_contDiffOn (hW : IsOpen W) (hL : ContDiffOn ℝ 2 L W) :
    HasPartials L (dq L) (dv L) W := by
  have h1 : ContinuousOn (fderiv ℝ L) W := hL.continuousOn_fderiv_of_isOpen hW (by norm_num)
  refine ⟨hL.continuousOn, fun z hz => ?_, h1.clm_comp continuousOn_const,
    h1.clm_comp continuousOn_const⟩
  have h2 : HasFDerivAt L (fderiv ℝ L z) z :=
    ((hL.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : E × E => p.2) (ContinuousLinearMap.snd ℝ E E) (z.1, z.2.1) :=
    hasFDerivAt_snd
  have h5 : HasFDerivAt (fun p : E × E => p.1) (ContinuousLinearMap.fst ℝ E E) (z.1, z.2.1) :=
    hasFDerivAt_fst
  have h3 := h5.prodMk (h4.prodMk (hasFDerivAt_const z.2.2 (z.1, z.2.1)))
  refine (HasFDerivAt.comp (z.1, z.2.1) (g := L) h2 h3).congr_fderiv ?_
  ext w
  · change fderiv ℝ L z (w, 0, 0) = fderiv ℝ L z (w, 0) + fderiv ℝ L z (0, 0, 0)
    rw [show ((0 : E), (0 : E), (0 : ℝ)) = 0 from rfl, map_zero, add_zero]
    rfl
  · change fderiv ℝ L z (0, w, 0) = fderiv ℝ L z (0, 0) + fderiv ℝ L z (0, w, 0)
    rw [show ((0 : E), (0 : E × ℝ)) = 0 from rfl, map_zero, zero_add]

/-- If `L` and the curve are of class `C²`, then `t ↦ L_v(q(t), q'(t), t)` is `C¹`. -/
theorem momentum_isC1 (hW : IsOpen W) (hL : ContDiffOn ℝ 2 L W) (hq : Admissible W a b q v)
    {w : ℝ → E} (hv : IsC1 a b v w) :
    IsC1 a b (fun t => dv L (q t, v t, t)) fun t =>
      (fderiv ℝ (fderiv ℝ L) (q t, v t, t) (v t, w t, 1)).comp
        ((ContinuousLinearMap.inr ℝ E (E × ℝ)).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ L) W := hL.fderiv_of_isOpen hW (by norm_num)
  constructor
  · intro t ht
    have h2 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (q t, v t, t)) (q t, v t, t) :=
      ((h1.contDiffAt (hW.mem_nhds (hq.2 t ht))).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasDerivWithinAt (fun s => (q s, v s, s)) (v t, w t, (1 : ℝ)) (Icc a b) t :=
      (hq.1.deriv t ht).prodMk ((hv.deriv t ht).prodMk (hasDerivWithinAt_id t _))
    have h4 : HasDerivWithinAt (fun s => fderiv ℝ L (q s, v s, s))
        (fderiv ℝ (fderiv ℝ L) (q t, v t, t) (v t, w t, 1)) (Icc a b) t :=
      HasFDerivAt.comp_hasDerivWithinAt t (l := fderiv ℝ L) (f := fun s => (q s, v s, s)) h2 h3
    refine (h4.clm_comp (hasDerivWithinAt_const t _ _)).congr_deriv ?_
    rw [ContinuousLinearMap.comp_zero, add_zero]
  · have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ L)) W :=
      h1.continuousOn_fderiv_of_isOpen hW (by norm_num)
    exact ((h2.comp hq.state_continuousOn hq.2).clm_apply
      (hq.1.cont.prodMk (hv.cont.prodMk continuousOn_const))).clm_comp continuousOn_const

end Functional

/-! ### Beltrami's identity -/

section Beltrami

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_auto {L : E × E → ℝ} {W : Set (E × E)} (hL : ContDiffOn ℝ 2 L W) :
    ContDiffOn ℝ 2 (auto L) ((fun z : E × E × ℝ => (z.1, z.2.1)) ⁻¹' W) :=
  hL.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn fun _ hz => hz

/-- Along a curve of class `C²` the energy `q' · L_v - L` has the derivative
`(d/dt L_v - L_q) · q'`. -/
theorem energy_deriv_within {L : E × E → ℝ} {W : Set (E × E)} (hW : IsOpen W)
    (hL : ContDiffOn ℝ 2 L W) {a b : ℝ} {q v w : ℝ → E} (hq : IsC1 a b q v) (hv : IsC1 a b v w)
    (hmem : ∀ t ∈ Icc a b, (q t, v t) ∈ W) :
    ∃ P', IsC1 a b (fun t => dv (auto L) (q t, v t, t)) P' ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => dv (auto L) (q s, v s, s) (v s) - L (q s, v s))
        ((P' t - dq (auto L) (q t, v t, t)) (v t)) (Icc a b) t := by
  have hW' : IsOpen ((fun z : E × E × ℝ => (z.1, z.2.1)) ⁻¹' W) := hW.preimage (by fun_prop)
  have hP := momentum_isC1 hW' (contDiffOn_auto hL) (⟨hq, hmem⟩ : Admissible _ a b q v) hv
  refine ⟨_, hP, fun t ht => ?_⟩
  have h1 : DifferentiableAt ℝ L (q t, v t) :=
    (hL.contDiffAt (hW.mem_nhds (hmem t ht))).differentiableAt (by simp)
  have h2 : HasDerivWithinAt (fun s => L (q s, v s)) (fderiv ℝ L (q t, v t) (v t, w t))
      (Icc a b) t :=
    HasFDerivAt.comp_hasDerivWithinAt t (l := L) (f := fun s => (q s, v s)) h1.hasFDerivAt
      ((hq.deriv t ht).prodMk (hv.deriv t ht))
  refine (((hP.deriv t ht).clm_apply (hv.deriv t ht)).sub h2).congr_deriv ?_
  have h3 : fderiv ℝ L (q t, v t) (v t, w t)
      = dq (auto L) (q t, v t, t) (v t) + dv (auto L) (q t, v t, t) (w t) := by
    have h4 := (hasPartials_of_contDiffOn hW' (contDiffOn_auto hL)).deriv (q t, v t, t) (hmem t ht)
    have h5 : fderiv ℝ L (q t, v t) = _ := h4.fderiv
    rw [h5]
    rfl
  rw [h3, sub_apply]
  ring

/-- **Proposition (Beltrami's identity).** Let `L(q, v)` be `C²` and not depend on `t`, and let `q`
be a `C²` admissible curve. If `q` solves the Euler-Lagrange equation, then
`q' · L_v(q, q') - L(q, q')` is constant. Conversely, let `n = 1`, let this function be constant,
and let each subinterval of `[a, b]` contain a point with `q' ≠ 0`. Then `q` solves the
Euler-Lagrange equation. -/
@[book "prop:varp-beltrami"]
theorem beltrami {a b : ℝ} (hab : a < b) :
    (∀ (W : Set (E × E)) (L : E × E → ℝ) (q v w : ℝ → E), IsOpen W → ContDiffOn ℝ 2 L W →
      IsC1 a b q v → IsC1 a b v w → (∀ t ∈ Icc a b, (q t, v t) ∈ W) →
      SolvesEL (dq (auto L)) (dv (auto L)) a b q v →
      ∃ c, ∀ t ∈ Icc a b, dv (auto L) (q t, v t, t) (v t) - L (q t, v t) = c) ∧
    ∀ (W : Set (ℝ × ℝ)) (L : ℝ × ℝ → ℝ) (q v w : ℝ → ℝ) (c : ℝ), IsOpen W → ContDiffOn ℝ 2 L W →
      IsC1 a b q v → IsC1 a b v w → (∀ t ∈ Icc a b, (q t, v t) ∈ W) →
      (∀ t ∈ Icc a b, dv (auto L) (q t, v t, t) (v t) - L (q t, v t) = c) →
      (∀ c d, a ≤ c → c < d → d ≤ b → ∃ t ∈ Icc c d, v t ≠ 0) →
      SolvesEL (dq (auto L)) (dv (auto L)) a b q v := by
  constructor
  · intro W L q v w hW hL hq hv hmem hel
    obtain ⟨P', hP, hE⟩ := energy_deriv_within hW hL hq hv hmem
    refine ⟨dv (auto L) (q a, v a, a) (v a) - L (q a, v a), ?_⟩
    have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt
        (fun s => dv (auto L) (q s, v s, s) (v s) - L (q s, v s)) 0 (Icc a b) t := fun t ht => by
      refine (hE t ht).congr_deriv ?_
      rw [(uniqueDiffOn_Icc hab t ht).eq_deriv _ (hP.deriv t ht) (hel t ht), sub_self]
      rfl
    exact constant_of_has_deriv_right_zero (fun t ht => (h1 t ht).continuousWithinAt) fun t ht =>
      (h1 t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · intro W L q v w c hW hL hq hv hmem hc hden
    obtain ⟨P', hP, hE⟩ := energy_deriv_within hW hL hq hv hmem
    have hW' : IsOpen ((fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) ⁻¹' W) := hW.preimage (by fun_prop)
    have hpart := hasPartials_of_contDiffOn hW' (contDiffOn_auto hL)
    have hadm : Admissible ((fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) ⁻¹' W) a b q v := ⟨hq, hmem⟩
    have hg : ContinuousOn (fun t => (P' t - dq (auto L) (q t, v t, t)) 1) (Icc a b) :=
      (hP.cont.sub (hadm.cont_q hpart)).clm_apply continuousOn_const
    have h1 : ∀ t ∈ Icc a b, v t ≠ 0 → (P' t - dq (auto L) (q t, v t, t)) 1 = 0 := by
      intro t ht hvt
      have h2 := (uniqueDiffOn_Icc hab t ht).eq_deriv _ (hE t ht)
        ((hasDerivWithinAt_const t _ c).congr (fun s hs => hc s hs) (hc t ht))
      have h3 := (P' t - dq (auto L) (q t, v t, t)).map_smul (v t) 1
      rw [smul_eq_mul, mul_one, h2, smul_eq_mul] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left hvt
    have h2 : ∀ t ∈ Icc a b, (P' t - dq (auto L) (q t, v t, t)) 1 = 0 := by
      intro t ht
      by_contra hne
      have h3 := (hg t ht).eventually_ne hne
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp h3
      obtain ⟨s, hs, hvs⟩ := hden (max a (t - δ / 2)) (min b (t + δ / 2)) (le_max_left _ _)
        (max_lt (lt_min hab (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith)))
        (min_le_left _ _)
      have h4 : s ∈ Icc a b :=
        ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
      refine hball ⟨?_, h4⟩ (h1 s h4 hvs)
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [(le_max_right a (t - δ / 2)).trans hs.1],
        by linarith [hs.2.trans (min_le_right b (t + δ / 2))]⟩
    intro t ht
    refine (hP.deriv t ht).congr_deriv ?_
    refine sub_eq_zero.mp (ContinuousLinearMap.ext_ring ?_)
    exact h2 t ht

end Beltrami

/-! ### The action of a Lagrangian system -/

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The point `(γ(t), γ'(t))` of the tangent bundle. -/
noncomputable def lift (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] (γ : ℝ → M) (t : ℝ) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨γ t, mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)⟩

/-- **Definition (action functional).** The action of a smooth curve `γ : [a, b] → Q` is
`S(γ) = ∫ L(γ(t), γ'(t), t) dt` over `[a, b]`. -/
@[book "def:varp-action"]
noncomputable def TimeLagrangian.action (L : TimeLagrangian E M) (a b : ℝ) (γ : ℝ → M) : ℝ :=
  ∫ t in a..b, L.toFun (lift E γ t, t)

/-- The action of a curve for a Lagrangian that does not depend on the time. -/
@[book "def:varp-action"]
noncomputable def Lagrangian.action (L : Lagrangian E M) (a b : ℝ) (γ : ℝ → M) : ℝ :=
  ∫ t in a..b, L.toFun (lift E γ t)

/-- A variation of `γ` with fixed ends is a smooth map `(-ε, ε) × [a, b] → Q`,
`(s, t) ↦ γ_s(t)`, with `γ_0 = γ`, `γ_s(a) = γ(a)` and `γ_s(b) = γ(b)`. -/
@[book "def:varp-action"]
structure IsVariationOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] (ε a b : ℝ) (γ : ℝ → M) (Γ : ℝ × ℝ → M) : Prop where
  pos : 0 < ε
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Γ (Ioo (-ε) ε ×ˢ Icc a b)
  zero : ∀ t ∈ Icc a b, Γ (0, t) = γ t
  left : ∀ s ∈ Ioo (-ε) ε, Γ (s, a) = γ a
  right : ∀ s ∈ Ioo (-ε) ε, Γ (s, b) = γ b

/-- The curve `γ` is stationary for the action if `S(γ_s)` has the derivative `0` at `s = 0` for
each variation of `γ` with fixed ends. -/
@[book "def:varp-action"]
def TimeLagrangian.IsStationary (L : TimeLagrangian E M) (a b : ℝ) (γ : ℝ → M) : Prop :=
  ∀ (ε : ℝ) (Γ : ℝ × ℝ → M), IsVariationOn E ε a b γ Γ →
    HasDerivAt (fun s => L.action a b fun t => Γ (s, t)) 0 0

/-- **Definition (reduced action).** The reduced action of a smooth curve is
`S₀(γ) = ∫ ∑ pᵢ (qⁱ)' dt` with `pᵢ = ∂L/∂vⁱ` at `(γ, γ')`. In Lean `∑ pᵢ vⁱ` is written as the
derivative of `r ↦ L(p, r v)` at `r = 1`, which needs no chart. The lemma `fibre_deriv_eq` gives
the form in coordinates. -/
@[book "def:varp-reduced-action"]
noncomputable def Lagrangian.reducedAction (L : Lagrangian E M) (a b : ℝ) (γ : ℝ → M) : ℝ :=
  ∫ t in a..b, _root_.deriv
    (fun r : ℝ => L.toFun ⟨γ t, r • mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)⟩) 1

theorem fibre_deriv_eq {L : E × E × ℝ → ℝ} {q v : E} {t : ℝ}
    (hL : DifferentiableAt ℝ L (q, v, t)) :
    _root_.deriv (fun r : ℝ => L (q, r • v, t)) 1 = dv L (q, v, t) v := by
  have h1 : HasDerivAt (fun r : ℝ => (q, r • v, t)) ((0 : E), (1 : ℝ) • v, (0 : ℝ)) 1 :=
    (hasDerivAt_const (1 : ℝ) q).prodMk
      (((hasDerivAt_id (1 : ℝ)).smul_const v).prodMk (hasDerivAt_const (1 : ℝ) t))
  have h2 : HasFDerivAt L (fderiv ℝ L (q, v, t)) (q, (1 : ℝ) • v, t) := by
    rw [one_smul]
    exact hL.hasFDerivAt
  have h3 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (l := L) (f := fun r : ℝ => (q, r • v, t)) h2 h1
  have h4 : HasDerivAt (fun r : ℝ => L (q, r • v, t))
      (fderiv ℝ L (q, v, t) ((0 : E), (1 : ℝ) • v, (0 : ℝ))) 1 := h3
  rw [h4.deriv, one_smul, dv_apply]

/-- **Definition (Jacobi metric).** On the open set `Q_E` of the points with `U(p) < E`, the Jacobi
metric of the energy `E` is `g_E = 2 (E - U) g`. -/
@[book "def:varp-jacobi-metric"]
noncomputable def jacobiMetric
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (U : M → ℝ) (e : ℝ) (p : M) :
    TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ :=
  (2 * (e - U p)) • g.inner p

/-- The Jacobi metric is symmetric, and it is positive definite on `Q_E`. -/
theorem jacobiMetric_pos
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (U : M → ℝ) (e : ℝ) (p : M) :
    (∀ v w, jacobiMetric g U e p v w = jacobiMetric g U e p w v) ∧
      (U p < e → ∀ v, v ≠ 0 → 0 < jacobiMetric g U e p v v) := by
  refine ⟨fun v w => ?_, fun h v hv => ?_⟩
  · change 2 * (e - U p) * g.inner p v w = 2 * (e - U p) * g.inner p w v
    rw [g.symm]
  · exact mul_pos (mul_pos two_pos (sub_pos.mpr h)) (g.pos p v hv)

end Action

/-! ### The oscillator for short and long times -/

section Oscillator

/-- The second variation `I(h) = ∫ (h'² - h²) dt` of the oscillator over `[0, T]`. -/
noncomputable def oscI (T : ℝ) (h h' : ℝ → ℝ) : ℝ := ∫ t in 0..T, (h' t ^ 2 - h t ^ 2)

/-- The Lagrangian `½ v² - ½ x²` of the oscillator `x'' = -x`. -/
noncomputable def oscL (z : ℝ × ℝ × ℝ) : ℝ := 1 / 2 * z.2.1 ^ 2 - 1 / 2 * z.1 ^ 2

theorem isC1_sin (k a b : ℝ) :
    IsC1 a b (fun t => Real.sin (k * t)) fun t => k * Real.cos (k * t) := by
  refine ⟨fun t _ => ?_, by fun_prop⟩
  have h1 : HasDerivAt (fun t => k * t) (k * 1) t := (hasDerivAt_id t).const_mul k
  exact (h1.sin.congr_deriv (by ring)).hasDerivWithinAt

theorem riccati_identity {k s c : ℝ} (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) :
    -k * (1 / c ^ 2 * (k * 1)) = -k ^ 2 - (-k * (s / c)) ^ 2 := by
  field_simp
  linear_combination k ^ 2 * h

theorem riccati_tan {k t : ℝ} {φ : ℝ → ℝ} (hc : Real.cos (φ t) ≠ 0)
    (hφ : HasDerivAt φ (k * 1) t) :
    HasDerivAt (fun t => -k * Real.tan (φ t)) (-k ^ 2 - (-k * Real.tan (φ t)) ^ 2) t := by
  have h1 : HasDerivAt (fun t => Real.tan (φ t)) (1 / Real.cos (φ t) ^ 2 * (k * 1)) t :=
    HasDerivAt.comp (h₂ := Real.tan) t (Real.hasDerivAt_tan hc) hφ
  have h2 : HasDerivAt (fun t => -k * Real.tan (φ t))
      (-k * (1 / Real.cos (φ t) ^ 2 * (k * 1))) t := h1.const_mul (-k)
  rw [riccati_identity hc (Real.sin_sq_add_cos_sq (φ t)), ← Real.tan_eq_sin_div_cos] at h2
  exact h2

/-- The function `r = -k tan (k (t - (a + b)/2))` solves `r' = -k² - r²` on `[a, b]`. -/
theorem exists_riccati {a b k : ℝ} (hk : 0 < k) (hk' : k * (b - a) < Real.pi) :
    ∃ r : ℝ → ℝ, ∀ t ∈ Icc a b, HasDerivAt r (-k ^ 2 - r t ^ 2) t := by
  refine ⟨fun t => -k * Real.tan (k * (t - (a + b) / 2)), fun t ht => ?_⟩
  have h2 : 0 < Real.cos (k * (t - (a + b) / 2)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left ht.1 hk.le
      linarith
    · have := mul_le_mul_of_nonneg_left ht.2 hk.le
      linarith
  have h3 : HasDerivAt (fun t => k * (t - (a + b) / 2)) (k * 1) t :=
    ((hasDerivAt_id t).sub_const _).const_mul k
  exact riccati_tan h2.ne' h3

/-- The integral of the derivative of `h² r` for a solution `r` of `r' = -k² - r²` is `0`. -/
theorem integral_riccati {a b k : ℝ} (hab : a ≤ b) {h h' r : ℝ → ℝ} (hh : IsC1 a b h h')
    (h0 : h a = 0) (h1 : h b = 0) (hr : ∀ t ∈ Icc a b, HasDerivAt r (-k ^ 2 - r t ^ 2) t) :
    ContinuousOn (fun t => 2 * h t * h' t * r t + h t ^ 2 * (-k ^ 2 - r t ^ 2)) (Icc a b) ∧
      ∫ t in a..b, (2 * h t * h' t * r t + h t ^ 2 * (-k ^ 2 - r t ^ 2)) = 0 := by
  have hrc : ContinuousOn r (Icc a b) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have hhc := hh.continuousOn
  have hGc : ContinuousOn (fun t => 2 * h t * h' t * r t + h t ^ 2 * (-k ^ 2 - r t ^ 2))
      (Icc a b) :=
    (((continuousOn_const.mul hhc).mul hh.cont).mul hrc).add
      ((hhc.pow 2).mul (continuousOn_const.sub (hrc.pow 2)))
  refine ⟨hGc, ?_⟩
  have h2 : ∀ t ∈ Ioo a b, HasDerivAt (fun t => h t ^ 2 * r t)
      (2 * h t * h' t * r t + h t ^ 2 * (-k ^ 2 - r t ^ 2)) t := fun t ht => by
    refine (((hh.hasDerivAt ht).pow 2).mul (hr t (Ioo_subset_Icc_self ht))).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => h t ^ 2 * r t)
    hab ((hhc.pow 2).mul hrc) h2 (hGc.intervalIntegrable_of_Icc hab)
  rw [h3, h0, h1]
  ring

/-- For `k (b - a) < π` a `C¹` function with the value `0` at the ends has
`k² ∫ h² ≤ ∫ h'²`. -/
theorem wirtinger_lt {a b k : ℝ} (hab : a ≤ b) (hk : 0 < k) (hk' : k * (b - a) < Real.pi)
    {h h' : ℝ → ℝ} (hh : IsC1 a b h h') (h0 : h a = 0) (h1 : h b = 0) :
    k ^ 2 * ∫ t in a..b, h t ^ 2 ≤ ∫ t in a..b, h' t ^ 2 := by
  obtain ⟨r, hr⟩ := exists_riccati (a := a) (b := b) hk hk'
  obtain ⟨hGc, h2⟩ := integral_riccati hab hh h0 h1 hr
  have hrc : ContinuousOn r (Icc a b) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have hhc := hh.continuousOn
  have i1 : IntervalIntegrable (fun t => h t ^ 2) volume a b :=
    (hhc.pow 2).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun t => h' t ^ 2) volume a b :=
    (hh.cont.pow 2).intervalIntegrable_of_Icc hab
  have h3 : ∫ t in a..b, (h' t ^ 2 - k ^ 2 * h t ^ 2) = (∫ t in a..b, h' t ^ 2)
      - k ^ 2 * ∫ t in a..b, h t ^ 2 := by
    rw [intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul]
  have h4 : ∫ t in a..b, (h' t ^ 2 - k ^ 2 * h t ^ 2) = ∫ t in a..b, (h' t - h t * r t) ^ 2 := by
    have h5 : IntervalIntegrable (fun t => (h' t - h t * r t) ^ 2) volume a b :=
      ((hh.cont.sub (hhc.mul hrc)).pow 2).intervalIntegrable_of_Icc hab
    have h6 := intervalIntegral.integral_add h5 (hGc.intervalIntegrable_of_Icc hab)
    rw [h2, add_zero] at h6
    rw [← h6]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have h5 : 0 ≤ ∫ t in a..b, (h' t - h t * r t) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  linarith

/-- A `C¹` function on `[a, b]` with the value `0` at the ends has `(π/(b - a))² ∫ h² ≤ ∫ h'²`. -/
theorem wirtinger {a b : ℝ} (hab : a < b) {h h' : ℝ → ℝ} (hh : IsC1 a b h h') (h0 : h a = 0)
    (h1 : h b = 0) :
    (Real.pi / (b - a)) ^ 2 * ∫ t in a..b, h t ^ 2 ≤ ∫ t in a..b, h' t ^ 2 := by
  have hT : 0 < b - a := sub_pos.mpr hab
  have hK : 0 < Real.pi / (b - a) := div_pos Real.pi_pos hT
  have h2 : Tendsto (fun k : ℝ => k ^ 2 * ∫ t in a..b, h t ^ 2) (𝓝[<] (Real.pi / (b - a)))
      (𝓝 ((Real.pi / (b - a)) ^ 2 * ∫ t in a..b, h t ^ 2)) :=
    (((continuous_pow 2).mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hK] with k hk
  exact wirtinger_lt hab.le hk.1 ((lt_div_iff₀ hT).mp hk.2) hh h0 h1

theorem eq_zero_of_integral_sq {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (h : ∫ t in a..b, g t ^ 2 ≤ 0) : ∀ t ∈ Icc a b, g t = 0 := by
  intro t ht
  by_contra hne
  have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0 : ℝ)) (g := fun t => g t ^ 2) hab continuousOn_const (hg.pow 2)
    (fun x _ => sq_nonneg _) ⟨t, ht, by positivity⟩
  rw [intervalIntegral.integral_zero] at h1
  linarith

theorem oscI_eq {T : ℝ} (hT : 0 ≤ T) {h h' : ℝ → ℝ} (hh : IsC1 0 T h h') :
    oscI T h h' = (∫ t in 0..T, h' t ^ 2) - ∫ t in 0..T, h t ^ 2 :=
  intervalIntegral.integral_sub ((hh.cont.pow 2).intervalIntegrable_of_Icc hT)
    ((hh.continuousOn.pow 2).intervalIntegrable_of_Icc hT)

theorem oscI_sin {T k : ℝ} (hk : k ≠ 0) (h1 : Real.sin (k * T) = 0) :
    oscI T (fun t => Real.sin (k * t)) (fun t => k * Real.cos (k * t)) = (k ^ 2 - 1) * T / 2 := by
  have h2 : ∀ t ∈ [[0, T]], HasDerivAt
      (fun t => (k ^ 2 - 1) / 2 * t + (k ^ 2 + 1) / (2 * k) * (Real.sin (k * t) * Real.cos (k * t)))
      ((k * Real.cos (k * t)) ^ 2 - Real.sin (k * t) ^ 2) t := fun t _ => by
    have h3 : HasDerivAt (fun t => k * t) (k * 1) t := (hasDerivAt_id t).const_mul k
    refine (((hasDerivAt_id t).const_mul ((k ^ 2 - 1) / 2)).add
      ((h3.sin.mul h3.cos).const_mul ((k ^ 2 + 1) / (2 * k)))).congr_deriv ?_
    have h5 := Real.sin_sq_add_cos_sq (k * t)
    field_simp
    linear_combination (-(k ^ 2 - 1)) * h5
  rw [oscI, intervalIntegral.integral_eq_sub_of_hasDerivAt h2
    (Continuous.intervalIntegrable (by fun_prop) _ _), h1, mul_zero, mul_zero, Real.sin_zero]
  ring

/-- `S(y) = S(x) + ½ I(y - x)` for a motion `x` and a curve `y` with the same ends. -/
theorem action_osc {T : ℝ} (hT : 0 ≤ T) {x x' y y' : ℝ → ℝ} (hx : IsC1 0 T x x')
    (hx' : IsC1 0 T x' fun t => -x t) (hy : IsC1 0 T y y') (h0 : y 0 = x 0) (h1 : y T = x T) :
    functional oscL 0 T y y' = functional oscL 0 T x x'
      + 1 / 2 * oscI T (fun t => y t - x t) fun t => y' t - x' t := by
  have hxc := hx.continuousOn
  have hyc := hy.continuousOn
  have h2 : ∫ t in 0..T, (-x t * (y t - x t) + x' t * (y' t - x' t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => x' t * (y t - x t)) hT
      (hx'.continuousOn.mul (hyc.sub hxc))
      (fun t ht => (hx'.hasDerivAt ht).mul ((hy.hasDerivAt ht).sub (hx.hasDerivAt ht)))
      (((hxc.neg.mul (hyc.sub hxc)).add
        (hx.cont.mul (hy.cont.sub hx.cont))).intervalIntegrable_of_Icc hT), h0, h1]
    ring
  have i1 : IntervalIntegrable (fun t => 1 / 2 * x' t ^ 2 - 1 / 2 * x t ^ 2) volume 0 T :=
    ((continuousOn_const.mul (hx.cont.pow 2)).sub
      (continuousOn_const.mul (hxc.pow 2))).intervalIntegrable_of_Icc hT
  have i2 : IntervalIntegrable (fun t => 1 / 2 * ((y' t - x' t) ^ 2 - (y t - x t) ^ 2))
      volume 0 T :=
    (continuousOn_const.mul (((hy.cont.sub hx.cont).pow 2).sub
      ((hyc.sub hxc).pow 2))).intervalIntegrable_of_Icc hT
  have i3 : IntervalIntegrable (fun t => -x t * (y t - x t) + x' t * (y' t - x' t)) volume 0 T :=
    ((hxc.neg.mul (hyc.sub hxc)).add
      (hx.cont.mul (hy.cont.sub hx.cont))).intervalIntegrable_of_Icc hT
  have h3 := intervalIntegral.integral_add i1 i2
  have h4 := intervalIntegral.integral_add (i1.add i2) i3
  have h5 : functional oscL 0 T x x' = ∫ t in 0..T, (1 / 2 * x' t ^ 2 - 1 / 2 * x t ^ 2) := rfl
  have h6 : functional oscL 0 T y y' = ∫ t in 0..T, ((1 / 2 * x' t ^ 2 - 1 / 2 * x t ^ 2
      + 1 / 2 * ((y' t - x' t) ^ 2 - (y t - x t) ^ 2))
      + (-x t * (y t - x t) + x' t * (y' t - x' t))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    change 1 / 2 * y' t ^ 2 - 1 / 2 * y t ^ 2 = _
    ring
  have h7 : 1 / 2 * oscI T (fun t => y t - x t) (fun t => y' t - x' t)
      = ∫ t in 0..T, 1 / 2 * ((y' t - x' t) ^ 2 - (y t - x t) ^ 2) :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [h5, h6, h7, ← h3]
  refine h4.trans ?_
  rw [h2, add_zero]

theorem oscI_pos {T : ℝ} (hT : 0 < T) (hT' : T < Real.pi) {h h' : ℝ → ℝ} (hh : IsC1 0 T h h')
    (h0 : h 0 = 0) (h1 : h T = 0) (hne : ∃ t ∈ Icc 0 T, h t ≠ 0) : 0 < oscI T h h' := by
  have h2 := wirtinger hT hh h0 h1
  rw [sub_zero] at h2
  have h3 : 0 < ∫ t in 0..T, h t ^ 2 := by
    by_contra hle
    obtain ⟨t, ht, hn⟩ := hne
    exact hn (eq_zero_of_integral_sq hT hh.continuousOn (not_lt.mp hle) t ht)
  have h4 : 1 < Real.pi / T := (one_lt_div hT).mpr hT'
  have h5 : 0 < (Real.pi / T) ^ 2 - 1 := by nlinarith
  rw [oscI_eq hT.le hh]
  nlinarith [mul_pos h5 h3]

/-- **Proposition (the oscillator for short and long times).** Let `h` run through the `C¹`
functions on `[0, T]` with `h(0) = h(T) = 0`. 1. If `T < π`, then
`I(h) ≥ (1 - T²/π²) ∫ h'² dt`, and `I(h) > 0` for `h ≠ 0`. The motion is the only curve with the
least action. 2. If `T = π`, then `I(h) ≥ 0`, with equality exactly for `h = c sin t`. 3. If
`T > π`, then `I` takes negative and positive values. The motion makes the action neither least nor
greatest. -/
@[book "prop:varp-short-minimum"]
theorem oscillator_short_minimum :
    (∀ T, 0 < T → T < Real.pi →
      (∀ h h' : ℝ → ℝ, IsC1 0 T h h' → h 0 = 0 → h T = 0 →
        (1 - T ^ 2 / Real.pi ^ 2) * (∫ t in 0..T, h' t ^ 2) ≤ oscI T h h' ∧
        ((∃ t ∈ Icc 0 T, h t ≠ 0) → 0 < oscI T h h')) ∧
      ∀ x x' y y' : ℝ → ℝ, IsC1 0 T x x' → (IsC1 0 T x' fun t => -x t) → IsC1 0 T y y' →
        y 0 = x 0 → y T = x T → (∃ t ∈ Icc 0 T, y t ≠ x t) →
        functional oscL 0 T x x' < functional oscL 0 T y y') ∧
    (∀ h h' : ℝ → ℝ, IsC1 0 Real.pi h h' → h 0 = 0 → h Real.pi = 0 →
      0 ≤ oscI Real.pi h h' ∧ (oscI Real.pi h h' = 0 ↔
        ∃ c, ∀ t ∈ Icc 0 Real.pi, h t = c * Real.sin t)) ∧
    ∀ T, Real.pi < T →
      (∃ h h' : ℝ → ℝ, IsC1 0 T h h' ∧ h 0 = 0 ∧ h T = 0 ∧ oscI T h h' < 0) ∧
      (∃ h h' : ℝ → ℝ, IsC1 0 T h h' ∧ h 0 = 0 ∧ h T = 0 ∧ 0 < oscI T h h') ∧
      ∀ x x' : ℝ → ℝ, IsC1 0 T x x' → (IsC1 0 T x' fun t => -x t) →
        (∃ y y' : ℝ → ℝ, IsC1 0 T y y' ∧ y 0 = x 0 ∧ y T = x T ∧
          functional oscL 0 T y y' < functional oscL 0 T x x') ∧
        ∃ y y' : ℝ → ℝ, IsC1 0 T y y' ∧ y 0 = x 0 ∧ y T = x T ∧
          functional oscL 0 T x x' < functional oscL 0 T y y' := by
  have hpi := Real.pi_pos
  refine ⟨fun T hT hT' => ⟨fun h h' hh h0 h1 => ⟨?_, oscI_pos hT hT' hh h0 h1⟩, ?_⟩, ?_, ?_⟩
  · have h2 := wirtinger hT hh h0 h1
    rw [sub_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ T ^ 2 / Real.pi ^ 2)
    have h4 : T ^ 2 / Real.pi ^ 2 * ((Real.pi / T) ^ 2 * ∫ t in 0..T, h t ^ 2)
        = ∫ t in 0..T, h t ^ 2 := by field_simp
    rw [h4] at h3
    rw [oscI_eq hT.le hh]
    linarith
  · intro x x' y y' hx hx' hy h0 h1 hne
    obtain ⟨t, ht, hn⟩ := hne
    have h2 := oscI_pos hT hT' (hy.sub hx) (by
      rw [h0, sub_self]) (by rw [h1, sub_self]) ⟨t, ht, sub_ne_zero.mpr hn⟩
    rw [action_osc hT.le hx hx' hy h0 h1]
    linarith
  · intro h h' hh h0 h1
    have h2 := wirtinger hpi hh h0 h1
    rw [sub_zero, div_self hpi.ne', one_pow, one_mul] at h2
    have hI := oscI_eq hpi.le hh
    refine ⟨by linarith, fun hz => ?_, ?_⟩
    · refine ⟨h (Real.pi / 2), ?_⟩
      set c := h (Real.pi / 2) with hc
      have hsin := (isC1_sin 1 0 Real.pi).const_smul (-c)
      have hg := hh.add hsin
      set g : ℝ → ℝ := fun t => h t + -c • Real.sin (1 * t) with hgdef
      set g' : ℝ → ℝ := fun t => h' t + -c • (1 * Real.cos (1 * t)) with hg'def
      have g0 : g 0 = 0 := by
        rw [hgdef]
        simp [h0]
      have g1 : g Real.pi = 0 := by
        rw [hgdef]
        simp [h1]
      have g2 : g (Real.pi / 2) = 0 := by
        rw [hgdef]
        simp [hc]
      -- the second variation of `g` is `0`, since that of `h` is `0`
      have h3 : ∫ t in 0..Real.pi, (g' t ^ 2 - g t ^ 2) = 0 := by
        have h4 : ∫ t in 0..Real.pi, (-2 * c * (h' t * Real.cos t - h t * Real.sin t)
            + c ^ 2 * (Real.cos t ^ 2 - Real.sin t ^ 2)) = 0 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
            (f := fun t => -2 * c * (h t * Real.cos t) + c ^ 2 * (Real.sin t * Real.cos t)) hpi.le]
          · rw [h0, h1, Real.sin_pi, Real.sin_zero]
            ring
          · exact (continuousOn_const.mul (hh.continuousOn.mul Real.continuousOn_cos)).add
              (continuousOn_const.mul (Real.continuousOn_sin.mul Real.continuousOn_cos))
          · intro t ht
            refine ((((hh.hasDerivAt ht).mul (Real.hasDerivAt_cos t)).const_mul (-2 * c)).add
              (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).const_mul
                (c ^ 2))).congr_deriv ?_
            ring
          · exact ((continuousOn_const.mul ((hh.cont.mul Real.continuousOn_cos).sub
              (hh.continuousOn.mul Real.continuousOn_sin))).add (continuousOn_const.mul
              ((Real.continuousOn_cos.pow 2).sub
                (Real.continuousOn_sin.pow 2)))).intervalIntegrable_of_Icc hpi.le
        have j1 : IntervalIntegrable (fun t => h' t ^ 2 - h t ^ 2) volume 0 Real.pi :=
          ((hh.cont.pow 2).sub (hh.continuousOn.pow 2)).intervalIntegrable_of_Icc hpi.le
        have j2 : IntervalIntegrable (fun t => -2 * c * (h' t * Real.cos t - h t * Real.sin t)
            + c ^ 2 * (Real.cos t ^ 2 - Real.sin t ^ 2)) volume 0 Real.pi :=
          ((continuousOn_const.mul ((hh.cont.mul Real.continuousOn_cos).sub
              (hh.continuousOn.mul Real.continuousOn_sin))).add (continuousOn_const.mul
              ((Real.continuousOn_cos.pow 2).sub
                (Real.continuousOn_sin.pow 2)))).intervalIntegrable_of_Icc hpi.le
        have h5 := intervalIntegral.integral_add j1 j2
        have h6 : ∫ t in 0..Real.pi, (h' t ^ 2 - h t ^ 2) = 0 := hz
        rw [h4, h6, add_zero] at h5
        refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) h5
        change (h' t + -c * (1 * Real.cos (1 * t))) ^ 2 - (h t + -c * Real.sin (1 * t)) ^ 2 = _
        rw [one_mul, one_mul]
        ring
      have half : 0 ≤ Real.pi / 2 := by positivity
      have s1 : Icc 0 (Real.pi / 2) ⊆ Icc 0 Real.pi := Icc_subset_Icc_right (by linarith)
      have s2 : Icc (Real.pi / 2) Real.pi ⊆ Icc 0 Real.pi := Icc_subset_Icc_left half
      have l1 : 0 < Real.pi / 2 := half_pos hpi
      have l2 : Real.pi / 2 < Real.pi := half_lt_self hpi
      have w1 := wirtinger l1 (hg.mono s1) g0 g2
      have w2 := wirtinger l2 (hg.mono s2) g2 g1
      have e1 : Real.pi / (Real.pi / 2 - 0) = 2 := by
        field_simp
        ring
      have e2 : Real.pi / (Real.pi - Real.pi / 2) = 2 := by
        field_simp
        ring
      rw [e1] at w1
      rw [e2] at w2
      have i1 : ∀ c d, c ≤ d → Icc c d ⊆ Icc 0 Real.pi →
          IntervalIntegrable (fun t => g t ^ 2) volume c d ∧
          IntervalIntegrable (fun t => g' t ^ 2) volume c d := fun c d hcd hs =>
        ⟨((hg.mono hs).continuousOn.pow 2).intervalIntegrable_of_Icc hcd,
          ((hg.mono hs).cont.pow 2).intervalIntegrable_of_Icc hcd⟩
      have j1 := i1 _ _ half s1
      have j2 := i1 _ _ (by linarith) s2
      have k1 := i1 _ _ hpi.le Subset.rfl
      rw [intervalIntegral.integral_sub k1.2 k1.1,
        ← intervalIntegral.integral_add_adjacent_intervals j1.2 j2.2,
        ← intervalIntegral.integral_add_adjacent_intervals j1.1 j2.1] at h3
      have n1 : 0 ≤ ∫ t in 0..(Real.pi / 2), g t ^ 2 :=
        intervalIntegral.integral_nonneg half fun t _ => sq_nonneg _
      have n2 : 0 ≤ ∫ t in (Real.pi / 2)..Real.pi, g t ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
      have z1 := eq_zero_of_integral_sq (by positivity) (hg.mono s1).continuousOn (by linarith)
      have z2 := eq_zero_of_integral_sq (by linarith) (hg.mono s2).continuousOn (by linarith)
      intro t ht
      have hgt : g t = 0 := by
        rcases le_total t (Real.pi / 2) with h5 | h5
        · exact z1 t ⟨ht.1, h5⟩
        · exact z2 t ⟨h5, ht.2⟩
      have h6 : h t + -c * Real.sin (1 * t) = 0 := hgt
      rw [one_mul] at h6
      linarith
    · rintro ⟨c, hc⟩
      have h3 := hh.unique hpi ((isC1_sin 1 0 Real.pi).const_smul c) fun t ht => by
        rw [hc t ht, one_mul, smul_eq_mul]
      have h4 := oscI_sin (T := Real.pi) one_ne_zero (by rw [one_mul, Real.sin_pi])
      have h5 : oscI Real.pi h h'
          = c ^ 2 * oscI Real.pi (fun t => Real.sin (1 * t)) fun t => 1 * Real.cos (1 * t) := by
        rw [oscI, oscI, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hpi.le] at ht
        have h6 : h' t = c * (1 * Real.cos (1 * t)) := h3 ht
        change h' t ^ 2 - h t ^ 2
          = c ^ 2 * ((1 * Real.cos (1 * t)) ^ 2 - Real.sin (1 * t) ^ 2)
        rw [h6, hc t ht, one_mul t]
        ring
      rw [h5, h4]
      ring
  · intro T hT
    have hT0 : 0 < T := hpi.trans hT
    have hs : ∀ n : ℕ, 0 < n → ∃ h h' : ℝ → ℝ, IsC1 0 T h h' ∧ h 0 = 0 ∧ h T = 0 ∧
        oscI T h h' = ((n * Real.pi / T) ^ 2 - 1) * T / 2 := fun n hn => by
      have h1 : Real.sin (n * Real.pi / T * T) = 0 := by
        rw [div_mul_cancel₀ _ hT0.ne', Real.sin_nat_mul_pi]
      have h2 : (n * Real.pi / T : ℝ) ≠ 0 := by positivity
      exact ⟨_, _, isC1_sin (n * Real.pi / T) 0 T, by rw [mul_zero, Real.sin_zero], h1,
        oscI_sin h2 h1⟩
    have hneg : ∃ h h' : ℝ → ℝ, IsC1 0 T h h' ∧ h 0 = 0 ∧ h T = 0 ∧ oscI T h h' < 0 := by
      obtain ⟨h, h', hh, h0, h1, h2⟩ := hs 1 one_pos
      refine ⟨h, h', hh, h0, h1, ?_⟩
      have h3 : 0 < Real.pi / T := by positivity
      have h4 : Real.pi / T < 1 := (div_lt_one hT0).mpr hT
      rw [h2, Nat.cast_one, one_mul]
      have h5 : (Real.pi / T) ^ 2 - 1 < 0 := by nlinarith
      have h6 := mul_neg_of_neg_of_pos h5 hT0
      linarith
    have hposI : ∃ h h' : ℝ → ℝ, IsC1 0 T h h' ∧ h 0 = 0 ∧ h T = 0 ∧ 0 < oscI T h h' := by
      obtain ⟨n, hn⟩ := exists_nat_gt (T / Real.pi)
      have hn0 : 0 < n := by
        have h1 : (0 : ℝ) < n := (by positivity : 0 < T / Real.pi).trans hn
        exact_mod_cast h1
      obtain ⟨h, h', hh, h0, h1, h2⟩ := hs n hn0
      refine ⟨h, h', hh, h0, h1, ?_⟩
      have h3 : 1 < n * Real.pi / T := (one_lt_div hT0).mpr ((div_lt_iff₀ hpi).mp hn)
      rw [h2]
      have h5 : 0 < (n * Real.pi / T) ^ 2 - 1 := by nlinarith
      have h6 := mul_pos h5 hT0
      linarith
    refine ⟨hneg, hposI, fun x x' hx hx' => ?_⟩
    have hadd : ∀ h h' : ℝ → ℝ, IsC1 0 T h h' → h 0 = 0 → h T = 0 → ∃ y y' : ℝ → ℝ,
        IsC1 0 T y y' ∧ y 0 = x 0 ∧ y T = x T ∧
          functional oscL 0 T y y' = functional oscL 0 T x x' + 1 / 2 * oscI T h h' := by
      intro h h' hh h0 h1
      have h2 : x 0 + h 0 = x 0 := by rw [h0, add_zero]
      have h3 : x T + h T = x T := by rw [h1, add_zero]
      refine ⟨_, _, hx.add hh, h2, h3, ?_⟩
      rw [action_osc hT0.le hx hx' (hx.add hh) h2 h3]
      simp only [add_sub_cancel_left]
    constructor
    · obtain ⟨h, h', hh, h0, h1, h2⟩ := hneg
      obtain ⟨y, y', hy, h3, h4, h5⟩ := hadd h h' hh h0 h1
      exact ⟨y, y', hy, h3, h4, by linarith⟩
    · obtain ⟨h, h', hh, h0, h1, h2⟩ := hposI
      obtain ⟨y, y', hy, h3, h4, h5⟩ := hadd h h' hh h0 h1
      exact ⟨y, y', hy, h3, h4, by linarith⟩

end Oscillator

/-! ### The rule of multipliers -/

section Isoperimetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {q v h h' k k' : ℝ → E}
  {W : Set (E × E × ℝ)}

theorem dq_sub_smul (hW : IsOpen W) {L K : E × E × ℝ → ℝ} (hL : ContDiffOn ℝ 2 L W)
    (hK : ContDiffOn ℝ 2 K W) (l : ℝ) {z : E × E × ℝ} (hz : z ∈ W) (w : E) :
    dq (fun z => L z - l * K z) z w = dq L z w - l * dq K z w ∧
      dv (fun z => L z - l * K z) z w = dv L z w - l * dv K z w := by
  have h1 : HasFDerivAt L (fderiv ℝ L z) z :=
    ((hL.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt K (fderiv ℝ K z) z :=
    ((hK.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (fun z => L z - l * K z) z = fderiv ℝ L z - l • fderiv ℝ K z :=
    (h1.sub (h2.const_mul l)).fderiv
  rw [dq_apply, dv_apply, h3, dq_apply, dq_apply, dv_apply, dv_apply]
  exact ⟨rfl, rfl⟩

theorem firstVar_integrable {L : E × E × ℝ → ℝ} {Lq Lv : E × E × ℝ → E →L[ℝ] ℝ} (hab : a ≤ b)
    (hL : HasPartials L Lq Lv W) (hq : Admissible W a b q v) (hh : IsC1 a b h h') :
    IntervalIntegrable (fun t => Lq (q t, v t, t) (h t) + Lv (q t, v t, t) (h' t)) volume a b :=
  (((hq.cont_q hL).clm_apply hh.continuousOn).add
    ((hq.cont_v hL).clm_apply hh.cont)).intervalIntegrable_of_Icc hab

theorem firstVar_add_smul {L : E × E × ℝ → ℝ} {Lq Lv : E × E × ℝ → E →L[ℝ] ℝ} (hab : a ≤ b)
    (hL : HasPartials L Lq Lv W) (hq : Admissible W a b q v) (hh : IsC1 a b h h')
    (hk : IsC1 a b k k') (c : ℝ) :
    firstVar Lq Lv a b q v (fun t => h t + c • k t) (fun t => h' t + c • k' t)
      = firstVar Lq Lv a b q v h h' + c * firstVar Lq Lv a b q v k k' := by
  rw [firstVar, firstVar, firstVar, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (firstVar_integrable hab hL hq hh)
      ((firstVar_integrable hab hL hq hk).const_mul c)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem firstVar_sub_smul (hab : a ≤ b) (hW : IsOpen W) {L K : E × E × ℝ → ℝ}
    (hL : ContDiffOn ℝ 2 L W) (hK : ContDiffOn ℝ 2 K W) (hq : Admissible W a b q v)
    (hh : IsC1 a b h h') (l : ℝ) :
    firstVar (dq fun z => L z - l * K z) (dv fun z => L z - l * K z) a b q v h h'
      = firstVar (dq L) (dv L) a b q v h h' - l * firstVar (dq K) (dv K) a b q v h h' := by
  rw [firstVar, firstVar, firstVar, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      (firstVar_integrable hab (hasPartials_of_contDiffOn hW hL) hq hh)
      ((firstVar_integrable hab (hasPartials_of_contDiffOn hW hK) hq hh).const_mul l)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  rw [(dq_sub_smul hW hL hK l (hq.2 t ht) (h t)).1, (dq_sub_smul hW hL hK l (hq.2 t ht) (h' t)).2]
  ring

/-- The functional is of class `C¹` on the plane of the curves `q + s h + u k`. -/
theorem contDiffAt_plane (hab : a ≤ b) (hW : IsOpen W) {K : E × E × ℝ → ℝ}
    {Kq Kv : E × E × ℝ → E →L[ℝ] ℝ} (hK : HasPartials K Kq Kv W) (hq : Admissible W a b q v)
    (hh : IsC1 a b h h') (hk : IsC1 a b k k') :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => functional K a b (fun t => q t + p.1 • h t + p.2 • k t)
      fun t => v t + p.1 • h' t + p.2 • k' t) (0, 0) ∧
    fderiv ℝ (fun p : ℝ × ℝ => functional K a b (fun t => q t + p.1 • h t + p.2 • k t)
      fun t => v t + p.1 • h' t + p.2 • k' t) (0, 0) (0, 1) = firstVar Kq Kv a b q v k k' := by
  obtain ⟨Z, hZ⟩ : ∃ Z : (ℝ × ℝ) × ℝ → E × E × ℝ, ∀ p t, Z (p, t)
      = (q t + p.1 • h t + p.2 • k t, v t + p.1 • h' t + p.2 • k' t, t) :=
    ⟨fun p => (q p.2 + p.1.1 • h p.2 + p.1.2 • k p.2,
      v p.2 + p.1.1 • h' p.2 + p.1.2 • k' p.2, p.2), fun p t => rfl⟩
  have lift : ∀ g : ℝ → E, ContinuousOn g (Icc a b) → ∀ c : ℝ × ℝ → ℝ, Continuous c →
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ => c p.1 • g p.2) (univ ×ˢ Icc a b) := fun g hg c hc =>
    (hc.comp continuous_fst).continuousOn.smul (hg.comp continuousOn_snd fun _ hp => hp.2)
  have lift1 : ∀ g : ℝ → E, ContinuousOn g (Icc a b) →
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ => g p.2) (univ ×ˢ Icc a b) := fun g hg =>
    hg.comp continuousOn_snd fun _ hp => hp.2
  have hZc : ContinuousOn Z (univ ×ˢ Icc a b) := by
    refine ContinuousOn.congr ?_ fun p _ => hZ p.1 p.2
    exact (((lift1 q hq.1.continuousOn).add (lift h hh.continuousOn _ continuous_fst)).add
      (lift k hk.continuousOn _ continuous_snd)).prodMk
      ((((lift1 v hq.1.cont).add (lift h' hh.cont _ continuous_fst)).add
        (lift k' hk.cont _ continuous_snd)).prodMk continuousOn_snd)
  have hZ0 : ∀ t, Z ((0, 0), t) = (q t, v t, t) := fun t => by
    rw [hZ, zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero, add_zero]
  obtain ⟨u, hu⟩ : ∃ u, u = {p : ℝ × ℝ | ∀ t ∈ Icc a b, Z (p, t) ∈ W} := ⟨_, rfl⟩
  have huo : IsOpen u := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    rw [hu] at hp ⊢
    exact eventually_forall_mem univ_mem hZc hW hp
  have h0u : ((0, 0) : ℝ × ℝ) ∈ u := by
    rw [hu]
    intro t ht
    rw [hZ0]
    exact hq.2 t ht
  have hmaps : MapsTo Z (u ×ˢ Icc a b) W := fun p hp => by
    have h1 := hp.1
    rw [hu] at h1
    exact h1 p.2 hp.2
  have hsub : u ×ˢ Icc a b ⊆ univ ×ˢ Icc a b := prod_mono_left (subset_univ _)
  have hZu := hZc.mono hsub
  -- the derivative of the integrand in the parameters
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ × ℝ → ℝ → ℝ × ℝ →L[ℝ] ℝ, ∀ p t, F' p t
      = (Kq (Z (p, t)) (h t) + Kv (Z (p, t)) (h' t)) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (Kq (Z (p, t)) (k t) + Kv (Z (p, t)) (k' t)) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ⟨fun p t => (Kq (Z (p, t)) (h t) + Kv (Z (p, t)) (h' t)) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (Kq (Z (p, t)) (k t) + Kv (Z (p, t)) (k' t)) • ContinuousLinearMap.snd ℝ ℝ ℝ,
      fun p t => rfl⟩
  have hc : ∀ g g' : ℝ → E, ContinuousOn g (Icc a b) → ContinuousOn g' (Icc a b) →
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Kq (Z p) (g p.2) + Kv (Z p) (g' p.2)) (u ×ˢ Icc a b) :=
    fun g g' hg hg' => ((hK.cont_q.comp hZu hmaps).clm_apply ((lift1 g hg).mono hsub)).add
      ((hK.cont_v.comp hZu hmaps).clm_apply ((lift1 g' hg').mono hsub))
  have hF'c : ContinuousOn (uncurry F') (u ×ˢ Icc a b) := by
    refine ContinuousOn.congr ?_ fun p _ => hF' p.1 p.2
    exact ((hc h h' hh.continuousOn hh.cont).smul continuousOn_const).add
      ((hc k k' hk.continuousOn hk.cont).smul continuousOn_const)
  have hd : ∀ p ∈ u, HasFDerivAt (fun p : ℝ × ℝ => functional K a b
      (fun t => q t + p.1 • h t + p.2 • k t) fun t => v t + p.1 • h' t + p.2 • k' t)
      (∫ t in a..b, F' p t) p := by
    intro p hp
    have h1 := hasFDerivAt_param (F := fun p t => K (Z (p, t))) (F' := F') hab (huo.mem_nhds hp)
      (hK.cont.comp hZu hmaps) (fun p hp t ht => ?_) hF'c
    · refine h1.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hZ]
    · have h2 := hK.deriv _ (hmaps (mk_mem_prod hp ht))
      rw [hZ] at h2
      have h3 : ∀ x y z : E, HasFDerivAt (fun p : ℝ × ℝ => x + p.1 • y + p.2 • z)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight y
            + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight z) p := fun x y z =>
        ((hasFDerivAt_fst.smul_const y).const_add x).add (hasFDerivAt_snd.smul_const z)
      have h4 := HasFDerivAt.comp p (g := fun p : E × E => K (p.1, p.2, t))
        (f := fun p : ℝ × ℝ => (q t + p.1 • h t + p.2 • k t, v t + p.1 • h' t + p.2 • k' t)) h2
        ((h3 _ _ _).prodMk (h3 _ _ _))
      refine (h4.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      · rw [hF', hZ]
        refine ContinuousLinearMap.ext fun x => ?_
        change Kq _ (x.1 • h t + x.2 • k t) + Kv _ (x.1 • h' t + x.2 • k' t)
          = (Kq _ (h t) + Kv _ (h' t)) * x.1 + (Kq _ (k t) + Kv _ (k' t)) * x.2
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul]
        ring
      · change K (Z (p, t)) = K _
        rw [hZ]
  refine ⟨contDiffAt_one_iff.mpr ⟨_, u, huo.mem_nhds h0u, continuousOn_param hab huo hF'c, hd⟩, ?_⟩
  rw [(hd _ h0u).fderiv, ContinuousLinearMap.intervalIntegral_apply]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    change F' (0, 0) t (0, 1) = Kq (q t, v t, t) (k t) + Kv (q t, v t, t) (k' t)
    rw [hF', hZ0]
    change (Kq _ (h t) + Kv _ (h' t)) * 0 + (Kq _ (k t) + Kv _ (k' t)) * 1 = _
    ring
  · refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact hF'c.comp (f := fun t : ℝ => (((0, 0) : ℝ × ℝ), t)) (by fun_prop) fun t ht => ⟨h0u, ht⟩

/-- If `δG(q)[k] ≠ 0` and `h`, `k` vanish at the ends, then there is a variation `q + s h + u(s) k`
with fixed ends and a constant value of `G`. -/
theorem exists_constrained_variation (hab : a ≤ b) (hW : IsOpen W) {K : E × E × ℝ → ℝ}
    {Kq Kv : E × E × ℝ → E →L[ℝ] ℝ} (hK : HasPartials K Kq Kv W) (hq : Admissible W a b q v)
    (hh : IsC1 a b h h') (hk : IsC1 a b k k') (h0 : h a = 0) (h1 : h b = 0) (k0 : k a = 0)
    (k1 : k b = 0) (hne : firstVar Kq Kv a b q v k k' ≠ 0) :
    ∃ (X : Variation a b q) (c : ℝ), X.FixedEnds ∧
      (∀ s ∈ Ioo (-X.ε) X.ε, functional K a b (X.Q s) (X.Qt s) = functional K a b q v) ∧
      X.Qs 0 = (fun t => h t + c • k t) ∧ X.Qst 0 = fun t => h' t + c • k' t := by
  obtain ⟨hc, hd⟩ := contDiffAt_plane hab hW hK hq hh hk
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℝ, Φ = fun p : ℝ × ℝ => functional K a b
      (fun t => q t + p.1 • h t + p.2 • k t) fun t => v t + p.1 • h' t + p.2 • k' t := ⟨_, rfl⟩
  rw [← hΦ] at hc hd
  have hinv : (fderiv ℝ Φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hd.symm ▸ hne)), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    change (1 : ℝ) * fderiv ℝ Φ (0, 0) (0, 1) = fderiv ℝ Φ (0, 0) (0, 1)
    rw [one_mul]
  obtain ⟨u, hu⟩ : ∃ u, u = hc.implicitFunction one_ne_zero hinv := ⟨_, rfl⟩
  have hu0 : u 0 = 0 := hu ▸ hc.implicitFunction_apply_self one_ne_zero hinv
  have hu1 : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (s, u s) = Φ (0, 0) :=
    hu ▸ hc.eventually_apply_implicitFunction one_ne_zero hinv
  have hu2 : ContDiffAt ℝ 1 u 0 := hu ▸ hc.contDiffAt_implicitFunction one_ne_zero hinv
  obtain ⟨u', V, hV, hu'c, hu'⟩ := contDiffAt_one_iff.mp hu2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hu1)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hd1 : ∀ s ∈ Ioo (-ε) ε, HasDerivAt u (u' s 1) s := fun s hs =>
    (hu' s (hball hs).1).hasDerivAt
  have hd2 : ContinuousOn (fun s => u' s 1) (Ioo (-ε) ε) :=
    (hu'c.mono fun s hs => (hball hs).1).clm_apply continuousOn_const
  refine ⟨planeVariation hq.1 hh hk hε hu0 hd1 hd2, u' 0 1, fun s _ => ?_, fun s hs => ?_, rfl, rfl⟩
  · change q a + s • h a + u s • k a = q a ∧ q b + s • h b + u s • k b = q b
    rw [h0, h1, k0, k1, smul_zero, smul_zero, add_zero, add_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · have h2 : Φ (s, u s) = Φ (0, 0) := (hball hs).2
    have h3 : Φ (0, 0) = functional K a b q v := by
      rw [hΦ]
      change functional K a b (fun t => q t + (0 : ℝ) • h t + (0 : ℝ) • k t)
        (fun t => v t + (0 : ℝ) • h' t + (0 : ℝ) • k' t) = _
      simp only [zero_smul, add_zero]
    rw [← h3, ← h2, hΦ]
    rfl

/-- **Proposition (the rule of multipliers).** Let `S` and `G` be the functionals of two `C²`
Lagrangians `L` and `K` on the open set `W`, and let `q` be a `C²` admissible curve that is not
stationary for `G`. Then `q` is stationary for `S` under the constraint, that is for the variations
with fixed ends on which `G` is constant, if and only if there is a number `l` such that `q` solves
the Euler-Lagrange equation of `L - l K`. The number `l` is unique. -/
@[book "prop:varp-isoperimetric"]
theorem isoperimetric [CompleteSpace E] (hab : a < b) (hW : IsOpen W) {L K : E × E × ℝ → ℝ}
    (hL : ContDiffOn ℝ 2 L W) (hK : ContDiffOn ℝ 2 K W) (hq : Admissible W a b q v) {w : ℝ → E}
    (hv : IsC1 a b v w) (hns : ¬ IsStationary (dq K) (dv K) a b q v) :
    ((∀ X : Variation a b q, X.FixedEnds →
        (∀ s ∈ Ioo (-X.ε) X.ε, functional K a b (X.Q s) (X.Qt s) = functional K a b q v) →
        HasDerivAt (fun s => functional L a b (X.Q s) (X.Qt s)) 0 0) ↔
      ∃ l : ℝ, SolvesEL (dq fun z => L z - l * K z) (dv fun z => L z - l * K z) a b q v) ∧
    ∀ l m : ℝ, SolvesEL (dq fun z => L z - l * K z) (dv fun z => L z - l * K z) a b q v →
      SolvesEL (dq fun z => L z - m * K z) (dv fun z => L z - m * K z) a b q v → l = m := by
  have pL := hasPartials_of_contDiffOn hW hL
  have pK := hasPartials_of_contDiffOn hW hK
  -- the Euler-Lagrange equation of `L - l K` in terms of the first variations
  have key : ∀ l : ℝ, SolvesEL (dq fun z => L z - l * K z) (dv fun z => L z - l * K z) a b q v ↔
      ∀ h h' : ℝ → E, IsC1 a b h h' → h a = 0 → h b = 0 →
        firstVar (dq L) (dv L) a b q v h h' = l * firstVar (dq K) (dv K) a b q v h h' := by
    intro l
    have hLK : ContDiffOn ℝ 2 (fun z => L z - l * K z) W := hL.sub (contDiffOn_const.mul hK)
    rw [← euler_lagrange hab (hasPartials_of_contDiffOn hW hLK) hq
      ⟨_, momentum_isC1 hW hLK hq hv⟩]
    refine forall_congr' fun h => forall_congr' fun h' => forall_congr' fun hh =>
      forall_congr' fun _ => forall_congr' fun _ => ?_
    rw [firstVar_sub_smul hab.le hW hL hK hq hh, sub_eq_zero]
  obtain ⟨k, k', hk, k0, k1, hne⟩ : ∃ k k' : ℝ → E, IsC1 a b k k' ∧ k a = 0 ∧ k b = 0 ∧
      firstVar (dq K) (dv K) a b q v k k' ≠ 0 := by
    by_contra hcon
    refine hns fun h h' hh h0 h1 => ?_
    by_contra h2
    exact hcon ⟨h, h', hh, h0, h1, h2⟩
  have hn : ∀ X : Variation a b q, Ioo (-X.ε) X.ε ∈ 𝓝 (0 : ℝ) := fun X =>
    Ioo_mem_nhds X.zero_mem.1 X.zero_mem.2
  -- on a constrained variation the first variation of `G` is zero
  have hGz : ∀ X : Variation a b q,
      (∀ s ∈ Ioo (-X.ε) X.ε, functional K a b (X.Q s) (X.Qt s) = functional K a b q v) →
      firstVar (dq K) (dv K) a b q v (X.Qs 0) (X.Qst 0) = 0 := fun X hX => by
    refine (first_variation hab hW pK hq X).2.2.1.unique ?_
    refine (hasDerivAt_const (0 : ℝ) (functional K a b q v)).congr_of_eventuallyEq ?_
    filter_upwards [hn X] with s hs using hX s hs
  refine ⟨⟨fun hst => ?_, fun ⟨l, hl⟩ X hX hXK => ?_⟩, fun l m hl hm => ?_⟩
  · refine ⟨firstVar (dq L) (dv L) a b q v k k' / firstVar (dq K) (dv K) a b q v k k',
      (key _).mpr fun h h' hh h0 h1 => ?_⟩
    obtain ⟨X, c, hX, hXK, hs, hs'⟩ :=
      exists_constrained_variation hab.le hW pK hq hh hk h0 h1 k0 k1 hne
    have h2 := hGz X hXK
    have h3 := (first_variation hab hW pL hq X).2.2.1.unique (hst X hX hXK)
    rw [hs, hs', firstVar_add_smul hab.le pK hq hh hk] at h2
    rw [hs, hs', firstVar_add_smul hab.le pL hq hh hk] at h3
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination firstVar (dq K) (dv K) a b q v k k' * h3
      - firstVar (dq L) (dv L) a b q v k k' * h2
  · obtain ⟨-, h1, h2, -⟩ := first_variation hab hW pL hq X
    obtain ⟨h3, h4⟩ := hX.field_eq_zero hab.le
    refine h2.congr_deriv ?_
    rw [(key l).mp hl _ _ h1 h3 h4, hGz X hXK, mul_zero]
  · exact mul_right_cancel₀ hne
      (((key l).mp hl k k' hk k0 k1).symm.trans ((key m).mp hm k k' hk k0 k1))

end Isoperimetric

/-! ### The law of refraction -/

section Snell

theorem tangent_lt {a x y : ℝ} (ha : 0 < a) (hxy : y ≠ x) :
    √(a ^ 2 + x ^ 2) + x / √(a ^ 2 + x ^ 2) * (y - x) < √(a ^ 2 + y ^ 2) := by
  have h1 : 0 < a ^ 2 + x ^ 2 := by positivity
  have h2 : 0 < a ^ 2 + y ^ 2 := by positivity
  have h3 := Real.sqrt_pos.mpr h1
  have h4 := Real.sqrt_pos.mpr h2
  have h5 := Real.sq_sqrt h1.le
  have h6 := Real.sq_sqrt h2.le
  have h7 : a ^ 2 + x * y < √(a ^ 2 + y ^ 2) * √(a ^ 2 + x ^ 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, h5, h6]
    have h8 : 0 < (a * (y - x)) ^ 2 := by
      have := sub_ne_zero.mpr hxy
      positivity
    linarith [h8, show (a ^ 2 + y ^ 2) * (a ^ 2 + x ^ 2) - (a ^ 2 + x * y) ^ 2
      = (a * (y - x)) ^ 2 by ring]
  have h9 : √(a ^ 2 + x ^ 2) + x / √(a ^ 2 + x ^ 2) * (y - x)
      = (a ^ 2 + x * y) / √(a ^ 2 + x ^ 2) := by
    rw [eq_div_iff h3.ne', add_mul, ← sq, h5, div_mul_eq_mul_div, div_mul_cancel₀ _ h3.ne']
    ring
  rw [h9, div_lt_iff₀ h3]
  exact h7

/-- The time of the path from `(0, a)` over `(x, 0)` to `(d, -b)`, with the speed `v₁` above the
axis and `v₂` below it. -/
noncomputable def pathTime (a b d v₁ v₂ x : ℝ) : ℝ :=
  √(a ^ 2 + x ^ 2) / v₁ + √(b ^ 2 + (d - x) ^ 2) / v₂

/-- **Proposition (the law of refraction).** Let `A = (0, a)` and `B = (d, -b)` with
`a, b, d > 0`. Among the paths of two segments from `A` over a point `(x, 0)` to `B`, exactly one
has the least time. It has `0 < x < d`, and its angles `α₁`, `α₂` with the vertical satisfy
`sin α₁ / v₁ = sin α₂ / v₂`. In Lean the angles are given by `tan α₁ = x / a` and
`tan α₂ = (d - x) / b`. -/
@[book "prop:varp-snell"]
theorem snell {a b d v₁ v₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h₁ : 0 < v₁)
    (h₂ : 0 < v₂) :
    ∃ x, (∀ y, y ≠ x → pathTime a b d v₁ v₂ x < pathTime a b d v₁ v₂ y) ∧ 0 < x ∧ x < d ∧
      Real.sin (Real.arctan (x / a)) / v₁ = Real.sin (Real.arctan ((d - x) / b)) / v₂ := by
  have hpos : ∀ c r : ℝ, 0 < c → 0 < √(c ^ 2 + r ^ 2) := fun c r hc => Real.sqrt_pos.mpr (by
    positivity)
  have hcont : Continuous fun x : ℝ => x / √(a ^ 2 + x ^ 2) / v₁
      - (d - x) / √(b ^ 2 + (d - x) ^ 2) / v₂ :=
    ((continuous_id.div (by fun_prop) fun x => (hpos a x ha).ne').div_const _).sub
      (((continuous_const.sub continuous_id).div (by fun_prop)
        fun x => (hpos b (d - x) hb).ne').div_const _)
  have hzero : (0 : ℝ) ∈ Ioo (0 / √(a ^ 2 + 0 ^ 2) / v₁ - (d - 0) / √(b ^ 2 + (d - 0) ^ 2) / v₂)
      (d / √(a ^ 2 + d ^ 2) / v₁ - (d - d) / √(b ^ 2 + (d - d) ^ 2) / v₂) := by
    have h3 := div_pos (div_pos hd (hpos b d hb)) h₂
    have h4 := div_pos (div_pos hd (hpos a d ha)) h₁
    rw [zero_div, zero_div, sub_zero, sub_self, zero_div, zero_div, sub_zero, zero_sub]
    exact ⟨neg_lt_zero.mpr h3, h4⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hd.le hcont.continuousOn hzero
  have hx1 : x / √(a ^ 2 + x ^ 2) / v₁ - (d - x) / √(b ^ 2 + (d - x) ^ 2) / v₂ = 0 := hx0
  have hsin : ∀ c r : ℝ, 0 < c → Real.sin (Real.arctan (r / c)) = r / √(c ^ 2 + r ^ 2) := by
    intro c r hc
    have h5 : 1 + (r / c) ^ 2 = (c ^ 2 + r ^ 2) / c ^ 2 := by field_simp
    rw [Real.sin_arctan, h5, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
    have := hpos c r hc
    field_simp
  refine ⟨x, fun y hy => ?_, hx.1, hx.2, ?_⟩
  · have h5 := div_lt_div_of_pos_right (tangent_lt ha hy) h₁
    have h6 := div_lt_div_of_pos_right
      (tangent_lt (x := d - x) (y := d - y) hb fun h => hy (by linarith)) h₂
    rw [pathTime, pathTime]
    have h7 : (√(a ^ 2 + x ^ 2) + x / √(a ^ 2 + x ^ 2) * (y - x)) / v₁
        + (√(b ^ 2 + (d - x) ^ 2) + (d - x) / √(b ^ 2 + (d - x) ^ 2) * (d - y - (d - x))) / v₂
        = √(a ^ 2 + x ^ 2) / v₁ + √(b ^ 2 + (d - x) ^ 2) / v₂ := by
      linear_combination (y - x) * hx1
    linarith
  · rw [hsin a x ha, hsin b (d - x) hb]
    linarith

end Snell

end Math3.C8
