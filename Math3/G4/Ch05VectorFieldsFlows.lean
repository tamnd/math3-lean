/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.CrossProduct
import Math3.G4.Ch04PartitionsWhitney

/-!
# G4 Manifolds, Chapter 5: Vector fields and flows

This file states the chapter on vector fields, integral curves and the Lie bracket. It covers:

* vector fields and the vector space of the smooth vector fields;
* a field without zeros on the odd spheres, in the ambient space;
* the cutoff of a field on a ball;
* integral curves, their local existence, their uniqueness and the maximal integral curve;
* the flow domain, the maximal flow and the group law;
* complete vector fields, the uniform time lemma, the completeness of fields with compact support,
  and the Kronecker flows on the torus `S¹ × S¹`;
* related vector fields and the pushforward by a diffeomorphism;
* related fields in terms of functions, and the derivation `f ↦ X f` of a field;
* the Lie bracket as an operator on functions, and its bilinearity, antisymmetry and Jacobi
  identity;
* the bracket on an open set of `ℝⁿ` and the brackets of the rotation fields of `ℝ³`.

A vector field is a dependent function `Π p, TangentSpace I p`, as in Mathlib. Its smoothness is
the smoothness of the map `p ↦ (p, X p)` into the tangent bundle.

Not stated here: the restriction of a vector field, the field of a derivation, the smooth
dependence on the initial point, the fundamental theorem on flows, the escape lemma, one-parameter
groups, related flows, the bracket as the gap of flows, the Lie derivative of a vector field,
commuting flows and the flow box theorem. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch05VectorFieldsFlows`.
-/

namespace Math3.G4

open Set Filter
open scoped Manifold ContDiff Topology Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Vector fields -/

/-- **Vector field.** Let $M$ be a smooth manifold with the tangent bundle $\pi \colon TM \to M$.
A vector field on $M$ is a map $X \colon M \to TM$ with $\pi \circ X = \mathrm{id}_M$. So $X$
assigns to each point $p$ a tangent vector $X_p \in T_pM$. It is a smooth vector field when $X$ is
smooth as a map between the manifolds $M$ and $TM$.

In Lean: `X` is a dependent function `Π p, TangentSpace I p`, so the condition
$\pi \circ X = \mathrm{id}_M$ holds by its type. The field is smooth when the map
`p ↦ (p, X p)` from `M` to the tangent bundle is `ContMDiff` of class `∞`. -/
@[book "def:vff-vector-field"]
abbrev IsSmoothVectorField (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (X : Π p : M, TangentSpace I p) : Prop :=
  ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, X p⟩ : TangentBundle I M))

/-- **Vector field.** The smooth vector fields on $M$ form a vector space $\mathfrak{X}(M)$.

In Lean: Mathlib's type `Cₛ^∞⟮I; E, TangentSpace I⟯` of the smooth sections of the tangent bundle,
with its structure of a vector space over `ℝ`. -/
@[book "def:vff-vector-field"]
abbrev SmoothVectorField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  Cₛ^∞⟮I; E, fun p : M ↦ TangentSpace I p⟯

/-! ### Integral curves -/

/-- **Integral curve.** Let $X$ be a smooth vector field on $M$. An integral curve of $X$ is a
smooth curve $\gamma \colon J \to M$ on an open interval $J \subseteq \mathbb{R}$ with
$\gamma'(t) = X_{\gamma(t)}$ for all $t \in J$.

In Lean: `J` is an open set of `ℝ` that is order connected, so an open interval. The curve is a
map `γ : ℝ → M` whose values outside `J` play no role. It is smooth on `J`, and Mathlib's
`IsMIntegralCurveOn γ X J` says that the derivative of `γ` at each `t ∈ J` maps `1` to
`X (γ t)`. -/
@[book "def:vff-integral-curve"]
def IsIntegralCurve (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p) (γ : ℝ → M)
    (J : Set ℝ) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J ∧ IsMIntegralCurveOn γ X J

section MaximalCurves

open Function

set_option backward.isDefEq.respectTransparency false in
/-- An integral curve of a smooth vector field is smooth. -/
theorem contMDiffAt_of_isMIntegralCurveAt [BoundarylessManifold I M] [IsManifold I ∞ M]
    {v : Π x : M, TangentSpace I x} {γ : ℝ → M} {t₀ : ℝ}
    (hv : ContMDiffAt I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀))
    (hγ : IsMIntegralCurveAt γ v t₀) : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t₀ := by
  rw [contMDiffAt_iff_target]
  refine ⟨hγ.continuousAt, ?_⟩
  rw [contMDiffAt_iff_contDiffAt]
  have hx : I.IsInteriorPoint (γ t₀) := BoundarylessManifold.isInteriorPoint
  set v' : E → E := fun x ↦
    tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀) ((extChartAt I (γ t₀)).symm x)
      (v ((extChartAt I (γ t₀)).symm x)) with hv'
  rw [contMDiffAt_iff] at hv
  obtain ⟨_, hv⟩ := hv
  have hvd : ContDiffAt ℝ ∞ v' (extChartAt I (γ t₀) (γ t₀)) :=
    (hv.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  have hsrc : ∀ᶠ t in 𝓝 t₀, γ ⁻¹' (extChartAt I (γ t₀)).source ∈ 𝓝 t :=
    eventually_mem_nhds_iff.mpr <| continuousAt_def.mp hγ.continuousAt _ <|
      extChartAt_source_mem_nhds (γ t₀)
  have hdrv : ∀ᶠ t in 𝓝 t₀, HasDerivAt (extChartAt I (γ t₀) ∘ γ)
      (v' ((extChartAt I (γ t₀) ∘ γ) t)) t := by
    apply (hsrc.and hγ.eventually_hasDerivAt).mono
    rintro t ⟨ht1, ht2⟩
    rw [hv']
    apply ht2.congr_deriv
    congr <;> rw [comp_apply, PartialEquiv.left_inv _ (mem_preimage.mp (mem_of_mem_nhds ht1))]
  have hc : ContinuousAt (extChartAt I (γ t₀) ∘ γ) t₀ :=
    (continuousAt_extChartAt (γ t₀)).comp hγ.continuousAt
  rw [contDiffAt_infty]
  intro n
  have hvn : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ n v' ((extChartAt I (γ t₀) ∘ γ) t) :=
    Tendsto.eventually hc ((hvd.of_le (by exact_mod_cast le_top)).eventually (by simp))
  obtain ⟨W, hW, hWo, htW⟩ := eventually_nhds_iff.mp (hdrv.and hvn)
  have key : ∀ k : ℕ, k ≤ n → ∀ t ∈ W, ContDiffAt ℝ k (extChartAt I (γ t₀) ∘ γ) t := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      exact contDiffAt_zero.2 ⟨W, hWo.mem_nhds ht,
        fun s hs ↦ (hW s hs).1.continuousAt.continuousWithinAt⟩
    | succ k ih =>
      intro hk t ht
      push_cast
      refine contDiffAt_succ_iff_hasFDerivAt.2
        ⟨fun s ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v' ((extChartAt I (γ t₀) ∘ γ) s)),
          ⟨W, hWo.mem_nhds ht, fun s hs ↦ (hW s hs).1.hasFDerivAt⟩, ?_⟩
      exact contDiffAt_const.smulRight
        (((hW t ht).2.of_le (by exact_mod_cast (by omega : k ≤ n))).comp t (ih (by omega) t ht))
  exact key n le_rfl t₀ htW

/-- A curve on an open interval with the velocity of a smooth field is an integral curve. -/
theorem IsIntegralCurve.of_isMIntegralCurveOn [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) {γ : ℝ → M} {J : Set ℝ}
    (hJ : IsOpen J) (hJ' : J.OrdConnected) (hγ : IsMIntegralCurveOn γ X J) :
    IsIntegralCurve I X γ J :=
  ⟨hJ, hJ', fun _ ht ↦ (contMDiffAt_of_isMIntegralCurveAt hX.contMDiffAt
    (hγ.isMIntegralCurveAt (hJ.mem_nhds ht))).contMDiffWithinAt, hγ⟩

/-- A translate in time of an integral curve is an integral curve. -/
theorem IsIntegralCurve.comp_add {X : Π p : M, TangentSpace I p} {γ : ℝ → M} {J : Set ℝ}
    (h : IsIntegralCurve I X γ J) (s : ℝ) :
    IsIntegralCurve I X (fun t ↦ γ (t + s)) {t | t + s ∈ J} := by
  refine ⟨h.1.preimage (continuous_add_const s),
    ⟨fun x hx y hy z hz ↦ h.2.1.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, ?_,
    h.2.2.2.comp_add s⟩
  exact h.2.2.1.comp (f := fun t ↦ t + s)
    (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun _ ht ↦ ht

/-- Two integral curves on an open interval that agree at one time agree on the interval. -/
theorem eqOn_of_isMIntegralCurveOn [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
    {v : Π x : M, TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {γ γ' : ℝ → M} {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (hγ : IsMIntegralCurveOn γ v J) (hγ' : IsMIntegralCurveOn γ' v J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (h : γ t₀ = γ' t₀) : EqOn γ γ' J := by
  intro s hs
  have hm : min t₀ s ∈ J := by rcases min_choice t₀ s with e | e <;> rw [e] <;> assumption
  have hM : max t₀ s ∈ J := by rcases max_choice t₀ s with e | e <;> rw [e] <;> assumption
  obtain ⟨δ, hδ, h₁⟩ := Metric.isOpen_iff.mp hJ _ hm
  obtain ⟨δ', hδ', h₂⟩ := Metric.isOpen_iff.mp hJ _ hM
  have hsub : Ioo (min t₀ s - δ) (max t₀ s + δ') ⊆ J := by
    intro x hx
    rcases lt_or_ge x (min t₀ s) with hx₁ | hx₁
    · exact h₁ (by rw [Real.ball_eq_Ioo]; exact ⟨hx.1, by linarith⟩)
    rcases lt_or_ge (max t₀ s) x with hx₂ | hx₂
    · exact h₂ (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, hx.2⟩)
    exact hJ'.out hm hM ⟨hx₁, hx₂⟩
  have hmem : ∀ u, min t₀ s ≤ u → u ≤ max t₀ s → u ∈ Ioo (min t₀ s - δ) (max t₀ s + δ') :=
    fun u hu₁ hu₂ ↦ ⟨by linarith, by linarith⟩
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (hmem t₀ (min_le_left _ _) (le_max_left _ _)) hv (hγ.mono hsub) (hγ'.mono hsub) h
    (hmem s (min_le_right _ _) (le_max_right _ _))

/-- The domain $J_p$ of the maximal integral curve through `p`: the union of the domains of the
integral curves of `X` that start at `p`. -/
def maxDomain (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p) (p : M) : Set ℝ :=
  ⋃₀ {J | 0 ∈ J ∧ ∃ γ : ℝ → M, γ 0 = p ∧ IsIntegralCurve I X γ J}

/-- **Flow.** Let $X$ be a smooth vector field on $M$, with the maximal integral curves
$\gamma_p \colon J_p \to M$. The flow domain of $X$ is the set
$\mathcal{D} = \{ (t, p) \in \mathbb{R} \times M : t \in J_p \}$, and the maximal flow of $X$ is
the map $\theta \colon \mathcal{D} \to M$, $\theta(t, p) = \gamma_p(t)$. We call it the flow of a
vector field, and we write $\theta_t(p) = \theta(t, p)$. For each $t$, the map $\theta_t$ is
defined on the set $M_t = \{ p \in M : (t, p) \in \mathcal{D} \}$.

In Lean: `maxDomain I X p` is $J_p$, the union of the domains of the integral curves that start
at `p`, as in the proof of `integral_curves`, and `flowDomain I X` is $\mathcal{D}$. The maximal
flow is `maxFlow`. The set $M_t$ is `{p | (t, p) ∈ flowDomain I X}` and needs no name. -/
@[book "def:vff-flow"]
def flowDomain (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p) : Set (ℝ × M) :=
  {q | q.1 ∈ maxDomain I X q.2}

open Classical in
/-- **Flow.** The maximal flow of $X$ is the map $\theta \colon \mathcal{D} \to M$,
$\theta(t, p) = \gamma_p(t)$, and we write $\theta_t(p) = \theta(t, p)$.

In Lean: `maxFlow I X t p` is $\theta_t(p)$, the value at `t` of an integral curve that starts at
`p` and is defined at `t`, chosen with `Classical.choice`. Outside $\mathcal{D}$ its value is `p`
and plays no role. The choice does not matter: when `M` is Hausdorff and has no boundary,
`t ↦ maxFlow I X t p` is the maximal integral curve $\gamma_p$ on $J_p$, by part 3 of
`integral_curves`. -/
@[book "def:vff-flow"]
noncomputable def maxFlow (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p) (t : ℝ)
    (p : M) : M :=
  if h : ∃ γ : ℝ → M, ∃ J, t ∈ J ∧ 0 ∈ J ∧ γ 0 = p ∧ IsIntegralCurve I X γ J then h.choose t
  else p

theorem mem_maxDomain {X : Π p : M, TangentSpace I p} {p : M} {t : ℝ} :
    t ∈ maxDomain I X p ↔ ∃ γ : ℝ → M, ∃ J, t ∈ J ∧ 0 ∈ J ∧ γ 0 = p ∧ IsIntegralCurve I X γ J := by
  simp only [maxDomain, mem_sUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨J, ⟨h0, γ, hp, hγ⟩, ht⟩
    exact ⟨γ, J, ht, h0, hp, hγ⟩
  · rintro ⟨γ, J, ht, h0, hp, hγ⟩
    exact ⟨J, ⟨h0, γ, hp, hγ⟩, ht⟩

theorem maxFlow_zero (X : Π p : M, TangentSpace I p) (p : M) : maxFlow I X 0 p = p := by
  unfold maxFlow
  split_ifs with h
  · exact h.choose_spec.choose_spec.2.2.1
  · rfl

/-- The maximal flow agrees with each integral curve that starts at `p`. -/
theorem maxFlow_eq [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) {γ : ℝ → M} {J : Set ℝ}
    {p : M} (hγ : IsIntegralCurve I X γ J) (h0 : 0 ∈ J) (hp : γ 0 = p) {t : ℝ} (ht : t ∈ J) :
    maxFlow I X t p = γ t := by
  have h : ∃ γ : ℝ → M, ∃ J, t ∈ J ∧ 0 ∈ J ∧ γ 0 = p ∧ IsIntegralCurve I X γ J :=
    ⟨γ, J, ht, h0, hp, hγ⟩
  unfold maxFlow
  split_ifs
  obtain ⟨J', ht', h0', hp', hγ'⟩ := h.choose_spec
  exact eqOn_of_isMIntegralCurveOn (hX.of_le (by simp)) (hγ'.1.inter hγ.1)
    (hγ'.2.1.inter hγ.2.1) (hγ'.2.2.2.mono inter_subset_left) (hγ.2.2.2.mono inter_subset_right)
    ⟨h0', h0⟩ (hp'.trans hp.symm) ⟨ht', ht⟩

/-- The curve `t ↦ maxFlow I X t p` is an integral curve on `maxDomain I X p`. -/
theorem isIntegralCurve_maxFlow [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) (p : M) :
    IsIntegralCurve I X (fun t ↦ maxFlow I X t p) (maxDomain I X p) := by
  refine ⟨isOpen_sUnion fun J ⟨_, _, _, hγ⟩ ↦ hγ.1, isPreconnected_iff_ordConnected.mp
    (isPreconnected_sUnion 0 _ (fun J hJ ↦ hJ.1) fun J ⟨_, _, _, hγ⟩ ↦ hγ.2.1.isPreconnected),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨γ, J, htJ, h0, hp, hγ⟩ := mem_maxDomain.mp ht
    have heq : (fun s ↦ maxFlow I X s p) =ᶠ[𝓝 t] γ :=
      Filter.eventually_of_mem (hγ.1.mem_nhds htJ) fun s hs ↦ maxFlow_eq hX hγ h0 hp hs
    exact (((hγ.2.2.1 t htJ).contMDiffAt (hγ.1.mem_nhds htJ)).congr_of_eventuallyEq
      heq).contMDiffWithinAt
  · obtain ⟨γ, J, htJ, h0, hp, hγ⟩ := mem_maxDomain.mp ht
    have heq : (fun s ↦ maxFlow I X s p) =ᶠ[𝓝 t] γ :=
      Filter.eventually_of_mem (hγ.1.mem_nhds htJ) fun s hs ↦ maxFlow_eq hX hγ h0 hp hs
    have hd := (hγ.2.2.2.isMIntegralCurveAt (hγ.1.mem_nhds htJ)).hasMFDerivAt
    have key : ∀ q : M, q = γ t → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun t ↦ maxFlow I X t p)
        (maxDomain I X p) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X q)) := by
      rintro q rfl
      exact (hd.congr_of_eventuallyEq_abuse heq).hasMFDerivWithinAt
    exact key _ (maxFlow_eq hX hγ h0 hp htJ)

/-- Each integral curve that starts at `p` is a restriction of the maximal one. -/
theorem subset_maxDomain [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) {γ : ℝ → M} {J : Set ℝ}
    {p : M} (hγ : IsIntegralCurve I X γ J) (h0 : 0 ∈ J) (hp : γ 0 = p) :
    J ⊆ maxDomain I X p ∧ EqOn γ (fun t ↦ maxFlow I X t p) J :=
  ⟨fun _ ht ↦ mem_maxDomain.mpr ⟨γ, J, ht, h0, hp, hγ⟩,
    fun _ ht ↦ (maxFlow_eq hX hγ h0 hp ht).symm⟩

/-- Through each point there is an integral curve on an interval `(-ε, ε)`. -/
theorem exists_isIntegralCurve [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) (p : M) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, γ 0 = p ∧ IsIntegralCurve I X γ (Ioo (-ε) ε) := by
  have h1 : ContMDiff I I.tangent 1 (fun p ↦ (⟨p, X p⟩ : TangentBundle I M)) :=
    ContMDiff.of_le hX (by simp)
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0)
    (h1.contMDiffAt (x := p))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hγ
  refine ⟨ε, hε, γ, h0, .of_isMIntegralCurveOn hX isOpen_Ioo ordConnected_Ioo fun t ht ↦ ?_⟩
  have ht' : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ht
  exact (hball t ht').hasMFDerivWithinAt

theorem zero_mem_maxDomain [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) (p : M) :
    0 ∈ maxDomain I X p := by
  obtain ⟨ε, hε, γ, h0, hγ⟩ := exists_isIntegralCurve hX p
  exact mem_maxDomain.mpr ⟨γ, Ioo (-ε) ε, ⟨by linarith, hε⟩, ⟨by linarith, hε⟩, h0, hγ⟩

end MaximalCurves

/-- **Integral curves.** Let $X$ be a smooth vector field on $M$ and $p \in M$.
1. There is an $\varepsilon > 0$ and an integral curve $\gamma \colon (-\varepsilon, \varepsilon)
   \to M$ of $X$ with $\gamma(0) = p$.
2. Two integral curves of $X$ that agree at one time agree on the intersection of their domains.
3. There is exactly one integral curve $\gamma_p \colon J_p \to M$ with $\gamma_p(0) = p$ whose
   domain $J_p$ contains the domain of every integral curve that starts at $p$. Each such curve
   is a restriction of $\gamma_p$.

In Lean: the manifold has no boundary, it is Hausdorff, and its model space is complete, for
example of finite dimension. Part 1 comes from Mathlib's
`exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless`, and the curve is smooth by
`contMDiffAt_of_isMIntegralCurveAt`. Part 2 comes from
`isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless` on an interval `Ioo` in the intersection
of the two domains. In part 3, $J_p$ is `maxDomain I X p`, the union of the domains of the
integral curves that start at `p`, and $\gamma_p$ is `t ↦ maxFlow I X t p`. The last clause is
the uniqueness: an integral curve that starts at `p` and whose domain contains the domain of each
such curve has the domain $J_p$ and agrees with $\gamma_p$. -/
@[book "thm:vff-integral-curves"]
theorem integral_curves [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) :
    (∀ p : M, ∃ ε > 0, ∃ γ : ℝ → M, γ 0 = p ∧ IsIntegralCurve I X γ (Ioo (-ε) ε)) ∧
    (∀ (γ γ' : ℝ → M) (J J' : Set ℝ) (t₀ : ℝ), IsIntegralCurve I X γ J →
      IsIntegralCurve I X γ' J' → t₀ ∈ J ∩ J' → γ t₀ = γ' t₀ → EqOn γ γ' (J ∩ J')) ∧
    (∀ p : M, 0 ∈ maxDomain I X p ∧ maxFlow I X 0 p = p ∧
      IsIntegralCurve I X (fun t ↦ maxFlow I X t p) (maxDomain I X p) ∧
      (∀ (γ : ℝ → M) (J : Set ℝ), IsIntegralCurve I X γ J → 0 ∈ J → γ 0 = p →
        J ⊆ maxDomain I X p ∧ EqOn γ (fun t ↦ maxFlow I X t p) J) ∧
      (∀ (γ : ℝ → M) (J : Set ℝ), IsIntegralCurve I X γ J → 0 ∈ J → γ 0 = p →
        (∀ (γ' : ℝ → M) (J' : Set ℝ), IsIntegralCurve I X γ' J' → 0 ∈ J' → γ' 0 = p →
          J' ⊆ J) →
        J = maxDomain I X p ∧ EqOn γ (fun t ↦ maxFlow I X t p) J)) := by
  refine ⟨exists_isIntegralCurve hX, fun γ γ' J J' t₀ hγ hγ' ht h ↦
    eqOn_of_isMIntegralCurveOn (hX.of_le (by simp)) (hγ.1.inter hγ'.1) (hγ.2.1.inter hγ'.2.1)
      (hγ.2.2.2.mono inter_subset_left) (hγ'.2.2.2.mono inter_subset_right) ht h,
    fun p ↦ ⟨zero_mem_maxDomain hX p, maxFlow_zero X p, isIntegralCurve_maxFlow hX p,
      fun γ J hγ h0 hp ↦ subset_maxDomain hX hγ h0 hp, fun γ J hγ h0 hp hmax ↦ ?_⟩⟩
  have h := subset_maxDomain hX hγ h0 hp
  exact ⟨h.1.antisymm (hmax _ _ (isIntegralCurve_maxFlow hX p) (zero_mem_maxDomain hX p)
    (maxFlow_zero X p)), h.2⟩

/-- **The group law.** Let $p \in M$ and $s \in J_p$, and let $q = \theta_s(p)$. Then
$J_q = J_p - s = \{ t - s : t \in J_p \}$, and $\theta_t(q) = \theta_{s + t}(p)$ for
$t \in J_q$.

In Lean: the manifold has no boundary and is Hausdorff. $J_p$ is `maxDomain I X p` and
$\theta_t(p)$ is `maxFlow I X t p`. As in the book, the translate of $\gamma_p$ by `s` is an
integral curve that starts at `q`, and the translate of $\gamma_q$ by `-s` is one that starts at
`p`. The maximality in part 3 of `integral_curves` gives the two inclusions. -/
@[book "lem:vff-group-law"]
theorem group_law [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) {p : M} {s : ℝ}
    (hs : s ∈ maxDomain I X p) :
    maxDomain I X (maxFlow I X s p) = (fun t ↦ t - s) '' maxDomain I X p ∧
      ∀ t ∈ maxDomain I X (maxFlow I X s p),
        maxFlow I X t (maxFlow I X s p) = maxFlow I X (s + t) p := by
  have h0p : (0 : ℝ) ∈ maxDomain I X p := by
    obtain ⟨γ, J, -, h0, hp, hγ⟩ := mem_maxDomain.mp hs
    exact mem_maxDomain.mpr ⟨γ, J, h0, h0, hp, hγ⟩
  have h1 := subset_maxDomain (p := maxFlow I X s p) hX
    ((isIntegralCurve_maxFlow hX p).comp_add s) (by simpa using hs) (by simp)
  have hq : -s ∈ maxDomain I X (maxFlow I X s p) := h1.1 (by simpa using h0p)
  have hqp : maxFlow I X (-s) (maxFlow I X s p) = p := by
    rw [← show maxFlow I X (-s + s) p = maxFlow I X (-s) (maxFlow I X s p) from
      h1.2 (show -s ∈ {t | t + s ∈ maxDomain I X p} by simpa using h0p), neg_add_cancel,
      maxFlow_zero]
  have h2 := subset_maxDomain (p := p) hX ((isIntegralCurve_maxFlow hX _).comp_add (-s))
    (by simpa using hq) (by simpa using hqp)
  refine ⟨ext fun t ↦ ⟨fun ht ↦ ⟨t + s, h2.1 (by simpa using ht), by simp⟩, ?_⟩, fun t ht ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact h1.1 (by simpa using hu)
  · have ht' : t + s ∈ maxDomain I X p := h2.1 (by simpa using ht)
    rw [add_comm s t]
    exact (h1.2 (show t ∈ {u | u + s ∈ maxDomain I X p} from ht')).symm

/-- **Complete field.** A smooth vector field $X$ on $M$ is a complete vector field when each of
its maximal integral curves is defined on all of $\mathbb{R}$, that is, when
$\mathcal{D} = \mathbb{R} \times M$.

In Lean: through each point `p` there is an integral curve of `X` that is defined on all of `ℝ`
and starts at `p`. By the uniqueness of integral curves, this curve is the maximal integral curve
through `p`. -/
@[book "def:vff-complete"]
def IsCompleteVectorField (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p) : Prop :=
  ∀ p : M, ∃ γ : ℝ → M, γ 0 = p ∧ IsIntegralCurve I X γ univ

/-! ### Completeness of fields with compact support -/

section CompactComplete

open Function ODE
open scoped NNReal

/-- Picard-Lindelöf with the bound on the solution: it stays in the ball of the conditions. -/
theorem picard_exists_mem_closedBall [CompleteSpace E] {f : ℝ → E → E} {tmin tmax : ℝ}
    {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ Metric.closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t ∧ α t ∈ Metric.closedBall x₀ a := by
  obtain ⟨α, hα⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [FunSpace.compProj_val, ← hα, FunSpace.next_apply₀],
    fun t ht ↦ ⟨?_, α.compProj_mem_closedBall hf.mul_max_le⟩⟩
  apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Near each point the integral curves exist for a uniform time. -/
theorem exists_uniform_time [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I 1 M]
    {v : Π x : M, TangentSpace I x} {x₀ : M}
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀) :
    ∃ ε > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
  have hx : I.IsInteriorPoint x₀ := BoundarylessManifold.isInteriorPoint
  rw [contMDiffAt_iff] at hv
  obtain ⟨_, hv⟩ := hv
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one
    (hv.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  have hint : interior (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x₀) :=
    isOpen_interior.mem_nhds ((I.isInteriorPoint_iff).mp hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hint
  have har : (r : ℝ) ≤ a := by
    have h1 := (hpl 0).mul_max_le
    have h2 : (0 : ℝ) ≤ L * max (0 + ε - 0) (0 - (0 - ε)) :=
      mul_nonneg L.2 (le_max_of_le_left (by linarith))
    linarith
  set a' : ℝ≥0 := min a ⟨δ / 2, by linarith⟩ with ha'
  have ha'0 : (0 : ℝ) < a' := by
    rw [ha', NNReal.coe_min]
    exact lt_min (lt_of_lt_of_le (by exact_mod_cast hr) har) (show (0 : ℝ) < δ / 2 by linarith)
  have ha'δ : (a' : ℝ) < δ := by
    rw [ha', NNReal.coe_min]
    exact lt_of_le_of_lt (min_le_right _ _) (show δ / 2 < δ by linarith)
  obtain ⟨ε', hε', hpl'⟩ := (hpl 0).exists_shrink_radius hε (a' := a') (r' := a' / 2)
    (min_le_left _ _) (by rw [← NNReal.coe_lt_coe]; push_cast; linarith)
  refine ⟨ε', hε', ?_⟩
  have hr' : (0 : ℝ) < ((a' / 2 : ℝ≥0) : ℝ) := by push_cast; linarith
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀,
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hr')] with x hxs hxb
  obtain ⟨f, hf1, hf2⟩ := picard_exists_mem_closedBall hpl' hxb
  refine ⟨(extChartAt I x₀).symm ∘ f, by
    simp only [comp_apply]
    rw [show f 0 = extChartAt I x₀ x from hf1, PartialEquiv.left_inv _ hxs], fun t ht ↦ ?_⟩
  have htI : t ∈ Ioo (0 - ε') (0 + ε') := by rwa [zero_sub, zero_add]
  obtain ⟨hd, hm⟩ := hf2 t (Ioo_subset_Icc_self htI)
  let xₜ : M := (extChartAt I x₀).symm (f t)
  have h : HasDerivAt f (x := t) <| fderivWithin ℝ (extChartAt I x₀ ∘ (extChartAt I xₜ).symm)
      (range I) (extChartAt I xₜ xₜ) (v xₜ) := hd.hasDerivAt (Icc_mem_nhds htI.1 htI.2)
  rw [← tangentCoordChange_def] at h
  have hf3 : f t ∈ interior (extChartAt I x₀).target :=
    hball (Metric.closedBall_subset_ball ha'δ hm)
  have hf3' := mem_of_mem_of_subset hf3 interior_subset
  have hft1 := mem_preimage.mp <|
    mem_of_mem_of_subset hf3' (extChartAt I x₀).target_subset_preimage_source
  have hft2 := mem_extChartAt_source (I := I) xₜ
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' hf3').comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I x₀).symm) ∘ f) (v xₜ) t
  rw [← tangentCoordChange_self (I := I) (x := xₜ) (z := xₜ) (v := v xₜ) hft2,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
    mem_nhds_iff.mpr ⟨interior (extChartAt I x₀).target,
      subset_trans interior_subset (extChartAt_target_subset_range ..),
      isOpen_interior, hf3⟩
  rw [← (extChartAt I x₀).right_inv hf3']
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

/-- Near a compact set the integral curves exist for a uniform time. -/
theorem exists_uniform_time_of_isCompact [CompleteSpace E] [BoundarylessManifold I M]
    [IsManifold I 1 M] {v : Π x : M, TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {K : Set M}
    (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
  refine hK.induction_on (p := fun S ↦ ∃ ε > (0 : ℝ), ∀ x ∈ S, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-ε) ε)) ⟨1, one_pos, fun _ h ↦ h.elim⟩
    (fun S T hST ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun x hx ↦ h x (hST hx)⟩)
    (fun S T ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩ ↦ ⟨min ε ε', lt_min hε hε', fun x hx ↦ ?_⟩)
    (fun x _ ↦ ?_)
  · rcases hx with hx | hx
    · obtain ⟨γ, h0, hγ⟩ := h x hx
      exact ⟨γ, h0, hγ.mono (Ioo_subset_Ioo (by simp) (min_le_left _ _))⟩
    · obtain ⟨γ, h0, hγ⟩ := h' x hx
      exact ⟨γ, h0, hγ.mono (Ioo_subset_Ioo (by simp) (min_le_right _ _))⟩
  · obtain ⟨ε, hε, h⟩ := exists_uniform_time (hv.contMDiffAt (x := x))
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, ε, hε, fun y hy ↦ hy⟩

/-- **A uniform time.** Let $K \subseteq M$ be compact. There is an $\varepsilon > 0$ with
$(-\varepsilon, \varepsilon) \times K \subseteq \mathcal{D}$.

In Lean: the manifold has no boundary and its model space is complete, for example of finite
dimension. $\mathcal{D}$ is `flowDomain I X`. The proof does not use the fundamental theorem on
flows, as the book does. Near each point the integral curves exist for a uniform time, by
Mathlib's Picard-Lindelöf theorem with the initial point in a ball (`exists_uniform_time`).
Finitely many of these neighbourhoods cover `K`, and the curves are smooth by
`contMDiffAt_of_isMIntegralCurveAt`, so their domains lie in the domains $J_p$. -/
@[book "lem:vff-uniform-time"]
theorem uniform_time [CompleteSpace E] [BoundarylessManifold I M] [IsManifold I ∞ M]
    {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) {K : Set M}
    (hK : IsCompact K) : ∃ ε > (0 : ℝ), Ioo (-ε) ε ×ˢ K ⊆ flowDomain I X := by
  obtain ⟨ε, hε, h⟩ := exists_uniform_time_of_isCompact (hX.of_le (by simp)) hK
  refine ⟨ε, hε, fun q ⟨ht, hx⟩ ↦ ?_⟩
  obtain ⟨γ, h0, hγ⟩ := h q.2 hx
  exact mem_maxDomain.mpr ⟨γ, _, ht, ⟨by linarith, hε⟩, h0,
    .of_isMIntegralCurveOn hX isOpen_Ioo ordConnected_Ioo hγ⟩

/-- **Theorem (compact support gives completeness).** A smooth vector field with compact support
is complete. In particular every smooth vector field on a compact manifold is complete.

In Lean: the manifold has no boundary, it is Hausdorff, and its model space is complete, for
example of finite dimension. The support of `X` is the closure of the set where `X` is not zero.
Near each point the integral curves exist for a uniform time, by Mathlib's Picard-Lindelöf theorem
`IsPicardLindelof.of_contDiffAt_one` with the initial point in a ball (`exists_uniform_time`). A
finite cover of the support gives one time for all points, since the constant curve is an
integral curve at the zeros of `X`. Then Mathlib's `exists_isMIntegralCurve_of_isMIntegralCurveOn`
gives the curves on all of `ℝ`, and they are smooth by `contMDiffAt_of_isMIntegralCurveAt`. -/
@[book "thm:vff-compact-complete"]
theorem compact_complete [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) :
    (IsCompact (closure {p | X p ≠ 0}) → IsCompleteVectorField I X) ∧
      (CompactSpace M → IsCompleteVectorField I X) := by
  have h1 : ContMDiff I I.tangent 1 (fun p ↦ (⟨p, X p⟩ : TangentBundle I M)) :=
    ContMDiff.of_le hX (by simp)
  have hsupp : IsCompact (closure {p | X p ≠ 0}) → IsCompleteVectorField I X := by
    intro hK
    obtain ⟨ε, hε, hloc⟩ := exists_uniform_time_of_isCompact h1 hK
    intro p
    obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn h1 hε (fun x ↦ by
      by_cases hx : X x = 0
      · exact ⟨fun _ ↦ x, rfl, (isMIntegralCurve_const hx).isMIntegralCurveOn _⟩
      · exact hloc x (subset_closure hx)) p
    exact ⟨γ, h0, isOpen_univ, ordConnected_univ,
      fun t _ ↦ (contMDiffAt_of_isMIntegralCurveAt hX.contMDiffAt
        (hγ.isMIntegralCurveAt t)).contMDiffWithinAt, hγ.isMIntegralCurveOn _⟩
  exact ⟨hsupp, fun _ ↦ hsupp isClosed_closure.isCompact⟩

end CompactComplete

/-! ### Kronecker flows -/

section Kronecker

open Function Real

/-- The point `x(u, v)` of the torus, as the point `(e^{iu}, e^{iv})` of `S¹ × S¹`. -/
noncomputable def torusParam (u v : ℝ) : Circle × Circle := (Circle.exp u, Circle.exp v)

/-- The field `∂/∂u + α ∂/∂v` on the torus. -/
noncomputable def kroneckerField (α : ℝ) (p : Circle × Circle) :
    TangentSpace ((𝓡 1).prod (𝓡 1)) p :=
  mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s ↦ p * torusParam s (α * s)) 0 (1 : ℝ)

/-- The curve `t ↦ x(u₀ + t, v₀ + α t)`. -/
noncomputable def kroneckerCurve (α u₀ v₀ t : ℝ) : Circle × Circle :=
  torusParam (u₀ + t) (v₀ + α * t)

theorem contMDiff_kroneckerCurve (α u₀ v₀ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (kroneckerCurve α u₀ v₀) :=
  (contMDiff_circleExp.comp (contDiff_const.add contDiff_id).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)

theorem kroneckerCurve_add (α u₀ v₀ t s : ℝ) :
    kroneckerCurve α u₀ v₀ t * torusParam s (α * s) = kroneckerCurve α u₀ v₀ (t + s) := by
  simp only [kroneckerCurve, torusParam, Prod.mk_mul_mk, ← Circle.exp_add]
  congr 2 <;> ring

/-- The velocity at `0` of `s ↦ γ (t + s)` is the velocity of `γ` at `t`. -/
theorem mfderiv_comp_add_left {γ h : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hh : h = γ ∘ (fun s : ℝ ↦ t + s)) :
    (mfderiv 𝓘(ℝ, ℝ) I h 0 (1 : ℝ) : E) = (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) := by
  subst hh
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ t + s) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + 0) := by rwa [add_zero]
  rw [(hγ'.hasMFDerivAt.comp 0 hs).mfderiv]
  change (mfderiv 𝓘(ℝ, ℝ) I γ (t + 0) (1 : ℝ) : E) = _
  rw [add_zero]

theorem kronecker_isIntegralCurve (α u₀ v₀ : ℝ) :
    IsIntegralCurve ((𝓡 1).prod (𝓡 1)) (kroneckerField α) (kroneckerCurve α u₀ v₀) univ := by
  refine ⟨isOpen_univ, ordConnected_univ, (contMDiff_kroneckerCurve α u₀ v₀).contMDiffOn,
    fun t _ ↦ ?_⟩
  let V := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (kroneckerCurve α u₀ v₀) t :=
    (contMDiff_kroneckerCurve α u₀ v₀).mdifferentiableAt (by simp)
  have hX : (kroneckerField α (kroneckerCurve α u₀ v₀ t) : V) =
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (kroneckerCurve α u₀ v₀) t (1 : ℝ) : V) :=
    mfderiv_comp_add_left hd (funext fun s ↦ kroneckerCurve_add α u₀ v₀ t s)
  refine hd.hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv ?_
  rw [hX]
  refine ContinuousLinearMap.ext_ring ?_
  exact (one_smul ℝ _).symm

theorem kronecker_periodic {α : ℝ} {a b : ℤ} (hb : 0 < b) (hα : α = a / b) (u₀ v₀ t : ℝ) :
    kroneckerCurve α u₀ v₀ (t + 2 * π * b) = kroneckerCurve α u₀ v₀ t := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [kroneckerCurve, torusParam, Prod.mk.injEq]
  constructor
  · rw [← add_assoc, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  · rw [show v₀ + α * (t + 2 * π * b) = v₀ + α * t + 2 * π * a by rw [hα]; field_simp; ring,
      Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

theorem kroneckerCurve_eq (α u₀ v₀ : ℝ) :
    kroneckerCurve α u₀ v₀ =
      (fun q ↦ torusParam u₀ v₀ * q) ∘ denseLine α ∘ (fun t ↦ t / (2 * π)) := by
  ext1 t
  have hπ : (2 * π) ≠ 0 := by positivity
  simp only [kroneckerCurve, torusParam, denseLine, comp_apply, Prod.mk_mul_mk, ← Circle.exp_add]
  congr 2 <;> field_simp

/-- **Proposition (Kronecker flows).** Let $\alpha \in \mathbb{R}$, and let
$X = \partial/\partial u + \alpha \, \partial/\partial v$ on the torus $T^2$ of @eq:smf-torus.
The maximal integral curve through $\mathbf{x}(u_0, v_0)$ is
$$ \gamma(t) = \mathbf{x}(u_0 + t, \ v_0 + \alpha t) , \qquad t \in \mathbb{R} . $$
1. If $\alpha = a/b$ with integers $a$ and $b > 0$, then $\gamma(t + 2\pi b) = \gamma(t)$ for all
   $t$, and the image of $\gamma$ is a closed curve.
2. If $\alpha$ is irrational, then $\gamma$ is one to one, and its image is dense in $T^2$.

In Lean: the torus is `Circle × Circle`, and the point $\mathbf{x}(u, v)$ is
`torusParam u v = (e^{iu}, e^{iv})`. The field `kroneckerField α` is the velocity at `0` of
`s ↦ p * torusParam s (α s)`, which is $\partial/\partial u + \alpha \, \partial/\partial v$ in
these coordinates. The curve `kroneckerCurve α u₀ v₀` is an integral curve on all of `ℝ`, so it is
the maximal one, and it starts at `torusParam u₀ v₀`. Part 1 gives the period `2πb`, and part 2
the injectivity and the dense range.

Partial: The torus is `S¹ × S¹`, not the surface of revolution of @eq:smf-torus in `ℝ³`; the two
are diffeomorphic, but this is not proved here. In part 1 the image is not shown to be a closed
curve beyond the period. -/
@[book "prop:vff-kronecker"]
theorem kronecker {α : ℝ} (u₀ v₀ : ℝ) :
    (IsIntegralCurve ((𝓡 1).prod (𝓡 1)) (kroneckerField α) (kroneckerCurve α u₀ v₀) univ ∧
      kroneckerCurve α u₀ v₀ 0 = torusParam u₀ v₀) ∧
    (∀ a b : ℤ, 0 < b → α = a / b →
      ∀ t, kroneckerCurve α u₀ v₀ (t + 2 * π * b) = kroneckerCurve α u₀ v₀ t) ∧
    (Irrational α → Injective (kroneckerCurve α u₀ v₀) ∧ DenseRange (kroneckerCurve α u₀ v₀)) := by
  refine ⟨⟨kronecker_isIntegralCurve α u₀ v₀, by simp [kroneckerCurve]⟩,
    fun a b hb hα t ↦ kronecker_periodic hb hα u₀ v₀ t, fun hα ↦ ⟨?_, ?_⟩⟩
  · have hπ : (2 * π) ≠ 0 := by positivity
    rw [kroneckerCurve_eq]
    exact (mul_right_injective _).comp ((denseLine_injective hα).comp
      fun s t hst ↦ by simpa [hπ] using hst)
  · rw [kroneckerCurve_eq]
    have hs : Surjective fun t : ℝ ↦ t / (2 * π) := fun s ↦ ⟨s * (2 * π), by field_simp⟩
    exact (mul_left_surjective _ |>.denseRange).comp
      ((denseRange_denseLine hα).comp hs.denseRange (contMDiff_denseLine α).continuous)
      (by fun_prop)

end Kronecker

/-! ### Related fields and the pushforward -/

/-- **Related fields.** Let $F \colon M \to N$ be smooth, and let $X$ and $Y$ be smooth vector
fields on $M$ and $N$. Then $X$ and $Y$ are related by $F$, or $F$-related, when
$dF_p(X_p) = Y_{F(p)}$ for all $p \in M$.

In Lean: the differential is Mathlib's `mfderiv I I' F p`. -/
@[book "def:vff-related"]
def AreRelated (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (F : M → M')
    (X : Π p : M, TangentSpace I p) (Y : Π q : M', TangentSpace I' q) : Prop :=
  ∀ p : M, mfderiv I I' F p (X p) = Y (F p)

/-- **Pushforward.** Let $F \colon M \to N$ be a diffeomorphism and $X$ a smooth vector field on
$M$. The pushforward of $X$ by $F$ is the field $F_*X$ on $N$ with
$(F_*X)_q = dF_{F^{-1}(q)}(X_{F^{-1}(q)})$.

In Lean: the formula itself, with Mathlib's diffeomorphism `F : M ≃ₘ^∞⟮I, I'⟯ M'` and its inverse
`F.symm`. Mathlib's `VectorField.mpullback` by `F.symm` gives the same field. -/
@[book "def:vff-pushforward"]
noncomputable def pushforward (F : M ≃ₘ^∞⟮I, I'⟯ M') (X : Π p : M, TangentSpace I p) :
    Π q : M', TangentSpace I' q :=
  fun q ↦ mfderiv I I' F (F.symm q) (X (F.symm q))

/-! ### Fields on odd spheres -/

/-- The field $X(x_1, x_2, \dots, x_{2n-1}, x_{2n}) = (-x_2, x_1, \dots, -x_{2n}, x_{2n-1})$ of
$\mathbb{R}^{2n}$. The coordinates are indexed by `Fin n × Fin 2`: the index `(k, 0)` is the
coordinate $x_{2k+1}$ and `(k, 1)` is $x_{2k+2}$. -/
noncomputable def oddSphereField (n : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin 2)) :
    EuclideanSpace ℝ (Fin n × Fin 2) :=
  WithLp.toLp 2 fun i => if i.2 = 0 then -x (i.1, 1) else x (i.1, 0)

/-- **Odd spheres.** On $S^{2n - 1} \subseteq \mathbb{R}^{2n}$ the field
$X(x_1, x_2, \dots, x_{2n - 1}, x_{2n}) = (-x_2, x_1, \dots, -x_{2n}, x_{2n - 1})$ is a smooth
vector field with $\lVert X(p) \rVert = 1$ at each point. In particular it has no zero.

In Lean: `oddSphereField n` is a smooth map from $\mathbb{R}^{2n}$ to itself. At each point `p`
of the unit sphere, `X p` is orthogonal to `p`, so it is tangent to the sphere, and it has the
norm `1`.

Partial: The field is a map of the ambient space that is tangent to the sphere. Its form as a
section of the tangent bundle of Mathlib's sphere is left out. -/
@[book "prop:vff-odd-spheres"]
theorem oddSphereField_spec (n : ℕ) :
    ContDiff ℝ ∞ (oddSphereField n) ∧
      ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1,
        inner ℝ (oddSphereField n p) p = 0 ∧ ‖oddSphereField n p‖ = 1 ∧ oddSphereField n p ≠ 0 := by
  have h0 : ∀ (x : EuclideanSpace ℝ (Fin n × Fin 2)) (k : Fin n),
      oddSphereField n x (k, 0) = -x (k, 1) := fun x k => by simp [oddSphereField]
  have h1 : ∀ (x : EuclideanSpace ℝ (Fin n × Fin 2)) (k : Fin n),
      oddSphereField n x (k, 1) = x (k, 0) := fun x k => by simp [oddSphereField]
  have hnorm : ∀ p, ‖oddSphereField n p‖ = ‖p‖ := by
    intro p
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, h0, h1, norm_neg]
    exact Finset.sum_congr rfl fun k _ => add_comm _ _
  refine ⟨(contDiff_piLp 2).2 fun i => ?_, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · by_cases hj : i.2 = 0
    · simp only [oddSphereField, PiLp.toLp_apply, hj, ↓reduceIte]
      exact (contDiff_piLp_apply 2).neg
    · simp only [oddSphereField, PiLp.toLp_apply, hj, ↓reduceIte]
      exact contDiff_piLp_apply 2
  · simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h0, h1,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_eq_zero fun k _ => by ring
  · rw [hnorm, mem_sphere_zero_iff_norm.1 hp]
  · rw [← norm_ne_zero_iff, hnorm, mem_sphere_zero_iff_norm.1 hp]
    exact one_ne_zero

/-! ### Cutting off a field -/

/-- **Cutting off a field.** Let $F \colon W \to \mathbb{R}^n$ be smooth on an open set
$W \subseteq \mathbb{R}^n$, and let $\bar{B}$ be a closed ball in $W$. There is a smooth map
$\tilde{F} \colon \mathbb{R}^n \to \mathbb{R}^n$ that equals $F$ on $\bar{B}$, vanishes outside a
compact subset of $W$, and is Lipschitz on $\mathbb{R}^n$.

In Lean: `F` is a map on all of $\mathbb{R}^n$ that is smooth on `W`. The map $\tilde{F}$ is
`χ • F` for a smooth bump function `χ` that is `1` on the ball and vanishes outside a slightly
larger closed ball in `W`. A smooth map with compact support is Lipschitz, by Mathlib's
`ContDiff.lipschitzWith_of_hasCompactSupport`. -/
@[book "lem:vff-cutoff"]
theorem exists_cutoff_field {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ ∞ F W)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hB : Metric.closedBall c r ⊆ W) :
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ G ∧
      EqOn G F (Metric.closedBall c r) ∧ (∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, G x = 0) ∧
      ∃ C, LipschitzWith C G := by
  rcases lt_or_ge r 0 with hr | hr
  · refine ⟨0, contDiff_const, fun x hx => ?_,
      ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, 0, LipschitzWith.const 0⟩
    rw [Metric.closedBall_eq_empty.2 hr] at hx
    exact absurd hx (notMem_empty x)
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open hW hB
  rw [cthickening_closedBall hδ.le hr] at hδW
  let χ : ContDiffBump c := ⟨r + δ / 3, r + 2 * δ / 3, by positivity, by linarith⟩
  have hK : Metric.closedBall c χ.rOut ⊆ W :=
    (Metric.closedBall_subset_closedBall (show r + 2 * δ / 3 ≤ δ + r by linarith)).trans hδW
  let G := fun x => χ x • F x
  have hG0 : ∀ x ∉ Metric.closedBall c χ.rOut, G x = 0 := fun x hx => by
    rw [← χ.tsupport_eq] at hx
    simp only [G, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hGc : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · exact χ.contDiffAt.smul (hF.contDiffAt (hW.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h => hx (hK h)
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      simp only [G, hy, Pi.zero_apply, zero_smul]
  refine ⟨G, hGc, fun x hx => ?_, ⟨_, isCompact_closedBall c χ.rOut, hK, hG0⟩,
    hGc.lipschitzWith_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall _ _) hG0) (by simp)⟩
  have hx' : x ∈ Metric.closedBall c χ.rIn :=
    Metric.closedBall_subset_closedBall (show r ≤ r + δ / 3 by linarith) hx
  simp only [G, χ.one_of_mem_closedBall hx', one_smul]

/-! ### The Lie bracket -/

/-- The derivative `X f` of a function `f` along a vector field `X`, given at `p` by
$df_p(X_p)$. -/
noncomputable def derivAlong (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p)
    (f : M → ℝ) : M → ℝ :=
  fun p ↦ mfderiv I 𝓘(ℝ, ℝ) f p (X p)

/-- **Lie bracket.** Let $X$ and $Y$ be smooth vector fields on $M$. Their Lie bracket $[X, Y]$ is
the operator on $C^\infty(M)$ given by $[X, Y] f = X(Yf) - Y(Xf)$.

In Lean: the operator itself, with the derivative `X f` along a field given by `derivAlong`. The
vector field that acts by this operator is Mathlib's `VectorField.mlieBracket I X Y`, which is
defined in charts. -/
@[book "def:vff-lie-bracket"]
noncomputable def lieBracketOp (I : ModelWithCorners ℝ E H) (X Y : Π p : M, TangentSpace I p)
    (f : M → ℝ) : M → ℝ :=
  derivAlong I X (derivAlong I Y f) - derivAlong I Y (derivAlong I X f)

/-- **Properties of the bracket.** For smooth vector fields $X$, $Y$, $Z$ on $M$:
1. The bracket is bilinear over $\mathbb{R}$, and $[Y, X] = -[X, Y]$.
2. The Jacobi identity holds: $[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0$.

In Lean: the bracket is Mathlib's `VectorField.mlieBracket I`. The bilinearity is in the form of
the rules for sums and for constant multiples in each slot. The Jacobi identity comes from
Mathlib's `leibniz_identity_mlieBracket` and the antisymmetry.

Partial: The formula for `[fX, gY]` of part 3 and the rule for `F`-related fields of part 4 are
left out. The link of `mlieBracket` with the operator `X(Yf) - Y(Xf)` of `lieBracketOp` is not
proved here. -/
@[book "thm:vff-bracket-jacobi"]
theorem bracket_jacobi [CompleteSpace E] [IsManifold I ∞ M]
    {X X' Y Y' Z : Π p : M, TangentSpace I p}
    (hX : IsSmoothVectorField I X) (hX' : IsSmoothVectorField I X')
    (hY : IsSmoothVectorField I Y) (hY' : IsSmoothVectorField I Y')
    (hZ : IsSmoothVectorField I Z) (c : ℝ) :
    VectorField.mlieBracket I (X + X') Y =
      VectorField.mlieBracket I X Y + VectorField.mlieBracket I X' Y ∧
    VectorField.mlieBracket I X (Y + Y') =
      VectorField.mlieBracket I X Y + VectorField.mlieBracket I X Y' ∧
    VectorField.mlieBracket I (c • X) Y = c • VectorField.mlieBracket I X Y ∧
    VectorField.mlieBracket I X (c • Y) = c • VectorField.mlieBracket I X Y ∧
    VectorField.mlieBracket I Y X = -VectorField.mlieBracket I X Y ∧
    VectorField.mlieBracket I X (VectorField.mlieBracket I Y Z) +
      VectorField.mlieBracket I Y (VectorField.mlieBracket I Z X) +
      VectorField.mlieBracket I Z (VectorField.mlieBracket I X Y) = 0 := by
  have d : ∀ {V : Π p : M, TangentSpace I p}, IsSmoothVectorField I V → ∀ p : M,
      MDifferentiableAt I I.tangent (fun q ↦ (⟨q, V q⟩ : TangentBundle I M)) p :=
    fun hV _ ↦ (ContMDiff.contMDiffAt hV).mdifferentiableAt (by simp)
  refine ⟨funext fun p ↦ VectorField.mlieBracket_add_left (d hX p) (d hX' p),
    funext fun p ↦ VectorField.mlieBracket_add_right (d hY p) (d hY' p),
    funext fun p ↦ VectorField.mlieBracket_const_smul_left (d hX p),
    funext fun p ↦ VectorField.mlieBracket_const_smul_right (d hY p),
    VectorField.mlieBracket_swap, ?_⟩
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by simp
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) ENat.coe_top_add_one.le
  have hXZ : ContMDiff I I.tangent ∞
      (fun q ↦ (⟨q, VectorField.mlieBracket I X Z q⟩ : TangentBundle I M)) := fun p ↦
    ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) (ContMDiff.contMDiffAt hX)
      (ContMDiff.contMDiffAt hZ) (by simp)
  have hL := VectorField.leibniz_identity_mlieBracket (ContMDiff.of_le hX h2)
    (ContMDiff.of_le hY h2) (ContMDiff.of_le hZ h2)
  funext p
  have hYZX : VectorField.mlieBracket I Y (VectorField.mlieBracket I Z X) p =
      -VectorField.mlieBracket I Y (VectorField.mlieBracket I X Z) p := by
    rw [VectorField.mlieBracket_swap (V := Z), ← neg_one_smul ℝ (VectorField.mlieBracket I X Z),
      VectorField.mlieBracket_const_smul_right (d hXZ p), neg_one_smul]
  have hZXY : VectorField.mlieBracket I Z (VectorField.mlieBracket I X Y) p =
      -VectorField.mlieBracket I (VectorField.mlieBracket I X Y) Z p :=
    VectorField.mlieBracket_swap_apply
  have hLp := congrFun hL p
  simp only [Pi.add_apply] at hLp ⊢
  rw [hYZX, hZXY, hLp, Pi.zero_apply]
  abel

/-! ### Fields acting on functions -/

section OnFunctions

open Function

/-- **Lemma (related fields on functions).** $X$ and $Y$ are $F$-related exactly when
$X(f \circ F) = (Yf) \circ F$ for each $f \in C^\infty(N)$.

In Lean: `F` is smooth, the target `M'` is Hausdorff and its model space has finite dimension, so
that there are smooth bump functions. The derivative `X f` along a field is `derivAlong I X f`. -/
@[book "lem:vff-related-functions"]
theorem related_functions [FiniteDimensional ℝ E'] [T2Space M'] [IsManifold I ∞ M]
    [IsManifold I' ∞ M'] {F : M → M'} (hF : ContMDiff I I' ∞ F)
    (X : Π p : M, TangentSpace I p) (Y : Π q : M', TangentSpace I' q) :
    AreRelated I I' F X Y ↔ ∀ f : M' → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) ∞ f →
      derivAlong I X (f ∘ F) = derivAlong I' Y f ∘ F := by
  have chain : ∀ f : M' → ℝ, ContMDiff I' 𝓘(ℝ, ℝ) ∞ f → ∀ p,
      derivAlong I X (f ∘ F) p = mfderiv I' 𝓘(ℝ, ℝ) f (F p) (mfderiv I I' F p (X p)) := by
    intro f hf p
    simp only [derivAlong]
    rw [mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))]
    rfl
  constructor
  · intro hXY f hf
    ext p
    rw [chain f hf p, hXY p]
    rfl
  · intro h p
    set c := F p
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) (V := E')).2 fun ℓ ↦ ?_
    obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction I' c) := inferInstance
    set f : M' → ℝ := fun x ↦ φ x • ℓ (extChartAt I' c x)
    have hf : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f :=
      φ.contMDiff_smul (ℓ.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
    have hfe : f =ᶠ[𝓝 c] ℓ ∘ extChartAt I' c := by
      filter_upwards [φ.eventuallyEq_one] with x hx
      simp only [f, hx, Pi.one_apply, one_smul]
      rfl
    have hd : mfderiv I' 𝓘(ℝ, ℝ) f c = ℓ := by
      rw [hfe.mfderiv_eq, mfderiv_comp c ℓ.mdifferentiableAt
        (mdifferentiableAt_extChartAt (mem_chart_source H' c)), mfderiv_extChartAt_self,
        mfderiv_eq_fderiv, ℓ.fderiv]
      rfl
    have := congrFun (h f hf) p
    rw [chain f hf p, comp_apply] at this
    simp only [derivAlong] at this
    rw [hd] at this
    exact this

/-- **Proposition (fields are derivations).** Let $X$ be a smooth vector field on $M$.
1. For $f \in C^\infty(M)$, the function $Xf$ is smooth. The map $f \mapsto Xf$ is linear on
   $C^\infty(M)$ and obeys $X(fg) = f \, Xg + g \, Xf$.
2. Conversely, let $D \colon C^\infty(M) \to C^\infty(M)$ be linear with
   $D(fg) = f \, Dg + g \, Df$. Then there is exactly one smooth vector field $X$ with $Xf = Df$
   for each $f$.

In Lean: the function $Xf$ is `derivAlong I X f`. Part 1 gives the smoothness of `X f`, the
linearity as the rule for `a • f + b • g`, and the Leibniz rule.

Partial: Part 2, that each derivation of $C^\infty(M)$ comes from exactly one smooth vector
field, is left out. -/
@[book "prop:vff-derivation"]
theorem fields_derivations [IsManifold I ∞ M] {X : Π p : M, TangentSpace I p}
    (hX : IsSmoothVectorField I X) :
    (∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ (derivAlong I X f)) ∧
    (∀ f g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ g → ∀ a b : ℝ,
      derivAlong I X (a • f + b • g) = a • derivAlong I X f + b • derivAlong I X g) ∧
    (∀ f g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → ContMDiff I 𝓘(ℝ, ℝ) ∞ g →
      derivAlong I X (f * g) = f * derivAlong I X g + g * derivAlong I X f) := by
  refine ⟨fun f hf ↦ ?_, fun f g hf hg a b ↦ ?_, fun f g hf hg ↦ ?_⟩
  · have h1 := ((contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ))).comp
      ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hX))
    have h2 := contDiff_snd.contMDiff.comp ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).contMDiff.comp h1)
    convert h2 using 1
    funext p
    rfl
  · ext p
    have hfp := (hf.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    have hgp := (hg.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    simp only [derivAlong, ((hfp.const_smul a).add (hgp.const_smul b)).mfderiv]
    rfl
  · ext p
    have hfp := (hf.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    have hgp := (hg.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    simp only [derivAlong, (hfp.mul hgp).mfderiv]
    rfl

end OnFunctions

/-! ### The bracket in coordinates and the rotation fields -/

/-- **The bracket in coordinates.** In a chart $(x^i)$ with
$X = \sum_j X^j \, \partial/\partial x^j$ and $Y = \sum_j Y^j \, \partial/\partial x^j$,
$[X, Y] = \sum_{i=1}^n \sum_{j=1}^n \big( X^j \, \partial Y^i/\partial x^j - Y^j \, \partial
X^i/\partial x^j \big) \, \partial/\partial x^i$. For fields on an open set of $\mathbb{R}^n$,
written as maps into $\mathbb{R}^n$, this is $[X, Y] = DY \, X - DX \, Y$.

In Lean: the fields `X` and `Y` are maps of the model space `E` into itself, and `f` is of
class `C²` at `x`. The operator `X(Yf) - Y(Xf)` of `lieBracketOp` at `x` is the derivative of `f`
along Mathlib's `VectorField.lieBracket ℝ X Y`, and this field is `DY X - DX Y`. Mathlib's
`VectorField.fderiv_apply_lieBracket` gives the first part. Only the values near `x` enter, so
the statement also holds for fields on an open set.

Partial: The formula in a chart of a manifold is left out. -/
@[book "prop:vff-bracket-coordinates"]
theorem lieBracketOp_eq_fderiv {X Y : E → E} {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    lieBracketOp 𝓘(ℝ, E) X Y f x = fderiv ℝ f x (VectorField.lieBracket ℝ X Y x) ∧
      VectorField.lieBracket ℝ X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  have hm : ∀ (g : E → ℝ) (p w : E), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g p w = fderiv ℝ g p w :=
    fun g p w => by
      rw [mfderiv_eq_fderiv]
      rfl
  have hd : ∀ (Z : E → E) (g : E → ℝ), derivAlong 𝓘(ℝ, E) Z g = fun y => fderiv ℝ g y (Z y) :=
    fun Z g => funext fun y => hm g y (Z y)
  refine ⟨?_, rfl⟩
  rw [VectorField.fderiv_apply_lieBracket hf (by simp) hX hY]
  simp only [lieBracketOp, Pi.sub_apply, hd]

/-- The rotation field $V_{\mathbf{a}}(\mathbf{x}) = \mathbf{a} \times \mathbf{x}$ of
$\mathbb{R}^3$. -/
def rotationField (a : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  a ⨯₃ x

theorem fderiv_rotationField (a x : Fin 3 → ℝ) :
    fderiv ℝ (rotationField a) x = LinearMap.toContinuousLinearMap (crossProduct a) :=
  (LinearMap.toContinuousLinearMap (crossProduct a)).fderiv

theorem lieBracket_rotationField_eq (a b : Fin 3 → ℝ) :
    VectorField.lieBracket ℝ (rotationField a) (rotationField b) = -rotationField (a ⨯₃ b) := by
  funext x
  simp only [VectorField.lieBracket_eq, fderiv_rotationField, LinearMap.coe_toContinuousLinearMap',
    Pi.neg_apply, rotationField]
  rw [leibniz_cross, ← cross_anticomm a b, map_neg, LinearMap.neg_apply]
  abel

/-- **Brackets of rotation fields.** For $\mathbf{a}, \mathbf{b} \in \mathbb{R}^3$,
$[V_{\mathbf{a}}, V_{\mathbf{b}}] = -V_{\mathbf{a} \times \mathbf{b}}$ on $\mathbb{R}^3$ and on
$S^2$. In particular $[L_x, L_y] = -L_z$, $[L_y, L_z] = -L_x$ and $[L_z, L_x] = -L_y$.

In Lean: `rotationField a` is $V_{\mathbf{a}}$, and the bracket of fields on $\mathbb{R}^3$ is
Mathlib's `VectorField.lieBracket ℝ`, which is $DY \, X - DX \, Y$ as in
`lieBracketOp_eq_fderiv`. The fields $L_x$, $L_y$, $L_z$ are $V_{\mathbf{e}_1}$, $V_{\mathbf{e}_2}$,
$V_{\mathbf{e}_3}$. The proof uses the identity of Leibniz for the cross product.

Partial: The bracket on $S^2$ is left out. -/
@[book "prop:vff-rotation-brackets"]
theorem lieBracket_rotationField (a b : Fin 3 → ℝ) :
    VectorField.lieBracket ℝ (rotationField a) (rotationField b) = -rotationField (a ⨯₃ b) ∧
      VectorField.lieBracket ℝ (rotationField ![1, 0, 0]) (rotationField ![0, 1, 0]) =
        -rotationField ![0, 0, 1] ∧
      VectorField.lieBracket ℝ (rotationField ![0, 1, 0]) (rotationField ![0, 0, 1]) =
        -rotationField ![1, 0, 0] ∧
      VectorField.lieBracket ℝ (rotationField ![0, 0, 1]) (rotationField ![1, 0, 0]) =
        -rotationField ![0, 1, 0] := by
  refine ⟨lieBracket_rotationField_eq a b, ?_, ?_, ?_⟩ <;>
  · rw [lieBracket_rotationField_eq]
    congr 2
    ext i
    fin_cases i <;> simp [cross_apply]

end Math3.G4
