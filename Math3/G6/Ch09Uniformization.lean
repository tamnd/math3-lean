/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Topology.Covering.Basic
import Mathlib.Data.EReal.Basic
import Math3.N5.Ch04IntegralFormula
import Math3.N5.Ch09Conformal
import Math3.Core

/-!
# Uniformization

This file states the parts of the chapter on uniformization that are definitions on a Riemann
surface or facts about the models. The plane and the disc are simply connected, no holomorphic
injection maps the plane into the disc, and the Cayley map takes the upper half plane
injectively and holomorphically into the disc. Closed coordinate discs, the harmonic extension
`u_B` of the boundary values by the Poisson kernel, subharmonic functions and their closure
under maxima, sums, positive multiples and harmonic shifts, Perron families with their
envelope, Green's functions, hyperbolic surfaces, conformal metrics and their curvature are
defined. The hyperbolic distance on `ℍ` is computed by the formula of the book and agrees with
the distance of Mathlib.

Not stated here: the maximum principle for subharmonic functions, the Poisson modification
lemma, Perron's theorem, the exhaustion by domains and the potential lemma, the discrete Perron
method, Green's function of the disc and its absence on compact surfaces, the Liouville lemma
and the existence theorem for Green's functions, the uniformization theorem, the dipole
functions, the lifted structure on coverings and the quotients of the models with their list,
the hyperbolic metric with its curvature and area, the metric of curvature `-1` on quotients,
and Picard's theorem. Mathlib has no Harnack principle, no integration on manifolds, no
complex structure on `P¹` and no area measure on `ℍ`, and these results rest on them. Part 3
of the proposition on the models and the statements about `P¹` are left out for the same
reason.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G6

open Complex Metric Set Filter Topology InnerProductSpace
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane

section Models

/-- **Proposition (the models), in part.** 1. `P¹`, `C` and `D` are simply connected, and no
two of them are biholomorphic. 2. The upper half plane `H = {Im z > 0}` is biholomorphic to `D`
by `z ↦ (z - i)/(z + i)`. 3. Each automorphism of `P¹` has a fixed point. The automorphisms of
`C` without a fixed point are the translations `z ↦ z + b` with `b ≠ 0`.

In Lean: `C` and `D` are simply connected, and no holomorphic injection of `C` takes its values
in `D`, so `C` and `D` are not biholomorphic. The Cayley map `z ↦ (z - i)/(z + i)` of N5 is
holomorphic and injective on `H` and maps `H` into `D`; that it is onto `D` is not stated.
The statements about `P¹` and part 3 are not stated, since Mathlib has no complex structure on
`P¹`. -/
@[book "prop:unfm-models"]
theorem models_book :
    SimplyConnectedSpace ℂ ∧ SimplyConnectedSpace (ball (0 : ℂ) 1) ∧
      (¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Function.Injective f ∧ ∀ z, f z ∈ ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ Math3.N5.cayleyBook {z | 0 < z.im} ∧
      InjOn Math3.N5.cayleyBook {z | 0 < z.im} ∧
      MapsTo Math3.N5.cayleyBook {z | 0 < z.im} (ball 0 1) := by
  have hc : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have hne : ∀ z : ℂ, 0 < z.im → z + I ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at this
    linarith
  refine ⟨inferInstance, inferInstance, ?_, fun z hz => ?_, fun z hz w hw h => ?_,
    fun z hz => mem_ball_zero_iff.2 (Math3.N5.cayley_upper_half_plane hz).1⟩
  · rintro ⟨f, hf, hinj, hball⟩
    have hb : ∀ z, ‖f z‖ ≤ 1 := fun z => (mem_ball_zero_iff.1 (hball z)).le
    exact zero_ne_one (hinj (Math3.N5.liouville hf hb 0 1))
  · have hd : DifferentiableAt ℂ (fun w : ℂ => (w - I) / (w + I)) z := by
      fun_prop (disch := exact hne z hz)
    exact hd.differentiableWithinAt
  · have hz' := hne z hz
    have hw' := hne w hw
    simp only [Math3.N5.cayleyBook] at h
    rw [div_eq_div_iff hz' hw'] at h
    have h2 : (2 * I) * (z - w) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))

end Models

section Subharmonic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A closed coordinate disc of `W`: a chart `e` of the complex structure of `X` whose target
contains the closed disc `|w - c| ≤ ρ`, which `e⁻¹` maps into `W`. The disc of `X` is
`B = e⁻¹ {|w - c| ≤ ρ}`. -/
def IsCoordDiscBook (W : Set X) (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ 0 < ρ ∧ closedBall c ρ ⊆ e.target ∧
    e.symm '' closedBall c ρ ⊆ W

/-- The function `u_B` in the coordinate `w` of the disc: the Poisson integral over the circle
`|w - c| = ρ` of the values of `u`. -/
noncomputable def discMeanBook (u : X → ℝ) (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ)
    (w : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel c w • (u ∘ e.symm)) c ρ

/-- A function is harmonic on `W` when it is harmonic in each chart of the complex structure
at the points of `W`. -/
def IsHarmonicOnBook (h : X → ℝ) (W : Set X) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∀ x ∈ e.source ∩ W, HarmonicAt (h ∘ e.symm) (e x)

/-- **Definition (subharmonic function).** Let `W ⊆ X` be open. A subharmonic function on a
Riemann surface is a continuous function `u : W → ℝ` with `u ≤ u_B` on `B` for each closed
coordinate disc `B ⊂ W`.

In Lean: `u` is a function on `X` that is continuous on `W`, and `u ≤ u_B` is asked at the
points `e⁻¹ w` with `|w - c| < ρ`; on the boundary circle `u_B = u` by definition. Here `u_B`
is `discMeanBook`, the average of `u` over the circle against the Poisson kernel
`(|z - c|² - |w - c|²)/|z - w|²` of Mathlib, which is N5's `poissonIntegralBook` moved to the
disc `|w - c| ≤ ρ`. The definition is made for any set `W`; the book takes `W` open. -/
@[book "def:unfm-subharmonic"]
def IsSubharmonicOnBook (u : X → ℝ) (W : Set X) : Prop :=
  ContinuousOn u W ∧ ∀ (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ), IsCoordDiscBook W e c ρ →
    ∀ w ∈ ball c ρ, u (e.symm w) ≤ discMeanBook u e c ρ w

theorem continuousOn_poissonKernelBook {c w : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ) :
    ContinuousOn (poissonKernel c w) (sphere c |ρ|) := by
  have hn : Continuous fun z : ℂ => ‖z - c‖ ^ 2 - ‖w - c‖ ^ 2 :=
    ((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const
  have hd : Continuous fun z : ℂ => ‖(z - c) - (w - c)‖ ^ 2 :=
    ((continuous_id.sub continuous_const).sub continuous_const).norm.pow 2
  have hne : ∀ z ∈ sphere c |ρ|, ‖(z - c) - (w - c)‖ ^ 2 ≠ 0 := by
    intro z hz
    rw [sub_sub_sub_cancel_right]
    refine pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 ?_))
    rintro rfl
    have h1 : dist z c < ρ := hw
    have h2 : dist z c = |ρ| := hz
    have h3 : ρ ≤ |ρ| := le_abs_self ρ
    linarith
  exact (hn.continuousOn.div hd.continuousOn hne).congr fun z _ => poissonKernel_def c w z

theorem poissonKernel_nonnegBook {c w z : ℂ} {ρ : ℝ} (hw : w ∈ ball c ρ)
    (hz : z ∈ sphere c |ρ|) : 0 ≤ poissonKernel c w z := by
  rw [poissonKernel_def]
  refine div_nonneg ?_ (sq_nonneg _)
  have h1 : ‖z - c‖ = |ρ| := by
    rw [← dist_eq_norm]
    exact hz
  have h2 : ‖w - c‖ < ρ := by
    rw [← dist_eq_norm]
    exact hw
  have h3 := norm_nonneg (w - c)
  rw [h1, sq_abs]
  nlinarith

theorem circleIntegrable_discBook {u : X → ℝ} {W : Set X} {e : OpenPartialHomeomorph X ℂ}
    {c w : ℂ} {ρ : ℝ} (hu : ContinuousOn u W) (hB : IsCoordDiscBook W e c ρ)
    (hw : w ∈ ball c ρ) : CircleIntegrable (poissonKernel c w • (u ∘ e.symm)) c ρ := by
  obtain ⟨-, hρ, hT, hW⟩ := hB
  have hS : sphere c |ρ| ⊆ closedBall c ρ := by
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall
  have h1 : ContinuousOn (u ∘ e.symm) (sphere c |ρ|) :=
    hu.comp (e.continuousOn_symm.mono (hS.trans hT)) fun z hz => hW ⟨z, hS hz, rfl⟩
  exact ContinuousOn.circleIntegrable' ((continuousOn_poissonKernelBook hw).smul h1)

theorem discMeanBook_mono {u v : X → ℝ} {W : Set X} {e : OpenPartialHomeomorph X ℂ}
    {c w : ℂ} {ρ : ℝ} (hu : ContinuousOn u W) (hv : ContinuousOn v W)
    (hB : IsCoordDiscBook W e c ρ) (hw : w ∈ ball c ρ) (huv : ∀ x, u x ≤ v x) :
    discMeanBook u e c ρ w ≤ discMeanBook v e c ρ w := by
  unfold discMeanBook
  refine Real.circleAverage_mono (circleIntegrable_discBook hu hB hw)
    (circleIntegrable_discBook hv hB hw) fun z hz => ?_
  change poissonKernel c w z * u (e.symm z) ≤ poissonKernel c w z * v (e.symm z)
  exact mul_le_mul_of_nonneg_left (huv _) (poissonKernel_nonnegBook hw hz)

theorem discMeanBook_add {u v : X → ℝ} {W : Set X} {e : OpenPartialHomeomorph X ℂ}
    {c w : ℂ} {ρ : ℝ} (hu : ContinuousOn u W) (hv : ContinuousOn v W)
    (hB : IsCoordDiscBook W e c ρ) (hw : w ∈ ball c ρ) :
    discMeanBook (u + v) e c ρ w = discMeanBook u e c ρ w + discMeanBook v e c ρ w := by
  have hsplit : poissonKernel c w • ((u + v) ∘ e.symm) =
      poissonKernel c w • (u ∘ e.symm) + poissonKernel c w • (v ∘ e.symm) := by
    funext z
    change poissonKernel c w z * (u (e.symm z) + v (e.symm z)) =
      poissonKernel c w z * u (e.symm z) + poissonKernel c w z * v (e.symm z)
    ring
  unfold discMeanBook
  rw [hsplit]
  exact Real.circleAverage_add (circleIntegrable_discBook hu hB hw)
    (circleIntegrable_discBook hv hB hw)

omit [ChartedSpace ℂ X] in
theorem discMeanBook_smul (a : ℝ) (u : X → ℝ) (e : OpenPartialHomeomorph X ℂ) (c w : ℂ)
    (ρ : ℝ) : discMeanBook (a • u) e c ρ w = a * discMeanBook u e c ρ w := by
  have hsplit : poissonKernel c w • ((a • u) ∘ e.symm) =
      a • (poissonKernel c w • (u ∘ e.symm)) := by
    funext z
    change poissonKernel c w z * (a * u (e.symm z)) = a * (poissonKernel c w z * u (e.symm z))
    ring
  unfold discMeanBook
  rw [hsplit, Real.circleAverage_smul, smul_eq_mul]

theorem discMeanBook_harmonic {h : X → ℝ} {W : Set X} {e : OpenPartialHomeomorph X ℂ}
    {c w : ℂ} {ρ : ℝ} (hh : IsHarmonicOnBook h W) (hB : IsCoordDiscBook W e c ρ)
    (hw : w ∈ ball c ρ) : discMeanBook h e c ρ w = h (e.symm w) := by
  obtain ⟨he, -, hT, hW⟩ := hB
  unfold discMeanBook
  refine Math3.N5.poisson_formula (u := h ∘ e.symm) (fun z hz => ?_) hw
  have hzT := hT hz
  have hx : e.symm z ∈ e.source ∩ W := ⟨e.map_target hzT, hW ⟨z, hz, rfl⟩⟩
  have := hh e he (e.symm z) hx
  rwa [e.right_inv hzT] at this

theorem IsHarmonicOnBook.continuousOn [IsManifold 𝓘(ℂ) ω X] {h : X → ℝ} {W : Set X}
    (hh : IsHarmonicOnBook h W) : ContinuousOn h W := by
  intro x hx
  have he : chartAt ℂ x ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
    IsManifold.chart_mem_maximalAtlas x
  have hxs : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hc : ContinuousAt (h ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    (hh _ he x ⟨hxs, hx⟩).1.continuousAt
  have hc2 : ContinuousAt ((h ∘ (chartAt ℂ x).symm) ∘ chartAt ℂ x) x :=
    hc.comp ((chartAt ℂ x).continuousAt hxs)
  have heq : (h ∘ (chartAt ℂ x).symm) ∘ chartAt ℂ x =ᶠ[𝓝 x] h := by
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hxs] with y hy
    simp only [Function.comp_apply, (chartAt ℂ x).left_inv hy]
  exact (hc2.congr heq).continuousWithinAt

/-- **Proposition (operations on subharmonic functions).** Let `u` and `v` be subharmonic on
`W`, let `h` be harmonic on `W`, and let `c ≥ 0`. Then `max(u, v)`, `u + v`, `cu` and `u + h`
are subharmonic on `W`.

In Lean: the constant is `a`, and `X` is a complex manifold. -/
@[book "prop:unfm-max-subharmonic"]
theorem subharmonic_ops_book [IsManifold 𝓘(ℂ) ω X] {u v h : X → ℝ} {W : Set X} {a : ℝ}
    (hu : IsSubharmonicOnBook u W) (hv : IsSubharmonicOnBook v W)
    (hh : IsHarmonicOnBook h W) (ha : 0 ≤ a) :
    IsSubharmonicOnBook (fun x => max (u x) (v x)) W ∧ IsSubharmonicOnBook (u + v) W ∧
      IsSubharmonicOnBook (a • u) W ∧ IsSubharmonicOnBook (u + h) W := by
  have hhc : ContinuousOn h W := hh.continuousOn
  have huc : ContinuousOn u W := hu.1
  have hvc : ContinuousOn v W := hv.1
  have hmc : ContinuousOn (fun x => max (u x) (v x)) W :=
    continuous_max.comp_continuousOn (huc.prodMk hvc)
  refine ⟨⟨hmc, fun e c ρ hB w hw => ?_⟩, ⟨huc.add hvc, fun e c ρ hB w hw => ?_⟩,
    ⟨huc.const_smul a, fun e c ρ hB w hw => ?_⟩, ⟨huc.add hhc, fun e c ρ hB w hw => ?_⟩⟩
  · exact max_le ((hu.2 e c ρ hB w hw).trans
        (discMeanBook_mono huc hmc hB hw fun x => le_max_left _ _))
      ((hv.2 e c ρ hB w hw).trans
        (discMeanBook_mono hvc hmc hB hw fun x => le_max_right _ _))
  · rw [discMeanBook_add huc hvc hB hw, Pi.add_apply]
    exact add_le_add (hu.2 e c ρ hB w hw) (hv.2 e c ρ hB w hw)
  · rw [discMeanBook_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hu.2 e c ρ hB w hw) ha
  · rw [discMeanBook_add huc hhc hB hw, discMeanBook_harmonic hh hB hw, Pi.add_apply]
    exact add_le_add (hu.2 e c ρ hB w hw) le_rfl

open Classical in
/-- The Poisson modification of `u` on the disc `B`: `u_B` on the inside of `B` and `u`
elsewhere. -/
noncomputable def poissonModifyBook (u : X → ℝ) (e : OpenPartialHomeomorph X ℂ) (c : ℂ)
    (ρ : ℝ) : X → ℝ :=
  fun x => if x ∈ e.source ∧ e x ∈ ball c ρ then discMeanBook u e c ρ (e x) else u x

/-- **Definition (Perron family).** Let `W` be a connected open subset of a Riemann surface. A
Perron family on a Riemann surface is a nonempty set `F` of subharmonic functions on `W` such
that 1. if `u, v ∈ F`, then `max(u, v) ∈ F`; 2. if `u ∈ F` and `B ⊂ W` is a closed coordinate
disc, then `u_B ∈ F`. Its envelope is the function `sup F` with the value
`sup_{u ∈ F} u(x) ∈ (-∞, ∞]` at `x`.

In Lean: `u_B` is `poissonModifyBook`, equal to `u` outside the open disc. The envelope is
`PerronFamilyBook.envelope`, with values in `EReal`; it is never `⊥` since `F` is nonempty. -/
@[book "def:unfm-perron-family"]
structure PerronFamilyBook (W : Set X) where
  /-- The set `W` is open. -/
  isOpen : IsOpen W
  /-- The set `W` is connected. -/
  isConnected : IsConnected W
  /-- The functions of the family. -/
  F : Set (X → ℝ)
  /-- The family is not empty. -/
  nonempty : F.Nonempty
  /-- Its functions are subharmonic on `W`. -/
  sub : ∀ u ∈ F, IsSubharmonicOnBook u W
  /-- It is closed under maxima. -/
  max_mem : ∀ u ∈ F, ∀ v ∈ F, (fun x => max (u x) (v x)) ∈ F
  /-- It is closed under Poisson modification. -/
  modify_mem : ∀ u ∈ F, ∀ (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ),
    IsCoordDiscBook W e c ρ → poissonModifyBook u e c ρ ∈ F

/-- The envelope `sup F` of a Perron family. -/
noncomputable def PerronFamilyBook.envelope {W : Set X} (P : PerronFamilyBook W) (x : X) :
    EReal :=
  ⨆ u ∈ P.F, (u x : EReal)

/-- The function `h` has a logarithmic pole at `p`: in the chart `z` at `p`, the function
`h + log |z - z(p)|` agrees near `z(p)`, off `z(p)`, with a function harmonic at `z(p)`. -/
def HasLogPoleBook (h : X → ℝ) (p : X) : Prop :=
  ∃ v : ℂ → ℝ, HarmonicAt v (chartAt ℂ p p) ∧
    ∀ᶠ w in 𝓝[≠] (chartAt ℂ p p), h ((chartAt ℂ p).symm w) + Real.log ‖w - chartAt ℂ p p‖ = v w

/-- **Definition (Green's function).** The Green's function of a Riemann surface `X` with the
pole `p` is the least positive harmonic function `G_p` on `X \ {p}` with a logarithmic pole at
`p`. That is, `G_p > 0`, and `G_p ≤ h` for each positive harmonic function `h` on `X \ {p}`
with a logarithmic pole at `p`.

In Lean: the predicate says that `G` is the Green's function with pole `p`. The pole is read
in the chart `chartAt ℂ p` of `X`, shifted so that `p` goes to `0`; a holomorphic change of
chart adds a harmonic function to `log |z|`, so the choice of chart does not matter, but this
is not proved here. -/
@[book "def:unfm-green"]
def IsGreenBook (G : X → ℝ) (p : X) : Prop :=
  (∀ x ≠ p, 0 < G x) ∧ IsHarmonicOnBook G {p}ᶜ ∧ HasLogPoleBook G p ∧
    ∀ h : X → ℝ, (∀ x ≠ p, 0 < h x) → IsHarmonicOnBook h {p}ᶜ → HasLogPoleBook h p →
      ∀ x ≠ p, G x ≤ h x

end Subharmonic

section Hyperbolic

/-- **Definition (hyperbolic Riemann surface).** A hyperbolic Riemann surface is a Riemann
surface whose simply connected covering space is biholomorphic to `D`.

In Lean: there is a holomorphic covering map from the upper half plane `ℍ` onto `X`. The half
plane takes the place of `D`, to which it is biholomorphic by the Cayley map, since Mathlib
gives `ℍ` its complex structure. A holomorphic covering from the simply connected `ℍ` is a
universal covering, but the equivalence with the book's form, which puts the lifted structure
on the universal covering, is not proved here. -/
@[book "def:unfm-hyperbolic-surface"]
def IsHyperbolicSurfaceBook (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∃ f : ℍ → X, IsCoveringMap f ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f

/-- **Definition (conformal metric).** A conformal metric `m` on a Riemann surface `X` gives
for each chart `z` a smooth function `λ_z > 0` on the domain of `z`, such that on the overlap
of two charts `λ_z = λ_w |dw/dz|`. We write `m = λ_z |dz|`. The length of a piecewise smooth
path `γ` is `∫_γ λ_z |dz|`, and the area of a set `A` is `∫_A λ_z² dx dy`.

In Lean: `lam e` is `λ_z` for the chart `e`, read in the coordinate of `e`, on the target of
`e`, for every chart of the maximal atlas. The length of paths and the area of sets are not
defined, since Mathlib has no integration on manifolds. -/
@[book "def:unfm-conformal-metric"]
structure ConformalMetricBook (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The density `λ_z` of each chart, in its coordinate. -/
  lam : OpenPartialHomeomorph X ℂ → ℂ → ℝ
  /-- The density is positive. -/
  pos : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∀ z ∈ e.target, 0 < lam e z
  /-- The density is smooth. -/
  smooth : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ContDiffOn ℝ ∞ (lam e) e.target
  /-- The rule `λ_z = λ_w |dw/dz|` on overlaps. -/
  change : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∀ e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X,
    ∀ z ∈ e.target, e.symm z ∈ e'.source →
      lam e z = lam e' (e' (e.symm z)) * ‖deriv (e' ∘ e.symm) z‖

/-- **Definition (curvature).** The curvature of the conformal metric `m = λ|dz|` is the
function `K = -Δ log λ / λ²`, `Δ = ∂²/∂x² + ∂²/∂y²`.

In Lean: `λ` is the density in one chart, and `Δ` is Mathlib's Laplacian on `ℂ = ℝ²`, which
is `∂²/∂x² + ∂²/∂y²` by `laplacian_eq_iteratedFDeriv_complexPlane`. -/
@[book "def:unfm-curvature"]
noncomputable def curvatureBook (lam : ℂ → ℝ) (z : ℂ) : ℝ :=
  -Laplacian.laplacian (fun w => Real.log (lam w)) z / lam z ^ 2

/-- **Algorithm (hyperbolic distance).** Input: points `z` and `w` of `H`. Output: `d(z, w)`.
1. Compute `ρ = |z - w| / |z - w̄|`. 2. Return `2 artanh ρ`.

In Lean: the theorem `hypDistBook_spec` shows that the output is Mathlib's hyperbolic distance
on `ℍ`. -/
@[book "alg:unfm-hyperbolic-distance"]
noncomputable def hypDistBook (z w : ℍ) : ℝ :=
  2 * Real.artanh (dist (z : ℂ) w / dist (z : ℂ) (conj (w : ℂ)))

/-- The output of the algorithm is the hyperbolic distance. -/
@[book "alg:unfm-hyperbolic-distance"]
theorem hypDistBook_spec (z w : ℍ) : hypDistBook z w = dist z w := by
  rw [hypDistBook, ← UpperHalfPlane.tanh_half_dist, Real.artanh_tanh]
  ring

end Hyperbolic

end Math3.G6
