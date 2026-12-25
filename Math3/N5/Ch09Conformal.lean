/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Math3.N5.Ch08Harmonic

/-!
# N5 Chapter 9: Conformal Mapping

The statements of Chapter 9 of N5 Complex Analysis. A map is conformal at a point when it is
Mathlib's `ConformalAt`. The Möbius maps, the cross-ratio, the Cayley transform, the maps
`φ_a`, the hyperbolic distance and the Joukowski map are stated on `ℂ`, away from the points
where a denominator is `0`.

These statements are not stated here: circles to circles `thm:conf-circles`, three points
`prop:conf-three-points`, the automorphisms of the disc `thm:conf-disc-automorphisms`, the types
of Möbius maps `thm:conf-types`, and the Schwarz-Christoffel formula
`thm:conf-schwarz-christoffel`.
-/

namespace Math3.N5

open Set Metric Complex ComplexConjugate

/-! ### Conformal maps -/

/-- A map `f` is conformal on an open set `U` when it is conformal at each point of `U`, that is,
when its real derivative at each point of `U` keeps the angles. -/
@[book "def:conf-conformal"]
def ConformalOnBook (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ a ∈ U, ConformalAt f a

/-- A function `f` that is complex differentiable at `z` with `f'(z) ≠ 0` is conformal at `z`.

This is Mathlib's `DifferentiableAt.conformalAt`. Mathlib's `ConformalAt` also allows maps that
reverse the orientation, such as `z ↦ conj z`. -/
theorem holomorphic_conformal {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z)
    (hf' : deriv f z ≠ 0) : ConformalAt f z :=
  h.conformalAt hf'

/-- A conformal map of `U` onto `V` is a holomorphic bijection `f : U → V` with `f' ≠ 0` on
`U`. -/
@[book "def:conf-equivalent"]
def IsConformalOntoBook (f : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ BijOn f U V ∧ ∀ z ∈ U, deriv f z ≠ 0

/-- Two regions `U` and `V` are conformally equivalent when there is a conformal map of `U` onto
`V`. -/
@[book "def:conf-equivalent"]
def ConformallyEquivalentBook (U V : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, IsConformalOntoBook f U V

/-! ### Möbius maps and the cross-ratio -/

/-- The Möbius map `T(z) = (az + b)/(cz + d)` with `ad - bc ≠ 0`, at the points `z ∈ ℂ` with
`cz + d ≠ 0`.

Partial: The values at `-d/c` and at `∞` are left out, so the map is not given on all of the
extended plane. -/
@[book "def:conf-mobius"]
noncomputable def mobiusBook (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

/-- The cross-ratio `(z, z₁, z₂, z₃) = (z - z₁)/(z - z₃) : (z₂ - z₁)/(z₂ - z₃)` for points of
`ℂ`. -/
@[book "def:conf-cross-ratio"]
noncomputable def crossRatioBook (z z₁ z₂ z₃ : ℂ) : ℂ :=
  (z - z₁) / (z - z₃) / ((z₂ - z₁) / (z₂ - z₃))

/-- Two points `z` and `z*` are symmetric with respect to the circle through `z₁, z₂, z₃` when
`(z*, z₁, z₂, z₃)` is the conjugate of `(z, z₁, z₂, z₃)`. -/
@[book "def:conf-symmetric-points"]
def AreSymmetricBook (z zs z₁ z₂ z₃ : ℂ) : Prop :=
  crossRatioBook zs z₁ z₂ z₃ = conj (crossRatioBook z z₁ z₂ z₃)

/-! ### The Cayley transform and the maps `φ_a` -/

/-- The Cayley transform `C(z) = (z - i)/(z + i)`. -/
@[book "def:conf-cayley"]
noncomputable def cayleyBook (z : ℂ) : ℂ :=
  (z - I) / (z + I)

/-- **Proposition (the half plane onto the disc).** The Cayley transform maps the upper
half plane into the unit disc, with `C(i) = 0`, `C(0) = -1` and `C(1) = -i`.

Partial: That the map is onto the unit disc, the image of `ℝ ∪ {∞}`, and `C(∞) = 1` are left out. -/
theorem cayley_upper_half_plane {z : ℂ} (hz : 0 < z.im) :
    ‖cayleyBook z‖ < 1 ∧ cayleyBook I = 0 ∧ cayleyBook 0 = -1 ∧ cayleyBook 1 = -I := by
  have hI : (0 : ℂ) + I ≠ 0 := by rw [zero_add]; exact I_ne_zero
  have h1 : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hpos : 0 < ‖z + I‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at this
    linarith
  have hsq : ‖z - I‖ ^ 2 < ‖z + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  refine ⟨?_, by rw [cayleyBook, sub_self, zero_div], ?_, ?_⟩
  · rw [cayleyBook, norm_div, div_lt_one hpos]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  · rw [cayleyBook, div_eq_iff hI]
    ring
  · rw [cayleyBook, div_eq_iff h1]
    linear_combination I_sq

/-- **Proposition (the maps `φ_a`).** For `a` in the unit disc, the map
`φ_a(z) = (z - a)/(1 - āz)` maps the unit disc into itself, and `φ_a(a) = 0`.

The key identity is `|1 - āz|² - |z - a|² = (1 - |a|²)(1 - |z|²)`.

Partial: That `φ_a` is a conformal map onto the disc, its inverse `φ_{-a}`, the image of the unit
circle, and the two derivatives are left out. -/
theorem disc_map_mapsTo {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(z - a) / (1 - conj a * z)‖ < 1 ∧ (a - a) / (1 - conj a * a) = 0 := by
  refine ⟨?_, by rw [sub_self, zero_div]⟩
  have key : normSq (1 - conj a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
    ring
  have ha2 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have hz2 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have hsq : ‖z - a‖ ^ 2 < ‖1 - conj a * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    nlinarith [mul_pos (sub_pos.2 ha2) (sub_pos.2 hz2)]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)]
  exact hlt

/-- An automorphism of the disc is a conformal map of the unit disc onto itself. -/
@[book "def:conf-disc-automorphism"]
def IsDiscAutomorphismBook (f : ℂ → ℂ) : Prop :=
  IsConformalOntoBook f (ball 0 1) (ball 0 1)

/-! ### The Schwarz lemma -/

/-- **Theorem (Schwarz lemma).** Let `f` be holomorphic on the unit disc, with values in the
closed unit disc, and with `f(0) = 0`. Then `|f(z)| ≤ |z|` on the disc, and `|f'(0)| ≤ 1`.

In Lean: Mathlib's `Complex.norm_le_norm_of_mapsTo_ball` and
`Complex.norm_deriv_le_one_of_mapsTo_ball`.

Partial: The case of equality, where `f` is a rotation `f(z) = e^{iθ} z`, is left out. -/
@[book "thm:conf-schwarz-lemma"]
theorem schwarz_lemma {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (h_maps : MapsTo f (ball 0 1) (closedBall 0 1)) (h₀ : f 0 = 0) :
    (∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 :=
  ⟨fun _ hz => Complex.norm_le_norm_of_mapsTo_ball hd h_maps h₀ hz,
    Complex.norm_deriv_le_one_of_mapsTo_ball hd (by rwa [h₀]) one_pos⟩

/-- The pseudo-hyperbolic distance `ρ(z, w) = |(z - w)/(1 - w̄z)|` on the unit disc. -/
@[book "def:conf-hyperbolic-distance"]
noncomputable def pseudoHyperbolicBook (z w : ℂ) : ℝ :=
  ‖(z - w) / (1 - conj w * z)‖

/-- The hyperbolic distance `d(z, w) = log ((1 + ρ)/(1 - ρ))` on the unit disc, with the
pseudo-hyperbolic distance `ρ`. -/
@[book "def:conf-hyperbolic-distance"]
noncomputable def hyperbolicDistBook (z w : ℂ) : ℝ :=
  Real.log ((1 + pseudoHyperbolicBook z w) / (1 - pseudoHyperbolicBook z w))

/-! ### The Joukowski map -/

/-- The Joukowski map `J(z) = z + 1/z`. -/
noncomputable def joukowskiBook (z : ℂ) : ℂ :=
  z + 1 / z

/-- **Proposition (Joukowski map), part 1.** For `z, w ≠ 0`, `J(z) = J(w)` exactly when `z = w`
or `zw = 1`.

Partial: Parts 2 to 4, on the images of the two sides of the unit circle, of the circles and of the
lower half disc, are left out. -/
theorem joukowski_eq_iff {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    joukowskiBook z = joukowskiBook w ↔ z = w ∨ z * w = 1 := by
  have e1 : z * (1 / z) = 1 := mul_one_div_cancel hz
  have e2 : w * (1 / w) = 1 := mul_one_div_cancel hw
  have key : (z - w) * (z * w - 1) = z * w * (joukowskiBook z - joukowskiBook w) := by
    rw [joukowskiBook, joukowskiBook]
    linear_combination (-w) * e1 + z * e2
  constructor
  · intro h
    rw [h, sub_self, mul_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at key
    exact key
  · rintro (rfl | h)
    · rfl
    · rw [eq_inv_of_mul_eq_one_right h, joukowskiBook, joukowskiBook, one_div, one_div, inv_inv,
        add_comm]

/-! ### The cross-ratio and the symmetry principle -/

/-- The difference of two values of a Möbius map. -/
theorem mobiusBook_sub {a b c d z w : ℂ} (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0) :
    mobiusBook a b c d z - mobiusBook a b c d w =
      (a * d - b * c) * (z - w) / ((c * z + d) * (c * w + d)) := by
  rw [mobiusBook, mobiusBook, div_sub_div _ _ hz hw]
  congr 1
  ring

/-- **Theorem (the cross-ratio), part 1.** A Möbius map `T` keeps the cross-ratio:
`(Tz, Tz₁, Tz₂, Tz₃) = (z, z₁, z₂, z₃)`.

In Lean: `T(z) = (az + b)/(cz + d)` with `ad - bc ≠ 0`, and the four points are points of `ℂ` with
`cz + d ≠ 0`.

Partial: Part 2, that the cross-ratio is real or `∞` exactly on the circle through `z₁, z₂, z₃`, and
the case where one of the points or one of the images is `∞`, are left out. -/
theorem cross_ratio_invariant {a b c d z z₁ z₂ z₃ : ℂ} (hdet : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) (h₁ : c * z₁ + d ≠ 0) (h₂ : c * z₂ + d ≠ 0) (h₃ : c * z₃ + d ≠ 0) :
    crossRatioBook (mobiusBook a b c d z) (mobiusBook a b c d z₁) (mobiusBook a b c d z₂)
      (mobiusBook a b c d z₃) = crossRatioBook z z₁ z₂ z₃ := by
  rw [crossRatioBook, crossRatioBook, div_div_div_eq, div_div_div_eq, mobiusBook_sub hz h₁,
    mobiusBook_sub h₂ h₃, mobiusBook_sub hz h₃, mobiusBook_sub h₂ h₁, div_mul_div_comm,
    div_mul_div_comm, div_div_div_eq]
  set D := a * d - b * c
  have hK : D * D * ((c * z + d) * (c * z₁ + d) * (c * z₂ + d) * (c * z₃ + d)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨hdet, hdet⟩, ⟨⟨⟨hz, h₁⟩, h₂⟩, h₃⟩⟩
  rw [show D * (z - z₁) * (D * (z₂ - z₃)) * ((c * z + d) * (c * z₃ + d) * ((c * z₂ + d) *
      (c * z₁ + d))) = D * D * ((c * z + d) * (c * z₁ + d) * (c * z₂ + d) * (c * z₃ + d)) *
      ((z - z₁) * (z₂ - z₃)) by ring,
    show (c * z + d) * (c * z₁ + d) * ((c * z₂ + d) * (c * z₃ + d)) * (D * (z - z₃) *
      (D * (z₂ - z₁))) = D * D * ((c * z + d) * (c * z₁ + d) * (c * z₂ + d) * (c * z₃ + d)) *
      ((z - z₃) * (z₂ - z₁)) by ring,
    mul_div_mul_left _ _ hK]

/-- **Theorem (the symmetry principle).** If `z` and `z*` are symmetric with respect to the
circle `C` through `z₁, z₂, z₃`, and `T` is a Möbius map, then `Tz` and `Tz*` are symmetric with
respect to the circle `T(C)` through `Tz₁, Tz₂, Tz₃`.

In Lean: `T(z) = (az + b)/(cz + d)` with `ad - bc ≠ 0`, and the five points are points of `ℂ`
with `cz + d ≠ 0`.

Partial: Circles and symmetric points in the extended plane that use `∞` or the point `-d/c` are
left out. For example the center of a circle and `∞` are not covered. -/
@[book "thm:conf-symmetry"]
theorem symmetry_principle {a b c d z zs z₁ z₂ z₃ : ℂ} (hdet : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) (hzs : c * zs + d ≠ 0) (h₁ : c * z₁ + d ≠ 0) (h₂ : c * z₂ + d ≠ 0)
    (h₃ : c * z₃ + d ≠ 0) (h : AreSymmetricBook z zs z₁ z₂ z₃) :
    AreSymmetricBook (mobiusBook a b c d z) (mobiusBook a b c d zs) (mobiusBook a b c d z₁)
      (mobiusBook a b c d z₂) (mobiusBook a b c d z₃) := by
  rw [AreSymmetricBook, cross_ratio_invariant hdet hzs h₁ h₂ h₃,
    cross_ratio_invariant hdet hz h₁ h₂ h₃]
  exact h

/-! ### Conformal maps, harmonic functions and the Dirichlet problem -/

open Topology in
/-- **Proposition (the inverse of a conformal map).** Let `f` be a conformal map of the region
`U` onto `V`. Then the inverse map `f⁻¹ : V → U` is holomorphic, with
`(f⁻¹)'(f(z)) = 1/f'(z)`, so it is a conformal map of `V` onto `U`. Hence conformal equivalence
is symmetric, and it is transitive.

In Lean: the inverse map is `Function.invFunOn f U`. -/
@[book "prop:conf-inverse"]
theorem conformal_inverse {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (hf : IsConformalOntoBook f U V) :
    IsConformalOntoBook (Function.invFunOn f U) V U ∧
      (∀ z ∈ U, HasDerivAt (Function.invFunOn f U) (deriv f z)⁻¹ (f z)) ∧
      ConformallyEquivalentBook V U ∧
      ∀ (W : Set ℂ) (g : ℂ → ℂ), IsConformalOntoBook g V W → IsConformalOntoBook (g ∘ f) U W := by
  obtain ⟨hd, hb, hne⟩ := hf
  have hda : ∀ z ∈ U, HasStrictDerivAt f (deriv f z) z := fun z hz =>
    ((hd.analyticOnNhd hU) z hz).hasStrictDerivAt
  have hderiv : ∀ z ∈ U, HasDerivAt (Function.invFunOn f U) (deriv f z)⁻¹ (f z) := by
    intro z hz
    have hs := hda z hz
    have hL := hs.to_localInverse (hne z hz)
    refine hL.hasDerivAt.congr_of_eventuallyEq ?_
    have ht : Filter.Tendsto (hs.localInverse f (deriv f z) z (hne z hz)) (𝓝 (f z)) (𝓝 z) := by
      have := hL.hasDerivAt.continuousAt.tendsto
      rwa [(hs.eventually_left_inverse (hne z hz)).self_of_nhds] at this
    filter_upwards [ht (hU.mem_nhds hz), hs.eventually_right_inverse (hne z hz)] with y hy hy'
    have hex : ∃ x ∈ U, f x = y := ⟨_, hy, hy'⟩
    exact hb.injOn (Function.invFunOn_mem hex) hy ((Function.invFunOn_eq hex).trans hy'.symm)
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hy
    rw [← (hda z hz).map_nhds_eq (hne z hz)]
    exact Filter.mem_of_superset (Filter.image_mem_map (hU.mem_nhds hz)) hb.mapsTo.image_subset
  have hinv : IsConformalOntoBook (Function.invFunOn f U) V U := by
    refine ⟨fun y hy => ?_, BijOn.symm ⟨hb.invOn_invFunOn.2, hb.invOn_invFunOn.1⟩ hb, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hb.surjOn hy
      exact (hderiv z hz).differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hb.surjOn hy
      rw [(hderiv z hz).deriv]
      exact inv_ne_zero (hne z hz)
  refine ⟨hinv, hderiv, ⟨_, hinv⟩, fun W g hg => ⟨hg.1.comp hd hb.mapsTo, hg.2.1.comp hb, ?_⟩⟩
  intro z hz
  have hgd : DifferentiableAt ℂ g (f z) :=
    hg.1.differentiableAt (hVo.mem_nhds (hb.mapsTo hz))
  rw [deriv_comp z hgd (hd.differentiableAt (hU.mem_nhds hz))]
  exact mul_ne_zero (hg.2.2 _ (hb.mapsTo hz)) (hne z hz)

open InnerProductSpace Topology in
/-- **Proposition (harmonic functions and holomorphic maps).** If `f` is holomorphic on
`U` with values in `V`, and `u` is harmonic on `V`, then `u ∘ f` is harmonic on `U`.

In Lean: the conclusion that `u ∘ f` is harmonic when `u` is harmonic.

Partial: The formula `Δ(u ∘ f) = |f'|² (Δu) ∘ f` for a function `u` of class `C²` is left out. -/
@[book "prop:conf-harmonic-composition"]
theorem harmonic_comp {f : ℂ → ℂ} {u : ℂ → ℝ} {U V : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hmaps : MapsTo f U V) (hu : HarmonicOnNhd u V) :
    HarmonicOnNhd (u ∘ f) U := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt (f := u)) (f z)
    (hu _ (hmaps hz))
  obtain ⟨F, hF, hFu⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (f := u)
    (z := f z) (R := r) hball
  have hfa : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
  have hev : ∀ᶠ x in 𝓝 z, f x ∈ ball (f z) r :=
    hfa.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  rw [harmonicAt_congr_nhds (f₂ := fun x => (F (f x)).re)]
  · exact ((hF _ (mem_ball_self hr)).comp hfa).harmonicAt_re
  · filter_upwards [hev] with x hx
    exact (hFu hx).symm

/-- **Corollary (transfer of the Dirichlet problem).** Let `f` be a conformal map of `U` onto
`V` that extends to a homeomorphism of `Ū` onto `V̄`. If `u` solves the Dirichlet problem on
`V` with boundary values `φ`, then `u ∘ f` solves the Dirichlet problem on `U` with boundary
values `φ ∘ f`.

In Lean: the homeomorphism is `e : closure U ≃ₜ closure V` with `e x = f x`. -/
@[book "cor:conf-dirichlet-transfer"]
theorem dirichlet_transfer {f : ℂ → ℂ} {U V : Set ℂ} {φ u : ℂ → ℝ} (hU : IsOpen U)
    (hf : IsConformalOntoBook f U V) (e : closure U ≃ₜ closure V)
    (he : ∀ x : closure U, (e x : ℂ) = f x) (hu : IsDirichletSolutionBook V φ u) :
    IsDirichletSolutionBook U (φ ∘ f) (u ∘ f) := by
  obtain ⟨hc, hh, hb⟩ := hu
  refine ⟨?_, harmonic_comp hU hf.1 hf.2.1.mapsTo hh, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closure U).domRestrict (u ∘ f) = (closure V).domRestrict u ∘ e := by
      funext x
      simp only [domRestrict_apply, Function.comp_apply, he]
    rw [this]
    exact (continuousOn_iff_continuous_domRestrict.1 hc).comp e.continuous
  · have hxc : x ∈ closure U := frontier_subset_closure hx
    have hxU : x ∉ U := by rw [hU.frontier_eq] at hx; exact hx.2
    have hfx : f x ∈ frontier V := by
      refine ⟨he ⟨x, hxc⟩ ▸ (e ⟨x, hxc⟩).2, fun hV => ?_⟩
      obtain ⟨y, hy, hxy⟩ := hf.2.1.surjOn (interior_subset hV)
      have hyc : y ∈ closure U := subset_closure hy
      have : (⟨y, hyc⟩ : closure U) = ⟨x, hxc⟩ :=
        e.injective (Subtype.ext (by rw [he, he, hxy]))
      have hyx : y = x := congrArg Subtype.val this
      exact hxU (hyx ▸ hy)
    exact hb hfx

/-! ### Möbius maps as a group -/

/-- The explicit inverse of a Möbius map: the inverse of `(az + b)/(cz + d)` is
`(dw - b)/(-cw + a)`. -/
theorem mobiusBook_inv {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0) (hz : c * z + d ≠ 0) :
    mobiusBook d (-b) (-c) a (mobiusBook a b c d z) = z := by
  have e1 : -c * mobiusBook a b c d z + a = (a * d - b * c) / (c * z + d) := by
    rw [mobiusBook, eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
    ring
  have e2 : d * mobiusBook a b c d z + -b = (a * d - b * c) * z / (c * z + d) := by
    rw [mobiusBook, eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
    ring
  rw [mobiusBook, e2, e1, div_div_div_cancel_right₀ hz, mul_div_cancel_left₀ _ hdet]

/-- Let `T_M` be the Möbius map of an invertible matrix `M`, acting on the Riemann sphere
`ℂ ∪ {∞}`.
1. `T_M ∘ T_N = T_{MN}` and `T_I` is the identity.
2. `T_M` is a bijection of the sphere with inverse `T_{M⁻¹}`; on `ℂ` the inverse of
   `(az + b)/(cz + d)` is `(dw - b)/(-cw + a)`.
3. `T_M = T_N` exactly when `N = λM` for a number `λ ≠ 0`.

The Riemann sphere is `OnePoint ℂ`, and `T_M` is Mathlib's action of `GL (Fin 2) ℂ` on it. The
explicit inverse is stated on `ℂ`, at the points with `cz + d ≠ 0`. -/
theorem mobius_group (M N : GL (Fin 2) ℂ) :
    (∀ x : OnePoint ℂ, (M * N) • x = M • N • x) ∧ (∀ x : OnePoint ℂ, (1 : GL (Fin 2) ℂ) • x = x) ∧
      Function.Bijective (fun x : OnePoint ℂ => M • x) ∧
      (∀ x : OnePoint ℂ, M⁻¹ • M • x = x ∧ M • M⁻¹ • x = x) ∧
      (∀ a b c d z : ℂ, a * d - b * c ≠ 0 → c * z + d ≠ 0 →
        mobiusBook d (-b) (-c) a (mobiusBook a b c d z) = z) ∧
      ((∀ x : OnePoint ℂ, M • x = N • x) ↔
        ∃ c : ℂ, c ≠ 0 ∧ (N : Matrix (Fin 2) (Fin 2) ℂ) = c • (M : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨fun x => mul_smul M N x, one_smul _, MulAction.bijective M,
    fun x => ⟨inv_smul_smul M x, smul_inv_smul M x⟩, fun _ _ _ _ _ => mobiusBook_inv, ?_⟩
  constructor
  · intro h
    set P := M⁻¹ * N with hPdef
    have hP : ∀ x : OnePoint ℂ, P • x = x := fun x => by
      rw [hPdef, mul_smul, ← h, inv_smul_smul]
    have h10 : P 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 (hP OnePoint.infty)
    have hdet : P 0 0 * P 1 1 ≠ 0 := by
      have := P.det_ne_zero
      rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
    have h11 : P 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    have hne : ∀ z : ℂ, P 1 0 * z + P 1 1 ≠ 0 := fun z => by rwa [h10, zero_mul, zero_add]
    have e0 := hP ((0 : ℂ) : OnePoint ℂ)
    rw [OnePoint.smul_some_eq_ite] at e0
    simp only [hne, ↓reduceIte] at e0
    have h01 : P 0 1 = 0 := by
      have := OnePoint.coe_injective e0
      rwa [mul_zero, zero_add, h10, zero_mul, zero_add, div_eq_zero_iff, or_iff_left h11] at this
    have e1 := hP ((1 : ℂ) : OnePoint ℂ)
    rw [OnePoint.smul_some_eq_ite] at e1
    simp only [hne, ↓reduceIte] at e1
    have h00 : P 0 0 = P 1 1 := by
      have := OnePoint.coe_injective e1
      rwa [h10, h01, zero_mul, zero_add, mul_one, add_zero, div_eq_one_iff_eq h11] at this
    have hPm : (P : Matrix (Fin 2) (Fin 2) ℂ) = P 1 1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h01, h00]
    refine ⟨P 1 1, h11, ?_⟩
    have hN : N = M * P := by rw [hPdef, mul_inv_cancel_left]
    conv_lhs => rw [hN, Units.val_mul, hPm]
    rw [Matrix.mul_smul, Matrix.mul_one]
  · rintro ⟨c, hc, hNM⟩ x
    have hN : ∀ i j, N i j = c * M i j := fun i j => by
      have := congrFun (congrFun hNM i) j
      simpa using this
    induction x using OnePoint.rec with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
      simp only [hN, mul_eq_zero, hc, false_or, mul_div_mul_left _ _ hc]
    | coe z =>
      have e : ∀ p q : ℂ, c * p * z + c * q = c * (p * z + q) := fun p q => by ring
      rw [OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite]
      simp only [hN, e, mul_eq_zero, hc, false_or, mul_div_mul_left _ _ hc]

/-- **Theorem (the Möbius group).** Let `T_M` be the Möbius map of an invertible matrix `M`,
acting on the Riemann sphere `ℂ ∪ {∞}`.
1. `T_M ∘ T_N = T_{MN}` and `T_I` is the identity.
2. `T_M` is a bijection of the sphere with inverse `T_{M⁻¹}`; on `ℂ` the inverse of
   `(az + b)/(cz + d)` is `(dw - b)/(-cw + a)`.
3. `T_M = T_N` exactly when `N = λM` for a number `λ ≠ 0`.

Each Möbius map has a matrix with determinant `1`, and this matrix is unique up to its sign.

In Lean: parts 1 to 3 are `mobius_group`. The Riemann sphere is `OnePoint ℂ`, and `T_M` is
Mathlib's action of `GL (Fin 2) ℂ` on it. -/
@[book "thm:conf-mobius-group"]
theorem mobius_group_book (M N : GL (Fin 2) ℂ) :
    ((∀ x : OnePoint ℂ, (M * N) • x = M • N • x) ∧ (∀ x : OnePoint ℂ, (1 : GL (Fin 2) ℂ) • x = x) ∧
      Function.Bijective (fun x : OnePoint ℂ => M • x) ∧
      (∀ x : OnePoint ℂ, M⁻¹ • M • x = x ∧ M • M⁻¹ • x = x) ∧
      (∀ a b c d z : ℂ, a * d - b * c ≠ 0 → c * z + d ≠ 0 →
        mobiusBook d (-b) (-c) a (mobiusBook a b c d z) = z) ∧
      ((∀ x : OnePoint ℂ, M • x = N • x) ↔
        ∃ c : ℂ, c ≠ 0 ∧ (N : Matrix (Fin 2) (Fin 2) ℂ) = c • (M : Matrix (Fin 2) (Fin 2) ℂ))) ∧
    (∃ P : GL (Fin 2) ℂ, (P : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
      ∀ x : OnePoint ℂ, P • x = M • x) ∧
    ∀ P Q : GL (Fin 2) ℂ, (P : Matrix (Fin 2) (Fin 2) ℂ).det = 1 →
      (Q : Matrix (Fin 2) (Fin 2) ℂ).det = 1 → (∀ x : OnePoint ℂ, P • x = Q • x) →
      (Q : Matrix (Fin 2) (Fin 2) ℂ) = P ∨ (Q : Matrix (Fin 2) (Fin 2) ℂ) = -P := by
  refine ⟨mobius_group M N, ?_, fun P Q hP hQ hPQ => ?_⟩
  · have hd : (M : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := M.det_ne_zero
    obtain ⟨s, hs2⟩ : ∃ s : ℂ, s ^ 2 = (M : Matrix (Fin 2) (Fin 2) ℂ).det :=
      ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    have hs0 : s ≠ 0 := fun h => hd (by rw [← hs2, h]; norm_num)
    have hdetP : (s⁻¹ • (M : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs2, inv_mul_cancel₀ hd]
    have hA : (s⁻¹ • (M : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
      rw [hdetP]
      exact one_ne_zero
    set P := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hA
    have hval : (P : Matrix (Fin 2) (Fin 2) ℂ) = s⁻¹ • (M : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    refine ⟨P, by rw [hval]; exact hdetP, ?_⟩
    refine (mobius_group P M).2.2.2.2.2.mpr ⟨s, hs0, ?_⟩
    rw [hval, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  · obtain ⟨c, -, hQP⟩ := (mobius_group P Q).2.2.2.2.2.mp hPQ
    have hc2 : c ^ 2 = 1 := by
      have h := congrArg Matrix.det hQP
      rw [Matrix.det_smul, Fintype.card_fin, hP, hQ, mul_one] at h
      exact h.symm
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · left
      rw [hQP, one_smul]
    · right
      rw [hQP, neg_one_smul]

/-! ### The automorphisms of the half plane -/

/-- The imaginary part of a Möbius map with real coefficients. -/
theorem mobiusBook_real_im {a b c d : ℝ} (z : ℂ) :
    (mobiusBook a b c d z).im = (a * d - b * c) * z.im / normSq (c * z + d) := by
  rw [mobiusBook, Complex.div_im, ← sub_div]
  congr 1
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- The denominator of a Möbius map with real coefficients does not vanish on the upper half
plane. -/
theorem mobiusBook_real_den {a b c d : ℝ} (h : a * d - b * c ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    (c : ℂ) * z + d ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.im h0
  have h2 := congrArg Complex.re h0
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_re, zero_im] at h1 h2
  have hc : c = 0 := by
    by_contra hc
    exact mul_ne_zero hc hz.ne' (by linarith)
  subst hc
  have hd : d = 0 := by linarith
  apply h
  rw [hd]
  ring

/-- The derivative of a Möbius map. -/
theorem hasDerivAt_mobiusBook {a b c d z : ℂ} (hz : c * z + d ≠ 0) :
    HasDerivAt (mobiusBook a b c d) ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have := (((hasDerivAt_id' z).const_mul a).add_const b).div
    (((hasDerivAt_id' z).const_mul c).add_const d) hz
  have e : mobiusBook a b c d = (fun x => a * x + b) / fun x => c * x + d := rfl
  rw [e]
  convert this using 1
  ring

/-- **Proposition (the automorphisms of the half plane).** If `a, b, c, d` are real with
`ad - bc = 1`, then `(az + b)/(cz + d)` is a conformal map of the upper half plane onto itself,
and the matrices `M` and `-M` give the same map.

In Lean: these maps are automorphisms of the upper half plane, and `M` and `-M` give the same map.

Partial: That every automorphism of the upper half plane has this form is left out. -/
theorem half_plane_automorphism {a b c d : ℝ} (h : a * d - b * c = 1) :
    IsConformalOntoBook (mobiusBook a b c d) {z | 0 < z.im} {z | 0 < z.im} ∧
      ∀ z, mobiusBook (-a : ℝ) (-b : ℝ) (-c : ℝ) (-d : ℝ) z = mobiusBook a b c d z := by
  have hd1 : a * d - b * c ≠ 0 := by rw [h]; exact one_ne_zero
  have hd2 : d * a - (-b) * (-c) ≠ 0 := by
    rw [show d * a - (-b) * (-c) = a * d - b * c by ring]
    exact hd1
  have hdC : (a : ℂ) * d - b * c ≠ 0 := by exact_mod_cast hd1
  have hS : ∀ w, mobiusBook (d : ℂ) (-(b : ℂ)) (-(c : ℂ)) a w =
      mobiusBook (d : ℂ) ((-b : ℝ) : ℂ) ((-c : ℝ) : ℂ) a w := fun w => by push_cast; rfl
  have hden : ∀ w : ℂ, 0 < w.im → -(c : ℂ) * w + a ≠ 0 := fun w hw => by
    have := mobiusBook_real_den hd2 hw
    push_cast at this
    exact this
  have hTm : MapsTo (mobiusBook a b c d) {z | 0 < z.im} {z | 0 < z.im} := fun z hz => by
    simp only [mem_ofPred_eq, mobiusBook_real_im, h, one_mul]
    exact div_pos hz (normSq_pos.2 (mobiusBook_real_den hd1 hz))
  have hSm : MapsTo (mobiusBook (d : ℂ) (-(b : ℂ)) (-(c : ℂ)) a) {z | 0 < z.im}
      {z | 0 < z.im} := fun z hz => by
    simp only [mem_ofPred_eq, hS, mobiusBook_real_im]
    rw [show d * a - (-b) * (-c) = a * d - b * c by ring, h, one_mul]
    exact div_pos hz (normSq_pos.2 (mobiusBook_real_den hd2 hz))
  have hinv : InvOn (mobiusBook (d : ℂ) (-(b : ℂ)) (-(c : ℂ)) a) (mobiusBook a b c d)
      {z | 0 < z.im} {z | 0 < z.im} := by
    refine ⟨fun z hz => mobiusBook_inv hdC (mobiusBook_real_den hd1 hz), fun w hw => ?_⟩
    have := mobiusBook_inv (a := (d : ℂ)) (b := -(b : ℂ)) (c := -(c : ℂ)) (d := (a : ℂ))
      (z := w) (by rw [show (d : ℂ) * a - -(b : ℂ) * -(c : ℂ) = a * d - b * c by ring]; exact hdC)
      (hden w hw)
    rwa [neg_neg, neg_neg] at this
  refine ⟨⟨fun z hz => ?_, hinv.bijOn hTm hSm, fun z hz => ?_⟩, fun z => ?_⟩
  · exact (hasDerivAt_mobiusBook (mobiusBook_real_den hd1 hz)).differentiableAt
      |>.differentiableWithinAt
  · rw [(hasDerivAt_mobiusBook (mobiusBook_real_den hd1 hz)).deriv]
    exact div_ne_zero hdC (pow_ne_zero _ (mobiusBook_real_den hd1 hz))
  · simp only [mobiusBook, ofReal_neg, neg_mul, ← neg_add, neg_div_neg_eq]

/-! ### The Schwarz-Pick lemma -/

/-- The denominator of `φ_a` does not vanish on the unit disc. -/
theorem disc_den_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

/-- The map `φ_{-w}` is the inverse of `φ_w` on the unit disc. -/
theorem disc_map_inv {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    ((z - w) / (1 - conj w * z) - -w) / (1 - conj (-w) * ((z - w) / (1 - conj w * z))) = z := by
  have hD := disc_den_ne_zero hw hz
  have hW := disc_den_ne_zero hw hw
  have e1 : 1 - conj (-w) * ((z - w) / (1 - conj w * z)) =
      (1 - conj w * w) / (1 - conj w * z) := by
    rw [map_neg, eq_div_iff hD, sub_mul, mul_assoc, div_mul_cancel₀ _ hD]
    ring
  have e2 : (z - w) / (1 - conj w * z) - -w = z * ((1 - conj w * w) / (1 - conj w * z)) := by
    rw [mul_div_assoc', eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    ring
  rw [e1, e2, mul_div_cancel_right₀ _ (div_ne_zero hW hD)]

/-- The map `φ_a` is holomorphic on the unit disc. -/
theorem differentiableOn_disc_map {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (fun z => (z - a) / (1 - conj a * z)) (ball 0 1) := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z - a) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 1 - conj a * z) z := by fun_prop
  exact (h1.div h2 (disc_den_ne_zero ha (mem_ball_zero_iff.1 hz))).differentiableWithinAt

/-- `|1 - x̄x| = 1 - |x|²` on the unit disc. -/
theorem norm_one_sub_conj_mul_self {x : ℂ} (hx : ‖x‖ < 1) : ‖1 - conj x * x‖ = 1 - ‖x‖ ^ 2 := by
  rw [conj_mul', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_of_nonneg]
  nlinarith [norm_nonneg x]

open Filter Topology in
/-- **Theorem (Schwarz-Pick lemma).** Let `f` be holomorphic on the unit disc with
values in the unit disc. Then for `z, w` in the disc,
`|f(z) - f(w)| / |1 - \overline{f(w)} f(z)| ≤ |z - w| / |1 - w̄z|`, and
`|f'(z)| / (1 - |f(z)|²) ≤ 1 / (1 - |z|²)`.

In Lean: the first inequality is stated with the pseudo-hyperbolic distance.

Partial: The case of equality, which holds only when `f` is an automorphism of the disc, is left
out. -/
@[book "thm:conf-schwarz-pick"]
theorem schwarz_pick {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1)) :
    (∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
      pseudoHyperbolicBook (f z) (f w) ≤ pseudoHyperbolicBook z w) ∧
      ∀ z : ℂ, ‖z‖ < 1 → ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2) := by
  have hfd : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1 := fun z hz =>
    mem_ball_zero_iff.1 (hmaps (mem_ball_zero_iff.2 hz))
  have part1 : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
      pseudoHyperbolicBook (f z) (f w) ≤ pseudoHyperbolicBook z w := by
    intro z w hz hw
    have hb : ‖f w‖ < 1 := hfd w hw
    have hnw : ‖-w‖ < 1 := by rwa [norm_neg]
    have hψm : MapsTo (fun ζ => (ζ - -w) / (1 - conj (-w) * ζ)) (ball 0 1) (ball 0 1) :=
      fun ζ hζ => mem_ball_zero_iff.2 (disc_map_mapsTo hnw (mem_ball_zero_iff.1 hζ)).1
    have hgd := (differentiableOn_disc_map hb).comp (hd.comp (differentiableOn_disc_map hnw) hψm)
      (hmaps.comp hψm)
    have hgm : MapsTo ((fun z => (z - f w) / (1 - conj (f w) * z)) ∘
        (f ∘ fun ζ => (ζ - -w) / (1 - conj (-w) * ζ))) (ball 0 1) (closedBall 0 1) :=
      fun ζ hζ => ball_subset_closedBall (mem_ball_zero_iff.2
        (disc_map_mapsTo hb (hfd _ (mem_ball_zero_iff.1 (hψm hζ)))).1)
    have hψ0 : (0 - -w) / (1 - conj (-w) * 0) = w := by simp
    have hg0 : ((fun z => (z - f w) / (1 - conj (f w) * z)) ∘
        (f ∘ fun ζ => (ζ - -w) / (1 - conj (-w) * ζ))) 0 = 0 := by
      simp only [Function.comp_apply]
      rw [hψ0, sub_self, zero_div]
    have hs := (schwarz_lemma hgd hgm hg0).1 _ (disc_map_mapsTo hw hz).1
    simp only [Function.comp_apply] at hs
    rw [disc_map_inv hw hz] at hs
    exact hs
  refine ⟨part1, fun w hw => ?_⟩
  have hfw := hfd w hw
  have hdiff : HasDerivAt f (deriv f w) w :=
    (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).hasDerivAt
  have hT1 : Tendsto (fun z => ‖slope f w z‖) (𝓝[≠] w) (𝓝 ‖deriv f w‖) :=
    (hasDerivAt_iff_tendsto_slope.1 hdiff).norm
  have hT2 : Tendsto (fun z => ‖1 - conj (f w) * f z‖ / ‖1 - conj w * z‖) (𝓝[≠] w)
      (𝓝 (‖1 - conj (f w) * f w‖ / ‖1 - conj w * w‖)) :=
    ((continuousAt_const.sub (continuousAt_const.mul hdiff.continuousAt)).norm.div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).norm
      (norm_ne_zero_iff.2 (disc_den_ne_zero hw hw))).tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ z in 𝓝[≠] w, ‖slope f w z‖ ≤ ‖1 - conj (f w) * f z‖ / ‖1 - conj w * z‖ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))] with z hzw hz
    have hz' := mem_ball_zero_iff.1 hz
    have h1 := part1 z w hz' hw
    rw [pseudoHyperbolicBook, pseudoHyperbolicBook, norm_div, norm_div,
      div_le_div_iff₀ (norm_pos_iff.2 (disc_den_ne_zero hfw (hfd z hz')))
        (norm_pos_iff.2 (disc_den_ne_zero hw hz'))] at h1
    rw [slope_def_field, norm_div, div_le_div_iff₀
      (norm_pos_iff.2 (sub_ne_zero.2 (mem_compl_singleton_iff.1 hzw)))
      (norm_pos_iff.2 (disc_den_ne_zero hw hz'))]
    linarith [h1, mul_comm ‖z - w‖ ‖1 - conj (f w) * f z‖]
  have hlim := le_of_tendsto_of_tendsto hT1 hT2 hle
  rw [norm_one_sub_conj_mul_self hfw, norm_one_sub_conj_mul_self hw] at hlim
  have hp1 : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
  have hp2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [div_le_div_iff₀ hp1 hp2, one_mul]
  rwa [le_div_iff₀ hp2] at hlim

/-! ### The hyperbolic distance -/

/-- The map `t ↦ log ((1 + t)/(1 - t))` is monotone on `[0, 1)`. -/
theorem hyperbolic_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    Real.log ((1 + s) / (1 - s)) ≤ Real.log ((1 + t) / (1 - t)) := by
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Corollary (holomorphic maps contract the hyperbolic distance), part 1.** Let `f` be
holomorphic on the unit disc with values in the unit disc. Then `d(f(z), f(w)) ≤ d(z, w)` for
`z, w` in the disc. -/
@[book "cor:conf-hyperbolic-contraction"]
theorem hyperbolic_contraction {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hyperbolicDistBook (f z) (f w) ≤ hyperbolicDistBook z w :=
  hyperbolic_mono (norm_nonneg _) ((schwarz_pick hd hmaps).1 z w hz hw) (disc_map_mapsTo hw hz).1

/-- **Corollary (holomorphic maps contract the hyperbolic distance), part 2.** An automorphism
of the disc is an isometry of the hyperbolic distance: `d(f(z), f(w)) = d(z, w)`. -/
@[book "cor:conf-hyperbolic-contraction"]
theorem hyperbolic_isometry {f : ℂ → ℂ} (hf : IsDiscAutomorphismBook f) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : hyperbolicDistBook (f z) (f w) = hyperbolicDistBook z w := by
  obtain ⟨hinv, -, -, -⟩ := conformal_inverse isOpen_ball hf
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hw' : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  refine le_antisymm (hyperbolic_contraction hf.1 hf.2.1.mapsTo hz hw) ?_
  have h := hyperbolic_contraction hinv.1 hinv.2.1.mapsTo
    (mem_ball_zero_iff.1 (hf.2.1.mapsTo hz')) (mem_ball_zero_iff.1 (hf.2.1.mapsTo hw'))
  rwa [hf.2.1.invOn_invFunOn.1 hz', hf.2.1.invOn_invFunOn.1 hw'] at h

end Math3.N5
