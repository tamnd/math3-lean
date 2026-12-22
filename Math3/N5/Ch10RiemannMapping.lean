/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.CompactConvergence
import Math3.N5.Ch09Conformal

/-!
# N5 Chapter 10: The Riemann Mapping Theorem

The statements of Chapter 10 of N5 Complex Analysis. A family of functions on an open set `U` is a
set `F : Set (ℂ → ℂ)`, and locally uniform convergence on `U` is Mathlib's
`TendstoLocallyUniformlyOn`.

Mathlib does not have the Riemann mapping theorem or Montel's theorem yet. These statements are
not stated here: the metric of locally uniform convergence `prop:rmt-metric` (the completeness
`thm:rmt-complete` is stated for Mathlib's uniformity of compact convergence instead), the
normality part of Montel's theorem `thm:rmt-montel`, `thm:rmt-injective-limit`, the Riemann
mapping theorem `thm:rmt-riemann-mapping` and `cor:rmt-two-classes`, the steps of its proof
`prop:rmt-extremal` and `prop:rmt-onto`, `thm:rmt-simply-connected`,
Carathéodory's theorem `thm:rmt-caratheodory`, the image of the Koebe function apart from its
value and derivative at `0`, the Koebe quarter theorem `thm:rmt-koebe-quarter` with
`cor:rmt-conformal-radius`, and Koebe's iteration `lem:rmt-koebe-step`,
`prop:rmt-koebe-bracket` and `thm:rmt-koebe-converges`.
-/

namespace Math3.N5

open Set Filter Topology

/-! ### Locally uniform convergence and normal families -/

/-- An exhaustion of the open set `U` is a sequence of compact sets `K n` with union `U`, with
each `K n` in the interior of `K (n + 1)`. Mathlib's `CompactExhaustion` is the same notion for
a whole space. -/
@[book "def:rmt-exhaustion"]
def IsExhaustionBook (K : ℕ → Set ℂ) (U : Set ℂ) : Prop :=
  (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) = U ∧ ∀ n, K n ⊆ interior (K (n + 1))

/-- A family `F` of functions on `U` is locally bounded when for each compact `K ⊆ U` there is
a bound `M` with `|f(z)| ≤ M` for all `f ∈ F` and all `z ∈ K`. -/
@[book "def:rmt-locally-bounded"]
def IsLocallyBoundedBook (F : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ f ∈ F, ∀ z ∈ K, ‖f z‖ ≤ M

/-- A family `F` of holomorphic functions on `U` is normal when each sequence in `F` has a
subsequence that converges locally uniformly on `U`. -/
@[book "def:rmt-normal-family"]
def IsNormalFamilyBook (F : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  (∀ f ∈ F, DifferentiableOn ℂ f U) ∧
    ∀ u : ℕ → ℂ → ℂ, (∀ n, u n ∈ F) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → ℂ, TendstoLocallyUniformlyOn (u ∘ φ) g atTop U

section CompleteEquicontinuous

open Metric

/-- The holomorphic functions on `U`, as a subset `H(U)` of the space `C(U, ℂ)` of the continuous
functions on `U`: the maps whose extension by `0` to `ℂ` is holomorphic on `U`. -/
def holomorphicCMapsBook (U : Set ℂ) : Set C(U, ℂ) :=
  {f | DifferentiableOn ℂ (Function.extend Subtype.val f 0) U}

/-- **Theorem (completeness), in part.** The space `C(U)` of the continuous functions on the open
set `U` is complete, and the set `H(U)` of the holomorphic functions on `U` is a closed subset.
So `H(U)` is complete as well.

In Lean: `C(U)` is Mathlib's `C(U, ℂ)` with its uniformity of compact convergence, not with the
metric `ρ` of `prop:rmt-metric`, which is not stated here. Both have the locally uniformly
convergent sequences as their convergent sequences. `H(U)` is `holomorphicCMapsBook U`. -/
@[book "thm:rmt-complete"]
theorem continuousMap_complete_holomorphic_closed {U : Set ℂ} (hU : IsOpen U) :
    CompleteSpace C(U, ℂ) ∧ IsClosed (holomorphicCMapsBook U) ∧
      CompleteSpace (holomorphicCMapsBook U) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hc : IsClosed (holomorphicCMapsBook U) := by
    refine isClosed_of_closure_subset fun f hf => ?_
    have := mem_closure_iff_nhdsWithin_neBot.1 hf
    have ht := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := holomorphicCMapsBook U) (a := f)))
    have e : ∀ (g : C(U, ℂ)) (x : U), Function.extend Subtype.val g 0 (x : ℂ) = g x :=
      fun g x => Subtype.val_injective.extend_apply _ _ x
    have h2 : TendstoLocallyUniformlyOn (fun g : C(U, ℂ) => Function.extend Subtype.val g 0)
        (Function.extend Subtype.val f 0) (𝓝[holomorphicCMapsBook U] f) U := by
      rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
      simp only [Function.comp_def, e]
      exact ht
    exact h2.differentiableOn (eventually_nhdsWithin_of_forall fun g hg => hg) hU
  exact ⟨inferInstance, hc, hc.completeSpace_coe⟩

/-- **Proposition (locally bounded families are equicontinuous).** Let `F` be a locally bounded
family of holomorphic functions on the open set `U`, and let `K ⊆ U` be compact. Then there is a
number `L` with `|f(z) - f(w)| ≤ L |z - w|` for all `f ∈ F` and all `z, w ∈ K` with
`|z - w| < r`, where `r > 0` depends only on `K` and `U`. In particular the restrictions of the
members of `F` to `K` form an equicontinuous family. -/
@[book "prop:rmt-equicontinuous"]
theorem locally_bounded_equicontinuous {U K : Set ℂ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hK : IsCompact K) :
    ∃ r > 0, ∀ F : Set (ℂ → ℂ), (∀ f ∈ F, DifferentiableOn ℂ f U) → IsLocallyBoundedBook F U →
      (∃ L : ℝ, ∀ f ∈ F, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r → ‖f z - f w‖ ≤ L * ‖z - w‖) ∧
        Equicontinuous fun (f : F) (z : K) => (f : ℂ → ℂ) z := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hδ2, fun F hF hb => ?_⟩
  obtain ⟨M, hM⟩ := hb _ hδU hK.cthickening
  have hLip : ∀ f ∈ F, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < δ / 2 →
      ‖f z - f w‖ ≤ max M 0 / (δ / 2) * ‖z - w‖ := by
    intro f hf z hz w hw hzw
    have hball : ∀ ζ ∈ ball z (δ / 2), closedBall ζ (δ / 2) ⊆ cthickening δ K := by
      intro ζ hζ y hy
      refine closedBall_subset_cthickening hz δ ?_
      rw [mem_closedBall] at hy ⊢
      rw [mem_ball] at hζ
      linarith [dist_triangle y ζ z]
    have hderiv : ∀ ζ ∈ ball z (δ / 2), ‖deriv f ζ‖ ≤ max M 0 / (δ / 2) := by
      intro ζ hζ
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ2
        (((hF f hf).mono hδU).diffContOnCl_ball (hball ζ hζ)) fun y hy => ?_
      exact (hM f hf y (hball ζ hζ (sphere_subset_closedBall hy))).trans (le_max_left _ _)
    have hdiff : ∀ ζ ∈ ball z (δ / 2), DifferentiableAt ℂ f ζ := fun ζ hζ =>
      (hF f hf).differentiableAt
        (hU.mem_nhds (hδU (hball ζ hζ (mem_closedBall_self hδ2.le))))
    have hmv := (convex_ball z (δ / 2)).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
      (mem_ball_self hδ2) (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hzw)
    rwa [norm_sub_rev (f w), norm_sub_rev w] at hmv
  refine ⟨⟨_, hLip⟩, fun x₀ => ?_⟩
  have hL : 0 ≤ max M 0 / (δ / 2) := div_nonneg (le_max_right _ _) hδ2.le
  have hL1 : 0 < max M 0 / (δ / 2) + 1 := by linarith
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min (δ / 2) (ε / (max M 0 / (δ / 2) + 1)), lt_min hδ2 (div_pos hε hL1),
    fun x hx f => ?_⟩
  have hx' : ‖(x₀ : ℂ) - x‖ < min (δ / 2) (ε / (max M 0 / (δ / 2) + 1)) := by
    rw [← dist_eq_norm, dist_comm]
    exact hx
  have h1 := hLip f f.2 x₀ x₀.2 x x.2 (hx'.trans_le (min_le_left _ _))
  have h2 := (lt_div_iff₀ hL1).1 (hx'.trans_le (min_le_right _ _))
  have hn := norm_nonneg ((x₀ : ℂ) - x)
  rw [dist_eq_norm]
  nlinarith

end CompleteEquicontinuous

/-- **Theorem (Montel's theorem), second part.** A locally uniform limit on an open set `U` of
holomorphic functions on `U` is holomorphic on `U`. So the limits of the convergent sequences of
a family of holomorphic functions are holomorphic.

In Lean: Mathlib's `TendstoLocallyUniformlyOn.differentiableOn`. That a locally bounded family is
normal is not stated here. -/
@[book "thm:rmt-montel"]
theorem montel_limit {F : Set (ℂ → ℂ)} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ f ∈ F, DifferentiableOn ℂ f U) {u : ℕ → ℂ → ℂ} (hu : ∀ n, u n ∈ F) {g : ℂ → ℂ}
    (hg : TendstoLocallyUniformlyOn u g atTop U) : DifferentiableOn ℂ g U :=
  hg.differentiableOn (Eventually.of_forall fun n => hF _ (hu n)) hU

/-! ### Square roots and the Riemann mapping theorem -/

section RiemannMap

open Metric ComplexConjugate

/-- **Proposition (square roots of injective maps).** Let `U` be a simply connected region, and
let `f` be holomorphic on `U` with no zeros. Then there is a holomorphic `h` on `U` with
`h² = f`. If `f` is injective, then `h` is injective, and the sets `h(U)` and `-h(U)` do not
meet.

In Lean: `U` is an open set with Mathlib's `IsSimplyConnected U`, as in `exists_log_root`. That
`h(U)` and `-h(U)` do not meet is stated as `h(z) ≠ -h(w)` for all `z, w ∈ U`. -/
@[book "prop:rmt-square-root"]
theorem exists_holomorphic_sqrt {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (h0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ z ∈ U, h z ^ 2 = f z) ∧
      (InjOn f U → InjOn h U ∧ ∀ z ∈ U, ∀ w ∈ U, h z ≠ -h w) := by
  obtain ⟨-, hroot⟩ := exists_log_root hUc hUo hf.continuousOn
    (fun ⟨z, hz, hz0⟩ => h0 z hz hz0)
  obtain ⟨h, hc, hsq⟩ := hroot 2 two_ne_zero
  have hne : ∀ z ∈ U, h z ≠ 0 := fun z hz h' =>
    h0 z hz (by rw [← hsq z, h', zero_pow two_ne_zero])
  have hd : DifferentiableOn ℂ h U := by
    intro z hz
    have hs : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * h z) (h z) := by
      simpa using hasStrictDerivAt_pow 2 (h z)
    have h2 : (2 : ℂ) * h z ≠ 0 := mul_ne_zero two_ne_zero (hne z hz)
    have hL := hs.to_localInverse h2
    have hev : (hs.localInverse (fun w : ℂ => w ^ 2) (2 * h z) (h z) h2 ∘ f) =ᶠ[𝓝 z] h := by
      filter_upwards [(hc.continuousAt (hUo.mem_nhds hz)).tendsto.eventually
        (hs.eventually_left_inverse h2)] with w hw
      rw [Function.comp_apply, ← hsq w]
      exact hw
    have hLd : DifferentiableAt ℂ (hs.localInverse (fun w : ℂ => w ^ 2) (2 * h z) (h z) h2)
        (f z) := by
      rw [← hsq z]
      exact hL.hasDerivAt.differentiableAt
    exact ((hLd.comp z (hf.differentiableAt (hUo.mem_nhds hz))).congr_of_eventuallyEq
      hev.symm).differentiableWithinAt
  refine ⟨h, hd, fun z _ => hsq z, fun hinj => ⟨?_, ?_⟩⟩
  · intro z hz w hw hzw
    exact hinj hz hw (by rw [← hsq z, ← hsq w, hzw])
  · intro z hz w hw hzw
    have hzw' : z = w := hinj hz hw (by rw [← hsq z, ← hsq w, hzw]; ring)
    subst hzw'
    exact hne z hz (by linear_combination hzw / 2)

open scoped ComplexOrder in
/-- **Theorem (uniqueness of the normalized map).** Let `f₁` and `f₂` be conformal maps of a
region `U` onto `𝔻` with `f₁(a) = f₂(a) = 0` and `f₁'(a) > 0`, `f₂'(a) > 0`. Then `f₁ = f₂`.

In Lean: `f₁'(a) > 0` uses the partial order on `ℂ` of `ComplexOrder`, and `f₁ = f₂` means that
the two maps agree on `U`. -/
@[book "thm:rmt-uniqueness"]
theorem riemann_map_unique {U : Set ℂ} (hU : IsRegionBook U) {a : ℂ} (ha : a ∈ U)
    {f₁ f₂ : ℂ → ℂ} (h₁ : IsConformalOntoBook f₁ U (ball 0 1))
    (h₂ : IsConformalOntoBook f₂ U (ball 0 1)) (h₁a : f₁ a = 0) (h₂a : f₂ a = 0)
    (h₁' : 0 < deriv f₁ a) (h₂' : 0 < deriv f₂ a) : EqOn f₁ f₂ U := by
  obtain ⟨hinv₁, hder₁, -, -⟩ := conformal_inverse hU.1 h₁
  obtain ⟨hinv₂, -, -, -⟩ := conformal_inverse hU.1 h₂
  set g₁ := Function.invFunOn f₁ U with hg₁
  set g₂ := Function.invFunOn f₂ U with hg₂
  have hT : IsConformalOntoBook (f₂ ∘ g₁) (ball 0 1) (ball 0 1) :=
    (conformal_inverse isOpen_ball hinv₁).2.2.2 _ _ h₂
  have hS : IsConformalOntoBook (f₁ ∘ g₂) (ball 0 1) (ball 0 1) :=
    (conformal_inverse isOpen_ball hinv₂).2.2.2 _ _ h₁
  have hgf₁ : ∀ z ∈ U, g₁ (f₁ z) = z := fun z hz => h₁.2.1.invOn_invFunOn.1 hz
  have hfg₁ : ∀ w ∈ ball (0 : ℂ) 1, f₁ (g₁ w) = w := fun w hw => h₁.2.1.invOn_invFunOn.2 hw
  have hgf₂ : ∀ z ∈ U, g₂ (f₂ z) = z := fun z hz => h₂.2.1.invOn_invFunOn.1 hz
  have hg₁0 : g₁ 0 = a := by rw [← h₁a]; exact hgf₁ a ha
  have hg₂0 : g₂ 0 = a := by rw [← h₂a]; exact hgf₂ a ha
  have hT0 : (f₂ ∘ g₁) 0 = 0 := by rw [Function.comp_apply, hg₁0, h₂a]
  have hS0 : (f₁ ∘ g₂) 0 = 0 := by rw [Function.comp_apply, hg₂0, h₁a]
  have hTm : MapsTo (f₂ ∘ g₁) (ball 0 1) (closedBall 0 1) :=
    hT.2.1.mapsTo.mono_right ball_subset_closedBall
  have hSm : MapsTo (f₁ ∘ g₂) (ball 0 1) (closedBall 0 1) :=
    hS.2.1.mapsTo.mono_right ball_subset_closedBall
  have hTn : ∀ z ∈ ball (0 : ℂ) 1, ‖(f₂ ∘ g₁) z‖ = ‖z‖ := by
    intro z hz
    refine le_antisymm ((schwarz_lemma hT.1 hTm hT0).1 z (mem_ball_zero_iff.1 hz)) ?_
    have hST : (f₁ ∘ g₂) ((f₂ ∘ g₁) z) = z := by
      simp only [Function.comp_apply]
      rw [hgf₂ _ (hinv₁.2.1.mapsTo hz), hfg₁ z hz]
    calc ‖z‖ = ‖(f₁ ∘ g₂) ((f₂ ∘ g₁) z)‖ := by rw [hST]
      _ ≤ ‖(f₂ ∘ g₁) z‖ :=
        (schwarz_lemma hS.1 hSm hS0).1 _ (mem_ball_zero_iff.1 (hT.2.1.mapsTo hz))
  have hz₀ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hds : ‖dslope (f₂ ∘ g₁) 0 (1 / 2)‖ = 1 / 1 := by
    rw [dslope_of_ne _ (by norm_num), slope_def_field, hT0, sub_zero, sub_zero, norm_div,
      hTn _ hz₀, div_self (by norm_num), div_one]
  obtain ⟨C, hCn, hC⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hT.1
    (by rw [hT0]; exact hTm) ⟨_, hz₀, hds⟩
  have hd₁ := hder₁ a ha
  rw [h₁a] at hd₁
  have hd₂ : HasDerivAt f₂ (deriv f₂ a) (g₁ 0) := by
    rw [hg₁0]
    exact (h₂.1.differentiableAt (hU.1.mem_nhds ha)).hasDerivAt
  have hTd' : HasDerivAt (f₂ ∘ g₁) C 0 := by
    refine (hasDerivAt_mul_const C).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [hC hz]
    simp only [hT0, sub_zero, smul_eq_mul, zero_add]
  have hCeq : C = deriv f₂ a * (deriv f₁ a)⁻¹ := hTd'.unique (hd₂.comp 0 hd₁)
  obtain ⟨hr₁, hi₁⟩ := Complex.pos_iff.1 h₁'
  obtain ⟨hr₂, hi₂⟩ := Complex.pos_iff.1 h₂'
  set r₁ := (deriv f₁ a).re with hr₁_def
  set r₂ := (deriv f₂ a).re with hr₂_def
  have e₁ : deriv f₁ a = (r₁ : ℂ) := Complex.ext (by simp [r₁]) (by simp [← hi₁])
  have e₂ : deriv f₂ a = (r₂ : ℂ) := Complex.ext (by simp [r₂]) (by simp [← hi₂])
  have hCr : C = ((r₂ / r₁ : ℝ) : ℂ) := by
    rw [hCeq, e₁, e₂]
    push_cast
    ring
  have hpos : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  have hone : r₂ / r₁ = 1 := by
    rw [hCr, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hCn
    linarith
  have hC1 : C = 1 := by rw [hCr, hone, Complex.ofReal_one]
  intro z hz
  have h := hC (h₁.2.1.mapsTo hz)
  simp only [Function.comp_apply, hgf₁ z hz, hg₁0, h₂a, hC1, sub_zero, smul_eq_mul, mul_one,
    zero_add] at h
  exact h.symm

/-- A holomorphic injective map `f` of `U` into `𝔻`, followed by `φ_{f(a)}`, is a holomorphic
injective map of `U` into `𝔻` with the value `0` at `a`. -/
private theorem disc_map_comp_injOn {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ} (ha : a ∈ U)
    (hfd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hmaps : MapsTo f U (ball 0 1)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ InjOn g U ∧ MapsTo g U (ball 0 1) ∧ g a = 0 := by
  have hc : ‖f a‖ < 1 := mem_ball_zero_iff.1 (hmaps ha)
  have hden : ∀ z ∈ U, 1 - conj (f a) * f z ≠ 0 := by
    intro z hz h0
    have hz1 : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hmaps hz)
    have h1 : conj (f a) * f z = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_conj, norm_one] at h2
    nlinarith [norm_nonneg (f a), norm_nonneg (f z)]
  have hcc : (1 : ℂ) - conj (f a) * f a ≠ 0 := by
    rw [Complex.conj_mul']
    intro h0
    have h1 : ((‖f a‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; linear_combination -h0
    have h2 : ‖f a‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg (f a)]
  refine ⟨fun z => (f z - f a) / (1 - conj (f a) * f z), fun z hz => ?_, ?_, ?_, ?_⟩
  · exact ((hfd z hz).sub_const _).div (((hfd z hz).const_mul _).const_sub 1) (hden z hz)
  · intro z hz w hw hzw
    apply hinj hz hw
    have hzw' := (div_eq_div_iff (hden z hz) (hden w hw)).1 hzw
    have hm : (f z - f w) * (1 - conj (f a) * f a) = 0 := by linear_combination hzw'
    exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right hcc)
  · intro z hz
    exact mem_ball_zero_iff.2 (disc_map_mapsTo hc (mem_ball_zero_iff.1 (hmaps hz))).1
  · simp only [sub_self, zero_div]

/-- **Proposition (a first map).** Let `U ≠ ℂ` be a simply connected region and `a ∈ U`. Then the
family `𝒮_a` of the injective holomorphic maps `g` of `U` into `𝔻` with `g(a) = 0` is not
empty.

In Lean: `U` is an open set with Mathlib's `IsSimplyConnected U`, and the family is written
out. -/
@[book "prop:rmt-nonempty"]
theorem riemann_family_nonempty {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hU : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ InjOn g U ∧ MapsTo g U (ball 0 1) ∧ g a = 0 := by
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem U).1 hU
  have hbU : ∀ z ∈ U, z - b ≠ 0 := fun z hz h0 => hb (sub_eq_zero.1 h0 ▸ hz)
  obtain ⟨h, hd, hsq, hinj⟩ := exists_holomorphic_sqrt hUo hUc (f := fun z => z - b)
    (differentiableOn_id.sub_const b) hbU
  obtain ⟨hhinj, hneg⟩ := hinj fun z _ w _ hzw => sub_left_injective hzw
  have hsq' : ∀ z ∈ U, h z ^ 2 = z - b := hsq
  have hs : HasStrictDerivAt h (deriv h a) a := ((hd.analyticOnNhd hUo) a ha).hasStrictDerivAt
  have hda : deriv h a ≠ 0 := by
    intro h0
    have h1 := hs.hasDerivAt.pow 2
    rw [h0, mul_zero] at h1
    have h2 : HasDerivAt (fun z => h z ^ 2) 1 a := by
      refine ((hasDerivAt_id a).sub_const b).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds ha] with z hz
      exact hsq' z hz
    exact zero_ne_one (h1.unique h2)
  have himg : h '' U ∈ 𝓝 (h a) := by
    rw [← hs.map_nhds_eq hda]
    exact image_mem_map (hUo.mem_nhds ha)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 himg
  have hfar : ∀ z ∈ U, ρ ≤ ‖h z + h a‖ := by
    intro z hz
    by_contra hlt
    have hmem : -h z ∈ ball (h a) ρ := by
      rw [mem_ball, dist_eq_norm, show -h z - h a = -(h z + h a) by ring, norm_neg]
      exact not_le.1 hlt
    obtain ⟨w, hw, hwz⟩ := hball hmem
    exact hneg z hz w hw (by rw [hwz]; ring)
  have hden0 : ∀ z ∈ U, h z + h a ≠ 0 := fun z hz h0 => by
    have := hfar z hz
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((ρ / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast (half_pos hρ).ne'
  have hcn : ‖c‖ = ρ / 2 := by rw [hc, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
  refine disc_map_comp_injOn ha (f := fun z => c / (h z + h a)) (fun z hz => ?_)
    (fun z hz w hw hzw => ?_) (fun z hz => ?_)
  · exact (differentiableWithinAt_const c).div ((hd z hz).add_const (h a)) (hden0 z hz)
  · have e := mul_left_cancel₀ hc0 ((div_eq_div_iff (hden0 z hz) (hden0 w hw)).1 hzw)
    exact hhinj hz hw (add_right_cancel e).symm
  · change c / (h z + h a) ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_div, hcn, div_lt_one (norm_pos_iff.2 (hden0 z hz))]
    linarith [hfar z hz]

end RiemannMap

/-! ### The Koebe function -/

/-- The Koebe function `k(z) = z/(1 - z)²` on the unit disc. -/
@[book "def:rmt-koebe-function"]
noncomputable def koebeBook (z : ℂ) : ℂ :=
  z / (1 - z) ^ 2

/-- **Proposition (the image of the Koebe function), in part.** `k(0) = 0` and `k'(0) = 1`.

That `k` is univalent on the disc with the image `ℂ \ (-∞, -1/4]` is not stated here. -/
@[book "prop:rmt-koebe-image"]
theorem koebe_zero : koebeBook 0 = 0 ∧ HasDerivAt koebeBook 1 0 := by
  refine ⟨by rw [koebeBook, zero_div], ?_⟩
  have h1 : HasDerivAt (fun z : ℂ => (1 - z) ^ 2) (-2) 0 := by
    have h2 := ((hasDerivAt_id' (0 : ℂ)).const_sub 1).pow 2
    convert h2 using 1
    norm_num
  have h := (hasDerivAt_id' (0 : ℂ)).div h1 (by norm_num)
  rw [show koebeBook = fun z => z / (1 - z) ^ 2 from rfl]
  convert h using 1
  norm_num

end Math3.N5
