/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Modular
import Math3.N5.Ch12GammaZeta

/-!
# N5 Chapter 13: Elliptic Functions

The statements of Chapter 13 of N5 Complex Analysis. A lattice is given in Mathlib by a
`PeriodPair` `L`: two complex numbers `L.ω₁` and `L.ω₂` that are linearly independent over `ℝ`.
The lattice is `L.lattice`, and `L.weierstrassP`, `L.derivWeierstrassP`, `L.G`, `L.g₂` and `L.g₃`
are `℘`, `℘'`, the Eisenstein series and the invariants. Mathlib sums `℘` and `G_k` over the whole
lattice, and the term of `0` is `1/z²` and `0`, as in the book.

These statements are not stated here: the theorems of Liouville `thm:ell-residue-sum` and
`thm:ell-zeros-poles` with their corollaries, `thm:ell-rational-in-wp`, `thm:ell-addition`,
`prop:ell-torus-curve`, `prop:ell-similar-lattices`, `thm:ell-abel`, `thm:ell-uniformization`
and `thm:ell-agm-period`.
-/

namespace Math3.N5

open Set Filter Topology Metric

/-! ### Lattices and elliptic functions -/

/-- The lattice `Λ = ℤω₁ + ℤω₂` of a pair of periods, Mathlib's `PeriodPair.lattice`. -/
@[book "def:ell-lattice"]
abbrev latticeBook (L : PeriodPair) : Submodule ℤ ℂ :=
  L.lattice

/-- The points of the lattice are the sums `mω₁ + nω₂` with integers `m` and `n`. -/
theorem mem_latticeBook {L : PeriodPair} {x : ℂ} :
    x ∈ latticeBook L ↔ ∃ m n : ℤ, m * L.ω₁ + n * L.ω₂ = x :=
  PeriodPair.mem_lattice

open ComplexConjugate in
/-- **Lemma (lattice points stay apart).** Let `A = |Im(ω̄₁ω₂)|` and
`h = A / max(|ω₁|, |ω₂|)`. For all integers `m, n`, `|mω₁ + nω₂| ≥ h max(|m|, |n|)`. In
particular, a bounded set contains only finitely many points of `Λ`, and `|ω| ≥ h` for
`ω ∈ Λ \ {0}`.

In Lean: the finiteness is proved from the discreteness of Mathlib's lattice. -/
@[book "lem:ell-lattice-bound"]
theorem lattice_points_apart (L : PeriodPair) :
    (∀ m n : ℤ, |(conj L.ω₁ * L.ω₂).im| / max ‖L.ω₁‖ ‖L.ω₂‖ * max |(m : ℝ)| |(n : ℝ)| ≤
      ‖(m : ℂ) * L.ω₁ + n * L.ω₂‖) ∧
    (∀ s : Set ℂ, Bornology.IsBounded s → (s ∩ L.lattice).Finite) ∧
    ∀ ω ∈ L.lattice, ω ≠ 0 → |(conj L.ω₁ * L.ω₂).im| / max ‖L.ω₁‖ ‖L.ω₂‖ ≤ ‖ω‖ := by
  have key : ∀ m n : ℤ, |(conj L.ω₁ * L.ω₂).im| * max |(m : ℝ)| |(n : ℝ)| ≤
      max ‖L.ω₁‖ ‖L.ω₂‖ * ‖(m : ℂ) * L.ω₁ + n * L.ω₂‖ := by
    intro m n
    set x := (m : ℂ) * L.ω₁ + n * L.ω₂ with hx
    have h1 : (conj L.ω₁ * x).im = n * (conj L.ω₁ * L.ω₂).im := by
      simp only [hx, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.intCast_re, Complex.intCast_im]
      ring
    have h2 : (conj L.ω₂ * x).im = -(m * (conj L.ω₁ * L.ω₂).im) := by
      simp only [hx, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.intCast_re, Complex.intCast_im]
      ring
    have b1 : |(n : ℝ)| * |(conj L.ω₁ * L.ω₂).im| ≤ ‖L.ω₁‖ * ‖x‖ := by
      rw [← abs_mul, ← h1, ← Complex.norm_conj L.ω₁, ← norm_mul]
      exact Complex.abs_im_le_norm _
    have b2 : |(m : ℝ)| * |(conj L.ω₁ * L.ω₂).im| ≤ ‖L.ω₂‖ * ‖x‖ := by
      rw [← abs_mul, ← abs_neg, ← h2, ← Complex.norm_conj L.ω₂, ← norm_mul]
      exact Complex.abs_im_le_norm _
    have hx0 := norm_nonneg x
    rcases le_total |(m : ℝ)| |(n : ℝ)| with h | h
    · rw [max_eq_right h, mul_comm]
      exact b1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
    · rw [max_eq_left h, mul_comm]
      exact b2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
  have part1 : ∀ m n : ℤ,
      |(conj L.ω₁ * L.ω₂).im| / max ‖L.ω₁‖ ‖L.ω₂‖ * max |(m : ℝ)| |(n : ℝ)| ≤
        ‖(m : ℂ) * L.ω₁ + n * L.ω₂‖ := by
    intro m n
    by_cases hM : max ‖L.ω₁‖ ‖L.ω₂‖ = 0
    · simp [hM]
    have hM' : 0 < max ‖L.ω₁‖ ‖L.ω₂‖ :=
      lt_of_le_of_ne (le_max_of_le_left (norm_nonneg _)) (Ne.symm hM)
    rw [div_mul_eq_mul_div, div_le_iff₀ hM']
    linarith [key m n]
  refine ⟨part1, fun s hs =>
    Metric.finite_isBounded_inter_isClosed
      (isDiscrete_iff_discreteTopology.2 (inferInstanceAs (DiscreteTopology L.lattice)))
      hs L.isClosed_lattice,
    fun ω hω hω0 => ?_⟩
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hω
  have hK : 1 ≤ max |(m : ℝ)| |(n : ℝ)| := by
    by_cases hm : m = 0
    · subst hm
      have hn : n ≠ 0 := by
        rintro rfl
        simp at hω0
      exact le_max_of_le_right (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn)
    · exact le_max_of_le_left (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm)
  have hh : 0 ≤ |(conj L.ω₁ * L.ω₂).im| / max ‖L.ω₁‖ ‖L.ω₂‖ := by positivity
  calc |(conj L.ω₁ * L.ω₂).im| / max ‖L.ω₁‖ ‖L.ω₂‖
      = |(conj L.ω₁ * L.ω₂).im| / max ‖L.ω₁‖ ‖L.ω₂‖ * 1 := (mul_one _).symm
    _ ≤ |(conj L.ω₁ * L.ω₂).im| / max ‖L.ω₁‖ ‖L.ω₂‖ * max |(m : ℝ)| |(n : ℝ)| :=
      mul_le_mul_of_nonneg_left hK hh
    _ ≤ _ := part1 m n

/-- The fundamental parallelogram `P_a = {a + sω₁ + tω₂ : 0 ≤ s < 1, 0 ≤ t < 1}`. -/
@[book "def:ell-fundamental-parallelogram"]
def fundamentalParallelogramBook (L : PeriodPair) (a : ℂ) : Set ℂ :=
  {z | ∃ s t : ℝ, s ∈ Ico (0 : ℝ) 1 ∧ t ∈ Ico (0 : ℝ) 1 ∧ z = a + s * L.ω₁ + t * L.ω₂}

/-- **Proposition (convergence of lattice sums).** For `s > 2` the sum `∑ |ω|^{-s}` over the
lattice converges.

In Lean: Mathlib's `ZLattice.summable_norm_rpow`, with the rank `2` of the lattice. In Lean the term
of `ω = 0` is `0`.

Partial: The divergence for `s ≤ 2` and the bound of the tail are left out. -/
@[book "prop:ell-lattice-sum"]
theorem lattice_sum (L : PeriodPair) {s : ℝ} (hs : 2 < s) :
    Summable fun l : L.lattice => ‖(l : ℂ)‖ ^ (-s) :=
  ZLattice.summable_norm_rpow L.lattice (-s) (by
    rw [ZLattice.rank ℝ L.lattice, Complex.finrank_real_complex]
    push_cast
    linarith)

/-- An elliptic function for `Λ`: a meromorphic function `f` on `ℂ` with `f(z + ω) = f(z)` for
all `z` and all `ω ∈ Λ`. -/
@[book "def:ell-elliptic-function"]
def IsEllipticBook (L : PeriodPair) (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z

/-- **Theorem (Liouville's first theorem).** An elliptic function without poles is constant.

In Lean: `f` is entire and has the periods of `L`. Each value of `f` is a value on the closure of a
fundamental domain, which is compact, so `f` is bounded, and Liouville's theorem
`Differentiable.apply_eq_apply_of_bounded` applies. -/
@[book "thm:ell-liouville-constant"]
theorem elliptic_entire_const (L : PeriodPair) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) : ∃ c, ∀ z, f z = c := by
  have hK : IsCompact (closure (ZSpan.fundamentalDomain L.basis)) :=
    (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
  have hb : Bornology.IsBounded (range f) := by
    refine (hK.image hf.continuous).isBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨ZSpan.fract L.basis x, subset_closure (ZSpan.fract_mem_fundamentalDomain _ x), ?_⟩
    have hfl : (ZSpan.floor L.basis x : ℂ) ∈ L.lattice := by
      rw [L.lattice_eq_span_range_basis]
      exact (ZSpan.floor L.basis x).2
    have h := hp (ZSpan.fract L.basis x) _ hfl
    rw [ZSpan.fract_apply, sub_add_cancel] at h
    rw [ZSpan.fract_apply]
    exact h.symm
  exact ⟨f 0, fun z => hf.apply_eq_apply_of_bounded hb z 0⟩

/-- **Corollary (equal principal parts).** If two elliptic functions for `Λ` have the same poles
with the same principal parts, they differ by a constant.

In Lean: that `f` and `g` have the same poles with the same principal parts is stated as: the
difference `f - g` has a nonnegative order (Mathlib's `meromorphicOrderAt`) at each point, so the
principal parts cancel. The values of `f` and `g` at their poles are arbitrary in Lean, so the
conclusion is that `f - g` is equal to the constant on a punctured neighbourhood of each point. -/
@[book "cor:ell-same-poles"]
theorem elliptic_same_principal_parts (L : PeriodPair) {f g : ℂ → ℂ} (hf : IsEllipticBook L f)
    (hg : IsEllipticBook L g) (hfg : ∀ z, 0 ≤ meromorphicOrderAt (f - g) z) :
    ∃ c, ∀ z, ∀ᶠ w in 𝓝[≠] z, f w - g w = c := by
  have hdm : ∀ z, MeromorphicAt (f - g) z := fun z => (hf.1 z).sub (hg.1 z)
  -- Near each point, off the point, `f - g` is equal to a function analytic at the point.
  have hloc : ∀ z, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z ∧ (f - g) =ᶠ[𝓝[≠] z] G := fun z =>
    ⟨toMeromorphicNFAt (f - g) z,
      (hdm z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 (hfg z),
      (hdm z).eq_nhdsNE_toMeromorphicNFAt⟩
  choose G hGa hGe using hloc
  -- `D z` is the limit of `f - g` at `z`.
  let D : ℂ → ℂ := fun z => G z z
  have hlim : ∀ z, Tendsto (f - g) (𝓝[≠] z) (𝓝 (D z)) := fun z =>
    ((hGa z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hGe z).symm
  have hDG : ∀ z, D =ᶠ[𝓝 z] G z := by
    intro z
    have h2 : ∀ᶠ w in 𝓝 z, w ≠ z → (f - g) =ᶠ[𝓝[≠] w] G z := by
      filter_upwards [(eventually_nhdsWithin_iff.1 (hGe z)).eventually_nhds] with w hw hwz
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hw, isOpen_compl_singleton.mem_nhds hwz] with u hu huz
      exact hu huz
    filter_upwards [(hGa z).eventually_analyticAt, h2] with w hw1 hw2
    by_cases hwz : w = z
    · subst hwz
      rfl
    · exact tendsto_nhds_unique (hlim w)
        ((hw1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hw2 hwz).symm)
  have hDd : Differentiable ℂ D := fun z =>
    (hGa z).differentiableAt.congr_of_eventuallyEq (hDG z)
  have hDp : ∀ z, ∀ l ∈ L.lattice, D (z + l) = D z := by
    intro z l hl
    refine tendsto_nhds_unique (hlim (z + l)) ?_
    have hshift : Tendsto (fun u => u - l) (𝓝[≠] (z + l)) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuous_sub_right l).tendsto (z + l)
        rw [add_sub_cancel_right] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
        intro h
        exact hu (by rw [← h, sub_add_cancel])
    refine ((hlim z).comp hshift).congr fun u => ?_
    have h1 := hf.2 (u - l) l hl
    have h2 := hg.2 (u - l) l hl
    rw [sub_add_cancel] at h1 h2
    change f (u - l) - g (u - l) = f u - g u
    rw [h1, h2]
  obtain ⟨c, hc⟩ := elliptic_entire_const L hDd hDp
  refine ⟨c, fun z => ?_⟩
  filter_upwards [hGe z, (hDG z).filter_mono nhdsWithin_le_nhds] with w h1 h2
  rw [← hc w, h2]
  exact h1

/-- **Definition (order of an elliptic function).** The order of an elliptic function `f` is the
number of its poles in a fundamental parallelogram `P_a`, each counted with its order.

In Lean: the order is defined for the parallelogram `P_a` with a given `a`; that it does not depend
on `a` is not stated here. A pole is `IsPoleBook` and its order is `poleOrderBook`. The sum is a
`finsum`, which is `0` when the set of poles in `P_a` is infinite. -/
@[book "def:ell-order"]
noncomputable def ellipticOrderBook (L : PeriodPair) (f : ℂ → ℂ) (a : ℂ) : ℤ :=
  ∑ᶠ z ∈ {z ∈ fundamentalParallelogramBook L a | IsPoleBook f z}, poleOrderBook f z

/-- The derivative of the segment `t ↦ b + tw`. -/
theorem deriv_segment_book (b w : ℂ) (t : ℝ) : deriv (fun t : ℝ => b + t * w) t = w := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const w).const_add b
  simpa using h.deriv

/-- The integral of `g` over the boundary `∂P_a` of the fundamental parallelogram, the closed
polygon through `a`, `a + ω₁`, `a + ω₁ + ω₂` and `a + ω₂`: the sum of the contour integrals over
its four sides `t ↦ p + t (q - p)`, `0 ≤ t ≤ 1`. -/
noncomputable def parallelogramBoundaryIntegralBook (L : PeriodPair) (a : ℂ) (g : ℂ → ℂ) : ℂ :=
  contourIntegralBook g (fun t => a + t * L.ω₁) 0 1 +
    contourIntegralBook g (fun t => a + L.ω₁ + t * L.ω₂) 0 1 +
    contourIntegralBook g (fun t => a + L.ω₁ + L.ω₂ + t * -L.ω₁) 0 1 +
    contourIntegralBook g (fun t => a + L.ω₂ + t * -L.ω₂) 0 1

/-- **Lemma (opposite sides cancel).** Let `g` be continuous on `∂P_a` and periodic for `Λ` where
it is defined near `∂P_a`. Then `∫_{∂P_a} g(z) dz = 0`.

In Lean: the integral is `parallelogramBoundaryIntegralBook`. The periodicity is used only on
`∂P_a`: `g(z + ω₂) = g(z)` for `z` on the side from `a` to `a + ω₁`, and `g(z + ω₁) = g(z)` for
`z` on the side from `a` to `a + ω₂`. Continuity is not needed: the integrals over opposite sides
cancel as Lean integrals in any case. -/
@[book "lem:ell-opposite-sides"]
theorem parallelogram_opposite_sides (L : PeriodPair) (a : ℂ) {g : ℂ → ℂ}
    (hp₁ : ∀ s ∈ Icc (0 : ℝ) 1, g (a + s * L.ω₁ + L.ω₂) = g (a + s * L.ω₁))
    (hp₂ : ∀ s ∈ Icc (0 : ℝ) 1, g (a + s * L.ω₂ + L.ω₁) = g (a + s * L.ω₂)) :
    parallelogramBoundaryIntegralBook L a g = 0 := by
  have h3 : ∫ t in (0 : ℝ)..1, -L.ω₁ • g (a + L.ω₁ + L.ω₂ + t * -L.ω₁) =
      -∫ t in (0 : ℝ)..1, L.ω₁ • g (a + t * L.ω₁) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => L.ω₁ • g (a + s * L.ω₁)) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hs : (1 - t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e : a + L.ω₁ + L.ω₂ + t * -L.ω₁ = a + ((1 - t : ℝ) : ℂ) * L.ω₁ + L.ω₂ := by
      push_cast
      ring
    simp only [e, hp₁ _ hs, neg_smul]
  have h4 : ∫ t in (0 : ℝ)..1, -L.ω₂ • g (a + L.ω₂ + t * -L.ω₂) =
      -∫ t in (0 : ℝ)..1, L.ω₂ • g (a + L.ω₁ + t * L.ω₂) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => L.ω₂ • g (a + L.ω₁ + s * L.ω₂)) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hs : (1 - t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e1 : a + L.ω₂ + t * -L.ω₂ = a + ((1 - t : ℝ) : ℂ) * L.ω₂ := by
      push_cast
      ring
    have e2 : a + L.ω₁ + ((1 - t : ℝ) : ℂ) * L.ω₂ = a + ((1 - t : ℝ) : ℂ) * L.ω₂ + L.ω₁ := by
      ring
    simp only [e1, e2, hp₂ _ hs, neg_smul]
  simp only [parallelogramBoundaryIntegralBook, contourIntegralBook, deriv_segment_book]
  rw [h3, h4]
  ring

/-- The complex torus `ℂ/Λ`. -/
@[book "def:ell-torus"]
abbrev torusBook (L : PeriodPair) : Type :=
  ℂ ⧸ L.lattice.toAddSubgroup

/-! ### The Weierstrass function -/

/-- The Weierstrass function `℘(z) = 1/z² + ∑' (1/(z - ω)² - 1/ω²)`, Mathlib's
`PeriodPair.weierstrassP`. -/
@[book "def:ell-wp"]
noncomputable abbrev weierstrassPBook (L : PeriodPair) : ℂ → ℂ :=
  L.weierstrassP

/-- **Theorem (`℘` is elliptic).** `℘` is even, has the periods of `Λ`, is meromorphic, and has a
pole of order `2` at each lattice point. `℘'` is odd and has the periods of `Λ`.

In Lean: Mathlib's `PeriodPair.weierstrassP_neg`, `weierstrassP_add_coe`,
`meromorphic_weierstrassP`, `order_weierstrassP`, `derivWeierstrassP_neg` and
`derivWeierstrassP_add_coe`.

Partial: That `℘` has the order `2` and `℘'` the order `3` as elliptic functions is left out. -/
@[book "thm:ell-wp-elliptic"]
theorem weierstrassP_elliptic (L : PeriodPair) :
    (∀ z, L.weierstrassP (-z) = L.weierstrassP z) ∧
      IsEllipticBook L L.weierstrassP ∧
      (∀ l ∈ L.lattice, meromorphicOrderAt L.weierstrassP l = -2) ∧
      (∀ z, L.derivWeierstrassP (-z) = -L.derivWeierstrassP z) ∧
      IsEllipticBook L L.derivWeierstrassP :=
  ⟨L.weierstrassP_neg,
    ⟨L.meromorphic_weierstrassP, fun z l hl => L.weierstrassP_add_coe z ⟨l, hl⟩⟩,
    L.order_weierstrassP, L.derivWeierstrassP_neg,
    ⟨L.meromorphic_derivWeierstrassP, fun z l hl => L.derivWeierstrassP_add_coe z ⟨l, hl⟩⟩⟩

/-- **Proposition (the Laurent series of `℘`).** Let `r = min {|ω| : ω ∈ Λ, ω ≠ 0}`. For
`0 < |z| < r`, `℘(z) = 1/z² + ∑_{n ≥ 1} (2n + 1) G_{2n+2} z^{2n}`.

In Lean: the condition `|z| < r` is `‖z‖ < ‖ω‖` for all `ω ∈ Λ \ {0}`, the sum is indexed by
`n + 1` with `n ≥ 0`, and `z = 0` is allowed, where both sides are `0` in Lean. The proof uses
Mathlib's power series `PeriodPair.weierstrassPExceptSeries` of `℘(z) - 1/z²` at `0`. -/
@[book "prop:ell-wp-laurent"]
theorem weierstrassP_laurent (L : PeriodPair) {z : ℂ}
    (hz : ∀ l ∈ L.lattice, l ≠ 0 → ‖z‖ < ‖l‖) :
    HasSum (fun n : ℕ => (2 * (n + 1) + 1 : ℂ) * L.G (2 * (n + 1) + 2) * z ^ (2 * (n + 1)))
      (L.weierstrassP z - 1 / z ^ 2) := by
  have h := L.weierstrassPExceptSeries_hasSum 0 z 0 (fun l hl => by simpa using hz l l.2 hl)
  have hE : L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
    have h0 := L.weierstrassPExcept_def 0 z
    simp only [ZeroMemClass.coe_zero, sub_zero] at h0
    rw [h0]
    simp
    ring
  rw [hE] at h
  have hcoef : ∀ i, (L.weierstrassPExceptSeries 0 0).coeff i * (z - 0) ^ i =
      if i = 0 then 0 else (i + 1) * L.G (i + 2) * z ^ i := by
    intro i
    simp only [PeriodPair.weierstrassPExceptSeries, FormalMultilinearSeries.coeff_ofScalars,
      sub_zero]
    split_ifs
    all_goals first | exact absurd L.lattice.zero_mem ‹_› | simp
  simp only [hcoef] at h
  have hinj : Function.Injective (fun n : ℕ => 2 * (n + 1)) := fun a b hab => by
    simp only at hab
    omega
  refine ((hinj.hasSum_iff fun i hi => ?_).2 h).congr_fun fun n => ?_
  · split_ifs with h0
    · rfl
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | hodd
    · exact absurd ⟨k - 1, by simp only; omega⟩ hi
    · rw [L.G_eq_zero_of_odd _ (by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩)]
      simp
  · simp only [Function.comp_apply, show 2 * (n + 1) ≠ 0 by omega, ↓reduceIte]
    push_cast
    ring

/-- The Eisenstein series `G_k = ∑' 1/ω^k`, Mathlib's `PeriodPair.G`. The invariants are
`g₂ = 60 G_4` and `g₃ = 140 G_6`, Mathlib's `PeriodPair.g₂` and `PeriodPair.g₃`. -/
@[book "def:ell-eisenstein"]
noncomputable abbrev eisensteinBook (L : PeriodPair) (k : ℕ) : ℂ :=
  L.G k

/-- **Theorem (the differential equation of `℘`).** For `z ∉ Λ`,
`℘'(z)² = 4℘(z)³ - g₂℘(z) - g₃`.

In Lean: Mathlib's `PeriodPair.derivWeierstrassP_sq`. -/
@[book "thm:ell-differential-equation"]
theorem weierstrassP_differential_equation (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 =
      4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃ :=
  L.derivWeierstrassP_sq z hz

/-- **Proposition (the half periods).** `℘'` is `0` at each half period `ω/2`, `ω ∈ Λ`:
since `℘'` is odd and has the period `ω`, `℘'(ω/2) = ℘'(-ω/2) = -℘'(ω/2)`.

Partial: That these zeros are simple and are the only ones, that `e₁, e₂, e₃` are distinct, and the
factorization of the cubic are left out. -/
theorem derivWeierstrassP_half_period (L : PeriodPair) (l : L.lattice) :
    L.derivWeierstrassP ((l : ℂ) / 2) = 0 := by
  have h := L.derivWeierstrassP_add_coe (-((l : ℂ) / 2)) l
  rw [show -((l : ℂ) / 2) + l = l / 2 by ring, L.derivWeierstrassP_neg] at h
  linear_combination h / 2

/-! ### Curves, integrals and the modular group -/

/-- The elliptic curve `y² = 4x³ - g₂x - g₃` with its point at infinity. The point at infinity is
`none`, and the point `(x, y)` is `some (x, y)`. The book asks `g₂³ - 27g₃² ≠ 0`. -/
@[book "def:ell-elliptic-curve"]
def ellipticCurveBook (g₂ g₃ : ℂ) : Set (Option (ℂ × ℂ)) :=
  {none} ∪ some '' {p | p.2 ^ 2 = 4 * p.1 ^ 3 - g₂ * p.1 - g₃}

/-- The `j`-invariant `j(Λ) = 1728 g₂³ / (g₂³ - 27g₃²)`. -/
@[book "def:ell-j-invariant"]
noncomputable def jInvariantBook (L : PeriodPair) : ℂ :=
  1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

/-- The pairs `(a_n, b_n)` of the arithmetic-geometric mean: `a_{n+1} = (a_n + b_n)/2` and
`b_{n+1} = √(a_n b_n)`. -/
@[book "def:ell-agm"]
noncomputable def agmSeqBook (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => ((agmSeqBook a b n).1 / 2 + (agmSeqBook a b n).2 / 2,
      Real.sqrt ((agmSeqBook a b n).1 * (agmSeqBook a b n).2))

/-- The arithmetic-geometric mean `M(a, b)`, the limit of `a_n`. -/
@[book "def:ell-agm"]
noncomputable def agmBook (a b : ℝ) : ℝ :=
  limUnder atTop fun n => (agmSeqBook a b n).1

/-- The complete elliptic integral of the first kind,
`K(k) = ∫_0^{π/2} dφ / √(1 - k² sin² φ)`, an example of an elliptic integral. -/
@[book "def:ell-elliptic-integral"]
noncomputable def ellipticKBook (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)

/-- The complete elliptic integral of the second kind,
`E(k) = ∫_0^{π/2} √(1 - k² sin² φ) dφ`. -/
@[book "def:ell-elliptic-integral"]
noncomputable def ellipticEBook (k : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)

/-- The modular group `SL₂(ℤ)`, Mathlib's `Matrix.SpecialLinearGroup (Fin 2) ℤ`. Mathlib's action
on the upper half plane is in `Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction`. -/
@[book "def:ell-modular-group"]
abbrev modularGroupBook : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℤ

open UpperHalfPlane ModularGroup in
/-- **Proposition (fundamental domain).** Let `F = {τ ∈ ℍ : |Re τ| ≤ 1/2, |τ| ≥ 1}`. Every
`τ ∈ ℍ` is equivalent under `SL₂(ℤ)` to a point of `F`. Two distinct points of `F` are equivalent
only if they lie on the boundary of `F`, and then they are related by `T^{±1}` or by `S`.

In Lean: `F` is Mathlib's `ModularGroup.fd`, written with `normSq τ ≥ 1`, and its boundary is
its frontier in `ℍ`. `S` and `T` are Mathlib's `ModularGroup.S` and `ModularGroup.T`. The first
part is Mathlib's `ModularGroup.exists_smul_mem_fd`, and the second part follows from Mathlib's
`ModularGroup.cases_of_mem_fd_smul_mem_fd`. -/
@[book "prop:ell-fundamental-domain"]
theorem modular_fundamental_domain :
    (∀ τ : ℍ, ∃ g : modularGroupBook, g • τ ∈ fd) ∧
      ∀ (τ : ℍ) (g : modularGroupBook), τ ∈ fd → g • τ ∈ fd → g • τ ≠ τ →
        τ ∈ frontier fd ∧ g • τ ∈ frontier fd ∧
          (g • τ = T • τ ∨ g • τ = T⁻¹ • τ ∨ g • τ = S • τ) := by
  have hfr : frontier fd = fd \ fdo := by
    rw [frontier, isClosed_fd.closure_eq, ← fdo_eq_interior_fd]
  have hST : (S * T) • ρ = ρ := stabilizer_ρ.2 (by simp)
  have hTS : (T⁻¹ * S) • ρ = ρ := stabilizer_ρ.2 (by simp)
  rw [mul_smul] at hST hTS
  have hSρ : S • ρ = T • ρ := inv_smul_eq_iff.1 hTS
  refine ⟨exists_smul_mem_fd, fun τ g hτ hg hne => ?_⟩
  have h1 : τ ∉ fdo := fun h => hne (by
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fd h hg with rfl | rfl
    · exact one_smul _ _
    · rw [SL_neg_smul, one_smul])
  have h2 : g • τ ∉ fdo := fun h => hne (by
    have h' : g⁻¹ • g • τ ∈ fd := by rwa [inv_smul_smul]
    have h3 : g⁻¹ • τ = τ := by
      rcases eq_one_or_neg_one_of_mem_fdo_mem_fd h h' with h'' | h'' <;> rw [h'']
      · exact one_smul _ _
      · rw [SL_neg_smul, one_smul]
    exact (inv_smul_eq_iff.1 h3).symm)
  refine ⟨by rw [hfr]; exact ⟨hτ, h1⟩, by rw [hfr]; exact ⟨hg, h2⟩, ?_⟩
  rcases cases_of_mem_fd_smul_mem_fd hτ hg with
    (h | h) | ⟨h | h, -⟩ | ⟨h | h, -⟩ | ⟨h | h, -⟩ | ⟨h | h, rfl⟩ | ⟨h | h, rfl⟩ |
      ⟨h | h, rfl⟩ | ⟨h | h, rfl⟩ | ⟨h | h, rfl⟩ | ⟨h | h, rfl⟩ <;>
    subst h <;>
    simp only [SL_neg_smul, mul_smul, ← modular_T_smul, hST, hSρ, inv_smul_smul, one_smul,
      ne_eq, not_true_eq_false, true_or, or_true] at hne ⊢

end Math3.N5
