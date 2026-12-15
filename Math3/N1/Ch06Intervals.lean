/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UniformSpace.HeineCantor
import Math3.Core

/-!
# N1 Chapter 6: Continuous functions on intervals

This module states and proves the results of Chapter 6 of the volume N1.

* A function `f` continuous on `[a, b]` is Mathlib's `ContinuousOn f (Set.Icc a b)`. The set
  `Set.Icc a b` is the `closedInterval a b` of Chapter 1. An interval in the sense of the
  chapter (a convex set of reals) is a set with `Set.OrdConnected`.
* The intermediate value theorem, continuous images of intervals, roots of polynomials of odd
  degree, fixed points and the horizontal chord of half the length.
* Maximum and minimum, boundedness, the extreme value theorem and the image of a closed
  interval.
* Uniform continuity, its failure seen with two sequences, and the Heine-Cantor theorem.
* Strictly monotone functions, continuous injective functions on intervals, and the continuity
  of the inverse.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology

/-! ### The intermediate value theorem -/

/-- Intermediate value theorem: let `f` be continuous on `[a, b]`, and let `y` be a number between
`f(a)` and `f(b)`. Then there is a `c ∈ [a, b]` with `f(c) = y`.

In Lean: "`y` between `f(a)` and `f(b)`" is `y ∈ Set.uIcc (f a) (f b)`, the closed interval
from `min (f a) (f b)` to `max (f a) (f b)`. -/
@[book "thm:intermediate-value"]
theorem ivl_intermediate_value {f : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hy : y ∈ uIcc (f a) (f b)) :
    ∃ c ∈ Icc a b, f c = y := by
  rw [← uIcc_of_le hab] at hf ⊢
  exact intermediate_value_uIcc hf hy

/-- Continuous images of intervals: let `f` be continuous on an interval `I`. Then the image
`f(I) = {f(x) : x ∈ I}` is an interval.

In Lean: an interval is a set with `Set.OrdConnected`, the convex sets of the text. -/
@[book "cor:int-image-interval"]
theorem ivl_image_interval {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) : (f '' I).OrdConnected :=
  isPreconnected_iff_ordConnected.mp ((isPreconnected_iff_ordConnected.mpr hI).image f hf)

/-! ### Roots and fixed points -/

/-- Polynomials of odd degree have a real root: let
`p(x) = cₙ xⁿ + cₙ₋₁ xⁿ⁻¹ + ⋯ + c₀` with `n` odd and `cₙ ≠ 0`. Then `p(c) = 0` for some real
`c`. -/
@[book "prop:odd-degree-root"]
theorem ivl_odd_degree_root (n : ℕ) (c : ℕ → ℝ) (hn : Odd n) (hc : c n ≠ 0) :
    ∃ x : ℝ, ∑ i ∈ Finset.range (n + 1), c i * x ^ i = 0 := by
  classical
  let p : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hcoeff : p.coeff n = c n := by
    simp [p]
  have hdeg : p.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (hcoeff ▸ hc)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := p) (hdeg ▸ hn)
  refine ⟨x, ?_⟩
  have := hx.eq_zero
  simpa [p, Polynomial.eval_finsetSum] using this

/-- Fixed point: let `f : D → ℝ`. A point `p ∈ D` with `f(p) = p` is a fixed point of `f`. -/
@[book "def:int-fixed-point"]
def IvlIsFixedPoint (f : ℝ → ℝ) (D : Set ℝ) (p : ℝ) : Prop :=
  p ∈ D ∧ f p = p

theorem ivlIsFixedPoint_iff (f : ℝ → ℝ) (D : Set ℝ) (p : ℝ) :
    IvlIsFixedPoint f D p ↔ p ∈ D ∧ Function.IsFixedPt f p :=
  Iff.rfl

/-- Fixed points in an interval: let `f : [a, b] → [a, b]` be continuous. Then `f` has a fixed
point.

In Lean: `f` is a function on `ℝ` that is continuous on `[a, b]` and maps `[a, b]` into itself,
and `a ≤ b`. -/
@[book "prop:fixed-point-interval"]
theorem ivl_fixed_point_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmaps : MapsTo f (Icc a b) (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    ∃ p, IvlIsFixedPoint f (Icc a b) p := by
  have ha := hmaps (left_mem_Icc.mpr hab)
  have hb := hmaps (right_mem_Icc.mpr hab)
  have hg : ContinuousOn (fun x => f x - x) (Icc a b) := hf.sub continuousOn_id
  have hy : (0 : ℝ) ∈ uIcc (f a - a) (f b - b) := by
    rw [mem_uIcc]
    exact Or.inr ⟨by linarith [hb.2], by linarith [ha.1]⟩
  obtain ⟨c, hc, hgc⟩ := ivl_intermediate_value hab hg hy
  exact ⟨c, hc, by linarith⟩

/-- A horizontal chord of half the length: let `f` be continuous on `[0, 1]` with `f(0) = f(1)`.
Then there is an `x ∈ [0, 1/2]` with `f(x + 1/2) = f(x)`. -/
@[book "prop:int-half-chord"]
theorem ivl_half_chord {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h01 : f 0 = f 1) :
    ∃ x ∈ Icc (0 : ℝ) (1 / 2), f (x + 1 / 2) = f x := by
  have hmaps : MapsTo (fun x : ℝ => x + 1 / 2) (Icc 0 (1 / 2)) (Icc 0 1) := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  have hg : ContinuousOn (fun x => f (x + 1 / 2) - f x) (Icc 0 (1 / 2)) :=
    (hf.comp (continuousOn_id.add continuousOn_const) hmaps).sub
      (hf.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have hy : (0 : ℝ) ∈ uIcc (f (0 + 1 / 2) - f 0) (f (1 / 2 + 1 / 2) - f (1 / 2)) := by
    have e : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [zero_add, e, ← h01, mem_uIcc]
    rcases le_total (f 0) (f (1 / 2)) with h | h
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, hgc⟩ := ivl_intermediate_value (by norm_num) hg hy
  exact ⟨c, hc, by linarith⟩

/-! ### The extreme value theorem -/

/-- Maximum: let `f : D → ℝ` and `c ∈ D`. The function `f` has a maximum at `c` when
`f(x) ≤ f(c)` for all `x ∈ D`. The number `f(c)` is then the maximum value of `f` on `D`. -/
@[book "def:int-extremum"]
def IvlHasMaxAt (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) : Prop :=
  c ∈ D ∧ ∀ x ∈ D, f x ≤ f c

/-- Minimum: let `f : D → ℝ` and `c ∈ D`. The function `f` has a minimum at `c` when
`f(x) ≥ f(c)` for all `x ∈ D`. The number `f(c)` is then the minimum value of `f` on `D`. -/
@[book "def:int-extremum"]
def IvlHasMinAt (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) : Prop :=
  c ∈ D ∧ ∀ x ∈ D, f c ≤ f x

theorem ivlHasMaxAt_iff (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) :
    IvlHasMaxAt f D c ↔ c ∈ D ∧ IsMaxOn f D c := by
  simp only [IvlHasMaxAt, isMaxOn_iff]

theorem ivlHasMinAt_iff (f : ℝ → ℝ) (D : Set ℝ) (c : ℝ) :
    IvlHasMinAt f D c ↔ c ∈ D ∧ IsMinOn f D c := by
  simp only [IvlHasMinAt, isMinOn_iff]

/-- Continuous functions on closed intervals are bounded: let `f` be continuous on `[a, b]`.
Then there is a number `K` with `|f(x)| ≤ K` for all `x ∈ [a, b]`. -/
@[book "lem:int-bounded"]
theorem ivl_bounded {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ K, ∀ x ∈ Icc a b, |f x| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨K, fun x hx => by simpa [Real.norm_eq_abs] using hK x hx⟩

/-- Extreme value theorem: let `f` be continuous on `[a, b]`. Then `f` has a maximum and a
minimum on `[a, b]`: there are `c, d ∈ [a, b]` with `f(d) ≤ f(x) ≤ f(c)` for all `x ∈ [a, b]`.

In Lean: `a ≤ b`, so that `[a, b]` is not empty. -/
@[book "thm:extreme-value"]
theorem ivl_extreme_value {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc a b, ∀ x ∈ Icc a b, f d ≤ f x ∧ f x ≤ f c := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf
  exact ⟨c, hc, d, hd, fun x hx => ⟨isMinOn_iff.mp hmin x hx, isMaxOn_iff.mp hmax x hx⟩⟩

/-- The image of a closed interval: let `f` be continuous on `[a, b]`, with minimum value `m` and
maximum value `M`. Then `f([a, b]) = [m, M]`.

In Lean: the minimum is at `d` and the maximum at `c`, so `m = f d` and `M = f c`. -/
@[book "cor:int-image-closed"]
theorem ivl_image_closed {f : ℝ → ℝ} {a b c d : ℝ} (hf : ContinuousOn f (Icc a b))
    (hc : IvlHasMaxAt f (Icc a b) c) (hd : IvlHasMinAt f (Icc a b) d) :
    f '' Icc a b = Icc (f d) (f c) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hd.2 x hx, hc.2 x hx⟩
  · have hsub : uIcc d c ⊆ Icc a b := uIcc_subset_Icc hd.1 hc.1
    calc Icc (f d) (f c) ⊆ uIcc (f d) (f c) := Icc_subset_uIcc
      _ ⊆ f '' uIcc d c := intermediate_value_uIcc (hf.mono hsub)
      _ ⊆ f '' Icc a b := image_mono hsub

/-! ### Uniform continuity -/

/-- Uniform continuity: a function `f : D → ℝ` is uniformly continuous on `D` when for each
`ε > 0` there is a `δ > 0` such that `|f(x) - f(y)| < ε` for all `x, y ∈ D` with `|x - y| < δ`. -/
@[book "def:uniformly-continuous"]
def IvlUniformlyContinuous (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, |x - y| < δ → |f x - f y| < ε

theorem ivlUniformlyContinuous_iff (f : ℝ → ℝ) (D : Set ℝ) :
    IvlUniformlyContinuous f D ↔ UniformContinuousOn f D := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [IvlUniformlyContinuous, Real.dist_eq]

/-- Two sequences that show the failure: a function `f : D → ℝ` is not uniformly continuous on
`D` if and only if there are an `ε > 0` and sequences `(xₙ)` and `(yₙ)` in `D` with
`xₙ - yₙ → 0` and `|f(xₙ) - f(yₙ)| ≥ ε` for all `n`.

In Lean: the limit `xₙ - yₙ → 0` is Mathlib's `Tendsto (fun n => x n - y n) atTop (𝓝 0)`. -/
@[book "prop:int-not-uniform"]
theorem ivl_not_uniform (f : ℝ → ℝ) (D : Set ℝ) :
    ¬IvlUniformlyContinuous f D ↔
      ∃ ε > 0, ∃ x y : ℕ → ℝ, (∀ n, x n ∈ D ∧ y n ∈ D) ∧
        Tendsto (fun n => x n - y n) atTop (𝓝 0) ∧ ∀ n, ε ≤ |f (x n) - f (y n)| := by
  constructor
  · intro h
    simp only [IvlUniformlyContinuous] at h
    push Not at h
    obtain ⟨ε, hε, h⟩ := h
    choose x hx y hy hxy hfar using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    refine ⟨ε, hε, x, y, fun n => ⟨hx n, hy n⟩, ?_, hfar⟩
    exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (hxy n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨ε, hε, x, y, hD, hlim, hfar⟩ hu
    obtain ⟨δ, hδ, hu⟩ := hu ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
    have hN' : |x N - y N| < δ := by simpa [Real.dist_eq] using hN N le_rfl
    have := hu (x N) (hD N).1 (y N) (hD N).2 hN'
    linarith [hfar N]

/-- Heine-Cantor theorem: let `f` be continuous on `[a, b]`. Then `f` is uniformly continuous on
`[a, b]`. -/
@[book "thm:heine-cantor"]
theorem ivl_heine_cantor {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IvlUniformlyContinuous f (Icc a b) :=
  (ivlUniformlyContinuous_iff f _).mpr (isCompact_Icc.uniformContinuousOn_of_continuous hf)

/-! ### Monotone functions and inverses -/

/-- Strictly increasing: let `f : D → ℝ`. The function `f` is strictly increasing on `D` when
`x < y` implies `f(x) < f(y)` for all `x, y ∈ D`. -/
@[book "def:strictly-monotone"]
def IvlStrictlyIncreasing (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x < y → f x < f y

/-- Strictly decreasing: let `f : D → ℝ`. The function `f` is strictly decreasing on `D` when
`x < y` implies `f(x) > f(y)` for all `x, y ∈ D`. -/
@[book "def:strictly-monotone"]
def IvlStrictlyDecreasing (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x < y → f y < f x

/-- Strictly monotone: the function `f` is strictly monotone on `D` when it is strictly
increasing or strictly decreasing on `D`. -/
@[book "def:strictly-monotone"]
def IvlStrictlyMonotone (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  IvlStrictlyIncreasing f D ∨ IvlStrictlyDecreasing f D

theorem ivlStrictlyIncreasing_iff (f : ℝ → ℝ) (D : Set ℝ) :
    IvlStrictlyIncreasing f D ↔ StrictMonoOn f D :=
  ⟨fun h _ hx _ hy hxy => h _ hx _ hy hxy, fun h _ hx _ hy hxy => h hx hy hxy⟩

theorem ivlStrictlyDecreasing_iff (f : ℝ → ℝ) (D : Set ℝ) :
    IvlStrictlyDecreasing f D ↔ StrictAntiOn f D :=
  ⟨fun h _ hx _ hy hxy => h _ hx _ hy hxy, fun h _ hx _ hy hxy => h hx hy hxy⟩

/-- Continuous injective functions are monotone: let `f` be continuous and injective on an
interval `I`. Then `f` is strictly monotone on `I`.

In Lean: an interval is a set with `Set.OrdConnected`. -/
@[book "prop:int-injective-monotone"]
theorem ivl_injective_monotone {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hinj : InjOn f I) : IvlStrictlyMonotone f I := by
  by_contra h
  simp only [IvlStrictlyMonotone, IvlStrictlyIncreasing, IvlStrictlyDecreasing, not_or] at h
  push Not at h
  obtain ⟨⟨x₁, hx₁, y₁, hy₁, hxy₁, h₁⟩, ⟨x₂, hx₂, y₂, hy₂, hxy₂, h₂⟩⟩ := h
  have ha : min x₁ x₂ ∈ I := by
    rcases min_choice x₁ x₂ with h | h <;> rw [h] <;> assumption
  have hb : max y₁ y₂ ∈ I := by
    rcases max_choice y₁ y₂ with h | h <;> rw [h] <;> assumption
  have hsub : Icc (min x₁ x₂) (max y₁ y₂) ⊆ I := hI.out ha hb
  have hab : min x₁ x₂ ≤ max y₁ y₂ :=
    (min_le_left _ _).trans (hxy₁.le.trans (le_max_left _ _))
  have m₁ : x₁ ∈ Icc (min x₁ x₂) (max y₁ y₂) :=
    ⟨min_le_left _ _, hxy₁.le.trans (le_max_left _ _)⟩
  have n₁ : y₁ ∈ Icc (min x₁ x₂) (max y₁ y₂) :=
    ⟨(min_le_left _ _).trans hxy₁.le, le_max_left _ _⟩
  have m₂ : x₂ ∈ Icc (min x₁ x₂) (max y₁ y₂) :=
    ⟨min_le_right _ _, hxy₂.le.trans (le_max_right _ _)⟩
  have n₂ : y₂ ∈ Icc (min x₁ x₂) (max y₁ y₂) :=
    ⟨(min_le_right _ _).trans hxy₂.le, le_max_right _ _⟩
  rcases (hf.mono hsub).strictMonoOn_of_injOn_Icc' hab (hinj.mono hsub) with hm | hm
  · have := hm m₁ n₁ hxy₁
    linarith
  · have := hm m₂ n₂ hxy₂
    linarith

/-- Continuity of the inverse: let `f` be continuous and strictly increasing on an interval `I`,
and let `J = f(I)`. Then `J` is an interval, and the inverse `f⁻¹ : J → I` is continuous and
strictly increasing.

In Lean: an interval is a set with `Set.OrdConnected`. The inverse is a function `g` on `ℝ`
that maps `J` into `I` with `g(f(x)) = x` for `x ∈ I` and `f(g(y)) = y` for `y ∈ J`. -/
@[book "thm:continuous-inverse"]
theorem ivl_continuous_inverse {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hmono : IvlStrictlyIncreasing f I) :
    (f '' I).OrdConnected ∧ ∃ g : ℝ → ℝ, MapsTo g (f '' I) I ∧ (∀ x ∈ I, g (f x) = x) ∧
      (∀ y ∈ f '' I, f (g y) = y) ∧ ContinuousOn g (f '' I) ∧
      IvlStrictlyIncreasing g (f '' I) := by
  have hJ : (f '' I).OrdConnected := ivl_image_interval hI hf
  have hsm : StrictMonoOn f I := (ivlStrictlyIncreasing_iff f I).mp hmono
  refine ⟨hJ, Function.invFunOn f I, fun y hy => Function.invFunOn_mem hy,
    fun x hx => hsm.injOn.leftInvOn_invFunOn hx, fun y hy => Function.invFunOn_eq hy, ?_, ?_⟩
  · have := hI
    have := hJ
    let e : I ≃o f '' I := hsm.orderIso f I
    rw [continuousOn_iff_continuous_domRestrict]
    have heq :
        (f '' I).domRestrict (Function.invFunOn f I) = fun y => ((e.symm y : I) : ℝ) := by
      funext y
      apply hsm.injOn (Function.invFunOn_mem y.2) (e.symm y).2
      rw [Function.invFunOn_eq y.2]
      exact (congrArg Subtype.val (e.apply_symm_apply y)).symm
    rw [heq]
    exact continuous_subtype_val.comp e.symm.continuous
  · intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle
    push Not at hle
    have := hsm.monotoneOn (Function.invFunOn_mem hy₂) (Function.invFunOn_mem hy₁) hle
    rw [Function.invFunOn_eq hy₂, Function.invFunOn_eq hy₁] at this
    linarith

/-- Continuity of the inverse, decreasing form: let `f` be continuous and strictly decreasing on
an interval `I`, and let `J = f(I)`. Then `J` is an interval, and the inverse `f⁻¹ : J → I` is
continuous and strictly decreasing.

In Lean: as in `ivl_continuous_inverse`. -/
@[book "thm:continuous-inverse"]
theorem ivl_continuous_inverse_of_decreasing {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hmono : IvlStrictlyDecreasing f I) :
    (f '' I).OrdConnected ∧ ∃ g : ℝ → ℝ, MapsTo g (f '' I) I ∧ (∀ x ∈ I, g (f x) = x) ∧
      (∀ y ∈ f '' I, f (g y) = y) ∧ ContinuousOn g (f '' I) ∧
      IvlStrictlyDecreasing g (f '' I) := by
  have hneg : IvlStrictlyIncreasing (fun x => -f x) I := fun x hx y hy hxy => by
    have := hmono x hx y hy hxy
    simp only
    linarith
  obtain ⟨-, g, hmaps, hleft, hright, hcont, hinc⟩ := ivl_continuous_inverse hI hf.neg hneg
  have hmem : ∀ y ∈ f '' I, -y ∈ (fun x => -f x) '' I := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  refine ⟨ivl_image_interval hI hf, fun y => g (-y), fun y hy => hmaps (hmem y hy),
    fun x hx => hleft x hx, fun y hy => ?_, hcont.comp continuousOn_neg hmem, ?_⟩
  · have := hright (-y) (hmem y hy)
    rw [Pi.neg_apply] at this
    change f (g (-y)) = y
    linarith
  · intro y₁ hy₁ y₂ hy₂ hlt
    exact hinc (-y₂) (hmem y₂ hy₂) (-y₁) (hmem y₁ hy₁) (neg_lt_neg hlt)

end Math3.N1
