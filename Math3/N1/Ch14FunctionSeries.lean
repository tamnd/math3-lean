/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.Dini
import Math3.N1.Ch02Sequences
import Math3.N1.Ch04Series
import Math3.N1.Ch05Continuity
import Math3.N1.Ch06Intervals

/-!
# N1 Chapter 14: Sequences and series of functions

This module states and proves the results of Chapter 14 of the volume N1.

* A sequence of functions is `f : ℕ → ℝ → ℝ`, numbered from 0, with a domain `D : Set ℝ`; only
  the values on `D` count. `FsPointwise D f g` and `FsUniform D f g` are pointwise and uniform
  convergence with `ε` and `N`. They agree with Mathlib's `Filter.Tendsto` at each point and
  with `TendstoUniformlyOn`.
* `fsNorm D g` is the uniform norm, the supremum of `|g x|` over `D`, with its rules, and the
  test of uniform convergence through the norm. The Cauchy criterion for uniform convergence.
* Uniform limits of continuous functions are continuous, and Dini's theorem. Integrals and
  derivatives of limits use Mathlib's interval integral `∫ x in a..b, f x` and Mathlib's
  derivative `HasDerivWithinAt` on `[a, b]`.
* Series of functions, the Weierstrass M-test, and continuity, integrals and derivatives of a
  series term by term.
* Takagi's function is continuous and differentiable at no point.
* Bernstein polynomials, their three sums, the Weierstrass approximation theorem, and de
  Casteljau's algorithm.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Topology Set
open scoped Pointwise

/-! ### Pointwise convergence -/

/-- Pointwise convergence: let `D ⊆ ℝ`, and let `fₙ : D → ℝ` and `f : D → ℝ` be functions. The
sequence `(fₙ)` converges pointwise to `f` on `D` when `fₙ(x) → f(x)` for each `x ∈ D`: for each
`x ∈ D` and each `ε > 0` there is an `N` such that `|fₙ(x) - f(x)| < ε` for all `n ≥ N`.

In Lean: the functions are `ℝ → ℝ`, only their values on `D` count, and the sequence is numbered
from 0. -/
@[book "def:pointwise-convergence"]
def FsPointwise (D : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ D, SeqTendsTo (fun n => f n x) (g x)

/-- Pointwise convergence is Mathlib's `Filter.Tendsto` at each point of `D`. -/
theorem fsPointwise_iff (D : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :
    FsPointwise D f g ↔ ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
  forall₂_congr fun _ _ => seqTendsTo_iff_tendsto

/-- What pointwise limits keep: let `fₙ → f` and `gₙ → g` pointwise on `D`.

1. `fₙ + gₙ → f + g` and `fₙ gₙ → f g` pointwise on `D`.
2. If `fₙ(x) ≤ gₙ(x)` for all `n` and all `x ∈ D`, then `f(x) ≤ g(x)` for all `x ∈ D`.
3. If each `fₙ` is increasing on `D`, then `f` is increasing on `D`.

In Lean: the limits are `F` and `G`, and increasing is Mathlib's `MonotoneOn`. -/
@[book "prop:fs-pointwise-keeps"]
theorem fs_pointwise_keeps {D : Set ℝ} {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hf : FsPointwise D f F) (hg : FsPointwise D g G) :
    (FsPointwise D (fun n x => f n x + g n x) (fun x => F x + G x) ∧
      FsPointwise D (fun n x => f n x * g n x) (fun x => F x * G x)) ∧
    ((∀ n, ∀ x ∈ D, f n x ≤ g n x) → ∀ x ∈ D, F x ≤ G x) ∧
    ((∀ n, MonotoneOn (f n) D) → MonotoneOn F D) := by
  rw [fsPointwise_iff] at hf hg
  refine ⟨⟨(fsPointwise_iff _ _ _).2 fun x hx => (hf x hx).add (hg x hx),
    (fsPointwise_iff _ _ _).2 fun x hx => (hf x hx).mul (hg x hx)⟩, fun h x hx =>
    le_of_tendsto_of_tendsto' (hf x hx) (hg x hx) fun n => h n x hx, fun h x hx y hy hxy =>
    le_of_tendsto_of_tendsto' (hf x hx) (hf y hy) fun n => h n hx hy hxy⟩

/-! ### Uniform convergence -/

/-- Uniform convergence: let `fₙ, f : D → ℝ`. The sequence `(fₙ)` converges uniformly to `f` on
`D` when for each `ε > 0` there is an `N` such that `|fₙ(x) - f(x)| < ε` for all `n ≥ N` and all
`x ∈ D`. -/
@[book "def:uniform-convergence"]
def FsUniform (D : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ D, |f n x - g x| < ε

/-- Uniform convergence is Mathlib's `TendstoUniformlyOn`. -/
theorem fsUniform_iff (D : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :
    FsUniform D f g ↔ TendstoUniformlyOn f g atTop D := by
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall₂_congr fun ε _ => ?_
  rw [eventually_atTop]
  simp only [Real.dist_eq, abs_sub_comm (g _)]

/-- Uniform convergence gives pointwise convergence to the same function. -/
theorem FsUniform.pointwise {D : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : FsUniform D f g) :
    FsPointwise D f g := fun x hx ε hε =>
  let ⟨N, hN⟩ := h ε hε
  ⟨N, fun n hn => hN n hn x hx⟩

/-- A function `g` is bounded on `D` when `|g x| ≤ M` for some `M` and all `x ∈ D`. -/
def FsBoundedOn (D : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ M, ∀ x ∈ D, |g x| ≤ M

/-- Uniform norm: let `g : D → ℝ` be bounded. The uniform norm of `g` on `D` is
`‖g‖_D = sup_{x ∈ D} |g(x)|`.

In Lean: the norm is Mathlib's `sSup` of the set `{|g x| : x ∈ D}`. It is defined for each `g`;
it is the norm of the book when `g` is bounded on `D`, and it is 0 when `D` is empty. -/
@[book "def:uniform-norm"]
noncomputable def fsNorm (D : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x => |g x|) '' D)

/-- The uniform norm is the supremum `⨆ x : D, |g x|`. -/
theorem fsNorm_eq_iSup (D : Set ℝ) (g : ℝ → ℝ) : fsNorm D g = ⨆ x : D, |g x| :=
  sSup_image'

theorem fsNorm_nonneg (D : Set ℝ) (g : ℝ → ℝ) : 0 ≤ fsNorm D g :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)

theorem abs_le_fsNorm {D : Set ℝ} {g : ℝ → ℝ} (hg : FsBoundedOn D g) {x : ℝ} (hx : x ∈ D) :
    |g x| ≤ fsNorm D g := by
  obtain ⟨M, hM⟩ := hg
  exact le_csSup ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y hy⟩ (mem_image_of_mem _ hx)

theorem fsNorm_le {D : Set ℝ} {g : ℝ → ℝ} {C : ℝ} (h : ∀ x ∈ D, |g x| ≤ C) (hC : 0 ≤ C) :
    fsNorm D g ≤ C :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hC

/-- Rules of the uniform norm: let `g, h : D → ℝ` be bounded and `c ∈ ℝ`. Then `‖g‖_D ≥ 0`, with
equality only for `g = 0`; `‖c g‖_D = |c| ‖g‖_D`; and `‖g + h‖_D ≤ ‖g‖_D + ‖h‖_D`.

In Lean: `g = 0` means `g x = 0` for all `x ∈ D`. -/
@[book "prop:fs-norm-rules"]
theorem fs_norm_rules {D : Set ℝ} {g h : ℝ → ℝ} (hg : FsBoundedOn D g) (hh : FsBoundedOn D h)
    (c : ℝ) :
    (0 ≤ fsNorm D g ∧ (fsNorm D g = 0 ↔ ∀ x ∈ D, g x = 0)) ∧
    fsNorm D (fun x => c * g x) = |c| * fsNorm D g ∧
    fsNorm D (fun x => g x + h x) ≤ fsNorm D g + fsNorm D h := by
  refine ⟨⟨fsNorm_nonneg D g, ⟨fun h0 x hx => ?_, fun h0 => ?_⟩⟩, ?_, ?_⟩
  · have := abs_le_fsNorm hg hx
    rw [h0] at this
    exact abs_nonpos_iff.1 this
  · exact le_antisymm (fsNorm_le (fun x hx => by rw [h0 x hx, abs_zero]) le_rfl)
      (fsNorm_nonneg D g)
  · have e : (fun x => |c * g x|) '' D = |c| • ((fun x => |g x|) '' D) := by
      rw [← Set.image_smul, Set.image_image]
      simp [abs_mul]
    rw [fsNorm, e, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul, fsNorm]
  · exact fsNorm_le (fun x hx => (abs_add_le _ _).trans
      (add_le_add (abs_le_fsNorm hg hx) (abs_le_fsNorm hh hx)))
      (add_nonneg (fsNorm_nonneg D g) (fsNorm_nonneg D h))

/-- Uniform convergence through the norm: let `fₙ, f : D → ℝ`. Then `fₙ → f` uniformly on `D` if
and only if `fₙ - f` is bounded for all large `n` and `‖fₙ - f‖_D → 0`. -/
@[book "prop:fs-uniform-norm"]
theorem fs_uniform_norm (D : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :
    FsUniform D f g ↔ (∃ N, ∀ n ≥ N, FsBoundedOn D (fun x => f n x - g x)) ∧
      Tendsto (fun n => fsNorm D (fun x => f n x - g x)) atTop (𝓝 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨N, hN⟩ := h 1 one_pos
      exact ⟨N, fun n hn => ⟨1, fun x hx => (hN n hn x hx).le⟩⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (fsNorm_nonneg _ _)]
      exact (fsNorm_le (fun x hx => (hN n hn x hx).le) (half_pos hε).le).trans_lt
        (half_lt_self hε)
  · rintro ⟨⟨N₁, hN₁⟩, h⟩ ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 h ε hε
    refine ⟨max N₁ N₂, fun n hn x hx => ?_⟩
    have h2 := hN₂ n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero] at h2
    exact (abs_le_fsNorm (hN₁ n (le_of_max_le_left hn)) hx).trans_lt ((le_abs_self _).trans_lt h2)

/-- Cauchy criterion for uniform convergence: a sequence of functions `fₙ : D → ℝ` converges
uniformly on `D` to some function if and only if for each `ε > 0` there is an `N` such that
`|fₙ(x) - fₘ(x)| < ε` for all `m, n ≥ N` and all `x ∈ D`. -/
@[book "prop:uniform-cauchy"]
theorem fs_uniform_cauchy (D : Set ℝ) (f : ℕ → ℝ → ℝ) :
    (∃ g, FsUniform D f g) ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ D, |f n x - f m x| < ε := by
  constructor
  · rintro ⟨g, hg⟩ ε hε
    obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (hN n hn x hx)
    obtain ⟨h3, h4⟩ := abs_lt.1 (hN m hm x hx)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · intro h
    have hc : ∀ x ∈ D,
        Tendsto (fun n => f n x) atTop (𝓝 (limUnder atTop fun n => f n x)) := by
      intro x hx
      refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact hN N le_rfl n hn x hx⟩
    refine ⟨fun x => limUnder atTop fun n => f n x, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn x hx => ?_⟩
    have hle : |f n x - limUnder atTop (fun m => f m x)| ≤ ε / 2 :=
      le_of_tendsto ((tendsto_const_nhds.sub (hc x hx)).abs)
        (eventually_atTop.2 ⟨N, fun m hm => (hN m hm n hn x hx).le⟩)
    exact hle.trans_lt (half_lt_self hε)

/-! ### Uniform limits of continuous functions -/

/-- Uniform limits of continuous functions: let `fₙ → f` uniformly on `D`, and let each `fₙ` be
continuous at `a ∈ D`. Then `f` is continuous at `a`. In particular, a uniform limit of
continuous functions on `D` is continuous on `D`.

In Lean: continuity at a point is `ContIsContinuousAt` of Chapter 5, and continuity on `D` is
Mathlib's `ContinuousOn`. -/
@[book "thm:uniform-limit-continuous"]
theorem fs_uniform_limit_continuous {D : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : FsUniform D f g) :
    (∀ a ∈ D, (∀ n, ContIsContinuousAt D (f n) a) → ContIsContinuousAt D g a) ∧
    ((∀ n, ContinuousOn (f n) D) → ContinuousOn g D) := by
  have key : ∀ a ∈ D, (∀ n, ContIsContinuousAt D (f n) a) → ContIsContinuousAt D g a := by
    intro a ha hf ε hε
    obtain ⟨N, hN⟩ := h (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hfδ⟩ := hf N (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun x hx hxa => ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (hN N le_rfl x hx)
    obtain ⟨h3, h4⟩ := abs_lt.1 (hfδ x hx hxa)
    obtain ⟨h5, h6⟩ := abs_lt.1 (hN N le_rfl a ha)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨key, fun hf a ha => ?_⟩
  exact (contIsContinuousAt_iff D g a).1
    (key a ha fun n => (contIsContinuousAt_iff D (f n) a).2 (hf n a ha))

/-- A test for non-uniform convergence: if continuous functions `fₙ` on `D` converge pointwise
to a function that is not continuous on `D`, then the convergence is not uniform. -/
@[book "cor:fs-jump-not-uniform"]
theorem fs_jump_not_uniform {D : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) D) (_hpt : FsPointwise D f g) (hg : ¬ContinuousOn g D) :
    ¬FsUniform D f g :=
  fun h => hg ((fs_uniform_limit_continuous h).2 hf)

/-- Dini's theorem: let `fₙ` and `f` be continuous on `[a, b]`, with `fₙ(x) ≤ fₙ₊₁(x)` for all
`n` and all `x ∈ [a, b]`, and `fₙ → f` pointwise on `[a, b]`. Then `fₙ → f` uniformly on
`[a, b]`. The same holds when `fₙ(x) ≥ fₙ₊₁(x)` for all `n` and `x`. -/
@[book "prop:fs-dini"]
theorem fs_dini {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n, ContinuousOn (f n) (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hpt : FsPointwise (Icc a b) f g) :
    ((∀ n, ∀ x ∈ Icc a b, f n x ≤ f (n + 1) x) → FsUniform (Icc a b) f g) ∧
    ((∀ n, ∀ x ∈ Icc a b, f (n + 1) x ≤ f n x) → FsUniform (Icc a b) f g) := by
  rw [fsPointwise_iff] at hpt
  refine ⟨fun hmono => ?_, fun hanti => ?_⟩
  · rw [fsUniform_iff]
    exact Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hf
      (fun x hx => monotone_nat_of_le_succ fun n => hmono n x hx) hg hpt
  · rw [fsUniform_iff]
    exact Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hf
      (fun x hx => antitone_nat_of_succ_le fun n => hanti n x hx) hg hpt

/-! ### Integrals and derivatives of limits -/

/-- Integrals of uniform limits: let `fₙ` be continuous on `[a, b]`, and let `fₙ → f`
uniformly on `[a, b]`. Then `f` is continuous, and
`|∫_a^x fₙ - ∫_a^x f| ≤ (b - a) ‖fₙ - f‖_[a,b]` for all `x ∈ [a, b]`. In particular
`∫_a^b fₙ → ∫_a^b f`, and the functions `x ↦ ∫_a^x fₙ` converge uniformly on `[a, b]` to
`x ↦ ∫_a^x f`.

In Lean: `a ≤ b`, and the integral is Mathlib's interval integral `∫ t in a..x, f t`. -/
@[book "thm:uniform-limit-integral"]
theorem fs_uniform_limit_integral {a b : ℝ} (hab : a ≤ b) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (Icc a b)) (h : FsUniform (Icc a b) f g) :
    ContinuousOn g (Icc a b) ∧
    (∀ n, ∀ x ∈ Icc a b, |(∫ t in a..x, f n t) - ∫ t in a..x, g t| ≤
      (b - a) * fsNorm (Icc a b) (fun t => f n t - g t)) ∧
    Tendsto (fun n => ∫ t in a..b, f n t) atTop (𝓝 (∫ t in a..b, g t)) ∧
    FsUniform (Icc a b) (fun n x => ∫ t in a..x, f n t) (fun x => ∫ t in a..x, g t) := by
  have hg : ContinuousOn g (Icc a b) := (fs_uniform_limit_continuous h).2 hf
  have hbd : ∀ n, FsBoundedOn (Icc a b) (fun t => f n t - g t) := fun n =>
    ivl_bounded ((hf n).sub hg)
  have hbound : ∀ n, ∀ x ∈ Icc a b, |(∫ t in a..x, f n t) - ∫ t in a..x, g t| ≤
      (b - a) * fsNorm (Icc a b) (fun t => f n t - g t) := by
    intro n x hx
    have hsub : uIcc a x ⊆ Icc a b := uIcc_subset_Icc (left_mem_Icc.2 hab) hx
    rw [← intervalIntegral.integral_sub ((hf n).mono hsub).intervalIntegrable
      (hg.mono hsub).intervalIntegrable]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x)
      (C := fsNorm (Icc a b) (fun t => f n t - g t)) (f := fun t => f n t - g t)
      fun t ht => by
        rw [Real.norm_eq_abs]
        exact abs_le_fsNorm (hbd n) (hsub (uIoc_subset_uIcc ht))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.1)] at this
    rw [mul_comm]
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (fsNorm_nonneg _ _))
  have hnorm : Tendsto (fun n => (b - a) * fsNorm (Icc a b) (fun t => f n t - g t)) atTop
      (𝓝 0) := by
    simpa using ((fs_uniform_norm _ f g).1 h).2.const_mul (b - a)
  refine ⟨hg, hbound, ?_, ?_⟩
  · refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hnorm)
    rw [Real.norm_eq_abs]
    exact hbound n b (right_mem_Icc.2 hab)
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hnorm ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1
    exact (hbound n x hx).trans_lt ((le_abs_self _).trans_lt h1)

/-- Derivatives of limits: let each `fₙ` have a continuous derivative on `[a, b]`, let
`fₙ' → g` uniformly on `[a, b]`, and let `(fₙ(c))` converge for some `c ∈ [a, b]`. Then `(fₙ)`
converges uniformly on `[a, b]` to a function `f`, and `f` is differentiable on `[a, b]` with
`f' = g`.

In Lean: the derivatives are `f' n`, given by Mathlib's `HasDerivWithinAt` on `[a, b]` (one-sided
at the ends), and they are continuous on `[a, b]`. The convergence of `(fₙ(c))` is
`SeqConverges` of Chapter 2. -/
@[book "thm:uniform-limit-derivative"]
theorem fs_uniform_limit_derivative {a b c : ℝ} {f f' : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (f n) (f' n x) (Icc a b) x)
    (hf' : ∀ n, ContinuousOn (f' n) (Icc a b)) (h : FsUniform (Icc a b) f' g)
    (hc : c ∈ Icc a b) (hconv : SeqConverges fun n => f n c) :
    ∃ F : ℝ → ℝ, FsUniform (Icc a b) f F ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt F (g x) (Icc a b) x := by
  obtain ⟨L, hL⟩ := hconv
  have hab : a ≤ b := hc.1.trans hc.2
  have hg : ContinuousOn g (Icc a b) := (fs_uniform_limit_continuous h).2 hf'
  have hbd : ∀ n, FsBoundedOn (Icc a b) (fun t => f' n t - g t) := fun n =>
    ivl_bounded ((hf' n).sub hg)
  -- The fundamental theorem of calculus for each `fₙ`.
  have hftc : ∀ n, ∀ x ∈ Icc a b, f n x = f n c + ∫ t in c..x, f' n t := by
    intro n x hx
    have hsub : uIcc c x ⊆ Icc a b := uIcc_subset_Icc hc hx
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun y hy => ((hf n y (hsub hy)).continuousWithinAt).mono hsub)
      (fun y hy => ?_) ((hf' n).mono hsub).intervalIntegrable]
    · ring
    · have hy' : y ∈ Ioo a b :=
        ⟨(le_min hc.1 hx.1).trans_lt hy.1, hy.2.trans_le (max_le hc.2 hx.2)⟩
      exact ((hf n y (Ioo_subset_Icc_self hy')).hasDerivAt
        (Icc_mem_nhds hy'.1 hy'.2)).hasDerivWithinAt
  set F : ℝ → ℝ := fun x => L + ∫ t in c..x, g t with hF
  have hbound : ∀ n, ∀ x ∈ Icc a b, |f n x - F x| ≤
      |f n c - L| + (b - a) * fsNorm (Icc a b) (fun t => f' n t - g t) := by
    intro n x hx
    have hsub : uIcc c x ⊆ Icc a b := uIcc_subset_Icc hc hx
    have e : f n x - F x = (f n c - L) + ∫ t in c..x, (f' n t - g t) := by
      rw [intervalIntegral.integral_sub ((hf' n).mono hsub).intervalIntegrable
        (hg.mono hsub).intervalIntegrable, hftc n x hx, hF]
      ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := x)
      (C := fsNorm (Icc a b) (fun t => f' n t - g t)) (f := fun t => f' n t - g t)
      fun t ht => by
        rw [Real.norm_eq_abs]
        exact abs_le_fsNorm (hbd n) (hsub (uIoc_subset_uIcc ht))
    rw [Real.norm_eq_abs] at hI
    have hxc : |x - c| ≤ b - a := abs_sub_le_iff.2 ⟨by linarith [hx.2, hc.1], by
      linarith [hx.1, hc.2]⟩
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl (hI.trans ?_))
    rw [mul_comm (b - a)]
    exact mul_le_mul_of_nonneg_left hxc (fsNorm_nonneg _ _)
  refine ⟨F, fun ε hε => ?_, fun x hx => ?_⟩
  · have hnorm : Tendsto (fun n => (b - a) * fsNorm (Icc a b) (fun t => f' n t - g t)) atTop
        (𝓝 0) := by
      simpa using ((fs_uniform_norm _ f' g).1 h).2.const_mul (b - a)
    obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hnorm (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn x hx => ?_⟩
    have h1 := hN₁ n (le_of_max_le_left hn)
    have h2 := hN₂ n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero] at h2
    have h3 := hbound n x hx
    have h4 := le_abs_self ((b - a) * fsNorm (Icc a b) (fun t => f' n t - g t))
    simp only at h1
    linarith
  · have : Fact (x ∈ Icc a b) := ⟨hx⟩
    have hint : IntervalIntegrable g MeasureTheory.volume c x :=
      (hg.mono (uIcc_subset_Icc hc hx)).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hg x hx)).const_add L

/-! ### Series of functions and the M-test -/

/-- Series of functions: let `uₖ : D → ℝ`. The series of functions `∑ uₖ` is the sequence of its
partial sums `sₙ = u₁ + ⋯ + uₙ`.

In Lean: the terms are numbered from 0, so `fsPartialSum u n x = u 0 x + ⋯ + u (n - 1) x`, the
partial sum of Chapter 4 at each point. -/
@[book "def:fs-series-of-functions"]
def fsPartialSum (u : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  seriesPartialSum (fun k => u k x) n

theorem fsPartialSum_eq (u : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    fsPartialSum u n x = ∑ k ∈ Finset.range n, u k x :=
  rfl

/-- The series `∑ uₖ` converges pointwise on `D` when its partial sums do, and its sum is the
limit `f = lim sₙ`, written `f(x) = ∑ uₖ(x)`. -/
@[book "def:fs-series-of-functions"]
def FsSeriesPointwise (D : Set ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  FsPointwise D (fsPartialSum u) f

/-- The series `∑ uₖ` converges uniformly on `D` to `f` when its partial sums do. -/
@[book "def:fs-series-of-functions"]
def FsSeriesUniform (D : Set ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  FsUniform D (fsPartialSum u) f

/-- Pointwise convergence of a series of functions is the convergence of Chapter 4 at each
point. -/
theorem fsSeriesPointwise_iff (D : Set ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :
    FsSeriesPointwise D u f ↔ ∀ x ∈ D, SeriesHasSum (fun k => u k x) (f x) :=
  forall₂_congr fun _ _ => seqTendsTo_iff_tendsto

/-- Weierstrass M-test: let `uₖ : D → ℝ`, and let `Mₖ` be numbers with `|uₖ(x)| ≤ Mₖ` for all
`x ∈ D` and all `k`, and `∑ Mₖ` convergent. Then `∑ uₖ` converges uniformly on `D`, it converges
absolutely at each `x ∈ D`, and its sum `f` satisfies `|f(x) - sₙ(x)| ≤ ∑_{k = n+1}^∞ Mₖ` for all
`x ∈ D`.

In Lean: the sum is Mathlib's `∑' k, u k x`, which is the sum of the book since the series
converges absolutely. The terms are numbered from 0, so the tail after `sₙ` is
`∑' k, M (k + n)`. -/
@[book "thm:weierstrass-m-test"]
theorem fs_weierstrass_m_test {D : Set ℝ} {u : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hM : ∀ k, ∀ x ∈ D, |u k x| ≤ M k) (hMs : SeriesConverges M) :
    FsSeriesUniform D u (fun x => ∑' k, u k x) ∧
    (∀ x ∈ D, SeriesConvergesAbsolutely fun k => u k x) ∧
    ∀ n, ∀ x ∈ D, |(∑' k, u k x) - fsPartialSum u n x| ≤ ∑' k, M (k + n) := by
  rcases D.eq_empty_or_nonempty with hD | ⟨x₀, hx₀⟩
  · subst hD
    exact ⟨fun _ _ => ⟨0, fun _ _ x hx => absurd hx (notMem_empty x)⟩,
      fun x hx => absurd hx (notMem_empty x), fun _ x hx => absurd hx (notMem_empty x)⟩
  have hM0 : ∀ k, 0 ≤ M k := fun k => (abs_nonneg _).trans (hM k x₀ hx₀)
  have hMsum : Summable M := (seriesConverges_iff_summable_of_nonneg hM0).1 hMs
  have hnorm : ∀ k, ∀ x ∈ D, ‖u k x‖ ≤ M k := fun k x hx => by
    rw [Real.norm_eq_abs]; exact hM k x hx
  have hsx : ∀ x ∈ D, Summable fun k => u k x := fun x hx =>
    hMsum.of_norm_bounded fun k => hnorm k x hx
  refine ⟨(fsUniform_iff _ _ _).2 (tendstoUniformlyOn_tsum_nat hMsum hnorm), fun x hx =>
    (seriesConvergesAbsolutely_iff_summable _).2 (hsx x hx), fun n x hx => ?_⟩
  rw [← (hsx x hx).sum_add_tsum_nat_add n, fsPartialSum_eq, add_sub_cancel_left]
  have h1 : Summable fun k => |u (k + n) x| :=
    (summable_nat_add_iff n).2 ((summable_abs_iff).2 (hsx x hx))
  calc |∑' k, u (k + n) x| ≤ ∑' k, |u (k + n) x| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => u (k + n) x) (by simpa only [Real.norm_eq_abs])
    _ ≤ ∑' k, M (k + n) :=
        h1.tsum_le_tsum (fun k => hM _ x hx) ((summable_nat_add_iff n).2 hMsum)

/-- Continuity, integrals and derivatives of a series: let `uₖ` be continuous on `[a, b]`, with
`|uₖ| ≤ Mₖ` on `[a, b]` and `∑ Mₖ` convergent. Then:

1. The sum `f = ∑ uₖ` is continuous on `[a, b]`, and `∫_a^b f = ∑ ∫_a^b uₖ`.
2. If moreover each `uₖ` has a continuous derivative on `[a, b]`, and `|uₖ'| ≤ Mₖ'` on `[a, b]`
   with `∑ Mₖ'` convergent, then `f` is differentiable and `f'(x) = ∑ uₖ'(x)` for
   `x ∈ [a, b]`.

In Lean: `a ≤ b`, the sums are Mathlib's `∑'`, the integral is Mathlib's interval integral, and
the derivatives are `u' k`, given by Mathlib's `HasDerivWithinAt` on `[a, b]`. -/
@[book "cor:fs-termwise"]
theorem fs_termwise {a b : ℝ} (hab : a ≤ b) {u : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hu : ∀ k, ContinuousOn (u k) (Icc a b)) (hM : ∀ k, ∀ x ∈ Icc a b, |u k x| ≤ M k)
    (hMs : SeriesConverges M) :
    (ContinuousOn (fun x => ∑' k, u k x) (Icc a b) ∧
      SeriesHasSum (fun k => ∫ x in a..b, u k x) (∫ x in a..b, ∑' k, u k x)) ∧
    ∀ (u' : ℕ → ℝ → ℝ) (M' : ℕ → ℝ),
      (∀ k, ∀ x ∈ Icc a b, HasDerivWithinAt (u k) (u' k x) (Icc a b) x) →
      (∀ k, ContinuousOn (u' k) (Icc a b)) → (∀ k, ∀ x ∈ Icc a b, |u' k x| ≤ M' k) →
      SeriesConverges M' →
      ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => ∑' k, u k x) (∑' k, u' k x) (Icc a b) x := by
  have hsn : ∀ (v : ℕ → ℝ → ℝ), (∀ k, ContinuousOn (v k) (Icc a b)) →
      ∀ n, ContinuousOn (fsPartialSum v n) (Icc a b) := fun v hv n => by
    change ContinuousOn (fun x => ∑ k ∈ Finset.range n, v k x) (Icc a b)
    exact continuousOn_finsetSum _ fun k _ => hv k
  have hU := (fs_weierstrass_m_test hM hMs).1
  have hI := fs_uniform_limit_integral hab (hsn u hu) hU
  refine ⟨⟨hI.1, hI.2.2.1.congr fun n => ?_⟩, fun u' M' hd hu' hM' hMs' x hx => ?_⟩
  · change (∫ x in a..b, ∑ k ∈ Finset.range n, u k x) = ∑ k ∈ Finset.range n, ∫ x in a..b, u k x
    exact intervalIntegral.integral_finsetSum fun k _ => (hu k).intervalIntegrable_of_Icc hab
  · have hU' := (fs_weierstrass_m_test hM' hMs').1
    have hdn : ∀ n, ∀ y ∈ Icc a b,
        HasDerivWithinAt (fsPartialSum u n) (fsPartialSum u' n y) (Icc a b) y := by
      intro n y hy
      change HasDerivWithinAt (fun x => ∑ k ∈ Finset.range n, u k x)
        (∑ k ∈ Finset.range n, u' k y) (Icc a b) y
      exact HasDerivWithinAt.fun_sum fun k _ => hd k y hy
    have ha : a ∈ Icc a b := left_mem_Icc.2 hab
    obtain ⟨F, hF, hFd⟩ := fs_uniform_limit_derivative hdn (hsn u' hu') hU' ha
      ⟨_, hU.pointwise a ha⟩
    have heq : EqOn (fun x => ∑' k, u k x) F (Icc a b) := fun y hy =>
      tendsto_nhds_unique (seqTendsTo_iff_tendsto.1 (hU.pointwise y hy))
        (seqTendsTo_iff_tendsto.1 (hF.pointwise y hy))
    exact (hFd x hx).congr_of_mem heq hx

/-! ### Takagi's function -/

/-- The distance `s(x)` from `x` to the nearest integer. -/
noncomputable def fsSaw (x : ℝ) : ℝ :=
  |x - round x|

theorem fsSaw_nonneg (x : ℝ) : 0 ≤ fsSaw x :=
  abs_nonneg _

theorem fsSaw_le_half (x : ℝ) : fsSaw x ≤ 1 / 2 :=
  abs_sub_round x

theorem fsSaw_intCast (z : ℤ) : fsSaw z = 0 := by
  simp [fsSaw, round_intCast]

/-- The function `s` moves by at most `|x - y|`. -/
theorem fsSaw_sub_le (x y : ℝ) : |fsSaw x - fsSaw y| ≤ |x - y| := by
  have key : ∀ x y : ℝ, fsSaw x ≤ |x - y| + fsSaw y := fun x y =>
    (round_le x (round y)).trans (abs_sub_le x y (round y))
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · linarith [key x y]
  · linarith [key y x, abs_sub_comm x y]

theorem continuous_fsSaw : Continuous fsSaw :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using fsSaw_sub_le x y).continuous

/-- Takagi's function is `T(x) = ∑_{k=0}^∞ s(2ᵏ x) / 2ᵏ` for `x ∈ ℝ`, where `s(x)` is the distance
from `x` to the nearest integer.

In Lean: the sum is Mathlib's `∑'`. -/
@[book "def:fs-takagi"]
noncomputable def fsTakagi (x : ℝ) : ℝ :=
  ∑' k : ℕ, fsSaw (2 ^ k * x) / 2 ^ k

theorem fsTakagi_term_le (k : ℕ) (x : ℝ) : fsSaw (2 ^ k * x) / 2 ^ k ≤ (1 / 2) ^ k := by
  rw [one_div_pow]
  gcongr
  linarith [fsSaw_le_half (2 ^ k * x)]

theorem summable_fsTakagi (x : ℝ) : Summable fun k : ℕ => fsSaw (2 ^ k * x) / 2 ^ k :=
  Summable.of_nonneg_of_le (fun k => div_nonneg (fsSaw_nonneg _) (by positivity))
    (fun k => fsTakagi_term_le k x)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem continuous_fsTakagi : Continuous fsTakagi :=
  continuous_tsum
    (fun _ => (continuous_fsSaw.comp (continuous_const.mul continuous_id)).div_const _)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun k x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (fsSaw_nonneg _) (by positivity))]
      exact fsTakagi_term_le k x

/-- Chords that straddle a point: let `f` be differentiable at `x`, and let `uₙ ≤ x ≤ vₙ` with
`uₙ < vₙ` and `vₙ - uₙ → 0`. Then `(f(vₙ) - f(uₙ)) / (vₙ - uₙ) → f'(x)`.

In Lean: the derivative `f'` is given by Mathlib's `HasDerivAt`. -/
@[book "lem:fs-straddle"]
theorem fs_straddle {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) {u v : ℕ → ℝ}
    (hu : ∀ n, u n ≤ x) (hv : ∀ n, x ≤ v n) (huv : ∀ n, u n < v n)
    (hlen : Tendsto (fun n => v n - u n) atTop (𝓝 0)) :
    Tendsto (fun n => (f (v n) - f (u n)) / (v n - u n)) atTop (𝓝 f') := by
  have hu' : Tendsto u atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := x)).sub hlen) tendsto_const_nhds
      (fun n => by linarith [hv n]) hu
  have hv' : Tendsto v atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := x)).add hlen) hv (fun n => by linarith [hu n])
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ho := (hasDerivAt_iff_isLittleO.1 hf).def (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu'.eventually ho).and (hv'.eventually ho))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1 h2
  have hpos : 0 < v n - u n := sub_pos.2 (huv n)
  have e : (f (v n) - f (u n)) / (v n - u n) - f' =
      (f (v n) - f (u n) - f' * (v n - u n)) / (v n - u n) := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  calc |f (v n) - f (u n) - f' * (v n - u n)|
      = |(f (v n) - f x - (v n - x) * f') - (f (u n) - f x - (u n - x) * f')| := by
        congr 1; ring
    _ ≤ |f (v n) - f x - (v n - x) * f'| + |f (u n) - f x - (u n - x) * f'| := abs_sub _ _
    _ ≤ ε / 2 * |v n - x| + ε / 2 * |u n - x| := add_le_add h2 h1
    _ = ε / 2 * (v n - u n) := by
        rw [abs_of_nonneg (sub_nonneg.2 (hv n)), abs_of_nonpos (sub_nonpos.2 (hu n))]
        ring
    _ < ε * (v n - u n) := by linarith [mul_pos hε hpos]

/-- At a point `j / 2ᵐ` with `m ≥ 1`, the number `2ᵐ s(j / 2ᵐ)` is an integer of the same parity
as `j`. -/
theorem fsSaw_dyadic (j : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ w : ℤ, (2 : ℝ) ^ m * fsSaw (j / 2 ^ m) = j + 2 * w := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  set r : ℤ := round ((j : ℝ) / 2 ^ (p + 1)) with hr
  have h2 : (0 : ℝ) < 2 ^ (p + 1) := by positivity
  have e : (2 : ℝ) ^ (p + 1) * fsSaw (j / 2 ^ (p + 1)) = |(j : ℝ) - 2 ^ (p + 1) * r| := by
    rw [fsSaw, ← hr]
    calc (2 : ℝ) ^ (p + 1) * |(j : ℝ) / 2 ^ (p + 1) - r|
        = |(2 : ℝ) ^ (p + 1)| * |(j : ℝ) / 2 ^ (p + 1) - r| := by rw [abs_of_pos h2]
      _ = |(2 : ℝ) ^ (p + 1) * ((j : ℝ) / 2 ^ (p + 1) - r)| := (abs_mul _ _).symm
      _ = |(j : ℝ) - 2 ^ (p + 1) * r| := by congr 1; field_simp
  rw [e]
  rcases abs_choice ((j : ℝ) - 2 ^ (p + 1) * r) with h | h
  · exact ⟨-(2 ^ p * r), by rw [h]; push_cast; ring⟩
  · exact ⟨2 ^ p * r - j, by rw [h]; push_cast; ring⟩

/-- For `k ≥ n` the point `2ᵏ j / 2ⁿ` is an integer, so the term `s(2ᵏ j / 2ⁿ)` is 0. -/
theorem fsSaw_dyadic_eq_zero (j : ℤ) {n k : ℕ} (hk : n ≤ k) :
    fsSaw (2 ^ k * ((j : ℝ) / 2 ^ n)) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : (2 : ℝ) ^ (n + d) * ((j : ℝ) / 2 ^ n) = ((j * 2 ^ d : ℤ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, fsSaw_intCast]

/-- At a point `j / 2ⁿ`, the number `2ⁿ T(j / 2ⁿ)` is `n j` plus an even integer. -/
theorem fsTakagi_dyadic (j : ℤ) (n : ℕ) :
    ∃ w : ℤ, (2 : ℝ) ^ n * fsTakagi (j / 2 ^ n) = n * j + 2 * w := by
  have hsum : (2 : ℝ) ^ n * fsTakagi (j / 2 ^ n) =
      ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * fsSaw (j / 2 ^ (n - k)) := by
    rw [fsTakagi, tsum_eq_sum (s := Finset.range n) fun k hk => by
      rw [fsSaw_dyadic_eq_zero j (not_lt.1 (Finset.mem_range.not.1 hk)), zero_div],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := (Finset.mem_range.1 hk).le
    have hp : (2 : ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    have e : (2 : ℝ) ^ k * ((j : ℝ) / 2 ^ n) = j / 2 ^ (n - k) := by
      rw [hp]
      field_simp
    rw [e, hp]
    field_simp
  have hA : ∀ k, ∃ w : ℤ, k < n →
      (2 : ℝ) ^ (n - k) * fsSaw (j / 2 ^ (n - k)) = j + 2 * w := fun k => by
    by_cases hk : k < n
    · obtain ⟨w, hw⟩ := fsSaw_dyadic j (m := n - k) (by omega)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose w hw using hA
  refine ⟨∑ k ∈ Finset.range n, w k, ?_⟩
  rw [hsum, Finset.sum_congr rfl fun k hk => hw k (Finset.mem_range.1 hk)]
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]

/-- Takagi's function has no derivative: Takagi's function `T` is continuous on `ℝ`, and it is
differentiable at no point of `ℝ`. -/
@[book "thm:fs-takagi-nowhere"]
theorem fs_takagi_nowhere : Continuous fsTakagi ∧ ∀ x, ¬DifferentiableAt ℝ fsTakagi x := by
  refine ⟨continuous_fsTakagi, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℤ, j = fun n => ⌊(2 : ℝ) ^ n * x⌋ := ⟨_, rfl⟩
  have hfl : ∀ n, (j n : ℝ) ≤ 2 ^ n * x ∧ 2 ^ n * x < j n + 1 := fun n => by
    rw [hj]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hpow : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hu : ∀ n, (j n : ℝ) / 2 ^ n ≤ x := fun n => by
    rw [div_le_iff₀ (hpow n), mul_comm]
    exact (hfl n).1
  have hv : ∀ n, x ≤ ((j n + 1 : ℤ) : ℝ) / 2 ^ n := fun n => by
    rw [le_div_iff₀ (hpow n), mul_comm]
    push_cast
    exact (hfl n).2.le
  have huv : ∀ n, (j n : ℝ) / 2 ^ n < ((j n + 1 : ℤ) : ℝ) / 2 ^ n := fun n => by
    rw [div_lt_div_iff_of_pos_right (hpow n)]
    push_cast
    linarith
  have hlen : Tendsto (fun n => ((j n + 1 : ℤ) : ℝ) / 2 ^ n - (j n : ℝ) / 2 ^ n) atTop
      (𝓝 0) := by
    have e : (fun n : ℕ => ((j n + 1 : ℤ) : ℝ) / 2 ^ n - (j n : ℝ) / 2 ^ n) =
        fun n => (1 / 2 : ℝ) ^ n := by
      funext n
      push_cast
      rw [one_div_pow]
      ring
    rw [e]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim := fs_straddle hx.hasDerivAt hu hv huv hlen
  -- The slope over `[j / 2ⁿ, (j + 1) / 2ⁿ]` is `n` plus an even integer.
  have hD : ∀ n, ∃ W : ℤ, (fsTakagi (((j n + 1 : ℤ) : ℝ) / 2 ^ n) -
      fsTakagi ((j n : ℝ) / 2 ^ n)) / (((j n + 1 : ℤ) : ℝ) / 2 ^ n - (j n : ℝ) / 2 ^ n) =
      n + 2 * W := by
    intro n
    obtain ⟨w₁, h₁⟩ := fsTakagi_dyadic (j n + 1) n
    obtain ⟨w₂, h₂⟩ := fsTakagi_dyadic (j n) n
    refine ⟨w₁ - w₂, ?_⟩
    have e : ((j n + 1 : ℤ) : ℝ) / 2 ^ n - (j n : ℝ) / 2 ^ n = 1 / 2 ^ n := by
      push_cast
      ring
    rw [e, div_div_eq_mul_div, div_one, sub_mul, mul_comm (fsTakagi _),
      mul_comm (fsTakagi _), h₁, h₂]
    push_cast
    ring
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 2) (by norm_num)
  obtain ⟨W₁, h₁⟩ := hD N
  obtain ⟨W₂, h₂⟩ := hD (N + 1)
  have a1 := hN N le_rfl
  have a2 := hN (N + 1) (by omega)
  rw [Real.dist_eq, h₁] at a1
  rw [Real.dist_eq, h₂] at a2
  obtain ⟨b1, b2⟩ := abs_lt.1 a1
  obtain ⟨b3, b4⟩ := abs_lt.1 a2
  push_cast at b3 b4
  rcases le_or_gt 0 (W₂ - W₁) with ht | ht
  · have : (0 : ℝ) ≤ (W₂ : ℝ) - W₁ := by exact_mod_cast ht
    linarith
  · have : (W₂ : ℝ) - W₁ ≤ -1 := by
      have : W₂ - W₁ ≤ -1 := by omega
      exact_mod_cast this
    linarith

/-! ### Approximation by polynomials -/

/-- The Bernstein basis polynomial `b_{n,k}(x) = C(n, k) xᵏ (1 - x)ⁿ⁻ᵏ`. -/
@[book "def:bernstein-polynomial"]
def fsBernsteinBasis (n k : ℕ) (x : ℝ) : ℝ :=
  n.choose k * x ^ k * (1 - x) ^ (n - k)

/-- Bernstein polynomial: let `f : [0, 1] → ℝ` and `n ≥ 1`. The Bernstein polynomial of degree
`n` of `f` is `Bₙ f(x) = ∑_{k=0}^n f(k/n) b_{n,k}(x)`, with
`b_{n,k}(x) = C(n, k) xᵏ (1 - x)ⁿ⁻ᵏ`.

In Lean: `f` is a function `ℝ → ℝ`, and `n` is any natural number (for `n = 0` Lean reads `0/0`
as 0). -/
@[book "def:bernstein-polynomial"]
noncomputable def fsBernstein (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f (k / n) * fsBernsteinBasis n k x

/-- The basis polynomials are Mathlib's `bernsteinPolynomial`. -/
theorem fsBernsteinBasis_eq (n k : ℕ) (x : ℝ) :
    fsBernsteinBasis n k x = (bernsteinPolynomial ℝ n k).eval x := by
  simp [fsBernsteinBasis, bernsteinPolynomial]

/-- On `[0, 1]`, the Bernstein polynomial of `f` is Mathlib's `bernsteinApproximation`. -/
theorem fsBernstein_eq_bernsteinApproximation {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (n : ℕ) (x : unitInterval) :
    fsBernstein f n x = bernsteinApproximation n ⟨fun t => f t, hf.domRestrict⟩ x := by
  rw [bernsteinApproximation.apply, fsBernstein,
    ← Fin.sum_univ_eq_sum_range (fun k => f (k / n) * fsBernsteinBasis n k x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hz : (⟨fun t => f t, hf.domRestrict⟩ : C(unitInterval, ℝ)) (bernstein.z k) =
      f ((k : ℕ) / n) := rfl
  rw [bernstein_apply, smul_eq_mul, fsBernsteinBasis, hz]
  ring

/-- Three sums: for `n ≥ 1` and all `x`, `∑_{k=0}^n b_{n,k}(x) = 1`,
`∑_{k=0}^n (k/n) b_{n,k}(x) = x` and `∑_{k=0}^n (k/n - x)² b_{n,k}(x) = x(1 - x)/n`. -/
@[book "lem:fs-bernstein-moments"]
theorem fs_bernstein_moments {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), fsBernsteinBasis n k x = 1 ∧
    ∑ k ∈ Finset.range (n + 1), (k / n : ℝ) * fsBernsteinBasis n k x = x ∧
    ∑ k ∈ Finset.range (n + 1), ((k / n : ℝ) - x) ^ 2 * fsBernsteinBasis n k x =
      x * (1 - x) / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ∀ k, (bernsteinPolynomial ℝ n k).eval x = fsBernsteinBasis n k x := fun k =>
    (fsBernsteinBasis_eq n k x).symm
  have h0 := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  have h1 := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  have h2 := congrArg (Polynomial.eval x) (bernsteinPolynomial.variance ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_one, nsmul_eq_mul] at h0 h1 h2
  simp only [e] at h0 h1 h2
  refine ⟨h0, ?_, ?_⟩
  · have : ∑ k ∈ Finset.range (n + 1), (k / n : ℝ) * fsBernsteinBasis n k x =
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) * fsBernsteinBasis n k x) / n := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, h1]
    field_simp
  · have : ∑ k ∈ Finset.range (n + 1), ((k / n : ℝ) - x) ^ 2 * fsBernsteinBasis n k x =
        (∑ k ∈ Finset.range (n + 1), ((n : ℝ) * x - k) ^ 2 * fsBernsteinBasis n k x) / n ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by field_simp; ring
    rw [this, h2]
    field_simp

/-- Weierstrass approximation theorem: let `f` be continuous on `[a, b]`. For each `ε > 0`
there is a polynomial `p` with `‖f - p‖_[a,b] < ε`. On `[0, 1]`, `Bₙ f → f` uniformly.

In Lean: the polynomial is a Mathlib `Polynomial ℝ`, evaluated with `Polynomial.eval`. -/
@[book "thm:weierstrass-approximation"]
theorem fs_weierstrass_approximation (f : ℝ → ℝ) :
    (∀ a b, ContinuousOn f (Icc a b) → ∀ ε > 0,
      ∃ p : Polynomial ℝ, fsNorm (Icc a b) (fun x => f x - p.eval x) < ε) ∧
    (ContinuousOn f (Icc 0 1) → FsUniform (Icc 0 1) (fsBernstein f) f) := by
  refine ⟨fun a b hf ε hε => ?_, fun hf => ?_⟩
  · obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf (ε / 2) (half_pos hε)
    exact ⟨p, (fsNorm_le (fun x hx => by rw [abs_sub_comm]; exact (hp x hx).le)
      (half_pos hε).le).trans_lt (half_lt_self hε)⟩
  · have h := bernsteinApproximation_uniform (⟨fun t => f t, hf.domRestrict⟩ : C(unitInterval, ℝ))
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at h
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
    refine ⟨N, fun n hn x hx => ?_⟩
    have := hN n hn ⟨x, hx⟩
    rw [Real.dist_eq, ← fsBernstein_eq_bernsteinApproximation hf] at this
    rw [abs_sub_comm]
    exact this

/-- de Casteljau's algorithm for `Bₙ f(x)`: given the values `cₖ = f(k/n)` for `k = 0, …, n`,
and `x ∈ [0, 1]`, for `r = 1, 2, …, n` and `k = 0, 1, …, n - r` set
`cₖ = (1 - x) cₖ + x cₖ₊₁`, and return `c₀`.

In Lean: `fsCasteljau c x r k` is the value of `cₖ` after round `r`. Each round is a function of
`k`, given for all `k`; for `k ≤ n - r` it holds the values of the algorithm. -/
@[book "alg:bernstein"]
def fsCasteljau (c : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | 0 => c
  | r + 1 => fun k => (1 - x) * fsCasteljau c x r k + x * fsCasteljau c x r (k + 1)

/-- The output `c₀` of de Casteljau's algorithm after `n` rounds, with `cₖ = f(k/n)`. -/
@[book "alg:bernstein"]
noncomputable def fsCasteljauRun (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  fsCasteljau (fun k => f (k / n)) x n 0

/-- Pascal's rule for the basis polynomials. -/
theorem fsBernsteinBasis_succ (r j : ℕ) (x : ℝ) :
    fsBernsteinBasis (r + 1) (j + 1) x =
      x * fsBernsteinBasis r j x + (1 - x) * fsBernsteinBasis r (j + 1) x := by
  simp only [fsBernsteinBasis, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  rcases lt_or_ge j r with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show j + d + 1 - j = d + 1 by omega, show j + d + 1 - (j + 1) = d by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < j + 1)]
    rcases h.lt_or_eq with h' | rfl
    · rw [Nat.choose_eq_zero_of_lt h']
      simp
    · simp
      ring

/-- The rounds of de Casteljau's algorithm in closed form. -/
theorem fsCasteljau_eq (c : ℕ → ℝ) (x : ℝ) :
    ∀ r k, fsCasteljau c x r k =
      ∑ j ∈ Finset.range (r + 1), c (k + j) * fsBernsteinBasis r j x
  | 0, k => by simp [fsCasteljau, fsBernsteinBasis]
  | r + 1, k => by
    have hz : fsBernsteinBasis r (r + 1) x = 0 := by
      simp [fsBernsteinBasis, Nat.choose_succ_self]
    have h0 : fsBernsteinBasis (r + 1) 0 x = (1 - x) * fsBernsteinBasis r 0 x := by
      simp [fsBernsteinBasis, pow_succ]
      ring
    have hk : ∑ j ∈ Finset.range (r + 1), c (k + j) * fsBernsteinBasis r j x =
        ∑ j ∈ Finset.range (r + 2), c (k + j) * fsBernsteinBasis r j x := by
      rw [Finset.sum_range_succ _ (r + 1), hz, mul_zero, add_zero]
    have e1 : ∑ j ∈ Finset.range (r + 1), c (k + (j + 1)) * fsBernsteinBasis (r + 1) (j + 1) x =
        x * ∑ j ∈ Finset.range (r + 1), c (k + 1 + j) * fsBernsteinBasis r j x +
        (1 - x) * ∑ j ∈ Finset.range (r + 1), c (k + (j + 1)) * fsBernsteinBasis r (j + 1) x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fsBernsteinBasis_succ, show k + 1 + j = k + (j + 1) by omega]
      ring
    simp only [fsCasteljau]
    rw [fsCasteljau_eq c x r k, fsCasteljau_eq c x r (k + 1), hk,
      Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ (r + 1), e1, h0]
    ring

/-- de Casteljau's algorithm is correct: after round `r` of the algorithm,
`cₖ = ∑_{j=0}^r f((k + j)/n) b_{r,j}(x)` for `k = 0, …, n - r`. In particular the algorithm
returns `Bₙ f(x)`.

In Lean: the formula holds for all `k`. -/
@[book "prop:fs-de-casteljau"]
theorem fs_de_casteljau (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (∀ r k, fsCasteljau (fun k => f (k / n)) x r k =
      ∑ j ∈ Finset.range (r + 1), f (((k + j : ℕ) : ℝ) / n) * fsBernsteinBasis r j x) ∧
    fsCasteljauRun f n x = fsBernstein f n x := by
  refine ⟨fun r k => fsCasteljau_eq _ x r k, ?_⟩
  rw [fsCasteljauRun, fsCasteljau_eq, fsBernstein]
  simp only [zero_add]

end Math3.N1
