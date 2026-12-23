/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.Positivity
import Math3.Core

/-!
# N13 Harmonic Analysis, Chapter 1: The Hardy-Littlewood maximal function

This file states the chapter on the maximal function. It covers:

* dyadic cubes in `ℝⁿ`: the cubes of one generation are disjoint and cover `ℝⁿ`, each cube lies
  in its parent, and two dyadic cubes are nested or disjoint;
* the dyadic maximal function for a measure;
* the distribution function of a measurable function and the weak `Lᵖ` spaces;
* the Besicovitch covering theorem, with Mathlib's number `5ⁿ` of families;
* the differentiation of a locally finite measure by another one, from Mathlib;
* the Poisson kernel of the half-space, and that it is positive.

Not stated here: the dyadic maximal theorem, Kolmogorov's inequality, the comparison of centred
cubes and dyadic cubes, the shifted grids, the rising sun lemma, the maximal theorem for a Radon
measure, the end point `L log L`, the Fefferman-Stein inequality, the strong maximal theorem and
the differentiation by rectangles, the rectangles in all directions, the bound of convolutions by
the maximal function, the other properties of the Poisson kernel, and the nontangential limits.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N13

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Dyadic cubes -/

/-- The dyadic cube of side `2 ^ (-j)` with the corner `k * 2 ^ (-j)`: the points `x` of `ℝⁿ`
with `k t * 2 ^ (-j) ≤ x t < (k t + 1) * 2 ^ (-j)` for each coordinate `t`. The two bounds are
written with the floor, as `⌊x t * 2 ^ j⌋ = k t`. The family `𝒟_j` of the book is the family of
the cubes `dyadicCube n j k` for all `k`. -/
def dyadicCube (n : ℕ) (j : ℤ) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ t, ⌊x t * 2 ^ j⌋ = k t}

theorem mem_dyadicCube {n : ℕ} {j : ℤ} {k : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ dyadicCube n j k ↔ ∀ t, ⌊x t * 2 ^ j⌋ = k t :=
  Iff.rfl

/-- The floor at a coarser level is the integer quotient of the floor at a finer level. -/
theorem floor_mul_zpow_eq_div (x : ℝ) (i : ℤ) (d : ℕ) :
    ⌊x * 2 ^ i⌋ = ⌊x * 2 ^ (i + d)⌋ / 2 ^ d := by
  have h : x * 2 ^ i = x * 2 ^ (i + d) / ((2 ^ d : ℕ) : ℝ) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero d two_ne_zero)]
  rw [h, Int.floor_div_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- A dyadic cube lies in the cube `d` generations before it. -/
theorem dyadicCube_subset (n : ℕ) (j : ℤ) (d : ℕ) (k : Fin n → ℤ) :
    dyadicCube n (j + d) k ⊆ dyadicCube n j (fun t => k t / 2 ^ d) := fun x hx =>
  mem_dyadicCube.2 fun t => by rw [floor_mul_zpow_eq_div (x t) j d, mem_dyadicCube.1 hx t]

theorem dyadicCube_disjoint_or_subset {n : ℕ} (i : ℤ) (d : ℕ) (k l : Fin n → ℤ) :
    Disjoint (dyadicCube n i k) (dyadicCube n (i + d) l) ∨
      dyadicCube n (i + d) l ⊆ dyadicCube n i k := by
  by_cases h : k = fun t => l t / 2 ^ d
  · right
    rw [h]
    exact dyadicCube_subset n i d l
  · left
    refine Set.disjoint_left.2 fun x hk hl => h ?_
    funext t
    rw [← mem_dyadicCube.1 hk t]
    exact mem_dyadicCube.1 (dyadicCube_subset n i d l hl) t

/-- **Dyadic cubes.**
1. For each $k$ the cubes of $\mathcal{D}_k$ are disjoint, and their union is $\mathbb{R}^n$.
2. Each cube of $\mathcal{D}_k$ lies in exactly one cube of $\mathcal{D}_{k-1}$, its parent.
3. Two dyadic cubes are disjoint, or one of them lies in the other.

Partial: Part 4, on maximal cubes, and the children of a cube in part 2 are left out. The
uniqueness of the parent follows from part 1. -/
@[book "prop:hmx-dyadic-cubes"]
theorem dyadicCube_props (n : ℕ) :
    (∀ j : ℤ, (Pairwise fun k l => Disjoint (dyadicCube n j k) (dyadicCube n j l)) ∧
      ⋃ k, dyadicCube n j k = univ) ∧
    (∀ (j : ℤ) (k : Fin n → ℤ), dyadicCube n j k ⊆ dyadicCube n (j - 1) (fun t => k t / 2)) ∧
    (∀ (i j : ℤ) (k l : Fin n → ℤ), Disjoint (dyadicCube n i k) (dyadicCube n j l) ∨
      dyadicCube n i k ⊆ dyadicCube n j l ∨ dyadicCube n j l ⊆ dyadicCube n i k) := by
  refine ⟨fun j => ⟨fun k l hkl => ?_, ?_⟩, fun j k x hx => ?_, fun i j k l => ?_⟩
  · exact Set.disjoint_left.2 fun x hk hl =>
      hkl (funext fun t => (mem_dyadicCube.1 hk t).symm.trans (mem_dyadicCube.1 hl t))
  · exact eq_univ_of_forall fun x =>
      mem_iUnion.2 ⟨fun t => ⌊x t * 2 ^ j⌋, mem_dyadicCube.2 fun _ => rfl⟩
  · refine mem_dyadicCube.2 fun t => ?_
    have e := floor_mul_zpow_eq_div (x t) (j - 1) 1
    rw [show j - 1 + ((1 : ℕ) : ℤ) = j by omega, pow_one, mem_dyadicCube.1 hx t] at e
    exact e
  · rcases le_total i j with hij | hij
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + d := ⟨(j - i).toNat, by omega⟩
      rcases dyadicCube_disjoint_or_subset i d k l with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = j + d := ⟨(i - j).toNat, by omega⟩
      rcases dyadicCube_disjoint_or_subset j d l k with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)

/-! ### Maximal functions and weak spaces -/

/-- **Dyadic maximal function.** Let $f \in L^1_{\mathrm{loc}}(\mu)$. The dyadic maximal function
of $f$ for the measure $\mu$ is
$M_d^\mu f(x) = \sup_{Q \ni x} \frac{1}{\mu(Q)} \int_Q |f| \, d\mu$, where $Q$ runs through the
dyadic cubes with $x \in Q$ and $\mu(Q) > 0$. If there is no such cube, the value is $0$.

In Lean: the value is in `ℝ≥0∞`, and the supremum of the empty family is `0`. -/
@[book "def:hmx-dyadic-maximal"]
noncomputable def dyadicMaximal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (Fin n → ℝ)) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ (j : ℤ) (k : Fin n → ℤ) (_ : x ∈ dyadicCube n j k) (_ : μ (dyadicCube n j k) ≠ 0),
    (μ (dyadicCube n j k))⁻¹ * ∫⁻ y in dyadicCube n j k, ‖f y‖ₑ ∂μ

/-- **Distribution function.** Let $\mu$ be a measure on $X$, and let $f$ be a measurable function
on $X$. The distribution function of $f$ is $d_f(\alpha) = \mu\{x \in X : |f(x)| > \alpha\}$
for $\alpha > 0$.

In Lean: `f` has values in a normed group, and the definition is made for all real `α`. -/
@[book "def:hmx-distribution"]
noncomputable def distributionFn {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) (α : ℝ) : ℝ≥0∞ :=
  μ {x | α < ‖f x‖}

/-- The weak `Lᵖ` quantity `‖f‖_{p,∞} = sup_{α > 0} α d_f(α)^{1/p}`. It is not a norm. -/
noncomputable def weakLpNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (α : ℝ) (_ : 0 < α), ENNReal.ofReal α * distributionFn μ f α ^ (1 / p)

/-- **Weak $L^p$.** Let $0 < p < \infty$. The weak $L^p$ space $L^{p,\infty}(\mu)$ is the set of
the measurable functions $f$, up to equality almost everywhere, with
$\lVert f \rVert_{p,\infty} = \sup_{\alpha > 0} \alpha \, d_f(\alpha)^{1/p} < \infty$.

In Lean: the predicate that `f` is in the space. The classes up to equality almost everywhere are
not formed. -/
@[book "def:hmx-weak-lp"]
def MemWeakLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) (p : ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ weakLpNorm μ f p < ∞

/-! ### Besicovitch and the differentiation of measures -/

/-- **Besicovitch covering theorem.** Let $A \subseteq \mathbb{R}^n$ be bounded, and for each
$x \in A$ let $\bar{B}(x)$ be a closed ball with center $x$ and radius $r(x) > 0$. Then there are
$N_n$ countable subfamilies of these balls such that the balls of each subfamily are disjoint, and
the balls of all subfamilies together cover $A$.

In Lean: Mathlib's form, for any finite-dimensional real normed space, with a family of balls of
bounded radii, and with the open balls that cover the centers.

Partial: The number of families is Mathlib's `multiplicity E ≤ 5ⁿ` and not `50ⁿ`, and the
families are not shown to be countable. -/
@[book "thm:hmx-besicovitch"]
theorem hmx_besicovitch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {β : Type*} (q : Besicovitch.BallPackage β E) :
    ∃ N ≤ 5 ^ Module.finrank ℝ E, ∃ s : Fin N → Set β,
      (∀ i, (s i).PairwiseDisjoint fun j => Metric.closedBall (q.c j) (q.r j)) ∧
        range q.c ⊆ ⋃ i, ⋃ j ∈ s i, Metric.ball (q.c j) (q.r j) :=
  ⟨Besicovitch.multiplicity E, Besicovitch.multiplicity_le,
    Besicovitch.exist_disjoint_covering_families (Besicovitch.one_lt_goodτ E)
      (Besicovitch.isEmpty_satelliteConfig_multiplicity E) q⟩

/-- **Differentiation of Radon measures.** Let $\mu$ be a Radon measure on $\mathbb{R}^n$, and let
$\nu$ be a Radon measure with the Lebesgue decomposition $\nu = f\mu + \nu_s$. Then for
$\mu$-almost every $x$, $\lim_{r \to 0} \frac{\nu(B_r(x))}{\mu(B_r(x))} = f(x)$.

In Lean: Mathlib's `Besicovitch.ae_tendsto_rnDeriv`, with closed balls, for locally finite
measures on a finite-dimensional real normed space. The density `f` is the Radon-Nikodym
derivative `ν.rnDeriv μ`.

Partial: Only part 2 is stated, and the other parts are left out. -/
@[book "cor:hmx-differentiation"]
theorem hmx_differentiation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν μ : Measure E)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ν (Metric.closedBall x r) / μ (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 (ν.rnDeriv μ x)) :=
  Besicovitch.ae_tendsto_rnDeriv ν μ

/-! ### The Poisson kernel -/

/-- **Poisson kernel and extension.** The Poisson kernel of the half-space
$\mathbb{R}^{n+1}_+$ is $P_t(x) = c_n \frac{t}{(t^2 + |x|^2)^{(n+1)/2}}$ with
$c_n = \Gamma\big(\frac{n+1}{2}\big) / \pi^{(n+1)/2}$.

Partial: The Poisson extension $u(x, t) = P_t * f(x)$ is left out. -/
@[book "def:hmx-poisson"]
noncomputable def poissonKernel (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t /
    (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2)

/-- **Properties of the Poisson kernel.** $P_t > 0$.

Partial: only the positivity in part 1. The integral, the Fourier transform, the harmonic
extension and the bound by the maximal function are not stated. -/
theorem poissonKernel_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 < poissonKernel n t x := by
  refine div_pos (mul_pos (div_pos ?_ (by positivity)) ht) (by positivity)
  exact Real.Gamma_pos_of_pos (by positivity)

end Math3.N13
