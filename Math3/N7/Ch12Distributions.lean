/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Basic.Real.Sign
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Math3.Core

/-!
# N7 Chapter 12: Locally convex spaces and distributions

The statements of Chapter 12 of N7 Functional Analysis. A locally convex space is a vector space
with a topology and a family of seminorms that gives this topology and separates the points. The
test functions are the type `𝓓(Ω, ℂ)` of Mathlib. A distribution is a linear functional on the test
functions with the bounds of the book, and the derivatives `∂^α` are the repeated directional
derivatives along a list of vectors.

Not stated here:

* `prop:lcvx-point-support`: the proof needs the Taylor formula of each order for functions of
  several variables with bounds of all the derivatives of the remainder, which Mathlib does not
  have.
* `thm:lcvx-fundamental-laplace`: Mathlib has no Green formula for the region outside a ball, so
  the integrals of `log |x|` and `1 / |x|` times a Laplacian cannot be computed here in a short way.
* `prop:lcvx-solve`: Mathlib has no convolution of a distribution and a test function.
* `thm:lcvx-malgrange-ehrenpreis`: Mathlib has no theorem on fundamental solutions, and the proof
  needs the Fourier transform of test functions as entire functions of several variables.
* `prop:lcvx-holomorphic-frechet`: Mathlib has no theorem of Montel for holomorphic functions and
  no metric on the space `H(U)`.
-/

namespace Math3.N7

open Filter Topology Set Function MeasureTheory
open scoped Uniformity Pointwise ContDiff Distributions Convolution ENNReal NNReal

universe u v w

section Seminorms

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
  {Y : Type w} [AddCommGroup Y] [Module 𝕜 Y] {ι : Type*} {κ : Type*}

/-! ### Seminorms and locally convex spaces -/

/-- A **seminorm** on `X` is a function `p : X → [0, ∞)` with `p(x + y) ≤ p(x) + p(y)` and
`p(λ x) = |λ| p(x)`. The family part of the definition is `LcvxSeparating`. -/
@[book "def:lcvx-seminorm"]
structure LcvxIsSeminorm (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
    (p : X → ℝ) : Prop where
  /-- The values are not negative. -/
  nonneg : ∀ x, 0 ≤ p x
  /-- The triangle inequality. -/
  add_le : ∀ x y, p (x + y) ≤ p x + p y
  /-- A scalar goes out with its modulus. -/
  smul : ∀ (c : 𝕜) x, p (c • x) = ‖c‖ * p x

/-- The seminorms of the book are the functions of Mathlib's type `Seminorm 𝕜 X`. -/
theorem lcvx_isSeminorm_iff (p : X → ℝ) :
    LcvxIsSeminorm 𝕜 p ↔ ∃ q : Seminorm 𝕜 X, (q : X → ℝ) = p := by
  constructor
  · intro h
    exact ⟨Seminorm.of p h.add_le h.smul, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨apply_nonneg q, map_add_le_add q, map_smul_eq_mul q⟩

/-- A family of seminorms on `X` is **separating** if for each `x ≠ 0` there is a seminorm `p` of
the family with `p(x) ≠ 0`. -/
@[book "def:lcvx-seminorm"]
def LcvxSeparating (p : ι → Seminorm 𝕜 X) : Prop := ∀ x, x ≠ 0 → ∃ i, p i x ≠ 0

/-- A **topological vector space** is a vector space with a Hausdorff topology in which the addition
and the multiplication by scalars are continuous. -/
@[book "def:lcvx-locally-convex"]
structure LcvxTopVectorSpace (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] : Prop where
  /-- Two points have disjoint neighbourhoods. -/
  t2 : T2Space X
  /-- The addition is continuous. -/
  add : Continuous fun q : X × X => q.1 + q.2
  /-- The multiplication by scalars is continuous. -/
  smul : Continuous fun q : 𝕜 × X => q.1 • q.2

/-- A **locally convex space** is a vector space with a separating family of seminorms and with the
topology of the family.

In Lean: `LcvxSpace p` says that the family `p` is separating and that the given topology is the
topology of `p`, in the form `WithSeminorms p` of Mathlib. -/
@[book "def:lcvx-locally-convex"]
structure LcvxSpace [TopologicalSpace X] (p : ι → Seminorm 𝕜 X) : Prop where
  /-- The family is separating. -/
  separating : LcvxSeparating p
  /-- The topology is the topology of the family. -/
  topology : WithSeminorms p

variable [TopologicalSpace X] [TopologicalSpace Y] {p : ι → Seminorm 𝕜 X} {q : κ → Seminorm 𝕜 Y}

/-- The sets `{y : p_i(y - x) < r for i in s}` with finite `s` and `r > 0` are a basis of the
neighbourhoods of `x` in a locally convex space. -/
theorem LcvxSpace.mem_nhds (hp : LcvxSpace p) (x : X) (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ s : Finset ι, ∃ r > 0, {y | ∀ i ∈ s, p i (y - x) < r} ⊆ U := by
  rw [hp.topology.mem_nhds_iff]
  refine exists_congr fun s => exists_congr fun r => and_congr_right fun hr => ?_
  have h : (s.sup p).ball x r = {y | ∀ i ∈ s, p i (y - x) < r} := by
    ext y
    change (s.sup p) (y - x) < r ↔ ∀ i ∈ s, p i (y - x) < r
    refine ⟨fun h i hi => ?_, fun h => Seminorm.finset_sup_apply_lt hr h⟩
    exact (Seminorm.le_def.mp (Finset.le_sup (f := p) hi) (y - x)).trans_lt h
  rw [h]

theorem LcvxSpace.t2Space (hp : LcvxSpace p) : T2Space X := by
  have := hp.topology.isTopologicalAddGroup
  have := hp.topology.T1_of_separating hp.separating
  infer_instance

/-- A locally convex space is a topological vector space. -/
theorem LcvxSpace.topVectorSpace (hp : LcvxSpace p) : LcvxTopVectorSpace 𝕜 X := by
  have := hp.topology.isTopologicalAddGroup
  have := hp.topology.continuousSMul
  exact ⟨hp.t2Space, continuous_add, continuous_smul⟩

theorem LcvxSpace.sup_continuous (hp : LcvxSpace p) (s : Finset ι) :
    Continuous (s.sup p : Seminorm 𝕜 X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const (y := (0 : ℝ))
  | insert i s _ h =>
    rw [Finset.sup_insert]
    exact (hp.topology.continuous_seminorm i).max h

/-- **Proposition (continuity by seminorms).** Let `X` and `Y` be locally convex spaces with the
families `p` and `q`, and let `T : X → Y` be linear. The following are equivalent.

1. `T` is continuous.
2. `T` is continuous at `0`.
3. For each seminorm `q_j` there are a constant `C` and finitely many seminorms `p_i` with
`q_j(T x) ≤ C max_i p_i(x)` for each `x`.

In Lean: the maximum over a finite set `s` is the seminorm `s.sup p`. -/
@[book "prop:lcvx-continuity"]
theorem lcvx_continuity (hp : LcvxSpace p) (hq : LcvxSpace q) (T : X →ₗ[𝕜] Y) :
    [Continuous T, ContinuousAt T 0,
      ∀ j, ∃ (C : ℝ) (s : Finset ι), ∀ x, q j (T x) ≤ C * (s.sup p) x].TFAE := by
  have := hp.topology.isTopologicalAddGroup
  have := hq.topology.isTopologicalAddGroup
  tfae_have 1 → 2 := fun h => h.continuousAt
  tfae_have 2 → 1 := fun h => continuous_of_continuousAt_zero T h
  tfae_have 1 → 3 := fun h j => by
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hp.topology ((q j).comp T)
      ((hq.topology.continuous_seminorm j).comp h)
    exact ⟨C, s, fun x => hC x⟩
  tfae_have 3 → 1 := fun h => by
    refine hq.topology.continuous_of_continuous_comp T fun j => ?_
    obtain ⟨C, s, hC⟩ := h j
    refine Seminorm.continuous_of_continuousAt_zero ?_
    have h0 : ((q j).comp T) 0 = 0 := map_zero _
    rw [ContinuousAt, h0]
    have h1 : Tendsto (fun x => C * (s.sup p) x) (𝓝 0) (𝓝 0) := by
      have h2 := ((hp.sup_continuous s).const_mul C).tendsto 0
      rwa [map_zero, mul_zero] at h2
    exact squeeze_zero (fun x => apply_nonneg _ x) hC h1
  tfae_finish

/-- **Theorem (Hahn-Banach theorem in a locally convex space).** Let `X` be a locally convex space
with the family `p`.

1. Let `M` be a subspace of `X`, and let `g` be a linear functional on `M` with
`|g(x)| ≤ C max_i p_i(x)` for `x ∈ M`, with finitely many `p_i`. Then `g` has a continuous linear
extension `f` with the same bound on `X`.
2. Let `A` be a nonempty closed convex subset of `X`, and let `x₀ ∉ A`. Then there is an `f` in the
dual space with `sup_{x ∈ A} Re f(x) < Re f(x₀)`.
3. For each `x ≠ 0` there is an `f` in the dual space with `f(x) ≠ 0`.

In Lean: the scalars `𝕜` are `ℝ` or `ℂ`, and the real structure of `X` is the one from `𝕜`. The
supremum in part 2 is the supremum of a set that is bounded above. -/
@[book "thm:lcvx-hahn-banach"]
theorem lcvx_hahn_banach [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (hp : LcvxSpace p) :
    (∀ (M : Submodule 𝕜 X) (g : M →ₗ[𝕜] 𝕜) (C : ℝ) (s : Finset ι), 0 ≤ C →
      (∀ x : M, ‖g x‖ ≤ C * (s.sup p) x) →
      ∃ f : StrongDual 𝕜 X, (∀ x : M, f x = g x) ∧ ∀ x, ‖f x‖ ≤ C * (s.sup p) x) ∧
    (∀ A : Set X, A.Nonempty → IsClosed A → Convex ℝ A → ∀ x₀, x₀ ∉ A →
      ∃ f : StrongDual 𝕜 X, BddAbove ((fun x => RCLike.re (f x)) '' A) ∧
        sSup ((fun x => RCLike.re (f x)) '' A) < RCLike.re (f x₀)) ∧
    ∀ x : X, x ≠ 0 → ∃ f : StrongDual 𝕜 X, f x ≠ 0 := by
  have := hp.topology.isTopologicalAddGroup
  have := hp.topology.continuousSMul
  have := hp.topology.toPolynormableSpace
  have := hp.topology.toLocallyConvexSpace
  have h2 : ∀ A : Set X, A.Nonempty → IsClosed A → Convex ℝ A → ∀ x₀, x₀ ∉ A →
      ∃ f : StrongDual 𝕜 X, BddAbove ((fun x => RCLike.re (f x)) '' A) ∧
        sSup ((fun x => RCLike.re (f x)) '' A) < RCLike.re (f x₀) := by
    intro A hA h1 h2 x₀ h3
    obtain ⟨f, r, h4, h5⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) h2 h1 h3
    have h6 : ∀ c ∈ (fun x => RCLike.re (f x)) '' A, c ≤ r := by
      rintro _ ⟨a, ha, rfl⟩
      exact (h4 a ha).le
    exact ⟨f, ⟨r, h6⟩, (csSup_le (hA.image _) h6).trans_lt h5⟩
  refine ⟨fun M g C s hC hg => ?_, h2, fun x hx => ?_⟩
  · have h3 : ∀ x, (C.toNNReal • s.sup p : Seminorm 𝕜 X) x = C * (s.sup p) x := fun x => by
      change (C.toNNReal : ℝ) * (s.sup p) x = _
      rw [Real.coe_toNNReal C hC]
    have h4 : Continuous (C.toNNReal • s.sup p : Seminorm 𝕜 X) := by
      rw [show ((C.toNNReal • s.sup p : Seminorm 𝕜 X) : X → ℝ) = fun x => C * (s.sup p) x from
        funext h3]
      exact (hp.sup_continuous s).const_mul C
    obtain ⟨f, h5, h6⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm M g h4
      fun x => (hg x).trans_eq (h3 x).symm
    exact ⟨f, h5, fun x => (h6 x).trans_eq (h3 x)⟩
  · have := hp.t2Space
    obtain ⟨f, -, h3⟩ := h2 {0} (singleton_nonempty 0) isClosed_singleton (convex_singleton 0) x hx
    refine ⟨f, fun h4 => ?_⟩
    rw [image_singleton, csSup_singleton, h4, map_zero, map_zero] at h3
    exact lt_irrefl _ h3

/-- **Corollary (a space with no continuous norm).** No norm on `ℝ^ℕ` is continuous for the product
topology. So no norm gives the product topology.

In Lean: a norm is a seminorm that is `0` only at `0`. -/
@[book "cor:lcvx-no-norm"]
theorem lcvx_no_norm (N : Seminorm ℝ (ℕ → ℝ)) (hN : ∀ x, N x = 0 → x = 0) :
    ¬ Continuous N ∧ ¬ WithSeminorms (fun _ : Unit => N) := by
  have h : ¬ Continuous N := by
    intro h
    have h1 : {x | N x < 1} ∈ 𝓝 (0 : ℕ → ℝ) :=
      (isOpen_lt h continuous_const).mem_nhds (show N 0 < 1 by rw [map_zero]; exact one_pos)
    rw [nhds_pi, Filter.mem_pi] at h1
    obtain ⟨I, hI, t, ht, h2⟩ := h1
    obtain ⟨k, hk⟩ := hI.exists_notMem
    have h3 : ∀ r : ℝ, N (r • Pi.single k (1 : ℝ)) < 1 := by
      intro r
      refine h2 fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Pi.smul_apply, Pi.single_eq_of_ne hik, smul_zero]
      exact mem_of_mem_nhds (ht i)
    have h4 : N (Pi.single k (1 : ℝ)) ≠ 0 := fun h5 => by
      have h6 := congr_fun (hN _ h5) k
      rw [Pi.single_eq_same] at h6
      exact one_ne_zero h6
    have h5 := h3 (N (Pi.single k (1 : ℝ)))⁻¹
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (apply_nonneg N _),
      inv_mul_cancel₀ h4] at h5
    exact lt_irrefl _ h5
  exact ⟨h, fun h1 => h (h1.continuous_seminorm ())⟩

/-! ### Fréchet spaces -/

/-- The distance `d(x, y) = ∑_k 2^{-k} min(1, p_k(x - y))` of a sequence of seminorms, as a function
of `z = x - y`.

In Lean: the sequence is `p 0, p 1, …`, so the factor of `p k` is `2^{-(k+1)}`. -/
noncomputable def lcvxDist (p : ℕ → Seminorm 𝕜 X) (z : X) : ℝ :=
  ∑' k, (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k z)

section Dist

omit [TopologicalSpace X]

variable (p : ℕ → Seminorm 𝕜 X)

private theorem lcvx_half_summable : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)

private theorem lcvx_term_nonneg (z : X) (k : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k z) :=
  mul_nonneg (by positivity) (le_min zero_le_one (apply_nonneg _ _))

private theorem lcvx_term_le (z : X) (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k z) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
  mul_le_of_le_one_right (by positivity) (min_le_left _ _)

private theorem lcvx_term_summable (z : X) :
    Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k z) :=
  lcvx_half_summable.of_nonneg_of_le (lcvx_term_nonneg p z) (lcvx_term_le p z)

theorem lcvxDist_nonneg (z : X) : 0 ≤ lcvxDist p z := tsum_nonneg (lcvx_term_nonneg p z)

theorem lcvxDist_zero : lcvxDist p 0 = 0 := by
  have h : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k 0) = 0 := fun k => by
    rw [map_zero, min_eq_right zero_le_one, mul_zero]
  exact (tsum_congr h).trans tsum_zero

theorem lcvxDist_neg (z : X) : lcvxDist p (-z) = lcvxDist p z :=
  tsum_congr fun k => by rw [map_neg_eq_map]

theorem lcvxDist_add (y z : X) : lcvxDist p (y + z) ≤ lcvxDist p y + lcvxDist p z := by
  rw [lcvxDist, lcvxDist, lcvxDist,
    ← (lcvx_term_summable p y).tsum_add (lcvx_term_summable p z)]
  refine (lcvx_term_summable p _).tsum_le_tsum (fun k => ?_)
    ((lcvx_term_summable p y).add (lcvx_term_summable p z))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := map_add_le_add (p k) y z
  have h2 := apply_nonneg (p k) y
  have h3 := apply_nonneg (p k) z
  rcases le_total 1 (p k y) with h4 | h4
  · rw [min_eq_left h4]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one h3))
  · rcases le_total 1 (p k z) with h5 | h5
    · rw [min_eq_left h5]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one h2))
    · rw [min_eq_right h4, min_eq_right h5]
      exact (min_le_right _ _).trans h1

private theorem lcvx_term_le_dist (z : X) (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k z) ≤ lcvxDist p z :=
  (lcvx_term_summable p z).le_tsum k fun j _ => lcvx_term_nonneg p z j

theorem lcvxDist_eq_zero (hp : LcvxSeparating p) {z : X} (h : lcvxDist p z = 0) : z = 0 := by
  by_contra hz
  obtain ⟨k, hk⟩ := hp z hz
  have h1 : 0 < p k z := (apply_nonneg _ _).lt_of_ne' hk
  have h2 : 0 < (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k z) :=
    mul_pos (by positivity) (lt_min one_pos h1)
  exact (h2.trans_le (lcvx_term_le_dist p z k)).ne' h

/-- The distance tends to `0` if and only if each seminorm tends to `0`. -/
theorem lcvxDist_tendsto {α : Type*} {l : Filter α} (z : α → X) :
    Tendsto (fun a => lcvxDist p (z a)) l (𝓝 0) ↔
      ∀ k, Tendsto (fun a => p k (z a)) l (𝓝 0) := by
  constructor
  · intro h k
    have h1 : Tendsto (fun a => min 1 (p k (z a))) l (𝓝 0) := by
      have h2 := h.const_mul ((2 : ℝ) ^ (k + 1))
      rw [mul_zero] at h2
      refine squeeze_zero (fun a => le_min zero_le_one (apply_nonneg _ _)) (fun a => ?_) h2
      have h3 := mul_le_mul_of_nonneg_left (lcvx_term_le_dist p (z a) k)
        (show (0 : ℝ) ≤ 2 ^ (k + 1) by positivity)
      rwa [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow,
        one_mul] at h3
    refine h1.congr' ?_
    filter_upwards [h1.eventually_lt_const one_pos] with a ha
    exact min_eq_right (not_lt.mp fun h2 => (min_eq_left h2.le ▸ ha).false)
  · intro h
    have h1 : Tendsto (fun a => ∑' k, (1 / 2 : ℝ) ^ (k + 1) * min 1 (p k (z a))) l
        (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence lcvx_half_summable (fun k => ?_)
        (Eventually.of_forall fun a k => ?_)
      · have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).min (h k)).const_mul
          ((1 / 2 : ℝ) ^ (k + 1))
        rwa [min_eq_right zero_le_one, mul_zero] at h2
      · rw [Real.norm_of_nonneg (lcvx_term_nonneg p _ k)]
        exact lcvx_term_le p _ k
    rwa [tsum_zero] at h1

end Dist

/-- In a locally convex space with a sequence of seminorms, the filter of the neighbourhoods of `x`
is the one of the distance. -/
theorem lcvx_nhds_eq {p : ℕ → Seminorm 𝕜 X} (hp : LcvxSpace p) (x : X) :
    𝓝 x = comap (fun y => lcvxDist p (y - x)) (𝓝 0) := by
  have := hp.topology.isTopologicalAddGroup
  refine le_antisymm (map_le_iff_le_comap.mp ?_) ?_
  · refine (lcvxDist_tendsto p fun y => y - x).mpr fun k => ?_
    have h := ((hp.topology.continuous_seminorm k).comp (continuous_id.sub continuous_const)
      (g := p k) (f := fun y => y - x)).tendsto x
    change Tendsto (fun y => p k (y - x)) (𝓝 x) (𝓝 (p k (x - x))) at h
    rwa [sub_self, map_zero] at h
  · have h1 := (lcvxDist_tendsto p (l := comap (fun y => lcvxDist p (y - x)) (𝓝 0))
      fun y => y - x).mp tendsto_comap
    have h2 : Tendsto (fun y : X => y) (comap (fun y => lcvxDist p (y - x)) (𝓝 0)) (𝓝 x) :=
      (hp.topology.tendsto_nhds (fun y => y) x).mpr fun k ε hε => (h1 k).eventually_lt_const hε
    exact tendsto_id'.mp h2

/-- **Theorem (a countable family gives a metric).** Let `X` be a locally convex space whose family
is a sequence `p_1, p_2, …` of seminorms, and let `d(x, y) = ∑_k 2^{-k} min(1, p_k(x - y))`.

1. `d` is a metric on `X` with `d(x + z, y + z) = d(x, y)`.
2. The metric `d` gives the topology of the family.
3. A sequence `(x_j)` is a Cauchy sequence for `d` exactly when `p_k(x_i - x_j) → 0` as
`i, j → ∞`, for each `k`.

In Lean: `d(x, y)` is `lcvxDist p (x - y)`. Part 2 says that a set is a neighbourhood of `x` if and
only if it contains a ball `{y : d(y, x) < ε}` with `ε > 0`. -/
@[book "thm:lcvx-frechet-metric"]
theorem lcvx_frechet_metric {p : ℕ → Seminorm 𝕜 X} (hp : LcvxSpace p) :
    ((∀ x y, 0 ≤ lcvxDist p (x - y)) ∧ (∀ x y, lcvxDist p (x - y) = 0 ↔ x = y) ∧
      (∀ x y, lcvxDist p (x - y) = lcvxDist p (y - x)) ∧
      (∀ x y z, lcvxDist p (x - z) ≤ lcvxDist p (x - y) + lcvxDist p (y - z)) ∧
      ∀ x y z, lcvxDist p (x + z - (y + z)) = lcvxDist p (x - y)) ∧
    (∀ (x : X) (U : Set X), U ∈ 𝓝 x ↔ ∃ ε > 0, {y | lcvxDist p (y - x) < ε} ⊆ U) ∧
    ∀ x : ℕ → X, (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, lcvxDist p (x i - x j) < ε) ↔
      ∀ k, Tendsto (fun n : ℕ × ℕ => p k (x n.1 - x n.2)) atTop (𝓝 0) := by
  refine ⟨⟨fun x y => lcvxDist_nonneg p _, fun x y => ⟨fun h => ?_, ?_⟩, fun x y => ?_,
    fun x y z => ?_, fun x y z => ?_⟩, fun x U => ?_, fun x => ?_⟩
  · exact sub_eq_zero.mp (lcvxDist_eq_zero p hp.separating h)
  · rintro rfl
    rw [sub_self, lcvxDist_zero]
  · rw [← lcvxDist_neg, neg_sub]
  · rw [← sub_add_sub_cancel x y z]
    exact lcvxDist_add p _ _
  · rw [add_sub_add_right_eq_sub]
  · rw [lcvx_nhds_eq hp x, mem_comap]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.mp ht
      refine ⟨ε, hε, fun y hy => h (h1 ?_)⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (lcvxDist_nonneg p _)]
      exact hy
    · rintro ⟨ε, hε, h⟩
      exact ⟨Iio ε, Iio_mem_nhds hε, h⟩
  · rw [← lcvxDist_tendsto p fun n : ℕ × ℕ => x n.1 - x n.2, Metric.tendsto_atTop]
    refine forall_congr' fun ε => imp_congr_right fun hε => ?_
    have h : ∀ n : ℕ × ℕ, dist (lcvxDist p (x n.1 - x n.2)) 0 = lcvxDist p (x n.1 - x n.2) :=
      fun n => by rw [dist_zero_right, Real.norm_of_nonneg (lcvxDist_nonneg p _)]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨(N, N), fun n hn => (h n).trans_lt (hN n.1 hn.1 n.2 hn.2)⟩
    · rintro ⟨N, hN⟩
      refine ⟨max N.1 N.2, fun i hi j hj => ?_⟩
      exact (h (i, j)).symm.trans_lt
        (hN (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩)

/-- A **Fréchet space** is a locally convex space whose topology comes from a sequence of seminorms,
and which is complete: each sequence `(x_j)` with `p_k(x_i - x_j) → 0` as `i, j → ∞` for each `k`
converges in `X`. -/
@[book "def:lcvx-frechet"]
structure LcvxFrechet (p : ℕ → Seminorm 𝕜 X) : Prop extends LcvxSpace p where
  /-- Each Cauchy sequence converges. -/
  complete : ∀ x : ℕ → X, (∀ k, Tendsto (fun n : ℕ × ℕ => p k (x n.1 - x n.2)) atTop (𝓝 0)) →
    ∃ y, Tendsto x atTop (𝓝 y)

/-- A Fréchet space is a Baire space. -/
theorem LcvxFrechet.baireSpace {p : ℕ → Seminorm 𝕜 X} (hp : LcvxFrechet p) : BaireSpace X := by
  have := hp.topology.isTopologicalAddGroup
  have := hp.topology.firstCountableTopology
  let := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : (𝓤 X).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  have : CompleteSpace X := by
    refine UniformSpace.complete_of_cauchySeq_tendsto fun x hx => hp.complete x fun k => ?_
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at hx
    have h := ((hp.topology.continuous_seminorm k).tendsto 0).comp hx
    rw [map_zero] at h
    refine h.congr fun n => ?_
    change p k (x n.2 - x n.1) = _
    rw [map_sub_rev]
  let := UniformSpace.pseudoMetricSpace X
  infer_instance

section OpenMapping

variable {p : ℕ → Seminorm 𝕜 X} {q : ℕ → Seminorm 𝕜 Y}

private theorem lcvx_ball_mem (hp : LcvxSpace p) {ε : ℝ} (hε : 0 < ε) :
    {x | lcvxDist p x < ε} ∈ 𝓝 (0 : X) := by
  rw [lcvx_nhds_eq hp 0]
  refine ⟨Iio ε, Iio_mem_nhds hε, fun x hx => ?_⟩
  change lcvxDist p (x - 0) < ε at hx
  rwa [sub_zero] at hx

/-- The first step of the open mapping theorem: the closure of the image of a ball is a
neighbourhood of `0`. -/
private theorem lcvx_open_closure (hp : LcvxFrechet p) (hq : LcvxFrechet q) (T : X →L[𝕜] Y)
    (hT : Function.Surjective T) {ε : ℝ} (hε : 0 < ε) :
    closure (T '' {x | lcvxDist p x < ε}) ∈ 𝓝 (0 : Y) := by
  have := hp.topology.isTopologicalAddGroup
  have := hq.topology.isTopologicalAddGroup
  have := hp.topology.continuousSMul
  have := hq.topology.continuousSMul
  have := hq.baireSpace
  set B := {x : X | lcvxDist p x < ε / 2}
  have hB : B ∈ 𝓝 (0 : X) := lcvx_ball_mem hp.toLcvxSpace (half_pos hε)
  have h0 : ∀ n : ℕ, ((n : 𝕜) + 1) ≠ 0 := fun n => Nat.cast_add_one_ne_zero n
  have h1 : ⋃ n : ℕ, ((n : 𝕜) + 1) • closure (T '' B) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hT y
    have h2 : Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹ • x) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
        have h4 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜)
        simpa only [one_div] using h4
      have h5 := h3.smul_const x
      rwa [zero_smul] at h5
    obtain ⟨n, hn⟩ := (h2.eventually hB).exists
    refine mem_iUnion.mpr ⟨n, ((n : 𝕜) + 1)⁻¹ • T x, subset_closure ⟨_, hn, map_smul _ _ _⟩, ?_⟩
    exact smul_inv_smul₀ (h0 n) _
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n : ℕ => isClosed_closure.smul_of_ne_zero (h0 n)) h1
  rw [interior_smul₀ (h0 n)] at hn
  obtain ⟨_, y, hy, -⟩ := hn
  have h2 : (fun z => z + y) ⁻¹' closure (T '' B) ∈ 𝓝 (0 : Y) := by
    refine (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds ?_
    change closure (T '' B) ∈ 𝓝 (0 + y)
    rw [zero_add]
    exact mem_interior_iff_mem_nhds.mp hy
  filter_upwards [h2] with z hz
  have h3 : z = z + y - y := (add_sub_cancel_right z y).symm
  rw [h3]
  refine map_mem_closure₂ continuous_sub hz (interior_subset hy) ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨a - b, ?_, map_sub T a b⟩
  change lcvxDist p a < ε / 2 at ha
  change lcvxDist p b < ε / 2 at hb
  change lcvxDist p (a - b) < ε
  have h4 := lcvxDist_add p a (-b)
  rw [lcvxDist_neg, ← sub_eq_add_neg] at h4
  linarith

/-- The second step of the open mapping theorem: the image of a ball is a neighbourhood of `0`. -/
private theorem lcvx_open_zero (hp : LcvxFrechet p) (hq : LcvxFrechet q) (T : X →L[𝕜] Y)
    (hT : Function.Surjective T) {U : Set X} (hU : U ∈ 𝓝 (0 : X)) : T '' U ∈ 𝓝 (0 : Y) := by
  have := hp.topology.isTopologicalAddGroup
  have := hq.topology.isTopologicalAddGroup
  have := hq.t2Space
  have hU' := hU
  rw [lcvx_nhds_eq hp.toLcvxSpace 0, mem_comap] at hU
  obtain ⟨t, ht, hU⟩ := hU
  obtain ⟨ε, hε, ht⟩ := Metric.mem_nhds_iff.mp ht
  have hU1 : ∀ x, lcvxDist p x < ε → x ∈ U := fun x hx => hU (ht (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (lcvxDist_nonneg p _), sub_zero]
    exact hx))
  set r : ℕ → ℝ := fun k => ε / 2 * (1 / 2) ^ (k + 1) with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrs : ∀ k, r k + r (k + 1) + r (k + 1) = r k + r k := fun k => by
    rw [hr]
    ring
  set W : ℕ → Set Y := fun k => closure (T '' {x | lcvxDist p x < r k})
  have hW : ∀ k, W k ∈ 𝓝 (0 : Y) := fun k => lcvx_open_closure hp hq T hT (hr0 k)
  have step : ∀ k y, y ∈ W k → ∃ x, lcvxDist p x < r k ∧ y - T x ∈ W (k + 1) := by
    intro k y hy
    have h1 : {z | y - z ∈ W (k + 1)} ∈ 𝓝 y := by
      refine (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds ?_
      change W (k + 1) ∈ 𝓝 (y - y)
      rw [sub_self]
      exact hW (k + 1)
    obtain ⟨_, h2, x, hx, rfl⟩ := mem_closure_iff_nhds.mp hy _ h1
    exact ⟨x, hx, h2⟩
  choose! f hf1 hf2 using step
  refine Filter.mem_of_superset (hW 0) fun y hy => ?_
  let z : ℕ → Y := fun k => Nat.rec y (fun k z => z - T (f k z)) k
  have hz0 : z 0 = y := rfl
  have hz1 : ∀ k, z (k + 1) = z k - T (f k (z k)) := fun k => rfl
  have hz : ∀ k, z k ∈ W k := by
    intro k
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [hz1]
      exact hf2 k _ ih
  let s : ℕ → X := fun k => ∑ j ∈ Finset.range k, f j (z j)
  have hs1 : ∀ k, s (k + 1) = s k + f k (z k) := fun k => Finset.sum_range_succ _ _
  have hTs : ∀ k, T (s k) = y - z k := by
    intro k
    induction k with
    | zero =>
      change T (∑ j ∈ Finset.range 0, f j (z j)) = y - z 0
      rw [Finset.sum_range_zero, map_zero, hz0, sub_self]
    | succ k ih =>
      rw [hs1, map_add, ih, hz1]
      abel
  have hd : ∀ i m, lcvxDist p (s (i + m) - s i) ≤ 2 * r i - 2 * r (i + m) := by
    intro i m
    induction m with
    | zero => rw [add_zero, sub_self, sub_self, lcvxDist_zero]
    | succ m ih =>
      have h1 : s (i + (m + 1)) - s i = (s (i + m) - s i) + f (i + m) (z (i + m)) := by
        rw [← add_assoc, hs1]
        abel
      have h2 := lcvxDist_add p (s (i + m) - s i) (f (i + m) (z (i + m)))
      have h3 := hf1 (i + m) _ (hz (i + m))
      have h4 := hrs (i + m)
      rw [h1, ← add_assoc i m 1]
      linarith
  have hr1 : Tendsto r atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul (ε / 2)
    rwa [mul_zero] at h1
  have hd1 : ∀ i j, i ≤ j → lcvxDist p (s j - s i) ≤ 2 * r i := fun i j hij => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h1 := hd i m
    have h2 := hr0 (i + m)
    linarith
  obtain ⟨x, hx⟩ := hp.complete s (by
    rw [← lcvxDist_tendsto p fun n : ℕ × ℕ => s n.1 - s n.2]
    have h1 : Tendsto (fun n : ℕ × ℕ => 2 * r n.1 + 2 * r n.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have h2 : Tendsto (fun n : ℕ × ℕ => 2 * r n.1 + 2 * r n.2) (atTop ×ˢ atTop)
          (𝓝 (2 * 0 + 2 * 0)) :=
        ((hr1.comp tendsto_fst).const_mul 2).add ((hr1.comp tendsto_snd).const_mul 2)
      rwa [mul_zero, add_zero] at h2
    refine squeeze_zero (fun n => lcvxDist_nonneg p _) (fun n => ?_) h1
    have h3 := hr0 n.1
    have h4 := hr0 n.2
    rcases le_total n.1 n.2 with h | h
    · have h5 := hd1 _ _ h
      rw [← lcvxDist_neg, neg_sub] at h5
      linarith
    · have h5 := hd1 _ _ h
      linarith)
  have hDx : lcvxDist p x < ε := by
    have h1 : Tendsto (fun k => lcvxDist p (s k - x)) atTop (𝓝 0) := by
      have h2 := hx
      rw [lcvx_nhds_eq hp.toLcvxSpace x, tendsto_comap_iff] at h2
      exact h2
    obtain ⟨k, hk⟩ := (h1.eventually_lt_const (half_pos hε)).exists
    have h2 : lcvxDist p (s k) ≤ ε / 2 := by
      have h3 := hd1 0 k (Nat.zero_le k)
      have h4 : s 0 = 0 := Finset.sum_range_zero _
      rw [h4, sub_zero] at h3
      refine h3.trans_eq ?_
      rw [hr]
      ring
    have h3 := lcvxDist_add p (-(s k - x)) (s k)
    rw [lcvxDist_neg, neg_sub, sub_add_cancel] at h3
    linarith
  have hzt : Tendsto z atTop (𝓝 0) := by
    intro V hV
    obtain ⟨V', hV', hVc, hVV⟩ := exists_mem_nhds_isClosed_subset hV
    have h1 : T ⁻¹' V' ∈ 𝓝 (0 : X) :=
      T.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hV')
    rw [lcvx_nhds_eq hp.toLcvxSpace 0, mem_comap] at h1
    obtain ⟨t', ht', h1⟩ := h1
    obtain ⟨δ, hδ, ht'⟩ := Metric.mem_nhds_iff.mp ht'
    change ∀ᶠ k in atTop, z k ∈ V
    filter_upwards [hr1.eventually_lt_const hδ] with k hk
    refine hVV (closure_minimal ?_ hVc (hz k))
    rintro _ ⟨a, ha, rfl⟩
    refine h1 (ht' ?_)
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (lcvxDist_nonneg p _), sub_zero]
    exact lt_trans ha hk
  refine ⟨x, hU1 x hDx, ?_⟩
  have h1 : Tendsto (fun k => T (s k)) atTop (𝓝 (y - 0)) :=
    (tendsto_const_nhds.sub hzt).congr fun k => (hTs k).symm
  rw [sub_zero] at h1
  exact tendsto_nhds_unique ((T.continuous.tendsto x).comp hx) h1

/-- **Theorem (open mapping in Fréchet spaces).** Let `X` and `Y` be Fréchet spaces. A continuous
linear map `T` of `X` onto `Y` maps open sets to open sets. So a continuous linear bijection has a
continuous inverse. This is part 1 of the theorem. -/
@[book "thm:lcvx-frechet-baire"]
theorem lcvx_frechet_open (hp : LcvxFrechet p) (hq : LcvxFrechet q) (T : X →L[𝕜] Y)
    (hT : Function.Surjective T) :
    IsOpenMap T ∧ (Function.Injective T → ∃ S : Y →L[𝕜] X, (∀ x, S (T x) = x) ∧
      ∀ y, T (S y) = y) := by
  have := hp.topology.isTopologicalAddGroup
  have := hq.topology.isTopologicalAddGroup
  have h1 : IsOpenMap T := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    intro V hV
    have h2 : (fun z => x + z) ⁻¹' (T ⁻¹' V) ∈ 𝓝 (0 : X) := by
      refine (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds ?_
      change T ⁻¹' V ∈ 𝓝 (x + 0)
      rw [add_zero]
      exact hV
    have h3 := lcvx_open_zero hp hq T hT h2
    have h4 : (fun y => y - T x) ⁻¹' (T '' ((fun z => x + z) ⁻¹' (T ⁻¹' V))) ∈ 𝓝 (T x) := by
      refine (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds ?_
      change _ ∈ 𝓝 (T x - T x)
      rw [sub_self]
      exact h3
    refine Filter.mem_of_superset h4 ?_
    rintro y ⟨z, hz, h5⟩
    have h6 : T (x + z) = y := by
      rw [map_add, h5]
      exact add_sub_cancel _ _
    rw [← h6]
    exact hz
  refine ⟨h1, fun hi => ?_⟩
  let e := LinearEquiv.ofBijective (T : X →ₗ[𝕜] Y) ⟨hi, hT⟩
  have h2 : ∀ x, e.symm (T x) = x := fun x => e.symm_apply_apply x
  have h3 : ∀ y, T (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨⟨e.symm, continuous_def.mpr fun V hV => ?_⟩, h2, h3⟩
  have h4 : (e.symm : Y → X) ⁻¹' V = T '' V := by
    ext y
    refine ⟨fun h => ⟨_, h, h3 y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    change e.symm (T x) ∈ V
    rwa [h2]
  change IsOpen ((e.symm : Y → X) ⁻¹' V)
  rw [h4]
  exact h1 V hV

/-- **Theorem (Banach-Steinhaus in Fréchet spaces).** Let `X` and `Y` be Fréchet spaces, and let
`T_j : X → Y` be continuous linear maps such that `T_j x` converges for each `x ∈ X`. Then
`T x = lim_j T_j x` is a continuous linear map. For each `l` there are a `C` and a `k` with
`q_l(T_j x) ≤ C max_{i ≤ k} p_i(x)` for all `j` and `x`. This is part 2 of the theorem. -/
@[book "thm:lcvx-frechet-baire"]
theorem lcvx_frechet_steinhaus (hp : LcvxFrechet p) (hq : LcvxFrechet q) (T : ℕ → X →L[𝕜] Y)
    (hT : ∀ x, ∃ y, Tendsto (fun j => T j x) atTop (𝓝 y)) :
    (∃ S : X →L[𝕜] Y, ∀ x, Tendsto (fun j => T j x) atTop (𝓝 (S x))) ∧
    ∀ l, ∃ (C : ℝ) (k : ℕ), ∀ j x, q l (T j x) ≤ C * ((Finset.range (k + 1)).sup p) x := by
  have := hp.topology.isTopologicalAddGroup
  have := hq.topology.isTopologicalAddGroup
  have := hp.topology.continuousSMul
  have := hq.topology.continuousSMul
  have := hq.t2Space
  have := hp.baireSpace
  choose F hF using hT
  have h1 : ∀ l, ∃ (C : ℝ) (s : Finset ℕ), ∀ j x, q l (T j x) ≤ C * (s.sup p) x := by
    intro l
    let P : ℕ → Seminorm 𝕜 X := fun j => (q l).comp (T j : X →ₗ[𝕜] Y)
    have hb : ∀ x, BddAbove (range fun j => P j x) := fun x =>
      (((hq.topology.continuous_seminorm l).tendsto _).comp (hF x)).bddAbove_range
    have hB : BddAbove (range P) := Seminorm.bddAbove_range_iff.mpr hb
    have hc : Continuous (⨆ j, P j) := Seminorm.continuous_iSup P
      (fun j => (hq.topology.continuous_seminorm l).comp (T j).continuous) hB
    rw [← Seminorm.coe_iSup_eq hB] at hc
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hp.topology _ hc
    exact ⟨C, s, fun j x => (le_ciSup hB j x).trans (hC x)⟩
  refine ⟨?_, fun l => ?_⟩
  · let S : X →ₗ[𝕜] Y := linearMapOfTendsto F (fun j => (T j : X →ₗ[𝕜] Y))
      (tendsto_pi_nhds.mpr hF)
    have h2 : Continuous S := by
      refine ((lcvx_continuity hp.toLcvxSpace hq.toLcvxSpace S).out 1 3).mpr fun l => ?_
      obtain ⟨C, s, hC⟩ := h1 l
      exact ⟨C, s, fun x => le_of_tendsto
        (((hq.topology.continuous_seminorm l).tendsto _).comp (hF x))
        (Eventually.of_forall fun j => hC j x)⟩
    exact ⟨⟨S, h2⟩, hF⟩
  · obtain ⟨C, s, hC⟩ := h1 l
    refine ⟨|C|, s.sup id, fun j x => (hC j x).trans ?_⟩
    have h2 : s.sup p ≤ (Finset.range (s.sup id + 1)).sup p :=
      Finset.sup_mono fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    calc C * (s.sup p) x ≤ |C| * (s.sup p) x :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2 x) (abs_nonneg C)

end OpenMapping

end Seminorms

section TestFunctions

/-! ### The bump function -/

/-- The function `h(t) = e^{-1/t}` for `t > 0` and `h(t) = 0` for `t ≤ 0`. -/
noncomputable def lcvxH : ℝ → ℝ := expNegInvGlue

/-- The polynomials `P_k` with `h^{(k)}(t) = P_k(1/t) e^{-1/t}`: `P_0 = 1` and
`P_{k+1}(s) = s² (P_k(s) - P_k'(s))`. -/
noncomputable def lcvxP : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => Polynomial.X ^ 2 * (lcvxP k - Polynomial.derivative (lcvxP k))

theorem lcvxP_natDegree (k : ℕ) : (lcvxP k).natDegree = 2 * k ∧ lcvxP k ≠ 0 := by
  induction k with
  | zero => exact ⟨Polynomial.natDegree_one, one_ne_zero⟩
  | succ k ih =>
    have h1 : (lcvxP k - Polynomial.derivative (lcvxP k)).natDegree = 2 * k ∧
        lcvxP k - Polynomial.derivative (lcvxP k) ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h2 : lcvxP 0 - Polynomial.derivative (lcvxP 0) = 1 := by
          change (1 : Polynomial ℝ) - Polynomial.derivative 1 = 1
          rw [Polynomial.derivative_one, sub_zero]
        rw [h2]
        exact ⟨Polynomial.natDegree_one, one_ne_zero⟩
      · have h2 : (lcvxP k).natDegree ≠ 0 := by
          rw [ih.1]
          positivity
        have h3 := Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          (Polynomial.natDegree_derivative_lt h2)
        refine ⟨h3.trans ih.1, fun h4 => h2 ?_⟩
        rw [← h3, h4, Polynomial.natDegree_zero]
    have h2 : (Polynomial.X ^ 2 : Polynomial ℝ) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    refine ⟨?_, mul_ne_zero h2 h1.2⟩
    change (Polynomial.X ^ 2 * (lcvxP k - Polynomial.derivative (lcvxP k))).natDegree = _
    rw [Polynomial.natDegree_mul h2 h1.2, Polynomial.natDegree_X_pow, h1.1]
    ring

theorem lcvx_iteratedDeriv_h (k : ℕ) :
    iteratedDeriv k lcvxH = fun t => (lcvxP k).eval t⁻¹ * lcvxH t := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    funext t
    change lcvxH t = (1 : Polynomial ℝ).eval t⁻¹ * lcvxH t
    rw [Polynomial.eval_one, one_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (lcvxP k) t).deriv

/-- The function `ψ(x) = h(1 - |x|²)` on `ℝ^n`. -/
noncomputable def lcvxBump (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := lcvxH (1 - ‖x‖ ^ 2)

/-- **Proposition (the bump function).** Let `h(t) = e^{-1/t}` for `t > 0` and `h(t) = 0` for
`t ≤ 0`.

1. The function `h` has derivatives of all orders on `ℝ`. For `t > 0` the derivative of order `k` is
`P_k(1/t) e^{-1/t}` with a polynomial `P_k` of degree `2k`, and it is `0` for `t ≤ 0`.
2. The function `ψ(x) = h(1 - |x|²)` on `ℝ^n` has derivatives of all orders. It is positive for
`|x| < 1`, it is `0` for `|x| ≥ 1`, and `ψ(0) = 1/e`.

In Lean: `h` is `lcvxH`, which is `expNegInvGlue` of Mathlib. -/
@[book "prop:lcvx-bump"]
theorem lcvx_bump (n : ℕ) :
    ((∀ t > 0, lcvxH t = Real.exp (-(1 / t))) ∧ (∀ t ≤ 0, lcvxH t = 0) ∧ ContDiff ℝ ∞ lcvxH ∧
      ∃ P : ℕ → Polynomial ℝ, ∀ k, (P k).natDegree = 2 * k ∧
        (∀ t > 0, iteratedDeriv k lcvxH t = (P k).eval (1 / t) * Real.exp (-(1 / t))) ∧
        ∀ t ≤ 0, iteratedDeriv k lcvxH t = 0) ∧
    (ContDiff ℝ ∞ (lcvxBump n) ∧ (∀ x, ‖x‖ < 1 → 0 < lcvxBump n x) ∧
      (∀ x, 1 ≤ ‖x‖ → lcvxBump n x = 0) ∧ lcvxBump n 0 = 1 / Real.exp 1) := by
  have h0 : ∀ t > 0, lcvxH t = Real.exp (-(1 / t)) := fun t ht => by
    rw [one_div]
    exact ite_eq_right (not_le.mpr ht)
  have h1 : ∀ t ≤ 0, lcvxH t = 0 := fun t ht => expNegInvGlue.zero_of_nonpos ht
  have h2 : ContDiff ℝ ∞ lcvxH := expNegInvGlue.contDiff
  refine ⟨⟨h0, h1, h2, lcvxP, fun k => ⟨(lcvxP_natDegree k).1, fun t ht => ?_, fun t ht => ?_⟩⟩,
    h2.comp (contDiff_const.sub (contDiff_norm_sq ℝ)), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [lcvx_iteratedDeriv_h]
    change (lcvxP k).eval t⁻¹ * lcvxH t = _
    rw [h0 t ht, one_div]
  · rw [lcvx_iteratedDeriv_h]
    change (lcvxP k).eval t⁻¹ * lcvxH t = 0
    rw [h1 t ht, mul_zero]
  · refine expNegInvGlue.pos_of_pos (sub_pos.mpr ?_)
    exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  · exact h1 _ (sub_nonpos.mpr (one_le_pow₀ hx))
  · rw [lcvxBump, norm_zero, zero_pow two_ne_zero, sub_zero, h0 1 one_pos, div_one, Real.exp_neg,
      one_div]

/-! ### Test functions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : TopologicalSpace.Opens E}

/-- The derivative `∂_{v_1} ∂_{v_2} ⋯ ∂_{v_k} f` along a list of vectors `v_1, …, v_k`. For a
multi-index `α` the derivative `∂^α` is the case of a list that has the basis vector `e_j`
exactly `α_j` times. -/
noncomputable def lcvxDir : List E → (E → F) → E → F
  | [], f => f
  | v :: l, f => fun x => fderiv ℝ (lcvxDir l f) x v

theorem lcvxDir_contDiff (l : List E) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lcvxDir l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem lcvxDir_tsupport (l : List E) (f : E → F) : tsupport (lcvxDir l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Subset.rfl
  | cons v l ih => exact (tsupport_fderiv_apply_subset ℝ v).trans ih

theorem lcvxDir_compact (l : List E) {f : E → F} (hf : HasCompactSupport f) :
    HasCompactSupport (lcvxDir l f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (lcvxDir_tsupport l f)

theorem lcvxDir_add (l : List E) {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lcvxDir l (f + g) = lcvxDir l f + lcvxDir l g := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    change fderiv ℝ (lcvxDir l (f + g)) x v =
      fderiv ℝ (lcvxDir l f) x v + fderiv ℝ (lcvxDir l g) x v
    rw [ih, fderiv_add ((lcvxDir_contDiff l hf).differentiable (by simp) x)
      ((lcvxDir_contDiff l hg).differentiable (by simp) x)]
    rfl

theorem lcvxDir_smul (l : List E) (c : ℂ) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    lcvxDir l (c • f) = c • lcvxDir l f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    change fderiv ℝ (lcvxDir l (c • f)) x v = c • fderiv ℝ (lcvxDir l f) x v
    rw [ih, fderiv_const_smul ((lcvxDir_contDiff l hf).differentiable (by simp) x)]
    rfl

/-- A **smooth function with compact support** on the open set `Ω` is a function with derivatives of
all orders whose support is a compact subset of `Ω`.

In Lean: the function is defined on the whole space `E` and is `0` outside its support. The space
`ℝ^n` is any normed space `E`. The type of these functions with values in `ℂ` is `𝓓(Ω, ℂ)` of
Mathlib, by `lcvx_isTest_iff`. -/
@[book "def:lcvx-test-function"]
structure LcvxIsTest (Ω : TopologicalSpace.Opens E) (f : E → ℂ) : Prop where
  /-- The function has derivatives of all orders. -/
  smooth : ContDiff ℝ ∞ f
  /-- The support is compact. -/
  compact : HasCompactSupport f
  /-- The support is in the open set. -/
  subset : tsupport f ⊆ Ω

theorem lcvx_isTest_iff (f : E → ℂ) : LcvxIsTest Ω f ↔ ∃ φ : 𝓓(Ω, ℂ), ⇑φ = f :=
  ⟨fun h => ⟨⟨f, h.smooth, h.compact, h.subset⟩, rfl⟩, by
    rintro ⟨φ, rfl⟩
    exact ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩⟩

/-- The norms `p_m(φ) = max_{|α| ≤ m} sup_x |∂^α φ(x)|`.

In Lean: the derivatives of order `i` are taken together as the multilinear map
`iteratedFDeriv ℝ i φ x`, with its norm. This changes `p_m` only by constant factors. -/
@[book "def:lcvx-test-function"]
noncomputable def lcvxNorm (m : ℕ) (φ : 𝓓(Ω, ℂ)) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
    fun i => ⨆ x, ‖iteratedFDeriv ℝ i φ x‖

/-- The convergence `φ_j → φ` in the **space of test functions** `𝒟(Ω)`: there is one compact set
`K ⊆ Ω` that has all supports, and each derivative of `φ_j` tends uniformly to the one of `φ`. -/
@[book "def:lcvx-test-function"]
def LcvxTestTendsto (φ : ℕ → 𝓓(Ω, ℂ)) (φ₀ : 𝓓(Ω, ℂ)) : Prop :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ (∀ j, tsupport (φ j) ⊆ K) ∧
    ∀ l : List E, TendstoUniformly (fun j => lcvxDir l (φ j)) (lcvxDir l φ₀) atTop

theorem lcvx_bdd (φ : 𝓓(Ω, ℂ)) (i : ℕ) : BddAbove (range fun x => ‖iteratedFDeriv ℝ i φ x‖) := by
  have h1 : Continuous (iteratedFDeriv ℝ i φ) :=
    φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (φ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous h1
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

theorem lcvx_le_norm (φ : 𝓓(Ω, ℂ)) {i m : ℕ} (hi : i ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ i φ x‖ ≤ lcvxNorm m φ :=
  (le_ciSup (lcvx_bdd φ i) x).trans (Finset.le_sup' (fun i => ⨆ x, ‖iteratedFDeriv ℝ i φ x‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem lcvx_norm_le (φ : 𝓓(Ω, ℂ)) {m : ℕ} {C : ℝ}
    (h : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ C) : lcvxNorm m φ ≤ C :=
  Finset.sup'_le _ _ fun i hi => ciSup_le (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem lcvx_norm_nonneg (m : ℕ) (φ : 𝓓(Ω, ℂ)) : 0 ≤ lcvxNorm m φ :=
  (norm_nonneg _).trans (lcvx_le_norm φ (Nat.zero_le m) 0)

theorem lcvx_norm_mono {m k : ℕ} (h : m ≤ k) (φ : 𝓓(Ω, ℂ)) : lcvxNorm m φ ≤ lcvxNorm k φ :=
  lcvx_norm_le φ fun _ hi x => lcvx_le_norm φ (hi.trans h) x

theorem lcvx_apply_le (m : ℕ) (φ : 𝓓(Ω, ℂ)) (x : E) : ‖φ x‖ ≤ lcvxNorm m φ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := φ)]
  exact lcvx_le_norm φ (Nat.zero_le m) x

/-- The derivative along a list of vectors as a map of the test functions. -/
noncomputable def lcvxTestDir (l : List E) : 𝓓(Ω, ℂ) →ₗ[ℂ] 𝓓(Ω, ℂ) where
  toFun φ := ⟨lcvxDir l φ, lcvxDir_contDiff l φ.contDiff, lcvxDir_compact l φ.hasCompactSupport,
    (lcvxDir_tsupport l φ).trans φ.tsupport_subset⟩
  map_add' φ ψ := by
    ext x
    exact congr_fun (lcvxDir_add l φ.contDiff ψ.contDiff) x
  map_smul' c φ := by
    ext x
    exact congr_fun (lcvxDir_smul l c φ.contDiff) x

theorem lcvxTestDir_coe (l : List E) (φ : 𝓓(Ω, ℂ)) : ⇑(lcvxTestDir l φ) = lcvxDir l φ := rfl

/-- One derivative is bounded by the norms with one order more. -/
theorem lcvx_norm_dir_cons (v : E) (l : List E) (m : ℕ) (φ : 𝓓(Ω, ℂ)) :
    lcvxNorm m (lcvxTestDir (v :: l) φ) ≤ ‖v‖ * lcvxNorm (m + 1) (lcvxTestDir l φ) := by
  refine lcvx_norm_le _ fun i hi x => ?_
  let A : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
  have hA : ‖A‖ ≤ ‖v‖ := A.opNorm_le_bound (norm_nonneg v) fun f =>
    (f.le_opNorm v).trans_eq (mul_comm _ _)
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (lcvxDir l φ)) :=
    (lcvxDir_contDiff l φ.contDiff).fderiv_right (m := ∞) le_rfl
  have h2 : iteratedFDeriv ℝ i (lcvxDir (v :: l) φ) x =
      A.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ (lcvxDir l φ)) x) :=
    A.iteratedFDeriv_comp_left h1.contDiffAt (by exact_mod_cast le_top)
  rw [lcvxTestDir_coe, h2]
  refine (A.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul hA (lcvx_le_norm (lcvxTestDir l φ) (Nat.succ_le_succ hi) x) (norm_nonneg _)
    (norm_nonneg v)

theorem lcvx_norm_dir (l : List E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (φ : 𝓓(Ω, ℂ)),
    lcvxNorm m (lcvxTestDir l φ) ≤ C * lcvxNorm (m + l.length) φ := by
  induction l with
  | nil => exact ⟨1, zero_le_one, fun m φ => (one_mul _).symm.le⟩
  | cons v l ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨‖v‖ * C, by positivity, fun m φ => (lcvx_norm_dir_cons v l m φ).trans ?_⟩
    rw [mul_assoc, List.length_cons, ← add_assoc, add_right_comm]
    exact mul_le_mul_of_nonneg_left (h (m + 1) φ) (norm_nonneg v)

/-- A smooth function with values in `[0, 1]` that is `1` near a compact set and has compact support
in a given neighbourhood. -/
theorem lcvx_cutoff [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧ ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  have := FiniteDimensional.proper_real E
  obtain ⟨V, hV, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  obtain ⟨W, hW, hVW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hVc Ω.isOpen hVΩ
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW
    (isClosed_closure (s := V)) hVW
  have h5 : tsupport χ = closure W := by rw [tsupport, h3]
  refine ⟨χ, h1, ?_, h5.trans_subset hWΩ, fun x => (h2 (mem_range_self x)).1,
    fun x => (h2 (mem_range_self x)).2, V, hV, hKV, fun x hx => (h4 x).mp (subset_closure hx)⟩
  rw [HasCompactSupport, h5]
  exact hWc

/-- The product of a real smooth function and a test function. -/
noncomputable def lcvxMul (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (φ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  ⟨fun x => χ x • φ x, hχ.smul φ.contDiff,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right χ φ),
    (tsupport_smul_subset_right χ φ).trans φ.tsupport_subset⟩

/-! ### Mollifiers -/

section Mollifiers

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- The properties of the function `ρ = ψ / ∫ ψ`: it is smooth, it is not negative, it is `0` for
`|x| ≥ 1`, and its integral is `1`. -/
structure LcvxMollifier (ρ : E → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- The values are not negative. -/
  nonneg : ∀ x, 0 ≤ ρ x
  /-- The function is `0` outside the unit ball. -/
  zero : ∀ x, 1 ≤ ‖x‖ → ρ x = 0
  /-- The integral is `1`. -/
  integral : ∫ x, ρ x = 1

/-- The function `ρ_ε(x) = ε^{-n} ρ(x / ε)`. -/
noncomputable def lcvxMoll (ρ : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  (ε ^ Module.finrank ℝ E)⁻¹ * ρ (ε⁻¹ • x)

/-- The function `ψ / ∫ ψ` of the book is a mollifier. -/
theorem lcvx_mollifier_bump (n : ℕ) :
    LcvxMollifier fun x => (∫ y, lcvxBump n y)⁻¹ * lcvxBump n x := by
  obtain ⟨-, h1, h2, h3, h4⟩ := lcvx_bump n
  have h5 : ∀ x, 0 ≤ lcvxBump n x := fun x => by
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact (h2 x h).le
    · exact (h3 x h).ge
  have h6 : HasCompactSupport (lcvxBump n) :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx => h3 x (by
      rw [mem_closedBall_zero_iff, not_le] at hx
      exact hx.le)
  have h7 : 0 < ∫ y, lcvxBump n y :=
    h1.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero h6 h5
      (h2 0 (by rw [norm_zero]; exact one_pos)).ne'
  refine ⟨contDiff_const.mul h1, fun x => mul_nonneg (inv_nonneg.mpr h7.le) (h5 x),
    fun x hx => by rw [h3 x hx, mul_zero], ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ h7.ne']

variable {ρ : E → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem LcvxMollifier.scale_smooth (hρ : LcvxMollifier ρ) (ε : ℝ) :
    ContDiff ℝ ∞ (lcvxMoll ρ ε) :=
  contDiff_const.mul (hρ.smooth.comp (contDiff_const_smul ε⁻¹))

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem LcvxMollifier.scale_nonneg (hρ : LcvxMollifier ρ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 ≤ lcvxMoll ρ ε x := mul_nonneg (by positivity) (hρ.nonneg _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem LcvxMollifier.scale_zero (hρ : LcvxMollifier ρ) {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : ε ≤ ‖x‖) : lcvxMoll ρ ε x = 0 := by
  rw [lcvxMoll, hρ.zero, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, ← div_eq_inv_mul]
  exact (one_le_div hε).mpr hx

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem LcvxMollifier.scale_compact (hρ : LcvxMollifier ρ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (lcvxMoll ρ ε) := by
  have := FiniteDimensional.proper_real E
  refine HasCompactSupport.intro (isCompact_closedBall 0 ε) fun x hx => hρ.scale_zero hε ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact hx.le

theorem LcvxMollifier.scale_integral (hρ : LcvxMollifier ρ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, lcvxMoll ρ ε x = 1 := by
  have h1 : ∫ x, ρ (ε⁻¹ • x) = ε ^ Module.finrank ℝ E • ∫ x, ρ x :=
    Measure.integral_comp_inv_smul_of_nonneg volume ρ hε.le
  change ∫ x, (ε ^ Module.finrank ℝ E)⁻¹ * ρ (ε⁻¹ • x) = 1
  rw [integral_const_mul, h1, hρ.integral, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by positivity)

/-- The convolution `(g * ρ)(x) = ∫ g(y) ρ(x - y) dy` of a function with complex values and a real
function. -/
noncomputable def lcvxConv (g : E → ℂ) (ρ : E → ℝ) (x : E) : ℂ := ∫ y, ρ (x - y) • g y

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
private theorem lcvxConv_eq (g : E → ℂ) (ρ : E → ℝ) :
    lcvxConv g ρ = g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip, volume] ρ := rfl

private theorem lcvxConv_eq' (g : E → ℂ) (ρ : E → ℝ) :
    lcvxConv g ρ = ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ), volume] g := by
  rw [lcvxConv_eq]
  exact convolution_flip _

private theorem lcvxDir_convolution {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (L : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : E → E₁} {g : E → E₂} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (l : List E) :
    lcvxDir l (f ⋆[L, volume] g) = f ⋆[L, volume] lcvxDir l g := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    change fderiv ℝ (lcvxDir l (f ⋆[L, volume] g)) x v = _
    have h1 : ContDiff ℝ 1 (lcvxDir l g) := (lcvxDir_contDiff l hg).of_le (by exact_mod_cast le_top)
    have h2 := lcvxDir_compact l hc
    rw [ih, (h2.hasFDerivAt_convolution_right L hf h1 x).fderiv]
    exact convolution_precompR_apply L hf (h2.fderiv ℝ) (h1.continuous_fderiv one_ne_zero) x v

private theorem lcvx_conv_uniform (hρ : LcvxMollifier ρ) {f : E → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    TendstoUniformly (fun ε => lcvxConv f (lcvxMoll ρ ε)) f (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  obtain ⟨r, hr, h1⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hf)
    (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε x
  rw [dist_comm, lcvxConv_eq']
  refine lt_of_le_of_lt ?_ (half_lt_self hδ)
  refine dist_convolution_le (half_pos hδ).le (R := ε) (fun y hy => ?_)
    (hρ.scale_nonneg hε.1) (hρ.scale_integral hε.1) hf.aestronglyMeasurable fun y hy => ?_
  · rw [mem_ball_zero_iff]
    by_contra h2
    exact hy (hρ.scale_zero hε.1 (not_lt.mp h2))
  · exact (h1 (lt_trans hy hε.2)).le

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
private theorem lcvx_conv_zero (hρ : LcvxMollifier ρ) {ε : ℝ} (hε : 0 < ε) {g : E → ℂ} {A : Set E}
    (hA : ∀ᵐ y, y ∉ A → g y = 0) {x : E} (hx : ∀ a ∈ A, ε ≤ dist x a) :
    lcvxConv g (lcvxMoll ρ ε) x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hA] with y hy
  by_cases h : y ∈ A
  · have h1 := hx y h
    rw [dist_eq_norm] at h1
    rw [hρ.scale_zero hε h1, zero_smul]
    rfl
  · rw [hy h, smul_zero]
    rfl

/-- **Theorem (mollifiers and density), parts 1 and 2.**

1. Let `g` be integrable on each compact subset of `ℝ^n`. Then `g * ρ_ε` is smooth and
`∂^α (g * ρ_ε) = g * ∂^α ρ_ε`. If `g = 0` almost everywhere outside a set `A`, then `g * ρ_ε = 0` at
the points with distance at least `ε` from `A`.
2. Let `φ` be continuous with compact support in `ℝ^n`. Then `φ * ρ_ε → φ` uniformly as `ε → 0`. If
`φ` is a test function, then `∂^α (φ * ρ_ε) → ∂^α φ` uniformly for each `α`, so `φ * ρ_ε → φ` in
`𝒟(ℝ^n)`.

In Lean: `ρ` is each function with the properties `LcvxMollifier`. The function of the book is one
of them, by `lcvx_mollifier_bump`. The last statement is for each sequence `ε_j → 0` of positive
numbers. -/
@[book "thm:lcvx-mollifier-density"]
theorem lcvx_mollifier (hρ : LcvxMollifier ρ) :
    (∀ g : E → ℂ, LocallyIntegrable g → ∀ ε > 0, ContDiff ℝ ∞ (lcvxConv g (lcvxMoll ρ ε)) ∧
      (∀ l : List E, lcvxDir l (lcvxConv g (lcvxMoll ρ ε)) =
        lcvxConv g (lcvxDir l (lcvxMoll ρ ε))) ∧
      ∀ A : Set E, (∀ᵐ y, y ∉ A → g y = 0) → ∀ x, (∀ a ∈ A, ε ≤ dist x a) →
        lcvxConv g (lcvxMoll ρ ε) x = 0) ∧
    (∀ f : E → ℂ, Continuous f → HasCompactSupport f →
      TendstoUniformly (fun ε => lcvxConv f (lcvxMoll ρ ε)) f (𝓝[>] 0)) ∧
    ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℂ),
      (∀ l : List E, TendstoUniformly (fun ε => lcvxDir l (lcvxConv φ (lcvxMoll ρ ε)))
        (lcvxDir l φ) (𝓝[>] 0)) ∧
      ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
        ∃ ψ : ℕ → 𝓓((⊤ : TopologicalSpace.Opens E), ℂ),
          (∀ j, ⇑(ψ j) = lcvxConv φ (lcvxMoll ρ (ε j))) ∧ LcvxTestTendsto ψ φ := by
  have h1 : ∀ g : E → ℂ, LocallyIntegrable g → ∀ ε > 0,
      ContDiff ℝ ∞ (lcvxConv g (lcvxMoll ρ ε)) := fun g hg ε hε => by
    rw [lcvxConv_eq]
    exact (hρ.scale_compact hε).contDiff_convolution_right _ hg (hρ.scale_smooth ε)
  have h2 : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℂ), ∀ l : List E,
      TendstoUniformly (fun ε => lcvxDir l (lcvxConv φ (lcvxMoll ρ ε))) (lcvxDir l φ)
        (𝓝[>] 0) := by
    intro φ l
    have h3 : (fun ε => lcvxDir l (lcvxConv φ (lcvxMoll ρ ε))) =
        fun ε => lcvxConv (lcvxDir l φ) (lcvxMoll ρ ε) := by
      funext ε
      rw [lcvxConv_eq', lcvxConv_eq']
      exact lcvxDir_convolution _ (hρ.scale_smooth ε).continuous.locallyIntegrable φ.contDiff
        φ.hasCompactSupport l
    rw [h3]
    exact lcvx_conv_uniform hρ (lcvxDir_contDiff l φ.contDiff).continuous
      (lcvxDir_compact l φ.hasCompactSupport)
  refine ⟨fun g hg ε hε => ⟨h1 g hg ε hε, fun l => ?_, fun A hA x hx => lcvx_conv_zero hρ hε hA hx⟩,
    fun f hf hc => lcvx_conv_uniform hρ hf hc, fun φ => ⟨h2 φ, fun ε hε hε0 => ?_⟩⟩
  · rw [lcvxConv_eq, lcvxConv_eq]
    exact lcvxDir_convolution _ hg (hρ.scale_smooth ε) (hρ.scale_compact hε) l
  · have := FiniteDimensional.proper_real E
    obtain ⟨R, hR⟩ := hε0.bddAbove_range
    have hR1 : ∀ j, ε j ≤ R := fun j => hR (mem_range_self j)
    have hK : IsCompact (Metric.cthickening R (tsupport φ)) := φ.hasCompactSupport.cthickening
    have h3 : ∀ j, tsupport (lcvxConv φ (lcvxMoll ρ (ε j))) ⊆
        Metric.cthickening R (tsupport φ) := by
      intro j
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
      by_contra h4
      refine hx (lcvx_conv_zero hρ (hε j) (A := tsupport φ)
        (Eventually.of_forall fun y hy => image_eq_zero_of_notMem_tsupport hy) fun a ha => ?_)
      by_contra h5
      exact h4 (Metric.mem_cthickening_of_dist_le x a R _ ha ((not_le.mp h5).le.trans (hR1 j)))
    refine ⟨fun j => ⟨lcvxConv φ (lcvxMoll ρ (ε j)),
      h1 φ φ.continuous.locallyIntegrable (ε j) (hε j),
      hK.of_isClosed_subset (isClosed_tsupport _) (h3 j), subset_univ _⟩, fun j => rfl,
      _, hK, subset_univ _, h3, fun l => ?_⟩
    intro u hu
    exact (tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall hε⟩).eventually (h2 φ l u hu)

/-- **Theorem (mollifiers and density), part 3.** Let `1 ≤ p < ∞`. Then the test functions on `Ω`
are dense in `L^p(Ω)`. Each continuous function with compact support in `Ω` is a uniform limit of
test functions on `Ω` with supports in one compact subset of `Ω`.

In Lean: the density says that for each `f` in `L^p(Ω)` and each `δ > 0` there is a test function
`φ` with `‖f - φ‖_p ≤ δ`. -/
@[book "thm:lcvx-mollifier-density"]
theorem lcvx_density :
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : E → ℂ, MemLp f p (volume.restrict Ω) → ∀ δ : ℝ, 0 < δ →
      ∃ φ : 𝓓(Ω, ℂ), eLpNorm (f - ⇑φ) p (volume.restrict Ω) ≤ ENNReal.ofReal δ) ∧
    ∀ f : E → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ω →
      ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ ∀ δ : ℝ, 0 < δ →
        ∃ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ K ∧ ∀ x, ‖f x - φ x‖ ≤ δ := by
  have := FiniteDimensional.proper_real E
  constructor
  · intro p hp hp1 f hf δ hδ
    set μ : Measure E := volume.restrict (Ω : Set E) with hμ
    have hΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
    have hδ3 : 0 < ENNReal.ofReal (δ / 3) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨s, hs, hsμ, h1⟩ := hf.exists_eLpNorm_indicator_compl_lt hp1 hδ3.ne'
    obtain ⟨η, hη, h2⟩ := hf.eLpNorm_indicator_le hp hp1 hδ3
    have hsΩ : MeasurableSet (s ∩ Ω) := hs.inter hΩ
    have hsΩ1 : volume (s ∩ Ω) ≠ ⊤ := by
      rw [hμ, Measure.restrict_apply hs] at hsμ
      exact hsμ.ne
    obtain ⟨K, hKs, hK, h3⟩ := hsΩ.exists_isCompact_sdiff_lt hsΩ1 hη.ne'
    have hKΩ : K ⊆ Ω := hKs.trans inter_subset_right
    obtain ⟨χ, hχ, hχc, hχΩ, hχ0, hχ1, V, -, hKV, hχV⟩ := lcvx_cutoff (Ω := Ω) hK hKΩ
    have hKm := hK.measurableSet
    have h4 : MemLp (K.indicator f) p volume := by
      rw [memLp_indicator_iff_restrict hKm.nullMeasurableSet]
      exact hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)
    obtain ⟨g, hg, hg1, h5⟩ := h4.exist_eLpNorm_sub_le hp1 hp (show 0 < δ / 3 by positivity)
    let φ : 𝓓(Ω, ℂ) := ⟨fun x => χ x • g x, hχ.smul hg1, hχc.smul_right,
      (tsupport_smul_subset_left χ g).trans hχΩ⟩
    refine ⟨φ, ?_⟩
    have hm := hf.aestronglyMeasurable
    have h6 : f - ⇑φ =ᵐ[μ] sᶜ.indicator f + (s \ K).indicator f + fun x =>
        χ x • (K.indicator f - g) x := by
      refine Eventually.of_forall fun x => ?_
      change f x - χ x • g x = sᶜ.indicator f x + (s \ K).indicator f x +
        χ x • (K.indicator f x - g x)
      by_cases hxs : x ∈ s
      · by_cases hxK : x ∈ K
        · rw [indicator_of_notMem (fun h : x ∈ sᶜ => h hxs),
            indicator_of_notMem (fun h : x ∈ s \ K => h.2 hxK), indicator_of_mem hxK,
            hχV x (hKV hxK), one_smul, one_smul, zero_add, zero_add]
        · rw [indicator_of_notMem (fun h : x ∈ sᶜ => h hxs),
            indicator_of_mem (show x ∈ s \ K from ⟨hxs, hxK⟩),
            indicator_of_notMem hxK, zero_sub, smul_neg, zero_add, sub_eq_add_neg]
      · have hxK : x ∉ K := fun h => hxs (hKs h).1
        rw [indicator_of_mem (show x ∈ sᶜ from hxs),
          indicator_of_notMem (fun h : x ∈ s \ K => hxs h.1),
          indicator_of_notMem hxK, zero_sub, smul_neg, add_zero, sub_eq_add_neg]
    have hgm : AEStronglyMeasurable (K.indicator f - g) μ :=
      (hm.indicator hKm).sub hg1.continuous.aestronglyMeasurable
    have h7 : eLpNorm (fun x => χ x • (K.indicator f - g) x) p μ ≤ ENNReal.ofReal (δ / 3) := by
      refine (eLpNorm_mono_ae (hχ.continuous.aestronglyMeasurable.smul hgm)
        (Eventually.of_forall fun x => ?_)).trans
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h5)
      change ‖χ x • (K.indicator f - g) x‖ ≤ ‖(K.indicator f - g) x‖
      rw [norm_smul, Real.norm_of_nonneg (hχ0 x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
    have h8 : eLpNorm ((s \ K).indicator f) p μ ≤ ENNReal.ofReal (δ / 3) := by
      refine h2 _ (hs.diff hKm).nullMeasurableSet ?_
      rw [hμ, Measure.restrict_apply (hs.diff hKm)]
      refine (measure_mono ?_).trans h3.le
      rintro x ⟨⟨h9, h10⟩, h11⟩
      exact ⟨⟨h9, h11⟩, h10⟩
    rw [eLpNorm_congr_ae h6]
    refine (eLpNorm_add_le hp).trans ?_
    refine (add_le_add ((eLpNorm_add_le hp).trans (add_le_add h1.le h8)) h7).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro f hf hc hfΩ
    refine ⟨tsupport f, hc, hfΩ, fun δ hδ => ?_⟩
    obtain ⟨g, hg, hg1, hg2⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ => δ) continuous_const
      fun _ => hδ
    have h1 : tsupport g ⊆ tsupport f := closure_mono hg2
    refine ⟨⟨g, hg, hc.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans hfΩ⟩, h1,
      fun x => ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact (hg1 x).le

end Mollifiers

end TestFunctions

section Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : TopologicalSpace.Opens E}

/-! ### Distributions -/

/-- The bound with the norm `p_N` on each compact subset of `Ω`, with a constant that can depend on
the compact set. This is the property that `u` has order at most `N`. -/
def LcvxOrderLE (u : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) (N : ℕ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ K →
    ‖u φ‖ ≤ C * lcvxNorm N φ

/-- A **Schwartz distribution** on `Ω` is a linear functional `u` on the test functions with the
following property. For each compact set `K ⊆ Ω` there are a constant `C` and an integer `m ≥ 0`
with `|⟨u, φ⟩| ≤ C p_m(φ)` for each test function `φ` with support in `K`. The distributions on `Ω`
form a vector space.

In Lean: the distributions are a subspace of the space of all linear functionals on `𝓓(Ω, ℂ)`. -/
@[book "def:lcvx-distribution"]
def LcvxDistribution (Ω : TopologicalSpace.Opens E) : Submodule ℂ (𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) where
  carrier := {u | ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ (C : ℝ) (m : ℕ), ∀ φ : 𝓓(Ω, ℂ),
    tsupport φ ⊆ K → ‖u φ‖ ≤ C * lcvxNorm m φ}
  zero_mem' := fun K _ _ => ⟨0, 0, fun φ _ => by
    rw [zero_mul]
    exact norm_zero.le⟩
  add_mem' := by
    intro u v hu hv K hK hKΩ
    obtain ⟨C, m, h1⟩ := hu K hK hKΩ
    obtain ⟨D, k, h2⟩ := hv K hK hKΩ
    refine ⟨|C| + |D|, max m k, fun φ hφ => ?_⟩
    have h3 : ∀ (B : ℝ) (i : ℕ), i ≤ max m k →
        B * lcvxNorm i φ ≤ |B| * lcvxNorm (max m k) φ := fun B i hi =>
      mul_le_mul (le_abs_self B) (lcvx_norm_mono hi φ) (lcvx_norm_nonneg i φ) (abs_nonneg B)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h1 φ hφ).trans (h3 C m (le_max_left _ _)))
      ((h2 φ hφ).trans (h3 D k (le_max_right _ _))))
  smul_mem' := by
    intro c u hu K hK hKΩ
    obtain ⟨C, m, h1⟩ := hu K hK hKΩ
    refine ⟨‖c‖ * C, m, fun φ hφ => ?_⟩
    rw [mul_assoc]
    exact (norm_smul_le c (u φ)).trans (mul_le_mul_of_nonneg_left (h1 φ hφ) (norm_nonneg c))

theorem LcvxOrderLE.mem {u : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ} {N : ℕ} (h : LcvxOrderLE u N) :
    u ∈ LcvxDistribution Ω := fun K hK hKΩ => by
  obtain ⟨C, hC⟩ := h K hK hKΩ
  exact ⟨C, N, hC⟩

section Functions

variable [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem lcvx_fun_zero (g : E → ℂ) {φ : 𝓓(Ω, ℂ)} {K : Set E} (hφ : tsupport φ ⊆ K) (x : E)
    (hx : x ∉ K) : g x * φ x = 0 := by
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ h), mul_zero]

theorem lcvx_fun_integrable {μ : Measure E} {g : E → ℂ} (hg : LocallyIntegrableOn g Ω μ)
    (φ : 𝓓(Ω, ℂ)) : Integrable (fun x => g x * φ x) μ := by
  have h1 := (hg.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport).mul_continuousOn
    φ.continuous.continuousOn φ.hasCompactSupport
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp h1
  by_contra h2
  exact hx (lcvx_fun_zero g Subset.rfl x h2)

omit [BorelSpace E] in
private theorem lcvx_fun_bound {μ : Measure E} {g : E → ℂ} (hg : LocallyIntegrableOn g Ω μ)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (φ : 𝓓(Ω, ℂ)) (hφ : tsupport φ ⊆ K) :
    ‖∫ x, g x * φ x ∂μ‖ ≤ (∫ x in K, ‖g x‖ ∂μ) * lcvxNorm 0 φ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (lcvx_fun_zero g hφ),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hg.integrableOn_compact_subset hKΩ hK).norm.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lcvx_apply_le 0 φ x) (norm_nonneg _)

/-- The linear functional `φ ↦ ∫ g φ dμ` on the test functions. -/
noncomputable def lcvxFunLin (μ : Measure E) (g : E → ℂ) (hg : LocallyIntegrableOn g Ω μ) :
    𝓓(Ω, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∫ x, g x * φ x ∂μ
  map_add' φ ψ := by
    rw [← integral_add (lcvx_fun_integrable hg φ) (lcvx_fun_integrable hg ψ)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

theorem lcvx_fun_order (μ : Measure E) (g : E → ℂ) (hg : LocallyIntegrableOn g Ω μ) :
    LcvxOrderLE (lcvxFunLin μ g hg) 0 := fun K hK hKΩ =>
  ⟨∫ x in K, ‖g x‖ ∂μ, fun φ hφ => lcvx_fun_bound hg hK hKΩ φ hφ⟩

/-- The distribution `φ ↦ ∫ g φ dμ` of a function `g` that is integrable on each compact subset of
`Ω` for the measure `μ`. With Lebesgue measure `μ` this is the distribution `u_g` of the function
`g`. With `g = 1` it is the distribution of the measure `μ`. -/
noncomputable def lcvxFun (μ : Measure E) (g : E → ℂ) (hg : LocallyIntegrableOn g Ω μ) :
    LcvxDistribution Ω := ⟨lcvxFunLin μ g hg, (lcvx_fun_order μ g hg).mem⟩

theorem lcvxFun_apply (μ : Measure E) (g : E → ℂ) (hg : LocallyIntegrableOn g Ω μ) (φ : 𝓓(Ω, ℂ)) :
    (lcvxFun μ g hg).1 φ = ∫ x, g x * φ x ∂μ := rfl

/-- The delta `δ_a : φ ↦ φ(a)`, as the distribution of the unit mass at `a`. -/
noncomputable def lcvxDelta (Ω : TopologicalSpace.Opens E) (a : E) : LcvxDistribution Ω :=
  lcvxFun (Measure.dirac a) (fun _ => 1) ((locallyIntegrable_const 1).locallyIntegrableOn _)

theorem lcvxDelta_apply (a : E) (φ : 𝓓(Ω, ℂ)) : (lcvxDelta Ω a).1 φ = φ a := by
  rw [lcvxDelta, lcvxFun_apply, integral_dirac, one_mul]

/-- **Proposition (distributions of order 0 and of infinite order), part 1.** The distribution of a
function in `L^1_loc(Ω)`, of a Radon measure, or of a delta `δ_a` has order `0`.

In Lean: the first statement is for each measure `μ` and each function `g` that is integrable for
`μ` on each compact subset of `Ω`. A Radon measure is a measure `μ` that is finite on the compact
subsets of `Ω`, so the function `g = 1` is of this kind. -/
@[book "prop:lcvx-order"]
theorem lcvx_order_zero :
    (∀ (μ : Measure E) (g : E → ℂ) (hg : LocallyIntegrableOn g Ω μ),
      LcvxOrderLE (lcvxFun μ g hg).1 0) ∧
    (∀ (μ : Measure E) (hg : LocallyIntegrableOn (fun _ => (1 : ℂ)) Ω μ),
      LcvxOrderLE (lcvxFun μ (fun _ => 1) hg).1 0 ∧
        ∀ φ : 𝓓(Ω, ℂ), (lcvxFun μ (fun _ => 1) hg).1 φ = ∫ x, φ x ∂μ) ∧
    ∀ a : E, LcvxOrderLE (lcvxDelta Ω a).1 0 ∧ ∀ φ : 𝓓(Ω, ℂ), (lcvxDelta Ω a).1 φ = φ a := by
  refine ⟨lcvx_fun_order, fun μ hg => ⟨lcvx_fun_order μ _ hg, fun φ => ?_⟩,
    fun a => ⟨lcvx_fun_order (Measure.dirac a) (fun _ => 1)
      ((locallyIntegrable_const 1).locallyIntegrableOn _), lcvxDelta_apply a⟩⟩
  rw [lcvxFun_apply]
  exact integral_congr_ae (Eventually.of_forall fun x => one_mul _)

end Functions

section Determined

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- **Proposition (a distribution determines the function).** Let `g ∈ L^1_loc(Ω)` with
`∫ g φ dx = 0` for each test function `φ` on `Ω`. Then `g = 0` almost everywhere on `Ω`. So
`u_{g₁} = u_{g₂}` exactly when `g₁ = g₂` almost everywhere on `Ω`.

In Lean: the measure is any measure on the space. -/
@[book "prop:lcvx-function-determined"]
theorem lcvx_function_determined :
    (∀ g : E → ℂ, LocallyIntegrableOn g Ω volume → (∀ φ : 𝓓(Ω, ℂ), ∫ x, g x * φ x = 0) →
      ∀ᵐ x, x ∈ Ω → g x = 0) ∧
    ∀ (g₁ g₂ : E → ℂ) (h₁ : LocallyIntegrableOn g₁ Ω volume)
      (h₂ : LocallyIntegrableOn g₂ Ω volume),
      lcvxFun volume g₁ h₁ = lcvxFun volume g₂ h₂ ↔ ∀ᵐ x, x ∈ Ω → g₁ x = g₂ x := by
  have h1 : ∀ g : E → ℂ, LocallyIntegrableOn g Ω volume → (∀ φ : 𝓓(Ω, ℂ), ∫ x, g x * φ x = 0) →
      ∀ᵐ x, x ∈ Ω → g x = 0 := by
    intro g hg h
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg fun χ hχ hχc hχΩ => ?_
    have h2 : tsupport (fun x => (χ x : ℂ)) ⊆ tsupport χ := closure_mono fun x hx h3 => hx (by
      change (χ x : ℂ) = 0
      rw [h3, Complex.ofReal_zero])
    rw [← h ⟨fun x => (χ x : ℂ), Complex.ofRealCLM.contDiff.comp hχ,
      hχc.of_isClosed_subset (isClosed_tsupport _) h2, h2.trans hχΩ⟩]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change χ x • g x = g x * (χ x : ℂ)
    rw [Complex.real_smul, mul_comm]
  refine ⟨h1, fun g₁ g₂ h₁ h₂ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h2 := h1 (fun x => g₁ x - g₂ x) (h₁.sub h₂) fun φ => by
      have h3 := congr_arg (fun u : LcvxDistribution Ω => u.1 φ) h
      change ∫ x, g₁ x * φ x = ∫ x, g₂ x * φ x at h3
      rw [← sub_eq_zero, ← integral_sub (lcvx_fun_integrable h₁ φ) (lcvx_fun_integrable h₂ φ)]
        at h3
      rw [← h3]
      exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
    filter_upwards [h2] with x hx hxΩ
    exact sub_eq_zero.mp (hx hxΩ)
  · refine Subtype.ext (LinearMap.ext fun φ => ?_)
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
    · rw [lcvx_fun_zero g₁ φ.tsupport_subset x hxΩ, lcvx_fun_zero g₂ φ.tsupport_subset x hxΩ]

end Determined

/-! ### The support -/

/-- The functional `u` **vanishes** on the set `V`: `⟨u, φ⟩ = 0` for each test function `φ` with
support in `V`. -/
def LcvxVanishes (u : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) (V : Set E) : Prop :=
  ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ V → u φ = 0

/-- The support of `u`: the points of `Ω` that are in no open set on which `u` vanishes. -/
def lcvxSupport (u : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) : Set E :=
  (Ω : Set E) \ ⋃₀ {V | IsOpen V ∧ LcvxVanishes u V}

private theorem lcvx_vanishes_union [FiniteDimensional ℝ E] {u : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ} {V W : Set E}
    (hV : IsOpen V) (hW : IsOpen W) (h1 : LcvxVanishes u V) (h2 : LcvxVanishes u W) :
    LcvxVanishes u (V ∪ W) := by
  intro φ hφ
  have h3 : tsupport φ \ W ⊆ V := fun x hx => (hφ hx.1).resolve_right hx.2
  obtain ⟨χ, hχ, -, hχV, -, -, A, hA, hKA, hχA⟩ := lcvx_cutoff (Ω := ⟨V, hV⟩)
    (φ.hasCompactSupport.isCompact.diff hW) h3
  have h4 : φ = lcvxMul χ hχ φ + lcvxMul (fun x => 1 - χ x) (contDiff_const.sub hχ) φ := by
    ext x
    change φ x = χ x • φ x + (1 - χ x) • φ x
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [h4, map_add, h1 _ ((tsupport_smul_subset_left χ φ).trans hχV), h2, add_zero]
  have h5 : tsupport (lcvxMul (fun x => 1 - χ x) (contDiff_const.sub hχ) φ) ⊆
      tsupport φ ∩ Aᶜ := by
    refine closure_minimal (fun x hx => ⟨subset_closure fun h => hx ?_, fun h => hx ?_⟩)
      ((isClosed_tsupport _).inter hA.isClosed_compl)
    · change (1 - χ x) • φ x = 0
      rw [h, smul_zero]
    · change (1 - χ x) • φ x = 0
      rw [hχA x h, sub_self, zero_smul]
  intro x hx
  by_contra h6
  exact (h5 hx).2 (hKA ⟨(h5 hx).1, h6⟩)

/-- **Lemma (vanishing is local).** If the distribution `u` vanishes on each set of a family of open
sets, then it vanishes on their union. In particular, `u` vanishes on `Ω \ supp u`. -/
@[book "lem:lcvx-local"]
theorem lcvx_local [FiniteDimensional ℝ E] (u : LcvxDistribution Ω) :
    (∀ (ι : Type*) (V : ι → Set E), (∀ i, IsOpen (V i)) → (∀ i, LcvxVanishes u.1 (V i)) →
      LcvxVanishes u.1 (⋃ i, V i)) ∧ LcvxVanishes u.1 ((Ω : Set E) \ lcvxSupport u.1) := by
  have h0 : ∀ S : Set (Set E), (∀ V ∈ S, IsOpen V ∧ LcvxVanishes u.1 V) →
      LcvxVanishes u.1 (⋃₀ S) := by
    intro S hS φ hφ
    have h1 : ∃ W : Set E, IsOpen W ∧ tsupport φ ⊆ W ∧ LcvxVanishes u.1 W := by
      refine φ.hasCompactSupport.isCompact.induction_on
        (p := fun s => ∃ W : Set E, IsOpen W ∧ s ⊆ W ∧ LcvxVanishes u.1 W) ?_ ?_ ?_ ?_
      · refine ⟨∅, isOpen_empty, Subset.rfl, fun ψ hψ => ?_⟩
        have h2 : ψ = 0 := by
          ext x
          exact image_eq_zero_of_notMem_tsupport fun h => hψ h
        rw [h2, map_zero]
      · rintro s t hst ⟨W, hW, h2, h3⟩
        exact ⟨W, hW, hst.trans h2, h3⟩
      · rintro s t ⟨W, hW, h2, h3⟩ ⟨W', hW', h4, h5⟩
        exact ⟨W ∪ W', hW.union hW', union_subset_union h2 h4, lcvx_vanishes_union hW hW' h3 h5⟩
      · intro x hx
        obtain ⟨V, hV, hxV⟩ := hφ hx
        exact ⟨V, mem_nhdsWithin_of_mem_nhds ((hS V hV).1.mem_nhds hxV), V, (hS V hV).1,
          Subset.rfl, (hS V hV).2⟩
    obtain ⟨W, -, h2, h3⟩ := h1
    exact h3 φ h2
  refine ⟨fun ι V hV h => ?_, fun φ hφ => ?_⟩
  · rw [← sUnion_range]
    exact h0 _ (by rintro _ ⟨i, rfl⟩; exact ⟨hV i, h i⟩)
  · refine h0 {V | IsOpen V ∧ LcvxVanishes u.1 V} (fun V hV => hV) φ fun x hx => ?_
    by_contra h1
    exact (hφ hx).2 ⟨(hφ hx).1, h1⟩

/-! ### Derivatives of distributions -/

/-- The **derivative of a distribution** `u` of order `α` is
`⟨∂^α u, φ⟩ = (-1)^{|α|} ⟨u, ∂^α φ⟩` for each test function `φ`.

In Lean: `∂^α` is the derivative `lcvxDir l` along a list `l` of `|α|` vectors. The definition
includes the proof that `∂^α u` is a distribution. -/
@[book "def:lcvx-derivative"]
noncomputable def lcvxDistDir (l : List E) (u : LcvxDistribution Ω) : LcvxDistribution Ω :=
  ⟨(-1 : ℂ) ^ l.length • u.1.comp (lcvxTestDir l), by
    refine (LcvxDistribution Ω).smul_mem _ fun K hK hKΩ => ?_
    obtain ⟨C, m, h1⟩ := u.2 K hK hKΩ
    obtain ⟨D, hD, h2⟩ := lcvx_norm_dir (Ω := Ω) l
    refine ⟨|C| * D, m + l.length, fun φ hφ => ?_⟩
    refine (h1 (lcvxTestDir l φ) ((lcvxDir_tsupport l φ).trans hφ)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) (h2 m φ) (lcvx_norm_nonneg _ _) (abs_nonneg C)⟩

theorem lcvxDistDir_apply (l : List E) (u : LcvxDistribution Ω) (φ : 𝓓(Ω, ℂ)) :
    (lcvxDistDir l u).1 φ = (-1 : ℂ) ^ l.length * u.1 (lcvxTestDir l φ) := rfl

/-- The differential operator `L = ∑ c_α ∂^α` with constant coefficients on the distributions.

In Lean: `L` is given by a function with finite support from the lists of vectors to the
coefficients. -/
noncomputable def lcvxOp (L : List E →₀ ℂ) (u : LcvxDistribution Ω) : LcvxDistribution Ω :=
  L.sum fun l c => c • lcvxDistDir l u

/-- A **fundamental solution of a differential operator** `L` with constant coefficients on `ℝ^n` is
a distribution `E₀` on `ℝ^n` with `L E₀ = δ`. -/
@[book "def:lcvx-fundamental"]
def LcvxFundamental [MeasurableSpace E] [BorelSpace E] (L : List E →₀ ℂ)
    (E₀ : LcvxDistribution (⊤ : TopologicalSpace.Opens E)) : Prop :=
  lcvxOp L E₀ = lcvxDelta ⊤ 0

end Distributions

/-! ### Distributions on the line -/

section Line

/-- The test functions on `ℝ`. -/
local notation "𝓣" => 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)

private theorem lcvx_dir_one (φ : 𝓣) : ⇑(lcvxTestDir [(1 : ℝ)] φ) = deriv φ := rfl

private theorem lcvx_smooth_one (φ : 𝓣) : ContDiff ℝ 1 φ :=
  φ.contDiff.of_le (by exact_mod_cast le_top)

private theorem lcvx_hasDerivAt (φ : 𝓣) (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
  ((lcvx_smooth_one φ).differentiable one_ne_zero x).hasDerivAt

private theorem lcvx_deriv_continuous (φ : 𝓣) : Continuous (deriv φ) :=
  (lcvxTestDir [(1 : ℝ)] φ).continuous

private theorem lcvx_deriv_bdd (φ : 𝓣) : BddAbove (range fun x => ‖deriv φ x‖) := by
  refine ⟨lcvxNorm 0 (lcvxTestDir [(1 : ℝ)] φ), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact lcvx_apply_le 0 (lcvxTestDir [(1 : ℝ)] φ) x

private theorem lcvx_deriv_sup_le (φ : 𝓣) : ⨆ x, ‖deriv φ x‖ ≤ lcvxNorm 1 φ :=
  ciSup_le fun x => by
    rw [← iteratedDeriv_one, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact lcvx_le_norm φ le_rfl x

private theorem lcvx_radius (φ : 𝓣) : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Icc (-R) R := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun x hx => abs_le.mp ?_⟩
  have h1 := hR hx
  rw [mem_closedBall_zero_iff] at h1
  exact h1.trans (le_max_left _ _)

private theorem lcvx_zero_of_abs {φ : 𝓣} {R : ℝ} (h : tsupport φ ⊆ Icc (-R) R) {x : ℝ}
    (hx : R < |x|) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h1 => hx.not_ge (abs_le.mpr (h h1))

/-- Integration by parts for a continuous function `F` that has the derivative `f` outside `0`. -/
private theorem lcvx_by_parts {F f : ℝ → ℂ} (hF : Continuous F)
    (hd : ∀ x, x ≠ 0 → HasDerivAt F (f x) x) (hf : LocallyIntegrable f) (φ : 𝓣) :
    ∫ x, F x * deriv φ x = -∫ x, f x * φ x := by
  obtain ⟨R, hR, h1⟩ := lcvx_radius φ
  have h2 : ∀ x, R < |x| → φ x = 0 := fun x hx => lcvx_zero_of_abs h1 hx
  have hi1 := lcvx_fun_integrable (hF.locallyIntegrable.locallyIntegrableOn _)
    (μ := volume) (lcvxTestDir [(1 : ℝ)] φ)
  have hi2 := lcvx_fun_integrable (hf.locallyIntegrableOn _) (μ := volume) φ
  rw [lcvx_dir_one] at hi1
  have h3 : ∀ x, HasDerivAt φ (deriv φ x) x := lcvx_hasDerivAt φ
  have h4 : ∫ x in (-(R + 1))..(R + 1), (f x * φ x + F x * deriv φ x) =
      F (R + 1) * φ (R + 1) - F (-(R + 1)) * φ (-(R + 1)) :=
    integral_eq_of_hasDerivAt_off_countable_of_le (fun x => F x * φ x) _
      (by linarith) (countable_singleton (0 : ℝ)) (hF.mul φ.continuous).continuousOn
      (fun x hx => (hd x hx.2).mul (h3 x)) (hi2.add hi1).intervalIntegrable
  have h5 : support (fun x => f x * φ x + F x * deriv φ x) ⊆ Ioc (-(R + 1)) (R + 1) := by
    intro x hx
    have h6 : x ∈ tsupport φ := by
      by_contra h7
      refine hx ?_
      have h8 : deriv φ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        h7 (lcvxDir_tsupport [(1 : ℝ)] φ h)
      change f x * φ x + F x * deriv φ x = 0
      rw [h8, image_eq_zero_of_notMem_tsupport h7, mul_zero, mul_zero, add_zero]
    have h7 := h1 h6
    exact ⟨by linarith [h7.1], by linarith [h7.2]⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset h5, integral_add hi2 hi1,
    h2 (R + 1) (by rw [abs_of_pos (by linarith)]; linarith),
    h2 (-(R + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), mul_zero, mul_zero,
    sub_zero] at h4
  exact eq_neg_of_add_eq_zero_right h4

/-! ### The principal value -/

/-- The function `(φ(x) - φ(-x)) / x`. -/
private noncomputable def lcvxQ (φ : 𝓣) (x : ℝ) : ℂ := (φ x - φ (-x)) / x

private theorem lcvx_odd_le (φ : 𝓣) (x : ℝ) :
    ‖φ x - φ (-x)‖ ≤ 2 * (⨆ y, ‖deriv φ y‖) * |x| := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := φ) (x := -x) (y := x)
    (fun y _ => (lcvx_hasDerivAt φ y).differentiableAt)
    (fun y _ => le_ciSup (lcvx_deriv_bdd φ) y) (mem_univ _) (mem_univ _)
  refine h1.trans_eq ?_
  rw [sub_neg_eq_add, ← two_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos (α := ℝ))]
  ring

private theorem lcvx_sup_nonneg (φ : 𝓣) : 0 ≤ ⨆ y, ‖deriv φ y‖ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

private theorem lcvxQ_le (φ : 𝓣) (x : ℝ) : ‖lcvxQ φ x‖ ≤ 2 * ⨆ y, ‖deriv φ y‖ := by
  rw [lcvxQ, norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_of_le_mul₀ (abs_nonneg x) (mul_nonneg zero_le_two (lcvx_sup_nonneg φ))
    (lcvx_odd_le φ x)

private theorem lcvxQ_zero {φ : 𝓣} {R : ℝ} (h : tsupport φ ⊆ Icc (-R) R) {x : ℝ}
    (hx : R < |x|) : lcvxQ φ x = 0 := by
  rw [lcvxQ, lcvx_zero_of_abs h hx, lcvx_zero_of_abs h (by rwa [abs_neg]), sub_zero, zero_div]

private theorem lcvxQ_integrable (φ : 𝓣) : Integrable (lcvxQ φ) := by
  obtain ⟨R, hR, h1⟩ := lcvx_radius φ
  have h2 : Integrable ((Icc (-R) R).indicator fun _ => 2 * ⨆ y, ‖deriv φ y‖) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_ne_top)
  refine h2.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (((φ.continuous.sub (φ.continuous.comp continuous_neg)).measurable).div
      Complex.measurable_ofReal).aestronglyMeasurable
  · by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
      exact lcvxQ_le φ x
    · rw [indicator_of_notMem hx, lcvxQ_zero h1 (not_le.mp fun h => hx (abs_le.mp h)), norm_zero]

private theorem lcvxQ_bound {φ : 𝓣} {R : ℝ} (hR : 0 ≤ R) (h : tsupport φ ⊆ Icc (-R) R) :
    ‖∫ x in Ioi 0, lcvxQ φ x‖ ≤ 2 * R * ⨆ y, ‖deriv φ y‖ := by
  have h1 : ∫ x in Ioi 0, lcvxQ φ x = ∫ x in Ioc 0 R, lcvxQ φ x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun x hx => lcvxQ_zero h (by
        rw [abs_of_pos hx.1]
        exact not_le.mp fun h2 => hx.2 ⟨hx.1, h2⟩)
  rw [h1]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    fun x _ => lcvxQ_le φ x).trans_eq ?_
  rw [Real.volume_real_Ioc_of_le hR, sub_zero]
  ring

private theorem lcvx_cut {ε : ℝ} (hε : 0 < ε) (φ : 𝓣) :
    ∫ x in {x : ℝ | ε ≤ |x|}, φ x / x = ∫ x in Ioi ε, lcvxQ φ x := by
  have hm : Measurable fun x : ℝ => φ x / (x : ℂ) :=
    φ.continuous.measurable.div Complex.measurable_ofReal
  have hφi : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hb : ∀ x : ℝ, ε ≤ |x| → ‖φ x / (x : ℂ)‖ ≤ ε⁻¹ * ‖φ x‖ := fun x hx => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hx) (norm_nonneg _)
  have h1 : IntegrableOn (fun x : ℝ => φ x / (x : ℂ)) (Iic (-ε)) :=
    (hφi.norm.const_mul ε⁻¹).integrableOn.mono' hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun x hx => hb x (by
        rw [abs_of_nonpos (hx.trans (neg_nonpos.mpr hε.le))]
        exact le_neg_of_le_neg hx)))
  have h2 : IntegrableOn (fun x : ℝ => φ x / (x : ℂ)) (Ioi ε) :=
    (hφi.norm.const_mul ε⁻¹).integrableOn.mono' hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hb x
        ((le_of_lt hx).trans (le_abs_self x))))
  have h3 : IntegrableOn (fun x : ℝ => φ (-x) / ((-x : ℝ) : ℂ)) (Ioi ε) :=
    (hφi.comp_neg.norm.const_mul ε⁻¹).integrableOn.mono'
      (hm.comp measurable_neg).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hb (-x) (by
        rw [abs_neg]
        exact (le_of_lt hx).trans (le_abs_self x))))
  have h4 : {x : ℝ | ε ≤ |x|} = Iic (-ε) ∪ Ici ε := by
    ext x
    change ε ≤ |x| ↔ x ≤ -ε ∨ ε ≤ x
    rw [le_abs, or_comm, le_neg]
  have h5 : Disjoint (Iic (-ε)) (Ici ε) := by
    rw [Set.disjoint_left]
    intro x hx hx1
    have h6 : x ≤ -ε := hx
    have h7 : ε ≤ x := hx1
    linarith
  rw [h4, setIntegral_union h5 measurableSet_Ici h1
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr h2), integral_Ici_eq_integral_Ioi,
    ← integral_comp_neg_Ioi ε fun x : ℝ => φ x / (x : ℂ), ← integral_add h3 h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change φ (-x) / ((-x : ℝ) : ℂ) + φ x / (x : ℂ) = (φ x - φ (-x)) / x
  rw [Complex.ofReal_neg, div_neg]
  ring

/-- The principal value `pv 1/x` as a distribution on `ℝ`, by the formula
`⟨pv 1/x, φ⟩ = ∫_0^∞ (φ(x) - φ(-x)) / x dx`. -/
noncomputable def lcvxPV : LcvxDistribution (⊤ : TopologicalSpace.Opens ℝ) :=
  ⟨{ toFun := fun φ => ∫ x in Ioi 0, lcvxQ φ x
     map_add' := fun φ ψ => by
      rw [← integral_add (lcvxQ_integrable φ).integrableOn (lcvxQ_integrable ψ).integrableOn]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (φ x + ψ x - (φ (-x) + ψ (-x))) / (x : ℂ) =
        (φ x - φ (-x)) / x + (ψ x - ψ (-x)) / x
      ring
     map_smul' := fun c φ => by
      rw [RingHom.id_apply, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (c * φ x - c * φ (-x)) / (x : ℂ) = c * ((φ x - φ (-x)) / x)
      ring }, fun K hK _ => by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨2 * max R 0, 1, fun φ hφ => ?_⟩
    have h1 : tsupport φ ⊆ Icc (-(max R 0)) (max R 0) := fun x hx => abs_le.mp (by
      have h2 := hR (hφ hx)
      rw [mem_closedBall_zero_iff] at h2
      exact h2.trans (le_max_left _ _))
    have h0 : (0 : ℝ) ≤ max R 0 := le_max_right _ _
    exact (lcvxQ_bound h0 h1).trans
      (mul_le_mul_of_nonneg_left (lcvx_deriv_sup_le φ) (by positivity))⟩

theorem lcvxPV_apply (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) :
    lcvxPV.1 φ = ∫ x in Ioi (0 : ℝ), (φ x - φ (-x)) / x := rfl

/-- **Proposition (the principal value of 1/x).** Let `φ` be a test function on `ℝ` with support in
`[-R, R]`. The limit `⟨pv 1/x, φ⟩ = lim_{ε → 0} ∫_{|x| ≥ ε} φ(x)/x dx` exists, it equals
`∫_0^∞ (φ(x) - φ(-x))/x dx`, and its absolute value is at most `2R sup |φ'|`. So it defines a
distribution on `ℝ`.

In Lean: the distribution is `lcvxPV`. -/
@[book "prop:lcvx-principal-value"]
theorem lcvx_principal_value (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (h : tsupport φ ⊆ Icc (-R) R) :
    Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / x) (𝓝[>] 0) (𝓝 (lcvxPV.1 φ)) ∧
    lcvxPV.1 φ = ∫ x in Ioi (0 : ℝ), (φ x - φ (-x)) / x ∧
    ‖lcvxPV.1 φ‖ ≤ 2 * R * ⨆ x, ‖deriv φ x‖ := by
  refine ⟨?_, rfl, lcvxQ_bound hR h⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun ε : ℝ => 2 * (⨆ x, ‖deriv φ x‖) * ε) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => 2 * (⨆ x, ‖deriv φ x‖) * ε) (𝓝 0)
        (𝓝 (2 * (⨆ x, ‖deriv φ x‖) * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have h2 : ∫ x in Ioi 0, lcvxQ φ x =
      (∫ x in Ioc 0 ε, lcvxQ φ x) + ∫ x in Ioi ε, lcvxQ φ x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (lcvxQ_integrable φ).integrableOn (lcvxQ_integrable φ).integrableOn,
      Ioc_union_Ioi_eq_Ioi hε0.le]
  have h3 : lcvxPV.1 φ = ∫ x in Ioi 0, lcvxQ φ x := rfl
  rw [lcvx_cut hε0, h3, h2, sub_add_cancel_right, norm_neg]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    fun x _ => lcvxQ_le φ x).trans_eq ?_
  rw [Real.volume_real_Ioc_of_le hε0.le, sub_zero]

/-! ### A distribution of infinite order -/

private theorem lcvx_iter_zero {f : ℝ → ℂ} {x : ℝ} (hx : x ∉ tsupport f) (k : ℕ) :
    iteratedDeriv k f x = 0 := by
  have h1 : iteratedFDeriv ℝ k f x = 0 := by
    by_contra h
    exact hx (support_iteratedFDeriv_subset k h)
  rw [iteratedDeriv_eq_iteratedFDeriv, h1]
  rfl

private theorem lcvx_inf_sum (φ : 𝓣) {M : ℕ} (hM : tsupport φ ⊆ Icc (-(M : ℝ)) M) :
    HasSum (fun k : ℕ => iteratedDeriv (k + 1) φ (k + 1))
      (∑ k ∈ Finset.range M, iteratedDeriv (k + 1) φ (k + 1)) := by
  refine hasSum_sum_of_ne_finset_zero fun k hk => lcvx_iter_zero (fun h => ?_) _
  have h1 := (hM h).2
  rw [Finset.mem_range, not_lt] at hk
  have h2 : (M : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private theorem lcvx_inf_radius {K : Set ℝ} (hK : IsCompact K) :
    ∃ M : ℕ, K ⊆ Icc (-(M : ℝ)) M := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_nat_ge R
  refine ⟨M, fun x hx => abs_le.mp ?_⟩
  have h2 := hR hx
  rw [mem_closedBall_zero_iff] at h2
  exact h2.trans hM

/-- The distribution `⟨u, φ⟩ = ∑_{k ≥ 1} φ^{(k)}(k)` on `ℝ`. -/
noncomputable def lcvxInf : LcvxDistribution (⊤ : TopologicalSpace.Opens ℝ) :=
  ⟨{ toFun := fun φ => ∑' k : ℕ, iteratedDeriv (k + 1) φ (k + 1)
     map_add' := fun φ ψ => by
      obtain ⟨M, hM⟩ := lcvx_inf_radius φ.hasCompactSupport.isCompact
      obtain ⟨N, hN⟩ := lcvx_inf_radius ψ.hasCompactSupport.isCompact
      rw [← (lcvx_inf_sum φ hM).summable.tsum_add (lcvx_inf_sum ψ hN).summable]
      refine tsum_congr fun k => ?_
      exact iteratedDeriv_add (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
        (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
     map_smul' := fun c φ => by
      rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      exact iteratedDeriv_const_smul_field c φ }, fun K hK _ => by
    obtain ⟨M, hM⟩ := lcvx_inf_radius hK
    refine ⟨M, M, fun φ hφ => ?_⟩
    change ‖∑' k : ℕ, iteratedDeriv (k + 1) φ (k + 1)‖ ≤ _
    rw [(lcvx_inf_sum φ (hφ.trans hM)).tsum_eq]
    refine (norm_sum_le_of_le _ fun k hk => ?_ : _ ≤ ∑ _k ∈ Finset.range M, lcvxNorm M φ).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact lcvx_le_norm φ (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) _⟩

private theorem lcvx_eq_zero_of_iter {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (k : ℕ) (h : ∀ x, iteratedDeriv k f x = 0) : ∀ x, f x = 0 := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero] at h
    exact h
  | succ k ih =>
    refine ih fun x => ?_
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).mp hc.isCompact.ne_univ
    rw [iteratedDeriv_succ] at h
    rw [is_const_of_deriv_eq_zero (hf.differentiable_iteratedDeriv k
      (by exact_mod_cast WithTop.coe_lt_top _)) h x y]
    exact lcvx_iter_zero hy k

private theorem lcvx_iter_scale {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c r a x₀ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => c • f (r * (x - a) + x₀)) =
      fun x => (c * r ^ k) • iteratedDeriv k f (r * (x - a) + x₀) := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero, iteratedDeriv_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have h1 : HasDerivAt (fun x : ℝ => r * (x - a) + x₀) r x := by
      have h2 := (((hasDerivAt_id x).sub_const a).const_mul r).add_const x₀
      rwa [mul_one] at h2
    have h2 := (hf.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
      (r * (x - a) + x₀)).hasDerivAt
    have h3 := (h2.scomp x h1).const_smul (c * r ^ k)
    rw [smul_smul, mul_assoc, ← pow_succ] at h3
    exact h3.deriv

/-- **Proposition (distributions of order 0 and of infinite order), part 2.** The distribution
`⟨u, φ⟩ = ∑_{k ≥ 1} φ^{(k)}(k)` on `ℝ` has infinite order.

In Lean: the terms of the sum are numbered from `0`, and the statement says that no `N` is a bound
for the order. -/
@[book "prop:lcvx-order"]
theorem lcvx_order_infinite :
    (∀ φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ),
      HasSum (fun k : ℕ => iteratedDeriv (k + 1) φ (k + 1)) (lcvxInf.1 φ)) ∧
    ¬ ∃ N, LcvxOrderLE lcvxInf.1 N := by
  constructor
  · intro φ
    obtain ⟨M, hM⟩ := lcvx_inf_radius φ.hasCompactSupport.isCompact
    exact (lcvx_inf_sum φ hM).summable.hasSum
  rintro ⟨N, hN⟩
  set a : ℝ := N + 1 with ha
  obtain ⟨C, hC⟩ := hN (Metric.closedBall a (1 / 2)) (isCompact_closedBall _ _) (subset_univ _)
  obtain ⟨χ, hχ, hχc, hχs, -, -, V, -, h0V, hχV⟩ := lcvx_cutoff
    (Ω := (⟨Metric.ball (0 : ℝ) (1 / 2), Metric.isOpen_ball⟩ : TopologicalSpace.Opens ℝ))
    (isCompact_singleton (x := (0 : ℝ)))
    (singleton_subset_iff.mpr (Metric.mem_ball_self (by norm_num)))
  let f : ℝ → ℂ := fun x => (χ x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hχ
  have hfs : tsupport f ⊆ tsupport χ := closure_mono fun x hx h3 => hx (by
    change (χ x : ℂ) = 0
    rw [h3, Complex.ofReal_zero])
  have hfc : HasCompactSupport f := hχc.of_isClosed_subset (isClosed_tsupport _) hfs
  let F : 𝓣 := ⟨f, hf, hfc, subset_univ _⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, iteratedDeriv (N + 1) f x₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := lcvx_eq_zero_of_iter hf hfc (N + 1) h 0
    change (χ 0 : ℂ) = 0 at h1
    rw [hχV 0 (h0V rfl), Complex.ofReal_one] at h1
    exact one_ne_zero h1
  have hball : ∀ y ∈ tsupport f, |y| < 1 / 2 := fun y hy => by
    have h1 : y ∈ Metric.ball (0 : ℝ) (1 / 2) := hχs (hfs hy)
    rwa [mem_ball_zero_iff] at h1
  have hx1 : |x₀| < 1 / 2 := hball x₀ (by
    by_contra h
    exact hx₀ (lcvx_iter_zero h _))
  set D := ‖iteratedDeriv (N + 1) f x₀‖ with hD
  have hD0 : 0 < D := norm_pos_iff.mpr hx₀
  set B := |C| * lcvxNorm N F with hB
  have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg C) (lcvx_norm_nonneg N F)
  set r : ℝ := 2 + B / D with hr
  have hr2 : 2 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 < r := by linarith
  let g : ℝ → ℂ := fun x => (r ^ N)⁻¹ • f (r * (x - a) + x₀)
  have hg : ContDiff ℝ ∞ g :=
    (hf.comp (f := fun x : ℝ => r * (x - a) + x₀) (by fun_prop)).const_smul (r ^ N)⁻¹
  have hgs : tsupport g ⊆ Metric.closedBall a (1 / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have h1 : r * (x - a) + x₀ ∈ tsupport f := by
      by_contra h
      refine hx ?_
      change (r ^ N)⁻¹ • f (r * (x - a) + x₀) = 0
      rw [image_eq_zero_of_notMem_tsupport h, smul_zero]
    have h2 := abs_lt.mp (hball _ h1)
    have h3 := abs_lt.mp hx1
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor
    · by_contra h4
      push Not at h4
      nlinarith
    · by_contra h4
      push Not at h4
      nlinarith
  let G : 𝓣 := ⟨g, hg,
    (isCompact_closedBall a (1 / 2)).of_isClosed_subset (isClosed_tsupport _) hgs, subset_univ _⟩
  have hiter : ∀ k, iteratedDeriv k g =
      fun x => ((r ^ N)⁻¹ * r ^ k) • iteratedDeriv k f (r * (x - a) + x₀) :=
    lcvx_iter_scale hf _ r a x₀
  have h1 : lcvxNorm N G ≤ lcvxNorm N F := by
    refine lcvx_norm_le G fun i hi x => ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv i g x‖ ≤ _
    rw [hiter, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : (r ^ N)⁻¹ * r ^ i ≤ 1 := by
      rw [inv_mul_le_one₀ (by positivity)]
      exact pow_le_pow_right₀ (by linarith) hi
    have h3 : ‖iteratedDeriv i f (r * (x - a) + x₀)‖ ≤ lcvxNorm N F := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact lcvx_le_norm F hi _
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h3
  have h2 : lcvxInf.1 G = r • iteratedDeriv (N + 1) f x₀ := by
    change ∑' k : ℕ, iteratedDeriv (k + 1) g (k + 1) = _
    rw [tsum_eq_single N fun j hj => lcvx_iter_zero (fun h => ?_) _, hiter]
    · change ((r ^ N)⁻¹ * r ^ (N + 1)) • iteratedDeriv (N + 1) f (r * (a - a) + x₀) = _
      rw [sub_self, mul_zero, zero_add, pow_succ, inv_mul_cancel_left₀ (by positivity)]
    · have h3 := hgs h
      rw [Metric.mem_closedBall, Real.dist_eq, ha, add_sub_add_right_eq_sub, abs_le] at h3
      rcases lt_or_gt_of_ne hj with h4 | h4
      · have h5 : (j : ℝ) + 1 ≤ N := by exact_mod_cast h4
        linarith [h3.1]
      · have h5 : (N : ℝ) + 1 ≤ j := by exact_mod_cast h4
        linarith [h3.2]
  have h3 := hC G hgs
  rw [h2, norm_smul, Real.norm_of_nonneg hr0.le] at h3
  have h4 : C * lcvxNorm N G ≤ B :=
    mul_le_mul (le_abs_self C) h1 (lcvx_norm_nonneg N G) (abs_nonneg C)
  have h5 : r * D = 2 * D + B := by
    rw [hr, add_mul, div_mul_cancel₀ _ hD0.ne']
  linarith

/-! ### Three derivatives and two limits -/

private theorem lcvx_heaviside_integrable :
    LocallyIntegrable ((Ioi (0 : ℝ)).indicator fun _ => (1 : ℂ)) :=
  (locallyIntegrable_const 1).indicator measurableSet_Ioi

private theorem lcvx_sign_integrable :
    LocallyIntegrable fun x : ℝ => (((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ) := by
  have h1 : Measurable Real.sign := by
    change Measurable fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  refine (locallyIntegrable_const (1 : ℝ)).mono
    (Complex.measurable_ofReal.comp (h1.const_mul _)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖(((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ)‖ ≤ ‖(1 : ℝ)‖
  rw [Complex.norm_real, norm_mul, norm_one]
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

private theorem lcvx_log_integrable : LocallyIntegrable fun x : ℝ => (Real.log |x| : ℂ) := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
    (intervalIntegral.intervalIntegrable_log' (a := x - 1) (b := x + 1))
  refine (Integrable.ofReal (𝕜 := ℂ) h1).congr (Eventually.of_forall fun y => ?_)
  change ((Real.log y : ℝ) : ℂ) = ((Real.log |y| : ℝ) : ℂ)
  rw [Real.log_abs]

private theorem lcvx_abs_integrable :
    LocallyIntegrable fun x : ℝ => (((1 / 2 : ℝ) * |x| : ℝ) : ℂ) :=
  (Complex.continuous_ofReal.comp (continuous_const.mul continuous_abs)).locallyIntegrable

/-- The logarithm part: `∫ log|x| φ'(x) dx = -∫_0^∞ (φ(x) - φ(-x))/x dx`. -/
private theorem lcvx_log_parts (φ : 𝓣) :
    ∫ x : ℝ, (Real.log |x| : ℂ) * deriv φ x = -∫ x in Ioi 0, lcvxQ φ x := by
  obtain ⟨R, hR, h1⟩ := lcvx_radius φ
  have hi := lcvx_fun_integrable (lcvx_log_integrable.locallyIntegrableOn _) (μ := volume)
    (lcvxTestDir [(1 : ℝ)] φ)
  rw [lcvx_dir_one] at hi
  have hi' : Integrable fun x : ℝ => (Real.log |x| : ℂ) * deriv φ (-x) := by
    refine hi.comp_neg.congr (Eventually.of_forall fun x => ?_)
    change (Real.log |-x| : ℂ) * deriv φ (-x) = _
    rw [abs_neg]
  have h2 : ∫ x : ℝ, (Real.log |x| : ℂ) * deriv φ x =
      ∫ x in Ioi (0 : ℝ), (Real.log |x| : ℂ) * (deriv φ x + deriv φ (-x)) := by
    have h3 := integral_comp_neg_Ioi (0 : ℝ) fun x : ℝ => (Real.log |x| : ℂ) * deriv φ x
    rw [neg_zero] at h3
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn, ← h3,
      add_comm, ← integral_add hi.integrableOn (hi.comp_neg).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (Real.log |x| : ℂ) * deriv φ x + (Real.log |-x| : ℂ) * deriv φ (-x) = _
    rw [abs_neg]
    exact (mul_add _ _ _).symm
  let G : ℝ → ℂ := fun x => (Real.log |x| : ℂ) * (φ x - φ (-x))
  have hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt G
      (lcvxQ φ x + (Real.log |x| : ℂ) * (deriv φ x + deriv φ (-x))) x := by
    intro x hx
    have h3 : HasDerivAt (fun y : ℝ => (Real.log |y| : ℂ)) ((x⁻¹ : ℝ) : ℂ) x := by
      have h4 := (Real.hasDerivAt_log hx).ofReal_comp
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      change ((Real.log |y| : ℝ) : ℂ) = ((Real.log y : ℝ) : ℂ)
      rw [Real.log_abs]
    have h4 : HasDerivAt (fun y : ℝ => φ (-y)) (-deriv φ (-x)) x := by
      have h5 := (lcvx_hasDerivAt φ (-x)).scomp x (hasDerivAt_neg x)
      rwa [neg_one_smul] at h5
    refine (h3.mul ((lcvx_hasDerivAt φ x).sub h4)).congr_deriv ?_
    change ((x⁻¹ : ℝ) : ℂ) * (φ x - φ (-x)) + (Real.log |x| : ℂ) * (deriv φ x - -deriv φ (-x)) = _
    rw [lcvxQ, sub_neg_eq_add, Complex.ofReal_inv, div_eq_inv_mul]
  have hG0 : G 0 = 0 := by
    change (Real.log |(0 : ℝ)| : ℂ) * (φ 0 - φ (-0)) = 0
    rw [neg_zero, sub_self, mul_zero]
  have hGc : ContinuousAt G 0 := by
    rw [ContinuousAt, hG0]
    have h3 : Tendsto (fun x : ℝ => 2 * (⨆ y, ‖deriv φ y‖) * |x * Real.log x|) (𝓝 0) (𝓝 0) := by
      have h4 := (Real.continuous_mul_log.abs.const_mul (2 * ⨆ y, ‖deriv φ y‖)).tendsto 0
      rwa [zero_mul, abs_zero, mul_zero] at h4
    refine squeeze_zero_norm (fun x => ?_) h3
    change ‖((Real.log |x| : ℝ) : ℂ) * (φ x - φ (-x))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.log_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    refine (mul_le_mul_of_nonneg_right (lcvx_odd_le φ x) (abs_nonneg _)).trans_eq ?_
    ring
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact hGc
    · exact (hd x hx).continuousAt
  have hsi : Integrable fun x : ℝ => (Real.log |x| : ℂ) * (deriv φ x + deriv φ (-x)) :=
    (hi.add hi').congr (Eventually.of_forall fun x => (mul_add _ _ _).symm)
  have h3 : ∫ x in (0 : ℝ)..(R + 1), (lcvxQ φ x +
      (Real.log |x| : ℂ) * (deriv φ x + deriv φ (-x))) = G (R + 1) - G 0 :=
    integral_eq_of_hasDerivAt_off_countable_of_le G _ (by linarith)
      countable_empty hGcont.continuousOn (fun x hx => hd x hx.1.1.ne')
      ((lcvxQ_integrable φ).add hsi).intervalIntegrable
  have h4 : G (R + 1) = 0 := by
    change (Real.log |R + 1| : ℂ) * (φ (R + 1) - φ (-(R + 1))) = 0
    rw [lcvx_zero_of_abs h1 (by rw [abs_of_pos (by linarith)]; linarith),
      lcvx_zero_of_abs h1 (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), sub_self, mul_zero]
  have hdz : ∀ x : ℝ, R < |x| → deriv φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h =>
      hx.not_ge (abs_le.mpr (h1 (lcvxDir_tsupport [(1 : ℝ)] φ h)))
  have h5 : ∫ x in Ioi (0 : ℝ), (lcvxQ φ x +
      (Real.log |x| : ℂ) * (deriv φ x + deriv φ (-x))) = 0 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (R + 1) ⊆ Ioi 0) fun x hx => ?_,
      ← intervalIntegral.integral_of_le (by linarith), h3, h4, hG0, sub_zero]
    have h6 : R < |x| := by
      rw [abs_of_pos hx.1]
      by_contra h7
      exact hx.2 ⟨hx.1, by linarith⟩
    rw [lcvxQ_zero h1 h6, hdz x h6, hdz (-x) (by rwa [abs_neg]), add_zero, mul_zero, add_zero]
  rw [integral_add (lcvxQ_integrable φ).integrableOn hsi.integrableOn] at h5
  rw [h2]
  exact eq_neg_of_add_eq_zero_right h5

/-- **Proposition (three derivatives on the line).**

1. `H' = δ`, for the function `H` that is `1` for `x > 0` and `0` for `x ≤ 0`.
2. `(|x|/2)' = sign(x)/2` and `(|x|/2)'' = δ`.
3. `(log |x|)' = pv 1/x`.

In Lean: `[1]` is the first derivative and `[1, 1]` is the second derivative. -/
@[book "prop:lcvx-heaviside"]
theorem lcvx_heaviside :
    lcvxDistDir [(1 : ℝ)] (lcvxFun volume ((Ioi (0 : ℝ)).indicator fun _ => 1)
      (lcvx_heaviside_integrable.locallyIntegrableOn _)) = lcvxDelta ⊤ 0 ∧
    (lcvxDistDir [(1 : ℝ)] (lcvxFun (Ω := ⊤) volume (fun x : ℝ => (((1 / 2 : ℝ) * |x| : ℝ) : ℂ))
        (lcvx_abs_integrable.locallyIntegrableOn _)) =
      lcvxFun volume (fun x : ℝ => (((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ))
        (lcvx_sign_integrable.locallyIntegrableOn _) ∧
      lcvxDistDir [(1 : ℝ), 1] (lcvxFun volume (fun x : ℝ => (((1 / 2 : ℝ) * |x| : ℝ) : ℂ))
        (lcvx_abs_integrable.locallyIntegrableOn _)) = lcvxDelta ⊤ 0) ∧
    lcvxDistDir [(1 : ℝ)] (lcvxFun volume (fun x : ℝ => (Real.log |x| : ℂ))
      (lcvx_log_integrable.locallyIntegrableOn _)) = lcvxPV := by
  have hI : ∀ φ : 𝓣, ∫ x in Ioi (0 : ℝ), deriv φ x = -φ 0 := fun φ =>
    φ.hasCompactSupport.integral_Ioi_deriv_eq (lcvx_smooth_one φ) 0
  have hJ : ∀ φ : 𝓣, ∫ x in Iic (0 : ℝ), deriv φ x = φ 0 := fun φ =>
    φ.hasCompactSupport.integral_Iic_deriv_eq (lcvx_smooth_one φ) 0
  have hA : ∀ φ : 𝓣, ∫ x : ℝ, (((1 / 2 : ℝ) * |x| : ℝ) : ℂ) * deriv φ x =
      -∫ x : ℝ, (((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ) * φ x := by
    refine lcvx_by_parts (Complex.continuous_ofReal.comp (continuous_const.mul continuous_abs))
      (fun x hx => ?_) lcvx_sign_integrable
    refine HasDerivAt.ofReal_comp (f := fun x : ℝ => (1 / 2 : ℝ) * |x|)
      (HasDerivAt.const_mul (1 / 2 : ℝ) ?_)
    rcases lt_or_gt_of_ne hx with h | h
    · rw [Real.sign_of_neg h]
      exact hasDerivAt_abs_neg h
    · rw [Real.sign_of_pos h]
      exact hasDerivAt_abs_pos h
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · refine Subtype.ext (LinearMap.ext fun φ => ?_)
    rw [lcvxDelta_apply, lcvxDistDir_apply, lcvxFun_apply, lcvx_dir_one, List.length_singleton,
      pow_one, neg_one_mul]
    have h1 : ∀ x : ℝ, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℂ)) x * deriv φ x =
        (Ioi (0 : ℝ)).indicator (deriv φ) x := fun x => by
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    rw [integral_congr_ae (Eventually.of_forall h1), integral_indicator measurableSet_Ioi, hI,
      neg_neg]
  · refine Subtype.ext (LinearMap.ext fun φ => ?_)
    rw [lcvxDistDir_apply, lcvxFun_apply, lcvxFun_apply, lcvx_dir_one, List.length_singleton,
      pow_one, neg_one_mul, hA, neg_neg]
  · refine Subtype.ext (LinearMap.ext fun φ => ?_)
    have h1 : ⇑(lcvxTestDir [(1 : ℝ), 1] φ) = deriv (lcvxTestDir [(1 : ℝ)] φ) := rfl
    rw [lcvxDelta_apply, lcvxDistDir_apply, lcvxFun_apply, h1, hA, lcvx_dir_one]
    have hi := lcvx_fun_integrable (lcvx_sign_integrable.locallyIntegrableOn _) (μ := volume)
      (lcvxTestDir [(1 : ℝ)] φ)
    rw [lcvx_dir_one] at hi
    have h2 : ∫ x in Ioi (0 : ℝ), (((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ) * deriv φ x =
        (1 / 2) * -φ 0 := by
      rw [← hI, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      change (((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ) * deriv φ x = (1 / 2) * deriv φ x
      rw [Real.sign_of_pos hx]
      norm_num
    have h3 : ∫ x in Iic (0 : ℝ), (((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ) * deriv φ x =
        -(1 / 2) * φ 0 := by
      rw [← hJ, ← integral_const_mul, integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
      refine setIntegral_congr_fun measurableSet_Iio fun x hx => ?_
      change (((1 / 2 : ℝ) * Real.sign x : ℝ) : ℂ) * deriv φ x = -(1 / 2) * deriv φ x
      rw [Real.sign_of_neg hx]
      norm_num
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn, h2, h3]
    change (-1 : ℂ) ^ 2 * -(-(1 / 2) * φ 0 + 1 / 2 * -φ 0) = φ 0
    ring
  · refine Subtype.ext (LinearMap.ext fun φ => ?_)
    rw [lcvxDistDir_apply, lcvxFun_apply, lcvx_dir_one, List.length_singleton, pow_one,
      neg_one_mul, lcvx_log_parts, neg_neg]
    rfl

/-- The convergence `u_n → u` in `𝒟'(Ω)`: `⟨u_n, φ⟩ → ⟨u, φ⟩` for each test function `φ`. -/
def LcvxDistTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (u : ℕ → LcvxDistribution Ω) (u₀ : LcvxDistribution Ω) : Prop :=
  ∀ φ : 𝓓(Ω, ℂ), Tendsto (fun n => (u n).1 φ) atTop (𝓝 (u₀.1 φ))

private theorem lcvx_sin_integrable (n : ℕ) :
    LocallyIntegrable fun x : ℝ => (Real.sin (n * x) : ℂ) :=
  (Complex.continuous_ofReal.comp
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))).locallyIntegrable

private theorem lcvx_box_integrable (n : ℕ) :
    LocallyIntegrable ((Icc (0 : ℝ) (1 / n)).indicator fun _ => (n : ℂ)) :=
  (locallyIntegrable_const _).indicator measurableSet_Icc

/-- **Proposition (two limits).** On `ℝ`, as `n → ∞`:

1. `sin(n x) → 0` in `𝒟'(ℝ)`;
2. `n 1_{[0, 1/n]} → δ` in `𝒟'(ℝ)`. -/
@[book "prop:lcvx-limits"]
theorem lcvx_limits :
    LcvxDistTendsto (Ω := (⊤ : TopologicalSpace.Opens ℝ))
      (fun n => lcvxFun volume (fun x : ℝ => (Real.sin (n * x) : ℂ))
        ((lcvx_sin_integrable n).locallyIntegrableOn _)) 0 ∧
    LcvxDistTendsto (Ω := (⊤ : TopologicalSpace.Opens ℝ))
      (fun n => lcvxFun volume ((Icc (0 : ℝ) (1 / n)).indicator fun _ => (n : ℂ))
        ((lcvx_box_integrable n).locallyIntegrableOn _)) (lcvxDelta ⊤ 0) := by
  constructor
  · intro φ
    change Tendsto (fun n : ℕ => ∫ x : ℝ, (Real.sin (n * x) : ℂ) * φ x) atTop (𝓝 0)
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (∫ x, ‖deriv φ x‖))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := lcvx_by_parts (F := fun x : ℝ => ((-(Real.cos (n * x) / n) : ℝ) : ℂ))
      (f := fun x : ℝ => (Real.sin (n * x) : ℂ)) (Complex.continuous_ofReal.comp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const _).neg)
      (fun x _ => by
        refine HasDerivAt.ofReal_comp (f := fun x : ℝ => -(Real.cos (n * x) / n)) ?_
        have h2 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
          have h3 := (hasDerivAt_id x).const_mul (n : ℝ)
          rwa [mul_one] at h3
        have h3 := (h2.cos.div_const (n : ℝ)).neg
        rwa [neg_mul, neg_div, neg_neg, mul_div_cancel_right₀ _ hn0.ne'] at h3)
      (lcvx_sin_integrable n) φ
    rw [← neg_eq_iff_eq_neg] at h1
    rw [← h1, norm_neg]
    have hi : Integrable fun x => ‖deriv φ x‖ :=
      ((lcvx_deriv_continuous φ).integrable_of_hasCompactSupport
        (lcvxTestDir [(1 : ℝ)] φ).hasCompactSupport).norm
    refine (norm_integral_le_of_norm_le (hi.div_const (n : ℝ))
      (Eventually.of_forall fun x => ?_)).trans_eq (integral_div _ _)
    rw [norm_mul, Complex.norm_real, norm_neg, norm_div, Real.norm_of_nonneg hn0.le,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) hn0.le
  · intro φ
    rw [lcvxDelta_apply]
    have h1 : HasDerivAt (fun u : ℝ => ∫ x in (0 : ℝ)..u, φ x) (φ 0) 0 :=
      (φ.continuous.integral_hasStrictDerivAt 0 0).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at h1
    have h2 : Tendsto (fun n : ℕ => (1 / (n : ℝ))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact (one_div_pos.mpr hn0).ne'
    refine (h1.comp h2).congr fun n => ?_
    change (1 / (n : ℝ))⁻¹ • ((∫ x in (0 : ℝ)..(0 + 1 / n), φ x) - ∫ x in (0 : ℝ)..0, φ x) =
      ∫ x, (Icc (0 : ℝ) (1 / n)).indicator (fun _ => (n : ℂ)) x * φ x
    have h3 : ∀ x : ℝ, (Icc (0 : ℝ) (1 / n)).indicator (fun _ => (n : ℂ)) x * φ x =
        (Icc (0 : ℝ) (1 / n)).indicator (fun x => (n : ℂ) * φ x) x := fun x => by
      by_cases hx : x ∈ Icc (0 : ℝ) (1 / n)
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    rw [integral_congr_ae (Eventually.of_forall h3), integral_indicator measurableSet_Icc,
      integral_const_mul, integral_Icc_eq_integral_Ioc, zero_add, intervalIntegral.integral_same,
      sub_zero, one_div, inv_inv, intervalIntegral.integral_of_le (by positivity),
      Complex.real_smul, Complex.ofReal_natCast]

end Line

end Math3.N7
