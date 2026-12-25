/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Math3.Core

/-!
# N3 Chapter 10: The Arzelà-Ascoli Theorem

The statements of Chapter 10 of N3 Real Analysis. A family of maps is a map `F : ι → X → Y`.
Mathlib writes `EquicontinuousAt F x₀`, `Equicontinuous F` and `UniformEquicontinuous F`, and a
compact operator is `IsCompactOperator T`.

These statements are not stated here: `lem:asc-closure`, `prop:asc-diagonal`,
`lem:asc-dense-convergence`, the theorem of Peano and the Euler polygons (`lem:asc-euler-polygons`,
`thm:asc-peano`, `cor:asc-euler-convergence`), `thm:asc-integral-operator`, `prop:asc-c0-compact`,
and the shortest curves (`lem:asc-length-lsc`, `thm:asc-shortest-curve`).
-/

namespace Math3.N3

open Filter Topology Metric Set
open scoped BoundedContinuousFunction

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-! ### Equicontinuity -/

/-- The family `𝓕` is equicontinuous at the point `x₀ ∈ X` when for each `ε > 0` there is a
`δ > 0` such that `d(f(x), f(x₀)) < ε` for all `f ∈ 𝓕` and all `x ∈ X` with `d(x, x₀) < δ`. -/
@[book "def:asc-equicontinuous-at"]
def IsEquicontinuousAtBook {ι : Type*} (F : ι → X → Y) (x₀ : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ i x, dist x x₀ < δ → dist (F i x) (F i x₀) < ε

/-- Equicontinuity at a point in the sense of the book is `EquicontinuousAt` of Mathlib. -/
theorem isEquicontinuousAtBook_iff {ι : Type*} (F : ι → X → Y) (x₀ : X) :
    IsEquicontinuousAtBook F x₀ ↔ EquicontinuousAt F x₀ := by
  rw [Metric.equicontinuousAt_iff]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ =>
    ⟨fun h x hx i => ?_, fun h i x hx => ?_⟩
  · rw [dist_comm]
    exact h i x hx
  · rw [dist_comm]
    exact h x hx i

/-- The family `𝓕` is an equicontinuous family when it is equicontinuous at each point of `X`. -/
@[book "def:asc-equicontinuous"]
def IsEquicontinuousBook {ι : Type*} (F : ι → X → Y) : Prop :=
  ∀ x₀, IsEquicontinuousAtBook F x₀

/-- An equicontinuous family in the sense of the book is `Equicontinuous` of Mathlib. -/
theorem isEquicontinuousBook_iff {ι : Type*} (F : ι → X → Y) :
    IsEquicontinuousBook F ↔ Equicontinuous F :=
  forall_congr' fun x₀ => isEquicontinuousAtBook_iff F x₀

/-- The family `𝓕` is uniformly equicontinuous when for each `ε > 0` there is a `δ > 0` such that
`d(f(x), f(x')) < ε` for all `f ∈ 𝓕` and all `x, x' ∈ X` with `d(x, x') < δ`. -/
@[book "def:asc-uniformly-equicontinuous"]
def IsUniformlyEquicontinuousBook {ι : Type*} (F : ι → X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ i x x', dist x x' < δ → dist (F i x) (F i x') < ε

/-- Uniform equicontinuity in the sense of the book is `UniformEquicontinuous` of Mathlib. -/
theorem isUniformlyEquicontinuousBook_iff {ι : Type*} (F : ι → X → Y) :
    IsUniformlyEquicontinuousBook F ↔ UniformEquicontinuous F := by
  rw [Metric.uniformEquicontinuous_iff]
  exact forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ =>
    ⟨fun h x y hxy i => h i x y hxy, fun h i x y hxy => h x y hxy i⟩

/-- Let `L ≥ 0`, and let each map `f ∈ 𝓕` satisfy `d(f(x), f(x')) ≤ L d(x, x')` for all
`x, x' ∈ X`. Then `𝓕` is uniformly equicontinuous.

In Lean: the first part.

Partial: The case of differentiable functions on an interval with `|f'| ≤ L` is left out. -/
@[book "prop:asc-lipschitz-family"]
theorem lipschitz_family {ι : Type*} (F : ι → X → Y) (K : NNReal)
    (h : ∀ i, LipschitzWith K (F i)) : UniformEquicontinuous F :=
  LipschitzWith.uniformEquicontinuous F K h

/-- Let `K` be a compact metric space, and let `𝓕` be an equicontinuous family of maps `K → Y`.
Then `𝓕` is uniformly equicontinuous. -/
@[book "thm:asc-uniform-equicontinuity"]
theorem uniform_equicontinuity [CompactSpace X] {ι : Type*} {F : ι → X → Y}
    (h : Equicontinuous F) : UniformEquicontinuous F :=
  CompactSpace.uniformEquicontinuous_of_equicontinuous h

/-! ### Bounded families -/

/-- A family `𝓕` of real functions on a set `X` is pointwise bounded when
`sup_{f ∈ 𝓕} |f(x)| < ∞` for each `x ∈ X`. -/
@[book "def:asc-pointwise-bounded"]
def IsPointwiseBounded {ι S : Type*} (F : ι → S → ℝ) : Prop :=
  ∀ x, ∃ C, ∀ i, |F i x| ≤ C

/-- A family `𝓕` of real functions on a set `X` is uniformly bounded when
`sup_{f ∈ 𝓕} sup_{x ∈ X} |f(x)| < ∞`. -/
@[book "def:asc-pointwise-bounded"]
def IsUniformlyBounded {ι S : Type*} (F : ι → S → ℝ) : Prop :=
  ∃ C, ∀ i x, |F i x| ≤ C

/-- Let `𝓕 ⊆ C(K)` be equicontinuous and pointwise bounded. Then `𝓕` is uniformly bounded. -/
@[book "prop:asc-uniform-bound"]
theorem uniform_bound [CompactSpace X] {ι : Type*} (F : ι → X → ℝ) (he : Equicontinuous F)
    (hb : IsPointwiseBounded F) : IsUniformlyBounded F := by
  choose C hC using hb
  have hU : ∀ x ∈ (univ : Set X), {y | ∀ i, dist (F i x) (F i y) < 1} ∈ 𝓝 x := fun x _ =>
    Metric.equicontinuousAt_iff_right.1 (he x) 1 one_pos
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ hU
  refine ⟨∑ x ∈ t, (|C x| + 1), fun i y => ?_⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  have h1 : dist (F i x) (F i y) < 1 := hy i
  rw [Real.dist_eq] at h1
  have h2 := abs_sub_abs_le_abs_sub (F i y) (F i x)
  rw [abs_sub_comm (F i y)] at h2
  have h3 : |C x| + 1 ≤ ∑ x ∈ t, (|C x| + 1) :=
    Finset.single_le_sum (f := fun x => |C x| + 1) (fun _ _ => by positivity) hx
  linarith [hC x i, le_abs_self (C x)]

/-! ### Relatively compact sets -/

/-- A subset `A` of a metric space `X` is relatively compact in `X` when its closure is
compact. -/
@[book "def:asc-relatively-compact"]
def IsRelativelyCompact (A : Set X) : Prop :=
  IsCompact (closure A)

/-- If each sequence in `A` has a subsequence that converges in `X`, then `A` is relatively
compact. -/
theorem isRelativelyCompact_of_seq (A : Set X) (h : ∀ u : ℕ → X, (∀ n, u n ∈ A) →
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)) :
    IsRelativelyCompact A := by
  refine IsSeqCompact.isCompact fun v hv => ?_
  have hu : ∀ n : ℕ, ∃ b ∈ A, dist (v n) b < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_iff.1 (hv n) _ Nat.one_div_pos_of_nat
  choose u huA hud using hu
  obtain ⟨a, φ, hφ, ha⟩ := h u huA
  have h0 : Tendsto (fun n => dist (u (φ n)) (v (φ n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    rw [dist_comm]
    exact (hud (φ n)).le
  have h1 : Tendsto (v ∘ φ) atTop (𝓝 a) := (tendsto_iff_of_dist h0).1 ha
  exact ⟨a, mem_closure_of_tendsto ha (Eventually.of_forall fun n => huA (φ n)), φ, hφ, h1⟩

/-- Let `A` be a subset of a metric space `X`.
1. The set `A` is relatively compact exactly when each sequence in `A` has a subsequence that
   converges in `X`.
2. If `X` is complete, then `A` is relatively compact exactly when it is totally bounded.

In Lean: the limit in part 1 need not lie in `A`. -/
@[book "prop:asc-relatively-compact"]
theorem relatively_compact (A : Set X) :
    (IsRelativelyCompact A ↔ ∀ u : ℕ → X, (∀ n, u n ∈ A) →
      ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)) ∧
    (CompleteSpace X → (IsRelativelyCompact A ↔ TotallyBounded A)) := by
  refine ⟨⟨fun hA u hu => ?_, isRelativelyCompact_of_seq A⟩, fun _ =>
    ⟨fun hA => hA.totallyBounded.subset subset_closure,
    fun hA => hA.closure.isCompact_of_isClosed isClosed_closure⟩⟩
  obtain ⟨a, -, φ, hφ, h⟩ := hA.isSeqCompact fun n => subset_closure (hu n)
  exact ⟨a, φ, hφ, h⟩

/-! ### The theorem of Arzelà and Ascoli -/

/-- **The theorem of Arzelà and Ascoli.** Let `K` be a compact metric space and `𝓕 ⊆ C(K)`. The
following are equivalent.
1. `𝓕` is relatively compact in `C(K)`.
2. `𝓕` is bounded and equicontinuous.
3. `𝓕` is pointwise bounded and equicontinuous.

In Lean: the step from 2 to 1, for bounded continuous functions on `K`.

Partial: The step from 3 to 2 and the converse, that a relatively compact set is bounded and
equicontinuous, are left out. -/
@[book "thm:asc-arzela-ascoli"]
theorem arzela_ascoli [CompactSpace X] (A : Set (X →ᵇ ℝ)) (hb : Bornology.IsBounded A)
    (he : Equicontinuous ((↑) : A → X → ℝ)) : IsCompact (closure A) := by
  obtain ⟨C, hC⟩ := (isBounded_iff_subset_closedBall 0).1 hb
  refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) C) (isCompact_closedBall 0 C)
    A (fun f x hf => ?_) he
  have h := hC hf
  rw [mem_closedBall, dist_zero_right] at h ⊢
  exact (f.norm_coe_le_norm x).trans h

/-! ### Compact operators -/

section Operators

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Let `V` and `W` be normed spaces, and let `B` be the closed unit ball of `V`. A linear map
`T : V → W` is a compact operator when the set `T(B)` is relatively compact in `W`. -/
@[book "def:asc-compact-operator"]
def IsCompactOperatorBook (T : V →ₗ[ℝ] W) : Prop :=
  IsCompact (closure (T '' closedBall 0 1))

/-- Let `V` be a normed space, and let `W` be a Banach space. Let `T_n : V → W` be compact
operators, and let `T ∈ L(V, W)` with `‖T_n - T‖ → 0`. Then `T` is compact.

In Lean: with `IsCompactOperator` of Mathlib. -/
@[book "prop:asc-compact-limit"]
theorem compact_limit [CompleteSpace W] (T : ℕ → V →L[ℝ] W) (S : V →L[ℝ] W)
    (hT : ∀ n, IsCompactOperator (T n)) (h : Tendsto T atTop (𝓝 S)) : IsCompactOperator S :=
  isClosed_setOfPred_isCompactOperator.mem_of_tendsto h (Eventually.of_forall hT)

end Operators

end Math3.N3
