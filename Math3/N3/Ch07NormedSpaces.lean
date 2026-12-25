/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Dini
import Math3.Core

/-!
# N3 Chapter 7: Normed Spaces

The statements of Chapter 7 of N3 Real Analysis. A normed space is a `NormedAddCommGroup` with a
`NormedSpace ℝ`, uniform convergence is `TendstoUniformly`, a Banach space is a normed space with
`CompleteSpace`, and the bounded linear maps from `V` to `W` are the continuous linear maps
`V →L[ℝ] W`, with the operator norm `‖T‖`.

These statements are not stated here: `prop:nsp-integral-limit`, since Mathlib has no Riemann
integral; `prop:nsp-derivative-limit` on the space `C^1[a, b]`; and `prop:nsp-norms-equivalent`,
since a norm of Mathlib is an instance on a type, so a type has one norm at a time. Its
consequences are in `finite_dim`.
-/

namespace Math3.N3

open Filter Topology Metric Set
open scoped BoundedContinuousFunction ENNReal

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-! ### Normed spaces -/

/-- A norm on a real vector space `V` is a function `x ↦ ‖x‖` from `V` to `ℝ` with these three
properties, for all `x, y ∈ V` and `c ∈ ℝ`:
1. `‖x‖ ≥ 0`, and `‖x‖ = 0` only for `x = 0`;
2. `‖c x‖ = |c| ‖x‖`;
3. `‖x + y‖ ≤ ‖x‖ + ‖y‖`.

A vector space with a norm is a normed space. -/
@[book "def:nsp-normed-space"]
def IsNormOn {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 → x = 0) ∧ (∀ (c : ℝ) x, N (c • x) = |c| * N x) ∧
    ∀ x y, N (x + y) ≤ N x + N y

/-- The norm of a normed space of Mathlib is a norm in the sense of the book. -/
theorem isNormOn_norm : IsNormOn (fun x : V => ‖x‖) :=
  ⟨norm_nonneg, fun _ => norm_eq_zero.mp, fun c x => by
    change ‖c • x‖ = |c| * ‖x‖; rw [norm_smul, Real.norm_eq_abs],
    norm_add_le⟩

/-- Let `V` be a normed space. Then `d(x, y) = ‖x - y‖` is a metric on `V`. For all `x, y, z ∈ V`
and `c ∈ ℝ`, `d(x + z, y + z) = d(x, y)`, `d(cx, cy) = |c| d(x, y)` and
`|‖x‖ - ‖y‖| ≤ ‖x - y‖`. -/
@[book "prop:nsp-norm-metric"]
theorem norm_metric (x y z : V) (c : ℝ) :
    dist x y = ‖x - y‖ ∧ dist (x + z) (y + z) = dist x y ∧
      dist (c • x) (c • y) = |c| * dist x y ∧ |‖x‖ - ‖y‖| ≤ ‖x - y‖ :=
  ⟨dist_eq_norm x y, dist_add_right x y z, by rw [dist_smul₀, Real.norm_eq_abs],
    abs_norm_sub_norm_le x y⟩

/-- Let `V` be a normed space. If `x_n → x` and `y_n → y` in `V`, and `c_n → c` in `ℝ`, then
`x_n + y_n → x + y` and `c_n x_n → c x`. The closure of a subspace of `V` is a subspace. -/
@[book "prop:nsp-operations"]
theorem operations {x y : ℕ → V} {c : ℕ → ℝ} {a b : V} {k : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 k))
    (S : Submodule ℝ V) :
    Tendsto (fun n => x n + y n) atTop (𝓝 (a + b)) ∧
      Tendsto (fun n => c n • x n) atTop (𝓝 (k • a)) ∧
      ∃ T : Submodule ℝ V, (T : Set V) = closure S :=
  ⟨hx.add hy, hc.smul hx, S.topologicalClosure, S.topologicalClosure_coe⟩

/-- Two norms `‖·‖` and `‖·‖'` on a vector space `V` are equivalent norms when there are constants
`a, b > 0` with `a ‖x‖ ≤ ‖x‖' ≤ b ‖x‖` for all `x ∈ V`. -/
@[book "def:nsp-equivalent-norms"]
def AreEquivalentNorms {E : Type*} (N N' : E → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, a * N x ≤ N' x ∧ N' x ≤ b * N x

/-! ### Uniform convergence -/

/-- Let `X` be a set, let `(Y, d)` be a metric space, and let `f_n, f : X → Y`. The sequence
`(f_n)` converges uniformly to `f` on `X` when for each `ε > 0` there is an `N` such that
`d(f_n(x), f(x)) < ε` for all `n ≥ N` and all `x ∈ X`. -/
@[book "def:nsp-uniform-convergence"]
def ConvergesUniformly {α Y : Type*} [MetricSpace Y] (F : ℕ → α → Y) (f : α → Y) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (F n x) (f x) < ε

/-- The sequence `(f_n)` converges pointwise to `f` when `f_n(x) → f(x)` in `Y` for each `x`. -/
@[book "def:nsp-uniform-convergence"]
def ConvergesPointwise {α Y : Type*} [MetricSpace Y] (F : ℕ → α → Y) (f : α → Y) : Prop :=
  ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))

/-- Uniform convergence in the sense of the book is `TendstoUniformly` of Mathlib. -/
theorem convergesUniformly_iff {α Y : Type*} [MetricSpace Y] (F : ℕ → α → Y) (f : α → Y) :
    ConvergesUniformly F f ↔ TendstoUniformly F f atTop := by
  rw [Metric.tendstoUniformly_iff]
  refine forall₂_congr fun ε _ => ?_
  rw [eventually_atTop]
  exact ⟨fun ⟨N, h⟩ => ⟨N, fun n hn x => by rw [dist_comm]; exact h n hn x⟩,
    fun ⟨N, h⟩ => ⟨N, fun n hn x => by rw [dist_comm]; exact h n hn x⟩⟩

/-- Let `X` and `Y` be metric spaces, and let `f_n : X → Y` converge uniformly to `f`. If each
`f_n` is continuous at `a ∈ X`, then `f` is continuous at `a`. In particular, a uniform limit of
continuous maps is a continuous map. -/
@[book "thm:nsp-uniform-limit"]
theorem uniform_limit {X Y : Type*} [MetricSpace X] [MetricSpace Y] {F : ℕ → X → Y} {f : X → Y}
    (h : TendstoUniformly F f atTop) {a : X} :
    ((∀ n, ContinuousAt (F n) a) → ContinuousAt f a) ∧ ((∀ n, Continuous (F n)) → Continuous f) :=
  ⟨fun hc => continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => by
      obtain ⟨n, hn⟩ := (h u hu).exists
      exact ⟨univ, univ_mem, F n, hc n, fun y _ => hn y⟩,
    fun hc => h.continuous (Frequently.of_forall hc)⟩

/-- Let `X` be a set and `(Y, d)` a metric space. A sequence of maps `f_n : X → Y` is a uniformly
Cauchy sequence when for each `ε > 0` there is an `N` such that `d(f_n(x), f_m(x)) < ε` for all
`m, n ≥ N` and all `x ∈ X`. -/
@[book "def:nsp-uniformly-cauchy"]
def IsUniformlyCauchy {α Y : Type*} [MetricSpace Y] (F : ℕ → α → Y) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, dist (F n x) (F m x) < ε

/-- Let `X` be a set and `Y` a complete metric space. A sequence of maps `f_n : X → Y` converges
uniformly to some map exactly when it is uniformly Cauchy.

In Lean: a uniformly Cauchy sequence is `UniformCauchySeqOn F atTop univ`. -/
@[book "prop:nsp-uniformly-cauchy"]
theorem uniformly_cauchy {α Y : Type*} [MetricSpace Y] [CompleteSpace Y] (F : ℕ → α → Y) :
    (∃ f, TendstoUniformly F f atTop) ↔ UniformCauchySeqOn F atTop univ := by
  constructor
  · rintro ⟨f, hf⟩
    exact (tendstoUniformlyOn_univ.mpr hf).uniformCauchySeqOn
  · intro h
    choose f hf using fun x => cauchySeq_tendsto_of_complete (h.cauchySeq (mem_univ x))
    exact ⟨f, tendstoUniformlyOn_univ.mp (h.tendstoUniformlyOn_of_tendsto fun x _ => hf x)⟩

/-! ### Banach spaces -/

/-- A Banach space is a normed space that is complete for the metric `d(x, y) = ‖x - y‖`. -/
@[book "def:nsp-banach-space"]
def IsBanachSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  CompleteSpace V

/-- These normed spaces are Banach spaces:
1. the space `B(X)` of the bounded functions on a set `X`, with the sup norm;
2. the space `C_b(X)` of the bounded continuous functions on a metric space `X`, with the sup
   norm;
3. the space `C(K)` of the continuous functions on a compact metric space `K`, with the max norm;
4. the spaces `ℓ^∞`, `ℓ^2` and `ℓ^1`.

In Lean: in part 1 the set `S` has the discrete topology, so each bounded function is a bounded
continuous function `S →ᵇ ℝ`. The spaces `ℓ^p` are `lp (fun _ : ℕ => ℝ) p`. -/
@[book "thm:nsp-ck-banach"]
theorem ck_banach (S X K : Type*) [TopologicalSpace S] [DiscreteTopology S] [MetricSpace X]
    [MetricSpace K] [CompactSpace K] :
    CompleteSpace (S →ᵇ ℝ) ∧ CompleteSpace (X →ᵇ ℝ) ∧ CompleteSpace C(K, ℝ) ∧
      CompleteSpace (lp (fun _ : ℕ => ℝ) ∞) ∧ CompleteSpace (lp (fun _ : ℕ => ℝ) 2) ∧
      CompleteSpace (lp (fun _ : ℕ => ℝ) 1) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

omit [NormedSpace ℝ V] in
/-- A normed space `V` is a Banach space exactly when each absolutely convergent series in `V`
converges in `V`. The sum of an absolutely convergent series in a Banach space satisfies
`‖∑ x_k‖ ≤ ∑ ‖x_k‖`.

In Lean: the series converges when its partial sums converge. -/
@[book "thm:nsp-absolute-series"]
theorem absolute_series :
    (CompleteSpace V ↔ ∀ u : ℕ → V, Summable (‖u ·‖) →
      ∃ a, Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a)) ∧
    ∀ u : ℕ → V, Summable (‖u ·‖) → ‖∑' i, u i‖ ≤ ∑' i, ‖u i‖ := by
  refine ⟨⟨fun _ u hu => ⟨_, (hu.of_norm).hasSum.tendsto_sum_nat⟩,
    NormedAddCommGroup.completeSpace_of_summable_imp_tendsto⟩, fun u hu => ?_⟩
  exact norm_tsum_le_tsum_norm hu

/-- Let `X` be a set, let `u_k ∈ B(X)`, and let `M_k` be numbers with `‖u_k‖_∞ ≤ M_k` and `∑ M_k`
convergent. Then `∑ u_k` converges uniformly on `X` to a bounded function `f`, and
`‖f - ∑_{k ≤ n} u_k‖_∞ ≤ ∑_{k > n} M_k` for each `n`. If `X` is a metric space and each `u_k` is
continuous, then `f` is continuous.

In Lean: the uniform convergence and the continuity.

Partial: The bound `∑_{k > n} M_k` for the norm of the tail, and that the sum `f` is bounded, are
left out. -/
@[book "prop:nsp-m-test"]
theorem m_test {α : Type*} (u : ℕ → α → ℝ) (M : ℕ → ℝ) (hM : Summable M)
    (hu : ∀ k x, ‖u k x‖ ≤ M k) :
    TendstoUniformly (fun n x => ∑ k ∈ Finset.range n, u k x) (fun x => ∑' k, u k x) atTop ∧
      ∀ [TopologicalSpace α], (∀ k, Continuous (u k)) → Continuous fun x => ∑' k, u k x :=
  ⟨tendstoUniformly_tsum_nat hM hu, fun hc => continuous_tsum hc hM hu⟩

/-- Let `K` be a compact metric space, and let `f_n, f : K → ℝ` be continuous. If
`f_n(x) ≤ f_{n+1}(x)` for all `n` and `x`, and `f_n → f` pointwise, then `f_n → f` uniformly on
`K`. The same holds when `f_n(x) ≥ f_{n+1}(x)` for all `n` and `x`. -/
@[book "prop:nsp-dini"]
theorem dini {K : Type*} [MetricSpace K] [CompactSpace K] {F : ℕ → K → ℝ} {f : K → ℝ}
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    (Monotone F → TendstoUniformly F f atTop) ∧ (Antitone F → TendstoUniformly F f atTop) :=
  ⟨fun hm => hm.tendstoUniformly_of_forall_tendsto hF hf hlim,
    fun ha => ha.tendstoUniformly_of_forall_tendsto hF hf hlim⟩

/-! ### Bounded linear maps -/

/-- Let `V` and `W` be normed spaces. A linear map `T : V → W` is a bounded linear map when there
is a constant `M` with `‖Tx‖ ≤ M ‖x‖` for all `x ∈ V`. -/
@[book "def:nsp-bounded-operator"]
def IsBoundedLinear (T : V →ₗ[ℝ] W) : Prop :=
  ∃ M : ℝ, ∀ x, ‖T x‖ ≤ M * ‖x‖

/-- Let `V` and `W` be normed spaces. The bounded linear maps `V → W` form the space of bounded
linear maps `L(V, W)`. The operator norm of `T ∈ L(V, W)` is
`‖T‖ = sup {‖Tx‖ : x ∈ V, ‖x‖ ≤ 1}`.

In Lean: `L(V, W)` is `V →L[ℝ] W`. -/
@[book "def:nsp-operator-norm"]
noncomputable def operatorNorm (T : V →L[ℝ] W) : ℝ :=
  sSup ((fun x => ‖T x‖) '' closedBall 0 1)

/-- The operator norm of the book is the norm of `V →L[ℝ] W`. -/
theorem operatorNorm_eq (T : V →L[ℝ] W) : operatorNorm T = ‖T‖ :=
  T.sSup_unitClosedBall_eq_norm

/-- Let `V` and `W` be normed spaces.
1. For a linear map `T : V → W` these are equivalent: `T` is continuous at `0`; `T` is continuous;
   `T` is a Lipschitz map; `T` is bounded.
2. The space `L(V, W)` is a vector space, the operator norm is a norm on it, and
   `‖ST‖ ≤ ‖S‖ ‖T‖` for `T ∈ L(U, V)` and `S ∈ L(V, W)`.
3. If `W` is a Banach space, then so is `L(V, W)`.

In Lean: part 2 is the bound `‖ST‖ ≤ ‖S‖ ‖T‖`, since the vector space and the norm on
`V →L[ℝ] W` are instances of Mathlib. -/
@[book "thm:nsp-bounded-continuous"]
theorem bounded_continuous {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] :
    (∀ T : V →ₗ[ℝ] W, List.TFAE [ContinuousAt T 0, Continuous T, ∃ K, LipschitzWith K T,
      IsBoundedLinear T]) ∧
    (∀ (T : U →L[ℝ] V) (S : V →L[ℝ] W), ‖S.comp T‖ ≤ ‖S‖ * ‖T‖) ∧
    (CompleteSpace W → CompleteSpace (V →L[ℝ] W)) := by
  refine ⟨fun T => ?_, fun T S => S.opNorm_comp_le T, fun _ => inferInstance⟩
  tfae_have 1 → 2 := fun h => continuous_of_continuousAt_zero T h
  tfae_have 2 → 4 := fun h =>
    ⟨‖(⟨T, h⟩ : V →L[ℝ] W)‖, fun x => (⟨T, h⟩ : V →L[ℝ] W).le_opNorm x⟩
  tfae_have 4 → 3 := fun ⟨M, hM⟩ => ⟨_, AddMonoidHomClass.lipschitz_of_bound T M hM⟩
  tfae_have 3 → 1 := fun ⟨_, hK⟩ => hK.continuous.continuousAt
  tfae_finish

/-! ### Finite dimension -/

/-- Let `V` be a finite-dimensional normed space.
1. The space `V` is complete.
2. Each finite-dimensional subspace of a normed space `W` is a closed set of `W`.
3. Each linear map from `V` to a normed space is bounded.
4. A subset of `V` is compact exactly when it is closed and bounded.

In Lean: part 3 says that each linear map is continuous, which is the same by
`bounded_continuous`. -/
@[book "cor:nsp-finite-dim"]
theorem finite_dim [FiniteDimensional ℝ V] :
    CompleteSpace V ∧
      (∀ S : Submodule ℝ W, FiniteDimensional ℝ S → IsClosed (S : Set W)) ∧
      (∀ T : V →ₗ[ℝ] W, Continuous T) ∧
      ∀ s : Set V, IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  exact ⟨FiniteDimensional.completeSpace ℝ V, fun S _ => S.isClosed_of_finiteDimensional,
    fun T => T.continuous_of_finiteDimensional, fun _ => isCompact_iff_isClosed_bounded⟩

/-- Let `V` be a normed space, let `Y` be a closed subspace with `Y ≠ V`, and let `0 < θ < 1`.
Then there is an `x ∈ V` with `‖x‖ = 1` and `‖x - y‖ ≥ θ` for all `y ∈ Y`. -/
@[book "thm:nsp-riesz-lemma"]
theorem riesz {Y : Submodule ℝ V} (hY : IsClosed (Y : Set V)) (hne : Y ≠ ⊤) {θ : ℝ}
    (hθ : θ < 1) : ∃ x : V, ‖x‖ = 1 ∧ ∀ y ∈ Y, θ ≤ ‖x - y‖ := by
  have hex : ∃ x : V, x ∉ Y := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hne (eq_top_iff.mpr fun x _ => hc x)
  obtain ⟨x₀, hx₀, h⟩ := riesz_lemma hY hex hθ
  have hne0 : x₀ ≠ 0 := fun h0 => hx₀ (h0 ▸ Y.zero_mem)
  have hn : 0 < ‖x₀‖ := norm_pos_iff.mpr hne0
  refine ⟨‖x₀‖⁻¹ • x₀, norm_smul_inv_norm hne0, fun y hy => ?_⟩
  have key := h (‖x₀‖ • y) (Y.smul_mem _ hy)
  have hxy : ‖x₀‖⁻¹ • x₀ - y = ‖x₀‖⁻¹ • (x₀ - ‖x₀‖ • y) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  rw [hxy, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn]
  exact key

/-- The closed unit ball `{x ∈ V : ‖x‖ ≤ 1}` of a normed space `V` is compact exactly when `V` is
finite-dimensional. -/
@[book "cor:nsp-compact-ball"]
theorem compact_ball : IsCompact (closedBall (0 : V) 1) ↔ FiniteDimensional ℝ V := by
  refine ⟨FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos, fun _ => ?_⟩
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  exact ProperSpace.isCompact_closedBall 0 1

end Math3.N3
