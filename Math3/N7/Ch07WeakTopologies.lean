/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Math3.N7.Ch06LpDualsReflexivity

/-!
# N7 Chapter 7: The weak and weak-star topologies

The statements of Chapter 7 of N7 Functional Analysis. The weak topology of a normed space `X` is
`wtopWeak 𝕜 X`, and the weak-star topology of its dual is `wtopWeakStar 𝕜 X`. Both are given as
topologies on the type `X` or `StrongDual 𝕜 X` itself, next to the topology of the norm. So the
statements name the topology: `IsClosed[wtopWeak 𝕜 X] A` says that `A` is weakly closed. The lemmas
`wtopWeak_eq` and `wtopWeakStar_eq` give the link to the types `WeakSpace` and `WeakDual` of
Mathlib.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology Set

universe u v w

/-! ### The weak topology -/

section Weak

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Proposition (orthonormal sequences).** Let `(e_n)` be an orthonormal sequence in a Hilbert
space `H`.

1. `‖e_n - e_m‖ = √2` for `n ≠ m`, so no subsequence of `(e_n)` converges in norm.
2. `⟪e_n, y⟫ → 0` for each `y ∈ H`. So `f(e_n) → 0` for each `f ∈ H*`. -/
@[book "prop:wtop-orthonormal"]
theorem wtop_orthonormal {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {e : ℕ → H} (he : Orthonormal 𝕜 e) :
    (∀ n m, n ≠ m → ‖e n - e m‖ = √2) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ x, Tendsto (e ∘ φ) atTop (𝓝 x)) ∧
    (∀ y : H, Tendsto (fun n => inner 𝕜 (e n) y) atTop (𝓝 0)) ∧
    ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (e n)) atTop (𝓝 0) := by
  have h1 : ∀ n m, n ≠ m → ‖e n - e m‖ = √2 := by
    intro n m hnm
    have h2 := norm_sub_sq (𝕜 := 𝕜) (e n) (e m)
    rw [he.1 n, he.1 m, he.2 hnm, map_zero] at h2
    rw [← Real.sqrt_sq (norm_nonneg (e n - e m)), h2]
    norm_num
  have h3 : ∀ y : H, Tendsto (fun n => inner 𝕜 (e n) y) atTop (𝓝 0) := by
    intro y
    have h4 := (he.inner_products_summable y).tendsto_atTop_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at h5
    refine h5.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  refine ⟨h1, ?_, h3, fun f => ?_⟩
  · rintro φ hφ ⟨x, hx⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hx.cauchySeq 1 one_pos
    have h2 := hN (N + 1) N.le_succ
    rw [dist_eq_norm, Function.comp_apply, Function.comp_apply,
      h1 _ _ (hφ N.lt_succ_self).ne'] at h2
    have h4 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr one_le_two
    exact absurd h2 h4.not_gt
  · have h6 := (RCLike.continuous_conj (K := 𝕜)).tendsto 0 |>.comp
      (h3 ((InnerProductSpace.toDual 𝕜 H).symm f))
    rw [map_zero] at h6
    refine h6.congr fun n => ?_
    rw [Function.comp_apply, inner_conj_symm, InnerProductSpace.toDual_symm_apply]

variable (𝕜 X) in
/-- The **weak topology** of a normed space `X` is the initial topology of the family of all
`f ∈ X*`. It is the smallest topology on `X` for which each `f ∈ X*` is continuous. In Lean: a set
`A` is weakly open, closed or compact if `IsOpen[wtopWeak 𝕜 X] A`, `IsClosed[wtopWeak 𝕜 X] A` or
`@IsCompact X (wtopWeak 𝕜 X) A`. -/
@[book "def:wtop-weak", instance_reducible]
def wtopWeak : TopologicalSpace X :=
  ⨅ f : StrongDual 𝕜 X, TopologicalSpace.induced f inferInstance

variable (𝕜) in
/-- **Weak convergence** `x_n ⇀ x`: the convergence in the weak topology. In Lean: for functions on
any type with a filter, so also for nets. -/
@[book "def:wtop-weak"]
def WtopTendsto {ι : Type w} (x : ι → X) (l : Filter ι) (a : X) : Prop :=
  Tendsto x l (@nhds X (wtopWeak 𝕜 X) a)

/-- `x_n ⇀ x` exactly when `f(x_n) → f(x)` for each `f ∈ X*`. -/
theorem wtopTendsto_iff {ι : Type w} {x : ι → X} {l : Filter ι} {a : X} :
    WtopTendsto 𝕜 x l a ↔ ∀ f : StrongDual 𝕜 X, Tendsto (fun i => f (x i)) l (𝓝 (f a)) := by
  unfold WtopTendsto wtopWeak
  rw [nhds_iInf, tendsto_iInf]
  refine forall_congr' fun f => ?_
  rw [nhds_induced, tendsto_comap_iff]
  rfl

theorem wtop_continuous_weak (f : StrongDual 𝕜 X) : Continuous[wtopWeak 𝕜 X, inferInstance] f :=
  continuous_iInf_dom continuous_induced_dom

/-- The weak topology is coarser than the topology of the norm. -/
theorem wtop_norm_le_weak : (inferInstance : TopologicalSpace X) ≤ wtopWeak 𝕜 X :=
  le_iInf fun f => continuous_iff_le_induced.mp f.continuous

variable (𝕜 X) in
/-- The weak topology is the topology of the type `WeakSpace 𝕜 X` of Mathlib. -/
theorem wtopWeak_eq : wtopWeak 𝕜 X = (inferInstance : TopologicalSpace (WeakSpace 𝕜 X)) := by
  change _ = TopologicalSpace.induced (fun (x : X) (f : StrongDual 𝕜 X) => f x)
    (⨅ f : StrongDual 𝕜 X, TopologicalSpace.induced (fun g : StrongDual 𝕜 X → 𝕜 => g f)
      inferInstance)
  rw [induced_iInf]
  refine iInf_congr fun f => ?_
  rw [induced_compose]
  rfl

/-- **Proposition (weakly convergent sequences are bounded).** Let `X` be a normed space, and let
`x_n ⇀ x` in `X`.

1. The sequence `(x_n)` is bounded.
2. If `f_n, f ∈ X*` and `‖f_n - f‖ → 0`, then `f_n(x_n) → f(x)`. -/
@[book "prop:wtop-bounded"]
theorem wtop_bounded {x : ℕ → X} {a : X} (hx : WtopTendsto 𝕜 x atTop a) :
    (∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) ∧
    ∀ (F : ℕ → StrongDual 𝕜 X) (f : StrongDual 𝕜 X),
      Tendsto (fun n => ‖F n - f‖) atTop (𝓝 0) →
        Tendsto (fun n => F n (x n)) atTop (𝓝 (f a)) := by
  rw [wtopTendsto_iff] at hx
  have h1 : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M := by
    obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n => hahnJ 𝕜 X (x n)) fun f => by
      obtain ⟨C, hC⟩ := (hx f).norm.bddAbove_range
      exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
    refine ⟨M, fun n => ?_⟩
    rw [← (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map (x n)]
    exact hM n
  refine ⟨h1, fun F f hF => ?_⟩
  obtain ⟨M, hM⟩ := h1
  have h2 : Tendsto (fun n => (F n - f) (x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖F n - f‖ * M) (fun n => ?_) ?_
    · exact ((F n - f).le_opNorm (x n)).trans
        (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
    · simpa using hF.mul_const M
  have h3 := h2.add (hx f)
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  rw [sub_apply, sub_add_cancel]

variable (𝕜 X) in
/-- **Proposition (finite dimension).** If `X` is a finite-dimensional normed space, then the weak
topology of `X` is its norm topology. -/
@[book "prop:wtop-finite-dim"]
theorem wtop_finite_dim [FiniteDimensional 𝕜 X] :
    wtopWeak 𝕜 X = (inferInstance : TopologicalSpace X) := by
  refine le_antisymm ?_ wtop_norm_le_weak
  rw [wtopWeak_eq]
  have h1 : FiniteDimensional 𝕜 (WeakSpace 𝕜 X) := (toWeakSpace 𝕜 X).finiteDimensional
  have h2 : Continuous (toWeakSpace 𝕜 X).symm.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional _
  exact continuous_id_iff_le.mp h2

/-- In an infinite-dimensional space a weak neighbourhood of a point contains a line through it. -/
theorem wtop_line (hX : ¬ FiniteDimensional 𝕜 X) {U : Set X} {a : X}
    (hU : U ∈ @nhds X (wtopWeak 𝕜 X) a) : ∃ y : X, y ≠ 0 ∧ ∀ t : 𝕜, a + t • y ∈ U := by
  unfold wtopWeak at hU
  rw [nhds_iInf, mem_iInf] at hU
  obtain ⟨I, hI, V, hV, rfl⟩ := hU
  have hfin : Finite I := hI
  let Q : X →ₗ[𝕜] (I → 𝕜) := LinearMap.pi fun i => (i.1 : StrongDual 𝕜 X).toLinearMap
  have h1 : ¬ Function.Injective Q := fun h => hX (FiniteDimensional.of_injective Q h)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at h1
  push Not at h1
  obtain ⟨y, hy, hy0⟩ := h1
  refine ⟨y, hy0, fun t => mem_iInter.mpr fun i => ?_⟩
  have h2 := hV i
  rw [nhds_induced] at h2
  obtain ⟨W, hW, hWV⟩ := mem_comap.mp h2
  refine hWV ?_
  have h3 : (i.1 : StrongDual 𝕜 X) y = 0 := congrFun (LinearMap.mem_ker.mp hy) i
  change (i.1 : StrongDual 𝕜 X) (a + t • y) ∈ W
  rw [map_add, map_smul, h3, smul_zero, add_zero]
  exact mem_of_mem_nhds hW

/-- A closed ball around `0` is weakly closed. -/
theorem wtop_isClosed_closedBall (R : ℝ) :
    IsClosed[wtopWeak 𝕜 X] (Metric.closedBall (0 : X) R) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [Metric.closedBall_eq_empty.mpr hR]
    exact @isClosed_empty X (wtopWeak 𝕜 X)
  have h1 : Metric.closedBall (0 : X) R =
      ⋂ f : StrongDual 𝕜 X, f ⁻¹' Metric.closedBall 0 (R * ‖f‖) := by
    ext x
    simp only [mem_iInter, mem_preimage, mem_closedBall_zero_iff]
    refine ⟨fun hx f => ?_, fun hx => NormedSpace.norm_le_dual_bound 𝕜 x hR hx⟩
    calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ ‖f‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg f)
      _ = R * ‖f‖ := mul_comm _ _
  rw [h1]
  exact @isClosed_iInter X _ (wtopWeak 𝕜 X) _ fun f =>
    @IsClosed.preimage X 𝕜 (wtopWeak 𝕜 X) _ f (wtop_continuous_weak f) _ Metric.isClosed_closedBall

/-- **Proposition (the sphere is weakly dense in the ball).** Let `X` be an infinite-dimensional
normed space, and let `S = {x : ‖x‖ = 1}`. The weak closure of `S` is the closed unit ball. In
particular, the open unit ball is not weakly open. -/
@[book "prop:wtop-sphere-dense"]
theorem wtop_sphere_dense (hX : ¬ FiniteDimensional 𝕜 X) :
    closure[wtopWeak 𝕜 X] (Metric.sphere (0 : X) 1) = Metric.closedBall 0 1 ∧
    ¬ IsOpen[wtopWeak 𝕜 X] (Metric.ball (0 : X) 1) := by
  refine ⟨Subset.antisymm ?_ fun a ha => ?_, fun h => ?_⟩
  · exact @closure_minimal X (wtopWeak 𝕜 X) _ _ Metric.sphere_subset_closedBall
      (wtop_isClosed_closedBall 1)
  · rw [@mem_closure_iff_nhds X (wtopWeak 𝕜 X)]
    intro U hU
    obtain ⟨y, hy0, hy⟩ := wtop_line hX hU
    rw [mem_closedBall_zero_iff] at ha
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let g : ℝ → ℝ := fun t => ‖a + (t : 𝕜) • y‖
    have hg : Continuous g :=
      (continuous_const.add (RCLike.continuous_ofReal.smul continuous_const)).norm
    have hg0 : g 0 ≤ 1 := by
      change ‖a + ((0 : ℝ) : 𝕜) • y‖ ≤ 1
      rwa [RCLike.ofReal_zero, zero_smul, add_zero]
    have hT : 0 ≤ 2 / ‖y‖ := by positivity
    have hg1 : 1 ≤ g (2 / ‖y‖) := by
      have h1 : ‖((2 / ‖y‖ : ℝ) : 𝕜) • y‖ = 2 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hT, div_mul_cancel₀ _ hyn.ne']
      have h2 := norm_sub_le (a + ((2 / ‖y‖ : ℝ) : 𝕜) • y) a
      rw [add_sub_cancel_left, h1] at h2
      change 1 ≤ ‖a + ((2 / ‖y‖ : ℝ) : 𝕜) • y‖
      linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT hg.continuousOn ⟨hg0, hg1⟩
    exact ⟨a + (t : 𝕜) • y, hy _, mem_sphere_zero_iff_norm.mpr ht⟩
  · have h1 : Metric.ball (0 : X) 1 ∈ @nhds X (wtopWeak 𝕜 X) 0 :=
      @IsOpen.mem_nhds X (wtopWeak 𝕜 X) _ _ h (Metric.mem_ball_self one_pos)
    obtain ⟨y, hy0, hy⟩ := wtop_line hX h1
    have h2 := hy ((‖y‖⁻¹ : ℝ) : 𝕜)
    rw [mem_ball_zero_iff, zero_add, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)] at h2
    exact lt_irrefl _ h2

end Weak

/-! ### Convex sets -/

section Mazur

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **closed convex hull** of a subset `A` of a normed space is the closure in norm of the
convex hull of `A`, the set of the convex combinations of points of `A`. -/
@[book "def:wtop-closed-convex-hull"]
def wtopHull (A : Set X) : Set X := closure (convexHull ℝ A)

/-- The closed convex hull is the smallest closed convex set that contains `A`. -/
theorem wtopHull_least (A : Set X) :
    (Convex ℝ (wtopHull A) ∧ IsClosed (wtopHull A) ∧ A ⊆ wtopHull A) ∧
    ∀ B : Set X, Convex ℝ B → IsClosed B → A ⊆ B → wtopHull A ⊆ B :=
  ⟨⟨(convex_convexHull ℝ A).closure, isClosed_closure,
    (subset_convexHull ℝ A).trans subset_closure⟩,
    fun _ hB hc h => closure_minimal (convexHull_min h hB) hc⟩

private theorem wtop_mem_of_frequently {Y : Type v} (t : TopologicalSpace Y) {ι : Type w}
    {l : Filter ι} {f : ι → Y} {a : Y} {s : Set Y} (hs : IsClosed[t] s)
    (h : ∃ᶠ i in l, f i ∈ s) (hf : Tendsto f l (@nhds Y t a)) : a ∈ s :=
  hs.mem_of_frequently_of_tendsto h hf

private theorem wtop_mazur_closed {A : Set X} (hA : Convex ℝ A) :
    IsClosed[wtopWeak ℝ X] A ↔ IsClosed A := by
  refine ⟨fun h => h.mono wtop_norm_le_weak, fun h => ?_⟩
  have h1 := hA.toWeakSpace_closure ℝ
  rw [h.closure_eq] at h1
  rw [wtopWeak_eq]
  have h2 : IsClosed (toWeakSpace ℝ X '' A) := h1 ▸ isClosed_closure
  have h3 : toWeakSpace ℝ X '' A = A := image_id A
  rw [h3] at h2
  exact h2

/-- **Theorem (Mazur's theorem).** Let `X` be a normed space.

1. A convex set `A ⊆ X` is weakly closed exactly when it is closed in norm.
2. If `x_n ⇀ x` in `X`, then `x` lies in the closed convex hull of `{x_n, x_{n+1}, …}` for each `n`.
   So there are convex combinations `y_n` of `x_n, x_{n+1}, …` with `‖y_n - x‖ → 0`. -/
@[book "thm:wtop-mazur"]
theorem wtop_mazur :
    (∀ A : Set X, Convex ℝ A → (IsClosed[wtopWeak ℝ X] A ↔ IsClosed A)) ∧
    ∀ (x : ℕ → X) (a : X), WtopTendsto ℝ x atTop a →
      (∀ n, a ∈ wtopHull (x '' Ici n)) ∧
      ∃ y : ℕ → X, (∀ n, y n ∈ convexHull ℝ (x '' Ici n)) ∧
        Tendsto (fun n => ‖y n - a‖) atTop (𝓝 0) := by
  refine ⟨fun A hA => wtop_mazur_closed hA, fun x a hx => ?_⟩
  have h1 : ∀ n, a ∈ wtopHull (x '' Ici n) := by
    intro n
    obtain ⟨⟨h2, h3, h4⟩, -⟩ := wtopHull_least (x '' Ici n)
    exact wtop_mem_of_frequently (wtopWeak ℝ X) ((wtop_mazur_closed h2).mpr h3)
      ((eventually_ge_atTop n).mono fun m hm => h4 ⟨m, hm, rfl⟩).frequently hx
  refine ⟨h1, ?_⟩
  have h5 : ∀ n : ℕ, ∃ y ∈ convexHull ℝ (x '' Ici n), dist a y < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_iff.mp (h1 n) _ Nat.one_div_pos_of_nat
  choose y hy hya using h5
  refine ⟨y, hy, squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [← dist_eq_norm, dist_comm]
  exact (hya n).le

private theorem wtop_sublevel {A : Set X} (hAc : IsClosed A) {φ : X → ℝ}
    (hφ : ConvexOn ℝ A φ) (hc : ContinuousOn φ A) (c : ℝ) :
    IsClosed[wtopWeak ℝ X] {x ∈ A | φ x ≤ c} :=
  (wtop_mazur_closed (hφ.convex_le c)).mpr (hc.preimage_isClosed_of_isClosed hAc isClosed_Iic)

private theorem wtop_lsc {A : Set X} (hAc : IsClosed A) {φ : X → ℝ}
    (hφ : ConvexOn ℝ A φ) (hc : ContinuousOn φ A) {x : ℕ → X} {a : X} (hx : ∀ n, x n ∈ A)
    (h : WtopTendsto ℝ x atTop a) :
    a ∈ A ∧ (φ a : EReal) ≤ liminf (fun n => (φ (x n) : EReal)) atTop := by
  have ha : a ∈ A := wtop_mem_of_frequently (wtopWeak ℝ X)
    ((wtop_mazur_closed hφ.1).mpr hAc) (Eventually.of_forall hx).frequently h
  refine ⟨ha, ?_⟩
  by_contra hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
  have h2 : ∃ᶠ n in atTop, x n ∈ {x ∈ A | φ x ≤ c} :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc1).mono fun n hn =>
      ⟨hx n, (EReal.coe_lt_coe_iff.mp hn).le⟩
  have h3 := wtop_mem_of_frequently (wtopWeak ℝ X) (wtop_sublevel hAc hφ hc c) h2 h
  exact absurd (EReal.coe_lt_coe_iff.mp hc2) h3.2.not_gt

/-- **Corollary (weak lower semicontinuity).** Let `A` be a closed convex subset of a normed space
`X`, and let `φ : A → ℝ` be convex and continuous.

1. For each `c ∈ ℝ`, the set `{x ∈ A : φ(x) ≤ c}` is weakly closed.
2. If `x_n ∈ A` and `x_n ⇀ x`, then `x ∈ A` and `φ(x) ≤ liminf φ(x_n)`.

In particular, if `x_n ⇀ x`, then `‖x‖ ≤ liminf ‖x_n‖`. In Lean: `φ` is a function on `X` that is
convex and continuous on `A`, and the lower limits are taken in the extended reals. -/
@[book "cor:wtop-lower-semicontinuous"]
theorem wtop_lower_semicontinuous :
    (∀ (A : Set X) (φ : X → ℝ), IsClosed A → ConvexOn ℝ A φ → ContinuousOn φ A →
      (∀ c : ℝ, IsClosed[wtopWeak ℝ X] {x ∈ A | φ x ≤ c}) ∧
      ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ A) → WtopTendsto ℝ x atTop a →
        a ∈ A ∧ (φ a : EReal) ≤ liminf (fun n => (φ (x n) : EReal)) atTop) ∧
    ∀ (x : ℕ → X) (a : X), WtopTendsto ℝ x atTop a →
      ((‖a‖ : ℝ) : EReal) ≤ liminf (fun n => ((‖x n‖ : ℝ) : EReal)) atTop := by
  refine ⟨fun A φ hAc hφ hc => ⟨wtop_sublevel hAc hφ hc, fun x a hx h => ?_⟩, fun x a h => ?_⟩
  · exact wtop_lsc hAc hφ hc hx h
  · have h1 : ContinuousOn (fun y : X => ‖y‖) univ := continuous_norm.continuousOn
    exact (wtop_lsc (φ := fun y : X => ‖y‖) isClosed_univ convexOn_univ_norm h1
      (fun n => mem_univ (x n)) h).2

end Mazur

/-! ### The weak-star topology -/

section WeakStar

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜 X) in
/-- The **weak-star topology** of the dual `X*` of a normed space `X` is the initial topology of the
maps `f ↦ f(x)`, for `x ∈ X`. -/
@[book "def:wtop-weak-star", instance_reducible]
def wtopWeakStar : TopologicalSpace (StrongDual 𝕜 X) :=
  ⨅ x : X, TopologicalSpace.induced (fun f : StrongDual 𝕜 X => f x) inferInstance

/-- A net `(f_α)` in `X*` converges weak-star to `f` exactly when `f_α(x) → f(x)` for each
`x ∈ X`. -/
theorem wtop_star_tendsto_iff {ι : Type w} {F : ι → StrongDual 𝕜 X} {l : Filter ι}
    {f : StrongDual 𝕜 X} :
    Tendsto F l (@nhds _ (wtopWeakStar 𝕜 X) f) ↔ ∀ x : X, Tendsto (fun i => F i x) l (𝓝 (f x)) := by
  unfold wtopWeakStar
  rw [nhds_iInf, tendsto_iInf]
  refine forall_congr' fun x => ?_
  rw [nhds_induced, tendsto_comap_iff]
  rfl

theorem wtop_continuous_star (x : X) :
    Continuous[wtopWeakStar 𝕜 X, inferInstance] fun f : StrongDual 𝕜 X => f x :=
  continuous_iInf_dom continuous_induced_dom

variable (𝕜 X) in
/-- The weak-star topology is the topology of the type `WeakDual 𝕜 X` of Mathlib. -/
theorem wtopWeakStar_eq :
    wtopWeakStar 𝕜 X = (inferInstance : TopologicalSpace (WeakDual 𝕜 X)) := by
  change _ = TopologicalSpace.induced (fun (f : StrongDual 𝕜 X) (x : X) => f x)
    (⨅ x : X, TopologicalSpace.induced (fun g : X → 𝕜 => g x) inferInstance)
  rw [induced_iInf]
  refine iInf_congr fun f => ?_
  rw [induced_compose]
  rfl

variable (𝕜 X) in
/-- The weak-star topology is Hausdorff. -/
theorem wtop_star_t2 : @T2Space (StrongDual 𝕜 X) (wtopWeakStar 𝕜 X) := by
  rw [wtopWeakStar_eq]
  exact inferInstanceAs (T2Space (WeakDual 𝕜 X))

variable (𝕜) in
/-- The **polar set** of a subset `A` of a normed space `X` is
`A° = {f ∈ X* : |f(x)| ≤ 1 for each x ∈ A}`. -/
@[book "def:wtop-polar"]
def wtopPolar (A : Set X) : Set (StrongDual 𝕜 X) := {f | ∀ x ∈ A, ‖f x‖ ≤ 1}

private theorem wtop_star_compact (R : ℝ) :
    @IsCompact (StrongDual 𝕜 X) (wtopWeakStar 𝕜 X) (Metric.closedBall 0 R) := by
  rw [wtopWeakStar_eq]
  exact WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) R

variable (𝕜 X) in
/-- **Theorem (Banach-Alaoglu theorem).** Let `X` be a normed space. The closed unit ball of the
dual is compact in the weak-star topology. -/
@[book "thm:wtop-alaoglu"]
theorem wtop_alaoglu :
    @IsCompact (StrongDual 𝕜 X) (wtopWeakStar 𝕜 X) (Metric.closedBall 0 1) :=
  wtop_star_compact 1

/-- A bounded sequence in the dual of a separable space has a weak-star convergent subsequence. -/
theorem wtop_star_subseq [TopologicalSpace.SeparableSpace X] {F : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hF : ∀ n, ‖F n‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : StrongDual 𝕜 X,
      Tendsto (F ∘ φ) atTop (@nhds _ (wtopWeakStar 𝕜 X) f) := by
  obtain ⟨f, -, φ, hφ, h⟩ := WeakDual.isSeqCompact_closedBall 𝕜 X (0 : StrongDual 𝕜 X) M
    (x := fun n => StrongDual.toWeakDual (F n)) fun n => mem_closedBall_zero_iff.mpr (hF n)
  refine ⟨φ, hφ, WeakDual.toStrongDual f, ?_⟩
  rw [wtopWeakStar_eq]
  exact h

private theorem wtop_series_continuous {B : Type w} (t : TopologicalSpace B) {φ : B → ℕ → 𝕜}
    (h : ∀ k, Continuous[t, inferInstance] fun f => φ f k) (c : ℕ → 𝕜)
    (hb : ∀ f k, (1 / 2 : ℝ) ^ k * ‖φ f k - c k‖ ≤ (1 / 2 : ℝ) ^ k * 2) :
    Continuous[t, inferInstance] fun f => ∑' k, (1 / 2 : ℝ) ^ k * ‖φ f k - c k‖ := by
  refine continuous_tsum (fun k => continuous_const.mul ((h k).sub continuous_const).norm)
    (summable_geometric_two.mul_right 2) fun k f => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact hb f k

private theorem wtop_induced_eq {Y Z : Type w} [tY : TopologicalSpace Y] [CompactSpace Y]
    [tZ : TopologicalSpace Z] [T2Space Z] {f : Y → Z} (hf : Continuous f)
    (hi : Function.Injective f) : tY = TopologicalSpace.induced f tZ :=
  (hf.isClosedEmbedding hi).isInducing.eq_induced

/-- A compact topology that is finer than the topology of a metric is equal to it. -/
private theorem wtop_metric_eq {Y : Type w} [m : MetricSpace Y] :
    ∀ t : TopologicalSpace Y, @CompactSpace Y t →
      @Continuous Y Y t m.toUniformSpace.toTopologicalSpace id →
      m.toUniformSpace.toTopologicalSpace = t := by
  have ht2 : T2Space Y := inferInstance
  intro t hc hid
  have h1 := @wtop_induced_eq Y Y t hc m.toUniformSpace.toTopologicalSpace ht2 id hid
    Function.injective_id
  exact (h1.trans (@induced_id Y m.toUniformSpace.toTopologicalSpace)).symm

/-- **Proposition (separable spaces).** Let `X` be a separable normed space, and let `(x_k)` be a
dense sequence in the closed unit ball of `X`.

1. The function `d(f, g) = ∑ 2⁻ᵏ |f(x_k) - g(x_k)|` is a metric on the closed unit ball of `X*`, and
   its topology is the weak-star topology.
2. Each bounded sequence in `X*` has a weak-star convergent subsequence.

In Lean: the indices `k` start at `0`. -/
@[book "prop:wtop-sequential"]
theorem wtop_sequential [TopologicalSpace.SeparableSpace X] {x : ℕ → X} (hx : ∀ k, ‖x k‖ ≤ 1)
    (hd : Metric.closedBall (0 : X) 1 ⊆ closure (range x)) :
    (∃ m : MetricSpace (Metric.closedBall (0 : StrongDual 𝕜 X) 1),
      (∀ f g, m.dist f g = ∑' k, (1 / 2 : ℝ) ^ k * ‖f.1 (x k) - g.1 (x k)‖) ∧
      m.toUniformSpace.toTopologicalSpace =
        TopologicalSpace.induced Subtype.val (wtopWeakStar 𝕜 X)) ∧
    ∀ (F : ℕ → StrongDual 𝕜 X) (M : ℝ), (∀ n, ‖F n‖ ≤ M) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : StrongDual 𝕜 X,
        Tendsto (F ∘ φ) atTop (@nhds _ (wtopWeakStar 𝕜 X) f) := by
  refine ⟨?_, fun F M hF => wtop_star_subseq hF⟩
  let B := Metric.closedBall (0 : StrongDual 𝕜 X) 1
  let a : B → B → ℕ → ℝ := fun f g k => (1 / 2 : ℝ) ^ k * ‖f.1 (x k) - g.1 (x k)‖
  have hg : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * 2 := summable_geometric_two.mul_right 2
  have ha0 : ∀ f g k, 0 ≤ a f g k := fun f g k => by positivity
  have hle : ∀ (f : B) (k : ℕ), ‖f.1 (x k)‖ ≤ 1 := fun f k =>
    (f.1.le_opNorm (x k)).trans
      ((mul_le_mul (mem_closedBall_zero_iff.mp f.2) (hx k) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
  have ha1 : ∀ f g k, a f g k ≤ (1 / 2 : ℝ) ^ k * 2 := fun f g k =>
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hle f k, hle g k]))
      (by positivity)
  have hs : ∀ f g, Summable (a f g) := fun f g => Summable.of_nonneg_of_le (ha0 f g) (ha1 f g) hg
  let m : MetricSpace B :=
    { dist := fun f g => ∑' k, a f g k
      dist_self := fun f => by simp [a]
      dist_comm := fun f g => tsum_congr fun k => by simp only [a, norm_sub_rev]
      dist_triangle := fun f g h => by
        rw [← (hs f g).tsum_add (hs g h)]
        refine (hs f h).tsum_le_tsum (fun k => ?_) ((hs f g).add (hs g h))
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by positivity)
      eq_of_dist_eq_zero := fun {f g} h => by
        have h1 : ∀ k, f.1 (x k) = g.1 (x k) := by
          intro k
          have h2 := congrFun ((hasSum_zero_iff_of_nonneg (ha0 f g)).mp (h ▸ (hs f g).hasSum)) k
          have h3 := (mul_eq_zero.mp h2).resolve_left (by positivity)
          exact sub_eq_zero.mp (norm_eq_zero.mp h3)
        have h4 : ∀ y ∈ Metric.closedBall (0 : X) 1, f.1 y = g.1 y := fun y hy =>
          closure_minimal (t := {y | f.1 y = g.1 y}) (range_subset_iff.mpr h1)
            (isClosed_eq f.1.continuous g.1.continuous) (hd hy)
        refine Subtype.ext (ContinuousLinearMap.ext fun y => ?_)
        rcases eq_or_ne y 0 with rfl | hy
        · rw [map_zero, map_zero]
        have h5 := h4 (((‖y‖⁻¹ : ℝ) : 𝕜) • y) (by
          rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])
        rw [map_smul, map_smul] at h5
        exact smul_right_injective 𝕜 (RCLike.ofReal_ne_zero.mpr
          (inv_ne_zero (norm_ne_zero_iff.mpr hy))) h5 }
  refine ⟨m, fun f g => rfl, ?_⟩
  let t : TopologicalSpace B := TopologicalSpace.induced Subtype.val (wtopWeakStar 𝕜 X)
  have hc : @CompactSpace B t := by
    let _ : TopologicalSpace (StrongDual 𝕜 X) := wtopWeakStar 𝕜 X
    exact isCompact_iff_compactSpace.mp (wtop_alaoglu 𝕜 X)
  have hev : ∀ y : X, Continuous[t, inferInstance] fun f : B => f.1 y := fun y =>
    @Continuous.comp B (StrongDual 𝕜 X) 𝕜 t (wtopWeakStar 𝕜 X) _ _ _ (wtop_continuous_star y)
      continuous_induced_dom
  have hdc : ∀ g : B, Continuous[t, inferInstance] fun f : B => ∑' k, a f g k := fun g =>
    wtop_series_continuous t (fun k => hev (x k)) (fun k => g.1 (x k)) fun f k => ha1 f g k
  have hid : Continuous[t, m.toUniformSpace.toTopologicalSpace] (id : B → B) := by
    refine (@continuous_iff_continuousAt B B t m.toUniformSpace.toTopologicalSpace id).mpr
      fun g => ?_
    have h1 : Tendsto (fun f : B => ∑' k, a f g k) (@nhds B t g) (𝓝 (∑' k, a g g k)) :=
      (@continuous_iff_continuousAt B ℝ t _ _).mp (hdc g) g
    have h2 : ∑' k, a g g k = 0 := by simp [a]
    rw [h2] at h1
    exact (@tendsto_iff_dist_tendsto_zero B B m.toPseudoMetricSpace id (@nhds B t g) g).mpr h1
  exact @wtop_metric_eq B m t hc hid

end WeakStar

/-! ### Measures on a compact space -/

section Measures

variable {K : Type v} [TopologicalSpace K] [CompactSpace K]

/-- The Dirac measure `δ_t` as a functional on `C(K)`: `δ_t(u) = u(t)`. -/
noncomputable def wtopDirac (t : K) : StrongDual ℝ C(K, ℝ) := ContinuousMap.evalCLM ℝ t

omit [CompactSpace K] in
@[simp]
theorem wtopDirac_apply (t : K) (u : C(K, ℝ)) : wtopDirac t u = u t := rfl

theorem wtopDirac_norm_le (t : K) : ‖wtopDirac t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact u.norm_coe_le_norm t

private theorem wtop_dirac_dist [T2Space K] {s t : K} (h : s ≠ t) :
    ‖wtopDirac s - wtopDirac t‖ = 2 := by
  refine le_antisymm ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    linarith [wtopDirac_norm_le s, wtopDirac_norm_le t]
  · obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := t)) (isClosed_singleton (x := s))
      (disjoint_singleton.mpr h.symm)
    let u : C(K, ℝ) := 2 • g - 1
    have hu : ‖u‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
      change ‖2 • g x - 1‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le, nsmul_eq_mul]
      push_cast
      constructor <;> linarith [(hg x).1, (hg x).2]
    have h1 : (wtopDirac s - wtopDirac t) u = 2 := by
      change (2 • g s - 1) - (2 • g t - 1) = 2
      rw [hg0 rfl, hg1 rfl]
      norm_num
    have h2 := (wtopDirac s - wtopDirac t).le_opNorm u
    rw [h1, Real.norm_of_nonneg zero_le_two] at h2
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) hu)

private theorem wtop_embedding {Y : Type w} (t : TopologicalSpace Y) [@T2Space Y t] {f : K → Y}
    (h : Continuous[inferInstance, t] f) (hi : Function.Injective f) :
    @IsEmbedding K Y _ t f :=
  (h.isClosedEmbedding hi).isEmbedding

/-- **Proposition (Dirac measures).** Let `K` be a compact Hausdorff space.

1. The map `t ↦ δ_t` from `K` to `C(K)*` is continuous for the weak-star topology, and it is a
   homeomorphism of `K` onto its image.
2. If `s ≠ t`, then `‖δ_s - δ_t‖ = 2`.

In Lean: `δ_t` is the functional `u ↦ u(t)`. -/
@[book "prop:wtop-dirac"]
theorem wtop_dirac [T2Space K] :
    Continuous[inferInstance, wtopWeakStar ℝ C(K, ℝ)] (wtopDirac : K → StrongDual ℝ C(K, ℝ)) ∧
    @IsEmbedding K _ _ (wtopWeakStar ℝ C(K, ℝ)) wtopDirac ∧
    ∀ s t : K, s ≠ t → ‖wtopDirac s - wtopDirac t‖ = 2 := by
  have h1 : Continuous[inferInstance, wtopWeakStar ℝ C(K, ℝ)]
      (wtopDirac : K → StrongDual ℝ C(K, ℝ)) :=
    continuous_iInf_rng.mpr fun u => continuous_induced_rng.mpr u.continuous
  refine ⟨h1, ?_, fun s t h => wtop_dirac_dist h⟩
  have h2 : Function.Injective (wtopDirac : K → StrongDual ℝ C(K, ℝ)) := by
    intro s t h
    by_contra hne
    have h3 := wtop_dirac_dist hne
    rw [h, sub_self, norm_zero] at h3
    exact two_ne_zero h3.symm
  have h3 := wtop_star_t2 ℝ C(K, ℝ)
  exact wtop_embedding (wtopWeakStar ℝ C(K, ℝ)) h1 h2

open MeasureTheory in
/-- **Proposition (invariant measures).** Let `K` be a compact metric space, and let `τ : K → K` be
continuous. There is a Radon probability measure on `K` that is invariant under `τ`. In Lean: `K` is
not empty, which the book uses when it takes a point of `K`; the last part gives the invariance as
`μ(τ⁻¹ A) = μ(A)` for each Borel set `A`. The proof takes a Banach limit of the values `u(τⁿ x₀)` in
place of a weak-star limit of the means. -/
@[book "prop:wtop-invariant-measure"]
theorem wtop_invariant_measure {K : Type v} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] {τ : K → K} (hτ : Continuous τ) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ u : C(K, ℝ), ∫ x, u (τ x) ∂μ = ∫ x, u x ∂μ) ∧ MeasurePreserving τ μ μ := by
  obtain ⟨⟨L, hL⟩, -⟩ := hahn_banach_limit_exists
  obtain ⟨x₀⟩ := ‹Nonempty K›
  let S : C(K, ℝ) →ₗ[ℝ] lp (fun _ : ℕ => ℝ) ⊤ :=
    { toFun := fun u => ⟨fun n => u (τ^[n] x₀), memℓp_infty ⟨‖u‖, by
        rintro _ ⟨n, rfl⟩
        exact u.norm_coe_le_norm _⟩⟩
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl }
  let Λ : CompactlySupportedContinuousMap K ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun u => L (S u.toContinuousMap)
      map_add' := fun u v => by rw [← map_add, ← map_add]; rfl
      map_smul' := fun c u => by rw [RingHom.id_apply, ← map_smul, ← map_smul]; rfl }
  let P : CompactlySupportedContinuousMap K ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ Λ fun u hu => hL.nonneg _ fun k => hu (τ^[k] x₀)
  let μ := RealRMK.rieszMeasure P
  have h1 : ∀ u : C(K, ℝ), ∫ x, u x ∂μ = L (S u) := fun u =>
    RealRMK.integral_rieszMeasure P ⟨u, HasCompactSupport.of_compactSpace u⟩
  have h2 : IsFiniteMeasure μ := inferInstance
  have h3 : ∀ u : C(K, ℝ), ∫ x, u (τ x) ∂μ = ∫ x, u x ∂μ := by
    intro u
    have h4 := h1 (u.comp ⟨τ, hτ⟩)
    refine h4.trans ?_
    rw [h1 u, ← hL.shift (S u)]
    refine congrArg L (Subtype.ext (funext fun n => ?_))
    change u (τ (τ^[n] x₀)) = u (τ^[n + 1] x₀)
    rw [Function.iterate_succ_apply']
  have h5 : μ.real univ = 1 := by
    have h6 := h1 1
    have h7 : L (S 1) = 1 := hL.one
    rw [h7] at h6
    change ∫ _, (1 : ℝ) ∂μ = 1 at h6
    rwa [integral_const, smul_eq_mul, mul_one] at h6
  refine ⟨μ, ⟨?_⟩, inferInstance, h3, hτ.measurable, ?_⟩
  · rw [measureReal_def] at h5
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), h5, ENNReal.ofReal_one]
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun u => ?_
    rw [integral_map hτ.aemeasurable u.continuous.aestronglyMeasurable]
    exact h3 u.toContinuousMap

end Measures

/-! ### Reflexive spaces -/

section Reflexive

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem wtop_J_norm (x : X) : ‖hahnJ 𝕜 X x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map x

variable (𝕜 X) in
/-- **Theorem (Goldstine's theorem).** Let `X` be a normed space. The set `J(B)`, where `B` is the
closed unit ball of `X`, is dense in the closed unit ball of `X**` for the weak-star topology of
`X**`. In Lean: the weak-star closure of `J(B)` is the closed unit ball of `X**`. -/
@[book "thm:wtop-goldstine"]
theorem wtop_goldstine :
    closure[wtopWeakStar 𝕜 (StrongDual 𝕜 X)] (hahnJ 𝕜 X '' Metric.closedBall 0 1) =
      Metric.closedBall (0 : HahnBidual 𝕜 X) 1 := by
  refine Subset.antisymm ?_ fun Φ hΦ => ?_
  · refine @closure_minimal _ (wtopWeakStar 𝕜 (StrongDual 𝕜 X)) _ _ ?_
      (@IsCompact.isClosed _ (wtopWeakStar 𝕜 (StrongDual 𝕜 X)) (wtop_star_t2 𝕜 (StrongDual 𝕜 X)) _
        (wtop_alaoglu 𝕜 (StrongDual 𝕜 X)))
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    rwa [wtop_J_norm]
  · by_contra hn
    let D : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) := hahnJ 𝕜 X '' Metric.closedBall 0 1
    have hD : (Φ : WeakDual 𝕜 (StrongDual 𝕜 X)) ∉ closure D := by
      rw [wtopWeakStar_eq] at hn
      exact hn
    have hconv : Convex ℝ D := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      rw [mem_closedBall_zero_iff] at hx hy
      refine ⟨(a : 𝕜) • x + (b : 𝕜) • y, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha,
          abs_of_nonneg hb]
        nlinarith
      · refine ContinuousLinearMap.ext fun f => ?_
        change f ((a : 𝕜) • x + (b : 𝕜) • y) = a • f x + b • f y
        rw [map_add, map_smul, map_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
          smul_eq_mul, smul_eq_mul]
    have hlc : LocallyConvexSpace ℝ (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
      WeakBilin.locallyConvexSpace (B := topDualPairing 𝕜 (StrongDual 𝕜 X))
    have hst : IsScalarTower ℝ 𝕜 (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
      inferInstanceAs (IsScalarTower ℝ 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)))
    obtain ⟨g, c, hg1, hg2⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      hconv.closure isClosed_closure hD
    obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (topDualPairing 𝕜 (StrongDual 𝕜 X)) g
    have hgf : ∀ Ψ : StrongDual 𝕜 (StrongDual 𝕜 X), g Ψ = Ψ f := fun Ψ => by
      rw [← hf]
      rfl
    have h1 : ∀ x : X, ‖x‖ ≤ 1 → RCLike.re (f x) < c := fun x hx => by
      have h2 := hg1 (hahnJ 𝕜 X x) (subset_closure ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩)
      rw [hgf] at h2
      exact h2
    have hc : 0 ≤ c := by
      have h2 := h1 0 (by rw [norm_zero]; exact zero_le_one)
      rw [map_zero, map_zero] at h2
      exact h2.le
    have h3 : ‖f‖ ≤ c := ContinuousLinearMap.opNorm_le_of_unit_norm hc fun x hx => by
      obtain ⟨s, hs, hs2⟩ := RCLike.exists_norm_eq_mul_self (f x)
      have h4 := h1 (s • x) (by rw [norm_smul, hs, hx, one_mul])
      rw [map_smul, smul_eq_mul, ← hs2, RCLike.ofReal_re] at h4
      exact h4.le
    have h5 := (RCLike.re_le_norm (Φ f)).trans (Φ.le_opNorm f)
    have h6 : ‖Φ‖ * ‖f‖ ≤ ‖f‖ :=
      mul_le_of_le_one_left (norm_nonneg f) (mem_closedBall_zero_iff.mp hΦ)
    rw [hgf] at hg2
    exact absurd hg2 (not_lt.mpr (h5.trans (h6.trans h3)))

/-- The weak topology of `X` comes from the weak-star topology of `X**` through `J`. -/
theorem wtopWeak_eq_induced :
    wtopWeak 𝕜 X = TopologicalSpace.induced (hahnJ 𝕜 X) (wtopWeakStar 𝕜 (StrongDual 𝕜 X)) := by
  unfold wtopWeak wtopWeakStar
  rw [induced_iInf]
  refine iInf_congr fun f => ?_
  rw [induced_compose]
  rfl

private theorem wtop_compact_iff (A : Set X) : @IsCompact X (wtopWeak 𝕜 X) A ↔
    @IsCompact (HahnBidual 𝕜 X) (wtopWeakStar 𝕜 (StrongDual 𝕜 X)) (hahnJ 𝕜 X '' A) := by
  have h1 : @IsInducing X (HahnBidual 𝕜 X) (wtopWeak 𝕜 X) (wtopWeakStar 𝕜 (StrongDual 𝕜 X))
      (hahnJ 𝕜 X) := @IsInducing.mk X (HahnBidual 𝕜 X) (wtopWeak 𝕜 X)
    (wtopWeakStar 𝕜 (StrongDual 𝕜 X)) (hahnJ 𝕜 X) wtopWeak_eq_induced
  exact @IsInducing.isCompact_iff X (HahnBidual 𝕜 X) (wtopWeak 𝕜 X)
    (wtopWeakStar 𝕜 (StrongDual 𝕜 X)) A (hahnJ 𝕜 X) h1

private theorem wtop_refl_compact (h : ReflReflexive 𝕜 X) (R : ℝ) :
    @IsCompact X (wtopWeak 𝕜 X) (Metric.closedBall 0 R) := by
  rw [wtop_compact_iff]
  have h1 : hahnJ 𝕜 X '' Metric.closedBall 0 R = Metric.closedBall (0 : HahnBidual 𝕜 X) R := by
    ext Φ
    refine ⟨?_, fun hΦ => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      rwa [wtop_J_norm]
    · obtain ⟨x, rfl⟩ := h Φ
      rw [mem_closedBall_zero_iff, wtop_J_norm] at hΦ
      exact ⟨x, mem_closedBall_zero_iff.mpr hΦ, rfl⟩
  rw [h1]
  exact wtop_star_compact R

/-- **Theorem (reflexivity and the ball).** Let `X` be a Banach space.

1. `X` is reflexive exactly when its closed unit ball is weakly compact.
2. If `X` is reflexive, then each bounded sequence in `X` has a weakly convergent subsequence.

In Lean: both parts hold for each normed space `X`, so the statement does not ask for a Banach
space. -/
@[book "thm:wtop-reflexive-ball"]
theorem wtop_reflexive_ball :
    (ReflReflexive 𝕜 X ↔ @IsCompact X (wtopWeak 𝕜 X) (Metric.closedBall 0 1)) ∧
    (ReflReflexive 𝕜 X → ∀ (x : ℕ → X) (M : ℝ), (∀ n, ‖x n‖ ≤ M) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, WtopTendsto 𝕜 (x ∘ φ) atTop a) := by
  refine ⟨⟨fun h => wtop_refl_compact h 1, fun h Φ => ?_⟩, fun h x M hM => ?_⟩
  · have h1 := @IsCompact.isClosed _ (wtopWeakStar 𝕜 (StrongDual 𝕜 X))
      (wtop_star_t2 𝕜 (StrongDual 𝕜 X)) _ ((wtop_compact_iff _).mp h)
    have h2 := @IsClosed.closure_eq _ (wtopWeakStar 𝕜 (StrongDual 𝕜 X)) _ h1
    rw [wtop_goldstine] at h2
    rcases eq_or_ne Φ 0 with rfl | hΦ
    · exact ⟨0, map_zero _⟩
    have h3 : ((‖Φ‖⁻¹ : ℝ) : 𝕜) • Φ ∈ Metric.closedBall (0 : HahnBidual 𝕜 X) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΦ)]
    rw [h2] at h3
    obtain ⟨x, -, hx⟩ := h3
    refine ⟨((‖Φ‖ : ℝ) : 𝕜) • x, ?_⟩
    rw [map_smul, hx, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hΦ),
      RCLike.ofReal_one, one_smul]
  · let Y : Submodule 𝕜 X := (Submodule.span 𝕜 (range x)).topologicalClosure
    have hxY : ∀ n, x n ∈ Y := fun n =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    have hYc : IsClosed (Y : Set X) := Submodule.isClosed_topologicalClosure _
    have hsep : TopologicalSpace.SeparableSpace Y := by
      have h1 : TopologicalSpace.IsSeparable (Y : Set X) := by
        change TopologicalSpace.IsSeparable
          ((Submodule.span 𝕜 (range x)).topologicalClosure : Set X)
        rw [Submodule.topologicalClosure_coe]
        exact ((countable_range x).isSeparable.span (R := 𝕜)).closure
      exact h1.separableSpace
    have hY : ReflReflexive 𝕜 Y := refl_subspace h Y hYc
    have hsep2 : TopologicalSpace.SeparableSpace (StrongDual 𝕜 Y) := refl_separable hY
    obtain ⟨φ, hφ, Φ, hΦ⟩ := wtop_star_subseq (𝕜 := 𝕜) (X := StrongDual 𝕜 Y)
      (F := fun n => hahnJ 𝕜 Y ⟨x n, hxY n⟩) (M := M) fun n => by
        rw [wtop_J_norm]
        exact hM n
    obtain ⟨a, rfl⟩ := hY Φ
    refine ⟨φ, hφ, a, wtopTendsto_iff.mpr fun f => ?_⟩
    exact wtop_star_tendsto_iff.mp hΦ (f.comp Y.subtypeL)

/-- **Proposition (the direct method).** Let `X` be a reflexive Banach space, let `A ⊆ X` be
nonempty, closed and convex, and let `φ : A → ℝ` be convex and continuous. If `A` is not bounded,
let `φ(x) → ∞` as `‖x‖ → ∞` in `A`. Then `φ` has a minimum on `A`. In Lean: `φ` is a function on `X`
that is convex and continuous on `A`, and `ConvexOn` contains the convexity of `A`. A reflexive
space is a Banach space by `ReflReflexive.completeSpace`. -/
@[book "prop:wtop-direct-method"]
theorem wtop_direct_method {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ReflReflexive ℝ X) {A : Set X} (hA : A.Nonempty) (hAc : IsClosed A) {φ : X → ℝ}
    (hφ : ConvexOn ℝ A φ) (hc : ContinuousOn φ A)
    (hinf : ¬ Bornology.IsBounded A → ∀ C : ℝ, ∃ R : ℝ, ∀ x ∈ A, R ≤ ‖x‖ → C ≤ φ x) :
    ∃ a ∈ A, ∀ x ∈ A, φ a ≤ φ x := by
  obtain ⟨a₀, ha₀⟩ := hA
  let S : Set X := {x ∈ A | φ x ≤ φ a₀}
  have hS : ∃ R, S ⊆ Metric.closedBall 0 R := by
    by_cases hb : Bornology.IsBounded A
    · obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      exact ⟨R, fun x hx => hR hx.1⟩
    · obtain ⟨R, hR⟩ := hinf hb (φ a₀ + 1)
      refine ⟨R, fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_ge fun h1 => ?_)⟩
      linarith [hR x hx.1 h1, hx.2]
  obtain ⟨R, hR⟩ := hS
  have hSc : @IsCompact X (wtopWeak ℝ X) S := @IsCompact.of_isClosed_subset X (wtopWeak ℝ X) _ _
    (wtop_refl_compact h R) (wtop_sublevel hAc hφ hc _) hR
  have hm : ∃ a ∈ S, IsMinOn φ S a := by
    let t : TopologicalSpace X := wtopWeak ℝ X
    have hl : LowerSemicontinuousOn φ S := by
      change ∀ x ∈ S, ∀ c, c < φ x → ∀ᶠ z in 𝓝[S] x, c < φ z
      intro x hx c hcx
      have h1 : IsClosed[t] {x ∈ A | φ x ≤ c} := wtop_sublevel hAc hφ hc c
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.isOpen_compl.mem_nhds
        fun h2 => absurd hcx h2.2.not_gt), self_mem_nhdsWithin] with z h2 h3
      exact not_le.mp fun h4 => h2 ⟨h3.1, h4⟩
    exact LowerSemicontinuousOn.exists_isMinOn ⟨a₀, ha₀, le_rfl⟩ hSc hl
  obtain ⟨a, ha, hmin⟩ := hm
  refine ⟨a, ha.1, fun x hx => ?_⟩
  rcases le_total (φ x) (φ a₀) with h1 | h1
  · exact isMinOn_iff.mp hmin x ⟨hx, h1⟩
  · exact ha.2.trans h1

end Reflexive

/-! ### Extreme points -/

section Extreme

/-- Let `A` be a convex subset of a vector space. The **extreme points** of `A` are the points
`u ∈ A` with this property: if `u = (1 - t) y + t z` with `y, z ∈ A` and `0 < t < 1`, then
`y = z = u`. In Lean: the definition makes sense for each subset `A` of a real vector space. -/
@[book "def:wtop-extreme"]
def wtopExt {V : Type v} [AddCommGroup V] [Module ℝ V] (A : Set V) : Set V :=
  {u | u ∈ A ∧ ∀ y ∈ A, ∀ z ∈ A, ∀ t ∈ Ioo (0 : ℝ) 1, u = (1 - t) • y + t • z → y = u ∧ z = u}

/-- The extreme points are the ones of Mathlib. -/
theorem wtopExt_eq {V : Type v} [AddCommGroup V] [Module ℝ V] (A : Set V) :
    wtopExt A = A.extremePoints ℝ := by
  ext u
  rw [mem_extremePoints]
  refine and_congr_right fun _ => forall₄_congr fun y _ z _ => ⟨fun h => ?_, fun h t ht hu => ?_⟩
  · rintro ⟨a, b, ha, hb, hab, hu⟩
    refine h b ⟨hb, by linarith⟩ ?_
    rw [← hu, ← hab, add_sub_cancel_right]
  · exact h ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, hu.symm⟩

private theorem wtop_ext_symm {V : Type v} [AddCommGroup V] [Module ℝ V] {A : Set V} {u d : V}
    (hu : u ∈ wtopExt A) (h1 : u + d ∈ A) (h2 : u - d ∈ A) : d = 0 := by
  have h3 := (hu.2 _ h1 _ h2 (1 / 2) ⟨by norm_num, by norm_num⟩ (by module)).1
  exact add_eq_left.mp h3

/-- **Theorem (Krein-Milman theorem).** Let `X` be a normed space, and let `A` be a nonempty convex
set that is compact in `X` with the weak topology, or in `X*` with the weak-star topology. Then `A`
has an extreme point, and `A` is the closure of `conv(ext A)` in the same topology. In Lean: the
scalars are real. -/
@[book "thm:wtop-krein-milman"]
theorem wtop_krein_milman {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (∀ A : Set X, A.Nonempty → Convex ℝ A → @IsCompact X (wtopWeak ℝ X) A →
      (wtopExt A).Nonempty ∧ closure[wtopWeak ℝ X] (convexHull ℝ (wtopExt A)) = A) ∧
    ∀ A : Set (StrongDual ℝ X), A.Nonempty → Convex ℝ A →
      @IsCompact (StrongDual ℝ X) (wtopWeakStar ℝ X) A →
      (wtopExt A).Nonempty ∧ closure[wtopWeakStar ℝ X] (convexHull ℝ (wtopExt A)) = A := by
  refine ⟨fun A hne hA hc => ?_, fun A hne hA hc => ?_⟩
  · rw [wtopWeak_eq] at hc ⊢
    rw [wtopExt_eq]
    have hlc : LocallyConvexSpace ℝ (WeakSpace ℝ X) :=
      WeakBilin.locallyConvexSpace (B := (topDualPairing ℝ X).flip)
    exact ⟨IsCompact.extremePoints_nonempty (E := WeakSpace ℝ X) hc hne,
      closure_convexHull_extremePoints (E := WeakSpace ℝ X) hc hA⟩
  · rw [wtopWeakStar_eq] at hc ⊢
    rw [wtopExt_eq]
    have hlc : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
      WeakBilin.locallyConvexSpace (B := topDualPairing ℝ X)
    exact ⟨IsCompact.extremePoints_nonempty (E := WeakDual ℝ X) hc hne,
      closure_convexHull_extremePoints (E := WeakDual ℝ X) hc hA⟩

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem wtop_ext_norm [Nontrivial V] {u : V}
    (hu : u ∈ wtopExt (Metric.closedBall (0 : V) 1)) : ‖u‖ = 1 := by
  have h1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu.1
  by_contra hne
  have h2 : 0 < 1 - ‖u‖ := sub_pos.mpr (lt_of_le_of_ne h1 hne)
  obtain ⟨d, hd⟩ := exists_norm_eq V h2.le
  have h3 : d = 0 := by
    refine wtop_ext_symm hu ?_ ?_ <;> rw [mem_closedBall_zero_iff]
    · linarith [norm_add_le u d]
    · linarith [norm_sub_le u d]
  rw [h3, norm_zero] at hd
  exact h2.ne hd

private theorem wtop_ext_split {u a b : V} (hu : u ∈ wtopExt (Metric.closedBall (0 : V) 1))
    (hn : ‖u‖ = 1) (hab : u = a + b) (hs : ‖a‖ + ‖b‖ ≤ 1) : a = ‖a‖ • u := by
  have h1 : ‖a‖ + ‖b‖ = 1 := le_antisymm hs (by rw [← hn, hab]; exact norm_add_le a b)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [norm_zero, zero_smul]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [norm_zero, add_zero] at h1
    rw [h1, one_smul, hab, add_zero]
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hball : ∀ c : V, c ≠ 0 → ‖c‖⁻¹ • c ∈ Metric.closedBall (0 : V) 1 := fun c hc => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
  have h2 := (hu.2 _ (hball a ha) _ (hball b hb) ‖b‖ ⟨hb', by linarith⟩ (by
    rw [← h1, add_sub_cancel_right, smul_smul, smul_smul, mul_inv_cancel₀ ha'.ne',
      mul_inv_cancel₀ hb'.ne', one_smul, one_smul, hab])).1
  rw [← h2, smul_smul, mul_inv_cancel₀ ha'.ne', one_smul]

private theorem wtop_ext_neg {u : V} (hu : u ∈ wtopExt (Metric.closedBall (0 : V) 1)) :
    -u ∈ wtopExt (Metric.closedBall (0 : V) 1) := by
  have hb : ∀ y ∈ Metric.closedBall (0 : V) 1, -y ∈ Metric.closedBall (0 : V) 1 := fun y hy => by
    rw [mem_closedBall_zero_iff] at hy ⊢
    rwa [norm_neg]
  refine ⟨hb u hu.1, fun y hy z hz t ht h => ?_⟩
  obtain ⟨h1, h2⟩ := hu.2 (-y) (hb y hy) (-z) (hb z hz) t ht (by
    rw [smul_neg, smul_neg, ← neg_add, ← h, neg_neg])
  exact ⟨neg_eq_iff_eq_neg.mp h1, neg_eq_iff_eq_neg.mp h2⟩

private theorem wtop_ext_equiv {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U : V ≃ₗᵢ[ℝ] W)
    (h : (wtopExt (Metric.closedBall (0 : W) 1)).Nonempty) :
    (wtopExt (Metric.closedBall (0 : V) 1)).Nonempty := by
  obtain ⟨u, hu⟩ := h
  have hb : ∀ y ∈ Metric.closedBall (0 : V) 1, U y ∈ Metric.closedBall (0 : W) 1 := fun y hy => by
    rw [mem_closedBall_zero_iff] at hy ⊢
    rwa [U.norm_map]
  refine ⟨U.symm u, ?_, fun y hy z hz t ht h => ?_⟩
  · have h1 := hu.1
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rwa [U.symm.norm_map]
  · obtain ⟨h1, h2⟩ := hu.2 (U y) (hb y hy) (U z) (hb z hz) t ht (by
      rw [← map_smul, ← map_smul, ← map_add, ← h, U.apply_symm_apply])
    exact ⟨by rw [← h1, U.symm_apply_apply], by rw [← h2, U.symm_apply_apply]⟩

private theorem wtop_norm_le {F : StrongDual ℝ V} {c : ℝ} (h : ∀ x, ‖x‖ ≤ 1 → F x ≤ c) :
    ‖F‖ ≤ c := by
  have hc : 0 ≤ c := by
    have h1 := h 0 (by rw [norm_zero]; exact zero_le_one)
    rwa [map_zero] at h1
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hc fun x hx => ?_
  have h1 := h x hx.le
  have h2 := h (-x) (by rw [norm_neg]; exact hx.le)
  rw [map_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem wtop_norm_add {F G : StrongDual ℝ V}
    (h : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → F x + G y ≤ 1) : ‖F‖ + ‖G‖ ≤ 1 := by
  have h1 : ‖G‖ ≤ 1 - ‖F‖ := wtop_norm_le fun y hy => by
    have h2 : ‖F‖ ≤ 1 - G y := wtop_norm_le fun x hx => by linarith [h x y hx hy]
    linarith
  linarith

end Extreme

/-! ### The dual ball of `C(K)` -/

section DualBall

variable {K : Type v} [TopologicalSpace K] [CompactSpace K]

private theorem wtop_mul_le {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

private theorem wtop_state_nonneg {μ : StrongDual ℝ C(K, ℝ)} (h1 : μ 1 = 1) (hn : ‖μ‖ ≤ 1)
    {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ f := by
  have hM : 0 < ‖f‖ + 1 := by positivity
  have h2 : ‖1 - (‖f‖ + 1)⁻¹ • f‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
    change |1 - (‖f‖ + 1)⁻¹ * f x| ≤ 1
    have h3 : (‖f‖ + 1)⁻¹ * f x ≤ 1 := by
      rw [inv_mul_le_iff₀ hM, mul_one]
      linarith [(le_abs_self (f x)).trans (f.norm_coe_le_norm x)]
    have h4 : 0 ≤ (‖f‖ + 1)⁻¹ * f x := mul_nonneg (inv_nonneg.mpr hM.le) (hf x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h5 := (le_abs_self _).trans ((μ.le_opNorm _).trans (wtop_mul_le hn (norm_nonneg _) h2))
  rw [map_sub, map_smul, h1, smul_eq_mul] at h5
  have h6 : 0 ≤ (‖f‖ + 1)⁻¹ * μ f := by linarith
  exact nonneg_of_mul_nonneg_right h6 (inv_pos.mpr hM)

private theorem wtop_one_le {μ : StrongDual ℝ C(K, ℝ)} (hn : ‖μ‖ ≤ 1) : μ 1 ≤ 1 := by
  have h2 : ‖(1 : C(K, ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
    change ‖(1 : ℝ)‖ ≤ 1
    rw [norm_one]
  exact (le_abs_self _).trans ((μ.le_opNorm _).trans (wtop_mul_le hn (norm_nonneg _) h2))

private theorem wtop_dirac_ext (t : K) :
    wtopDirac t ∈ wtopExt (Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1) := by
  refine ⟨mem_closedBall_zero_iff.mpr (wtopDirac_norm_le t), fun μ hμ ν hν s hs h => ?_⟩
  rw [mem_closedBall_zero_iff] at hμ hν
  have h1 : ∀ f : C(K, ℝ), f t = (1 - s) * μ f + s * ν f := fun f =>
    congrArg (fun Λ : StrongDual ℝ C(K, ℝ) => Λ f) h
  have h2 : (1 : ℝ) = (1 - s) * μ 1 + s * ν 1 := h1 1
  have h3 := wtop_one_le hμ
  have h4 := wtop_one_le hν
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have m1 : μ 1 = 1 := le_antisymm h3 (by nlinarith [hs.1])
  have n1 : ν 1 = 1 := le_antisymm h4 (by nlinarith [hs.1])
  have key : ∀ f : C(K, ℝ), μ f = f t ∧ ν f = f t := by
    intro f
    let c : C(K, ℝ) := f - f t • 1
    let a : C(K, ℝ) := ⟨fun x => |c x|, c.continuous.abs⟩
    have ha : ∀ x, 0 ≤ a x := fun x => abs_nonneg _
    have hat : a t = 0 := by
      change |f t - f t * 1| = 0
      rw [mul_one, sub_self, abs_zero]
    have h5 := h1 a
    have p1 := wtop_state_nonneg m1 hμ ha
    have p2 := wtop_state_nonneg n1 hν ha
    rw [hat] at h5
    have q1 : μ a = 0 := le_antisymm (by nlinarith [mul_nonneg hs.1.le p2]) p1
    have q2 : ν a = 0 := le_antisymm (by nlinarith [mul_nonneg hs1.le p1, hs.1]) p2
    have gen : ∀ Λ : StrongDual ℝ C(K, ℝ), Λ 1 = 1 → ‖Λ‖ ≤ 1 → Λ a = 0 → Λ f = f t := by
      intro Λ l1 l2 l3
      have r1 := wtop_state_nonneg l1 l2 (f := a - c) fun x => sub_nonneg.mpr (le_abs_self (c x))
      have r2 := wtop_state_nonneg l1 l2 (f := a + c) fun x => by
        change 0 ≤ |c x| + c x
        linarith [neg_abs_le (c x)]
      have r3 : Λ c = Λ f - f t := by
        change Λ (f - f t • 1) = _
        rw [map_sub, map_smul, l1, smul_eq_mul, mul_one]
      rw [map_sub, l3, r3] at r1
      rw [map_add, l3, r3] at r2
      linarith
    exact ⟨gen μ m1 hμ q1, gen ν n1 hν q2⟩
  exact ⟨ContinuousLinearMap.ext fun f => (key f).1, ContinuousLinearMap.ext fun f => (key f).2⟩

private theorem wtop_ck_scale {Λ : StrongDual ℝ C(K, ℝ)}
    (hΛ : Λ ∈ wtopExt (Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1)) (hn : ‖Λ‖ = 1)
    {g : C(K, ℝ)} (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) : ∃ c : ℝ, ∀ f, Λ (g * f) = c * Λ f := by
  let F : StrongDual ℝ C(K, ℝ) := Λ.comp (ContinuousLinearMap.mul ℝ C(K, ℝ) g)
  let G : StrongDual ℝ C(K, ℝ) := Λ.comp (ContinuousLinearMap.mul ℝ C(K, ℝ) (1 - g))
  have h1 : Λ = F + G := ContinuousLinearMap.ext fun f => by
    change Λ f = Λ (g * f) + Λ ((1 - g) * f)
    rw [← map_add, ← add_mul, add_sub_cancel, one_mul]
  have h2 : ‖F‖ + ‖G‖ ≤ 1 := wtop_norm_add fun f k hf hk => by
    change Λ (g * f) + Λ ((1 - g) * k) ≤ 1
    rw [← map_add]
    refine (le_abs_self _).trans ((Λ.le_opNorm _).trans
      (wtop_mul_le hn.le (norm_nonneg _) ((ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_)))
    have h3 := abs_le.mp ((f.norm_coe_le_norm x).trans hf)
    have h4 := abs_le.mp ((k.norm_coe_le_norm x).trans hk)
    obtain ⟨h5, h6⟩ := hg x
    change |g x * f x + (1 - g x) * k x| ≤ 1
    exact abs_le.mpr ⟨by nlinarith [h3.1, h4.1], by nlinarith [h3.2, h4.2]⟩
  exact ⟨‖F‖, fun f => congrArg (fun Ψ : StrongDual ℝ C(K, ℝ) => Ψ f)
    (wtop_ext_split hΛ hn h1 h2)⟩

private theorem wtop_ck_mul {Λ : StrongDual ℝ C(K, ℝ)}
    (hΛ : Λ ∈ wtopExt (Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1)) (hn : ‖Λ‖ = 1)
    (h f : C(K, ℝ)) : Λ (h * f) * Λ 1 = Λ h * Λ f := by
  let M : ℝ := ‖h‖ + 1
  have hM : 0 < 2 * M := by positivity
  let g : C(K, ℝ) := (2 * M)⁻¹ • (h + M • 1)
  have hg : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x => by
    have h1 := abs_le.mp (h.norm_coe_le_norm x)
    change (2 * M)⁻¹ * (h x + M * 1) ∈ Icc (0 : ℝ) 1
    refine ⟨mul_nonneg (inv_nonneg.mpr hM.le) ?_, ?_⟩
    · change 0 ≤ h x + (‖h‖ + 1) * 1
      linarith [h1.1]
    · rw [inv_mul_le_iff₀ hM]
      change h x + (‖h‖ + 1) * 1 ≤ 2 * (‖h‖ + 1) * 1
      linarith [h1.2]
  obtain ⟨c, hc⟩ := wtop_ck_scale hΛ hn hg
  have h2 : h = (2 * M) • g - M • 1 := by
    change h = (2 * M) • (2 * M)⁻¹ • (h + M • 1) - M • 1
    rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul, add_sub_cancel_right]
  have h3 : ∀ k, Λ (h * k) = (2 * M * c - M) * Λ k := fun k => by
    have h5 : ∀ u : C(K, ℝ), ((2 * M) • u - M • 1) * k = (2 * M) • (u * k) - M • k := fun u => by
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    calc Λ (h * k) = Λ ((2 * M) • (g * k) - M • k) := by rw [← h5 g, ← h2]
      _ = _ := by
          rw [map_sub, map_smul, map_smul, hc, smul_eq_mul, smul_eq_mul]
          ring
  have h4 := h3 1
  rw [mul_one] at h4
  rw [h3, h4]
  ring

/-- **Proposition (the dual ball of `C(K)`).** Let `K` be a compact Hausdorff space. The extreme
points of the closed unit ball of `C(K)*` are the measures `δ_t` and `-δ_t` for `t ∈ K`. In Lean:
`δ_t` is the functional `u ↦ u(t)`, the scalars are real, and `K` is not empty; for `K = ∅` the dual
is `{0}`, and `0` is an extreme point of its ball. -/
@[book "prop:wtop-extreme-ck"]
theorem wtop_extreme_ck [T2Space K] [Nonempty K] :
    wtopExt (Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1) =
      range wtopDirac ∪ range fun t : K => -wtopDirac t := by
  refine Subset.antisymm (fun Λ hΛ => ?_) ?_
  swap
  · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact wtop_dirac_ext t
    · exact wtop_ext_neg (wtop_dirac_ext t)
  obtain ⟨t₀⟩ := ‹Nonempty K›
  have hnt : Nontrivial (StrongDual ℝ C(K, ℝ)) := ⟨wtopDirac t₀, 0, fun h => by
    have h1 : (1 : ℝ) = 0 := congrArg (fun Λ : StrongDual ℝ C(K, ℝ) => Λ 1) h
    exact one_ne_zero h1⟩
  have hn : ‖Λ‖ = 1 := wtop_ext_norm hΛ
  have hmul := wtop_ck_mul hΛ hn
  have ha : Λ 1 ≠ 0 := by
    intro h0
    have h1 : Λ = 0 := ContinuousLinearMap.ext fun f => by
      have h2 := hmul f f
      rw [h0, mul_zero] at h2
      exact mul_self_eq_zero.mp h2.symm
    rw [h1, norm_zero] at hn
    exact zero_ne_one hn
  let χ : WeakDual ℝ C(K, ℝ) := StrongDual.toWeakDual ((Λ 1)⁻¹ • Λ)
  have hχ : ∀ f, χ f = (Λ 1)⁻¹ * Λ f := fun f => rfl
  have hχm : χ ∈ WeakDual.characterSpace ℝ C(K, ℝ) := by
    refine ⟨fun h => ?_, fun f k => ?_⟩
    · have h1 := hχ 1
      rw [h, inv_mul_cancel₀ ha] at h1
      exact zero_ne_one h1
    · rw [hχ, hχ, hχ]
      field_simp
      linarith [hmul f k]
  obtain ⟨t, ht⟩ := (WeakDual.CharacterSpace.continuousMapEval_bijective K ℝ).2 ⟨χ, hχm⟩
  have h1 : ∀ f, Λ f = Λ 1 * f t := fun f => by
    have h2 : f t = χ f := congrArg (fun ψ : WeakDual.characterSpace ℝ C(K, ℝ) => ψ f) ht
    rw [h2, hχ, mul_inv_cancel_left₀ ha]
  have h2 : Λ = Λ 1 • wtopDirac t := ContinuousLinearMap.ext h1
  have h3 : Λ 1 ≤ 1 := wtop_one_le hn.le
  have h4 : (-Λ) 1 ≤ 1 := wtop_one_le (by rw [norm_neg]; exact hn.le)
  have h5 : 1 ≤ |Λ 1| := by
    calc (1 : ℝ) = ‖Λ 1 • wtopDirac t‖ := by rw [← h2, hn]
      _ ≤ |Λ 1| * 1 := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (wtopDirac_norm_le t) (norm_nonneg _)
      _ = |Λ 1| := mul_one _
  have h6 : -Λ 1 ≤ 1 := h4
  rcases le_abs.mp h5 with h7 | h7
  · exact Or.inl ⟨t, by rw [h2, le_antisymm h3 h7, one_smul]⟩
  · refine Or.inr ⟨t, ?_⟩
    have h8 : Λ 1 = -1 := by linarith
    change -wtopDirac t = Λ
    rw [h2, h8, neg_one_smul]

/-- **Theorem (Stone-Weierstrass by extreme points).** Let `K` be a compact Hausdorff space, and let
`𝒜` be a subalgebra of `C(K)` that contains the constants and separates the points of `K`. Then `𝒜`
is dense in `C(K)`. In Lean: the scalars are real, and a `Subalgebra` contains the constants by
definition. The book proves this with extreme points; here the proof is the one of Mathlib, which
approximates `|t|` by polynomials. -/
@[book "thm:wtop-de-branges"]
theorem wtop_de_branges (𝒜 : Subalgebra ℝ C(K, ℝ)) (h : 𝒜.SeparatesPoints) :
    Dense (𝒜 : Set C(K, ℝ)) := by
  have h1 := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints 𝒜 h
  rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, h1]
  rfl

end DualBall

/-! ### Spaces that are not duals -/

section NotDual

open MeasureTheory
open scoped ENNReal

private theorem wtop_c0_no_ext : wtopExt (Metric.closedBall (0 : bspC0) 1) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (mem_bspC0.mp x.2) (1 / 2) (by norm_num))
  have hN1 := hN N le_rfl
  rw [dist_zero_right] at hN1
  let e : lp (fun _ : ℕ => ℝ) ∞ := lp.single ∞ N (1 / 2 : ℝ)
  have he0 : e N = 1 / 2 := by
    change (lp.single ∞ N (1 / 2 : ℝ) : lp (fun _ : ℕ => ℝ) ∞) N = 1 / 2
    rw [lp.single_apply, Pi.single_eq_same]
  have he1 : ∀ i, i ≠ N → e i = 0 := fun i hi => by
    change (lp.single ∞ N (1 / 2 : ℝ) : lp (fun _ : ℕ => ℝ) ∞) i = 0
    rw [lp.single_apply, Pi.single_eq_of_ne hi]
  let d : bspC0 := ⟨e, mem_bspC0.mpr <| tendsto_const_nhds.congr' <|
    (eventually_gt_atTop N).mono fun m hm => (he1 m hm.ne').symm⟩
  have hxi : ∀ i, |x.1 i| ≤ 1 := fun i => (lp.norm_apply_le_norm (by simp) x.1 i).trans hx1
  have hd : d = 0 := by
    have hz : ∀ z : bspC0, (∀ i, |z.1 i| ≤ 1) → z ∈ Metric.closedBall (0 : bspC0) 1 := fun z h => by
      rw [mem_closedBall_zero_iff]
      change ‖z.1‖ ≤ 1
      exact lp.norm_le_of_forall_le zero_le_one h
    refine wtop_ext_symm hx (hz _ fun i => ?_) (hz _ fun i => ?_)
    · change |x.1 i + e i| ≤ 1
      rcases eq_or_ne i N with rfl | hi
      · rw [he0]
        have h1 := abs_lt.mp hN1
        exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · rw [he1 i hi, add_zero]
        exact hxi i
    · change |x.1 i - e i| ≤ 1
      rcases eq_or_ne i N with rfl | hi
      · rw [he0]
        have h1 := abs_lt.mp hN1
        exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · rw [he1 i hi, sub_zero]
        exact hxi i
  have h2 : e N = 0 := by
    have h3 : e = 0 := congrArg Subtype.val hd
    rw [h3]
    rfl
  rw [he0] at h2
  norm_num at h2

private theorem wtop_half (f : ℝ → ℝ) (hf : Integrable f unitVol) (h1 : ∫ t, f t ∂unitVol = 1) :
    ∃ s, ∫ t in Iic s, f t ∂unitVol = 1 / 2 := by
  have h2 : ∀ b, ∫ t in Iic b, f t ∂unitVol =
      (∫ t in Iic (0 : ℝ), f t ∂unitVol) + ∫ t in (0 : ℝ)..b, f t ∂unitVol := fun b => by
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn, add_sub_cancel]
  have hc : Continuous fun b => ∫ t in Iic b, f t ∂unitVol :=
    (continuous_const.add (hf.continuous_primitive 0)).congr fun b => (h2 b).symm
  have h3 : ∫ t in Iic (0 : ℝ), f t ∂unitVol = 0 := by
    refine setIntegral_measure_zero _ ?_
    rw [Measure.restrict_apply measurableSet_Iic]
    refine measure_mono_null (t := {0}) (fun t ht => ?_) (measure_singleton 0)
    exact le_antisymm ht.1 ht.2.1
  have h4 : ∫ t in Iic (1 : ℝ), f t ∂unitVol = 1 := by
    rw [Measure.restrict_eq_self_of_ae_mem
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ht.2), h1]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc _ _ by
      rw [h3, h4]
      exact ⟨by norm_num, by norm_num⟩)
  exact ⟨s, hs⟩

private theorem wtop_l1_no_ext : wtopExt (Metric.closedBall (0 : Lp ℝ 1 unitVol) 1) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun f hf => ?_
  have hnt : Nontrivial (Lp ℝ 1 unitVol) := by
    refine ⟨indicatorConstLp 1 MeasurableSet.univ (measure_ne_top _ _) (1 : ℝ), 0, fun h => ?_⟩
    have h1 := congrArg norm h
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, norm_zero, measureReal_restrict_apply
      MeasurableSet.univ, univ_inter, Real.volume_real_Icc] at h1
    norm_num at h1
  have hn : ‖f‖ = 1 := wtop_ext_norm hf
  have hfi : Integrable f unitVol := L1.integrable_coeFn f
  rw [L1.norm_eq_integral_norm] at hn
  obtain ⟨s, hs⟩ := wtop_half (fun t => ‖f t‖) hfi.norm hn
  let σ : ℝ → ℝ := fun t => if t ≤ s then f t else -f t
  have hσ : Integrable σ unitVol := by
    have h1 : σ = (Iic s).piecewise f (-f) := by
      ext t
      by_cases ht : t ≤ s
      · rw [piecewise_eq_of_mem _ _ _ (mem_Iic.mpr ht)]
        exact ite_eq_left ht
      · rw [piecewise_eq_of_notMem _ _ _ (fun h => ht h)]
        exact ite_eq_right ht
    rw [h1]
    exact Integrable.piecewise measurableSet_Iic.nullMeasurableSet hfi.integrableOn
      hfi.neg.integrableOn
  let d : Lp ℝ 1 unitVol := hσ.toL1 σ
  have hd : d =ᵐ[unitVol] σ := hσ.coeFn_toL1
  have p1 : ‖f + d‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have h1 : ∫ t, ‖(f + d : Lp ℝ 1 unitVol) t‖ ∂unitVol =
        ∫ t, (Iic s).indicator (fun t => 2 * ‖f t‖) t ∂unitVol := by
      refine integral_congr_ae ?_
      filter_upwards [hd, Lp.coeFn_add f d] with t h2 h3
      rw [h3, Pi.add_apply, h2]
      by_cases ht : t ≤ s
      · rw [indicator_of_mem (mem_Iic.mpr ht), show σ t = f t from ite_eq_left ht, ← two_mul,
          norm_mul, Real.norm_two]
      · rw [indicator_of_notMem (fun h => ht h), show σ t = -f t from ite_eq_right ht,
          add_neg_cancel, norm_zero]
    rw [h1, integral_indicator measurableSet_Iic, integral_const_mul, hs]
    norm_num
  have p2 : ‖f + d‖ + ‖f - d‖ = 2 * 1 := by
    rw [← hn, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
      ← integral_add (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hd, Lp.coeFn_add f d, Lp.coeFn_sub f d] with t h2 h3 h4
    rw [h3, h4, Pi.add_apply, Pi.sub_apply, h2]
    by_cases ht : t ≤ s
    · rw [show σ t = f t from ite_eq_left ht, sub_self, norm_zero, add_zero, ← two_mul, norm_mul,
        Real.norm_two]
    · rw [show σ t = -f t from ite_eq_right ht, add_neg_cancel, norm_zero, zero_add, sub_neg_eq_add,
        ← two_mul, norm_mul, Real.norm_two]
  have h0 : d = 0 := by
    refine wtop_ext_symm hf ?_ ?_ <;> rw [mem_closedBall_zero_iff]
    · exact p1.le
    · linarith
  have h1 : ∫ t, ‖f t‖ ∂unitVol = 0 := by
    have h2 : ‖d‖ = 0 := by rw [h0, norm_zero]
    rw [L1.norm_eq_integral_norm] at h2
    refine Eq.trans (integral_congr_ae ?_) h2
    filter_upwards [hd] with t h3
    rw [h3]
    by_cases ht : t ≤ s
    · rw [show σ t = f t from ite_eq_left ht]
    · rw [show σ t = -f t from ite_eq_right ht, norm_neg]
  rw [hn] at h1
  exact one_ne_zero h1

private theorem wtop_dual_ext (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (wtopExt (Metric.closedBall (0 : StrongDual ℝ Y) 1)).Nonempty :=
  (wtop_krein_milman.2 _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (convex_closedBall _ _)
    (wtop_alaoglu ℝ Y)).1

/-- **Proposition (spaces that are not duals).**

1. For each normed space `Y`, the closed unit ball of `Y*` has an extreme point.
2. The closed unit balls of `c₀` and of `L¹[0, 1]` have no extreme points.
3. Neither `c₀` nor `L¹[0, 1]` is isometrically isomorphic to the dual of a normed space.

In Lean: the scalars are real. -/
@[book "prop:wtop-c0-not-dual"]
theorem wtop_c0_not_dual :
    (∀ (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      (wtopExt (Metric.closedBall (0 : StrongDual ℝ Y) 1)).Nonempty) ∧
    (wtopExt (Metric.closedBall (0 : bspC0) 1) = ∅ ∧
      wtopExt (Metric.closedBall (0 : Lp ℝ 1 unitVol) 1) = ∅) ∧
    ∀ (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      IsEmpty (bspC0 ≃ₗᵢ[ℝ] StrongDual ℝ Y) ∧ IsEmpty (Lp ℝ 1 unitVol ≃ₗᵢ[ℝ] StrongDual ℝ Y) := by
  refine ⟨fun Y _ _ => wtop_dual_ext Y, ⟨wtop_c0_no_ext, wtop_l1_no_ext⟩, fun Y _ _ =>
    ⟨⟨fun U => ?_⟩, ⟨fun U => ?_⟩⟩⟩
  · have h1 := wtop_ext_equiv U (wtop_dual_ext Y)
    rw [wtop_c0_no_ext] at h1
    exact not_nonempty_empty h1
  · have h1 := wtop_ext_equiv U (wtop_dual_ext Y)
    rw [wtop_l1_no_ext] at h1
    exact not_nonempty_empty h1

end NotDual

end Math3.N7
