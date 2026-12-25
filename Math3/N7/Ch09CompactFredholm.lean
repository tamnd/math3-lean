/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Math3.N7.Ch04HahnBanach
import Math3.N7.Ch07WeakTopologies
import Math3.N7.Ch08Spectrum

/-!
# N7 Chapter 9: Compact and Fredholm operators

The statements of Chapter 9 of N7 Functional Analysis. The scalars are `𝕜 = ℝ` or `𝕜 = ℂ`, and the
spectrum has complex scalars. A compact operator is `IsCompactOperator` of Mathlib. For a compact
operator `T` and a number `z`, the operator `z - T` is written as `z • 1 - T`. The adjoint `T'` is
`fredAdjoint T`, and for complex scalars it is the operator `sptrBanachAdjoint T` of Chapter 8.

Not stated here:

* `lem:fred-brouwer-convex`: Mathlib has no fixed point theorem of Brouwer.
* `thm:fred-schauder-fixed-point`: the proof of the book rests on the theorem of Brouwer.
* `cor:fred-peano`: the proof of the book uses the fixed point theorem of Schauder, and Mathlib has
  only the theorem of Picard and Lindelöf, which needs a Lipschitz condition.
* `cor:fred-nonlinear`: it is an application of the fixed point theorem of Schauder.
-/

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Math3.N7

universe u v w v' w'

/-! ### Compact operators -/

section Compact

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private theorem fred_norm_le {f : X →L[𝕜] Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  refine f.opNorm_le_bound hC fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, norm_zero, norm_zero, mul_zero]
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := h (((‖x‖ : ℝ) : 𝕜)⁻¹ • x) (by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ h0.ne'])
  rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_le_iff₀ h0] at h1
  exact h1.trans_eq (mul_comm _ _)

private theorem fred_image_compact {T : X →L[𝕜] Y} (hT : IsCompactOperator T) (r : ℝ) :
    ∃ K : Set Y, IsCompact K ∧ ∀ x, ‖x‖ ≤ r → T x ∈ K := by
  obtain ⟨K, hK, hK1⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := (T : X →ₗ[𝕜] Y)) hT r
  exact ⟨K, hK, fun x hx => hK1 ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩⟩

/-- Let `X` and `Y` be normed spaces. A bounded operator `F ∈ B(X, Y)` is a **finite rank operator**
if its range has finite dimension. -/
@[book "def:fred-finite-rank"]
def FredFiniteRank (F : X →L[𝕜] Y) : Prop := FiniteDimensional 𝕜 F.range

/-- The **rank** of a finite rank operator is the dimension of its range.

In Lean: the rank is defined for each operator, and it is `0` if the dimension is infinite. -/
@[book "def:fred-finite-rank"]
noncomputable def fredRank (F : X →L[𝕜] Y) : ℕ := Module.finrank 𝕜 F.range

/-- A finite rank operator is compact. -/
theorem fred_finite_rank_compact {F : X →L[𝕜] Y} (hF : FredFiniteRank F) :
    IsCompactOperator F := by
  have h1 : FiniteDimensional 𝕜 F.range := hF
  have h2 : ProperSpace F.range := FiniteDimensional.proper 𝕜 F.range
  exact (isCompactOperator_of_locallyCompactSpace_rng F.range.subtypeL).comp_clm
    (F.codRestrict F.range fun x => ⟨x, rfl⟩)

/-- **Proposition (the compact operators form a closed ideal).** Let `X`, `Y` and `Z` be Banach
spaces.

1. The compact operators from `X` to `Y` form a closed subspace of `B(X, Y)`.
2. Let `T ∈ B(X, Y)` be compact, and let `R ∈ B(W, X)` and `Q ∈ B(Y, Z)`, where `W` is a normed
   space. Then `T R` and `Q T` are compact.

In Lean: only the space `Y` has to be complete. -/
@[book "prop:fred-ideal"]
theorem fred_ideal [CompleteSpace Y] :
    (∃ S : Submodule 𝕜 (X →L[𝕜] Y), (∀ T, T ∈ S ↔ IsCompactOperator T) ∧
      IsClosed (S : Set (X →L[𝕜] Y))) ∧
    ∀ T : X →L[𝕜] Y, IsCompactOperator T →
      (∀ {W : Type v'} [NormedAddCommGroup W] [NormedSpace 𝕜 W] (R : W →L[𝕜] X),
        IsCompactOperator (T ∘L R)) ∧
      ∀ {Z : Type w'} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (Q : Y →L[𝕜] Z),
        IsCompactOperator (Q ∘L T) :=
  ⟨⟨compactOperator (RingHom.id 𝕜) X Y, fun _ => Iff.rfl, isClosed_setOfPred_isCompactOperator⟩,
    fun _ hT => ⟨fun R => hT.comp_clm R, fun Q => hT.clm_comp Q⟩⟩

/-- **Proposition (compact operators map weak limits to limits).** Let `X` and `Y` be normed spaces,
and let `T : X → Y` be compact. If `x_n ⇀ x` in `X`, then `‖T x_n - T x‖ → 0`. -/
@[book "prop:fred-weak-to-norm"]
theorem fred_weak_to_norm {T : X →L[𝕜] Y} (hT : IsCompactOperator T) {x : ℕ → X} {a : X}
    (hx : WtopTendsto 𝕜 x atTop a) : Tendsto (fun n => ‖T (x n) - T a‖) atTop (𝓝 0) := by
  rw [← tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨M, hM⟩ := (wtop_bounded hx).1
  obtain ⟨K, hK, hK1⟩ := fred_image_compact hT M
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => T (x (ns n)))
    fun n => hK1 _ (hM _)
  have h1 : y = T a := by
    by_contra h
    obtain ⟨g, hg⟩ := SeparatingDual.exists_separating_of_ne (R := 𝕜) h
    have h2 := (wtopTendsto_iff.mp hx (g ∘L T)).comp (hns.comp hφ.tendsto_atTop)
    exact hg (tendsto_nhds_unique ((g.continuous.tendsto y).comp hy) h2)
  exact ⟨φ, h1 ▸ hy⟩

/-- **Proposition (finite rank approximation in Hilbert space).** Let `X` be a normed space, let `H`
be a Hilbert space, and let `T : X → H` be compact. For each `ε > 0` there is a finite rank operator
`F` with `‖T - F‖ ≤ ε`.

In Lean: `H` does not have to be complete. -/
@[book "prop:fred-finite-rank-limit"]
theorem fred_finite_rank_limit {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {T : X →L[𝕜] H} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : X →L[𝕜] H, FredFiniteRank F ∧ ‖T - F‖ ≤ ε := by
  obtain ⟨K, hK, hK1⟩ := fred_image_compact hT 1
  obtain ⟨t, -, ht, ht1⟩ := hK.finite_cover_balls hε
  let V := Submodule.span 𝕜 t
  have hV : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 ht
  refine ⟨V.starProjection ∘L T, ?_, fred_norm_le hε.le fun x hx => ?_⟩
  · have h1 : (V.starProjection ∘L T).range ≤ V := by
      rintro _ ⟨x, rfl⟩
      exact V.starProjection_apply_mem (T x)
    exact Submodule.finiteDimensional_of_le h1
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht1 (hK1 x hx))
    change ‖T x - V.starProjection (T x)‖ ≤ ε
    rw [V.starProjection_minimal]
    refine (ciInf_le ⟨0, ?_⟩ (⟨y, Submodule.subset_span hy⟩ : V)).trans ?_
    · rintro _ ⟨w, rfl⟩
      exact norm_nonneg _
    · rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hxy).le

/-- The **Banach space adjoint** `T' : Y* → X*` with `T' g = g ∘ T`, for real or complex scalars. -/
noncomputable def fredAdjoint (T : X →L[𝕜] Y) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip T

theorem fredAdjoint_apply (T : X →L[𝕜] Y) (g : StrongDual 𝕜 Y) (x : X) :
    fredAdjoint T g x = g (T x) :=
  rfl

/-- For complex scalars, `T'` is the adjoint of Chapter 8. -/
theorem fredAdjoint_complex {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) :
    fredAdjoint T = sptrBanachAdjoint T :=
  rfl

private theorem fred_adjoint_compact {T : X →L[𝕜] Y} (hT : IsCompactOperator T) :
    IsCompactOperator (fredAdjoint T) := by
  obtain ⟨K, hK, hK1⟩ := fred_image_compact hT 1
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (fredAdjoint T : StrongDual 𝕜 Y →ₗ[𝕜] StrongDual 𝕜 X) one_pos).mpr ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨t, -, ht, ht1⟩ := hK.finite_cover_balls hε'
  have : Fintype t := ht.fintype
  let E : StrongDual 𝕜 Y →L[𝕜] (t → 𝕜) :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.apply 𝕜 𝕜 (y : Y)
  have h1 : TotallyBounded (E '' Metric.closedBall 0 1) := by
    have h2 : Bornology.IsBounded (E '' Metric.closedBall 0 1) :=
      E.lipschitzWith.isBounded_image Metric.isBounded_closedBall
    exact h2.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨s, hs, hs1, hs2⟩ := Set.exists_subset_image_finite_and.mp
    (Metric.finite_approx_of_totallyBounded h1 (ε / 4) hε')
  refine ⟨fredAdjoint T '' s, hs1.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hfg⟩ := mem_iUnion₂.mp (hs2 ⟨f, hf, rfl⟩)
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  have hg1 : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp (hs hg)
  have hfg1 : ‖E f - E g‖ < ε / 4 := by
    rw [← dist_eq_norm]
    exact hfg
  have h3 : ‖fredAdjoint T f - fredAdjoint T g‖ ≤ 3 * (ε / 4) := by
    refine fred_norm_le (by positivity) fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht1 (hK1 x hx))
    have h4 : ‖T x - y‖ ≤ ε / 4 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hxy).le
    have h5 : ‖f (T x - y)‖ ≤ ε / 4 :=
      (f.le_of_opNorm_le hf1 _).trans ((one_mul _).trans_le h4)
    have h6 : ‖g (T x - y)‖ ≤ ε / 4 :=
      (g.le_of_opNorm_le hg1 _).trans ((one_mul _).trans_le h4)
    have h7 : ‖f y - g y‖ ≤ ε / 4 :=
      (norm_le_pi_norm (E f - E g) (⟨y, hy⟩ : t)).trans hfg1.le
    have h8 : (fredAdjoint T f - fredAdjoint T g) x =
        f (T x - y) + (f y - g y) - g (T x - y) := by
      change f (T x) - g (T x) = _
      rw [map_sub f, map_sub g]
      ring
    rw [h8]
    have h9 := norm_sub_le (f (T x - y) + (f y - g y)) (g (T x - y))
    have h10 := norm_add_le (f (T x - y)) (f y - g y)
    linarith
  refine mem_iUnion₂.mpr ⟨fredAdjoint T g, ⟨g, hg, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  refine (dist_eq_norm (fredAdjoint T f) (fredAdjoint T g)).trans_lt (h3.trans_lt ?_)
  linarith

/-- **Theorem (Schauder's theorem on the adjoint).** Let `X` and `Y` be Banach spaces, and let
`T ∈ B(X, Y)`. Then `T` is compact if and only if `T'` is compact.

In Lean: only the space `Y` has to be complete. -/
@[book "thm:fred-schauder"]
theorem fred_schauder [CompleteSpace Y] (T : X →L[𝕜] Y) :
    IsCompactOperator T ↔ IsCompactOperator (fredAdjoint T) := by
  refine ⟨fred_adjoint_compact, fun h => ?_⟩
  obtain ⟨K, hK, hK1⟩ := (fred_adjoint_compact h).comp_clm (hahnJ 𝕜 X)
  have h1 : Isometry (hahnJ 𝕜 Y) :=
    AddMonoidHomClass.isometry_of_norm _ (hahn_bidual_isometry 𝕜 Y).2.2.1
  exact ⟨hahnJ 𝕜 Y ⁻¹' K, h1.isClosedEmbedding.isCompact_preimage hK, hK1⟩

end Compact

/-! ### Fredholm operators -/

section Fredholm

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable {Z : Type w'} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Let `X` and `Y` be Banach spaces. An operator `F ∈ B(X, Y)` is a **Fredholm operator** if its
kernel has finite dimension and its range has finite codimension in `Y`.

In Lean: `fred_operator_iff` shows that on Banach spaces this is the same as `IsFredholm` of
Mathlib. -/
@[book "def:fred-operator"]
def FredOperator (F : X →L[𝕜] Y) : Prop :=
  FiniteDimensional 𝕜 F.ker ∧ FiniteDimensional 𝕜 (Y ⧸ F.range)

/-- The cokernel of `F ∈ B(X, Y)` is the quotient space `Y / ran F`. The **index of a Fredholm
operator** `F` is `ind F = dim ker F - dim coker F`. -/
@[book "def:fred-index"]
noncomputable def fredIndex (F : X →L[𝕜] Y) : ℤ :=
  (Module.finrank 𝕜 F.ker : ℤ) - Module.finrank 𝕜 (Y ⧸ F.range)

private theorem fredIndex_eq (F : X →L[𝕜] Y) : fredIndex F = (F : X →ₗ[𝕜] Y).index :=
  LinearMap.index_eq_finrank_sub.symm

/-- **Lemma (a range of finite codimension is closed).** Let `X` and `Y` be Banach spaces, and let
`F ∈ B(X, Y)` have a range of finite codimension. Then `ran F` is closed. -/
@[book "lem:fred-closed-range"]
theorem fred_closed_range [CompleteSpace X] [CompleteSpace Y] (F : X →L[𝕜] Y)
    (h : FiniteDimensional 𝕜 (Y ⧸ F.range)) : IsClosed (F.range : Set Y) := by
  obtain ⟨G, hG⟩ := F.range.exists_isCompl
  have h1 : FiniteDimensional 𝕜 G := (F.range.quotientEquivOfIsCompl G hG).finiteDimensional
  have hG1 : CompleteSpace G := FiniteDimensional.completeSpace 𝕜 G
  let S : X × G →L[𝕜] Y := F.coprod G.subtypeL
  have h2 : Function.Surjective S := fun y => by
    have h3 : y ∈ F.range ⊔ G := by
      rw [hG.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨x, rfl⟩, g, hg, rfl⟩ := Submodule.mem_sup.mp h3
    exact ⟨(x, ⟨g, hg⟩), rfl⟩
  have h3 : S ⁻¹' (F.range : Set Y) = {p | p.2 = 0} := by
    ext ⟨x, g⟩
    constructor
    · intro h4
      have h5 : F x + (g : Y) ∈ F.range := h4
      have h6 : (g : Y) ∈ F.range :=
        (Submodule.add_mem_iff_right F.range (show F x ∈ F.range from ⟨x, rfl⟩)).mp h5
      exact Subtype.ext (Submodule.disjoint_def.mp hG.disjoint _ h6 g.2)
    · intro h4
      have h5 : g = 0 := h4
      exact ⟨x, by rw [h5]; exact (add_zero (F x)).symm⟩
  rw [← (S.isQuotientMap h2).isClosed_preimage, h3]
  exact isClosed_eq continuous_snd continuous_const

/-- On Banach spaces, the Fredholm operators of the book are the Fredholm operators of Mathlib. -/
theorem fred_operator_iff [CompleteSpace X] [CompleteSpace Y] (F : X →L[𝕜] Y) :
    FredOperator F ↔ F.IsFredholm := by
  refine ⟨fun h => ?_, fun h => ⟨h.finite_ker, h.finite_coker⟩⟩
  have h1 := h.1
  have h2 := fred_closed_range F h.2
  have h3 : CompleteSpace F.range := h2.completeSpace_coe
  let G : X →L[𝕜] F.range := F.codRestrict F.range fun x => ⟨x, rfl⟩
  have h4 : Function.Surjective G := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  exact
    { isStrictMap := LinearMap.isStrictMap_iff_isOpenQuotientMap_rangeRestrict.mpr
        ⟨h4, G.continuous, G.isOpenMap h4⟩
      isClosed_range := h2
      finite_ker := h1
      finite_coker := h.2
      closedComplemented_ker := Submodule.ClosedComplemented.of_finiteDimensional F.ker }

/-- **Proposition (index of a product).** Let `X`, `Y` and `Z` be Banach spaces, and let
`F ∈ B(X, Y)` and `G ∈ B(Y, Z)` be Fredholm operators. Then `G F` is a Fredholm operator, and
`ind(G F) = ind F + ind G`. -/
@[book "prop:fred-index-product"]
theorem fred_index_product [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {F : X →L[𝕜] Y} {G : Y →L[𝕜] Z} (hF : FredOperator F) (hG : FredOperator G) :
    FredOperator (G ∘L F) ∧ fredIndex (G ∘L F) = fredIndex F + fredIndex G := by
  have h1 := (fred_operator_iff F).mp hF
  have h2 := (fred_operator_iff G).mp hG
  refine ⟨(fred_operator_iff _).mpr (h2.comp h1), ?_⟩
  rw [fredIndex_eq, fredIndex_eq, fredIndex_eq]
  exact (h2.index_comp h1).trans (add_comm _ _)

/-- **Proposition (the Fredholm operators form an open set).** Let `X` and `Y` be Banach spaces, and
let `F ∈ B(X, Y)` be a Fredholm operator. There is a `δ > 0` such that each `G ∈ B(X, Y)` with
`‖G - F‖ < δ` is a Fredholm operator with `ind G = ind F`. -/
@[book "prop:fred-open"]
theorem fred_open [CompleteSpace X] [CompleteSpace Y] {F : X →L[𝕜] Y} (hF : FredOperator F) :
    ∃ δ > 0, ∀ G : X →L[𝕜] Y, ‖G - F‖ < δ → FredOperator G ∧ fredIndex G = fredIndex F := by
  have h1 := (fred_operator_iff F).mp hF
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp
    (h1.eventually_nhds.and h1.eventually_nhds_index_eq)
  refine ⟨δ, hδ, fun G hG => ?_⟩
  have h3 := h2 ((dist_eq_norm G F).trans_lt hG)
  refine ⟨(fred_operator_iff G).mpr h3.1, ?_⟩
  rw [fredIndex_eq, fredIndex_eq]
  exact h3.2

private theorem fred_of_comp {A : X →L[𝕜] Y} {B : Y →L[𝕜] X} (h1 : FredOperator (B ∘L A))
    (h2 : FredOperator (A ∘L B)) : FredOperator A := by
  have h3 := h1.1
  have h4 : (A ∘L B).range.CoFG := h2.2
  have h5 : A.ker ≤ (B ∘L A).ker := fun x hx => by
    have h6 : A x = 0 := hx
    change B (A x) = 0
    rw [h6, map_zero]
  have h7 : (A ∘L B).range ≤ A.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨B x, rfl⟩
  exact ⟨Submodule.finiteDimensional_of_le h5, h4.of_le h7⟩

end Fredholm

/-! ### The Riesz theory -/

section Riesz

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem fred_seq_false {T : X →L[𝕜] X} (hT : IsCompactOperator T) {x : ℕ → X} {R ε : ℝ}
    (hε : 0 < ε) (hx : ∀ n, ‖x n‖ ≤ R) (h : ∀ j k, j < k → ε ≤ ‖T (x k) - T (x j)‖) : False := by
  obtain ⟨K, hK, hK1⟩ := fred_image_compact hT R
  obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => T (x n)) fun n => hK1 _ (hx n)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
  have h1 := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at h1
  exact absurd h1 (not_lt.mpr (h _ _ (hφ (Nat.lt_succ_self N))))

private theorem fred_riesz_lemma {E F : Submodule 𝕜 X} (hFE : F ≤ E) (hF : IsClosed (F : Set X))
    (h : ∃ x ∈ E, x ∉ F) : ∃ x ∈ E, ‖x‖ ≤ 3 ∧ ∀ y ∈ F, 1 ≤ ‖x - y‖ := by
  obtain ⟨x, hx, hxF⟩ := h
  have h2 : ‖(2 : 𝕜)‖ = 2 := RCLike.norm_ofNat 2
  obtain ⟨u, hu, hu1⟩ := riesz_lemma_of_norm_lt (c := (2 : 𝕜)) (R := 3) (F := F.comap E.subtype)
    (by rw [h2]; norm_num) (by rw [h2]; norm_num) (hF.preimage continuous_subtype_val)
    ⟨⟨x, hx⟩, hxF⟩
  exact ⟨u, u.2, hu, fun y hy => hu1 ⟨y, hFE hy⟩ hy⟩

private theorem fred_chain_up {T : X →L[𝕜] X} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε)
    {z : ℕ → 𝕜} (hz : ∀ n, ε ≤ ‖z n‖) {E : ℕ → Submodule 𝕜 X}
    (hE : ∀ n, IsClosed (E n : Set X)) (hm : Monotone E) (hs : ∀ n, ∃ x ∈ E (n + 1), x ∉ E n)
    (h : ∀ n, ∀ x ∈ E (n + 1), z n • x - T x ∈ E n) : False := by
  choose x hx1 hx2 hx3 using fun n => fred_riesz_lemma (hm n.le_succ) (hE n) (hs n)
  refine fred_seq_false hT hε hx2 fun j k hjk => ?_
  have h0 : z k ≠ 0 := norm_pos_iff.mp (hε.trans_le (hz k))
  have h1 : z k • x k - T (x k) + T (x j) ∈ E k := by
    refine (E k).add_mem (h k _ (hx1 k)) ?_
    have h2 : T (x j) = z j • x j - (z j • x j - T (x j)) := (sub_sub_cancel _ _).symm
    rw [h2]
    exact hm (Nat.succ_le_of_lt hjk) ((E (j + 1)).sub_mem ((E (j + 1)).smul_mem _ (hx1 j))
      (hm j.le_succ (h j _ (hx1 j))))
  have h2 : T (x k) - T (x j) = z k • (x k - (z k)⁻¹ • (z k • x k - T (x k) + T (x j))) := by
    rw [smul_sub, smul_inv_smul₀ h0]
    abel
  rw [h2, norm_smul]
  exact (hz k).trans (le_mul_of_one_le_right (norm_nonneg _) (hx3 k _ ((E k).smul_mem _ h1)))

private theorem fred_chain_down {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜} (hz : z ≠ 0)
    {E : ℕ → Submodule 𝕜 X} (hE : ∀ n, IsClosed (E n : Set X)) (hm : Antitone E)
    (hs : ∀ n, ∃ x ∈ E n, x ∉ E (n + 1)) (h : ∀ n, ∀ x ∈ E n, z • x - T x ∈ E (n + 1)) :
    False := by
  choose x hx1 hx2 hx3 using fun n => fred_riesz_lemma (hm n.le_succ) (hE (n + 1)) (hs n)
  refine fred_seq_false hT (norm_pos_iff.mpr hz) hx2 fun j k hjk => ?_
  have hjk1 : j + 1 ≤ k := hjk
  have h1 : z • x j - T (x j) + T (x k) ∈ E (j + 1) := by
    refine (E (j + 1)).add_mem (h j _ (hx1 j)) ?_
    have h2 : T (x k) = z • x k - (z • x k - T (x k)) := (sub_sub_cancel _ _).symm
    rw [h2]
    exact (E (j + 1)).sub_mem ((E (j + 1)).smul_mem _ (hm hjk1 (hx1 k)))
      (hm (hjk1.trans k.le_succ) (h k _ (hx1 k)))
  have h2 : T (x j) - T (x k) = z • (x j - z⁻¹ • (z • x j - T (x j) + T (x k))) := by
    rw [smul_sub, smul_inv_smul₀ hz]
    abel
  rw [norm_sub_rev, h2, norm_smul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hx3 j _ ((E (j + 1)).smul_mem _ h1))

private theorem fred_ker {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜} (hz : z ≠ 0) :
    FiniteDimensional 𝕜 (z • (1 : X →L[𝕜] X) - T).ker := by
  have h0 : IsClosed ((z • (1 : X →L[𝕜] X) - T).ker : Set X) :=
    (z • (1 : X →L[𝕜] X) - T).isClosed_ker
  have h1 : ∀ v ∈ (z • (1 : X →L[𝕜] X) - T).ker, T v = z • v := fun v hv => by
    have h2 : z • v - T v = 0 := hv
    exact (sub_eq_zero.mp h2).symm
  have h2 : ∀ v ∈ (z • (1 : X →L[𝕜] X) - T).ker,
      (T : X →ₗ[𝕜] X) v ∈ (z • (1 : X →L[𝕜] X) - T).ker := fun v hv => by
    have h3 : (T : X →ₗ[𝕜] X) v = z • v := h1 v hv
    rw [h3]
    exact Submodule.smul_mem _ _ hv
  have h3 := (IsCompactOperator.restrict (f := (T : X →ₗ[𝕜] X)) hT h2 h0).smul z⁻¹
  have h4 : z⁻¹ • ⇑((T : X →ₗ[𝕜] X).restrict h2) = id := funext fun v => Subtype.ext <| by
    change z⁻¹ • T v = v
    rw [h1 v v.2, inv_smul_smul₀ hz]
  rw [h4] at h3
  exact FiniteDimensional.of_isCompactOperator_id h3

private theorem fred_range [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜}
    (hz : z ≠ 0) : IsClosed ((z • (1 : X →L[𝕜] X) - T).range : Set X) := by
  have hN := fred_ker hT hz
  have hA : ∀ x, (z • (1 : X →L[𝕜] X) - T) x = z • x - T x := fun x => rfl
  set A := z • (1 : X →L[𝕜] X) - T
  obtain ⟨W, hW, hNW⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional A.ker).exists_isClosed_isCompl
  have h1 : ∃ n : ℕ, ∀ w ∈ W, ‖w‖ ≤ (n + 1) * ‖A w‖ := by
    by_contra! h
    choose w hwW hw using h
    have hw0 : ∀ n, 0 < ‖w n‖ := fun n => lt_of_le_of_lt (by positivity) (hw n)
    let u : ℕ → X := fun n => ((‖w n‖ : ℝ) : 𝕜)⁻¹ • w n
    have hu1 : ∀ n, ‖u n‖ = 1 := fun n => by
      change ‖((‖w n‖ : ℝ) : 𝕜)⁻¹ • w n‖ = 1
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (hw0 n).ne']
    have hu2 : ∀ n : ℕ, ‖A (u n)‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
      change ‖A (((‖w n‖ : ℝ) : 𝕜)⁻¹ • w n)‖ ≤ _
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_le_iff₀ (hw0 n),
        mul_one_div, le_div_iff₀ (by positivity), mul_comm]
      exact (hw n).le
    have hu3 : Tendsto (fun n => A (u n)) atTop (𝓝 0) :=
      squeeze_zero_norm hu2 tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨K, hK, hK1⟩ := fred_image_compact hT 1
    obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq (x := fun n => T (u n))
      fun n => hK1 _ (hu1 n).le
    have h2 : Tendsto (fun n => u (φ n)) atTop (𝓝 (z⁻¹ • y)) := by
      have h3 := ((hu3.comp hφ.tendsto_atTop).add hy).const_smul z⁻¹
      rw [zero_add] at h3
      refine h3.congr fun n => ?_
      change z⁻¹ • (A (u (φ n)) + T (u (φ n))) = _
      rw [hA, sub_add_cancel, inv_smul_smul₀ hz]
    have h3 : z⁻¹ • y ∈ W :=
      hW.mem_of_tendsto h2 (Eventually.of_forall fun n => W.smul_mem _ (hwW _))
    have h4 : A (z⁻¹ • y) = 0 :=
      tendsto_nhds_unique ((A.continuous.tendsto _).comp h2) (hu3.comp hφ.tendsto_atTop)
    have h5 : ‖z⁻¹ • y‖ = 1 := by
      refine tendsto_nhds_unique h2.norm ?_
      simp only [hu1]
      exact tendsto_const_nhds
    have h6 : z⁻¹ • y = 0 := Submodule.disjoint_def.mp hNW.disjoint _ h4 h3
    rw [h6, norm_zero] at h5
    exact zero_ne_one h5
  obtain ⟨n, hn⟩ := h1
  have hW1 : CompleteSpace W := hW.completeSpace_coe
  have h2 : AntilipschitzWith (n + 1 : ℝ≥0) (A ∘L W.subtypeL) :=
    ContinuousLinearMap.antilipschitz_of_bound _ fun w => by
      push_cast
      exact hn w w.2
  have h3 := h2.isClosed_range (A ∘L W.subtypeL).uniformContinuous
  have h4 : (A.range : Set X) = range (A ∘L W.subtypeL) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have h5 : x ∈ A.ker ⊔ W := by
        rw [hNW.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp h5
      have h6 : A m = 0 := hm
      refine ⟨⟨w, hw⟩, ?_⟩
      change A w = A (m + w)
      rw [map_add, h6, zero_add]
    · rintro _ ⟨w, rfl⟩
      exact ⟨w, rfl⟩
  rw [h4]
  exact h3

private theorem fred_pow {T : X →L[𝕜] X} (hT : IsCompactOperator T) (z : 𝕜) (k : ℕ) :
    ∃ S : X →L[𝕜] X, IsCompactOperator S ∧
      (z • (1 : X →L[𝕜] X) - T) ^ k = z ^ k • (1 : X →L[𝕜] X) - S := by
  induction k with
  | zero => exact ⟨0, isCompactOperator_zero, by rw [pow_zero, pow_zero, one_smul, sub_zero]⟩
  | succ k ih =>
    obtain ⟨S, hS, h⟩ := ih
    refine ⟨z ^ k • T + z • S - S * T,
      ((hT.smul (z ^ k)).add (hS.smul z)).sub (hS.comp_clm T), ?_⟩
    rw [pow_succ, h]
    refine ContinuousLinearMap.ext fun x => ?_
    change z ^ k • (z • x - T x) - S (z • x - T x) =
      z ^ (k + 1) • x - (z ^ k • T x + z • S x - S (T x))
    rw [map_sub S, map_smul S, smul_sub, smul_smul, ← pow_succ]
    abel

/-- **Theorem (Riesz's theorem on compact perturbations of the identity).** Let `X` be a Banach
space, let `T ∈ B(X)` be compact, and let `z ∈ 𝕜` with `z ≠ 0`.

1. The kernel of `z - T` has finite dimension.
2. The range of `z - T` is closed.
3. For each `k ≥ 1`, `(z - T)^k = z^k (I - T_k)` with a compact operator `T_k`. So parts 1 and 2
   also hold for `(z - T)^k`.

In Lean: part 3 holds also for `k = 0`. -/
@[book "thm:fred-riesz"]
theorem fred_riesz [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜}
    (hz : z ≠ 0) :
    FiniteDimensional 𝕜 (z • (1 : X →L[𝕜] X) - T).ker ∧
    IsClosed ((z • (1 : X →L[𝕜] X) - T).range : Set X) ∧
    ∀ k : ℕ, (∃ S : X →L[𝕜] X, IsCompactOperator S ∧
        (z • (1 : X →L[𝕜] X) - T) ^ k = z ^ k • (1 - S)) ∧
      FiniteDimensional 𝕜 ((z • (1 : X →L[𝕜] X) - T) ^ k).ker ∧
      IsClosed (((z • (1 : X →L[𝕜] X) - T) ^ k).range : Set X) := by
  refine ⟨fred_ker hT hz, fred_range hT hz, fun k => ?_⟩
  obtain ⟨S, hS, h⟩ := fred_pow hT z k
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
  rw [h]
  refine ⟨⟨(z ^ k)⁻¹ • S, hS.smul _, ?_⟩, fred_ker hS hzk, fred_range hS hzk⟩
  rw [smul_sub, smul_inv_smul₀ hzk]

private theorem fred_pow_apply (A : X →L[𝕜] X) (k : ℕ) (x : X) :
    (A ^ (k + 1)) x = (A ^ k) (A x) := by
  rw [pow_succ]
  rfl

private theorem fred_pow_apply' (A : X →L[𝕜] X) (k : ℕ) (x : X) :
    (A ^ (k + 1)) x = A ((A ^ k) x) := by
  rw [pow_succ']
  rfl

private theorem fred_ker_chain {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜} (hz : z ≠ 0) :
    ∃ p : ℕ, ∀ k, p ≤ k →
      ((z • (1 : X →L[𝕜] X) - T) ^ k).ker = ((z • (1 : X →L[𝕜] X) - T) ^ p).ker := by
  have hA : ∀ x, z • x - T x = (z • (1 : X →L[𝕜] X) - T) x := fun x => rfl
  set A := z • (1 : X →L[𝕜] X) - T
  have hm : Monotone fun k => (A ^ k).ker := monotone_nat_of_le_succ fun k x hx => by
    have h1 : (A ^ k) x = 0 := hx
    change (A ^ (k + 1)) x = 0
    rw [fred_pow_apply', h1, map_zero]
  have h1 : ∃ p, (A ^ (p + 1)).ker ≤ (A ^ p).ker := by
    by_contra h
    refine fred_chain_up hT (norm_pos_iff.mpr hz) (z := fun _ => z) (fun _ => le_rfl)
      (E := fun k => (A ^ k).ker) (fun k => (A ^ k).isClosed_ker) hm
      (fun n => IsConcreteLE.not_le_iff_exists.mp fun h2 => h ⟨n, h2⟩) fun n x hx => ?_
    have h2 : (A ^ (n + 1)) x = 0 := hx
    change (A ^ n) (z • x - T x) = 0
    rw [hA, ← fred_pow_apply, h2]
  obtain ⟨p, hp⟩ := h1
  have h2 : ∀ k, (A ^ (p + k)).ker ≤ (A ^ p).ker := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      intro x hx
      have h3 : (A ^ (p + k + 1)) x = 0 := hx
      rw [fred_pow_apply] at h3
      have h4 : (A ^ p) (A x) = 0 := ih h3
      refine hp ?_
      change (A ^ (p + 1)) x = 0
      rw [fred_pow_apply, h4]
  refine ⟨p, fun k hk => le_antisymm ?_ (hm hk)⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact h2 j

private theorem fred_range_chain [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T)
    {z : 𝕜} (hz : z ≠ 0) :
    ∃ q : ℕ, ∀ k, q ≤ k →
      ((z • (1 : X →L[𝕜] X) - T) ^ k).range = ((z • (1 : X →L[𝕜] X) - T) ^ q).range := by
  have hA : ∀ x, z • x - T x = (z • (1 : X →L[𝕜] X) - T) x := fun x => rfl
  have hcl : ∀ k : ℕ, IsClosed (((z • (1 : X →L[𝕜] X) - T) ^ k).range : Set X) :=
    fun k => ((fred_riesz hT hz).2.2 k).2.2
  set A := z • (1 : X →L[𝕜] X) - T
  have hm : Antitone fun k => (A ^ k).range := antitone_nat_of_succ_le fun k => by
    rintro _ ⟨x, rfl⟩
    exact ⟨A x, (fred_pow_apply A k x).symm⟩
  have h1 : ∃ q, (A ^ q).range ≤ (A ^ (q + 1)).range := by
    by_contra h
    refine fred_chain_down hT hz (E := fun k => (A ^ k).range) hcl hm
      (fun n => IsConcreteLE.not_le_iff_exists.mp fun h2 => h ⟨n, h2⟩) fun n x hx => ?_
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, fred_pow_apply' A n y⟩
  obtain ⟨q, hq⟩ := h1
  have h2 : ∀ k, (A ^ q).range ≤ (A ^ (q + k)).range := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      intro x hx
      obtain ⟨y, rfl⟩ := hq hx
      obtain ⟨w, hw⟩ := ih ⟨y, rfl⟩
      have h3 : (A ^ (q + k)) w = (A ^ q) y := hw
      refine ⟨w, ?_⟩
      change (A ^ (q + k + 1)) w = (A ^ (q + 1)) y
      rw [fred_pow_apply', fred_pow_apply', h3]
  refine ⟨q, fun k hk => le_antisymm (hm hk) ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact h2 j

/-- **Proposition (the chains stop).** Let `X` be a Banach space and let `T ∈ B(X)` be compact. Put
`N_k = ker (I - T)^k` and `R_k = ran (I - T)^k`. There are integers `p, q ≥ 0` with `N_k = N_p` for
each `k ≥ p` and `R_k = R_q` for each `k ≥ q`. -/
@[book "prop:fred-chains"]
theorem fred_chains [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) :
    (∃ p : ℕ, ∀ k, p ≤ k → ((1 - T) ^ k).ker = ((1 - T) ^ p).ker) ∧
    ∃ q : ℕ, ∀ k, q ≤ k → ((1 - T) ^ k).range = ((1 - T) ^ q).range := by
  have h1 := fred_ker_chain hT (one_ne_zero (α := 𝕜))
  have h2 := fred_range_chain hT (one_ne_zero (α := 𝕜))
  rw [one_smul] at h1 h2
  exact ⟨h1, h2⟩

private theorem fred_decompose [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T)
    {z : 𝕜} (hz : z ≠ 0) :
    ∃ k : ℕ, k ≠ 0 ∧ IsCompl ((z • (1 : X →L[𝕜] X) - T) ^ k).ker
      ((z • (1 : X →L[𝕜] X) - T) ^ k).range := by
  obtain ⟨p, hp⟩ := fred_ker_chain hT hz
  obtain ⟨q, hq⟩ := fred_range_chain hT hz
  set A := z • (1 : X →L[𝕜] X) - T
  let k := p + q + 1
  have hkp : p ≤ k := by omega
  have hkq : q ≤ k := by omega
  have h1 : (A ^ (k + k)).ker = (A ^ k).ker :=
    (hp _ (hkp.trans (Nat.le_add_left k k))).trans (hp _ hkp).symm
  have h2 : (A ^ k).range = (A ^ (k + k)).range :=
    (hq _ hkq).trans (hq _ (hkq.trans (Nat.le_add_left k k))).symm
  have h3 : ∀ x, (A ^ (k + k)) x = (A ^ k) ((A ^ k) x) := fun x => by
    rw [pow_add]
    rfl
  refine ⟨k, Nat.succ_ne_zero _, isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)⟩⟩
  · rintro _ h4 ⟨y, rfl⟩
    have h5 : (A ^ k) ((A ^ k) y) = 0 := h4
    have h6 : y ∈ (A ^ (k + k)).ker := (h3 y).trans h5
    rw [h1] at h6
    exact h6
  · have h4 : (A ^ k) x ∈ (A ^ k).range := ⟨x, rfl⟩
    rw [h2] at h4
    obtain ⟨y, hy⟩ := h4
    have h5 : (A ^ (k + k)) y = (A ^ k) x := hy
    rw [h3] at h5
    refine Submodule.mem_sup.mpr ⟨x - (A ^ k) y, ?_, (A ^ k) y, ⟨y, rfl⟩, sub_add_cancel _ _⟩
    change (A ^ k) (x - (A ^ k) y) = 0
    rw [map_sub, h5, sub_self]

private theorem fred_index_pow [CompleteSpace X] {A : X →L[𝕜] X} (hA : FredOperator A) (k : ℕ) :
    FredOperator (A ^ k) ∧ fredIndex (A ^ k) = k * fredIndex A := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨(fred_operator_iff _).mpr ContinuousLinearMap.IsFredholm.id, ?_⟩
    rw [fredIndex_eq, Nat.cast_zero, zero_mul]
    exact LinearMap.index_of_bijective Function.bijective_id
  | succ k ih =>
    have h1 := fred_index_product hA ih.1
    rw [pow_succ]
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [ih.2]
    push_cast
    ring

/-- For a compact operator `T` and `z ≠ 0`, the operator `z - T` is a Fredholm operator of
index `0`. -/
theorem fred_index_zero [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜}
    (hz : z ≠ 0) :
    FredOperator (z • (1 : X →L[𝕜] X) - T) ∧ fredIndex (z • (1 : X →L[𝕜] X) - T) = 0 := by
  obtain ⟨k, hk, h1⟩ := fred_decompose hT hz
  have h2 := ((fred_riesz hT hz).2.2 k).2.1
  have h3 := fred_ker hT hz
  set A := z • (1 : X →L[𝕜] X) - T
  let e := (A ^ k).range.quotientEquivOfIsCompl (A ^ k).ker h1.symm
  have h4 : (A ^ k).range.CoFG := e.symm.finiteDimensional
  have h5 : (A ^ k).range ≤ A.range := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rintro _ ⟨x, rfl⟩
    exact ⟨(A ^ j) x, (fred_pow_apply' A j x).symm⟩
  have h6 : FredOperator A := ⟨h3, h4.of_le h5⟩
  refine ⟨h6, ?_⟩
  have h7 := (fred_index_pow h6 k).2
  have h8 : fredIndex (A ^ k) = 0 := by
    rw [fredIndex, e.finrank_eq, sub_self]
  rw [h8] at h7
  exact (mul_eq_zero.mp h7.symm).resolve_left (Nat.cast_ne_zero.mpr hk)

private theorem fred_finrank_eq [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T)
    {z : 𝕜} (hz : z ≠ 0) :
    Module.finrank 𝕜 (X ⧸ (z • (1 : X →L[𝕜] X) - T).range) =
      Module.finrank 𝕜 (z • (1 : X →L[𝕜] X) - T).ker := by
  have h1 := (fred_index_zero hT hz).2
  rw [fredIndex] at h1
  omega

private theorem fred_ker_adjoint {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : X →L[𝕜] Y) (hA : IsClosed (A.range : Set Y)) (hA1 : FiniteDimensional 𝕜 (Y ⧸ A.range)) :
    FiniteDimensional 𝕜 (fredAdjoint A).ker ∧
      Module.finrank 𝕜 (fredAdjoint A).ker = Module.finrank 𝕜 (Y ⧸ A.range) := by
  have h1 : ∀ f : (fredAdjoint A).ker,
      A.range ≤ LinearMap.ker ((f : StrongDual 𝕜 Y) : Y →ₗ[𝕜] 𝕜) := by
    rintro f _ ⟨x, rfl⟩
    have h2 : fredAdjoint A f = 0 := f.2
    exact DFunLike.congr_fun h2 x
  let L : (fredAdjoint A).ker →ₗ[𝕜] Module.Dual 𝕜 (Y ⧸ A.range) :=
    { toFun := fun f => A.range.liftQ _ (h1 f)
      map_add' := fun f g => Submodule.linearMap_qext _ (LinearMap.ext fun y => rfl)
      map_smul' := fun c f => Submodule.linearMap_qext _ (LinearMap.ext fun y => rfl) }
  have h2 : Function.Injective L := fun f g h => Subtype.ext <| ContinuousLinearMap.ext fun y =>
    DFunLike.congr_fun h (A.range.mkQ y)
  have h3 : Function.Surjective L := fun φ => by
    have hφ : Continuous φ := φ.continuous_of_finiteDimensional
    let f : StrongDual 𝕜 Y := (⟨φ, hφ⟩ : (Y ⧸ A.range) →L[𝕜] 𝕜) ∘L A.range.mkQL
    have h4 : f ∈ (fredAdjoint A).ker := by
      change fredAdjoint A f = 0
      refine ContinuousLinearMap.ext fun x => ?_
      change φ (A.range.mkQ (A x)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A.range).mpr
        (show A x ∈ A.range from ⟨x, rfl⟩), map_zero]
    exact ⟨⟨f, h4⟩, Submodule.linearMap_qext _ (LinearMap.ext fun y => rfl)⟩
  let e := LinearEquiv.ofBijective L ⟨h2, h3⟩
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans Subspace.dual_finrank_eq⟩

private theorem fred_adjoint_sub (T : X →L[𝕜] X) (z : 𝕜) :
    z • (1 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) - fredAdjoint T =
      fredAdjoint (z • (1 : X →L[𝕜] X) - T) := by
  refine ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun x => ?_
  change z • f x - f (T x) = f (z • x - T x)
  rw [map_sub, map_smul]

/-- **Theorem (Fredholm alternative).** Let `X` be a Banach space, let `T ∈ B(X)` be compact, and
let `z ∈ 𝕜` with `z ≠ 0`.

1. `z - T` is injective if and only if it is onto. In this case its inverse is bounded.
2. `dim ker(z - T) = dim ker(z - T')`, and this number is finite. -/
@[book "thm:fred-alternative"]
theorem fred_alternative [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜}
    (hz : z ≠ 0) :
    ((Function.Injective (z • (1 : X →L[𝕜] X) - T) ↔
      Function.Surjective (z • (1 : X →L[𝕜] X) - T)) ∧
    (Function.Injective (z • (1 : X →L[𝕜] X) - T) → ∃ B : X →L[𝕜] X,
      B * (z • (1 : X →L[𝕜] X) - T) = 1 ∧ (z • (1 : X →L[𝕜] X) - T) * B = 1)) ∧
    FiniteDimensional 𝕜 (z • (1 : X →L[𝕜] X) - T).ker ∧
    FiniteDimensional 𝕜
      (z • (1 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) - fredAdjoint T).ker ∧
    Module.finrank 𝕜 (z • (1 : X →L[𝕜] X) - T).ker =
      Module.finrank 𝕜
        (z • (1 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) - fredAdjoint T).ker := by
  have h1 := (fred_index_zero hT hz).1
  have h2 := fred_finrank_eq hT hz
  have h3 := fred_range hT hz
  rw [fred_adjoint_sub]
  set A := z • (1 : X →L[𝕜] X) - T
  have h4 := h1.1
  have h5 := h1.2
  obtain ⟨h6, h7⟩ := fred_ker_adjoint A h3 h5
  have h8 : Function.Injective A ↔ Function.Surjective A := by
    have h9 : Function.Injective A ↔ Module.finrank 𝕜 A.ker = 0 :=
      LinearMap.ker_eq_bot.symm.trans Submodule.finrank_eq_zero.symm
    have h10 : Function.Surjective A ↔ Module.finrank 𝕜 (X ⧸ A.range) = 0 :=
      (LinearMap.range_eq_top.symm.trans Submodule.Quotient.subsingleton_iff.symm).trans
        Module.finrank_zero_iff.symm
    rw [h9, h10, h2]
  refine ⟨⟨h8, fun h => ?_⟩, h4, h6, (h7.trans h2).symm⟩
  obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨h, h8.mp h⟩
  rw [← hu]
  exact ⟨↑u⁻¹, u.inv_mul, u.mul_inv⟩

/-- **Proposition (solvability).** Let `X` be a Banach space, let `T ∈ B(X)` be compact, and let
`z ≠ 0`.

1. The equation `(z - T) x = y` has a solution if and only if `f(y) = 0` for each `f ∈ X*` with
   `T' f = z f`.
2. The range of `z - T` has the codimension `dim ker(z - T)`. -/
@[book "prop:fred-solvability"]
theorem fred_solvability [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) {z : 𝕜}
    (hz : z ≠ 0) :
    (∀ y : X, (∃ x, z • x - T x = y) ↔
      ∀ f : StrongDual 𝕜 X, fredAdjoint T f = z • f → f y = 0) ∧
    FiniteDimensional 𝕜 (X ⧸ (z • (1 : X →L[𝕜] X) - T).range) ∧
    Module.finrank 𝕜 (X ⧸ (z • (1 : X →L[𝕜] X) - T).range) =
      Module.finrank 𝕜 (z • (1 : X →L[𝕜] X) - T).ker := by
  refine ⟨fun y => ⟨?_, fun h => ?_⟩, (fred_index_zero hT hz).1.2, fred_finrank_eq hT hz⟩
  · rintro ⟨x, rfl⟩ f hf
    have h1 : f (T x) = z • f x := DFunLike.congr_fun hf x
    rw [map_sub, map_smul, h1, sub_self]
  · obtain ⟨⟨f, hf0, -, hf⟩, -⟩ := hahn_distance (z • (1 : X →L[𝕜] X) - T).range y
    have h1 : fredAdjoint T f = z • f := ContinuousLinearMap.ext fun x => by
      have h2 : f (z • x - T x) = 0 := hf0 _ ⟨x, rfl⟩
      rw [map_sub, map_smul, sub_eq_zero] at h2
      exact h2.symm
    rw [h f h1] at hf
    have h2 : Metric.infDist y ((z • (1 : X →L[𝕜] X) - T).range : Set X) = 0 :=
      (RCLike.ofReal_eq_zero.mp hf.symm)
    have h3 := (fred_range hT hz).mem_iff_infDist_zero
      ⟨0, Submodule.zero_mem (z • (1 : X →L[𝕜] X) - T).range⟩ |>.mpr h2
    obtain ⟨x, hx⟩ := h3
    exact ⟨x, hx⟩

private theorem fred_one_sub [CompleteSpace X] {S : X →L[𝕜] X} (hS : IsCompactOperator S) :
    FredOperator (1 + S) ∧ fredIndex (1 + S) = 0 := by
  have h1 := fred_index_zero (T := -S) hS.neg (one_ne_zero (α := 𝕜))
  rw [one_smul, sub_neg_eq_add] at h1
  exact h1

/-- **Theorem (compact perturbations keep the index).** Let `X` and `Y` be Banach spaces, let
`F ∈ B(X, Y)` be a Fredholm operator, and let `T ∈ B(X, Y)` be compact. Then `F + T` is a Fredholm
operator, and `ind(F + T) = ind F`. -/
@[book "thm:fred-index-stable"]
theorem fred_index_stable [CompleteSpace X] {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] {F T : X →L[𝕜] Y} (hF : FredOperator F) (hT : IsCompactOperator T) :
    FredOperator (F + T) ∧ fredIndex (F + T) = fredIndex F := by
  obtain ⟨G, hG1, hG2⟩ :=
    ContinuousLinearMap.isFredholm_iff_exists_isQuasiInverse.mp ((fred_operator_iff F).mp hF)
  have g1 : ((G ∘L F - 1 : X →L[𝕜] X) : X →ₗ[𝕜] X).range.FG := by
    have h1 : ((G ∘L F - 1 : X →L[𝕜] X) : X →ₗ[𝕜] X) =
        (G : Y →ₗ[𝕜] X) ∘ₗ (F : X →ₗ[𝕜] Y) - LinearMap.id := LinearMap.ext fun x => rfl
    rw [h1]
    exact LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hG1
  have g2 : ((F ∘L G - 1 : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y).range.FG := by
    have h1 : ((F ∘L G - 1 : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) =
        (F : X →ₗ[𝕜] Y) ∘ₗ (G : Y →ₗ[𝕜] X) - LinearMap.id := LinearMap.ext fun x => rfl
    rw [h1]
    exact LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hG2
  have h1 : IsCompactOperator (G ∘L F - 1 : X →L[𝕜] X) :=
    fred_finite_rank_compact (Module.Finite.iff_fg.mpr g1)
  have h2 : IsCompactOperator (F ∘L G - 1 : Y →L[𝕜] Y) :=
    fred_finite_rank_compact (Module.Finite.iff_fg.mpr g2)
  have h3 : G ∘L F = 1 + (G ∘L F - 1) := (add_sub_cancel _ _).symm
  have h4 : F ∘L G = 1 + (F ∘L G - 1) := (add_sub_cancel _ _).symm
  have h5 : G ∘L (F + T) = 1 + ((G ∘L F - 1) + G ∘L T) := by
    rw [ContinuousLinearMap.comp_add]
    abel
  have h6 : (F + T) ∘L G = 1 + ((F ∘L G - 1) + T ∘L G) := by
    rw [ContinuousLinearMap.add_comp]
    abel
  have h7 := fred_one_sub h1
  have h8 := fred_one_sub h2
  have h9 := fred_one_sub (S := (G ∘L F - 1) + G ∘L T) (h1.add (hT.clm_comp G))
  have h10 := fred_one_sub (S := (F ∘L G - 1) + T ∘L G) (h2.add (hT.comp_clm G))
  rw [← h3] at h7
  rw [← h4] at h8
  rw [← h5] at h9
  rw [← h6] at h10
  have h11 : FredOperator G := fred_of_comp h8.1 h7.1
  have h12 : FredOperator (F + T) := fred_of_comp h9.1 h10.1
  have h13 := (fred_index_product hF h11).2
  have h14 := (fred_index_product h12 h11).2
  rw [h7.2] at h13
  rw [h9.2] at h14
  exact ⟨h12, by omega⟩

end Riesz

/-! ### The shifts -/

section Shift

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **Proposition (the index of the shifts).** On `ℓ^p`, with `1 ≤ p ≤ ∞`, the right shift `S` is a
Fredholm operator with `ind S = -1`, and the left shift `S*` is a Fredholm operator with
`ind S* = 1`.

Partial: The case of complex sequences is left out. Here the sequences are real. -/
@[book "prop:fred-shift-index"]
theorem fred_shift_index :
    (FredOperator (bopRightShift p).toContinuousLinearMap ∧
      fredIndex (bopRightShift p).toContinuousLinearMap = -1) ∧
    FredOperator (bopLeftShift p) ∧ fredIndex (bopLeftShift p) = 1 := by
  let φ : lp (fun _ : ℕ => ℝ) p →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun c => ⟨lp.single p 0 c, by
    change (lp.single p 0 c : lp (fun _ : ℕ => ℝ) p) 0 = c
    simp⟩
  set S := (bopRightShift p).toContinuousLinearMap with hS
  have h1 : S.range = LinearMap.ker φ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      rfl
    · have h2 : x 0 = 0 := hx
      refine ⟨bopLeftShift p x, lp.ext (funext fun n => ?_)⟩
      rcases n with _ | n
      · exact h2.symm
      · rfl
  have h2 : Function.Injective S := (bopRightShift p).injective
  have h3 : S.ker = ⊥ := LinearMap.ker_eq_bot.mpr h2
  let e : (lp (fun _ : ℕ => ℝ) p ⧸ S.range) ≃ₗ[ℝ] ℝ :=
    (Submodule.quotEquivOfEq _ _ h1).trans (φ.quotKerEquivOfSurjective hφ)
  have h4 : FiniteDimensional ℝ S.ker := by
    rw [h3]
    infer_instance
  have h5 : FredOperator S := ⟨h4, e.symm.finiteDimensional⟩
  have h6 : fredIndex S = -1 := by
    rw [fredIndex, e.finrank_eq, h3, finrank_bot, Module.finrank_self]
    norm_num
  have h7 : ∀ x, bopLeftShift p (S x) = x := fun x => lp.ext (funext fun n => rfl)
  have h8 : FredOperator (bopLeftShift p) := by
    constructor
    · refine FiniteDimensional.of_injective (φ.domRestrict (bopLeftShift p).ker) fun x y h => ?_
      have h9 : bopLeftShift p x = 0 := x.2
      have h10 : bopLeftShift p y = 0 := y.2
      refine Subtype.ext (lp.ext (funext fun n => ?_))
      rcases n with _ | n
      · exact h
      · have h11 : bopLeftShift p x = bopLeftShift p y := h9.trans h10.symm
        exact congr_fun (congr_arg (fun u : lp (fun _ : ℕ => ℝ) p => (u : ℕ → ℝ)) h11) n
    · have h9 : (bopLeftShift p).range = ⊤ := LinearMap.range_eq_top.mpr fun x => ⟨S x, h7 x⟩
      rw [h9]
      infer_instance
  have h9 := (fred_index_product h5 h8).2
  have h10 : fredIndex (bopLeftShift p ∘L S) = 0 := by
    rw [fredIndex_eq]
    refine LinearMap.index_of_bijective ?_
    have h11 : ⇑(bopLeftShift p ∘L S) = id := funext h7
    exact h11 ▸ Function.bijective_id
  rw [h10, h6] at h9
  exact ⟨⟨h5, h6⟩, h8, by omega⟩

end Shift

/-! ### The spectrum of a compact operator -/

section Spectrum

private theorem fred_eigen_finite {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {T : X →L[𝕜] X} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    {z : 𝕜 | ε ≤ ‖z‖ ∧ ∃ x, x ≠ 0 ∧ T x = z • x}.Finite := by
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  choose v hv0 hv using fun n => (e n).2.2
  have hli : LinearIndependent 𝕜 v :=
    Module.End.eigenvectors_linearIndependent' (T : X →ₗ[𝕜] X) (fun n => (e n : 𝕜))
      (Subtype.val_injective.comp e.injective) v
      fun n => ⟨Module.End.mem_eigenspace_iff.mpr (hv n), hv0 n⟩
  refine fred_chain_up hT hε (z := fun n => (e n : 𝕜)) (fun n => (e n).2.1)
    (E := fun n => Submodule.span 𝕜 (v '' Iio n)) (fun n => ?_)
    (fun a b hab => Submodule.span_mono (image_mono (Iio_subset_Iio hab))) (fun n => ?_)
    fun n x hx => ?_
  · have h1 : FiniteDimensional 𝕜 (Submodule.span 𝕜 (v '' Iio n)) :=
      FiniteDimensional.span_of_finite 𝕜 ((finite_Iio n).image v)
    exact Submodule.isClosed_of_finiteDimensional _
  · exact ⟨v n, Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩,
      hli.notMem_span_image (lt_irrefl n)⟩
  · have h1 : Submodule.span 𝕜 (v '' Iio (n + 1)) ≤ (Submodule.span 𝕜 (v '' Iio n)).comap
        (((e n : 𝕜) • (1 : X →L[𝕜] X) - T : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, hm, rfl⟩
      change (e n : 𝕜) • v m - T (v m) ∈ Submodule.span 𝕜 (v '' Iio n)
      rw [hv m, ← sub_smul]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h2 | rfl
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, h2, rfl⟩)
      · rw [sub_self, zero_smul]
        exact Submodule.zero_mem _
    exact h1 hx

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem fred_point_finite {T : X →L[ℂ] X} (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    {z | z ∈ sptrPoint T ∧ ε ≤ ‖z‖}.Finite :=
  (fred_eigen_finite hT hε).subset fun z hz => ⟨hz.2, (sptr_point_iff T z).mp hz.1⟩

private theorem fred_spectrum_point [CompleteSpace X] {T : X →L[ℂ] X} (hT : IsCompactOperator T)
    {z : ℂ} (hz : z ∈ sptrSpectrum T) (hz0 : z ≠ 0) : z ∈ sptrPoint T := by
  intro h1
  have h2 := (fred_alternative hT hz0).1.1.mp h1
  exact hz ((sptr_mem_resolventSet_iff T z).mpr ⟨h1, h2⟩)

/-- **Theorem (spectrum of a compact operator).** Let `X` be a complex Banach space, and let
`T ∈ B(X)` be compact.

1. Each `z ≠ 0` in `σ(T)` is an eigenvalue of `T`, and its eigenspace `ker(z - T)` has finite
   dimension.
2. For each `ε > 0`, `T` has only finitely many eigenvalues `z` with `|z| ≥ ε`. So `σ(T)` is
   countable, and `0` is its only possible limit point.
3. If `X` has infinite dimension, then `0 ∈ σ(T)`. -/
@[book "thm:fred-spectrum"]
theorem fred_spectrum [CompleteSpace X] {T : X →L[ℂ] X} (hT : IsCompactOperator T) :
    (∀ z ∈ sptrSpectrum T, z ≠ 0 →
      z ∈ sptrPoint T ∧ FiniteDimensional ℂ (z • (1 : X →L[ℂ] X) - T).ker) ∧
    ((∀ ε : ℝ, 0 < ε → {z | z ∈ sptrPoint T ∧ ε ≤ ‖z‖}.Finite) ∧ (sptrSpectrum T).Countable ∧
      ∀ z, AccPt z (𝓟 (sptrSpectrum T)) → z = 0) ∧
    (¬ FiniteDimensional ℂ X → 0 ∈ sptrSpectrum T) := by
  refine ⟨fun z hz hz0 => ⟨fred_spectrum_point hT hz hz0, fred_ker hT hz0⟩,
    ⟨fun ε hε => fred_point_finite hT hε, ?_, fun z hz => ?_⟩, fun h => ?_⟩
  · have h1 : ({0} ∪ ⋃ n : ℕ, {z | z ∈ sptrPoint T ∧ 1 / ((n : ℝ) + 1) ≤ ‖z‖}).Countable :=
      (countable_singleton 0).union
        (countable_iUnion fun n => (fred_point_finite hT (by positivity)).countable)
    refine h1.mono fun z hz => ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl rfl
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz0)
      exact Or.inr (mem_iUnion.mpr ⟨n, fred_spectrum_point hT hz hz0, hn.le⟩)
  · by_contra hz0
    have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h1 : ({y | y ∈ sptrPoint T ∧ ‖z‖ / 2 ≤ ‖y‖} \ {z}).Finite :=
      (fred_point_finite hT (half_pos h0)).subset sdiff_subset
    have h2 : ∀ᶠ y in 𝓝 z, y ∉ {y | y ∈ sptrPoint T ∧ ‖z‖ / 2 ≤ ‖y‖} \ {z} :=
      h1.isClosed.isOpen_compl.mem_nhds fun h3 => h3.2 rfl
    have h3 : ∀ᶠ y in 𝓝 z, ‖z‖ / 2 < ‖y‖ :=
      (continuous_norm.tendsto z).eventually_const_lt (half_lt_self h0)
    obtain ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩ :=
      ((accPt_iff_frequently.mp hz).and_eventually (h2.and h3)).exists
    have hy0 : y ≠ 0 := norm_pos_iff.mp ((half_pos h0).trans hy4)
    exact hy3 ⟨⟨fred_spectrum_point hT hy2 hy0, hy4.le⟩, hy1⟩
  · by_contra h1
    have h2 : (0 : ℂ) ∈ sptrResolventSet T := not_not.mp h1
    have h3 := ((sptr_resolvent_iff T _ 0).mp ⟨h2, rfl⟩).1
    have h4 := hT.clm_comp (-sptrResolvent T 0)
    have h5 : ⇑(-sptrResolvent T 0) ∘ ⇑T = id := funext fun x => by
      have h6 := h3 x
      rw [zero_smul, zero_sub, map_neg] at h6
      exact h6
    rw [h5] at h4
    exact h (FiniteDimensional.of_isCompactOperator_id h4)

end Spectrum

/-! ### The kernel `x y` -/

section Kernel

private theorem fred_var_mem : MemLp (fun x : ℝ => (x : ℂ)) 2 unitVol := by
  refine MemLp.of_bound Complex.continuous_ofReal.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

/-- The function `x` in `L²[0, 1]`. -/
noncomputable def fredVar : Lp ℂ 2 unitVol := fred_var_mem.toLp _

theorem fredVar_coe : fredVar =ᵐ[unitVol] fun x => (x : ℂ) := fred_var_mem.coeFn_toLp

private noncomputable def fredOne : Lp ℂ 2 unitVol := (memLp_const (1 : ℂ)).toLp _

private theorem fredOne_coe : fredOne =ᵐ[unitVol] fun _ => (1 : ℂ) :=
  (memLp_const (1 : ℂ)).coeFn_toLp

private theorem fredVar_inner (f : Lp ℂ 2 unitVol) :
    ⟪fredVar, f⟫_ℂ = ∫ y, (y : ℂ) * f y ∂unitVol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fredVar_coe] with y h
  rw [h, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

private theorem fredOne_inner (f : Lp ℂ 2 unitVol) : ⟪fredOne, f⟫_ℂ = ∫ y, f y ∂unitVol := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fredOne_coe] with y h
  rw [h, RCLike.inner_apply, map_one, mul_one]

private theorem fred_integral_pow (n : ℕ) :
    ∫ y, (y : ℂ) ^ n ∂unitVol = ((1 / (n + 1) : ℝ) : ℂ) := by
  have h1 : ∫ y, (y : ℂ) ^ n ∂unitVol = ∫ y, ((y ^ n : ℝ) : ℂ) ∂unitVol :=
    integral_congr_ae (Eventually.of_forall fun y => (Complex.ofReal_pow y n).symm)
  have h2 : ∫ y, y ^ n ∂unitVol = 1 / (n + 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  rw [h1, integral_complex_ofReal, h2]

private theorem fredVar_inner_self : ⟪fredVar, fredVar⟫_ℂ = 1 / 3 := by
  have h1 : ∫ y, (y : ℂ) * fredVar y ∂unitVol = ∫ y, (y : ℂ) ^ 2 ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [fredVar_coe] with y h
    rw [h, sq]
  rw [fredVar_inner, h1, fred_integral_pow]
  push_cast
  norm_num

private theorem fredVar_inner_one : ⟪fredVar, fredOne⟫_ℂ = 1 / 2 := by
  have h1 : ∫ y, (y : ℂ) * fredOne y ∂unitVol = ∫ y, (y : ℂ) ^ 1 ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [fredOne_coe] with y h
    rw [h, mul_one, pow_one]
  rw [fredVar_inner, h1, fred_integral_pow]
  push_cast
  norm_num

private theorem fredOne_inner_var : ⟪fredOne, fredVar⟫_ℂ = 1 / 2 := by
  have h1 : ∫ y, fredVar y ∂unitVol = ∫ y, (y : ℂ) ^ 1 ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [fredVar_coe] with y h
    rw [h, pow_one]
  rw [fredOne_inner, h1, fred_integral_pow]
  push_cast
  norm_num

private theorem fredOne_inner_self : ⟪fredOne, fredOne⟫_ℂ = 1 := by
  have h1 : ∫ y, fredOne y ∂unitVol = ∫ y, (y : ℂ) ^ 0 ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [fredOne_coe] with y h
    rw [h, pow_zero]
  rw [fredOne_inner, h1, fred_integral_pow]
  push_cast
  norm_num

/-- The integral operator `A` on `L²[0, 1]` with the kernel `x y`. -/
noncomputable def fredKernelXY : Lp ℂ 2 unitVol →L[ℂ] Lp ℂ 2 unitVol :=
  (innerSL ℂ fredVar).smulRight fredVar

private theorem fredKernelXY_eq (f : Lp ℂ 2 unitVol) :
    fredKernelXY f = ⟪fredVar, f⟫_ℂ • fredVar :=
  rfl

/-- The formula `(A f)(x) = ∫₀¹ x y f(y) dy`. -/
theorem fredKernelXY_apply (f : Lp ℂ 2 unitVol) :
    fredKernelXY f =ᵐ[unitVol] fun x => ∫ y, (x : ℂ) * y * f y ∂unitVol := by
  rw [fredKernelXY_eq]
  filter_upwards [Lp.coeFn_smul ⟪fredVar, f⟫_ℂ fredVar, fredVar_coe] with x h1 h2
  rw [h1, Pi.smul_apply, h2, fredVar_inner, smul_eq_mul, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => (mul_assoc _ _ _).symm)

private theorem fred_xy_compact : IsCompactOperator fredKernelXY := by
  have h1 : fredKernelXY.range ≤ Submodule.span ℂ {fredVar} := by
    rintro _ ⟨f, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨⟪fredVar, f⟫_ℂ, rfl⟩
  exact fred_finite_rank_compact (Submodule.finiteDimensional_of_le h1)

/-- **Proposition (the spectrum of the kernel `x y`).** On `L²[0, 1]`, the operator `A` with the
kernel `x y` has `σ(A) = {0, 1/3}`. The eigenspace of `1/3` is spanned by `x`, and the eigenspace of
`0` is the set of the `f` with `∫₀¹ y f(y) dy = 0`. -/
@[book "prop:fred-kernel-xy"]
theorem fred_kernel_xy :
    sptrSpectrum fredKernelXY = {0, 1 / 3} ∧
    (∀ f, fredKernelXY f = (1 / 3 : ℂ) • f ↔ ∃ c : ℂ, f = c • fredVar) ∧
    ∀ f, fredKernelXY f = 0 ↔ ∫ y, (y : ℂ) * f y ∂unitVol = 0 := by
  have h0 : fredVar ≠ 0 := fun h => by
    have h1 := fredVar_inner_self
    rw [h, inner_zero_left] at h1
    norm_num at h1
  have h1 : ∀ f, fredKernelXY f = (1 / 3 : ℂ) • f ↔ ∃ c : ℂ, f = c • fredVar := fun f => by
    constructor
    · intro h
      refine ⟨3 * ⟪fredVar, f⟫_ℂ, ?_⟩
      rw [mul_smul, ← fredKernelXY_eq, h, smul_smul]
      norm_num
    · rintro ⟨c, rfl⟩
      rw [fredKernelXY_eq, inner_smul_right, fredVar_inner_self, smul_smul, mul_comm]
  have h2 : ∀ f, fredKernelXY f = 0 ↔ ∫ y, (y : ℂ) * f y ∂unitVol = 0 := fun f => by
    rw [fredKernelXY_eq, ← fredVar_inner, smul_eq_zero, or_iff_left h0]
  have h3 : ∀ z ∈ sptrPoint fredKernelXY, z ∈ sptrSpectrum fredKernelXY := fun z hz h =>
    hz ((sptr_mem_resolventSet_iff _ _).mp h).1
  refine ⟨Subset.antisymm (fun z hz => ?_) ?_, h1, h2⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl rfl
    obtain ⟨f, hf, h4⟩ := (sptr_point_iff _ _).mp (fred_spectrum_point fred_xy_compact hz hz0)
    have h5 : ⟪fredVar, fredKernelXY f⟫_ℂ = ⟪fredVar, f⟫_ℂ * (1 / 3) := by
      rw [fredKernelXY_eq, inner_smul_right, fredVar_inner_self]
    rw [h4, inner_smul_right, mul_comm] at h5
    rcases eq_or_ne ⟪fredVar, f⟫_ℂ 0 with h6 | h6
    · rw [fredKernelXY_eq, h6, zero_smul] at h4
      exact absurd h4.symm (smul_ne_zero hz0 hf)
    · exact Or.inr (mul_left_cancel₀ h6 h5)
  · rintro z (rfl | rfl)
    · refine h3 0 ((sptr_point_iff _ _).mpr ⟨fredOne - (3 / 2 : ℂ) • fredVar, fun h => ?_, ?_⟩)
      · have h4 : ⟪fredOne, fredOne - (3 / 2 : ℂ) • fredVar⟫_ℂ = 1 / 4 := by
          rw [inner_sub_right, inner_smul_right, fredOne_inner_self, fredOne_inner_var]
          norm_num
        rw [h, inner_zero_right] at h4
        norm_num at h4
      · rw [zero_smul, fredKernelXY_eq, inner_sub_right, inner_smul_right, fredVar_inner_self,
          fredVar_inner_one]
        norm_num
    · exact h3 _ ((sptr_point_iff _ _).mpr ⟨fredVar, h0, (h1 _).mpr ⟨1, (one_smul _ _).symm⟩⟩)

end Kernel

end Math3.N7
