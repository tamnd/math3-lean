/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.FinMeasAdditive
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Math3.N7.Ch01BanachSpaces
import Math3.N7.Ch04HahnBanach

/-!
# N7 Chapter 6: The duals of `L^p` and reflexivity

The statements of Chapter 6 of N7 Functional Analysis. A space is reflexive if the canonical
embedding `hahnJ` of Chapter 4 is onto. The functional `φ_g` with `φ_g(f) = ∫ f g` is
`reflPhi μ p q g`.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology Set MeasureTheory

open scoped ENNReal NNReal InnerProductSpace

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]

/-! ### Reflexive spaces -/

section Reflexive

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (𝕜 X) in
/-- A normed space `X` is **reflexive** if its canonical embedding `J : X → X**` is onto `X**`. By
`ReflReflexive.completeSpace` such a space is a Banach space. -/
@[book "def:refl-reflexive"]
def ReflReflexive : Prop := Function.Surjective (hahnJ 𝕜 X)

private theorem refl_isometry : Isometry (hahnJ 𝕜 X) :=
  (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).isometry

/-- A reflexive space is complete. -/
theorem ReflReflexive.completeSpace (h : ReflReflexive 𝕜 X) : CompleteSpace X :=
  ((refl_isometry (𝕜 := 𝕜) (X := X)).isUniformInducing.completeSpace_congr h).mpr inferInstance

/-- **Lemma (separable reflexive spaces).** Let `X` be a separable reflexive space. Then `X*` is
separable. -/
@[book "lem:refl-separable"]
theorem refl_separable [TopologicalSpace.SeparableSpace X] (h : ReflReflexive 𝕜 X) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) := by
  have h1 : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    h.denseRange.separableSpace (hahnJ 𝕜 X).continuous
  exact hahn_dual_separable 𝕜 (StrongDual 𝕜 X)

/-- **Theorem (closed subspaces).** Let `X` be a reflexive space, and let `M` be a closed subspace
of `X`. Then `M` is reflexive. -/
@[book "thm:refl-subspace"]
theorem refl_subspace (h : ReflReflexive 𝕜 X) (M : Submodule 𝕜 X) (hM : IsClosed (M : Set X)) :
    ReflReflexive 𝕜 M := by
  intro Φ
  let R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 M :=
    (ContinuousLinearMap.compL 𝕜 M X 𝕜).flip M.subtypeL
  obtain ⟨x, hx⟩ := h (Φ.comp R)
  have h1 : ∀ f : StrongDual 𝕜 X, f x = Φ (f.comp M.subtypeL) := fun f =>
    congrArg (fun ψ : HahnBidual 𝕜 X => ψ f) hx
  have hxM : x ∈ M := by
    by_contra hxM
    obtain ⟨⟨f, hf0, -, hfx⟩, -⟩ := hahn_distance M x
    have h2 : f.comp M.subtypeL = 0 := ContinuousLinearMap.ext fun m => hf0 m m.2
    have h3 := h1 f
    rw [h2, map_zero, hfx] at h3
    have h4 : Metric.infDist x (M : Set X) = 0 := by exact_mod_cast h3
    exact hxM ((hM.mem_iff_infDist_zero ⟨0, M.zero_mem⟩).mpr h4)
  refine ⟨⟨x, hxM⟩, ContinuousLinearMap.ext fun g => ?_⟩
  obtain ⟨f, hf, -⟩ := exists_extension_norm_eq M g
  have h2 : f.comp M.subtypeL = g := ContinuousLinearMap.ext hf
  change g ⟨x, hxM⟩ = Φ g
  rw [← hf ⟨x, hxM⟩, ← h2]
  exact h1 f

private theorem refl_of_equiv (e : X ≃L[𝕜] Y) (h : ReflReflexive 𝕜 X) : ReflReflexive 𝕜 Y := by
  intro Ψ
  let R : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y :=
    (ContinuousLinearMap.compL 𝕜 Y X 𝕜).flip (e.symm : Y →L[𝕜] X)
  obtain ⟨x, hx⟩ := h (Ψ.comp R)
  refine ⟨e x, ContinuousLinearMap.ext fun g => ?_⟩
  have h1 : (g.comp (e : X →L[𝕜] Y)) x = Ψ ((g.comp (e : X →L[𝕜] Y)).comp (e.symm : Y →L[𝕜] X)) :=
    congrArg (fun ψ : HahnBidual 𝕜 X => ψ (g.comp (e : X →L[𝕜] Y))) hx
  have h2 : (g.comp (e : X →L[𝕜] Y)).comp (e.symm : Y →L[𝕜] X) = g :=
    ContinuousLinearMap.ext fun y => congrArg g (e.apply_symm_apply y)
  rw [h2] at h1
  exact h1

/-- **Proposition (isomorphic spaces).** Let `X` be a reflexive space, and let `T : X → Y` be an
isomorphism of normed spaces. Then `Y` is reflexive. -/
@[book "prop:refl-isomorphic"]
theorem refl_isomorphic {T : X →ₗ[𝕜] Y} (hT : BspIsomorphism T) (h : ReflReflexive 𝕜 X) :
    ReflReflexive 𝕜 Y := by
  obtain ⟨e, -⟩ := (bspIsomorphism_iff T).mp hT
  exact refl_of_equiv e h

/-- **Theorem (a space and its dual).** Let `X` be a Banach space. Then `X` is reflexive exactly
when `X*` is reflexive. -/
@[book "thm:refl-dual-reflexive"]
theorem refl_dual_reflexive [CompleteSpace X] :
    ReflReflexive 𝕜 X ↔ ReflReflexive 𝕜 (StrongDual 𝕜 X) := by
  constructor
  · intro h ξ
    refine ⟨ξ.comp (hahnJ 𝕜 X), ContinuousLinearMap.ext fun Φ => ?_⟩
    obtain ⟨x, rfl⟩ := h Φ
    rfl
  · intro h Φ
    have hcl : IsClosed ((hahnJ 𝕜 X).range : Set (HahnBidual 𝕜 X)) :=
      (hahn_bidual_isometry 𝕜 X).2.2.2.2.2 inferInstance
    obtain ⟨⟨ξ, hξ0, -, hξ⟩, -⟩ := hahn_distance (hahnJ 𝕜 X).range Φ
    obtain ⟨f, rfl⟩ := h ξ
    have h1 : f = 0 := ContinuousLinearMap.ext fun x => hξ0 (hahnJ 𝕜 X x) ⟨x, rfl⟩
    rw [h1, map_zero, zero_apply] at hξ
    have h2 : Metric.infDist Φ ((hahnJ 𝕜 X).range : Set (HahnBidual 𝕜 X)) = 0 := by
      exact_mod_cast hξ.symm
    exact (hcl.mem_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩).mpr h2

/-- A complete space with an isometry into a reflexive space is reflexive. -/
private theorem refl_of_isometry [CompleteSpace X] (i : X →ₗᵢ[𝕜] Y) (h : ReflReflexive 𝕜 Y) :
    ReflReflexive 𝕜 X := by
  have h1 : IsClosed (range i) := i.isometry.isClosedEmbedding.isClosed_range
  exact refl_of_equiv i.equivRange.symm.toContinuousLinearEquiv
    (refl_subspace h (LinearMap.range i.toLinearMap) h1)

/-- **Corollary (quotients).** Let `X` be a reflexive space, and let `M` be a closed subspace. Then
`X/M` is reflexive. -/
@[book "cor:refl-quotient"]
theorem refl_quotient (h : ReflReflexive 𝕜 X) (M : Submodule 𝕜 X) [IsClosed (M : Set X)] :
    ReflReflexive 𝕜 (X ⧸ M) := by
  have hX : CompleteSpace X := h.completeSpace
  let R : StrongDual 𝕜 (X ⧸ M) →L[𝕜] StrongDual 𝕜 X :=
    (ContinuousLinearMap.compL 𝕜 X (X ⧸ M) 𝕜).flip M.mkQL
  have h1 : ∀ g x, R g x = g (Submodule.Quotient.mk x) := fun g x => rfl
  have h2 : ∀ g, ‖R g‖ = ‖g‖ := fun g => by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      rw [h1]
      exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (Submodule.Quotient.norm_mk_le M x) (norm_nonneg _))
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h3 : 0 < ‖R g‖ + 1 := by positivity
      obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt y (div_pos hε h3)
      rw [← h1]
      have h4 := ((R g).le_opNorm m).trans (mul_le_mul_of_nonneg_left hm.le (norm_nonneg _))
      have h5 : ‖R g‖ * (ε / (‖R g‖ + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ h3]
        nlinarith [norm_nonneg (R g)]
      linarith
  let i : StrongDual 𝕜 (X ⧸ M) →ₗᵢ[𝕜] StrongDual 𝕜 X := ⟨R.toLinearMap, h2⟩
  exact refl_dual_reflexive.mpr (refl_of_isometry i (refl_dual_reflexive.mp h))

/-- **Proposition (norms are attained).** Let `X` be a reflexive space, and let `φ ∈ X*`. Then there
is an `x ∈ X` with `‖x‖ ≤ 1` and `φ(x) = ‖φ‖`. -/
@[book "prop:refl-attain"]
theorem refl_attain (h : ReflReflexive 𝕜 X) (φ : StrongDual 𝕜 X) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ φ x = (‖φ‖ : 𝕜) := by
  obtain ⟨Φ, h1, h2⟩ := exists_dual_vector'' 𝕜 φ
  obtain ⟨x, rfl⟩ := h Φ
  exact ⟨x, ((hahn_bidual_isometry 𝕜 X).2.2.1 x).symm.trans_le h1, h2⟩

end Reflexive

/-! ### Distance to a kernel, Helly's lemma, uniform convexity -/

section Real

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Proposition (distance to a kernel).** Let `X` be a normed space, let `φ ∈ X*`, and let
`x₀ ∈ X` with `φ(x₀) ≠ 0`. Then `dist(x₀, ker φ) = |φ(x₀)| / ‖φ‖`, and some `z ∈ ker φ` has
`‖x₀ - z‖ = dist(x₀, ker φ)` exactly when `φ` attains its norm on the unit ball.

In Lean: `φ ≠ 0` follows from `φ(x₀) ≠ 0`, so it is not a hypothesis. -/
@[book "prop:refl-no-nearest"]
theorem refl_no_nearest (φ : StrongDual ℝ X) (x₀ : X) (h0 : φ x₀ ≠ 0) :
    Metric.infDist x₀ {z | φ z = 0} = |φ x₀| / ‖φ‖ ∧
    ((∃ z, φ z = 0 ∧ ‖x₀ - z‖ = Metric.infDist x₀ {z | φ z = 0}) ↔ ∃ u, ‖u‖ ≤ 1 ∧ φ u = ‖φ‖) := by
  have hφ : 0 < ‖φ‖ := norm_pos_iff.mpr fun h => h0 (by rw [h, zero_apply])
  have h0' : 0 < |φ x₀| := abs_pos.mpr h0
  have low : ∀ z, φ z = 0 → |φ x₀| / ‖φ‖ ≤ ‖x₀ - z‖ := fun z hz => by
    rw [div_le_iff₀ hφ, mul_comm]
    have h1 := φ.le_opNorm (x₀ - z)
    rwa [map_sub, hz, sub_zero, Real.norm_eq_abs] at h1
  have near : ∀ u, ‖u‖ ≤ 1 → φ u ≠ 0 → ∃ z, φ z = 0 ∧ ‖x₀ - z‖ ≤ |φ x₀| / |φ u| := by
    intro u hu hu0
    refine ⟨x₀ - (φ x₀ / φ u) • u, ?_, ?_⟩
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu0, sub_self]
    · rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div]
      exact mul_le_of_le_one_right (by positivity) hu
  have hne : ({z | φ z = 0} : Set X).Nonempty := ⟨0, map_zero φ⟩
  have h1 : Metric.infDist x₀ {z | φ z = 0} = |φ x₀| / ‖φ‖ := by
    refine le_antisymm ?_ ((Metric.le_infDist hne).mpr fun z hz => ?_)
    · by_contra h2
      rw [not_le] at h2
      have hD : 0 < Metric.infDist x₀ {z | φ z = 0} := (by positivity : 0 < |φ x₀| / ‖φ‖).trans h2
      rw [div_lt_comm₀ hφ hD] at h2
      obtain ⟨u, hu, hu2⟩ := φ.exists_lt_apply_of_lt_opNorm h2
      rw [Real.norm_eq_abs] at hu2
      have hu3 : 0 < |φ u| := (by positivity : 0 < |φ x₀| / Metric.infDist x₀ _).trans hu2
      obtain ⟨z, hz, hz2⟩ := near u hu.le (abs_pos.mp hu3)
      have h3 : Metric.infDist x₀ {z | φ z = 0} ≤ |φ x₀| / |φ u| :=
        (Metric.infDist_le_dist_of_mem (show z ∈ {z | φ z = 0} from hz)).trans
          ((dist_eq_norm x₀ z).trans_le hz2)
      rw [div_lt_iff₀ hD] at hu2
      rw [le_div_iff₀ hu3, mul_comm] at h3
      linarith
    · rw [dist_eq_norm]
      exact low z hz
  refine ⟨h1, ?_, ?_⟩
  · rintro ⟨z, hz, hd⟩
    rw [h1] at hd
    refine ⟨(‖φ‖ / φ x₀) • (x₀ - z), ?_, ?_⟩
    · rw [norm_smul, hd, Real.norm_eq_abs, abs_div, abs_of_pos hφ, div_mul_div_comm, mul_comm,
        div_self (by positivity)]
    · rw [map_smul, map_sub, hz, sub_zero, smul_eq_mul, div_mul_cancel₀ _ h0]
  · rintro ⟨u, hu, hu2⟩
    obtain ⟨z, hz, hz2⟩ := near u hu (by rw [hu2]; exact hφ.ne')
    rw [hu2, abs_of_pos hφ] at hz2
    exact ⟨z, hz, by rw [h1]; exact le_antisymm hz2 (low z hz)⟩

/-- **Helly's lemma.** Let `X` be a normed space, let `f₁, …, f_n ∈ X*`, let `c₁, …, c_n` be real
numbers, and let `M ≥ 0`. The following are equivalent.

1. For each `η > 0` there is an `x ∈ X` with `‖x‖ ≤ M + η` and `f_i(x) = c_i` for `i = 1, …, n`.
2. For all real `a₁, …, a_n`, `|∑ a_i c_i| ≤ M ‖∑ a_i f_i‖`. -/
@[book "lem:refl-helly"]
theorem refl_helly {n : ℕ} (f : Fin n → StrongDual ℝ X) (c : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    (∀ η : ℝ, 0 < η → ∃ x : X, ‖x‖ ≤ M + η ∧ ∀ i, f i x = c i) ↔
      ∀ a : Fin n → ℝ, |∑ i, a i * c i| ≤ M * ‖∑ i, a i • f i‖ := by
  have hsum : ∀ (a : Fin n → ℝ) (x : X), (∑ i, a i • f i) x = ∑ i, a i * f i x := fun a x => by
    simp
  constructor
  · intro h a
    set N := ‖∑ i, a i • f i‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, hx1, hx2⟩ := h (ε / (N + 1)) (by positivity)
    have h1 := ((∑ i, a i • f i).le_opNorm x).trans (mul_le_mul_of_nonneg_left hx1 hN0)
    rw [hsum, Real.norm_eq_abs] at h1
    simp only [hx2] at h1
    have h2 : N * (ε / (N + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · intro h η hη
    let T : X →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => (f i).toLinearMap
    have h1 : c ∈ LinearMap.range T := by
      by_contra hc
      obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_notMem hc
      let a : Fin n → ℝ := fun i => l fun j => if i = j then 1 else 0
      have h2 : ∀ y : Fin n → ℝ, l y = ∑ i, a i * y i := fun y => by
        rw [LinearMap.pi_apply_eq_sum_univ l y]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have h3 : ∑ i, a i • f i = 0 := ContinuousLinearMap.ext fun x => by
        rw [hsum, zero_apply]
        exact (h2 (T x)).symm.trans (hle ⟨x, rfl⟩)
      have h4 := h a
      rw [h3, norm_zero, mul_zero, ← h2] at h4
      exact hl (abs_nonpos_iff.mp h4)
    obtain ⟨x₀, hx₀⟩ := h1
    have hx : ∀ i, f i x₀ = c i := fun i => congrFun hx₀ i
    let N : Submodule ℝ X := ⨅ i, LinearMap.ker (f i).toLinearMap
    obtain ⟨⟨g, hg0, hg1, hgx⟩, -⟩ := hahn_distance N x₀
    have h2 : g.toLinearMap ∈ Submodule.span ℝ (range fun i => (f i).toLinearMap) :=
      mem_span_of_iInf_ker_le_ker fun x hx => hg0 x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h2
    have h3 : ∑ i, a i • f i = g := ContinuousLinearMap.ext fun x => by
      have h4 := LinearMap.congr_fun ha x
      rw [hsum]
      simpa using h4
    have h4 : Metric.infDist x₀ (N : Set X) ≤ M := by
      have h5 : g x₀ = Metric.infDist x₀ (N : Set X) := hgx
      have h6 := h a
      rw [h3] at h6
      rw [← h5, ← h3, hsum]
      simp only [hx]
      exact (le_abs_self _).trans (h6.trans (mul_le_of_le_one_right hM hg1))
    obtain ⟨m, hm, hlt⟩ := (Metric.infDist_lt_iff ⟨0, N.zero_mem⟩).mp
      (h4.trans_lt (lt_add_of_pos_right M hη))
    rw [dist_eq_norm] at hlt
    refine ⟨x₀ - m, hlt.le, fun i => ?_⟩
    have h5 : f i m = 0 := (Submodule.mem_iInf _).mp hm i
    rw [map_sub, h5, sub_zero, hx]

variable (X) in
/-- Let `X` be a normed space with `X ≠ {0}`. The **modulus of convexity** of `X` is the function
`δ_X(ε) = inf {1 - ‖(x + y)/2‖ : ‖x‖ ≤ 1, ‖y‖ ≤ 1, ‖x - y‖ ≥ ε}` for `0 < ε ≤ 2`.

In Lean: the function has a value for each space and each real `ε`. -/
@[book "def:refl-modulus"]
noncomputable def reflModulus (ε : ℝ) : ℝ :=
  sInf {r | ∃ x y : X, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ε ≤ ‖x - y‖ ∧ r = 1 - ‖(1 / 2 : ℝ) • (x + y)‖}

/-- A space `X ≠ {0}` is uniformly convex exactly when its modulus of convexity is positive on
`(0, 2]`. -/
theorem bspUniformlyConvex_iff_modulus [Nontrivial X] :
    BspUniformlyConvex X ↔ ∀ ε : ℝ, 0 < ε → ε ≤ 2 → 0 < reflModulus X ε := by
  refine forall_congr' fun ε => forall_congr' fun hε => forall_congr' fun hε2 => ⟨?_, fun h => ?_⟩
  · rintro ⟨δ, hδ, h⟩
    refine hδ.trans_le (le_csInf ?_ ?_)
    · obtain ⟨x, hx⟩ := exists_norm_eq X zero_le_one
      refine ⟨_, x, -x, hx.le, (norm_neg x).trans_le hx.le, ?_, rfl⟩
      rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx, Real.norm_two, mul_one]
      exact hε2
    · rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
      linarith [h x y hx hy hxy]
  · refine ⟨_, h, fun x y hx hy hxy => ?_⟩
    have h1 : reflModulus X ε ≤ 1 - ‖(1 / 2 : ℝ) • (x + y)‖ := by
      refine csInf_le ⟨0, ?_⟩ ⟨x, y, hx, hy, hxy, rfl⟩
      rintro _ ⟨x, y, hx, hy, -, rfl⟩
      have h2 : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_add_le x y]
      linarith
    linarith

/-- **Theorem (Milman and Pettis).** Each uniformly convex Banach space is reflexive. -/
@[book "thm:refl-milman-pettis"]
theorem refl_milman_pettis [CompleteSpace X] (hX : BspUniformlyConvex X) : ReflReflexive ℝ X := by
  have hcl : IsClosed (range (hahnJ ℝ X)) := refl_isometry.isClosedEmbedding.isClosed_range
  have key : ∀ Φ : HahnBidual ℝ X, ‖Φ‖ = 1 → Φ ∈ range (hahnJ ℝ X) := by
    intro Φ hΦ
    rw [← hcl.closure_eq]
    refine Metric.mem_closure_iff.mpr fun e he => ?_
    obtain ⟨ε, hε, hε2, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 ∧ 2 * ε < e :=
      ⟨min (e / 4) 2, by positivity, min_le_right _ _, by linarith [min_le_left (e / 4) 2]⟩
    obtain ⟨δ, hδ, hδ'⟩ := hX ε hε hε2
    obtain ⟨f₀, hf₀, hf₀'⟩ : ∃ f₀ : StrongDual ℝ X, ‖f₀‖ ≤ 1 ∧ 1 - δ < Φ f₀ := by
      obtain ⟨g, hg, hg2⟩ := Φ.exists_lt_apply_of_lt_opNorm (by linarith : 1 - δ < ‖Φ‖)
      rcases le_total 0 (Φ g) with h1 | h1
      · exact ⟨g, hg.le, by rwa [Real.norm_of_nonneg h1] at hg2⟩
      · exact ⟨-g, (norm_neg g).trans_le hg.le, by rwa [Real.norm_of_nonpos h1, ← map_neg] at hg2⟩
    have helly : ∀ (f : StrongDual ℝ X) (η : ℝ), 0 < η →
        ∃ x : X, ‖x‖ ≤ 1 + η ∧ f₀ x = Φ f₀ ∧ f x = Φ f := fun f η hη => by
      obtain ⟨x, hx, hx2⟩ := (refl_helly ![f₀, f] ![Φ f₀, Φ f] zero_le_one).mpr (fun a => by
        have h1 := Φ.le_opNorm (∑ i, a i • (![f₀, f] : Fin 2 → StrongDual ℝ X) i)
        rw [hΦ, map_sum, Real.norm_eq_abs] at h1
        refine le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))) h1
        rw [map_smul, smul_eq_mul]
        fin_cases i <;> rfl) η hη
      exact ⟨x, hx, hx2 0, hx2 1⟩
    obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (1 + η) * (1 - δ) < Φ f₀ := by
      have h1 : 0 < (Φ f₀ - (1 - δ)) / 2 := by linarith
      refine ⟨min ((Φ f₀ - (1 - δ)) / 2) 1, by positivity, min_le_right _ _, ?_⟩
      have h2 := min_le_left ((Φ f₀ - (1 - δ)) / 2) 1
      have h3 : 0 < min ((Φ f₀ - (1 - δ)) / 2) 1 := by positivity
      nlinarith
    have close : ∀ x y : X, ‖x‖ ≤ 1 + η → ‖y‖ ≤ 1 + η → f₀ x = Φ f₀ → f₀ y = Φ f₀ →
        ‖x - y‖ ≤ 2 * ε := fun x y hx hy hx2 hy2 => by
      by_contra h1
      rw [not_le] at h1
      have hs : 0 < 1 + η := by linarith
      have h2 : ∀ z : X, ‖z‖ ≤ 1 + η → ‖(1 + η)⁻¹ • z‖ ≤ 1 := fun z hz => by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_one]
        exact hz
      have h3 : ε ≤ ‖(1 + η)⁻¹ • x - (1 + η)⁻¹ • y‖ := by
        rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, le_inv_mul_iff₀ hs]
        nlinarith
      have h4 := hδ' _ _ (h2 x hx) (h2 y hy) h3
      have h5 : f₀ ((1 / 2 : ℝ) • ((1 + η)⁻¹ • x + (1 + η)⁻¹ • y)) = (1 + η)⁻¹ * Φ f₀ := by
        rw [map_smul, map_add, map_smul, map_smul, hx2, hy2]
        simp only [smul_eq_mul]
        ring
      have h6 := f₀.le_opNorm ((1 / 2 : ℝ) • ((1 + η)⁻¹ • x + (1 + η)⁻¹ • y))
      rw [h5] at h6
      have h7 : (1 + η)⁻¹ * Φ f₀ ≤ 1 - δ := (le_abs_self _).trans (h6.trans
        ((mul_le_of_le_one_left (norm_nonneg _) hf₀).trans h4))
      rw [inv_mul_le_iff₀ hs] at h7
      linarith
    obtain ⟨x₀, hx₀, hx₀', -⟩ := helly f₀ η hη
    refine ⟨_, ⟨x₀, rfl⟩, lt_of_le_of_lt ?_ hεe⟩
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    obtain ⟨x, hx, hx', hxf⟩ := helly f η hη
    have h1 : (Φ - hahnJ ℝ X x₀) f = f (x - x₀) := by
      rw [sub_apply, hahnJ_apply, map_sub, hxf]
    rw [h1, mul_comm]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (close x x₀ hx hx₀ hx' hx₀')
      (norm_nonneg _))
  intro Φ
  by_cases h0 : Φ = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  · have h1 : ‖Φ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    obtain ⟨x, hx⟩ := key (‖Φ‖⁻¹ • Φ) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1])
    exact ⟨‖Φ‖ • x, by rw [map_smul, hx, smul_inv_smul₀ h1]⟩

end Real

/-! ### Functionals given by functions -/

section Pairing

variable {α : Type w} [MeasurableSpace α] {μ : Measure α}

private theorem refl_sign_measurable : Measurable fun x : ℝ => (SignType.sign x : ℝ) := by
  have h : (fun x : ℝ => (SignType.sign x : ℝ)) =
      fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by
    funext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [sign_neg h, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
      simp
    · simp
    · rw [sign_pos h, ite_eq_left h]
      simp
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem refl_abs_sign (x : ℝ) (hx : x ≠ 0) : |(SignType.sign x : ℝ)| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sign_neg h]
    simp
  · rw [sign_pos h]
    simp

private theorem refl_abs_sign_le (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (refl_abs_sign x hx).le

private theorem refl_Lp_norm_rpow {q : ℝ≥0∞} (h0 : q ≠ 0) (h1 : q ≠ ∞) (f : Lp ℝ q μ) :
    ‖f‖ ^ q.toReal = ∫ a, |f a| ^ q.toReal ∂μ := by
  have h2 : 0 ≤ ∫ a, ‖f a‖ ^ q.toReal ∂μ := integral_nonneg fun a => by positivity
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm h0 h1,
    ENNReal.toReal_ofReal (by positivity),
    Real.rpow_inv_rpow h2 (ENNReal.toReal_ne_zero.mpr ⟨h0, h1⟩)]
  rfl

private theorem refl_L1_norm (f : Lp ℝ 1 μ) : ‖f‖ = ∫ a, |f a| ∂μ := L1.norm_eq_integral_norm f

private theorem refl_Linf_norm_le (g : Lp ℝ ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ a ∂μ, |g a| ≤ C) : ‖g‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)

private theorem refl_Linf_ae_le (F : Lp ℝ ∞ μ) : ∀ᵐ a ∂μ, |F a| ≤ ‖F‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := μ)] with a ha
  have h1 : ‖F a‖ₑ ≤ ‖F‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable F)]
    exact ha
  rw [← Real.norm_eq_abs, ← toReal_eNorm, ← toReal_eNorm (E := Lp ℝ ∞ μ)]
  exact ENNReal.toReal_mono eNorm_ne_top h1

/-- Let `1 < p < ∞`, and let `f ∈ L^p(μ)` with `f ≠ 0`. The **norming function** of `f` is
`u_f = |f|^(p-1) sgn f / ‖f‖^(p-1)`, where `sgn f` is `1`, `0` or `-1` at the points where `f` is
positive, zero or negative.

In Lean: the formula has a value for each `p` and each `f`. It is a function and not a class of
functions. -/
@[book "def:refl-norming"]
noncomputable def reflNorming (p : ℝ≥0∞) (μ : Measure α) (f : Lp ℝ p μ) : α → ℝ := fun a =>
  |f a| ^ (p.toReal - 1) * (SignType.sign (f a) : ℝ) / ‖f‖ ^ (p.toReal - 1)

private theorem refl_norming_rpow {P Q : ℝ} (h : P.HolderConjugate Q) (x : ℝ) {N : ℝ}
    (hN : 0 ≤ N) : |(|x| ^ (P - 1) * (SignType.sign x : ℝ) / N ^ (P - 1))| ^ Q =
      |x| ^ P / N ^ P := by
  have h1 : |(|x| ^ (P - 1) * (SignType.sign x : ℝ) / N ^ (P - 1))| =
      |x| ^ (P - 1) / N ^ (P - 1) := by
    rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      abs_of_nonneg (Real.rpow_nonneg hN _)]
    congr 1
    rcases eq_or_ne x 0 with rfl | hx
    · rw [abs_zero, Real.zero_rpow h.sub_one_ne_zero, zero_mul]
    · rw [refl_abs_sign x hx, mul_one]
  rw [h1, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg x),
    ← Real.rpow_mul hN, h.sub_one_mul_conj]

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

private theorem refl_measurable_abs {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a => |f a| := continuous_abs.measurable.comp hf

private theorem refl_integrable_abs (f : Lp ℝ 1 μ) : Integrable (fun a => |f a|) μ :=
  (L1.integrable_coeFn f).abs

omit [Fact (1 ≤ q)] in
private theorem refl_norming_mem (hp : p ≠ ∞) (hq : q ≠ ∞) (f : Lp ℝ p μ) :
    MemLp (reflNorming p μ f) q μ := by
  have h : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hm : AEStronglyMeasurable (reflNorming p μ f) μ := by
    have h1 : Measurable fun x : ℝ =>
        |x| ^ (p.toReal - 1) * (SignType.sign x : ℝ) / ‖f‖ ^ (p.toReal - 1) :=
      ((continuous_abs.measurable.pow_const _).mul refl_sign_measurable).div_const _
    exact (h1.comp_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm (ENNReal.HolderConjugate.ne_zero q p) hq).mp ?_
  refine (((Lp.memLp f).integrable_norm_rpow (ENNReal.HolderConjugate.ne_zero p q) hp).div_const
    (‖f‖ ^ p.toReal)).congr (ae_of_all _ fun a => ?_)
  exact (refl_norming_rpow h (f a) (norm_nonneg f)).symm

private theorem refl_norming_norm (hp : p ≠ ∞) (hq : q ≠ ∞) {f : Lp ℝ p μ} (hf : f ≠ 0) :
    ‖(refl_norming_mem hp hq f).toLp (reflNorming p μ f)‖ = 1 := by
  have h : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hN : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have h1 : ‖(refl_norming_mem hp hq f).toLp (reflNorming p μ f)‖ ^ q.toReal = 1 := by
    rw [refl_Lp_norm_rpow (ENNReal.HolderConjugate.ne_zero q p) hq]
    calc _ = ∫ a, |f a| ^ p.toReal / ‖f‖ ^ p.toReal ∂μ := by
          refine integral_congr_ae ((refl_norming_mem hp hq f).coeFn_toLp.mono fun a ha => ?_)
          exact (congrArg (fun t : ℝ => |t| ^ q.toReal) ha).trans
            (refl_norming_rpow h (f a) (norm_nonneg f))
      _ = 1 := by
          rw [integral_div, ← refl_Lp_norm_rpow (ENNReal.HolderConjugate.ne_zero p q) hp,
            div_self (Real.rpow_pos_of_pos hN _).ne']
  exact Real.rpow_left_injOn h.symm.ne_zero (norm_nonneg _) (zero_le_one' ℝ)
    (h1.trans (Real.one_rpow _).symm)

omit [Fact (1 ≤ q)] in
private theorem refl_norming_pair (hp : p ≠ ∞) (hq : q ≠ ∞) (f : Lp ℝ p μ) :
    ∫ a, f a * reflNorming p μ f a ∂μ = ‖f‖ := by
  have h : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  rcases eq_or_ne f 0 with rfl | hf
  · rw [norm_zero]
    refine integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ p μ).mono fun a ha => ?_)
    refine (congrArg (fun t : ℝ => t * reflNorming p μ (0 : Lp ℝ p μ) a) ha).trans ?_
    exact zero_mul _
  · have hN : 0 < ‖f‖ := norm_pos_iff.mpr hf
    calc _ = ∫ a, |f a| ^ p.toReal / ‖f‖ ^ (p.toReal - 1) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun a => ?_)
          change f a * (|f a| ^ (p.toReal - 1) * (SignType.sign (f a) : ℝ) /
            ‖f‖ ^ (p.toReal - 1)) = |f a| ^ p.toReal / ‖f‖ ^ (p.toReal - 1)
          have h3 := Real.rpow_add_one' (abs_nonneg (f a)) (y := p.toReal - 1)
            (by rw [sub_add_cancel]; exact h.ne_zero)
          rw [sub_add_cancel] at h3
          rw [h3, ← mul_div_assoc, mul_left_comm, self_mul_sign]
      _ = ‖f‖ := by
          rw [integral_div, ← refl_Lp_norm_rpow (ENNReal.HolderConjugate.ne_zero p q) hp,
            ← Real.rpow_sub hN, sub_sub_cancel, Real.rpow_one]

variable (μ p q) in
/-- The map that sends `g ∈ L^q(μ)` to the functional `φ_g` on `L^p(μ)` with `φ_g(f) = ∫ f g`, for
conjugate exponents `p` and `q`. -/
noncomputable def reflPhi : Lp ℝ q μ →L[ℝ] StrongDual ℝ (Lp ℝ p μ) :=
  (ContinuousLinearMap.mul ℝ ℝ).flip.lpPairing μ q p

theorem reflPhi_apply (g : Lp ℝ q μ) (f : Lp ℝ p μ) :
    reflPhi μ p q g f = ∫ a, f a * g a ∂μ :=
  ContinuousLinearMap.lpPairing_eq_integral _ g f

private theorem refl_phi_le (g : Lp ℝ q μ) : ‖reflPhi μ p q g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).flip
  have h0 : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y => ?_
    change ‖y * x‖ ≤ 1 * ‖x‖ * ‖y‖
    rw [norm_mul, one_mul, mul_comm]
  have h1 : (∫ a, f a * g a ∂μ) = ∫ a, B.holder 1 g f a ∂μ :=
    (integral_congr_ae (B.coeFn_holder (r := 1) g f)).symm
  rw [reflPhi_apply, h1]
  calc ‖∫ a, B.holder 1 g f a ∂μ‖ ≤ ∫ a, ‖B.holder 1 g f a‖ ∂μ := norm_integral_le_integral_norm _
    _ = ‖B.holder 1 g f‖ := (L1.norm_eq_integral_norm _).symm
    _ ≤ ‖B‖ * ‖g‖ * ‖f‖ := B.norm_holder_apply_apply_le g f
    _ ≤ ‖g‖ * ‖f‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_of_le_one_left (norm_nonneg _) h0

/-- Two functions are compared by their integrals over the sets of finite measure. -/
private theorem refl_le_of_setIntegral [SigmaFinite μ] {k w : α → ℝ}
    (hk : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn k s μ)
    (hw : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn w s μ)
    (h : ∀ s, MeasurableSet s → μ s < ∞ → ∫ a in s, |k a| ∂μ ≤ ∫ a in s, w a ∂μ) :
    ∀ᵐ a ∂μ, |k a| ≤ w a := by
  have h1 : 0 ≤ᵐ[μ] fun a => w a - |k a| :=
    ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s h1 h2 => Integrable.sub (hw s h1 h2) (Integrable.abs (hk s h1 h2)))
      fun s h1 h2 => by
        rw [integral_sub (hw s h1 h2) (Integrable.abs (hk s h1 h2))]
        exact sub_nonneg.mpr (h s h1 h2)
  exact h1.mono fun a ha => sub_nonneg.mp ha

private theorem refl_sign_memLp {s : Set α} (hs : MeasurableSet s) (hfin : μ s < ∞) {k : α → ℝ}
    (hk : AEStronglyMeasurable k μ) (r : ℝ≥0∞) :
    MemLp (s.indicator fun a => (SignType.sign (k a) : ℝ)) r μ := by
  have : Fact (μ s < ∞) := ⟨hfin⟩
  have h1 : AEStronglyMeasurable (fun a => (SignType.sign (k a) : ℝ)) μ :=
    (refl_sign_measurable.comp_aemeasurable hk.aemeasurable).aestronglyMeasurable
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
    (MemLp.of_bound h1.restrict 1 (ae_of_all _ fun a => refl_abs_sign_le (k a)))

private theorem refl_sign_pair {s : Set α} (hs : MeasurableSet s) {k : α → ℝ} {r : ℝ≥0∞}
    (h : MemLp (s.indicator fun a => (SignType.sign (k a) : ℝ)) r μ) :
    ∫ a, h.toLp _ a * k a ∂μ = ∫ a in s, |k a| ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (h.coeFn_toLp.mono fun a ha => ?_)
  refine (congrArg (fun t : ℝ => t * k a) ha).trans ?_
  by_cases hsa : a ∈ s
  · change s.indicator (fun a => (SignType.sign (k a) : ℝ)) a * k a = s.indicator (fun a => |k a|) a
    rw [indicator_of_mem hsa, indicator_of_mem hsa, sign_mul_self]
  · change s.indicator (fun a => (SignType.sign (k a) : ℝ)) a * k a = s.indicator (fun a => |k a|) a
    rw [indicator_of_notMem hsa, indicator_of_notMem hsa, zero_mul]

private theorem refl_phi_ge_one [SigmaFinite μ] (hp : p = 1) (g : Lp ℝ q μ) :
    ‖g‖ ≤ ‖reflPhi μ p q g‖ := by
  subst hp
  obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
  refine refl_Linf_norm_le g (norm_nonneg _) (refl_le_of_setIntegral (fun s _ h2 => ?_)
    (fun s _ h2 => ?_) fun s h1 h2 => ?_)
  · exact Measure.integrableOn_of_bounded h2.ne (Lp.aestronglyMeasurable g)
      (ae_restrict_of_ae (refl_Linf_ae_le g))
  · exact Measure.integrableOn_of_bounded h2.ne aestronglyMeasurable_const
      (ae_of_all _ fun _ => le_rfl)
  · have hm := refl_sign_memLp h1 h2 (Lp.aestronglyMeasurable g) 1
    have h3 := (reflPhi μ 1 ∞ g).le_opNorm (hm.toLp _)
    rw [reflPhi_apply, refl_sign_pair h1 hm] at h3
    have h4 : ‖hm.toLp _‖ ≤ μ.real s := by
      rw [refl_L1_norm, ← integral_indicator_one h1]
      refine integral_mono_ae (refl_integrable_abs _) ?_ (hm.coeFn_toLp.mono fun a ha => ?_)
      · exact (integrable_indicator_iff h1).mpr (Measure.integrableOn_of_bounded h2.ne
          aestronglyMeasurable_const (ae_of_all _ fun _ => le_rfl))
      · refine (congrArg abs ha).le.trans ?_
        by_cases hsa : a ∈ s
        · rw [indicator_of_mem hsa, indicator_of_mem hsa]
          exact refl_abs_sign_le _
        · rw [indicator_of_notMem hsa, indicator_of_notMem hsa, abs_zero]
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))

private theorem refl_phi_ge_top (hp : p = ∞) (g : Lp ℝ q μ) : ‖g‖ ≤ ‖reflPhi μ p q g‖ := by
  subst hp
  obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
  have h1 : AEStronglyMeasurable (fun a => (SignType.sign (g a) : ℝ)) μ :=
    (refl_sign_measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable g).aemeasurable).aestronglyMeasurable
  have hm : MemLp (fun a => (SignType.sign (g a) : ℝ)) ∞ μ :=
    memLp_top_of_bound h1 1 (ae_of_all _ fun a => refl_abs_sign_le (g a))
  have h2 : ‖hm.toLp _‖ ≤ 1 := by
    refine refl_Linf_norm_le _ zero_le_one (hm.coeFn_toLp.mono fun a ha => ?_)
    rw [ha]
    exact refl_abs_sign_le (g a)
  have h3 := (reflPhi μ ∞ 1 g).le_opNorm (hm.toLp _)
  have h4 : ∫ a, hm.toLp _ a * g a ∂μ = ‖g‖ := by
    rw [refl_L1_norm]
    refine integral_congr_ae (hm.coeFn_toLp.mono fun a ha => ?_)
    exact (congrArg (fun t : ℝ => t * g a) ha).trans (sign_mul_self (g a))
  rw [reflPhi_apply, h4] at h3
  exact (le_abs_self _).trans (h3.trans (mul_le_of_le_one_right (norm_nonneg _) h2))

private theorem refl_phi_norming (hp : p ≠ ∞) (hq : q ≠ ∞) (g : Lp ℝ q μ) :
    reflPhi μ p q g ((refl_norming_mem hq hp g).toLp (reflNorming q μ g)) = ‖g‖ := by
  rw [reflPhi_apply, ← refl_norming_pair hq hp g]
  refine integral_congr_ae ((refl_norming_mem hq hp g).coeFn_toLp.mono fun a ha => ?_)
  exact (congrArg (fun t : ℝ => t * g a) ha).trans (mul_comm _ _)

private theorem refl_phi_norm (h : p ≠ 1 ∨ SigmaFinite μ) (g : Lp ℝ q μ) :
    ‖reflPhi μ p q g‖ = ‖g‖ := by
  refine le_antisymm (refl_phi_le g) ?_
  by_cases hp1 : p = 1
  · have : SigmaFinite μ := h.resolve_left (not_not.mpr hp1)
    exact refl_phi_ge_one hp1 g
  by_cases hp : p = ∞
  · exact refl_phi_ge_top hp g
  have hq : q ≠ ∞ := fun hq => hp1 ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq)
  rcases eq_or_ne g 0 with rfl | hg
  · rw [norm_zero]
    exact norm_nonneg _
  · have h1 := (reflPhi μ p q g).le_opNorm ((refl_norming_mem hq hp g).toLp (reflNorming q μ g))
    rw [refl_phi_norming hp hq, refl_norming_norm hq hp hg, mul_one] at h1
    exact (le_abs_self _).trans h1

private theorem refl_uniformly_convex (hp1 : p ≠ 1) (hp : p ≠ ∞) (μ : Measure α) :
    BspUniformlyConvex (Lp ℝ p μ) :=
  (bsp_clarkson p (lt_of_le_of_ne Fact.out (Ne.symm hp1)) hp).1 μ

/-- **Proposition (the norm of a functional given by a function).** Let `1 ≤ p ≤ ∞` and
`g ∈ L^q(μ)`. For `p = 1` let `μ` be `σ`-finite. Then `‖φ_g‖ = ‖g‖`. For `1 < p < ∞` and `g ≠ 0`,
the norm is attained on the unit sphere of `L^p` exactly at `f = u_g`. -/
@[book "prop:refl-holder-norm"]
theorem refl_holder_norm (g : Lp ℝ q μ) :
    (p ≠ 1 ∨ SigmaFinite μ → ‖reflPhi μ p q g‖ = ‖g‖) ∧
    (p ≠ 1 → p ≠ ∞ → g ≠ 0 → ∀ f : Lp ℝ p μ,
      (‖f‖ = 1 ∧ reflPhi μ p q g f = ‖reflPhi μ p q g‖) ↔ f =ᵐ[μ] reflNorming q μ g) := by
  refine ⟨fun h => refl_phi_norm h g, fun hp1 hp hg f => ?_⟩
  have hq : q ≠ ∞ := fun hq => hp1 ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq)
  have hn : ‖reflPhi μ p q g‖ = ‖g‖ := refl_phi_norm (Or.inl hp1) g
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
  set u := (refl_norming_mem hq hp g).toLp (reflNorming q μ g) with hu
  have hu1 : ‖u‖ = 1 := refl_norming_norm hq hp hg
  have hu2 : reflPhi μ p q g u = ‖g‖ := refl_phi_norming hp hq g
  have hu3 : u =ᵐ[μ] reflNorming q μ g := (refl_norming_mem hq hp g).coeFn_toLp
  rw [hn]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : f = u := by
      by_contra hne
      have h4 : 0 < ‖f - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have h5 : ‖f - u‖ ≤ 2 := by
        have := norm_sub_le f u
        rw [h1, hu1] at this
        linarith
      obtain ⟨δ, hδ, h6⟩ := refl_uniformly_convex hp1 hp μ ‖f - u‖ h4 h5
      have h7 := h6 f u h1.le hu1.le le_rfl
      have h8 := (reflPhi μ p q g).le_opNorm ((1 / 2 : ℝ) • (f + u))
      rw [map_smul, map_add, h2, hu2, hn, smul_eq_mul] at h8
      have h9 := (le_abs_self _).trans h8
      nlinarith
    rw [h3]
    exact hu3
  · intro h
    rw [Lp.ext (h.trans hu3.symm)]
    exact ⟨hu1, hu2⟩

/-- A map `g ↦ φ_g` that keeps norms and is onto is an isometric isomorphism. -/
private theorem refl_dual_of_surjective (hn : ∀ g : Lp ℝ q μ, ‖reflPhi μ p q g‖ = ‖g‖)
    (hs : Function.Surjective (reflPhi μ p q)) :
    (∀ φ : StrongDual ℝ (Lp ℝ p μ), ∃! g : Lp ℝ q μ, φ = reflPhi μ p q g) ∧
    (∀ g : Lp ℝ q μ, ‖reflPhi μ p q g‖ = ‖g‖) ∧
    ∃ e : Lp ℝ q μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p μ), ∀ g, e g = reflPhi μ p q g := by
  let i : Lp ℝ q μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p μ) := ⟨(reflPhi μ p q).toLinearMap, hn⟩
  refine ⟨fun φ => ?_, hn, LinearIsometryEquiv.ofSurjective i hs, fun g => rfl⟩
  obtain ⟨g, rfl⟩ := hs φ
  exact ⟨g, rfl, fun g' h => i.injective h.symm⟩

private theorem refl_phi_isClosed_range (hn : ∀ g : Lp ℝ q μ, ‖reflPhi μ p q g‖ = ‖g‖) :
    IsClosed (range (reflPhi μ p q)) := by
  let i : Lp ℝ q μ →ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p μ) := ⟨(reflPhi μ p q).toLinearMap, hn⟩
  exact i.isometry.isClosedEmbedding.isClosed_range

private theorem refl_Lp_reflexive (hp1 : p ≠ 1) (hp : p ≠ ∞) (μ : Measure α) :
    ReflReflexive ℝ (Lp ℝ p μ) :=
  refl_milman_pettis (refl_uniformly_convex hp1 hp μ)

/-- **Theorem (the dual of `L^p`).** Let `μ` be a measure, and let `1 < p < ∞`. For each
`φ ∈ L^p(μ)*` there is exactly one `g ∈ L^q(μ)` with `φ = φ_g`, and `‖g‖ = ‖φ‖`. So `g ↦ φ_g` is an
isometric isomorphism of `L^q(μ)` onto `L^p(μ)*`.

In Lean: the book uses the Radon-Nikodym theorem. This proof uses that `L^p(μ)` is uniformly convex
and so reflexive. -/
@[book "thm:refl-lp-dual"]
theorem refl_lp_dual (hp1 : p ≠ 1) (hp : p ≠ ∞) :
    (∀ φ : StrongDual ℝ (Lp ℝ p μ), ∃! g : Lp ℝ q μ, φ = reflPhi μ p q g) ∧
    (∀ g : Lp ℝ q μ, ‖reflPhi μ p q g‖ = ‖g‖) ∧
    ∃ e : Lp ℝ q μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ p μ), ∀ g, e g = reflPhi μ p q g := by
  have hq : q ≠ ∞ := fun hq => hp1 ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq)
  have hn : ∀ g : Lp ℝ q μ, ‖reflPhi μ p q g‖ = ‖g‖ := refl_phi_norm (Or.inl hp1)
  refine refl_dual_of_surjective hn fun φ => ?_
  let R : Submodule ℝ (StrongDual ℝ (Lp ℝ p μ)) := LinearMap.range (reflPhi μ p q).toLinearMap
  have hR : IsClosed (R : Set (StrongDual ℝ (Lp ℝ p μ))) := refl_phi_isClosed_range hn
  obtain ⟨⟨ξ, hξ0, -, hξ⟩, -⟩ := hahn_distance R φ
  obtain ⟨f, rfl⟩ := refl_Lp_reflexive hp1 hp μ ξ
  have h1 : f = 0 := by
    have h2 : (reflPhi μ p q ((refl_norming_mem hp hq f).toLp (reflNorming p μ f))) f = 0 :=
      hξ0 _ ⟨_, rfl⟩
    rw [reflPhi_apply] at h2
    refine norm_eq_zero.mp (Eq.trans ?_ h2)
    rw [← refl_norming_pair hp hq f]
    refine integral_congr_ae ((refl_norming_mem hp hq f).coeFn_toLp.mono fun a ha => ?_)
    exact (congrArg (fun t : ℝ => f a * t) ha).symm
  rw [h1, map_zero, zero_apply] at hξ
  exact (hR.mem_iff_infDist_zero ⟨0, R.zero_mem⟩).mpr hξ.symm

/-- **Proposition (the spaces `L^p` are reflexive).** Let `1 < p < ∞`, and let `μ` be a measure.
Then `L^p(μ)` is reflexive. In particular `ℓ^p` is reflexive. -/
@[book "prop:refl-ellp"]
theorem refl_ellp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : p ≠ 1) (hp : p ≠ ∞) :
    (∀ {α : Type w} [MeasurableSpace α] (μ : Measure α), ReflReflexive ℝ (Lp ℝ p μ)) ∧
    ReflReflexive ℝ (lp (fun _ : ℕ => ℝ) p) :=
  have h := bsp_clarkson.{w} p (lt_of_le_of_ne Fact.out (Ne.symm hp1)) hp
  ⟨fun μ => refl_milman_pettis (h.1 μ), refl_milman_pettis h.2⟩

end Pairing

/-! ### The duals of `L¹` and `L^∞` -/

section L1

variable {α : Type w} [MeasurableSpace α] {μ : Measure α}

private theorem refl_L2_integrableOn {f : α → ℝ} (hf : MemLp f 2 μ) {s : Set α} (hfin : μ s < ∞) :
    IntegrableOn f s μ := by
  have : Fact (μ s < ∞) := ⟨hfin⟩
  exact (hf.restrict s).integrable one_le_two

/-- For a `σ`-finite measure there is a positive function in `L²`. -/
private theorem refl_weight (μ : Measure α) [SigmaFinite μ] :
    ∃ v : α → ℝ, (∀ a, 0 < v a) ∧ Measurable v ∧ MemLp v 2 μ := by
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ (one_ne_zero (α := ℝ≥0∞))
  have hvm : Measurable fun a => √(w a : ℝ) := hwm.coe_nnreal_real.sqrt
  refine ⟨fun a => √(w a : ℝ), fun a => Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hw0 a)), hvm,
    (memLp_two_iff_integrable_sq hvm.aestronglyMeasurable).mpr ?_⟩
  have h1 : Integrable (fun a => (w a : ℝ)) μ := ⟨hwm.coe_nnreal_real.aestronglyMeasurable,
    hasFiniteIntegral_iff_ofNNReal.mpr (hwi.trans ENNReal.one_lt_top)⟩
  exact h1.congr (ae_of_all _ fun a => (Real.sq_sqrt (w a).2).symm)

/-- The products `v h` with `h ∈ L²` are dense in `L¹`. -/
private theorem refl_weight_dense {v : α → ℝ} (hv0 : ∀ a, 0 < v a) (hvm : Measurable v)
    (hv2 : MemLp v 2 μ) {T : Lp ℝ 2 μ → Lp ℝ 1 μ} (hT : ∀ h, T h =ᵐ[μ] fun a => v a * h a) :
    DenseRange T := by
  intro f
  have hfm : Measurable f := (Lp.stronglyMeasurable f).measurable
  let S : ℕ → Set α := fun n => {a | |f a| ≤ n * v a ^ 2}
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_le (refl_measurable_abs hfm) ((hvm.pow_const 2).const_mul _)
  have hH : ∀ n : ℕ, MemLp ((S n).indicator fun a => f a / v a) 2 μ := fun n => by
    refine MemLp.of_le (hv2.const_mul (n : ℝ))
      ((hfm.div hvm).indicator (hS n)).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ S n
    · rw [indicator_of_mem ha, Real.norm_eq_abs, abs_div, abs_of_pos (hv0 a),
        div_le_iff₀ (hv0 a), Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (hv0 a).le)]
      have h1 : |f a| ≤ n * v a ^ 2 := ha
      linarith
    · rw [indicator_of_notMem ha, norm_zero]
      exact norm_nonneg _
  have e : ∀ n, ‖T ((hH n).toLp _) - f‖ = ∫ a, |(S n)ᶜ.indicator f a| ∂μ := fun n => by
    rw [refl_L1_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (T ((hH n).toLp _)) f, hT ((hH n).toLp _), (hH n).coeFn_toLp]
      with a h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases ha : a ∈ S n
    · rw [indicator_of_mem ha, indicator_of_notMem (notMem_compl_iff.mpr ha), ← mul_div_assoc,
        mul_div_cancel_left₀ _ (hv0 a).ne', sub_self]
    · rw [indicator_of_notMem ha, indicator_of_mem (mem_compl ha), mul_zero, zero_sub, abs_neg]
  refine mem_closure_of_tendsto (f := fun n => T ((hH n).toLp _)) (b := atTop) ?_
    (Eventually.of_forall fun n => mem_range_self _)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [e]
  rw [← integral_zero α ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun a => |f a|)
    (fun n => (refl_measurable_abs (hfm.indicator (hS n).compl)).aestronglyMeasurable)
    (refl_integrable_abs f)
    (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
  · rw [Real.norm_eq_abs, abs_abs]
    by_cases ha : a ∈ (S n)ᶜ
    · rw [indicator_of_mem ha]
    · rw [indicator_of_notMem ha, abs_zero]
      exact abs_nonneg _
  · obtain ⟨N, hN⟩ := exists_nat_ge (|f a| / v a ^ 2)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have h2 : 0 < v a ^ 2 := by have := hv0 a; positivity
    have ha : a ∈ S n := by
      change |f a| ≤ n * v a ^ 2
      rw [div_le_iff₀ h2] at hN
      have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
      exact hN.trans (mul_le_mul_of_nonneg_right h3 h2.le)
    change (0 : ℝ) = |(S n)ᶜ.indicator f a|
    rw [indicator_of_notMem (notMem_compl_iff.mpr ha), abs_zero]

/-- **Theorem (the dual of `L¹`).** Let `μ` be a `σ`-finite measure. For each `φ ∈ L¹(μ)*` there is
exactly one `g ∈ L^∞(μ)` with `φ = φ_g`, and `‖g‖ = ‖φ‖`. So `g ↦ φ_g` is an isometric isomorphism
of `L^∞(μ)` onto `L¹(μ)*`.

In Lean: the book uses the Radon-Nikodym theorem. This proof takes a positive function `v ∈ L²` and
uses the functional `h ↦ φ(v h)` on the Hilbert space `L²`. -/
@[book "thm:refl-l1-dual"]
theorem refl_l1_dual [SigmaFinite μ] :
    (∀ φ : StrongDual ℝ (Lp ℝ 1 μ), ∃! g : Lp ℝ ∞ μ, φ = reflPhi μ 1 ∞ g) ∧
    (∀ g : Lp ℝ ∞ μ, ‖reflPhi μ 1 ∞ g‖ = ‖g‖) ∧
    ∃ e : Lp ℝ ∞ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp ℝ 1 μ), ∀ g, e g = reflPhi μ 1 ∞ g := by
  refine refl_dual_of_surjective (refl_phi_norm (Or.inr inferInstance)) fun φ => ?_
  obtain ⟨v, hv0, hvm, hv2⟩ := refl_weight μ
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ := B.holderL μ 2 2 1 (hv2.toLp v)
  have hT : ∀ h : Lp ℝ 2 μ, T h =ᵐ[μ] fun a => v a * h a := fun h => by
    filter_upwards [B.coeFn_holder (r := 1) (hv2.toLp v) h, hv2.coeFn_toLp] with a h1 h2
    refine h1.trans ?_
    rw [h2]
    rfl
  let k : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (φ.comp T)
  have hk : ∀ h : Lp ℝ 2 μ, φ (T h) = ∫ a, h a * k a ∂μ := fun h => by
    have h1 : ⟪k, h⟫_ℝ = φ (T h) := InnerProductSpace.toDual_symm_apply
    rw [← h1, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change ⟪k a, h a⟫_ℝ = h a * k a
    simp
  have hb : ∀ᵐ a ∂μ, |k a| ≤ ‖φ‖ * v a := by
    refine refl_le_of_setIntegral (fun s _ h2 => refl_L2_integrableOn (Lp.memLp k) h2)
      (fun s _ h2 => (refl_L2_integrableOn hv2 h2).const_mul _) fun s h1 h2 => ?_
    have hm := refl_sign_memLp h1 h2 (Lp.aestronglyMeasurable k) 2
    have h3 := φ.le_opNorm (T (hm.toLp _))
    rw [hk, refl_sign_pair h1 hm] at h3
    have h4 : ‖T (hm.toLp _)‖ ≤ ∫ a in s, v a ∂μ := by
      rw [refl_L1_norm, ← integral_indicator h1]
      refine integral_mono_ae (refl_integrable_abs _)
        ((integrable_indicator_iff h1).mpr (refl_L2_integrableOn hv2 h2)) ?_
      filter_upwards [hT (hm.toLp _), hm.coeFn_toLp] with a h5 h6
      rw [h5, h6, abs_mul, abs_of_pos (hv0 a)]
      by_cases hsa : a ∈ s
      · rw [indicator_of_mem hsa, indicator_of_mem hsa]
        exact mul_le_of_le_one_right (hv0 a).le (refl_abs_sign_le _)
      · rw [indicator_of_notMem hsa, indicator_of_notMem hsa, abs_zero, mul_zero]
    rw [integral_const_mul]
    exact (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
  have hg : MemLp (fun a => k a / v a) ∞ μ := by
    refine memLp_top_of_bound ((Lp.stronglyMeasurable k).measurable.div hvm).aestronglyMeasurable
      ‖φ‖ (hb.mono fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hv0 a), div_le_iff₀ (hv0 a)]
    exact ha
  refine ⟨hg.toLp _, DFunLike.coe_injective ?_⟩
  refine (refl_weight_dense hv0 hvm hv2 hT).equalizer (reflPhi μ 1 ∞ (hg.toLp _)).continuous
    φ.continuous (funext fun h => ?_)
  change reflPhi μ 1 ∞ (hg.toLp _) (T h) = φ (T h)
  rw [hk, reflPhi_apply]
  refine integral_congr_ae ?_
  filter_upwards [hT h, hg.coeFn_toLp] with a h1 h2
  rw [h1, h2]
  have h3 := (hv0 a).ne'
  field_simp

end L1

section LInfty

private theorem refl_unit_real {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : unitVol.real (Icc 0 b) = b := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right h1), Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal h0]

private theorem refl_inv_le (n : ℕ) : (0 : ℝ) < 1 / (n + 1) ∧ (1 : ℝ) / (n + 1) ≤ 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  linarith [n.cast_nonneg (α := ℝ)]

private theorem refl_mean_le (f : Lp ℝ ∞ unitVol) (n : ℕ) :
    |(n + 1) * ∫ t in Icc (0 : ℝ) (1 / (n + 1)), f t ∂unitVol| ≤ ‖f‖ := by
  have h1 := norm_integral_le_of_norm_le_const (μ := unitVol.restrict (Icc (0 : ℝ) (1 / (n + 1))))
    (f := f) (C := ‖f‖) (ae_restrict_of_ae (refl_Linf_ae_le f))
  rw [measureReal_restrict_apply_univ, refl_unit_real (refl_inv_le n).1.le (refl_inv_le n).2,
    Real.norm_eq_abs] at h1
  have h2 : (0 : ℝ) < n + 1 := by positivity
  rw [abs_mul, abs_of_pos h2]
  calc (n + 1) * |∫ t in Icc (0 : ℝ) (1 / (n + 1)), f t ∂unitVol|
      ≤ (n + 1) * (‖f‖ * (1 / (n + 1))) := mul_le_mul_of_nonneg_left h1 h2.le
    _ = ‖f‖ := by field_simp

private theorem refl_Linf_integrable (f : Lp ℝ ∞ unitVol) : Integrable f unitVol :=
  (Lp.memLp f).integrable le_top

/-- The operator that sends `f ∈ L^∞[0, 1]` to the sequence of its means over the intervals
`[0, 1/n]` for `n ≥ 1`. The first term has index `0` in Lean. -/
noncomputable def reflMeans : Lp ℝ ∞ unitVol →ₗ[ℝ] lp (fun _ : ℕ => ℝ) ∞ where
  toFun f := ⟨fun n => (n + 1) * ∫ t in Icc (0 : ℝ) (1 / (n + 1)), f t ∂unitVol,
    memℓp_infty ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact refl_mean_le f n⟩⟩
  map_add' f g := lp.ext (funext fun n => by
    change (n + 1) * ∫ t in Icc (0 : ℝ) (1 / (n + 1)), (f + g : Lp ℝ ∞ unitVol) t ∂unitVol =
      (n + 1) * (∫ t in Icc (0 : ℝ) (1 / (n + 1)), f t ∂unitVol) +
      (n + 1) * ∫ t in Icc (0 : ℝ) (1 / (n + 1)), g t ∂unitVol
    rw [← mul_add, ← integral_add (refl_Linf_integrable f).integrableOn
      (refl_Linf_integrable g).integrableOn]
    exact congrArg _ (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))))
  map_smul' c f := lp.ext (funext fun n => by
    change (n + 1) * ∫ t in Icc (0 : ℝ) (1 / (n + 1)), (c • f : Lp ℝ ∞ unitVol) t ∂unitVol =
      c * ((n + 1) * ∫ t in Icc (0 : ℝ) (1 / (n + 1)), f t ∂unitVol)
    rw [mul_left_comm c, ← integral_const_mul c]
    exact congrArg _ (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))))

theorem reflMeans_apply (f : Lp ℝ ∞ unitVol) (n : ℕ) :
    reflMeans f n = (n + 1) * ∫ t in Icc (0 : ℝ) (1 / (n + 1)), f t ∂unitVol := rfl

private theorem refl_means_norm (f : Lp ℝ ∞ unitVol) : ‖reflMeans f‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_le (norm_nonneg f) fun n => refl_mean_le f n

private theorem refl_means_one : reflMeans (Lp.const ∞ unitVol (1 : ℝ)) = 1 := by
  refine lp.ext (funext fun n => ?_)
  rw [reflMeans_apply]
  have h1 : ∫ t in Icc (0 : ℝ) (1 / (n + 1)), (Lp.const ∞ unitVol (1 : ℝ)) t ∂unitVol =
      1 / (n + 1) := by
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_const ∞ unitVol (1 : ℝ)))]
    change ∫ t in Icc (0 : ℝ) (1 / (n + 1)), (1 : ℝ) ∂unitVol = _
    rw [setIntegral_const, refl_unit_real (refl_inv_le n).1.le (refl_inv_le n).2, smul_eq_mul,
      mul_one]
  rw [h1]
  exact mul_one_div_cancel (by positivity)

/-- **Proposition (the dual of `L^∞[0, 1]` is larger than `L¹`).** Let `L` be a Banach limit, and
for `f ∈ L^∞[0, 1]` let `Λ(f)` be the value of `L` at the sequence of the means of `f` over the
intervals `[0, 1/n]`. The functional `Λ` is bounded on `L^∞[0, 1]`,
with `‖Λ‖ = 1`. It is not `φ_h` for any
`h ∈ L¹[0, 1]`. So `h ↦ φ_h` maps `L¹[0, 1]` onto a proper closed subspace of `L^∞[0, 1]*`.

In Lean: the last part says that `h ↦ φ_h` keeps norms and that its range is closed and is not the
whole dual. -/
@[book "prop:refl-linfty-dual"]
theorem refl_linfty_dual {L : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] ℝ} (hL : HahnBanachLimit L) :
    (∃ Λ : StrongDual ℝ (Lp ℝ ∞ unitVol), (∀ f, Λ f = L (reflMeans f)) ∧ ‖Λ‖ = 1 ∧
      ∀ h : Lp ℝ 1 unitVol, Λ ≠ reflPhi unitVol ∞ 1 h) ∧
    (∀ h : Lp ℝ 1 unitVol, ‖reflPhi unitVol ∞ 1 h‖ = ‖h‖) ∧
    IsClosed (range (reflPhi unitVol ∞ 1)) ∧ range (reflPhi unitVol ∞ 1) ≠ univ := by
  obtain ⟨-, hlim, F, hF, hF1⟩ := hahn_banach_limit_exists.2 L hL
  let Λ : StrongDual ℝ (Lp ℝ ∞ unitVol) :=
    LinearMap.mkContinuous (L ∘ₗ reflMeans) 1 fun f => by
      change ‖L (reflMeans f)‖ ≤ 1 * ‖f‖
      rw [← hF, one_mul]
      have h1 := F.le_opNorm (reflMeans f)
      rw [hF1, one_mul] at h1
      exact h1.trans (refl_means_norm f)
  have hΛ : ∀ f, Λ f = L (reflMeans f) := fun f => rfl
  have hΛ1 : Λ (Lp.const ∞ unitVol (1 : ℝ)) = 1 := by rw [hΛ, refl_means_one, hL.one]
  have hn : ∀ h : Lp ℝ 1 unitVol, ‖reflPhi unitVol ∞ 1 h‖ = ‖h‖ :=
    refl_phi_norm (Or.inl ENNReal.top_ne_one)
  have hnot : ∀ h : Lp ℝ 1 unitVol, Λ ≠ reflPhi unitVol ∞ 1 h := by
    intro h hh
    let S : ℕ → Set ℝ := fun m => Ioc (1 / (m + 1)) 1
    have hSm : ∀ m, MeasurableSet (S m) := fun m => measurableSet_Ioc
    have hSf : ∀ m, unitVol (S m) ≠ ∞ := fun m => measure_ne_top _ _
    have h1 : ∀ m, ∫ t in S m, h t ∂unitVol = 0 := by
      intro m
      let f : Lp ℝ ∞ unitVol := indicatorConstLp ∞ (hSm m) (hSf m) (1 : ℝ)
      have hf : f =ᵐ[unitVol] (S m).indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
      have h2 : reflPhi unitVol ∞ 1 h f = ∫ t in S m, h t ∂unitVol := by
        rw [reflPhi_apply, ← integral_indicator (hSm m)]
        refine integral_congr_ae (hf.mono fun t ht => ?_)
        refine (congrArg (fun s : ℝ => s * h t) ht).trans ?_
        by_cases hs : t ∈ S m
        · rw [indicator_of_mem hs, indicator_of_mem hs, one_mul]
        · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]
      have h3 : ∀ n, m ≤ n → reflMeans f n = 0 := fun n hn => by
        rw [reflMeans_apply]
        have h4 : ∫ t in Icc (0 : ℝ) (1 / (n + 1)), f t ∂unitVol = 0 := by
          rw [integral_congr_ae (ae_restrict_of_ae hf)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => indicator_of_notMem ?_ _
          intro hs
          have h5 : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := by
            have : (m : ℝ) ≤ n := by exact_mod_cast hn
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          exact absurd (hs.1.trans_le (ht.2.trans h5)) (lt_irrefl _)
        rw [h4, mul_zero]
      have h4 : Tendsto (fun n => reflMeans f n) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m, fun n hn => (h3 n hn).symm⟩)
      rw [← h2, ← hh, hΛ]
      exact tendsto_nhds_unique (hlim (reflMeans f) ⟨0, h4⟩) h4
    have hmono : Monotone S := fun m n hmn => Ioc_subset_Ioc_left (by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
    have hU : ⋃ m, S m = Ioc (0 : ℝ) 1 := by
      ext t
      rw [mem_iUnion]
      refine ⟨fun ⟨m, hm⟩ => ⟨(refl_inv_le m).1.trans hm.1, hm.2⟩, fun ht => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht.1
      exact ⟨m, hm, ht.2⟩
    have hi : Integrable h unitVol := (Lp.memLp h).integrable le_rfl
    have h2 := tendsto_setIntegral_of_monotone hSm hmono (μ := unitVol) (f := h) hi.integrableOn
    simp only [h1] at h2
    rw [hU] at h2
    have h3 : ∫ t in Ioc (0 : ℝ) 1, h t ∂unitVol = 0 := tendsto_nhds_unique h2 tendsto_const_nhds
    have h4 : ∫ t in Ioc (0 : ℝ) 1, h t ∂unitVol = ∫ t, h t ∂unitVol := by
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1),
        integral_Icc_eq_integral_Ioc]
    have h5 : reflPhi unitVol ∞ 1 h (Lp.const ∞ unitVol (1 : ℝ)) = ∫ t, h t ∂unitVol := by
      rw [reflPhi_apply]
      refine integral_congr_ae ((Lp.coeFn_const ∞ unitVol (1 : ℝ)).mono fun t ht => ?_)
      exact (congrArg (fun s : ℝ => s * h t) ht).trans (one_mul _)
    rw [← hh, hΛ1, ← h4, h3] at h5
    exact one_ne_zero h5
  refine ⟨⟨Λ, hΛ, le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_, hnot⟩, hn,
    refl_phi_isClosed_range hn, fun hu => ?_⟩
  · have h1 := Λ.le_opNorm (Lp.const ∞ unitVol (1 : ℝ))
    rw [hΛ1, norm_one] at h1
    refine h1.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    refine refl_Linf_norm_le _ zero_le_one ((Lp.coeFn_const ∞ unitVol (1 : ℝ)).mono fun t ht => ?_)
    rw [ht, Function.const_apply, abs_one]
  · obtain ⟨h, hh⟩ : Λ ∈ range (reflPhi unitVol ∞ 1) := hu ▸ mem_univ Λ
    exact hnot h hh.symm

end LInfty

/-! ### The dual of `L^∞` -/

section Ba

variable {α : Type w} [MeasurableSpace α] (μ : Measure α)

/-- The space `ba(μ)` of the bounded and additive set functions that vanish on the null sets.

In Lean: a set function is defined for each `A ⊆ α`, and it is `0` if `A` is not measurable. -/
def ReflBa : Submodule ℝ (Set α → ℝ) where
  carrier := {l | (∀ A, ¬ MeasurableSet A → l A = 0) ∧
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → l (A ∪ B) = l A + l B) ∧
    (∀ A, MeasurableSet A → μ A = 0 → l A = 0) ∧ ∃ C, ∀ A, |l A| ≤ C}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ _ => (add_zero 0).symm, fun _ _ _ => rfl,
    0, fun _ => abs_zero.le⟩
  add_mem' := by
    rintro l m ⟨h1, h2, h3, C, h4⟩ ⟨k1, k2, k3, D, k4⟩
    refine ⟨fun A hA => ?_, fun A B hA hB hd => ?_, fun A hA h0 => ?_, C + D, fun A => ?_⟩
    · rw [Pi.add_apply, h1 A hA, k1 A hA, add_zero]
    · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h2 A B hA hB hd, k2 A B hA hB hd]
      ring
    · rw [Pi.add_apply, h3 A hA h0, k3 A hA h0, add_zero]
    · exact (abs_add_le _ _).trans (add_le_add (h4 A) (k4 A))
  smul_mem' := by
    rintro c l ⟨h1, h2, h3, C, h4⟩
    refine ⟨fun A hA => ?_, fun A B hA hB hd => ?_, fun A hA h0 => ?_, |c| * C, fun A => ?_⟩
    · rw [Pi.smul_apply, h1 A hA, smul_zero]
    · rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h2 A B hA hB hd, smul_add]
    · rw [Pi.smul_apply, h3 A hA h0, smul_zero]
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h4 A) (abs_nonneg c)

/-- A finite partition of `α` into measurable sets. An empty set is permitted. -/
def ReflPartition (P : Finset (Set α)) : Prop :=
  (∀ A ∈ P, MeasurableSet A) ∧ (P : Set (Set α)).PairwiseDisjoint id ∧ ⋃₀ (P : Set (Set α)) = univ

open Classical in
/-- The indicator `1_A` as an element of `L^∞(μ)`. It is `0` if `A` is not measurable. -/
noncomputable def reflInd (A : Set α) : Lp ℝ ∞ μ :=
  if hA : MeasurableSet A then
    ((memLp_top_const (μ := μ) (1 : ℝ)).indicator hA.nullMeasurableSet).toLp
      (A.indicator fun _ => (1 : ℝ))
  else 0

variable {μ}

theorem reflInd_coe {A : Set α} (hA : MeasurableSet A) :
    reflInd μ A =ᵐ[μ] A.indicator fun _ => (1 : ℝ) := by
  rw [reflInd, dite_eq_left hA]
  exact MemLp.coeFn_toLp _

private theorem refl_ind_eq {A : Set α} (hA : MeasurableSet A) {f : α → ℝ} (hf : MemLp f ∞ μ)
    (h : f =ᵐ[μ] A.indicator fun _ => (1 : ℝ)) : reflInd μ A = hf.toLp f := by
  rw [reflInd, dite_eq_left hA]
  exact MemLp.toLp_congr _ _ h.symm

private theorem refl_ind_mem (φ : StrongDual ℝ (Lp ℝ ∞ μ)) :
    (fun A => φ (reflInd μ A)) ∈ ReflBa μ := by
  refine ⟨fun A hA => ?_, fun A B hA hB hd => ?_, fun A hA h0 => ?_, ‖φ‖, fun A => ?_⟩
  · change φ (reflInd μ A) = 0
    rw [reflInd, dite_eq_right hA, map_zero]
  · change φ (reflInd μ (A ∪ B)) = φ (reflInd μ A) + φ (reflInd μ B)
    rw [← map_add]
    refine congrArg φ (Lp.ext ?_)
    filter_upwards [Lp.coeFn_add (reflInd μ A) (reflInd μ B), reflInd_coe (μ := μ) hA,
      reflInd_coe (μ := μ) hB, reflInd_coe (μ := μ) (hA.union hB)] with a h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4, indicator_union_of_disjoint hd]
  · change φ (reflInd μ A) = 0
    rw [refl_ind_eq hA MemLp.zero (indicator_meas_zero h0).symm, MemLp.toLp_zero, map_zero]
  · change |φ (reflInd μ A)| ≤ ‖φ‖
    refine (φ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    by_cases hA : MeasurableSet A
    · refine refl_Linf_norm_le _ zero_le_one ((reflInd_coe hA).mono fun a ha => ?_)
      rw [ha]
      by_cases h : a ∈ A
      · rw [indicator_of_mem h, abs_one]
      · rw [indicator_of_notMem h, abs_zero]
        exact zero_le_one
    · rw [reflInd, dite_eq_right hA, norm_zero]
      exact zero_le_one

/-- The set function `A ↦ φ(1_A)` of a functional `φ` on `L^∞`. -/
private noncomputable def reflSet : StrongDual ℝ (Lp ℝ ∞ μ) →ₗ[ℝ] ReflBa μ where
  toFun φ := ⟨fun A => φ (reflInd μ A), refl_ind_mem φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The class of a simple function in `L^∞`. -/
private noncomputable def reflSimple (μ : Measure α) : SimpleFunc α ℝ →ₗ[ℝ] Lp ℝ ∞ μ where
  toFun s := (s.memLp_top μ).toLp s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem refl_simple_coe (s : SimpleFunc α ℝ) : reflSimple μ s =ᵐ[μ] s :=
  (s.memLp_top μ).coeFn_toLp

/-- The simple functions are dense in `L^∞`. -/
private theorem refl_simple_dense : DenseRange (reflSimple μ) := by
  intro f
  refine Metric.mem_closure_range_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  set N : ℝ := n + 1 with hN
  have hN0 : 0 < N := by positivity
  let S : Set α := {a | |f a| ≤ ‖f‖}
  have hfm : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hS : MeasurableSet S := measurableSet_le (refl_measurable_abs hfm) measurable_const
  let g : α → ℝ := S.indicator f
  have hg : Measurable g := hfm.indicator hS
  have hgb : ∀ a, |g a| ≤ ‖f‖ := fun a => by
    by_cases ha : a ∈ S
    · exact (congrArg abs (indicator_of_mem ha f)).trans_le ha
    · refine (congrArg abs (indicator_of_notMem ha f)).trans_le ?_
      rw [abs_zero]
      exact norm_nonneg f
  let k : α → ℝ := fun a => (⌊N * g a⌋ : ℝ) / N
  have hk : Measurable k :=
    ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp (hg.const_mul N).floor).div_const N
  have hfin : (range k).Finite := by
    refine ((finite_Icc ⌊-(N * ‖f‖)⌋ ⌊N * ‖f‖⌋).image fun z : ℤ => (z : ℝ) / N).subset ?_
    rintro _ ⟨a, rfl⟩
    have h1 := abs_le.mp (hgb a)
    refine ⟨⌊N * g a⌋, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, rfl⟩
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left h1.1 hN0.le
    · exact mul_le_mul_of_nonneg_left h1.2 hN0.le
  let s : SimpleFunc α ℝ := ⟨k, fun x => hk (measurableSet_singleton x), hfin⟩
  refine ⟨s, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (refl_Linf_norm_le _ (half_pos hε).le ?_) (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub f (reflSimple μ s), refl_simple_coe (μ := μ) s,
    refl_Linf_ae_le f] with a h1 h2 h3
  have h4 : g a = f a := indicator_of_mem (show a ∈ S from h3) f
  rw [h1, Pi.sub_apply, h2, ← h4]
  change |g a - (⌊N * g a⌋ : ℝ) / N| ≤ ε / 2
  have h5 : g a - (⌊N * g a⌋ : ℝ) / N = Int.fract (N * g a) / N := by
    rw [Int.fract]
    field_simp
  rw [h5, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) hN0.le)]
  refine le_trans ?_ hn.le
  exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le hN0.le

/-- The integral `∫ s dλ` of a simple function. -/
private noncomputable def reflInt (l : ReflBa μ) : SimpleFunc α ℝ →ₗ[ℝ] ℝ :=
  let T : Set α → ℝ →L[ℝ] ℝ := fun A => l.1 A • ContinuousLinearMap.id ℝ ℝ
  have hT : FinMeasAdditive (0 : Measure α) T := fun A B hA hB _ _ hd => by
    change l.1 (A ∪ B) • _ = _
    rw [l.2.2.1 A B hA hB hd, add_smul]
  { toFun := fun s => s.setToSimpleFunc T
    map_add' := fun s t => SimpleFunc.setToSimpleFunc_add T hT s.integrable_of_isFiniteMeasure
      t.integrable_of_isFiniteMeasure
    map_smul' := fun c s =>
      SimpleFunc.setToSimpleFunc_smul_real T hT c s.integrable_of_isFiniteMeasure }

private theorem refl_int_eq (l : ReflBa μ) (s : SimpleFunc α ℝ) :
    reflInt l s = ∑ x ∈ s.range, l.1 (s ⁻¹' {x}) * x := rfl

private theorem refl_ba_empty (l : ReflBa μ) : l.1 ∅ = 0 :=
  l.2.2.2.1 ∅ MeasurableSet.empty measure_empty

private theorem refl_int_const (l : ReflBa μ) (c : ℝ) {A : Set α} (hA : MeasurableSet A) :
    reflInt l (SimpleFunc.piecewise A hA (SimpleFunc.const α c) (SimpleFunc.const α 0)) =
      l.1 A * c :=
  SimpleFunc.setToSimpleFunc_indicator (fun A => l.1 A • ContinuousLinearMap.id ℝ ℝ)
    (by rw [refl_ba_empty, zero_smul]) hA c

private theorem refl_simple_const (c : ℝ) {A : Set α} (hA : MeasurableSet A) :
    reflSimple μ (SimpleFunc.piecewise A hA (SimpleFunc.const α c) (SimpleFunc.const α 0)) =
      c • reflInd μ A := by
  refine Lp.ext ?_
  filter_upwards [refl_simple_coe (μ := μ)
      (SimpleFunc.piecewise A hA (SimpleFunc.const α c) (SimpleFunc.const α 0)),
    Lp.coeFn_smul c (reflInd μ A), reflInd_coe (μ := μ) hA] with a h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, SimpleFunc.piecewise_apply]
  by_cases h : a ∈ A
  · rw [ite_eq_left h, indicator_of_mem h, smul_eq_mul, mul_one, SimpleFunc.const_apply]
  · rw [ite_eq_right h, indicator_of_notMem h, smul_zero, SimpleFunc.const_apply]

/-- A functional on `L^∞` is the integral for its set function, on the simple functions. -/
private theorem refl_int_simple (φ : StrongDual ℝ (Lp ℝ ∞ μ)) (l : ReflBa μ)
    (h : ∀ A, MeasurableSet A → φ (reflInd μ A) = l.1 A) (s : SimpleFunc α ℝ) :
    φ (reflSimple μ s) = reflInt l s := by
  induction s using SimpleFunc.induction with
  | const c hA => rw [refl_simple_const, refl_int_const, map_smul, h _ hA, smul_eq_mul, mul_comm]
  | add _ hf hg => rw [map_add, map_add, map_add, hf, hg]

/-- The fibres of a simple function are a partition. -/
private theorem refl_fibres [DecidableEq (Set α)] (s : SimpleFunc α ℝ) :
    ReflPartition (s.range.image fun x => s ⁻¹' {x}) ∧
    ∀ F : Set α → ℝ, ∑ A ∈ s.range.image fun x => s ⁻¹' {x}, F A =
      ∑ x ∈ s.range, F (s ⁻¹' {x}) := by
  have hinj : ∀ x ∈ s.range, ∀ y : ℝ, s ⁻¹' {x} = s ⁻¹' {y} → x = y := fun x hx y hxy => by
    obtain ⟨a, rfl⟩ := SimpleFunc.mem_range.mp hx
    have h1 : a ∈ s ⁻¹' {s a} := rfl
    rw [hxy] at h1
    exact h1
  refine ⟨⟨fun A hA => ?_, ?_, ?_⟩, fun F => Finset.sum_image fun x hx y _ => hinj x hx y⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hA
    exact s.measurableSet_fiber x
  · intro A hA B hB hAB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    refine Set.disjoint_left.mpr fun a (h1 : s a = x) (h2 : s a = y) => hAB ?_
    rw [← h1, ← h2]
  · refine eq_univ_of_forall fun a => ⟨s ⁻¹' {s a}, ?_, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s a, SimpleFunc.mem_range_self s a, rfl⟩)

/-- The bound `|∫ s dλ| ≤ c ‖s‖`, where `c` bounds the sums over the partitions. -/
private theorem refl_int_le (l : ReflBa μ) {c : ℝ}
    (hc : ∀ P : Finset (Set α), ReflPartition P → ∑ A ∈ P, |l.1 A| ≤ c) (s : SimpleFunc α ℝ) :
    |reflInt l s| ≤ c * ‖reflSimple μ s‖ := by
  classical
  obtain ⟨h1, h2⟩ := refl_fibres s
  have h3 := hc _ h1
  rw [h2 fun A => |l.1 A|] at h3
  rw [refl_int_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  by_cases h4 : |x| ≤ ‖reflSimple μ s‖
  · exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  · have h5 : ∀ᵐ a ∂μ, a ∉ s ⁻¹' {x} := by
      filter_upwards [refl_simple_coe (μ := μ) s, refl_Linf_ae_le (reflSimple μ s)] with a h6 h7
      intro h8
      have h9 : s a = x := h8
      rw [h6, h9] at h7
      exact h4 h7
    have h6 : l.1 (s ⁻¹' {x}) = 0 :=
      l.2.2.2.1 _ (s.measurableSet_fiber x) (measure_eq_zero_iff_ae_notMem.mpr h5)
    rw [h6, abs_zero, zero_mul, zero_mul]

private theorem refl_ba_sum (l : ReflBa μ) (P : Finset (Set α)) (h1 : ∀ A ∈ P, MeasurableSet A)
    (h2 : (P : Set (Set α)).PairwiseDisjoint id) : l.1 (⋃ A ∈ P, A) = ∑ A ∈ P, l.1 A := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using refl_ba_empty l
  | insert B Q hB ih =>
    have h3 : ∀ A ∈ Q, MeasurableSet A := fun A hA => h1 A (Finset.mem_insert_of_mem hA)
    rw [Finset.coe_insert] at h2
    rw [Finset.set_biUnion_insert, Finset.sum_insert hB, ← ih h3 (h2.subset (subset_insert _ _))]
    refine l.2.2.1 B _ (h1 B (Finset.mem_insert_self B Q)) (Q.measurableSet_biUnion h3) ?_
    refine disjoint_iUnion₂_right.mpr fun A hA => ?_
    exact h2 (mem_insert _ _) (mem_insert_of_mem _ (Finset.mem_coe.mpr hA)) fun h => hB (h ▸ hA)

private theorem refl_ba_bound (l : ReflBa μ) :
    ∃ c, ∀ P : Finset (Set α), ReflPartition P → ∑ A ∈ P, |l.1 A| ≤ c := by
  classical
  obtain ⟨C, hC⟩ := l.2.2.2.2
  refine ⟨C + C, fun P hP => ?_⟩
  have key : ∀ Q ⊆ P, |∑ A ∈ Q, l.1 A| ≤ C := fun Q hQ => by
    rw [← refl_ba_sum l Q (fun A hA => hP.1 A (hQ hA)) (hP.2.1.subset (Finset.coe_subset.mpr hQ))]
    exact hC _
  have h5 := Finset.sum_filter_add_sum_filter_not P (fun A => 0 ≤ l.1 A) (fun A => |l.1 A|)
  rw [← h5]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) ((le_abs_self _).trans
      (key _ (Finset.filter_subset (fun A => 0 ≤ l.1 A) P)))
    exact Finset.sum_congr rfl fun A hA => abs_of_nonneg (Finset.mem_filter.mp hA).2
  · refine le_trans (le_of_eq ?_) ((neg_le_abs _).trans
      (key _ (Finset.filter_subset (fun A => ¬ 0 ≤ l.1 A) P)))
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun A hA =>
      abs_of_nonpos (not_le.mp (Finset.mem_filter.mp hA).2).le

private theorem refl_set_injective : Function.Injective (reflSet (μ := μ)) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ => ?_
  refine DFunLike.coe_injective ?_
  refine (refl_simple_dense (μ := μ)).equalizer φ.continuous continuous_const (funext fun s => ?_)
  change φ (reflSimple μ s) = 0
  rw [refl_int_simple φ 0 (fun A _ => congrFun (congrArg Subtype.val hφ) A), refl_int_eq]
  exact Finset.sum_eq_zero fun x _ => zero_mul x

private theorem refl_set_surjective : Function.Surjective (reflSet (μ := μ)) := by
  intro l
  obtain ⟨c, hc⟩ := refl_ba_bound l
  refine ⟨(reflInt l).extendOfNorm (reflSimple μ), Subtype.ext (funext fun A => ?_)⟩
  change (reflInt l).extendOfNorm (reflSimple μ) (reflInd μ A) = l.1 A
  by_cases hA : MeasurableSet A
  · have h1 := refl_simple_const (μ := μ) 1 hA
    rw [one_smul] at h1
    rw [← h1, LinearMap.extendOfNorm_eq refl_simple_dense ⟨c, refl_int_le l hc⟩, refl_int_const,
      mul_one]
  · rw [reflInd, dite_eq_right hA, map_zero, l.2.1 A hA]

private theorem refl_ba_norm (φ : StrongDual ℝ (Lp ℝ ∞ μ)) (l : ReflBa μ) (h : reflSet φ = l) :
    IsLUB {r | ∃ P : Finset (Set α), ReflPartition P ∧ r = ∑ A ∈ P, |l.1 A|} ‖φ‖ := by
  subst h
  constructor
  · rintro _ ⟨P, hP, rfl⟩
    let e : Set α → ℝ := fun A => SignType.sign (φ (reflInd μ A))
    have h1 : ∑ A ∈ P, |φ (reflInd μ A)| = φ (∑ A ∈ P, e A • reflInd μ A) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [map_smul]
      exact (sign_mul_self _).symm
    have h2 : ∀ Q ⊆ P, (∑ A ∈ Q, e A • reflInd μ A : Lp ℝ ∞ μ) =ᵐ[μ]
        fun a => ∑ A ∈ Q, e A * A.indicator (fun _ => (1 : ℝ)) a := by
      classical
      intro Q
      induction Q using Finset.induction_on with
      | empty => exact fun _ => Lp.coeFn_zero ℝ ∞ μ
      | insert B Q hB ih =>
        intro hQ
        rw [Finset.sum_insert hB]
        filter_upwards [Lp.coeFn_add (e B • reflInd μ B) (∑ A ∈ Q, e A • reflInd μ A),
          Lp.coeFn_smul (e B) (reflInd μ B),
          reflInd_coe (μ := μ) (hP.1 B (hQ (Finset.mem_insert_self B Q))),
          ih ((Finset.subset_insert B Q).trans hQ)] with a k1 k2 k3 k4
        rw [k1, Pi.add_apply, k2, Pi.smul_apply, k3, k4, Finset.sum_insert hB, smul_eq_mul]
    change ∑ A ∈ P, |φ (reflInd μ A)| ≤ ‖φ‖
    rw [h1]
    refine (le_abs_self _).trans ((φ.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (refl_Linf_norm_le _ zero_le_one ?_)))
    filter_upwards [h2 P subset_rfl] with a ha
    obtain ⟨B, hB, haB⟩ : a ∈ ⋃₀ (P : Set (Set α)) := hP.2.2 ▸ mem_univ a
    rw [ha, Finset.sum_eq_single_of_mem B hB fun A hA hAB => ?_, indicator_of_mem haB, mul_one]
    · exact refl_abs_sign_le _
    · rw [indicator_of_notMem, mul_zero]
      exact fun h3 => Set.disjoint_left.mp (hP.2.1 hA hB hAB) h3 haB
  · intro c hc
    have hc' : ∀ P : Finset (Set α), ReflPartition P → ∑ A ∈ P, |(reflSet φ).1 A| ≤ c :=
      fun P hP => hc ⟨P, hP, rfl⟩
    have h0 : 0 ≤ c := by
      refine le_trans (Finset.sum_nonneg fun A _ => abs_nonneg _)
        (hc' {univ} ⟨fun A hA => ?_, ?_, ?_⟩)
      · rw [Finset.mem_singleton.mp hA]
        exact MeasurableSet.univ
      · rw [Finset.coe_singleton]
        exact pairwiseDisjoint_singleton _ _
      · rw [Finset.coe_singleton, sUnion_singleton]
    refine φ.opNorm_le_bound h0 fun f => ?_
    refine (refl_simple_dense (μ := μ)).induction_on (p := fun f => ‖φ f‖ ≤ c * ‖f‖) f
      (isClosed_le φ.continuous.norm (continuous_const.mul continuous_norm)) fun s => ?_
    rw [refl_int_simple φ (reflSet φ) fun A _ => rfl]
    exact refl_int_le _ hc' s

private theorem refl_phi_ind (h : Lp ℝ 1 μ) {A : Set α} (hA : MeasurableSet A) :
    reflPhi μ ∞ 1 h (reflInd μ A) = ∫ a in A, h a ∂μ := by
  rw [reflPhi_apply, ← integral_indicator hA]
  refine integral_congr_ae ((reflInd_coe hA).mono fun a ha => ?_)
  refine (congrArg (fun s : ℝ => s * h a) ha).trans ?_
  by_cases hs : a ∈ A
  · rw [indicator_of_mem hs, indicator_of_mem hs, one_mul]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_mul]

/-- **Theorem (the dual of `L^∞`).** Let `μ` be a measure. The map `λ ↦ (f ↦ ∫ f dλ)` is an
isometric isomorphism of `ba(μ)` onto `L^∞(μ)*`, where the norm of `λ` is its total variation. If
`μ` is `σ`-finite, the functional is `φ_h` for an `h ∈ L¹(μ)` exactly when `λ` is countably
additive.

In Lean: the map is the linear equivalence `Φ`. The formula `Φ λ (1_A) = λ(A)` gives `∫ f dλ` for
the simple functions, and `Φ λ` is continuous, so this is the integral of the book. The total
variation is the least upper bound of the sums `∑ |λ(A_i)|` over the finite partitions. The book
gives no proof. -/
@[book "thm:refl-ba"]
theorem refl_ba (μ : Measure α) :
    ∃ Φ : ReflBa μ ≃ₗ[ℝ] StrongDual ℝ (Lp ℝ ∞ μ),
      (∀ l A, MeasurableSet A → Φ l (reflInd μ A) = l.1 A) ∧
      (∀ l, IsLUB {r | ∃ P : Finset (Set α), ReflPartition P ∧ r = ∑ A ∈ P, |l.1 A|} ‖Φ l‖) ∧
      (SigmaFinite μ → ∀ l, (∃ h : Lp ℝ 1 μ, Φ l = reflPhi μ ∞ 1 h) ↔
        ∀ A : ℕ → Set α, (∀ i, MeasurableSet (A i)) → Pairwise (Function.onFun Disjoint A) →
          HasSum (fun i => l.1 (A i)) (l.1 (⋃ i, A i))) := by
  let Ψ : StrongDual ℝ (Lp ℝ ∞ μ) ≃ₗ[ℝ] ReflBa μ :=
    LinearEquiv.ofBijective reflSet ⟨refl_set_injective, refl_set_surjective⟩
  have h1 : ∀ l, reflSet (Ψ.symm l) = l := fun l => Ψ.apply_symm_apply l
  have h2 : ∀ l A, Ψ.symm l (reflInd μ A) = l.1 A := fun l A =>
    congrFun (congrArg Subtype.val (h1 l)) A
  refine ⟨Ψ.symm, fun l A _ => h2 l A, fun l => refl_ba_norm _ l (h1 l), fun _ l => ⟨?_, ?_⟩⟩
  · rintro ⟨h, hh⟩ A hA hd
    have h3 : ∀ B, MeasurableSet B → l.1 B = ∫ a in B, h a ∂μ := fun B hB => by
      rw [← h2, hh, refl_phi_ind h hB]
    have hi : Integrable h μ := L1.integrable_coeFn h
    have h4 := hasSum_integral_iUnion hA hd (μ := μ) (f := h) hi.integrableOn
    rw [← h3 _ (MeasurableSet.iUnion hA)] at h4
    exact h4.congr_fun fun i => h3 (A i) (hA i)
  · intro hl
    let ν : SignedMeasure α :=
      { measureOf' := l.1
        empty' := refl_ba_empty l
        not_measurable' := fun A hA => l.2.1 A hA
        m_iUnion' := fun A hA hd => hl A hA hd }
    have hν : ∀ A, ν A = l.1 A := fun A => rfl
    have hac : ν ≪ᵥ μ.toENNRealVectorMeasure := VectorMeasure.AbsolutelyContinuous.mk
      fun A hA h0 => by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at h0
        exact l.2.2.2.1 A hA h0
    have h3 := (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq ν μ).mp hac
    have hi : Integrable (ν.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv ν μ
    have hm : MemLp (ν.rnDeriv μ) 1 μ := memLp_one_iff_integrable.mpr hi
    refine ⟨hm.toLp _, refl_set_injective (Subtype.ext (funext fun A => ?_))⟩
    change Ψ.symm l (reflInd μ A) = reflPhi μ ∞ 1 (hm.toLp _) (reflInd μ A)
    by_cases hA : MeasurableSet A
    · rw [h2, refl_phi_ind _ hA, integral_congr_ae (ae_restrict_of_ae hm.coeFn_toLp),
        ← withDensityᵥ_apply hi hA, h3, hν]
    · rw [reflInd, dite_eq_right hA, map_zero, map_zero]

end Ba

/-! ### Spaces that are not reflexive -/

section NotReflexive

/-- The unit vectors of `c₀`. -/
private noncomputable def reflE (k : ℕ) : bspC0 :=
  ⟨lp.single ∞ k (1 : ℝ), mem_bspC0.mpr <| tendsto_const_nhds.congr' <|
    (eventually_gt_atTop k).mono fun m hm => by simp [hm.ne']⟩

private theorem refl_E_sum (s : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    (∑ k ∈ s, c k • reflE k : bspC0).1 i = if i ∈ s then c i else 0 := by
  let ev : bspC0 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (∑ k ∈ s, c k • reflE k) = _
  rw [map_sum, ← Finset.sum_ite_eq s i c]
  refine Finset.sum_congr rfl fun k _ => ?_
  change c k * (lp.single ∞ k (1 : ℝ) : lp (fun _ : ℕ => ℝ) ∞) i = _
  rw [lp.single_apply]
  rcases eq_or_ne i k with rfl | h
  · rw [Pi.single_eq_same, ite_eq_left rfl, mul_one]
  · rw [Pi.single_eq_of_ne h, ite_eq_right h, mul_zero]

private theorem refl_E_tendsto (x : bspC0) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, x.1 k • reflE k) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mem_bspC0.mp x.2) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_eq_norm]
  change ‖((∑ k ∈ Finset.range n, x.1 k • reflE k) - x : bspC0).1‖ ≤ ε / 2
  refine lp.norm_le_of_forall_le (half_pos hε).le fun i => ?_
  change ‖(∑ k ∈ Finset.range n, x.1 k • reflE k : bspC0).1 i - x.1 i‖ ≤ ε / 2
  rw [refl_E_sum]
  split_ifs with h
  · rw [sub_self, norm_zero]
    exact (half_pos hε).le
  · have h1 := hN i (hn.trans (not_lt.mp fun h2 => h (Finset.mem_range.mpr h2)))
    rw [dist_zero_right] at h1
    rw [zero_sub, norm_neg]
    exact h1.le

private theorem refl_c0_seq (φ : StrongDual ℝ bspC0) :
    ∃ b : lp (fun _ : ℕ => ℝ) 1, ‖b‖ ≤ ‖φ‖ ∧ ∀ k, b k = φ (reflE k) := by
  have h1 : ∀ s : Finset ℕ, ∑ k ∈ s, |φ (reflE k)| ≤ ‖φ‖ := fun s => by
    let c : ℕ → ℝ := fun k => SignType.sign (φ (reflE k))
    have h2 : ∑ k ∈ s, |φ (reflE k)| = φ (∑ k ∈ s, c k • reflE k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      exact (sign_mul_self _).symm
    rw [h2]
    refine (le_abs_self _).trans ((φ.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_))
    change ‖(∑ k ∈ s, c k • reflE k : bspC0).1‖ ≤ 1
    refine lp.norm_le_of_forall_le zero_le_one fun i => ?_
    rw [refl_E_sum]
    split_ifs
    · exact refl_abs_sign_le _
    · rw [norm_zero]
      exact zero_le_one
  have h2 : ∀ s : Finset ℕ,
      ∑ k ∈ s, ‖φ (reflE k)‖ ^ (1 : ℝ≥0∞).toReal ≤ ‖φ‖ ^ (1 : ℝ≥0∞).toReal := fun s => by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h1 s
  exact ⟨⟨fun k => φ (reflE k), memℓp_gen' h2⟩,
    lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg _) h2, fun k => rfl⟩

/-- The dual of `c₀` is `ℓ¹`, through the sums `∑ a_k x_k`. -/
theorem refl_c0_dual : ∃ Θ : lp (fun _ : ℕ => ℝ) 1 ≃ₗᵢ[ℝ] StrongDual ℝ bspC0,
    ∀ (a : lp (fun _ : ℕ => ℝ) 1) (x : bspC0), HasSum (fun k => a k * x.1 k) (Θ a x) := by
  obtain ⟨Φ, hΦ⟩ := bop_dual_ell1
  let Φ' : lp (fun _ : ℕ => ℝ) ∞ →L[ℝ] lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ :=
    Φ.toContinuousLinearEquiv.toContinuousLinearMap
  let F : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] StrongDual ℝ bspC0 :=
    { toFun := fun a => (Φ'.flip a).comp bspC0.subtypeL
      map_add' := fun a b => ContinuousLinearMap.ext fun x => map_add (Φ x.1) a b
      map_smul' := fun c a => ContinuousLinearMap.ext fun x => map_smul (Φ x.1) c a }
  have hF : ∀ (a : lp (fun _ : ℕ => ℝ) 1) (x : bspC0), HasSum (fun k => a k * x.1 k) (F a x) :=
    fun a x => (hΦ x.1 a).congr_fun fun k => mul_comm _ _
  have hE : ∀ (a : lp (fun _ : ℕ => ℝ) 1) k, F a (reflE k) = a k := fun a k => by
    refine (hF a (reflE k)).unique ?_
    have h1 : a k * (reflE k).1 k = a k := by
      change a k * (lp.single ∞ k (1 : ℝ) : lp (fun _ : ℕ => ℝ) ∞) k = a k
      rw [lp.single_apply_self, mul_one]
    have h2 := hasSum_single (f := fun i => a i * (reflE k).1 i) k fun i hi => by
      change a i * (lp.single ∞ k (1 : ℝ) : lp (fun _ : ℕ => ℝ) ∞) i = 0
      rw [lp.single_apply_ne ∞ k _ hi, mul_zero]
    rwa [h1] at h2
  have hn : ∀ a, ‖F a‖ = ‖a‖ := fun a => by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x => ?_) ?_
    · have h1 := (Φ x.1).le_opNorm a
      rw [Φ.norm_map, mul_comm] at h1
      exact h1
    · obtain ⟨b, h1, h2⟩ := refl_c0_seq (F a)
      have h3 : b = a := lp.ext (funext fun k => (h2 k).trans (hE a k))
      rwa [h3] at h1
  let I : lp (fun _ : ℕ => ℝ) 1 →ₗᵢ[ℝ] StrongDual ℝ bspC0 := ⟨F, hn⟩
  have hs : Function.Surjective I := fun φ => by
    obtain ⟨b, -, hb⟩ := refl_c0_seq φ
    refine ⟨b, ContinuousLinearMap.ext fun x => ?_⟩
    refine tendsto_nhds_unique (hF b x).tendsto_sum_nat ?_
    refine ((φ.continuous.tendsto x).comp (refl_E_tendsto x)).congr fun N => ?_
    rw [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hb, smul_eq_mul, mul_comm]
  exact ⟨LinearIsometryEquiv.ofSurjective I hs, hF⟩

/-- **Proposition (the bidual of `c₀`).** The map that sends `b ∈ ℓ^∞` to the functional
`φ_a ↦ ∑ a_k b_k` is an isometric isomorphism of `ℓ^∞` onto `c₀**`. It sends each `x ∈ c₀` to
`J x`. So `J(c₀)` is the subspace `c₀` of `ℓ^∞`, and `c₀` is not reflexive.

In Lean: `Θ` is the isometric isomorphism `a ↦ φ_a` of `ℓ¹` onto `c₀*`. -/
@[book "prop:refl-c0-bidual"]
theorem refl_c0_bidual : ∃ Θ : lp (fun _ : ℕ => ℝ) 1 ≃ₗᵢ[ℝ] StrongDual ℝ bspC0,
    (∀ (a : lp (fun _ : ℕ => ℝ) 1) (x : bspC0), HasSum (fun k => a k * x.1 k) (Θ a x)) ∧
    ∃ Ψ : lp (fun _ : ℕ => ℝ) ∞ ≃ₗᵢ[ℝ] HahnBidual ℝ bspC0,
      (∀ (b : lp (fun _ : ℕ => ℝ) ∞) (a : lp (fun _ : ℕ => ℝ) 1),
        HasSum (fun k => a k * b k) (Ψ b (Θ a))) ∧
      (∀ x : bspC0, Ψ x.1 = hahnJ ℝ bspC0 x) ∧
      range (hahnJ ℝ bspC0) = Ψ '' (bspC0 : Set (lp (fun _ : ℕ => ℝ) ∞)) ∧
      ¬ ReflReflexive ℝ bspC0 := by
  obtain ⟨Θ, hΘ⟩ := refl_c0_dual
  obtain ⟨Φ, hΦ⟩ := bop_dual_ell1
  let G : lp (fun _ : ℕ => ℝ) ∞ →ₗ[ℝ] HahnBidual ℝ bspC0 :=
    { toFun := fun b => (Φ b).comp (Θ.symm : StrongDual ℝ bspC0 →L[ℝ] lp (fun _ : ℕ => ℝ) 1)
      map_add' := fun b c => by rw [map_add, ContinuousLinearMap.add_comp]
      map_smul' := fun c b => by
        rw [map_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply] }
  let I : lp (fun _ : ℕ => ℝ) ∞ →ₗᵢ[ℝ] HahnBidual ℝ bspC0 := ⟨G, fun b =>
    ((Φ b).opNorm_comp_linearIsometryEquiv Θ.symm).trans (Φ.norm_map b)⟩
  have hs : Function.Surjective I := fun ξ => by
    refine ⟨Φ.symm (ξ.comp (Θ : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] StrongDual ℝ bspC0)),
      ContinuousLinearMap.ext fun φ => ?_⟩
    change Φ (Φ.symm _) (Θ.symm φ) = ξ φ
    rw [Φ.apply_symm_apply]
    exact congrArg ξ (Θ.apply_symm_apply φ)
  let Ψ := LinearIsometryEquiv.ofSurjective I hs
  have h1 : ∀ (b : lp (fun _ : ℕ => ℝ) ∞) (a : lp (fun _ : ℕ => ℝ) 1),
      HasSum (fun k => a k * b k) (Ψ b (Θ a)) := fun b a => by
    have h2 : Ψ b (Θ a) = Φ b a := congrArg (Φ b) (Θ.symm_apply_apply a)
    rw [h2]
    exact (hΦ b a).congr_fun fun k => mul_comm _ _
  have h2 : ∀ x : bspC0, Ψ x.1 = hahnJ ℝ bspC0 x := fun x => ContinuousLinearMap.ext fun φ => by
    obtain ⟨a, rfl⟩ := Θ.surjective φ
    exact (h1 x.1 a).unique (hΘ a x)
  refine ⟨Θ, hΘ, Ψ, h1, h2, ?_, fun hr => ?_⟩
  · ext ξ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, h2 x⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, (h2 ⟨b, hb⟩).symm⟩
  · obtain ⟨x, hx⟩ := hr (Ψ 1)
    rw [← h2 x] at hx
    have h3 : x.1 = 1 := Ψ.injective hx
    have h4 : Tendsto (fun n => x.1 n) atTop (𝓝 0) := mem_bspC0.mp x.2
    rw [h3] at h4
    have h5 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h4
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h5)

/-- The dual of `C[0, 1]` is not separable. -/
private theorem refl_C_dual_nonseparable :
    ¬ TopologicalSpace.SeparableSpace (StrongDual ℝ C(Icc (0 : ℝ) 1, ℝ)) := by
  intro h
  let e : Icc (0 : ℝ) 1 → StrongDual ℝ C(Icc (0 : ℝ) 1, ℝ) := fun t => ContinuousMap.evalCLM ℝ t
  have h1 : Countable (Icc (0 : ℝ) 1) := by
    refine bsp_countable_of_separated e fun s t hst => ?_
    have h2 : 0 < |(t : ℝ) - s| := abs_pos.mpr (sub_ne_zero.mpr fun h3 => hst (Subtype.ext h3.symm))
    let u : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x => max 0 (1 - |(x : ℝ) - s| / |(t : ℝ) - s|), by fun_prop⟩
    have hu : ‖u‖ ≤ 1 := (ContinuousMap.norm_le u zero_le_one).mpr fun x => by
      change ‖max 0 (1 - |(x : ℝ) - s| / |(t : ℝ) - s|)‖ ≤ 1
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      refine max_le zero_le_one ?_
      have h3 : 0 ≤ |(x : ℝ) - s| / |(t : ℝ) - s| := by positivity
      linarith
    have hs : u s = 1 := by
      change max 0 (1 - |(s : ℝ) - s| / |(t : ℝ) - s|) = 1
      rw [sub_self, abs_zero, zero_div, sub_zero]
      exact max_eq_right zero_le_one
    have ht : u t = 0 := by
      change max 0 (1 - |(t : ℝ) - s| / |(t : ℝ) - s|) = 0
      rw [div_self h2.ne', sub_self, max_self]
    rw [dist_eq_norm]
    have h3 := (e s - e t).le_of_opNorm_le le_rfl u
    have h4 : (e s - e t) u = 1 := by
      change u s - u t = 1
      rw [hs, ht, sub_zero]
    rw [h4, norm_one] at h3
    exact h3.trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have h2 := (Set.countable_coe_iff.mp h1).measure_zero (volume : Measure ℝ)
  rw [Real.volume_Icc] at h2
  norm_num at h2

/-- **Theorem (four spaces that are not reflexive).** The spaces `c₀`, `ℓ¹`, `L¹[0, 1]` and
`C[0, 1]`, with their usual norms, are not reflexive.

In Lean: for `ℓ¹` the proof uses that `ℓ¹` is the dual of `c₀`. -/
@[book "thm:refl-not-reflexive"]
theorem refl_not_reflexive : ¬ ReflReflexive ℝ bspC0 ∧
    ¬ ReflReflexive ℝ (lp (fun _ : ℕ => ℝ) 1) ∧ ¬ ReflReflexive ℝ (Lp ℝ 1 unitVol) ∧
    ¬ ReflReflexive ℝ C(Icc (0 : ℝ) 1, ℝ) := by
  obtain ⟨Θ, -, -, -, -, -, h0⟩ := refl_c0_bidual
  refine ⟨h0, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : CompleteSpace bspC0 := bspC0_isClosed.completeSpace_coe
    exact h0 (refl_dual_reflexive.mpr (refl_of_equiv Θ.toContinuousLinearEquiv h))
  · have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have h1 : TopologicalSpace.SeparableSpace (Lp ℝ 1 unitVol) := inferInstance
    have h2 := refl_separable h
    obtain ⟨-, -, e, -⟩ := refl_l1_dual (μ := unitVol)
    exact bsp_ellinfty_nonseparable.2
      (e.symm.surjective.denseRange.separableSpace e.symm.continuous)
  · have h1 : TopologicalSpace.SeparableSpace C(Icc (0 : ℝ) 1, ℝ) :=
      bsp_basis_separable bsp_faber_schauder.1
    exact refl_C_dual_nonseparable (refl_separable h)

end NotReflexive

end Math3.N7
