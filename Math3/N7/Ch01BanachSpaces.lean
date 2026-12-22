/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Math3.Core

/-!
# N7 Chapter 1: Banach spaces

The statements of Chapter 1 of N7 Functional Analysis. The spaces `ℓ^p` of the book are the types
`lp (fun _ : ℕ => ℝ) p`, and the spaces `L^p(μ)` are the types `Lp ℝ p μ`.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology MeasureTheory Set
open scoped ENNReal

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]

/-! ### Complete spaces of sequences -/

/-- The space `c₀` of the real sequences with limit `0`, as a subspace of `ℓ^∞`. -/
def bspC0 : Submodule ℝ (lp (fun _ : ℕ => ℝ) ∞) where
  carrier := {x | Tendsto (fun n => x n) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    have hx' : Tendsto (fun n => x n) atTop (𝓝 0) := hx
    have hy' : Tendsto (fun n => y n) atTop (𝓝 0) := hy
    have h := hx'.add hy'
    rw [add_zero] at h
    exact h
  smul_mem' := fun c x hx => by
    have hx' : Tendsto (fun n => x n) atTop (𝓝 0) := hx
    have h := hx'.const_mul c
    rw [mul_zero] at h
    exact h

/-- The space `c` of the real sequences with a limit, as a subspace of `ℓ^∞`. -/
def bspC : Submodule ℝ (lp (fun _ : ℕ => ℝ) ∞) where
  carrier := {x | ∃ l : ℝ, Tendsto (fun n => x n) atTop (𝓝 l)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l + m, by simpa using hl.add hm⟩
  smul_mem' := by
    rintro c x ⟨l, hl⟩
    exact ⟨c * l, by simpa using hl.const_mul c⟩

theorem mem_bspC0 {x : lp (fun _ : ℕ => ℝ) ∞} :
    x ∈ bspC0 ↔ Tendsto (fun n => x n) atTop (𝓝 0) := Iff.rfl

theorem mem_bspC {x : lp (fun _ : ℕ => ℝ) ∞} :
    x ∈ bspC ↔ ∃ l : ℝ, Tendsto (fun n => x n) atTop (𝓝 l) := Iff.rfl

theorem bsp_abs_sub_le (x y : lp (fun _ : ℕ => ℝ) ∞) (n : ℕ) : |x n - y n| ≤ ‖x - y‖ := by
  simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n

theorem bspC0_isClosed : IsClosed (bspC0 : Set (lp (fun _ : ℕ => ℝ) ∞)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mem_bspC0.mp hy) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := bsp_abs_sub_le x y n
  rw [dist_eq_norm] at hxy
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem bspC_isClosed : IsClosed (bspC : Set (lp (fun _ : ℕ => ℝ) ∞)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨y, ⟨l, hl⟩, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 3) hε3
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hl.cauchySeq (ε / 3) hε3
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := bsp_abs_sub_le x y n
  have h3 := bsp_abs_sub_le x y N
  rw [dist_eq_norm] at hxy
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  rw [abs_le] at h2 h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Theorem (the spaces `ℓ^p` are complete).** For `1 ≤ p ≤ ∞`, `ℓ^p` is a Banach space. The
subspaces `c₀` and `c` are closed in `ℓ^∞`, so they are Banach spaces too. -/
@[book "thm:bsp-ellp-complete"]
theorem bsp_ellp_complete :
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], CompleteSpace (lp (fun _ : ℕ => ℝ) p)) ∧
    (IsClosed (bspC0 : Set (lp (fun _ : ℕ => ℝ) ∞)) ∧ CompleteSpace bspC0) ∧
    IsClosed (bspC : Set (lp (fun _ : ℕ => ℝ) ∞)) ∧ CompleteSpace bspC :=
  ⟨fun _ _ => inferInstance, ⟨bspC0_isClosed, bspC0_isClosed.completeSpace_coe⟩,
    bspC_isClosed, bspC_isClosed.completeSpace_coe⟩

/-- **Theorem (the completion of a normed space).** Let `X` be a normed space. There are a Banach
space `X̂` and a linear map `ι : X → X̂` with `‖ι x‖ = ‖x‖` for all `x` and with `ι(X)` dense in
`X̂`. If `(Y, j)` is a second such pair, there is exactly one linear bijection `φ : X̂ → Y` with
`‖φ z‖ = ‖z‖` and `φ ∘ ι = j`.

In Lean: a linear bijection that keeps the norm is a `LinearIsometryEquiv`. -/
@[book "thm:bsp-completion"]
theorem bsp_completion (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (∃ (Z : Type v) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
      (ι : X →ₗ[𝕜] Z), (∀ x, ‖ι x‖ = ‖x‖) ∧ DenseRange ι) ∧
    ∀ (Z Y : Type v) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (ι : X →ₗ[𝕜] Z) (j : X →ₗ[𝕜] Y),
      (∀ x, ‖ι x‖ = ‖x‖) → DenseRange ι → (∀ x, ‖j x‖ = ‖x‖) → DenseRange j →
      ∃! φ : Z ≃ₗᵢ[𝕜] Y, ∀ x, φ (ι x) = j x := by
  refine ⟨⟨UniformSpace.Completion X, inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜) (E := X)).toLinearMap,
    fun x => UniformSpace.Completion.norm_coe x, UniformSpace.Completion.denseRange_coe⟩, ?_⟩
  intro Z Y _ _ _ _ _ _ ι j hι dι hj dj
  have h : ∀ x, ‖j (LinearEquiv.refl 𝕜 X x)‖ = ‖ι x‖ := fun x => by simp [hι, hj]
  refine ⟨(LinearEquiv.refl 𝕜 X).extendOfIsometry ι j dι dj h, fun x => ?_, fun ψ hψ => ?_⟩
  · exact (LinearEquiv.refl 𝕜 X).extendOfIsometry_eq ι j dι dj h x
  · refine LinearIsometryEquiv.ext fun z => ?_
    refine congr_fun (dι.equalizer ψ.continuous (LinearIsometryEquiv.continuous _) ?_) z
    funext x
    exact (hψ x).trans ((LinearEquiv.refl 𝕜 X).extendOfIsometry_eq ι j dι dj h x).symm

/-! ### Quotients -/

section Quotient

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Let `M` be a closed subspace of a normed space `X`. The **quotient norm** of the class
`[x] = x + M` is `‖[x]‖ = inf {‖x - m‖ : m ∈ M}`, the distance from `x` to `M`.

In Lean: the map gives the number for a representative `x`, and the quotient space with its map
`π x = [x]` is `X ⧸ M` with `M.mkQ`. The theorem `bsp_quotient_banach` says that this number is the
norm of `X ⧸ M`. -/
@[book "def:bsp-quotient-norm"]
noncomputable def bspQuotientNorm (M : Submodule 𝕜 X) (x : X) : ℝ := ⨅ m : M, ‖x - m‖

/-- The norm of Mathlib on `X ⧸ M` is the quotient norm. -/
theorem bspQuotientNorm_eq (M : Submodule 𝕜 X) (x : X) :
    ‖M.mkQ x‖ = bspQuotientNorm M x := by
  have h := QuotientAddGroup.norm_mk (S := M.toAddSubgroup) x
  rw [Metric.infDist_eq_iInf] at h
  simp only [dist_eq_norm] at h
  exact h

/-- **Theorem (quotients of Banach spaces).** Let `X` be a Banach space and `M` a closed subspace.
Then `X / M` with the quotient norm is a Banach space. -/
@[book "thm:bsp-quotient-banach"]
theorem bsp_quotient_banach [CompleteSpace X] (M : Submodule 𝕜 X) [IsClosed (M : Set X)] :
    (∀ x, ‖M.mkQ x‖ = bspQuotientNorm M x) ∧ (∀ x, bspQuotientNorm M x = 0 ↔ x ∈ M) ∧
      CompleteSpace (X ⧸ M) := by
  refine ⟨bspQuotientNorm_eq M, fun x => ?_, inferInstance⟩
  rw [← bspQuotientNorm_eq, norm_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- A closed subspace `M` of a Banach space `X` is **complemented** if there is a closed subspace
`N` with `M ∩ N = {0}` and `M + N = X`. -/
@[book "def:bsp-complemented"]
def BspComplemented (M : Submodule 𝕜 X) : Prop :=
  IsClosed (M : Set X) ∧ ∃ N : Submodule 𝕜 X, IsClosed (N : Set X) ∧ M ⊓ N = ⊥ ∧ M ⊔ N = ⊤

/-- In a Banach space the definition of the book agrees with that of Mathlib: `M` is complemented
if and only if there is a bounded projection onto `M`. -/
theorem bspComplemented_iff [CompleteSpace X] (M : Submodule 𝕜 X) :
    BspComplemented M ↔ M.ClosedComplemented := by
  rw [Submodule.closedComplemented_iff_isClosed_exists_isClosed_isCompl]
  refine and_congr Iff.rfl (exists_congr fun N => and_congr Iff.rfl ?_)
  exact ⟨fun h => ⟨disjoint_iff.mpr h.1, codisjoint_iff.mpr h.2⟩,
    fun h => ⟨h.inf_eq_bot, h.sup_eq_top⟩⟩

/-- **Proposition (finite codimension).** Let `M` be a closed subspace of a Banach space `X` with
`X / M` of finite dimension. Then `M` is complemented. -/
@[book "prop:bsp-finite-codim"]
theorem bsp_finite_codim (M : Submodule 𝕜 X) (hM : IsClosed (M : Set X))
    [FiniteDimensional 𝕜 (X ⧸ M)] : BspComplemented M := by
  obtain ⟨N, hN⟩ := M.exists_isCompl
  have : FiniteDimensional 𝕜 N := (Submodule.quotientEquivOfIsCompl M N hN).finiteDimensional
  exact ⟨hM, N, N.isClosed_of_finiteDimensional, hN.inf_eq_bot, hN.sup_eq_top⟩

end Quotient

/-! ### Convexity -/

section Convexity

variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A normed space `X` is a **strictly convex space** if `‖x‖ = ‖y‖ = 1` and `x ≠ y` give
`‖(x + y)/2‖ < 1`. -/
@[book "def:bsp-uniformly-convex"]
def BspStrictlyConvex : Prop :=
  ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ‖(1 / 2 : ℝ) • (x + y)‖ < 1

/-- A normed space `X` is **uniformly convex** if for each `ε ∈ (0, 2]` there is a `δ > 0` such
that `‖x‖ ≤ 1`, `‖y‖ ≤ 1` and `‖x - y‖ ≥ ε` give `‖(x + y)/2‖ ≤ 1 - δ`. -/
@[book "def:bsp-uniformly-convex"]
def BspUniformlyConvex : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 2 → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖(1 / 2 : ℝ) • (x + y)‖ ≤ 1 - δ

variable {X}

private theorem bsp_norm_half (x : X) : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

variable (X)

/-- The definition of the book agrees with the class `StrictConvexSpace` of Mathlib. -/
theorem bspStrictlyConvex_iff : BspStrictlyConvex X ↔ StrictConvexSpace ℝ X := by
  constructor
  · intro h
    refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hxy h2 => ?_
    have h1 := h x y hx hy hxy
    rw [bsp_norm_half, h2] at h1
    norm_num at h1
  · intro h x y hx hy hxy
    have h1 := norm_add_lt_of_not_sameRay (x := x) (y := y) fun h2 => hxy <|
      (sameRay_iff_of_norm_eq (hx.trans hy.symm)).mp h2
    rw [bsp_norm_half]
    linarith

/-- The definition of the book agrees with the class `UniformConvexSpace` of Mathlib. -/
theorem bspUniformlyConvex_iff : BspUniformlyConvex X ↔ UniformConvexSpace X := by
  constructor
  · refine fun h => ⟨fun ε hε => ?_⟩
    by_cases h2 : ε ≤ 2
    · obtain ⟨δ, hδ, h3⟩ := h ε hε h2
      refine ⟨2 * δ, by positivity, fun x hx y hy hxy => ?_⟩
      have h4 := h3 x y hx.le hy.le hxy
      rw [bsp_norm_half] at h4
      linarith
    · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
      have h3 := norm_sub_le x y
      rw [hx, hy] at h3
      exact absurd (hxy.trans h3) (by linarith)
  · intro h ε hε _
    obtain ⟨δ, hδ, h3⟩ := exists_forall_closed_ball_dist_add_le_two_sub X hε
    refine ⟨δ / 2, by positivity, fun x y hx hy hxy => ?_⟩
    have h4 := h3 hx hy hxy
    rw [bsp_norm_half]
    linarith

variable {X}

private theorem bsp_not_strictly {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
    (h : 2 ≤ ‖x + y‖) : ¬ BspStrictlyConvex X := fun h1 => by
  have h2 := h1 x y hx hy hxy
  rw [bsp_norm_half] at h2
  linarith

end Convexity

/-- The Lebesgue measure of the interval `[0, 1]`. -/
noncomputable abbrev unitVol : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)

private theorem bsp_flat_ell_one : ¬ BspStrictlyConvex (lp (fun _ : ℕ => ℝ) 1) := by
  refine bsp_not_strictly (x := lp.single 1 0 1) (y := lp.single 1 1 1) ?_ ?_ ?_ ?_
  · rw [lp.norm_single one_pos, norm_one]
  · rw [lp.norm_single one_pos, norm_one]
  · intro h
    have h1 := congr_arg (fun z : lp (fun _ : ℕ => ℝ) 1 => z 0) h
    simp at h1
  · have h := lp.sum_rpow_le_norm_rpow (p := 1) (by simp)
      (lp.single 1 0 1 + lp.single 1 1 1 : lp (fun _ : ℕ => ℝ) 1) {0, 1}
    rw [Finset.sum_pair (by norm_num)] at h
    simp only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_add, Pi.add_apply] at h
    simp at h
    linarith

private theorem bsp_flat_infty_aux : ∃ x y : lp (fun _ : ℕ => ℝ) ∞, x ∈ bspC0 ∧ y ∈ bspC0 ∧
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x ≠ y ∧ 2 ≤ ‖x + y‖ := by
  have key : ∀ (n : ℕ) (a : ℝ), lp.single ∞ n a ∈ bspC0 := fun n a =>
    mem_bspC0.mpr <| tendsto_const_nhds.congr' <| (eventually_gt_atTop n).mono fun m hm => by
      simp [hm.ne']
  refine ⟨lp.single ∞ 0 1, lp.single ∞ 0 1 + lp.single ∞ 1 1, key _ _,
    bspC0.add_mem (key _ _) (key _ _), ?_, ?_, ?_, ?_⟩
  · rw [lp.norm_single ENNReal.zero_lt_top, norm_one]
  · refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun n => ?_) ?_
    · rcases n with _ | _ | n <;> simp
    · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (lp.single ∞ 0 1 + lp.single ∞ 1 1 : lp (fun _ : ℕ => ℝ) ∞) 0
      simp only [lp.coeFn_add, Pi.add_apply] at h
      simpa using h
  · intro h
    have h1 := congr_arg (fun z : lp (fun _ : ℕ => ℝ) ∞ => z 1) h
    simp at h1
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (lp.single ∞ 0 1 +
      (lp.single ∞ 0 1 + lp.single ∞ 1 1) : lp (fun _ : ℕ => ℝ) ∞) 0
    refine le_trans (le_of_eq ?_) h
    simp
    norm_num

private theorem bsp_flat_cont : ¬ BspStrictlyConvex C(Icc (0 : ℝ) 1, ℝ) := by
  let e : C(Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let o : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  let z : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have he : ‖e‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_) ?_
    · exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans t.2.1, t.2.2⟩
    · simpa [e, o] using e.norm_coe_le_norm o
  refine bsp_not_strictly (x := 1) (y := e) norm_one he ?_ ?_
  · intro h
    have h1 := congr_arg (fun f : C(Icc (0 : ℝ) 1, ℝ) => f z) h
    simp [e, z] at h1
  · have h := (1 + e).norm_coe_le_norm o
    refine le_trans (le_of_eq ?_) h
    simp [e, o]
    norm_num

private theorem bsp_flat_L1 : ¬ BspStrictlyConvex (Lp ℝ 1 unitVol) := by
  have hA : MeasurableSet (Icc (0 : ℝ) (1 / 2)) := measurableSet_Icc
  have hB : MeasurableSet (Ioc (1 / 2 : ℝ) 1) := measurableSet_Ioc
  have mA : unitVol (Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply hA, inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)),
      Real.volume_Icc, sub_zero]
  have mB : unitVol (Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    have sB : Ioc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    rw [Measure.restrict_apply hB, inter_eq_left.mpr sB, Real.volume_Ioc]
    norm_num
  have fA : unitVol (Icc (0 : ℝ) (1 / 2)) ≠ ∞ := mA ▸ ENNReal.ofReal_ne_top
  have fB : unitVol (Ioc (1 / 2 : ℝ) 1) ≠ ∞ := mB ▸ ENNReal.ofReal_ne_top
  have hd : Disjoint (Icc (0 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun t h1 h2 => absurd h1.2 (not_le.mpr h2.1)
  have rA : unitVol.real (Icc (0 : ℝ) (1 / 2)) = 1 / 2 := by
    rw [measureReal_def, mA, ENNReal.toReal_ofReal (by norm_num)]
  have rB : unitVol.real (Ioc (1 / 2 : ℝ) 1) = 1 / 2 := by
    rw [measureReal_def, mB, ENNReal.toReal_ofReal (by norm_num)]
  have n1 : ∀ c : ℝ, ‖indicatorConstLp 1 hA fA c‖ = |c| / 2 := fun c => by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, rA]
    norm_num
    ring
  have n2 : ∀ c : ℝ, ‖indicatorConstLp 1 hB fB c‖ = |c| / 2 := fun c => by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, rB]
    norm_num
    ring
  refine bsp_not_strictly (x := indicatorConstLp 1 hA fA (2 : ℝ))
    (y := indicatorConstLp 1 hB fB (2 : ℝ)) ?_ ?_ ?_ ?_
  · rw [n1]; norm_num
  · rw [n2]; norm_num
  · intro h
    have h1 : ∀ᵐ t ∂unitVol, False := by
      filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := fA) (c := (2 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (hs := hB) (hμs := fB) (c := (2 : ℝ)),
        ae_restrict_mem measurableSet_Icc] with t h2 h3 h4
      rw [h, h3] at h2
      rcases le_or_gt t (1 / 2) with h5 | h5
      · have m1 : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨h4.1, h5⟩
        have m2 : t ∉ Ioc (1 / 2 : ℝ) 1 := fun h6 => absurd h6.1 (not_lt.mpr h5)
        rw [indicator_of_notMem m2, indicator_of_mem m1] at h2
        norm_num at h2
      · have m1 : t ∉ Icc (0 : ℝ) (1 / 2) := fun h6 => absurd h6.2 (not_le.mpr h5)
        have m2 : t ∈ Ioc (1 / 2 : ℝ) 1 := ⟨h5, h4.2⟩
        rw [indicator_of_mem m2, indicator_of_notMem m1] at h2
        norm_num at h2
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at h1
    rw [h1] at mA
    norm_num at mA
  · rw [← indicatorConstLp_disjoint_union hA hB fA fB hd,
      norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
      measureReal_union hd hB fA fB, rA, rB]
    norm_num

/-- **Proposition (flat unit spheres).** The spaces `ℓ¹`, `ℓ^∞`, `c₀`, `C[0, 1]` and `L¹[0, 1]` are
not strictly convex. -/
@[book "prop:bsp-not-strictly-convex"]
theorem bsp_not_strictly_convex :
    ¬ BspStrictlyConvex (lp (fun _ : ℕ => ℝ) 1) ∧ ¬ BspStrictlyConvex (lp (fun _ : ℕ => ℝ) ∞) ∧
    ¬ BspStrictlyConvex bspC0 ∧ ¬ BspStrictlyConvex C(Icc (0 : ℝ) 1, ℝ) ∧
    ¬ BspStrictlyConvex (Lp ℝ 1 unitVol) := by
  obtain ⟨x, y, hx, hy, h1, h2, h3, h4⟩ := bsp_flat_infty_aux
  refine ⟨bsp_flat_ell_one, bsp_not_strictly h1 h2 h3 h4, ?_, bsp_flat_cont, bsp_flat_L1⟩
  exact bsp_not_strictly (x := (⟨x, hx⟩ : bspC0)) (y := ⟨y, hy⟩) h1 h2
    (fun h => h3 (congr_arg Subtype.val h)) h4

/-! ### Clarkson's theorem and nearest points -/

section Clarkson

variable {p : ℝ}

/-- The midpoint gap of `|s|^p`. It is positive for `s ≠ t`. -/
private noncomputable def bspGap (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  (|q.1| ^ p + |q.2| ^ p) / 2 - |(q.1 + q.2) / 2| ^ p

private theorem bspGap_nonneg (hp : 1 < p) (q : ℝ × ℝ) : 0 ≤ bspGap p q := by
  have h1 : |(q.1 + q.2) / 2| ≤ 1 / 2 * |q.1| + 1 / 2 * |q.2| := by
    rw [abs_div, abs_two]
    linarith [abs_add_le q.1 q.2]
  have h2 := (convexOn_rpow hp.le).2 (mem_Ici.mpr (abs_nonneg q.1)) (mem_Ici.mpr (abs_nonneg q.2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h2
  have h3 := Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith : 0 ≤ p)
  rw [bspGap]
  linarith

private theorem bspGap_pos (hp : 1 < p) {q : ℝ × ℝ} (hq : q.1 ≠ q.2) : 0 < bspGap p q := by
  have hp0 : 0 < p := by linarith
  by_cases h0 : |q.1| = |q.2|
  · have h1 : q.1 = -q.2 := (abs_eq_abs.mp h0).resolve_left hq
    have h2 : q.2 ≠ 0 := fun h => hq (by rw [h1, h, neg_zero])
    have h3 : (q.1 + q.2) / 2 = 0 := by rw [h1]; ring
    rw [bspGap, h3, h0, abs_zero, Real.zero_rpow hp0.ne']
    have := Real.rpow_pos_of_pos (abs_pos.mpr h2) p
    linarith
  · have h1 : |(q.1 + q.2) / 2| ≤ 1 / 2 * |q.1| + 1 / 2 * |q.2| := by
      rw [abs_div, abs_two]
      linarith [abs_add_le q.1 q.2]
    have h2 := (strictConvexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg q.1))
      (mem_Ici.mpr (abs_nonneg q.2)) h0 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h2
    have h3 := Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
    rw [bspGap]
    linarith

private theorem bspGap_continuous (hp : 1 < p) : Continuous (bspGap p) := by
  have h : Continuous fun x : ℝ => |x| ^ p :=
    continuous_abs.rpow_const fun x => Or.inr (by linarith)
  exact (((h.comp continuous_fst).add (h.comp continuous_snd)).div_const 2).sub
    (h.comp ((continuous_fst.add continuous_snd).div_const 2))

/-- The inequality for numbers behind Clarkson's theorem. -/
private theorem bsp_clarkson_real (hp : 1 < p) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ,
    |s - t| ^ p ≤ η * (|s| ^ p + |t| ^ p) +
      C * ((|s| ^ p + |t| ^ p) / 2 - |(s + t) / 2| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hc : Continuous fun x : ℝ => |x| ^ p :=
    continuous_abs.rpow_const fun x => Or.inr hp0.le
  have one : ∀ {a b : ℝ}, |a| ^ p + |b| ^ p = 1 → |a| ≤ 1 := fun {a b} h => by
    by_contra h1
    have h2 := Real.one_lt_rpow (not_le.mp h1) hp0
    linarith [Real.rpow_nonneg (abs_nonneg b) p]
  let L : Set (ℝ × ℝ) := {q | |q.1| ^ p + |q.2| ^ p = 1} ∩ {q | η ≤ |q.1 - q.2| ^ p}
  have hL : IsCompact L := by
    refine (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_eq ((hc.comp continuous_fst).add (hc.comp continuous_snd))
        continuous_const).inter
        (isClosed_le continuous_const (hc.comp (continuous_fst.sub continuous_snd)))
    · rintro ⟨a, b⟩ ⟨h1, -⟩
      have h2 := abs_le.mp (one h1)
      have h3 := abs_le.mp (one ((add_comm _ _).trans h1))
      exact ⟨⟨h2.1, h3.1⟩, ⟨h2.2, h3.2⟩⟩
  obtain ⟨m, hm, hmL⟩ : ∃ m : ℝ, 0 < m ∧ ∀ q ∈ L, m ≤ bspGap p q := by
    rcases L.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => absurd hq (h ▸ notMem_empty q)⟩
    · obtain ⟨q, hq, hmin⟩ := hL.exists_isMinOn h (bspGap_continuous hp).continuousOn
      refine ⟨_, bspGap_pos hp fun h1 => ?_, fun r hr => hmin hr⟩
      have h2 : η ≤ |q.1 - q.2| ^ p := hq.2
      rw [h1, sub_self, abs_zero, Real.zero_rpow hp0.ne'] at h2
      linarith
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨2 ^ p / m, by positivity, ?_⟩
  have unit : ∀ s t : ℝ, |s| ^ p + |t| ^ p = 1 →
      |s - t| ^ p ≤ η + 2 ^ p / m * bspGap p (s, t) := fun s t h => by
    have h0 : 0 ≤ 2 ^ p / m * bspGap p (s, t) := mul_nonneg (by positivity) (bspGap_nonneg hp _)
    rcases le_or_gt η (|s - t| ^ p) with h1 | h1
    · have h2 : |s - t| ^ p ≤ 2 ^ p := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        have h3 := one h
        have h4 := one ((add_comm _ _).trans h)
        linarith [abs_sub s t]
      have h3 := hmL (s, t) ⟨h, h1⟩
      have h4 : 2 ^ p / m * m ≤ 2 ^ p / m * bspGap p (s, t) := by gcongr
      rw [div_mul_cancel₀ _ hm.ne'] at h4
      linarith
    · linarith
  intro s t
  have hs := Real.rpow_nonneg (abs_nonneg s) p
  have ht := Real.rpow_nonneg (abs_nonneg t) p
  rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
  · have h1 : |s| ^ p = 0 := by linarith
    have h2 : |t| ^ p = 0 := by linarith
    have h3 := abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg s) hp0.ne').mp h1)
    have h4 := abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg t) hp0.ne').mp h2)
    simp [h3, h4, Real.zero_rpow hp0.ne']
  · set r := |s| ^ p + |t| ^ p with hr
    have hc0 : 0 < r ^ p⁻¹ := Real.rpow_pos_of_pos h0 _
    have hcp : (r ^ p⁻¹) ^ p = r := Real.rpow_inv_rpow h0.le hp0.ne'
    have scale : ∀ x : ℝ, |x| ^ p = r * |x / r ^ p⁻¹| ^ p := fun x => by
      rw [abs_div, abs_of_pos hc0, Real.div_rpow (abs_nonneg x) hc0.le, hcp]
      field_simp
    have h1 : |s / r ^ p⁻¹| ^ p + |t / r ^ p⁻¹| ^ p = 1 := by
      have h2 : r * (|s / r ^ p⁻¹| ^ p + |t / r ^ p⁻¹| ^ p) = r * 1 := by
        rw [mul_add, ← scale, ← scale, mul_one]
      exact mul_left_cancel₀ h0.ne' h2
    have h2 := mul_le_mul_of_nonneg_left (unit _ _ h1) h0.le
    have e1 : s / r ^ p⁻¹ - t / r ^ p⁻¹ = (s - t) / r ^ p⁻¹ := by ring
    have e2 : (s / r ^ p⁻¹ + t / r ^ p⁻¹) / 2 = (s + t) / 2 / r ^ p⁻¹ := by ring
    rw [bspGap, h1, e1, ← scale, e2] at h2
    have h3 := scale ((s + t) / 2)
    refine h2.trans (le_of_eq ?_)
    rw [h3]
    ring

/-- A norm that satisfies the inequality of `bsp_clarkson_real` is uniformly convex. -/
private theorem bsp_uniformly_of_ineq {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hp : 1 < p) (h : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x y : X,
      ‖x - y‖ ^ p ≤ η * (‖x‖ ^ p + ‖y‖ ^ p) +
        C * ((‖x‖ ^ p + ‖y‖ ^ p) / 2 - ‖(1 / 2 : ℝ) • (x + y)‖ ^ p)) :
    BspUniformlyConvex X := by
  have hp0 : 0 < p := by linarith
  intro ε hε _
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  obtain ⟨C, hC, h1⟩ := h (ε ^ p / 4) (by positivity)
  let b := max 0 (1 - ε ^ p / (2 * C))
  have hb0 : 0 ≤ b := le_max_left _ _
  have hb1 : b < 1 := max_lt one_pos (sub_lt_self _ (by positivity))
  refine ⟨1 - b ^ p⁻¹, sub_pos.mpr (Real.rpow_lt_one hb0 hb1 (by positivity)), ?_⟩
  intro x y hx hy hxy
  have hx1 := Real.rpow_le_one (norm_nonneg x) hx hp0.le
  have hy1 := Real.rpow_le_one (norm_nonneg y) hy hp0.le
  have h2 := h1 x y
  have h3 := Real.rpow_le_rpow hε.le hxy hp0.le
  set A := ‖x‖ ^ p + ‖y‖ ^ p with hA
  set H := ‖(1 / 2 : ℝ) • (x + y)‖ ^ p with hH
  have h4 : ε ^ p / 4 * A ≤ ε ^ p / 4 * 2 := by gcongr; linarith
  have h5 : C * (A / 2 - H) ≤ C * (1 - H) := by gcongr; linarith
  have h6 : H ≤ b := by
    refine le_trans ?_ (le_max_right _ _)
    have h7 : ε ^ p / (2 * C) ≤ 1 - H := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h7 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h6 (inv_nonneg.mpr hp0.le)
  rw [Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'] at h7
  linarith

private theorem bsp_Lp_norm_rpow {α : Type w} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    (h0 : q ≠ 0) (h1 : q ≠ ∞) (f : Lp ℝ q μ) :
    ‖f‖ ^ q.toReal = ∫ a, |f a| ^ q.toReal ∂μ := by
  have h2 : 0 ≤ ∫ a, ‖f a‖ ^ q.toReal ∂μ := integral_nonneg fun a => by positivity
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm h0 h1,
    ENNReal.toReal_ofReal (by positivity),
    Real.rpow_inv_rpow h2 (ENNReal.toReal_ne_zero.mpr ⟨h0, h1⟩)]
  rfl

/-- **Proposition (Clarkson).** For `1 < p < ∞` and each measure `μ`, the space `L^p(μ)` is
uniformly convex. In particular `ℓ^p` is uniformly convex. -/
@[book "prop:bsp-clarkson"]
theorem bsp_clarkson (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq1 : 1 < q) (hq : q ≠ ∞) :
    (∀ {α : Type w} [MeasurableSpace α] (μ : Measure α), BspUniformlyConvex (Lp ℝ q μ)) ∧
    BspUniformlyConvex (lp (fun _ : ℕ => ℝ) q) := by
  have h0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hp : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq).mpr hq1
  refine ⟨fun {α} _ μ => bsp_uniformly_of_ineq hp fun η hη => ?_,
    bsp_uniformly_of_ineq hp fun η hη => ?_⟩
  · obtain ⟨C, hC, h1⟩ := bsp_clarkson_real hp hη
    refine ⟨C, hC, fun f g => ?_⟩
    have int : ∀ k : Lp ℝ q μ, Integrable (fun a => |k a| ^ q.toReal) μ := fun k =>
      (Lp.memLp k).integrable_norm_rpow h0 hq
    have i1 : Integrable (fun a => |f a| ^ q.toReal + |g a| ^ q.toReal) μ := (int f).add (int g)
    have i2 : Integrable (fun a => (|f a| ^ q.toReal + |g a| ^ q.toReal) / 2) μ := i1.div_const 2
    have i3 : Integrable (fun a => (|f a| ^ q.toReal + |g a| ^ q.toReal) / 2 -
      |((1 / 2 : ℝ) • (f + g) : Lp ℝ q μ) a| ^ q.toReal) μ := i2.sub (int _)
    simp only [bsp_Lp_norm_rpow h0 hq]
    calc ∫ a, |(f - g : Lp ℝ q μ) a| ^ q.toReal ∂μ
        ≤ ∫ a, (η * (|f a| ^ q.toReal + |g a| ^ q.toReal) +
          C * ((|f a| ^ q.toReal + |g a| ^ q.toReal) / 2 -
            |((1 / 2 : ℝ) • (f + g) : Lp ℝ q μ) a| ^ q.toReal)) ∂μ := by
          refine integral_mono_ae (int _) ((i1.const_mul η).add (i3.const_mul C)) ?_
          filter_upwards [Lp.coeFn_sub f g, Lp.coeFn_add f g, Lp.coeFn_smul (1 / 2 : ℝ) (f + g)]
            with a h2 h3 h4
          have h5 : (1 / 2 : ℝ) * (f a + g a) = (f a + g a) / 2 := by ring
          rw [h2, h4, Pi.smul_apply, h3, Pi.sub_apply, Pi.add_apply, smul_eq_mul, h5]
          exact h1 (f a) (g a)
      _ = _ := by
          rw [integral_add (i1.const_mul η) (i3.const_mul C), integral_const_mul,
            integral_const_mul, integral_sub i2 (int _), integral_div, integral_add (int f) (int g)]
  · obtain ⟨C, hC, h1⟩ := bsp_clarkson_real hp hη
    refine ⟨C, hC, fun f g => ?_⟩
    have hs := fun k : lp (fun _ : ℕ => ℝ) q => lp.hasSum_norm (zero_lt_one.trans hp) k
    refine hasSum_le (fun n => ?_) (hs (f - g)) ((((hs f).add (hs g)).mul_left η).add
      (((((hs f).add (hs g)).div_const 2).sub (hs _)).mul_left C))
    have h5 : (1 / 2 : ℝ) * (f n + g n) = (f n + g n) / 2 := by ring
    simp only [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, h5, Real.norm_eq_abs]
    exact h1 (f n) (g n)

end Clarkson

section Nearest

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Two points of a convex set that are almost nearest to `x` are close to each other. -/
private theorem bsp_almost_nearest (hX : BspUniformlyConvex X) {C : Set X} (hC : Convex ℝ C)
    {x : X} {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ z ∈ C, d ≤ ‖x - z‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ a ∈ C, ∀ b ∈ C, ‖x - a‖ ≤ d + τ → ‖x - b‖ ≤ d + τ → ‖a - b‖ < ε := by
  rcases hd0.eq_or_lt with h0 | h0
  · refine ⟨ε / 3, by positivity, fun a _ b _ h1 h2 => ?_⟩
    have h3 := norm_sub_le (x - b) (x - a)
    rw [sub_sub_sub_cancel_left] at h3
    linarith
  · have hm : 0 < min 2 (ε / (d + 1)) := lt_min two_pos (by positivity)
    obtain ⟨δ, hδ, h1⟩ := hX _ hm (min_le_left _ _)
    refine ⟨min 1 (d * δ / 2), lt_min one_pos (by positivity), fun a ha b hb h2 h3 => ?_⟩
    set τ := min 1 (d * δ / 2) with hτ
    have hτ1 : τ ≤ 1 := min_le_left _ _
    have hτ2 : τ ≤ d * δ / 2 := min_le_right _ _
    have hτ0 : 0 < τ := lt_min one_pos (by positivity)
    have hr : 0 < d + τ := by positivity
    by_contra h4
    have nrm : ∀ z : X, ‖(d + τ)⁻¹ • z‖ = ‖z‖ / (d + τ) := fun z => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
      ring
    have h5 := h1 ((d + τ)⁻¹ • (x - b)) ((d + τ)⁻¹ • (x - a))
      (by rw [nrm]; exact (div_le_one hr).mpr h3) (by rw [nrm]; exact (div_le_one hr).mpr h2) ?_
    · rw [← smul_add, smul_comm, nrm, div_le_iff₀ hr] at h5
      have h6 := hd _ (hC ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num))
      have h7 : x - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) =
          (1 / 2 : ℝ) • (x - b + (x - a)) := by module
      rw [h7] at h6
      nlinarith [mul_pos hτ0 hδ, mul_pos h0 hδ]
    · rw [← smul_sub, nrm, sub_sub_sub_cancel_left]
      refine (min_le_right _ _).trans ?_
      have h6 := not_lt.mp h4
      gcongr

/-- **Theorem (nearest points).** Let `X` be a uniformly convex Banach space, let `C` be a nonempty
closed convex subset, and let `x ∈ X`. There is exactly one `c ∈ C` with
`‖x - c‖ = inf {‖x - z‖ : z ∈ C}`. -/
@[book "thm:bsp-nearest-point"]
theorem bsp_nearest_point [CompleteSpace X] (hX : BspUniformlyConvex X) {C : Set X}
    (hne : C.Nonempty) (hcl : IsClosed C) (hC : Convex ℝ C) (x : X) :
    ∃! c, c ∈ C ∧ ‖x - c‖ = ⨅ z : C, ‖x - z‖ := by
  have : Nonempty C := hne.to_subtype
  have hbdd : BddBelow (range fun z : C => ‖x - z‖) := ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩
  set d := ⨅ z : C, ‖x - z‖ with hd
  have hd0 : 0 ≤ d := Real.iInf_nonneg fun z => norm_nonneg _
  have hdz : ∀ z ∈ C, d ≤ ‖x - z‖ := fun z hz => ciInf_le hbdd ⟨z, hz⟩
  have near := fun {ε : ℝ} (hε : 0 < ε) => bsp_almost_nearest hX hC hd0 hdz hε
  have ex : ∀ n : ℕ, ∃ z ∈ C, ‖x - z‖ < d + 1 / (n + 1) := fun n => by
    obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (f := fun z : C => ‖x - z‖)
      (lt_add_of_pos_right d (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨z, z.2, hz⟩
  choose s hs hsd using ex
  have hcau : CauchySeq s := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨τ, hτ, h1⟩ := near hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hτ
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine h1 _ (hs n) _ (hs N) ((hsd n).le.trans ?_) ((hsd N).le.trans ?_)
    · have := Nat.one_div_le_one_div (α := ℝ) hn
      linarith
    · linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcau
  have hcC : c ∈ C := hcl.mem_of_tendsto hc (Eventually.of_forall hs)
  refine ⟨c, ⟨hcC, le_antisymm ?_ (hdz c hcC)⟩, ?_⟩
  · have h1 : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (𝓝 (d + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hc).norm h1
      (Eventually.of_forall fun n => (hsd n).le)
  · rintro b ⟨hb, hbd⟩
    by_contra hne
    obtain ⟨τ, hτ, h1⟩ := near (norm_sub_pos_iff.mpr hne)
    have hcd : ‖x - c‖ ≤ d := by
      have h2 : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (𝓝 (d + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h2
      exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hc).norm h2
        (Eventually.of_forall fun n => (hsd n).le)
    exact absurd (h1 b hb c hcC (by linarith) (by linarith)) (lt_irrefl _)

end Nearest

/-! ### Separability and bases -/

/-- A family of points at distance at least `1` from each other in a separable space is
countable. -/
theorem bsp_countable_of_separated {X : Type v} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] {ι : Type w} (f : ι → X)
    (hf : ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (f i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) fun i => ⟨f i, Metric.mem_ball_self (by norm_num)⟩
  exact fun i j hij => Metric.ball_disjoint_ball (by linarith [hf i j hij])

private theorem bsp_ae_norm_le (F : Lp ℝ ∞ unitVol) : ∀ᵐ a ∂unitVol, ‖F a‖ ≤ ‖F‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := unitVol)] with a ha
  have h1 : ‖F a‖ₑ ≤ ‖F‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable F)]
    exact ha
  rw [← toReal_eNorm, ← toReal_eNorm (E := Lp ℝ ∞ unitVol)]
  exact ENNReal.toReal_mono eNorm_ne_top h1

private theorem bsp_infty_nonseparable :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) ∞) := by
  classical
  intro h
  have hm : ∀ s : Set ℕ, Memℓp (fun n => if n ∈ s then (1 : ℝ) else 0) ∞ := fun s =>
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; split_ifs <;> simp⟩
  have h1 : Countable (Set ℕ) := by
    refine bsp_countable_of_separated
      (fun s => (⟨_, hm s⟩ : lp (fun _ : ℕ => ℝ) ∞)) fun s t hst => ?_
    obtain ⟨n, hn⟩ : ∃ n, ¬ (n ∈ s ↔ n ∈ t) := by
      by_contra h2
      push Not at h2
      exact hst (Set.ext h2)
    rw [dist_eq_norm]
    refine le_trans (le_of_eq ?_) (bsp_abs_sub_le _ _ n)
    change (1 : ℝ) = |(if n ∈ s then (1 : ℝ) else 0) - if n ∈ t then (1 : ℝ) else 0|
    by_cases h3 : n ∈ s <;> by_cases h4 : n ∈ t <;> simp_all
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

private theorem bsp_Linfty_nonseparable :
    ¬ TopologicalSpace.SeparableSpace (Lp ℝ ∞ unitVol) := by
  intro h
  have fin : ∀ t : ℝ, unitVol (Icc 0 t) ≠ ∞ := fun t => measure_ne_top _ _
  have h1 : Countable (Ioc (0 : ℝ) 1) := by
    refine bsp_countable_of_separated
      (fun t : Ioc (0 : ℝ) 1 => indicatorConstLp ∞ measurableSet_Icc (fin t) (1 : ℝ)) ?_
    have key : ∀ s t : Ioc (0 : ℝ) 1, (s : ℝ) < t →
        1 ≤ dist (indicatorConstLp ∞ measurableSet_Icc (fin s) (1 : ℝ))
          (indicatorConstLp ∞ measurableSet_Icc (fin t) (1 : ℝ)) := fun s t hst => by
      by_contra h2
      rw [dist_eq_norm, not_le] at h2
      set F := indicatorConstLp ∞ measurableSet_Icc (fin s) (1 : ℝ) -
        indicatorConstLp ∞ measurableSet_Icc (fin t) (1 : ℝ) with hF
      have h3 : ∀ᵐ a ∂unitVol, a ∉ Ioc (s : ℝ) t := by
        filter_upwards [bsp_ae_norm_le F, Lp.coeFn_sub
          (indicatorConstLp ∞ measurableSet_Icc (fin s) (1 : ℝ))
          (indicatorConstLp ∞ measurableSet_Icc (fin t) (1 : ℝ)),
          indicatorConstLp_coeFn (p := ∞) (hs := measurableSet_Icc) (hμs := fin s) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := ∞) (hs := measurableSet_Icc) (hμs := fin t) (c := (1 : ℝ))]
          with a h4 h5 h6 h7 h8
        rw [← hF] at h5
        have h9 : a ∉ Icc (0 : ℝ) s := fun h10 => absurd h10.2 (not_le.mpr h8.1)
        have h10 : a ∈ Icc (0 : ℝ) t := ⟨(s.2.1.trans h8.1).le, h8.2⟩
        rw [h5, Pi.sub_apply, h6, h7, indicator_of_notMem h9, indicator_of_mem h10] at h4
        norm_num at h4
        linarith
      have h4 : unitVol (Ioc (s : ℝ) t) = 0 := by
        have h5 := ae_iff.mp h3
        simp only [not_not] at h5
        exact h5
      have h5 : Ioc (s : ℝ) t ⊆ Icc 0 1 := fun a ha =>
        ⟨(s.2.1.trans ha.1).le, ha.2.trans t.2.2⟩
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr h5, Real.volume_Ioc,
        ENNReal.ofReal_eq_zero] at h4
      linarith
    intro s t hst
    rcases lt_or_gt_of_ne (fun h2 => hst (Subtype.ext h2) : (s : ℝ) ≠ t) with h2 | h2
    · exact key s t h2
    · rw [dist_comm]
      exact key t s h2
  have h2 := (Set.countable_coe_iff.mp h1).measure_zero (volume : Measure ℝ)
  rw [Real.volume_Ioc] at h2
  norm_num at h2

/-- **Proposition (two spaces that are not separable).** The spaces `ℓ^∞` and `L^∞[0, 1]` are not
separable. -/
@[book "prop:bsp-ellinfty-nonseparable"]
theorem bsp_ellinfty_nonseparable :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) ∞) ∧
    ¬ TopologicalSpace.SeparableSpace (Lp ℝ ∞ unitVol) :=
  ⟨bsp_infty_nonseparable, bsp_Linfty_nonseparable⟩

/-- A sequence `(e_n)` in a Banach space `X` is a **Schauder basis** if each `x ∈ X` has exactly one
expansion `x = ∑ a_n e_n` with real `a_n`, where the series converges in norm.

In Lean: the sequence begins with the index `0`. -/
@[book "def:bsp-schauder-basis"]
def BspSchauderBasis {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] (e : ℕ → X) : Prop :=
  ∀ x : X, ∃! a : ℕ → ℝ, Tendsto (fun N => ∑ n ∈ Finset.range N, a n • e n) atTop (𝓝 x)

/-- **Theorem (a basis makes a space separable).** A Banach space with a Schauder basis is
separable. -/
@[book "thm:bsp-basis-separable"]
theorem bsp_basis_separable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] {e : ℕ → X}
    (he : BspSchauderBasis e) : TopologicalSpace.SeparableSpace X := by
  have h1 : TopologicalSpace.IsSeparable (closure (Submodule.span ℝ (range e) : Set X)) :=
    ((countable_range e).isSeparable.span (R := ℝ)).closure
  have h2 : closure (Submodule.span ℝ (range e) : Set X) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha, -⟩ := he x
    refine mem_closure_of_tendsto ha (Eventually.of_forall fun N => ?_)
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self n))
  rw [h2] at h1
  exact TopologicalSpace.isSeparable_univ_iff.mp h1

/-! ### The Faber-Schauder system -/

/-- The hat `h_{j,k}` of level `j` and place `k`: it is `0` outside `[k/2^j, (k+1)/2^j]`, `1` at the
midpoint, and linear on each half. -/
noncomputable def bspHat (j k : ℕ) (x : ℝ) : ℝ := max 0 (1 - |2 ^ (j + 1) * x - (2 * k + 1)|)

theorem bspHat_continuous (j k : ℕ) : Continuous (bspHat j k) := by
  unfold bspHat
  fun_prop

/-- The **Faber-Schauder system** `1, x, h_{0,0}, h_{1,0}, h_{1,1}, h_{2,0}, …` in `C[0, 1]`. The
member with the index `2^j + k + 1`, `k < 2^j`, is the hat `h_{j,k}`. -/
noncomputable def bspFaber : ℕ → C(Icc (0 : ℝ) 1, ℝ)
  | 0 => 1
  | 1 => ⟨Subtype.val, continuous_subtype_val⟩
  | n + 2 => ⟨fun x => bspHat (Nat.log 2 (n + 1)) (n + 1 - 2 ^ Nat.log 2 (n + 1)) x,
      (bspHat_continuous _ _).comp continuous_subtype_val⟩

/-- A function on `[0, 1]`, continued to `ℝ` by constants. -/
private noncomputable def bspExt (f : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one x)

/-- The coefficients of the Faber-Schauder expansion of `f`: they are `f(0)`, `f(1) - f(0)` and
`a_{j,k} = f((2k+1)/2^(j+1)) - (f(k/2^j) + f((k+1)/2^j))/2`.

In Lean: `f` is continued to `ℝ` by `projIcc`, and all points in the formula are in `[0, 1]`. -/
noncomputable def bspFaberCoeff (f : C(Icc (0 : ℝ) 1, ℝ)) : ℕ → ℝ
  | 0 => f ⟨0, by simp⟩
  | 1 => f ⟨1, by simp⟩ - f ⟨0, by simp⟩
  | n + 2 =>
    let j := Nat.log 2 (n + 1)
    let k := n + 1 - 2 ^ j
    let g : ℝ → ℝ := fun x => f (projIcc 0 1 zero_le_one x)
    g ((2 * k + 1) / 2 ^ (j + 1)) - (g (k / 2 ^ j) + g ((k + 1) / 2 ^ j)) / 2

private noncomputable def bspA (g : ℝ → ℝ) (j k : ℕ) : ℝ :=
  g ((2 * k + 1) / 2 ^ (j + 1)) - (g (k / 2 ^ j) + g ((k + 1) / 2 ^ j)) / 2

private theorem bsp_log {j k : ℕ} (hk : k < 2 ^ j) : Nat.log 2 (2 ^ j + k) = j :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)

private theorem bspFaber_hat {j k : ℕ} (hk : k < 2 ^ j) (x : Icc (0 : ℝ) 1) :
    bspFaber (2 ^ j + 1 + k) x = bspHat j k x := by
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ j + k = n + 1 := Nat.exists_eq_add_one.mpr (by positivity)
  have h1 : 2 ^ j + 1 + k = n + 2 := by omega
  rw [h1]
  change bspHat (Nat.log 2 (n + 1)) (n + 1 - 2 ^ Nat.log 2 (n + 1)) x = _
  rw [← hn, bsp_log hk, Nat.add_sub_cancel_left]

private theorem bspFaberCoeff_hat (f : C(Icc (0 : ℝ) 1, ℝ)) {j k : ℕ} (hk : k < 2 ^ j) :
    bspFaberCoeff f (2 ^ j + 1 + k) = bspA (bspExt f) j k := by
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ j + k = n + 1 := Nat.exists_eq_add_one.mpr (by positivity)
  have h1 : 2 ^ j + 1 + k = n + 2 := by omega
  rw [h1]
  change bspA (bspExt f) (Nat.log 2 (n + 1)) (n + 1 - 2 ^ Nat.log 2 (n + 1)) = _
  rw [← hn, bsp_log hk, Nat.add_sub_cancel_left]

/-- A hat is `0` on every other cell of its level. -/
private theorem bspHat_eq_zero {n m k : ℕ} (hmk : k ≠ m) {x : ℝ} (h1 : (m : ℝ) ≤ 2 ^ n * x)
    (h2 : 2 ^ n * x ≤ m + 1) : bspHat n k x = 0 := by
  refine max_eq_left ?_
  have e : (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) := by ring
  rw [sub_nonpos, e]
  rcases lt_or_gt_of_ne hmk with h | h
  · have h3 : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have h3 : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

private theorem bspHat_mem (n k : ℕ) (x : ℝ) : 0 ≤ bspHat n k x ∧ bspHat n k x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (2 ^ (n + 1) * x - (2 * k + 1))])⟩

/-- The partial sums of the expansion. -/
private noncomputable def bspS (f : C(Icc (0 : ℝ) 1, ℝ)) (N : ℕ) (x : Icc (0 : ℝ) 1) : ℝ :=
  ∑ n ∈ Finset.range N, bspFaberCoeff f n * bspFaber n x

private theorem bspS_add (f : C(Icc (0 : ℝ) 1, ℝ)) {n m K : ℕ} (hK : K ≤ 2 ^ n)
    {x : Icc (0 : ℝ) 1} (h1 : (m : ℝ) ≤ 2 ^ n * x) (h2 : 2 ^ n * (x : ℝ) ≤ m + 1) :
    bspS f (2 ^ n + 1 + K) x =
      bspS f (2 ^ n + 1) x + if m < K then bspA (bspExt f) n m * bspHat n m x else 0 := by
  rw [bspS, Finset.sum_range_add, ← bspS]
  congr 1
  split_ifs with hm
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm)]
    · rw [bspFaberCoeff_hat f (hm.trans_le hK), bspFaber_hat (hm.trans_le hK)]
    · intro k hk hkm
      have hk1 := (Finset.mem_range.mp hk).trans_le hK
      rw [bspFaber_hat hk1, bspHat_eq_zero hkm h1 h2, mul_zero]
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 := (Finset.mem_range.mp hk).trans_le hK
    have hkm : k ≠ m := fun h => hm (h ▸ Finset.mem_range.mp hk)
    rw [bspFaber_hat hk1, bspHat_eq_zero hkm h1 h2, mul_zero]

/-- The partial sum up to the level `n` is the broken line through the points of `f` at the
multiples of `1/2^n`. -/
private theorem bspS_level (f : C(Icc (0 : ℝ) 1, ℝ)) (n : ℕ) : ∀ m : ℕ, m < 2 ^ n →
    ∀ x : Icc (0 : ℝ) 1, (m : ℝ) ≤ 2 ^ n * x → 2 ^ n * (x : ℝ) ≤ m + 1 →
    bspS f (2 ^ n + 1) x = bspExt f (m / 2 ^ n) + (2 ^ n * x - m) *
      (bspExt f ((m + 1) / 2 ^ n) - bspExt f (m / 2 ^ n)) := by
  induction n with
  | zero =>
    intro m hm x _ _
    obtain rfl : m = 0 := by simpa using hm
    have e0 : bspExt f 0 = f ⟨0, by simp⟩ := by rw [bspExt, projIcc_left]
    have e1 : bspExt f 1 = f ⟨1, by simp⟩ := by rw [bspExt, projIcc_right]
    rw [bspS, pow_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one, one_mul, sub_zero, e0, e1]
    change f ⟨0, by simp⟩ * 1 + (f ⟨1, by simp⟩ - f ⟨0, by simp⟩) * (x : ℝ) = _
    ring
  | succ n ih =>
    intro m hm x h1 h2
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hN : 2 ^ (n + 1) + 1 = 2 ^ n + 1 + 2 ^ n := by ring
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : k < 2 ^ n := by rw [pow_succ] at hm; omega
      push_cast at h1 h2
      rw [hpow] at h1 h2
      have h3 : (k : ℝ) ≤ 2 ^ n * x := by linarith
      have h4 : 2 ^ n * (x : ℝ) ≤ k + 1 := by linarith
      rw [hN, bspS_add f le_rfl h3 h4, ite_eq_left hk, ih k hk x h3 h4, bspA, bspHat, hpow]
      have h5 : max 0 (1 - |2 * 2 ^ n * (x : ℝ) - (2 * k + 1)|) = 2 * (2 ^ n * x) - 2 * k := by
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      have e1 : ((2 * k : ℕ) : ℝ) / (2 * 2 ^ n) = k / 2 ^ n := by push_cast; field_simp
      have e2 : (((2 * k : ℕ) : ℝ) + 1) / (2 * 2 ^ n) = (2 * k + 1) / (2 * 2 ^ n) := by
        push_cast; rfl
      rw [h5, e1, e2]
      push_cast
      ring
    · have hk : k < 2 ^ n := by rw [pow_succ] at hm; omega
      push_cast at h1 h2
      rw [hpow] at h1 h2
      have h3 : (k : ℝ) ≤ 2 ^ n * x := by linarith
      have h4 : 2 ^ n * (x : ℝ) ≤ k + 1 := by linarith
      rw [hN, bspS_add f le_rfl h3 h4, ite_eq_left hk, ih k hk x h3 h4, bspA, bspHat, hpow]
      have h5 : max 0 (1 - |2 * 2 ^ n * (x : ℝ) - (2 * k + 1)|) = 2 * k + 2 - 2 * (2 ^ n * x) := by
        rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        ring
      have e1 : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 * 2 ^ n) = (k + 1) / 2 ^ n := by
        push_cast; field_simp; ring
      have e2 : ((2 * k + 1 : ℕ) : ℝ) / (2 * 2 ^ n) = (2 * k + 1) / (2 * 2 ^ n) := by push_cast; rfl
      rw [h5, e1, e2]
      push_cast
      ring

private theorem bspFaber_tendsto (f : C(Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, bspFaberCoeff f n • bspFaber n) atTop (𝓝 f) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hu : UniformContinuous (bspExt f) :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp
      (LipschitzWith.projIcc zero_le_one).uniformContinuous
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.mp hu (ε / 3) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨2 ^ n₀ + 1, fun N hN => ?_⟩
  have hN1 : N - 1 ≠ 0 := by have : 0 < 2 ^ n₀ := (by positivity); omega
  set n := Nat.log 2 (N - 1) with hn
  have hn1 : 2 ^ n ≤ N - 1 := Nat.pow_log_le_self 2 hN1
  have hn2 : N - 1 < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have hn3 : n₀ ≤ n := by
    by_contra h
    have h2 : 2 ^ (n + 1) ≤ 2 ^ n₀ := Nat.pow_le_pow_right two_pos (by omega)
    omega
  obtain ⟨K, hK⟩ : ∃ K, N = 2 ^ n + 1 + K := ⟨N - (2 ^ n + 1), by omega⟩
  have hK1 : K ≤ 2 ^ n := by rw [pow_succ] at hn2; omega
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hcell : 1 / (2 : ℝ) ^ n < δ := by
    refine lt_of_le_of_lt ?_ hn₀
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn3)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ 2 * (ε / 3))).mpr
    fun x => ?_) (by linarith)
  have eS : (∑ n ∈ Finset.range N, bspFaberCoeff f n • bspFaber n - f) x = bspS f N x - f x := by
    simp [bspS, ContinuousMap.sum_apply]
  obtain ⟨m, hm, h2, h3⟩ : ∃ m : ℕ, m < 2 ^ n ∧ (m : ℝ) ≤ 2 ^ n * x ∧ 2 ^ n * (x : ℝ) ≤ m + 1 := by
    have hx0 : 0 ≤ 2 ^ n * (x : ℝ) := mul_nonneg hp.le x.2.1
    rcases x.2.2.lt_or_eq with h | h
    · refine ⟨⌊2 ^ n * (x : ℝ)⌋₊, ?_, Nat.floor_le hx0, (Nat.lt_floor_add_one _).le⟩
      rw [Nat.floor_lt hx0]
      push_cast
      nlinarith
    · refine ⟨2 ^ n - 1, Nat.sub_lt (by positivity) one_pos, ?_, ?_⟩ <;>
        rw [Nat.cast_sub Nat.one_le_two_pow, h] <;> push_cast <;> linarith
  have hfx : f x = bspExt f x := by rw [bspExt, projIcc_val]
  have close : ∀ {u v : ℝ}, |u - v| ≤ 1 / 2 ^ n → |bspExt f u - bspExt f v| ≤ ε / 3 :=
    fun h => (h1 (by rw [Real.dist_eq]; exact h.trans_lt hcell)).le
  have ex : (x : ℝ) = 2 ^ n * x / 2 ^ n := by field_simp
  have cl : |bspExt f (m / 2 ^ n) - bspExt f x| ≤ ε / 3 := by
    refine close (abs_le.mpr ⟨?_, ?_⟩) <;> rw [ex] <;> [skip; skip]
    · rw [← sub_div, ← neg_div, div_le_div_iff_of_pos_right hp]; linarith
    · rw [← sub_div, div_le_div_iff_of_pos_right hp]; linarith
  have cr : |bspExt f ((m + 1) / 2 ^ n) - bspExt f x| ≤ ε / 3 := by
    refine close (abs_le.mpr ⟨?_, ?_⟩) <;> rw [ex] <;> [skip; skip]
    · rw [← sub_div, ← neg_div, div_le_div_iff_of_pos_right hp]; linarith
    · rw [← sub_div, div_le_div_iff_of_pos_right hp]; linarith
  have cA : |bspA (bspExt f) n m| ≤ ε / 3 := by
    have e1 : ((2 * m + 1 : ℝ)) / 2 ^ (n + 1) - m / 2 ^ n = 1 / 2 * (1 / 2 ^ n) := by
      rw [pow_succ]; field_simp; ring
    have e2 : ((2 * m + 1 : ℝ)) / 2 ^ (n + 1) - (m + 1) / 2 ^ n = -(1 / 2 * (1 / 2 ^ n)) := by
      rw [pow_succ]; field_simp; ring
    have h0 : (0 : ℝ) < 1 / 2 ^ n := by positivity
    have c1 := abs_le.mp <| close (u := (2 * m + 1) / 2 ^ (n + 1)) (v := m / 2 ^ n)
      (by rw [e1, abs_of_pos (by positivity)]; linarith)
    have c2 := abs_le.mp <| close (u := (2 * m + 1) / 2 ^ (n + 1)) (v := (m + 1) / 2 ^ n)
      (by rw [e2, abs_neg, abs_of_pos (by positivity)]; linarith)
    rw [bspA, abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  rw [eS, Real.norm_eq_abs, hK, bspS_add f hK1 h2 h3, bspS_level f n m hm x h2 h3, hfx]
  set s := 2 ^ n * (x : ℝ) - m with hs
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have t1 : |if m < K then bspA (bspExt f) n m * bspHat n m x else 0| ≤ ε / 3 := by
    split_ifs
    · obtain ⟨b0, b1⟩ := bspHat_mem n m x
      rw [abs_mul, abs_of_nonneg b0]
      nlinarith [abs_nonneg (bspA (bspExt f) n m)]
    · rw [abs_zero]; positivity
  have t2 : |bspExt f (m / 2 ^ n) + s * (bspExt f ((m + 1) / 2 ^ n) - bspExt f (m / 2 ^ n)) -
      bspExt f x| ≤ ε / 3 := by
    rw [abs_le] at cl cr ⊢
    constructor <;> nlinarith [cl.1, cl.2, cr.1, cr.2]
  rw [abs_le] at t1 t2 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

/-- The node of the member `n` of the system: the later members are `0` there. -/
private theorem bspFaber_node (n : ℕ) : ∃ t : Icc (0 : ℝ) 1, bspFaber n t = 1 ∧
    ∀ m, n < m → bspFaber m t = 0 := by
  have hatz : ∀ (j k : ℕ) (x : ℝ) (z : ℤ), 2 ^ (j + 1) * x = z → z ≠ 2 * k + 1 →
      bspHat j k x = 0 := fun j k x z h1 h2 => by
    refine max_eq_left ?_
    have h3 : (1 : ℤ) ≤ |z - (2 * k + 1)| := Int.one_le_abs (sub_ne_zero.mpr h2)
    have h4 : (1 : ℝ) ≤ |(z : ℝ) - (2 * k + 1)| := by exact_mod_cast h3
    rw [h1]
    linarith
  have split : ∀ m, ∃ j k, k < 2 ^ j ∧ m + 2 = 2 ^ j + 1 + k := fun m => by
    have h1 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
    have h2 := Nat.lt_pow_succ_log_self one_lt_two (m + 1)
    rw [pow_succ] at h2
    exact ⟨Nat.log 2 (m + 1), m + 1 - 2 ^ Nat.log 2 (m + 1), by omega, by omega⟩
  rcases n with _ | _ | n
  · refine ⟨⟨0, by simp⟩, rfl, fun m hm => ?_⟩
    rcases m with _ | _ | m
    · omega
    · rfl
    · obtain ⟨j, k, hk, e⟩ := split m
      rw [e, bspFaber_hat hk]
      exact hatz j k _ 0 (by simp) (by omega)
  · refine ⟨⟨1, by simp⟩, rfl, fun m hm => ?_⟩
    rcases m with _ | _ | m
    · omega
    · omega
    · obtain ⟨j, k, hk, e⟩ := split m
      rw [e, bspFaber_hat hk]
      refine hatz j k _ (2 * 2 ^ j) (by push_cast; ring) ?_
      omega
  · obtain ⟨j, k, hk, e⟩ := split n
    have hp : (0 : ℝ) < 2 ^ (j + 1) := by positivity
    have hk1 : (2 * k + 1 : ℝ) ≤ 2 ^ (j + 1) := by
      rw [pow_succ]
      have : (k : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast hk
      linarith
    refine ⟨⟨(2 * k + 1) / 2 ^ (j + 1), by positivity, (div_le_one hp).mpr hk1⟩, ?_, ?_⟩
    · rw [e, bspFaber_hat hk, bspHat, mul_div_cancel₀ _ hp.ne']
      simp
    · intro m hm
      rcases m with _ | _ | m
      · omega
      · omega
      · obtain ⟨j', k', hk', e'⟩ := split m
        rw [e', bspFaber_hat hk']
        have hj : j ≤ j' := by
          by_contra h
          have h2 : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right two_pos (by omega)
          rw [pow_succ] at h2
          omega
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
        refine hatz _ _ _ (2 ^ i * (2 * k + 1)) ?_ fun h => ?_
        · push_cast
          have : (2 : ℝ) ^ (j + i + 1) = 2 ^ i * 2 ^ (j + 1) := by ring
          rw [this]
          field_simp
        · rcases i with _ | i
          · have h3 : m + 2 = 2 ^ j + 1 + k' := e'
            rw [pow_zero, one_mul] at h
            omega
          · rw [pow_succ] at h
            have h3 : (2 : ℤ) ∣ 2 * k' + 1 := ⟨2 ^ i * (2 * k + 1), by rw [← h]; ring⟩
            omega

/-- **Theorem (Faber-Schauder basis).** The Faber-Schauder system is a Schauder basis of `C[0, 1]`.
The coefficients of `f` are `f(0)`, `f(1) - f(0)` and the numbers `a_{j,k}`. -/
@[book "thm:bsp-faber-schauder"]
theorem bsp_faber_schauder : BspSchauderBasis bspFaber ∧ ∀ f : C(Icc (0 : ℝ) 1, ℝ),
    Tendsto (fun N => ∑ n ∈ Finset.range N, bspFaberCoeff f n • bspFaber n) atTop (𝓝 f) := by
  refine ⟨fun f => ⟨bspFaberCoeff f, bspFaber_tendsto f, fun a ha => ?_⟩, bspFaber_tendsto⟩
  have h1 := ha.sub (bspFaber_tendsto f)
  rw [sub_self] at h1
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨t, ht, htm⟩ := bspFaber_node n
    have h2 := ((continuous_eval_const t).tendsto _).comp h1
    have h3 : Tendsto (fun _ : ℕ => a n - bspFaberCoeff f n) atTop
        (𝓝 ((0 : C(Icc (0 : ℝ) 1, ℝ)) t)) := by
      refine h2.congr' ((eventually_gt_atTop n).mono fun N hN => ?_)
      have h4 : (∑ i ∈ Finset.range N, a i • bspFaber i -
          ∑ i ∈ Finset.range N, bspFaberCoeff f i • bspFaber i) t =
          ∑ i ∈ Finset.range N, (a i - bspFaberCoeff f i) * bspFaber i t := by
        simp [ContinuousMap.sum_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Function.comp_apply, h4, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hN), ht,
        mul_one]
      intro i _ hi
      rcases lt_or_gt_of_ne hi with h5 | h5
      · rw [ih i h5, sub_self, zero_mul]
      · rw [htm i h5, mul_zero]
    have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
    rw [ContinuousMap.zero_apply] at h4
    linarith

/-! ### Isomorphisms -/

/-- An **isomorphism of normed spaces** is a linear bijection `T : X → Y` with constants
`0 < a ≤ b` such that `a ‖x‖ ≤ ‖T x‖ ≤ b ‖x‖` for all `x ∈ X`. -/
@[book "def:bsp-isomorphism"]
def BspIsomorphism {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →ₗ[𝕜] Y) : Prop :=
  Function.Bijective T ∧
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x, a * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ b * ‖x‖

/-- If an isomorphism `T` keeps the norm, it is an isometric isomorphism. The spaces are then
isometric. -/
@[book "def:bsp-isomorphism"]
def BspIsometricIsomorphism {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →ₗ[𝕜] Y) : Prop :=
  Function.Bijective T ∧ ∀ x, ‖T x‖ = ‖x‖

/-- The isomorphisms are the linear parts of the continuous linear equivalences of Mathlib. -/
theorem bspIsomorphism_iff {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →ₗ[𝕜] Y) :
    BspIsomorphism T ↔ ∃ e : X ≃L[𝕜] Y, ∀ x, e x = T x := by
  constructor
  · rintro ⟨hT, a, b, ha, -, h⟩
    refine ⟨(LinearEquiv.ofBijective T hT).toContinuousLinearEquivOfBounds b a⁻¹
      (fun x => (h x).2) fun y => ?_, fun x => rfl⟩
    have h1 := (h ((LinearEquiv.ofBijective T hT).symm y)).1
    have h2 : T ((LinearEquiv.ofBijective T hT).symm y) = y :=
      (LinearEquiv.ofBijective T hT).apply_symm_apply y
    rw [h2] at h1
    rw [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
    exact h1
  · rintro ⟨e, he⟩
    have hfun : ⇑T = e := (funext he).symm
    refine ⟨hfun ▸ e.bijective, (‖(e.symm : Y →L[𝕜] X)‖ + 1)⁻¹,
      max (‖(e.symm : Y →L[𝕜] X)‖ + 1)⁻¹ ‖(e : X →L[𝕜] Y)‖, by positivity, le_max_left _ _,
      fun x => ⟨?_, ?_⟩⟩
    · rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ← he]
      have h1 := (e.symm : Y →L[𝕜] X).le_opNorm (e x)
      rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h1
      nlinarith [norm_nonneg (e x)]
    · rw [← he]
      exact ((e : X →L[𝕜] Y).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))

/-- The limit of a convergent sequence. -/
private noncomputable def bspLim (x : bspC) : ℝ := Classical.choose (mem_bspC.mp x.2)

private theorem bspLim_spec (x : bspC) : Tendsto (fun n => x.1 n) atTop (𝓝 (bspLim x)) :=
  Classical.choose_spec (mem_bspC.mp x.2)

private theorem bsp_coord_le (x : lp (fun _ : ℕ => ℝ) ∞) (n : ℕ) : |x n| ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x n

private theorem bspLim_le (x : bspC) : |bspLim x| ≤ ‖x‖ :=
  le_of_tendsto (bspLim_spec x).abs (Eventually.of_forall fun n => bsp_coord_le x.1 n)

/-- The sequence `(L, x_0 - L, x_1 - L, …)` of a sequence `x` with the limit `L`. -/
private noncomputable def bspTfun (x : bspC) : ℕ → ℝ
  | 0 => bspLim x
  | n + 1 => x.1 n - bspLim x

private theorem bspTfun_le (x : bspC) (n : ℕ) : ‖bspTfun x n‖ ≤ 2 * ‖x‖ := by
  have h1 := bspLim_le x
  have h2 : 0 ≤ ‖x‖ := norm_nonneg x
  rcases n with _ | n
  · exact h1.trans (by linarith)
  · have h3 : |x.1 n| ≤ ‖x‖ := bsp_coord_le x.1 n
    exact (abs_sub _ _).trans (by linarith)

private noncomputable def bspT : bspC →ₗ[ℝ] bspC0 where
  toFun x := ⟨⟨bspTfun x, memℓp_infty ⟨2 * ‖x‖, by rintro _ ⟨n, rfl⟩; exact bspTfun_le x n⟩⟩, by
    refine mem_bspC0.mpr ((tendsto_add_atTop_iff_nat 1).mp ?_)
    have h := (bspLim_spec x).sub_const (bspLim x)
    rw [sub_self] at h
    exact h⟩
  map_add' x y := by
    have h : bspLim (x + y) = bspLim x + bspLim y :=
      tendsto_nhds_unique (bspLim_spec (x + y)) ((bspLim_spec x).add (bspLim_spec y))
    refine Subtype.ext (lp.ext (funext fun n => ?_))
    rcases n with _ | n
    · exact h
    · change (x.1 n + y.1 n) - bspLim (x + y) = (x.1 n - bspLim x) + (y.1 n - bspLim y)
      rw [h]; ring
  map_smul' c x := by
    have h : bspLim (c • x) = c * bspLim x :=
      tendsto_nhds_unique (bspLim_spec (c • x)) ((bspLim_spec x).const_mul c)
    refine Subtype.ext (lp.ext (funext fun n => ?_))
    rcases n with _ | n
    · exact h
    · change c * x.1 n - bspLim (c • x) = c * (x.1 n - bspLim x)
      rw [h]; ring

private theorem bspT_zero (x : bspC) : (bspT x).1 0 = bspLim x := rfl

private theorem bspT_succ (x : bspC) (n : ℕ) : (bspT x).1 (n + 1) = x.1 n - bspLim x := rfl

private theorem bspT_bound (x : bspC) : ‖bspT x‖ ≤ 2 * ‖x‖ :=
  lp.norm_le_of_forall_le (by positivity) fun n => bspTfun_le x n

private theorem bspT_below (x : bspC) : ‖x‖ ≤ 2 * ‖bspT x‖ := by
  refine lp.norm_le_of_forall_le (by positivity) fun n => ?_
  have h1 : |(bspT x).1 0| ≤ ‖bspT x‖ := bsp_coord_le (bspT x).1 0
  have h2 : |(bspT x).1 (n + 1)| ≤ ‖bspT x‖ := bsp_coord_le (bspT x).1 (n + 1)
  rw [bspT_zero] at h1
  rw [bspT_succ] at h2
  change |x.1 n| ≤ 2 * ‖bspT x‖
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem bspT_bijective : Function.Bijective bspT := by
  constructor
  · refine (injective_iff_map_eq_zero bspT).mpr fun x hx => ?_
    have h := bspT_below x
    rw [hx, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  · intro y
    have hy := mem_bspC0.mp y.2
    let x : lp (fun _ : ℕ => ℝ) ∞ := ⟨fun n => y.1 (n + 1) + y.1 0, memℓp_infty ⟨2 * ‖y‖, by
      rintro _ ⟨n, rfl⟩
      have h1 : |y.1 0| ≤ ‖y‖ := bsp_coord_le y.1 0
      have h2 : |y.1 (n + 1)| ≤ ‖y‖ := bsp_coord_le y.1 (n + 1)
      exact (abs_add_le _ _).trans (by linarith)⟩⟩
    have hx : Tendsto (fun n => x n) atTop (𝓝 (y.1 0)) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr hy).add_const (y.1 0)
    have hL : bspLim ⟨x, y.1 0, hx⟩ = y.1 0 := tendsto_nhds_unique (bspLim_spec _) hx
    refine ⟨⟨x, y.1 0, hx⟩, Subtype.ext (lp.ext (funext fun n => ?_))⟩
    rcases n with _ | n
    · exact hL
    · rw [bspT_succ, hL]
      exact add_sub_cancel_right _ _

/-- **Proposition (convergent and null sequences).** The space `c` of convergent sequences is
isomorphic to `c₀`, through an isomorphism `T` with `‖T‖ ≤ 2` and `‖T⁻¹‖ ≤ 2`. The two spaces are
not isometric.

In Lean: `‖T⁻¹‖ ≤ 2` is written as `‖x‖ ≤ 2 ‖T x‖` for all `x`. -/
@[book "prop:bsp-c-c0"]
theorem bsp_c_c0 :
    (∃ T : bspC →ₗ[ℝ] bspC0, BspIsomorphism T ∧ (∀ x, ‖T x‖ ≤ 2 * ‖x‖) ∧
      ∀ x, ‖x‖ ≤ 2 * ‖T x‖) ∧
    ¬ ∃ U : bspC →ₗ[ℝ] bspC0, BspIsometricIsomorphism U := by
  constructor
  · refine ⟨bspT, ⟨bspT_bijective, 1 / 2, 2, by norm_num, by norm_num, fun x => ⟨?_, ?_⟩⟩,
      bspT_bound, bspT_below⟩
    · linarith [bspT_below x]
    · exact bspT_bound x
  · rintro ⟨U, hU, hn⟩
    let o : bspC := ⟨1, 1, by simp⟩
    have ho : ‖o‖ = 1 := (norm_one : ‖(1 : lp (fun _ : ℕ => ℝ) ∞)‖ = 1)
    set y := U o with hy
    have hy1 : ‖y‖ = 1 := (hn o).trans ho
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mem_bspC0.mp y.2) (1 / 2) (by norm_num)
    have hN1 : |y.1 N| < 1 / 2 := by simpa [Real.dist_eq] using hN N le_rfl
    have hz : lp.single ∞ N (1 / 2 : ℝ) ∈ bspC0 :=
      mem_bspC0.mpr <| tendsto_const_nhds.congr' <| (eventually_gt_atTop N).mono fun m hm => by
        simp [hm.ne']
    let z : bspC0 := ⟨lp.single ∞ N (1 / 2 : ℝ), hz⟩
    have hzn : ∀ n, z.1 n = if n = N then 1 / 2 else 0 := fun n => by
      simp [z, Pi.single_apply]
    have hyn : ∀ n, |y.1 n| ≤ 1 := fun n => hy1 ▸ bsp_coord_le y.1 n
    have hp : ‖y + z‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
      change |y.1 n + z.1 n| ≤ 1
      rw [hzn]
      split_ifs with h
      · rw [h]
        exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
      · rw [add_zero]; exact hyn n
    have hm : ‖y - z‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
      change |y.1 n - z.1 n| ≤ 1
      rw [hzn]
      split_ifs with h
      · rw [h]
        exact (abs_sub _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
      · rw [sub_zero]; exact hyn n
    obtain ⟨w, hw⟩ := hU.2 z
    rw [← hw, hy, ← map_add, hn] at hp
    rw [← hw, hy, ← map_sub, hn] at hm
    have hw0 : w = 0 := by
      refine Subtype.ext (lp.ext (funext fun n => ?_))
      have h1 : |1 + w.1 n| ≤ 1 := (bsp_coord_le (o + w).1 n).trans hp
      have h2 : |1 - w.1 n| ≤ 1 := (bsp_coord_le (o - w).1 n).trans hm
      rw [abs_le] at h1 h2
      change w.1 n = 0
      linarith [h1.2, h2.2]
    have h3 := hzn N
    rw [← hw, hw0, map_zero, ite_eq_left rfl] at h3
    norm_num at h3

end Math3.N7
