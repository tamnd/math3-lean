/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Math3.N7.Ch01BanachSpaces

/-!
# N7 Chapter 3: Bounded operators and dual spaces

The statements of Chapter 3 of N7 Functional Analysis. The space `B(X, Y)` of the book is the type
`X →L[𝕜] Y` of continuous linear maps with the operator norm. The space `L²[0, 1]` is
`Lp ℝ 2 unitVol`, where `unitVol` is the Lebesgue measure on `[0, 1]`. The sequences of the book
start at the index `1`, and here they start at `0`.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
variable {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-! ### Completeness, duals, and operators that are bounded below -/

/-- **Theorem (when `B(X, Y)` is complete).** Let `X` and `Y` be normed spaces.

1. If `Y` is a Banach space, then `B(X, Y)` is a Banach space.
2. Suppose that `X` has a bounded linear functional `φ ≠ 0`. If `B(X, Y)` is a Banach space, then
   `Y` is a Banach space. -/
@[book "thm:bop-complete"]
theorem bop_complete : (CompleteSpace Y → CompleteSpace (X →L[𝕜] Y)) ∧
    ((∃ φ : X →L[𝕜] 𝕜, φ ≠ 0) → CompleteSpace (X →L[𝕜] Y) → CompleteSpace Y) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  rintro ⟨φ, hφ⟩ _
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    exact hφ (ContinuousLinearMap.ext fun x => not_not.mp (not_exists.mp h x))
  refine Metric.complete_of_cauchySeq_tendsto fun y hy => ?_
  have hT : CauchySeq fun n => ContinuousLinearMap.smulRightL 𝕜 X Y φ (y n) :=
    hy.map (ContinuousLinearMap.smulRightL 𝕜 X Y φ).uniformContinuous
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hT
  refine ⟨(φ x)⁻¹ • S x, ?_⟩
  have h1 := (((ContinuousLinearMap.apply 𝕜 Y x).continuous.tendsto S).comp hS).const_smul (φ x)⁻¹
  refine h1.congr fun n => ?_
  exact inv_smul_smul₀ hx (y n)

/-- The **dual** `X* = B(X, 𝕂)` of a normed space `X` is the space of its bounded linear
functionals. -/
@[book "def:bop-dual"]
abbrev BopDual (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  X →L[𝕜] 𝕜

/-- The **norm of a functional** `f` is the supremum of `|f(x)|` over the `x` with `‖x‖ ≤ 1`. -/
@[book "def:bop-dual"]
noncomputable def bopDualNorm (f : BopDual 𝕜 X) : ℝ :=
  sSup ((fun x => ‖f x‖) '' Metric.closedBall (0 : X) 1)

/-- **Proposition (the dual is complete).** For each normed space `X`, the dual `X*` with the norm
of a functional is a Banach space.

In Lean: the norm of the type `BopDual 𝕜 X` is the operator norm of Mathlib, and the first part
says that it is the norm of a functional of the book. -/
@[book "prop:bop-dual-complete"]
theorem bop_dual_complete :
    (∀ f : BopDual 𝕜 X, ‖f‖ = bopDualNorm f) ∧ CompleteSpace (BopDual 𝕜 X) :=
  ⟨fun f => (f.sSup_unitClosedBall_eq_norm).symm, inferInstance⟩

/-- **Theorem (bounded below gives a closed range).** Let `X` be a Banach space, and let
`T ∈ B(X, Y)` with `‖T x‖ ≥ c ‖x‖` for all `x`, where `c > 0`. Then the range of `T` is closed in
`Y`, and `T` is an invertible operator from `X` onto its range, with `‖T⁻¹‖ ≤ 1 / c`. -/
@[book "thm:bop-closed-range"]
theorem bop_closed_range [CompleteSpace X] (T : X →L[𝕜] Y) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖T x‖) :
    IsClosed (T.range : Set Y) ∧ ∃ e : X ≃L[𝕜] T.range, (∀ x, (e x : Y) = T x) ∧
      ‖(e.symm : T.range →L[𝕜] X)‖ ≤ 1 / c := by
  have h1 : ∀ x, ‖x‖ ≤ 1 / c * ‖T x‖ := fun x => by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h x
  have h2 : AntilipschitzWith ⟨1 / c, by positivity⟩ T :=
    ContinuousLinearMap.antilipschitz_of_bound T h1
  refine ⟨?_, ?_⟩
  · have h3 := h2.isClosed_range T.uniformContinuous
    exact h3
  · let e : X ≃ₗ[𝕜] T.range := LinearEquiv.ofInjective T.toLinearMap h2.injective
    have he : ∀ x, (e x : Y) = T x := fun x => rfl
    have hb : ∀ y : T.range, ‖e.symm y‖ ≤ 1 / c * ‖y‖ := fun y => by
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      exact h1 x
    refine ⟨e.toContinuousLinearEquivOfBounds ‖T‖ (1 / c) (fun x => T.le_opNorm x) hb, he, ?_⟩
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hb

/-- An **isometric isomorphism** `U` of `X` onto `Y` is a linear bijection with `‖U x‖ = ‖x‖` for
all `x`. If one exists, then `X` and `Y` are isometrically isomorphic.

In Lean: this is the notion of `BspIsometricIsomorphism` of Chapter 1. -/
@[book "def:bop-isometric-iso"]
def BopIsometricIso (U : X →ₗ[𝕜] Y) : Prop :=
  Function.Bijective U ∧ ∀ x, ‖U x‖ = ‖x‖

/-! ### The duals of `ℓ¹` and `ℓ^p` -/

section Duality

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private theorem bop_single_one (φ : BopDual ℝ (lp (fun _ : ℕ => ℝ) p)) (k : ℕ) (a : ℝ) :
    φ (lp.single p k a) = a * φ (lp.single p k 1) := by
  have h : lp.single p k a = a • (lp.single p k 1 : lp (fun _ : ℕ => ℝ) p) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

private theorem bop_dual_hasSum (hp : p ≠ ∞) (φ : BopDual ℝ (lp (fun _ : ℕ => ℝ) p))
    (x : lp (fun _ : ℕ => ℝ) p) : HasSum (fun k => φ (lp.single p k 1) * x k) (φ x) := by
  refine (φ.hasSum (lp.hasSum_single hp x)).congr_fun fun k => ?_
  rw [bop_single_one φ k (x k), mul_comm]

/-- The case of equality in Hölder's inequality, for one number. -/
private theorem bop_test {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (h : (Q - 1) * P = Q) (b : ℝ) :
    ∃ x : ℝ, x * b = |b| ^ Q ∧ |x| ^ P = |b| ^ Q := by
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, zero_mul, abs_zero, Real.zero_rpow hQ.ne'],
      by rw [hb, abs_zero, Real.zero_rpow hQ.ne', Real.zero_rpow hP.ne']⟩
  · refine ⟨|b| ^ Q / b, div_mul_cancel₀ _ hb, ?_⟩
    rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg b) Q),
      ← Real.rpow_sub_one (abs_ne_zero.mpr hb), ← Real.rpow_mul (abs_nonneg b), h]

/-- A functional on `ℓ^p` gives a sequence in `ℓ^q`, with a bound for its norm. -/
private theorem bop_dual_seq (hp : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    (φ : BopDual ℝ (lp (fun _ : ℕ => ℝ) p)) :
    ∃ b : lp (fun _ : ℕ => ℝ) q, ‖b‖ ≤ ‖φ‖ ∧ ∀ k, b k = φ (lp.single p k 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  by_cases hq : q = ∞
  · subst hq
    have h1 : ∀ k, ‖φ (lp.single p k 1)‖ ≤ ‖φ‖ := fun k => by
      have h2 := φ.le_opNorm (lp.single p k 1)
      rwa [lp.norm_single hp0, norm_one, mul_one] at h2
    refine ⟨⟨fun k => φ (lp.single p k 1), memℓp_infty ⟨‖φ‖, ?_⟩⟩, ?_, fun k => rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact h1 k
    · exact lp.norm_le_of_forall_le (norm_nonneg _) h1
  · have hP : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
    have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hq
    have h1 : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
      rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add
        (ENNReal.inv_ne_top.mpr hp0.ne') (ENNReal.inv_ne_top.mpr hq0.ne'), hpq,
        ENNReal.toReal_one]
    have h2 : (q.toReal - 1) * p.toReal = q.toReal := by
      field_simp at h1
      linarith
    choose x hx1 hx2 using fun k => bop_test hP hQ h2 (φ (lp.single p k 1))
    have key : ∀ s : Finset ℕ, ∑ k ∈ s, ‖φ (lp.single p k 1)‖ ^ q.toReal ≤ ‖φ‖ ^ q.toReal := by
      intro s
      set S := ∑ k ∈ s, ‖φ (lp.single p k 1)‖ ^ q.toReal with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
      let y : lp (fun _ : ℕ => ℝ) p := ∑ k ∈ s, lp.single p k (x k)
      have h3 : φ y = S := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [bop_single_one]
        exact hx1 k
      have h4 : ‖y‖ ^ p.toReal = S := by
        rw [lp.norm_sum_single hP]
        exact Finset.sum_congr rfl fun k _ => hx2 k
      have h5 : ‖y‖ = S ^ p.toReal⁻¹ := by
        rw [← h4, Real.rpow_rpow_inv (norm_nonneg _) hP.ne']
      have h6 : S ≤ ‖φ‖ * S ^ p.toReal⁻¹ := by
        have h7 := φ.le_opNorm y
        rw [h3, h5] at h7
        exact (le_abs_self S).trans h7
      rcases hS0.eq_or_lt with h7 | h7
      · rw [← h7]
        exact Real.rpow_nonneg (norm_nonneg _) _
      · have h8 : S = S ^ q.toReal⁻¹ * S ^ p.toReal⁻¹ := by
          rw [← Real.rpow_add h7, add_comm, h1, Real.rpow_one]
        have h9 : S ^ q.toReal⁻¹ ≤ ‖φ‖ := by
          refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos h7 p.toReal⁻¹)
          rwa [← h8]
        have h10 := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h9 hQ.le
        rwa [Real.rpow_inv_rpow hS0 hQ.ne'] at h10
    exact ⟨⟨fun k => φ (lp.single p k 1), memℓp_gen' key⟩,
      lp.norm_le_of_forall_sum_le hQ (norm_nonneg _) key, fun k => rfl⟩

/-- **Theorem (the dual of `ℓ^p`).** Let `1 ≤ p < ∞`, and let `q` satisfy `1/p + 1/q = 1`. The map
`b ↦ φ_b` with `φ_b(x) = ∑ b_k x_k` is a linear bijection of `ℓ^q` onto `(ℓ^p)*`, and
`‖φ_b‖ = ‖b‖_q`.

In Lean: the map is a linear isometric equivalence `Φ`, and the sums `∑ b_k x_k` converge to
`Φ b x`. The book takes `p > 1` here. The case `p = 1` with `q = ∞` is `bop_dual_ell1`. -/
@[book "thm:bop-dual-ellp"]
theorem bop_dual_ellp (hp : p ≠ ∞) (hpq : 1 / p + 1 / q = 1) :
    ∃ Φ : lp (fun _ : ℕ => ℝ) q ≃ₗᵢ[ℝ] BopDual ℝ (lp (fun _ : ℕ => ℝ) p),
      ∀ b x, HasSum (fun k => b k * x k) (Φ b x) := by
  rw [one_div, one_div] at hpq
  have : q.HolderConjugate p := ENNReal.holderConjugate_iff.mpr (by rw [add_comm, hpq])
  have hm : ∀ _ : ℕ, ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ (1 : ℝ≥0) := fun _ => by simp
  let L := lp.dualPairing q p (fun _ : ℕ => ContinuousLinearMap.mul ℝ ℝ) hm
  have h1 : ∀ b k, L b (lp.single p k 1) = b k := fun b k => by
    have h2 : L b (lp.single p k 1) = ∑' i, b i * (lp.single p k 1 : lp (fun _ : ℕ => ℝ) p) i :=
      lp.dualPairing_apply _ hm b _
    rw [h2, tsum_eq_single k fun i hi => by rw [lp.single_apply_ne p k _ hi, mul_zero],
      lp.single_apply_self, mul_one]
  have h2 : ∀ b x, HasSum (fun k => b k * x k) (L b x) := fun b x => by
    simpa only [h1] using bop_dual_hasSum hp (L b) x
  have h3 : ∀ b, ‖L b‖ ≤ ‖b‖ := fun b => by
    have h4 := L.le_opNorm b
    have h5 : ‖L‖ ≤ 1 := lp.norm_dualPairing _ hm
    exact h4.trans (mul_le_of_le_one_left (norm_nonneg _) h5)
  have h4 : ∀ b, ‖L b‖ = ‖b‖ := fun b => by
    refine le_antisymm (h3 b) ?_
    obtain ⟨b', hb1, hb2⟩ := bop_dual_seq hp hpq (L b)
    have h5 : b' = b := lp.ext (funext fun k => by rw [hb2, h1])
    rwa [h5] at hb1
  let I : lp (fun _ : ℕ => ℝ) q →ₗᵢ[ℝ] BopDual ℝ (lp (fun _ : ℕ => ℝ) p) := ⟨L.toLinearMap, h4⟩
  have h5 : Function.Surjective I := fun φ => by
    obtain ⟨b, -, hb⟩ := bop_dual_seq hp hpq φ
    refine ⟨b, ContinuousLinearMap.ext fun x => (h2 b x).unique ?_⟩
    simpa only [hb] using bop_dual_hasSum hp φ x
  exact ⟨LinearIsometryEquiv.ofSurjective I h5, h2⟩

/-- **Theorem (the dual of `ℓ¹`).** The map `b ↦ φ_b` with `φ_b(x) = ∑ b_k x_k` is a linear
bijection of `ℓ^∞` onto `(ℓ¹)*`, and `‖φ_b‖ = ‖b‖_∞`. -/
@[book "thm:bop-dual-ell1"]
theorem bop_dual_ell1 :
    ∃ Φ : lp (fun _ : ℕ => ℝ) ∞ ≃ₗᵢ[ℝ] BopDual ℝ (lp (fun _ : ℕ => ℝ) 1),
      ∀ b x, HasSum (fun k => b k * x k) (Φ b x) :=
  bop_dual_ellp ENNReal.one_ne_top (by simp)

end Duality

/-! ### Shifts -/

section Shift

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The sequence `(0, x₀, x₁, …)`. -/
def bopShiftSeq (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

variable {p} in
private theorem bop_tail_mem {x : ℕ → ℝ} (h : Memℓp x p) : Memℓp (fun n => x (n + 1)) p := by
  rcases p.dichotomy with rfl | hp
  · refine memℓp_infty (h.bddAbove.mono ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  · exact memℓp_gen ((summable_nat_add_iff 1).mpr (h.summable (zero_lt_one.trans_le hp)))

variable {p} in
private theorem bop_shift_mem {x : ℕ → ℝ} (h : Memℓp x p) : Memℓp (bopShiftSeq x) p := by
  rcases p.dichotomy with rfl | hp
  · obtain ⟨M, hM⟩ := h.bddAbove
    refine memℓp_infty ⟨max 0 M, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n with _ | n
    · simp [bopShiftSeq]
    · exact (hM ⟨n, rfl⟩).trans (le_max_right _ _)
  · exact memℓp_gen ((summable_nat_add_iff 1).mp (h.summable (zero_lt_one.trans_le hp)))

/-- The **right shift** `S (x₁, x₂, x₃, …) = (0, x₁, x₂, …)` on `ℓ^p`, for `1 ≤ p ≤ ∞`.

In Lean: `S` is a linear isometry, so the type also records that `S` keeps the norm. -/
@[book "def:bop-shift"]
noncomputable def bopRightShift : lp (fun _ : ℕ => ℝ) p →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) p where
  toFun x := ⟨bopShiftSeq x, bop_shift_mem (lp.memℓp x)⟩
  map_add' x y := lp.ext <| funext fun n => by
    rcases n with _ | n
    · exact (add_zero (0 : ℝ)).symm
    · rfl
  map_smul' c x := lp.ext <| funext fun n => by
    rcases n with _ | n
    · exact (mul_zero c).symm
    · rfl
  norm_map' x := by
    change ‖(⟨bopShiftSeq x, bop_shift_mem (lp.memℓp x)⟩ : lp (fun _ : ℕ => ℝ) p)‖ = ‖x‖
    rcases p.dichotomy with rfl | hp
    · refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg x) fun n => ?_)
        (lp.norm_le_of_forall_le (norm_nonneg _) fun n => ?_)
      · rcases n with _ | n
        · simp [bopShiftSeq]
        · exact lp.norm_apply_le_norm ENNReal.top_ne_zero x n
      · exact lp.norm_apply_le_norm ENNReal.top_ne_zero
          (⟨bopShiftSeq x, bop_shift_mem (lp.memℓp x)⟩ : lp (fun _ : ℕ => ℝ) ∞) (n + 1)
    · have hp0 := zero_lt_one.trans_le hp
      rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0,
        ((bop_shift_mem (lp.memℓp x)).summable hp0).tsum_eq_zero_add]
      simp [bopShiftSeq, Real.zero_rpow hp0.ne']

/-- The **left shift** `S* (x₁, x₂, x₃, …) = (x₂, x₃, x₄, …)` on `ℓ^p`, for `1 ≤ p ≤ ∞`. -/
@[book "def:bop-shift"]
noncomputable def bopLeftShift : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + 1), bop_tail_mem (lp.memℓp x)⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl } 1 fun x => by
    change ‖(⟨fun n => x (n + 1), bop_tail_mem (lp.memℓp x)⟩ : lp (fun _ : ℕ => ℝ) p)‖ ≤ 1 * ‖x‖
    rw [one_mul]
    rcases p.dichotomy with rfl | hp
    · exact lp.norm_le_of_forall_le (norm_nonneg x) fun n =>
        lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)
    · have hp0 := zero_lt_one.trans_le hp
      refine lp.norm_le_of_tsum_le hp0 (norm_nonneg x) ?_
      rw [lp.norm_rpow_eq_tsum hp0 x, ((lp.memℓp x).summable hp0).tsum_eq_zero_add]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

/-- The closed subspace of the `x ∈ ℓ²` with first term `0`. -/
def bopFirstZero : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) where
  carrier := {x | x 0 = 0}
  add_mem' := fun {x y} (hx : x 0 = 0) (hy : y 0 = 0) => by
    change x 0 + y 0 = 0
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c x (hx : x 0 = 0) => by
    change c * x 0 = 0
    rw [hx, mul_zero]

theorem bopFirstZero_isClosed : IsClosed (bopFirstZero : Set (lp (fun _ : ℕ => ℝ) 2)) :=
  isClosed_eq ((continuous_apply 0).comp lp.uniformContinuous_coe.continuous) continuous_const

instance : CompleteSpace bopFirstZero := bopFirstZero_isClosed.completeSpace_coe

/-- **Proposition (the shift is not onto).**

1. Let `X` be a normed space of finite dimension. Each linear map `T : X → X` that keeps norms is
   an isometric isomorphism.
2. The right shift `S` on `ℓ²` keeps norms and is not onto. Moreover `S* S = I`, and `S S*` is the
   orthogonal projection onto the closed subspace of the `x` with first term `0`. -/
@[book "prop:bop-shift-isometry"]
theorem bop_shift_isometry :
    (∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
      (T : X →ₗ[𝕜] X), (∀ x, ‖T x‖ = ‖x‖) → BopIsometricIso T) ∧
    (∀ x, ‖bopRightShift 2 x‖ = ‖x‖) ∧ ¬ Function.Surjective (bopRightShift 2) ∧
    (∀ x, bopLeftShift 2 (bopRightShift 2 x) = x) ∧
    IsClosed (bopFirstZero : Set (lp (fun _ : ℕ => ℝ) 2)) ∧
    ∀ x, bopRightShift 2 (bopLeftShift 2 x) = bopFirstZero.starProjection x := by
  refine ⟨fun X _ _ _ T hT => ?_, (bopRightShift 2).norm_map, fun h => ?_, fun x => rfl,
    bopFirstZero_isClosed, fun x => ?_⟩
  · have h1 : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun x hx => by
      rw [← norm_eq_zero, ← hT, hx, norm_zero]
    exact ⟨⟨h1, LinearMap.injective_iff_surjective.mp h1⟩, hT⟩
  · obtain ⟨x, hx⟩ := h (lp.single 2 0 1)
    have h1 := congr_arg (fun z : lp (fun _ : ℕ => ℝ) 2 => z 0) hx
    have h2 : (0 : ℝ) = (lp.single 2 0 1 : lp (fun _ : ℕ => ℝ) 2) 0 := h1
    rw [lp.single_apply_self] at h2
    exact zero_ne_one h2
  · symm
    refine Submodule.eq_starProjection_of_mem_orthogonal rfl fun y hy => ?_
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    rcases n with _ | n
    · have h1 : y 0 = 0 := hy
      rw [h1, inner_zero_left]
    · have h1 : (x - bopRightShift 2 (bopLeftShift 2 x)) (n + 1) = x (n + 1) - x (n + 1) := rfl
      rw [h1, sub_self, inner_zero_right]

end Shift

/-! ### Multiplication operators -/

/-- For `g ∈ L^∞[0, 1]`, the **multiplication operator** `M_g` on `L²[0, 1]` is
`(M_g f)(x) = g(x) f(x)`.

In Lean: `M_g` comes from the product of `L^∞` and `L²` in Mathlib, and `bopMul_apply` gives the
formula for almost every `x`. -/
@[book "def:bop-multiplication"]
noncomputable def bopMul (g : Lp ℝ ∞ unitVol) : Lp ℝ 2 unitVol →L[ℝ] Lp ℝ 2 unitVol :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL unitVol ∞ 2 2 g

theorem bopMul_apply (g : Lp ℝ ∞ unitVol) (f : Lp ℝ 2 unitVol) :
    bopMul g f =ᵐ[unitVol] fun x => g x * f x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder g f

private theorem bop_id_mem : MemLp (fun x : ℝ => x) ∞ unitVol := by
  refine memLp_top_of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

/-- The operator `M` on `L²[0, 1]` is `M_g` with `g(x) = x`. -/
@[book "def:bop-multiplication"]
noncomputable def bopMulVar : Lp ℝ 2 unitVol →L[ℝ] Lp ℝ 2 unitVol :=
  bopMul (bop_id_mem.toLp fun x : ℝ => x)

section Norms

variable {α : Type v} [MeasurableSpace α] {μ : Measure α}

/-- The square of the norm of `L²`, as an integral with values in `[0, ∞]`. -/
theorem bop_eLpNorm_sq {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem bop_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h1 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    (by norm_num : ((2 : ℕ) : ℝ) * (1 / 2) = 1), ENNReal.rpow_one, ENNReal.rpow_one] at h1

theorem bop_Lp_sq (f : Lp ℝ 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [Lp.eNorm_def, bop_eLpNorm_sq (Lp.aestronglyMeasurable f)]

end Norms

/-- **Proposition (the norm of a multiplication operator).** For `g ∈ L^∞[0, 1]`,
`‖M_g‖ = ‖g‖_∞`. -/
@[book "prop:bop-mult-norm"]
theorem bop_mult_norm (g : Lp ℝ ∞ unitVol) : ‖bopMul g‖ = ‖g‖ := by
  refine le_antisymm ?_ ?_
  · have h1 := ((ContinuousLinearMap.mul ℝ ℝ).holderL unitVol ∞ 2 2).le_opNorm g
    have h2 : ‖(ContinuousLinearMap.mul ℝ ℝ).holderL unitVol ∞ 2 2‖ ≤ 1 :=
      ((ContinuousLinearMap.mul ℝ ℝ).norm_holderL_le).trans (by simp)
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  · set C := ‖bopMul g‖ with hC
    have h1 : ∀ᵐ x ∂unitVol, ‖g x‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
        ((Lp.aestronglyMeasurable g).eNorm.pow_const 2) fun s hs hμ => ?_
      let f := indicatorConstLp 2 hs hμ.ne (1 : ℝ)
      have h2 : ‖bopMul g f‖ₑ ≤ ENNReal.ofReal C * ‖f‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((bopMul g).le_opNorm f)
      have h3 : ‖bopMul g f‖ₑ ^ 2 = ∫⁻ x in s, ‖g x‖ₑ ^ 2 ∂unitVol := by
        rw [bop_Lp_sq, ← lintegral_indicator hs]
        refine lintegral_congr_ae ?_
        filter_upwards [bopMul_apply g f,
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ.ne) (c := (1 : ℝ))] with x h4 h5
        rw [h4, h5]
        by_cases h6 : x ∈ s <;> simp [h6]
      have h4 : ‖f‖ₑ ^ 2 = unitVol s := by
        rw [bop_Lp_sq, ← setLIntegral_one, ← lintegral_indicator hs]
        refine lintegral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ.ne) (c := (1 : ℝ))]
          with x h5
        rw [h5]
        by_cases h6 : x ∈ s <;> simp [h6]
      rw [← h3, setLIntegral_const, ← h4, ← mul_pow]
      gcongr
    have h2 : ∀ᵐ x ∂unitVol, ‖g x‖ ≤ C := by
      filter_upwards [h1] with x hx
      have h3 : ‖g x‖ₑ ≤ ENNReal.ofReal C :=
        bop_le_of_sq_le hx
      rw [← ofReal_norm] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h3
    simpa using Lp.norm_le_of_ae_bound (norm_nonneg _) h2

/-! ### Integral operators -/

section Integral

variable {α : Type v} [MeasurableSpace α] {μ : Measure α}
variable {β : Type w} [MeasurableSpace β] {ν : Measure β}

/-- Let `k` be a measurable kernel. Suppose that for each `f ∈ L²` the integral `∫ k(x, y) f(y) dy`
converges absolutely for almost every `x`, and that it gives a bounded operator `T` from `L²` to
`L²`. Then `T` is the **integral operator** with the kernel `k`.

In Lean: the two intervals are measure spaces, and the kernel is measurable up to a set of measure
zero. The structure says that `T` is the integral operator with the kernel `k`. -/
@[book "def:bop-integral-operator"]
structure BopIntegralOperator (μ : Measure α) (ν : Measure β) (k : α → β → ℝ)
    (T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) : Prop where
  /-- The kernel is measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable (Function.uncurry k) (μ.prod ν)
  /-- The integral converges absolutely for almost every `x`. -/
  integrable : ∀ f : Lp ℝ 2 ν, ∀ᵐ x ∂μ, Integrable (fun y => k x y * f y) ν
  /-- The operator is given by the integral. -/
  apply_ae : ∀ f : Lp ℝ 2 ν, ∀ᵐ x ∂μ, T f x = ∫ y, k x y * f y ∂ν

private theorem bop_lt_top_of_sq {a : ℝ≥0∞} (h : a ^ 2 < ∞) : a < ∞ := by
  by_contra h1
  rw [not_lt, top_le_iff] at h1
  simp [h1] at h

/-- A bound for the integrals of `|k| |f|` gives an integral operator with the same bound. -/
private theorem bop_construct [SFinite μ] [SFinite ν] {k : α → β → ℝ}
    (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod ν)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : Lp ℝ 2 ν, ∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂ν) ^ 2 ∂μ ≤
      ENNReal.ofReal C ^ 2 * ‖f‖ₑ ^ 2) :
    ∃ T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, BopIntegralOperator μ ν k T ∧ ‖T‖ ≤ C := by
  have hm : ∀ f : Lp ℝ 2 ν, AEStronglyMeasurable (fun z : α × β => k z.1 z.2 * f z.2)
      (μ.prod ν) := fun f => hk.mul (Lp.aestronglyMeasurable f).comp_snd
  have hL : ∀ f : Lp ℝ 2 ν, AEMeasurable (fun x => ∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂ν) μ := fun f => by
    have h1 := (hm f).eNorm.lintegral_prod_right'
    simp only [eNorm_mul] at h1
    exact h1
  have hi : ∀ f : Lp ℝ 2 ν, ∀ᵐ x ∂μ, Integrable (fun y => k x y * f y) ν := fun f => by
    have h1 : ∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂ν) ^ 2 ∂μ ≠ ∞ := by
      refine ((h f).trans_lt ?_).ne
      rw [← mul_pow]
      exact ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
    filter_upwards [ae_lt_top' ((hL f).pow_const 2) h1, (hm f).prodMk_left] with x h2 h3
    refine ⟨h3, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp only [eNorm_mul]
    exact bop_lt_top_of_sq h2
  have hs : ∀ f : Lp ℝ 2 ν, AEStronglyMeasurable (fun x => ∫ y, k x y * f y ∂ν) μ := fun f =>
    (hm f).integral_prod_right'
  have hn : ∀ f : Lp ℝ 2 ν, eLpNorm (fun x => ∫ y, k x y * f y ∂ν) 2 μ ≤
      ENNReal.ofReal C * ‖f‖ₑ := fun f => by
    refine bop_le_of_sq_le ?_
    rw [bop_eLpNorm_sq (hs f), mul_pow]
    refine (lintegral_mono fun x => ?_).trans (h f)
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp only [eNorm_mul]
  have hM : ∀ f : Lp ℝ 2 ν, MemLp (fun x => ∫ y, k x y * f y ∂ν) 2 μ := fun f =>
    (hn f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)
  let T : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hM f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(hM (f + g)).coeFn_toLp, (hM f).coeFn_toLp, (hM g).coeFn_toLp, hi f, hi g,
          Lp.coeFn_add ((hM f).toLp _) ((hM g).toLp _)] with x h1 h2 h3 h4 h5 h6
        rw [h1, h6, Pi.add_apply, h2, h3, ← integral_add h4 h5]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(hM (c • f)).coeFn_toLp, (hM f).coeFn_toLp,
          Lp.coeFn_smul c ((hM f).toLp _)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
  have hb : ∀ f, ‖T f‖ ≤ C * ‖f‖ := fun f => by
    change ‖(hM f).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top).ne
      (hn f)).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm]
  exact ⟨T.mkContinuous C hb, ⟨hk, hi, fun f => (hM f).coeFn_toLp⟩, T.mkContinuous_norm_le hC hb⟩

/-- The Cauchy-Schwarz inequality for integrals with values in `[0, ∞]`. -/
private theorem bop_cauchy_schwarz {f g : β → ℝ≥0∞} (hf : AEMeasurable f ν)
    (hg : AEMeasurable g ν) :
    (∫⁻ y, f y * g y ∂ν) ^ 2 ≤ (∫⁻ y, f y ^ 2 ∂ν) * ∫⁻ y, g y ^ 2 ∂ν := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate 2 2) hf hg
  have hr : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 := pow_le_pow_left' h1 2
  rw [mul_pow, hr, hr] at h2
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using h2

private theorem bop_kernel_exists [SFinite μ] [SFinite ν] {k : α → β → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) :
    ∃ T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, BopIntegralOperator μ ν k T ∧
      ‖T‖ ≤ (eLpNorm (Function.uncurry k) 2 (μ.prod ν)).toReal := by
  refine bop_construct hk.aestronglyMeasurable ENNReal.toReal_nonneg fun f => ?_
  rw [ENNReal.ofReal_toReal hk.ne, bop_eLpNorm_sq hk.aestronglyMeasurable,
    lintegral_prod _ (hk.aestronglyMeasurable.eNorm.pow_const 2),
    ← lintegral_mul_const' _ _ (ENNReal.pow_lt_top eNorm_lt_top).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [hk.aestronglyMeasurable.prodMk_left] with x hx
  rw [bop_Lp_sq]
  exact bop_cauchy_schwarz hx.eNorm (Lp.aestronglyMeasurable f).eNorm

private theorem bop_toReal_eLpNorm {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← ENNReal.toReal_pow, bop_eLpNorm_sq hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      (hf.aestronglyMeasurable.pow 2)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The integral over the unit interval as an interval integral. -/
theorem bop_integral_unit (f : ℝ → ℝ) : ∫ x, f x ∂unitVol = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

/-- The integral operator on `L²[0, 1]` with a kernel in `L²([0, 1]²)`. -/
noncomputable def bopKernelOp (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (unitVol.prod unitVol)) :
    Lp ℝ 2 unitVol →L[ℝ] Lp ℝ 2 unitVol :=
  Classical.choose (bop_kernel_exists hk)

/-- **Proposition (the bound by the norm of the kernel).** A function `k ∈ L²([0, 1]²)` is the
kernel of an integral operator `T_k` on `L²[0, 1]`, and
`‖T_k‖ ≤ ‖k‖ = (∫₀¹ ∫₀¹ k(x, y)² dy dx)^{1/2}`. -/
@[book "prop:bop-kernel-bound"]
theorem bop_kernel_bound (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (unitVol.prod unitVol)) :
    BopIntegralOperator unitVol unitVol k (bopKernelOp k hk) ∧
    ‖bopKernelOp k hk‖ ≤ (eLpNorm (Function.uncurry k) 2 (unitVol.prod unitVol)).toReal ∧
    (eLpNorm (Function.uncurry k) 2 (unitVol.prod unitVol)).toReal =
      √(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, k x y ^ 2) := by
  refine ⟨(Classical.choose_spec (bop_kernel_exists hk)).1,
    (Classical.choose_spec (bop_kernel_exists hk)).2, ?_⟩
  rw [← Real.sqrt_sq (ENNReal.toReal_nonneg (a := eLpNorm _ _ _)), bop_toReal_eLpNorm hk,
    integral_prod _ hk.integrable_sq, bop_integral_unit]
  simp only [bop_integral_unit, Function.uncurry]

/-! ### The Schur test and the inequality of Hilbert -/

/-- The Schur test with values in `[0, ∞]`. -/
private theorem bop_schur_core [SFinite μ] [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (Function.uncurry K) (μ.prod ν)) {P : α → ℝ≥0∞} {Q : β → ℝ≥0∞}
    {A B : ℝ≥0∞} (hA : A ≠ ∞) (hP : AEMeasurable P μ) (hQ : AEMeasurable Q ν)
    (hP0 : ∀ x, P x ≠ ∞) (hQ0 : ∀ᵐ y ∂ν, Q y ≠ 0 ∧ Q y ≠ ∞)
    (h1 : ∀ᵐ x ∂μ, ∫⁻ y, K x y * Q y ∂ν ≤ A * P x)
    (h2 : ∀ᵐ y ∂ν, ∫⁻ x, K x y * P x ∂μ ≤ B * Q y)
    {F : β → ℝ≥0∞} (hF : AEMeasurable F ν) (hF0 : ∀ y, F y ≠ ∞) :
    ∫⁻ x, (∫⁻ y, K x y * F y ∂ν) ^ 2 ∂μ ≤ A * B * ∫⁻ y, F y ^ 2 ∂ν := by
  have hr : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hKx : ∀ᵐ x ∂μ, AEMeasurable (K x) ν :=
    hK.aestronglyMeasurable.prodMk_left.mono fun x hx => hx.aemeasurable
  let G : α → β → ℝ≥0∞ := fun x y => P x * (K x y * (Q y)⁻¹ * F y ^ 2)
  have hG : AEMeasurable (Function.uncurry G) (μ.prod ν) :=
    hP.comp_fst.mul ((hK.mul hQ.inv.comp_snd).mul (hF.pow_const 2).comp_snd)
  have s1 : ∀ᵐ x ∂μ, (∫⁻ y, K x y * F y ∂ν) ^ 2 ≤ A * ∫⁻ y, G x y ∂ν := by
    filter_upwards [h1, hKx] with x hx hm
    have e1 : ∫⁻ y, K x y * F y ∂ν =
        ∫⁻ y, (K x y * Q y) ^ (1 / 2 : ℝ) * ((K x y * (Q y)⁻¹) ^ (1 / 2 : ℝ) * F y) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hQ0] with y hy
      rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have e2 : K x y * Q y * (K x y * (Q y)⁻¹) = K x y ^ 2 := by
        rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel hy.1 hy.2, mul_one, sq]
      rw [e2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [e1]
    refine (bop_cauchy_schwarz ((hm.mul hQ).pow_const _)
      (((hm.mul hQ.inv).pow_const _).mul hF)).trans ?_
    simp only [hr]
    refine (mul_le_mul' hx le_rfl).trans (le_of_eq ?_)
    rw [mul_assoc, ← lintegral_const_mul' _ _ (hP0 x)]
    refine congrArg (A * ·) (lintegral_congr fun y => ?_)
    change P x * ((K x y * (Q y)⁻¹) ^ (1 / 2 : ℝ) * F y) ^ 2 =
      P x * (K x y * (Q y)⁻¹ * F y ^ 2)
    rw [mul_pow, hr]
  have s2 : ∀ᵐ y ∂ν, ∫⁻ x, G x y ∂μ ≤ B * F y ^ 2 := by
    filter_upwards [h2, hQ0] with y hy hq
    have e1 : ∀ x, G x y = (Q y)⁻¹ * F y ^ 2 * (K x y * P x) := fun x => by
      change P x * (K x y * (Q y)⁻¹ * F y ^ 2) = _
      ring
    simp only [e1]
    rw [lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hq.1) (ENNReal.pow_ne_top (hF0 y)))]
    refine (mul_le_mul' le_rfl hy).trans (le_of_eq ?_)
    rw [show (Q y)⁻¹ * F y ^ 2 * (B * Q y) = B * F y ^ 2 * (Q y * (Q y)⁻¹) by ring,
      ENNReal.mul_inv_cancel hq.1 hq.2, mul_one]
  calc ∫⁻ x, (∫⁻ y, K x y * F y ∂ν) ^ 2 ∂μ ≤ ∫⁻ x, A * ∫⁻ y, G x y ∂ν ∂μ := lintegral_mono_ae s1
    _ = A * ∫⁻ y, ∫⁻ x, G x y ∂μ ∂ν := by
      rw [lintegral_const_mul' _ _ hA, lintegral_lintegral_swap hG]
    _ ≤ A * ∫⁻ y, B * F y ^ 2 ∂ν := by
      exact mul_le_mul' le_rfl (lintegral_mono_ae s2)
    _ = A * B * ∫⁻ y, F y ^ 2 ∂ν := by
      rw [lintegral_const_mul'' _ (hF.pow_const 2), mul_assoc]

/-- **Proposition (the Schur test).** Let `A` and `B` be `σ`-finite measure spaces, and let `k ≥ 0`
be measurable on `A × B`. Suppose that there are measurable functions `p` on `A` and `q` on `B`,
positive almost everywhere, and numbers `a, b > 0`, with `∫ k(x, y) q(y) dν(y) ≤ a p(x)` for almost
every `x`, and `∫ k(x, y) p(x) dμ(x) ≤ b q(y)` for almost every `y`. Then
`(T f)(x) = ∫ k(x, y) f(y) dν(y)` defines a bounded operator `T` from `L²(ν)` to `L²(μ)` with
`‖T‖ ≤ √(a b)`.

In Lean: the integrals of the two conditions have values in `[0, ∞]`. -/
@[book "prop:bop-schur"]
theorem bop_schur [SigmaFinite μ] [SigmaFinite ν] {k : α → β → ℝ}
    (hk : Measurable (Function.uncurry k)) (hk0 : ∀ x y, 0 ≤ k x y) {p : α → ℝ} {q : β → ℝ}
    (hp : Measurable p) (hq : Measurable q) (_hp0 : ∀ᵐ x ∂μ, 0 < p x) (hq0 : ∀ᵐ y ∂ν, 0 < q y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (k x y * q y) ∂ν ≤ ENNReal.ofReal (a * p x))
    (h2 : ∀ᵐ y ∂ν, ∫⁻ x, ENNReal.ofReal (k x y * p x) ∂μ ≤ ENNReal.ofReal (b * q y)) :
    ∃ T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ, BopIntegralOperator μ ν k T ∧ ‖T‖ ≤ √(a * b) := by
  refine bop_construct hk.aestronglyMeasurable (Real.sqrt_nonneg _) fun f => ?_
  have e : ∀ x y, ‖k x y‖ₑ = ENNReal.ofReal (k x y) := fun x y => by
    rw [← ofReal_norm, Real.norm_of_nonneg (hk0 x y)]
  simp only [e]
  rw [bop_Lp_sq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ENNReal.ofReal_mul ha.le]
  refine bop_schur_core (P := fun x => ENNReal.ofReal (p x)) (Q := fun y => ENNReal.ofReal (q y))
    hk.ennreal_ofReal.aemeasurable ENNReal.ofReal_ne_top hp.ennreal_ofReal.aemeasurable
    hq.ennreal_ofReal.aemeasurable (fun x => ENNReal.ofReal_ne_top) ?_ ?_ ?_
    (Lp.aestronglyMeasurable f).eNorm fun y => eNorm_ne_top
  · exact hq0.mono fun y hy => ⟨(ENNReal.ofReal_pos.mpr hy).ne', ENNReal.ofReal_ne_top⟩
  · refine h1.mono fun x hx => ?_
    simpa only [ENNReal.ofReal_mul (hk0 x _), ENNReal.ofReal_mul ha.le] using hx
  · refine h2.mono fun y hy => ?_
    simpa only [ENNReal.ofReal_mul (hk0 _ y), ENNReal.ofReal_mul hb.le] using hy

end Integral

section Hilbert

private theorem bop_inner_real (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [mul_comm]

/-- The value of the integral of `1 / (√y (c + y))` is at least the value at the midpoint. -/
private theorem bop_convex {c m s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hm : s < m) :
    2 * (1 / (√m * (c + m))) ≤
      1 / (√(m + s) * (c + (m + s))) + 1 / (√(m - s) * (c + (m - s))) := by
  have m0 : 0 < m := hs.trans_lt hm
  have p1 : 0 < m + s := by linarith
  have p2 : 0 < m - s := by linarith
  set x := √(m + s) with hx
  set y := √(m - s) with hy
  set z := √m with hz
  have x0 : 0 < x := Real.sqrt_pos.mpr p1
  have y0 : 0 < y := Real.sqrt_pos.mpr p2
  have z0 : 0 < z := Real.sqrt_pos.mpr m0
  have x2 : x ^ 2 = m + s := Real.sq_sqrt p1.le
  have y2 : y ^ 2 = m - s := Real.sq_sqrt p2.le
  have z2 : z ^ 2 = m := Real.sq_sqrt m0.le
  have hxy : x * y ≤ m := by
    refine le_of_sq_le_sq ?_ m0.le
    rw [mul_pow, x2, y2]
    nlinarith
  have q1 : 0 < c + (m + s) := by linarith
  have q2 : 0 < c + (m - s) := by linarith
  set a := 1 / (x * (c + (m + s))) with ha
  set b := 1 / (y * (c + (m - s))) with hb
  have a0 : 0 < a := by positivity
  have b0 : 0 < b := by positivity
  have h1 : (1 / (z * (c + m))) ^ 2 ≤ a * b := by
    have e1 : (1 / (z * (c + m))) ^ 2 = 1 / (m * (c + m) ^ 2) := by
      rw [div_pow, mul_pow, z2, one_pow]
    have e2 : a * b = 1 / (x * y * ((c + (m + s)) * (c + (m - s)))) := by
      rw [ha, hb, div_mul_div_comm, one_mul]
      congr 1
      ring
    rw [e1, e2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine mul_le_mul hxy ?_ (by positivity) m0.le
    nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (a - b)]

/-- The primitive of `1 / (√y (c + y))` that is `0` at `0`. -/
private noncomputable def bopU (c y : ℝ) : ℝ := 2 / √c * Real.arctan (√y / √c)

private theorem bopU_continuous (c : ℝ) : Continuous (bopU c) :=
  continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sqrt.div_const _))

private theorem bopU_hasDerivAt {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (bopU c) (1 / (√y * (c + y))) y := by
  have h1 := (((Real.hasDerivAt_sqrt hy.ne').div_const (√c)).arctan).const_mul (2 / √c)
  refine h1.congr_deriv ?_
  have c0 : 0 < √c := Real.sqrt_pos.mpr hc
  have y0 : 0 < √y := Real.sqrt_pos.mpr hy
  rw [div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hy.le]
  have c2 : √c * √c = c := Real.mul_self_sqrt hc.le
  have e1 : 1 + y / c = (c + y) / c := by field_simp
  rw [e1]
  have e2 : c + y ≠ 0 := by positivity
  calc 2 / √c * (1 / ((c + y) / c) * (1 / (2 * √y) / √c))
      = c / (√c * √c) * (1 / (√y * (c + y))) := by field_simp
    _ = _ := by rw [c2, div_self hc.ne', one_mul]

private theorem bopU_step {c m : ℝ} (hc : 0 < c) (hm : 1 / 2 ≤ m) :
    1 / (√m * (c + m)) ≤ bopU c (m + 1 / 2) - bopU c (m - 1 / 2) := by
  let g : ℝ → ℝ := fun s => bopU c (m + s) - bopU c (m - s) - s * (2 * (1 / (√m * (c + m))))
  have hg : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt g
      (1 / (√(m + s) * (c + (m + s))) + 1 / (√(m - s) * (c + (m - s))) -
        2 * (1 / (√m * (c + m)))) s := fun s hs => by
    have d1 := (bopU_hasDerivAt hc (by linarith [hs.1] : 0 < m + s)).comp_const_add m s
    have d2 := (bopU_hasDerivAt hc (by linarith [hs.2] : 0 < m - s)).comp_const_sub m s
    refine ((d1.sub d2).sub ((hasDerivAt_id s).mul_const _)).congr_deriv ?_
    ring
  have h1 : MonotoneOn g (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · have h2 := bopU_continuous c
      have h3 : Continuous g := by fun_prop
      exact h3.continuousOn
    · rw [interior_Icc]
      exact fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg s hs).deriv, sub_nonneg]
      exact bop_convex hc hs.1.le (hs.2.trans_le hm)
  have h2 := h1 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change bopU c (m + 0) - bopU c (m - 0) - 0 * _ ≤
    bopU c (m + 1 / 2) - bopU c (m - 1 / 2) - 1 / 2 * (2 * (1 / (√m * (c + m)))) at h2
  rw [add_zero, sub_zero] at h2
  linarith

private theorem bop_hilbert_sum {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (√((j : ℝ) + 1 / 2) * (c + (j + 1 / 2))) ≤ Real.pi * (1 / √c) := by
  have h1 : ∀ n : ℕ, ∑ j ∈ Finset.range n, 1 / (√((j : ℝ) + 1 / 2) * (c + (j + 1 / 2))) ≤
      bopU c n := fun n => by
    induction n with
    | zero => simp [bopU]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h2 := bopU_step hc (by linarith [n.cast_nonneg (α := ℝ)] : (1 / 2 : ℝ) ≤ n + 1 / 2)
      rw [(by ring : (n : ℝ) + 1 / 2 + 1 / 2 = n + 1), add_sub_cancel_right] at h2
      push_cast
      linarith
  refine (h1 N).trans ?_
  have h2 := (Real.arctan_lt_pi_div_two (√(N : ℝ) / √c)).le
  have c0 : 0 < √c := Real.sqrt_pos.mpr hc
  rw [bopU]
  calc 2 / √c * Real.arctan (√(N : ℝ) / √c) ≤ 2 / √c * (Real.pi / 2) := by gcongr
    _ = _ := by ring

/-- The Hilbert matrix. -/
private noncomputable def bopH (i j : ℕ) : ℝ := 1 / ((i : ℝ) + j + 1)

private theorem bopH_pos (i j : ℕ) : 0 < bopH i j := by
  unfold bopH
  positivity

private theorem bopH_symm (i j : ℕ) : bopH i j = bopH j i := by
  rw [bopH, bopH, add_comm (i : ℝ)]

private theorem bop_enorm_H (i j : ℕ) : ‖bopH i j‖ₑ = ENNReal.ofReal (bopH i j) := by
  rw [← ofReal_norm, Real.norm_of_nonneg (bopH_pos i j).le]

private noncomputable def bopW (i : ℕ) : ℝ := 1 / √((i : ℝ) + 1 / 2)

private theorem bopW_pos (i : ℕ) : 0 < bopW i := by
  unfold bopW
  positivity

private theorem bop_hilbert_row (i : ℕ) :
    ∑' j, ‖bopH i j‖ₑ * ENNReal.ofReal (bopW j) ≤
      ENNReal.ofReal Real.pi * ENNReal.ofReal (bopW i) := by
  rw [← ENNReal.ofReal_mul Real.pi_pos.le]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have h1 : ∀ j, ‖bopH i j‖ₑ * ENNReal.ofReal (bopW j) =
      ENNReal.ofReal (1 / (√((j : ℝ) + 1 / 2) * ((i : ℝ) + 1 / 2 + (j + 1 / 2)))) := fun j => by
    rw [bop_enorm_H, ← ENNReal.ofReal_mul (bopH_pos i j).le, bopH, bopW, div_mul_div_comm, one_mul]
    congr 2
    ring
  simp only [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  exact ENNReal.ofReal_le_ofReal (bop_hilbert_sum (by positivity) N)

private theorem bop_lp_sq (a : lp (fun _ : ℕ => ℝ) 2) : ∑' i, ‖a i‖ₑ ^ 2 = ‖a‖ₑ ^ 2 := by
  have h1 := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  have h2 : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ 2 = ENNReal.ofReal (x ^ 2) := fun x hx =>
    (ENNReal.ofReal_pow hx 2).symm
  rw [← ofReal_norm, h2 _ (norm_nonneg _), ← h1.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h1.summable]
  refine tsum_congr fun i => ?_
  rw [← ofReal_norm, h2 _ (norm_nonneg _)]

private theorem bop_hilbert_bound (a : lp (fun _ : ℕ => ℝ) 2) :
    ∑' i, (∑' j, ‖bopH i j‖ₑ * ‖a j‖ₑ) ^ 2 ≤ ENNReal.ofReal Real.pi ^ 2 * ‖a‖ₑ ^ 2 := by
  have h := bop_schur_core (μ := (Measure.count : Measure ℕ)) (ν := (Measure.count : Measure ℕ))
    (K := fun i j => ‖bopH i j‖ₑ) (P := fun i => ENNReal.ofReal (bopW i))
    (Q := fun i => ENNReal.ofReal (bopW i)) (A := ENNReal.ofReal Real.pi)
    (B := ENNReal.ofReal Real.pi) (F := fun j => ‖a j‖ₑ)
    (measurable_of_countable _).aemeasurable ENNReal.ofReal_ne_top
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
    (fun _ => ENNReal.ofReal_ne_top)
    (ae_of_all _ fun j => ⟨(ENNReal.ofReal_pos.mpr (bopW_pos j)).ne', ENNReal.ofReal_ne_top⟩)
    (ae_of_all _ fun i => by rw [lintegral_count]; exact bop_hilbert_row i)
    (ae_of_all _ fun j => by
      rw [lintegral_count]
      simp only [bopH_symm _ j]
      exact bop_hilbert_row j)
    (measurable_of_countable _).aemeasurable fun j => eNorm_ne_top
  simp only [lintegral_count] at h
  rwa [bop_lp_sq, ← sq] at h

private theorem bop_hilbert_row_ne_top (a : lp (fun _ : ℕ => ℝ) 2) (i : ℕ) :
    ∑' j, ‖bopH i j‖ₑ * ‖a j‖ₑ ≠ ∞ := by
  have h1 := (le_tsum _ i).trans (bop_hilbert_bound a)
  refine (bop_lt_top_of_sq (h1.trans_lt ?_)).ne
  rw [← mul_pow]
  exact ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private theorem bop_hilbert_summable (a : lp (fun _ : ℕ => ℝ) 2) (i : ℕ) :
    Summable fun j => bopH i j * a j := by
  have h1 := bop_hilbert_row_ne_top a i
  simp only [← eNorm_mul] at h1
  exact (tsum_eNorm_ne_top_iff_summable_norm.mp h1).of_norm

private theorem bop_hilbert_exists : ∃ H : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2,
    (∀ a i, H a i = ∑' j, bopH i j * a j) ∧ ‖H‖ ≤ Real.pi := by
  have hb : ∀ a : lp (fun _ : ℕ => ℝ) 2, ∑' i, ‖∑' j, bopH i j * a j‖ₑ ^ 2 ≤
      ENNReal.ofReal ((Real.pi * ‖a‖) ^ 2) := fun a => by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le, ofReal_norm, mul_pow]
    refine (tsum_le_tsum fun i => ?_).trans (bop_hilbert_bound a)
    gcongr
    refine (eNorm_tsum_le_tsum_eNorm).trans (le_of_eq ?_)
    simp only [eNorm_mul]
  have e : ∀ (a : lp (fun _ : ℕ => ℝ) 2) i, ‖∑' j, bopH i j * a j‖ₑ ^ 2 =
      ‖(∑' j, bopH i j * a j) ^ 2‖ₑ := fun a i => by rw [sq, sq, eNorm_mul]
  have hs : ∀ a : lp (fun _ : ℕ => ℝ) 2, Summable fun i => ‖(∑' j, bopH i j * a j) ^ 2‖ :=
    fun a => by
      have h1 := ((hb a).trans_lt ENNReal.ofReal_lt_top).ne
      simp only [e] at h1
      exact tsum_eNorm_ne_top_iff_summable_norm.mp h1
  have hm : ∀ a : lp (fun _ : ℕ => ℝ) 2, Memℓp (fun i => ∑' j, bopH i j * a j) 2 := fun a => by
    refine memℓp_gen ((hs a).congr fun i => ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow]
  let T : lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
    { toFun := fun a => ⟨_, hm a⟩
      map_add' := fun a b => by
        refine lp.ext (funext fun i => ?_)
        change ∑' j, bopH i j * (a j + b j) = (∑' j, bopH i j * a j) + ∑' j, bopH i j * b j
        rw [← (bop_hilbert_summable a i).tsum_add (bop_hilbert_summable b i)]
        simp only [mul_add]
      map_smul' := fun c a => by
        refine lp.ext (funext fun i => ?_)
        change ∑' j, bopH i j * (c * a j) = c * ∑' j, bopH i j * a j
        rw [← tsum_mul_left]
        exact tsum_congr fun j => by ring }
  have hT : ∀ a, ‖T a‖ ≤ Real.pi * ‖a‖ := fun a => by
    refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    have h1 : Summable fun i => ‖T a i‖ ^ 2 := (hs a).congr fun i => norm_pow _ _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h1]
    refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (hb a)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  exact ⟨T.mkContinuous Real.pi hT, fun a i => rfl, T.mkContinuous_norm_le Real.pi_pos.le hT⟩

/-- **Theorem (Hilbert's inequality).** The Hilbert matrix with the entries `1 / (i + j - 1)` for
`i, j ≥ 1` defines a bounded operator `H` on `ℓ²` with `‖H‖ ≤ π`. So for all `a, b ∈ ℓ²`,
`|∑ a_i b_j / (i + j - 1)| ≤ π ‖a‖ ‖b‖`.

In Lean: the indices start at `0`, so the entries are `1 / (i + j + 1)`. The double series converges
absolutely. -/
@[book "thm:bop-hilbert-inequality"]
theorem bop_hilbert_inequality :
    (∃ H : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2,
      (∀ a (i : ℕ), HasSum (fun j : ℕ => 1 / ((i : ℝ) + j + 1) * a j) (H a i)) ∧ ‖H‖ ≤ Real.pi) ∧
    ∀ a b : lp (fun _ : ℕ => ℝ) 2,
      Summable (fun z : ℕ × ℕ => a z.1 * b z.2 / ((z.1 : ℝ) + z.2 + 1)) ∧
      |∑' z : ℕ × ℕ, a z.1 * b z.2 / ((z.1 : ℝ) + z.2 + 1)| ≤ Real.pi * ‖a‖ * ‖b‖ := by
  obtain ⟨H, hH, hn⟩ := bop_hilbert_exists
  refine ⟨⟨H, fun a i => hH a i ▸ (bop_hilbert_summable a i).hasSum, hn⟩, fun a b => ?_⟩
  have habs : ∀ a : lp (fun _ : ℕ => ℝ) 2, Memℓp (fun i => |a i|) 2 := fun a => by
    refine memℓp_gen (((lp.memℓp a).summable (by norm_num)).congr fun i => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have e : ∀ z : ℕ × ℕ, a z.1 * b z.2 / ((z.1 : ℝ) + z.2 + 1) = a z.1 * (bopH z.1 z.2 * b z.2) :=
    fun z => by rw [bopH]; ring
  have hs : Summable fun z : ℕ × ℕ => a z.1 * b z.2 / ((z.1 : ℝ) + z.2 + 1) := by
    simp only [e]
    refine Summable.of_norm ((summable_prod_of_nonneg fun z => norm_nonneg _).mpr ⟨?_, ?_⟩)
    · exact fun i => ((bop_hilbert_summable b i).mul_left (a i)).norm
    · let A : lp (fun _ : ℕ => ℝ) 2 := ⟨_, habs a⟩
      let B : lp (fun _ : ℕ => ℝ) 2 := ⟨_, habs b⟩
      have h1 : Summable fun i => ⟪A i, H B i⟫_ℝ := lp.summable_inner A (H B)
      have h2 : (fun i : ℕ => ∑' j, ‖a i * (bopH i j * b j)‖) = fun i => ⟪A i, H B i⟫_ℝ := by
        funext i
        rw [bop_inner_real, hH, ← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (bopH_pos i j).le]
        rfl
      rw [← h2] at h1
      exact h1
  refine ⟨hs, ?_⟩
  have h2 : ∑' z : ℕ × ℕ, a z.1 * b z.2 / ((z.1 : ℝ) + z.2 + 1) = ⟪a, H b⟫_ℝ := by
    rw [hs.tsum_prod, lp.inner_eq_tsum]
    refine tsum_congr fun i => ?_
    refine (tsum_congr fun j => e (i, j)).trans ?_
    change ∑' j, a i * (bopH i j * b j) = _
    rw [tsum_mul_left, ← hH b i]
    exact (bop_inner_real _ _).symm
  rw [h2]
  refine (abs_real_inner_le_norm a (H b)).trans ?_
  rw [mul_comm Real.pi, mul_assoc]
  gcongr
  exact (H.le_opNorm b).trans (by gcongr)

end Hilbert

/-! ### The Volterra operator -/

open scoped Nat

/-- The kernel that is `L(x, y)` for `y < x` and `0` for `y ≥ x`. -/
noncomputable def bopTri (L : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := if y < x then L x y else 0

private theorem bop_tri_measurable {L : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L)) :
    Measurable (Function.uncurry (bopTri L)) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hL.measurable measurable_const

theorem bop_tri_memLp {L : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L)) :
    MemLp (Function.uncurry (bopTri L)) 2 (unitVol.prod unitVol) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hL.continuousOn
  refine MemLp.of_bound (bop_tri_measurable hL).aestronglyMeasurable C ?_
  have h1 : unitVol.prod unitVol =
      ((volume : Measure ℝ).prod volume).restrict (Icc 0 1 ×ˢ Icc 0 1) := Measure.prod_restrict _ _
  rw [h1]
  refine (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun z hz => ?_
  have h2 := hC z hz
  change ‖if z.2 < z.1 then L z.1 z.2 else 0‖ ≤ C
  split_ifs
  · exact h2
  · rw [norm_zero]
    exact (norm_nonneg _).trans h2

private theorem bop_tri_integral (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y, (if y < x then g y else 0) ∂unitVol = ∫ y in (0 : ℝ)..x, g y := by
  have h1 : (fun y => if y < x then g y else 0) = (Iio x).indicator g := by
    funext y
    by_cases h : y < x <;> simp [h]
  have h2 : Icc (0 : ℝ) 1 ∩ Iio x = Ico 0 x := by
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (h.2.trans_le hx.2).le⟩, h.2⟩⟩
  rw [h1, setIntegral_indicator measurableSet_Iio, h2, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hx.1]

/-- The integral operator with the kernel that is `L(x, y)` for `y < x` and `0` for `y ≥ x`. -/
noncomputable def bopTriOp (L : ℝ → ℝ → ℝ) (hL : Continuous (Function.uncurry L)) :
    Lp ℝ 2 unitVol →L[ℝ] Lp ℝ 2 unitVol :=
  bopKernelOp (bopTri L) (bop_tri_memLp hL)

theorem bop_tri_kernel {L : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L)) :
    BopIntegralOperator unitVol unitVol (bopTri L) (bopTriOp L hL) :=
  (bop_kernel_bound _ (bop_tri_memLp hL)).1

theorem bop_tri_apply {L : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L))
    (f : Lp ℝ 2 unitVol) :
    ∀ᵐ x ∂unitVol, bopTriOp L hL f x = ∫ y in (0 : ℝ)..x, L x y * f y := by
  filter_upwards [(bop_tri_kernel hL).apply_ae f, ae_restrict_mem measurableSet_Icc] with x h1 h2
  refine h1.trans ?_
  rw [← bop_tri_integral _ h2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (if y < x then L x y else 0) * f y = if y < x then L x y * f y else 0
  rw [ite_mul, zero_mul]

private theorem bop_tri_congr {L M : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L))
    (hM : Continuous (Function.uncurry M)) (h : L = M) : bopTriOp L hL = bopTriOp M hM := by
  subst h
  rfl

theorem bop_continuous_one : Continuous (Function.uncurry fun _ _ : ℝ => (1 : ℝ)) := by
  change Continuous fun _ : ℝ × ℝ => (1 : ℝ)
  exact continuous_const

/-- The **Volterra operator** is the operator `V` on `L²[0, 1]` with `(V f)(x) = ∫₀ˣ f(y) dy`. It is
the integral operator with the kernel `k(x, y) = 1` for `y < x` and `k(x, y) = 0` for `y ≥ x`.

In Lean: `V` is defined by its kernel, and `bop_volterra_spec` gives the two formulas. -/
@[book "def:bop-volterra"]
noncomputable def bopVolterra : Lp ℝ 2 unitVol →L[ℝ] Lp ℝ 2 unitVol :=
  bopTriOp (fun _ _ => 1) bop_continuous_one

/-- The two formulas for the Volterra operator: the integral up to `x`, and the kernel. -/
theorem bop_volterra_spec :
    (∀ f : Lp ℝ 2 unitVol, ∀ᵐ x ∂unitVol, bopVolterra f x = ∫ y in (0 : ℝ)..x, f y) ∧
    BopIntegralOperator unitVol unitVol (fun x y => if y < x then 1 else 0) bopVolterra := by
  refine ⟨fun f => ?_, bop_tri_kernel bop_continuous_one⟩
  have h := bop_tri_apply bop_continuous_one f
  simp only [one_mul] at h
  exact h

private theorem bop_Lp_integrable (f : Lp ℝ 2 unitVol) : Integrable f unitVol :=
  (Lp.memLp f).integrable one_le_two

private theorem bop_Lp_interval (f : Lp ℝ 2 unitVol) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
  have h1 : IntegrableOn f (Icc 0 1) volume := bop_Lp_integrable f
  exact h1.mono_set fun y hy => ⟨hy.1.le, hy.2.trans hx.2⟩

/-- The product of `V` with an integral operator, by the change of the order of integration. -/
private theorem bop_volterra_comp {L M : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L))
    (hM : Continuous (Function.uncurry M))
    (h : ∀ x y : ℝ, y < x → ∫ t in y..x, L t y = M x y) :
    bopVolterra * bopTriOp L hL = bopTriOp M hM := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have hi : Integrable (fun z : ℝ × ℝ => bopTri L z.1 z.2 * f z.2) (unitVol.prod unitVol) :=
    (bop_tri_memLp hL).integrable_mul ((Lp.memLp f).comp_snd unitVol)
  filter_upwards [(bop_tri_kernel bop_continuous_one).apply_ae (bopTriOp L hL f),
    (bop_tri_kernel hM).apply_ae f, ae_restrict_mem measurableSet_Icc] with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hv : ∀ t, ‖bopTri (fun _ _ => 1) x t‖ ≤ 1 := fun t => by
    unfold bopTri
    split_ifs <;> simp
  have s1 : ∫ t, bopTri (fun _ _ => 1) x t * bopTriOp L hL f t ∂unitVol =
      ∫ t, ∫ y, bopTri (fun _ _ => 1) x t * (bopTri L t y * f y) ∂unitVol ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [(bop_tri_kernel hL).apply_ae f] with t ht
    rw [ht, integral_const_mul]
  have s2 : Integrable (Function.uncurry fun t y =>
      bopTri (fun _ _ => 1) x t * (bopTri L t y * f y)) (unitVol.prod unitVol) :=
    hi.bdd_mul (c := 1) ((bop_tri_measurable bop_continuous_one).comp
      (measurable_const.prodMk measurable_fst)).aestronglyMeasurable (ae_of_all _ fun z => hv z.1)
  rw [s1, integral_integral_swap s2]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
  change ∫ t, bopTri (fun _ _ => 1) x t * (bopTri L t y * f y) ∂unitVol = bopTri M x y * f y
  simp only [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  have s3 : ∫ t, bopTri (fun _ _ => 1) x t * bopTri L t y ∂unitVol =
      ∫ t, (if t < x then (if y < t then L t y else 0) else 0) ∂unitVol := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change (if t < x then (1 : ℝ) else 0) * (if y < t then L t y else 0) = _
    rw [ite_mul, one_mul, zero_mul]
  rw [s3, bop_tri_integral _ h3, intervalIntegral.integral_of_le h3.1]
  by_cases hyx : y < x
  · have s4 : (fun t => if y < t then L t y else 0) = (Ioi y).indicator fun t => L t y := by
      funext t
      by_cases h4 : y < t <;> simp [h4]
    rw [bopTri, ite_eq_left hyx, ← h x y hyx, intervalIntegral.integral_of_le hyx.le, s4,
      setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hy.1]
  · rw [bopTri, ite_eq_right hyx]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ite_eq_right fun h4 => hyx ?_
    exact h4.trans_le ht.2

private theorem bop_pow_continuous (n : ℕ) :
    Continuous (Function.uncurry fun x y : ℝ => (x - y) ^ n / (n ! : ℝ)) := by
  change Continuous fun z : ℝ × ℝ => (z.1 - z.2) ^ n / (n ! : ℝ)
  fun_prop

private theorem bop_volterra_pow (n : ℕ) :
    bopVolterra ^ (n + 1) =
      bopTriOp (fun x y => (x - y) ^ n / (n ! : ℝ)) (bop_pow_continuous n) := by
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    refine bop_tri_congr _ _ (funext fun x => funext fun y => ?_)
    simp
  | succ n ih =>
    rw [pow_succ', ih]
    refine bop_volterra_comp _ _ fun x y _ => ?_
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun s => s ^ n) y,
      integral_pow, sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]

private theorem bop_volterra_pow_norm (n : ℕ) :
    ‖bopVolterra ^ (n + 1)‖ ≤
      1 / ((n ! : ℝ) * √(2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) - 1))) := by
  have hf : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp : 0 < 2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) - 1) := by
    have h1 : 0 < 2 * ((n : ℝ) + 1) - 1 := by linarith
    positivity
  obtain ⟨-, h1, h2⟩ := bop_kernel_bound _ (bop_tri_memLp (bop_pow_continuous n))
  rw [bop_volterra_pow]
  refine h1.trans ?_
  rw [h2]
  have h3 : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      bopTri (fun x y => (x - y) ^ n / (n ! : ℝ)) x y ^ 2 =
      ∫ x in (0 : ℝ)..1, x ^ (2 * n + 1) / ((2 * n + 1) * (n ! : ℝ) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have e1 : ∀ y, bopTri (fun x y => (x - y) ^ n / (n ! : ℝ)) x y ^ 2 =
        if y < x then (x - y) ^ (2 * n) / (n ! : ℝ) ^ 2 else 0 := fun y => by
      unfold bopTri
      split_ifs
      · rw [div_pow, ← pow_mul, mul_comm n 2]
      · exact zero_pow two_ne_zero
    change ∫ y in (0 : ℝ)..1, bopTri (fun x y => (x - y) ^ n / (n ! : ℝ)) x y ^ 2 = _
    simp only [e1]
    rw [← bop_integral_unit, bop_tri_integral _ hx, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun s => s ^ (2 * n)) x, integral_pow, sub_self,
      zero_pow (Nat.succ_ne_zero _), sub_zero, sub_zero, div_div]
    push_cast
    rfl
  rw [h3, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow,
    sub_zero]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, le_of_eq ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt hp.le, one_pow, div_div]
  congr 1
  push_cast
  ring

/-- **Proposition (the powers of `V`).** For `n ≥ 1`, `V^n` is the integral operator with the kernel
`(x - y)^{n-1} / (n - 1)!` for `y < x` and `0` for `y ≥ x`. Its norm satisfies
`‖V^n‖ ≤ 1 / ((n - 1)! √(2n (2n - 1))) ≤ 1 / n!`. -/
@[book "prop:bop-volterra-powers"]
theorem bop_volterra_powers {n : ℕ} (hn : 1 ≤ n) :
    BopIntegralOperator unitVol unitVol
      (fun x y => if y < x then (x - y) ^ (n - 1) / ((n - 1)! : ℝ) else 0) (bopVolterra ^ n) ∧
    ‖bopVolterra ^ n‖ ≤ 1 / (((n - 1)! : ℝ) * √(2 * (n : ℝ) * (2 * (n : ℝ) - 1))) ∧
    1 / (((n - 1)! : ℝ) * √(2 * (n : ℝ) * (2 * (n : ℝ) - 1))) ≤ 1 / (n ! : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.cast_succ]
  refine ⟨?_, bop_volterra_pow_norm m, ?_⟩
  · rw [bop_volterra_pow]
    exact bop_tri_kernel (bop_pow_continuous m)
  · have hf : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]
    refine mul_le_mul_of_nonneg_left ((Real.le_sqrt' (by positivity)).mpr ?_) hf.le
    nlinarith

private theorem bop_volterra_pow_le (n : ℕ) : ‖bopVolterra ^ n‖ ≤ 1 / (n ! : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ContinuousLinearMap.norm_id_le
  · obtain ⟨-, h1, h2⟩ := bop_volterra_powers hn
    exact h1.trans h2

private theorem bop_tri_comb {L M N : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L))
    (hM : Continuous (Function.uncurry M)) (hN : Continuous (Function.uncurry N)) (a : ℝ)
    (h : ∀ x y, a * L x y + a * M x y = N x y) :
    a • bopTriOp L hL + a • bopTriOp M hM = bopTriOp N hN := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  change ⇑(a • bopTriOp L hL f + a • bopTriOp M hM f) =ᵐ[unitVol] _
  filter_upwards [bop_tri_apply hL f, bop_tri_apply hM f, bop_tri_apply hN f,
    Lp.coeFn_add (a • bopTriOp L hL f) (a • bopTriOp M hM f),
    Lp.coeFn_smul a (bopTriOp L hL f), Lp.coeFn_smul a (bopTriOp M hM f),
    ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 h5 h6 h7
  have hi : ∀ K : ℝ → ℝ → ℝ, Continuous (Function.uncurry K) →
      IntervalIntegrable (fun y => a * (K x y * f y)) volume 0 x := fun K hK => by
    have h8 : Continuous fun y => K x y := hK.comp (continuous_const.prodMk continuous_id)
    exact ((bop_Lp_interval f h7).continuousOn_mul h8.continuousOn).const_mul a
  rw [h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h1, h2, h3, smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi L hL) (hi M hM)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  change a * (L x y * f y) + a * (M x y * f y) = N x y * f y
  rw [← h x y]
  ring

/-- **Theorem (the inverse of `I - λ V`).** For each real `λ` the operator `I - λ V` is invertible
in `B(L²[0, 1])`, with `‖(I - λ V)⁻¹‖ ≤ e^{|λ|}`. Its inverse is `I + R`, where `R` is the integral
operator with the kernel `λ e^{λ (x - y)}` for `y < x` and `0` for `y ≥ x`.

In Lean: `Ring.inverse` is the inverse in the ring of the bounded operators. -/
@[book "thm:bop-volterra-inverse"]
theorem bop_volterra_inverse (c : ℝ) :
    IsUnit (1 - c • bopVolterra) ∧ ‖Ring.inverse (1 - c • bopVolterra)‖ ≤ Real.exp |c| ∧
    ∃ R : Lp ℝ 2 unitVol →L[ℝ] Lp ℝ 2 unitVol,
      BopIntegralOperator unitVol unitVol
        (fun x y => if y < x then c * Real.exp (c * (x - y)) else 0) R ∧
      Ring.inverse (1 - c • bopVolterra) = 1 + R := by
  set A := c • bopVolterra with hA
  have h1 : ∀ n : ℕ, ‖A ^ n‖ ≤ |c| ^ n / (n ! : ℝ) := fun n => by
    rw [hA, smul_pow, norm_smul, norm_pow, Real.norm_eq_abs, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (bop_volterra_pow_le n) (by positivity)
  have hs : Summable (A ^ ·) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial |c|) h1
  have h2 := hs.tsum_pow_mul_one_sub
  have h3 := hs.one_sub_mul_tsum_pow
  have hinv : Ring.inverse (1 - A) = ∑' n : ℕ, A ^ n :=
    Ring.inverse_unit ⟨1 - A, ∑' n : ℕ, A ^ n, h3, h2⟩
  have hexp : HasSum (fun n : ℕ => |c| ^ n / (n ! : ℝ)) (Real.exp |c|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp |c|
  have hr : Continuous (Function.uncurry fun x y : ℝ => c * Real.exp (c * (x - y))) := by
    change Continuous fun z : ℝ × ℝ => c * Real.exp (c * (z.1 - z.2))
    fun_prop
  have hr1 : Continuous (Function.uncurry fun x y : ℝ => Real.exp (c * (x - y)) - 1) := by
    change Continuous fun z : ℝ × ℝ => Real.exp (c * (z.1 - z.2)) - 1
    fun_prop
  have h4 : bopVolterra * bopTriOp _ hr = bopTriOp _ hr1 := by
    refine bop_volterra_comp _ _ fun x y _ => ?_
    have d : ∀ t ∈ uIcc y x, HasDerivAt (fun t => Real.exp (c * (t - y)))
        (c * Real.exp (c * (t - y))) t := fun t _ => by
      refine ((((hasDerivAt_id t).sub_const y).const_mul c).exp).congr_deriv ?_
      simp only [id]
      ring
    have hc : Continuous fun t : ℝ => c * Real.exp (c * (t - y)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (hc.intervalIntegrable _ _), sub_self,
      mul_zero, Real.exp_zero]
  have h5 : A * bopTriOp _ hr + A = bopTriOp _ hr := by
    rw [hA, smul_mul_assoc, h4]
    refine bop_tri_comb hr1 bop_continuous_one hr c fun x y => ?_
    ring
  have h6 : (1 - A) * (1 + bopTriOp _ hr) = 1 := by
    have h7 : (1 - A) * (1 + bopTriOp _ hr) =
        1 + bopTriOp _ hr - (A * bopTriOp _ hr + A) := by
      rw [sub_mul, one_mul, mul_add, mul_one, add_comm A]
    rw [h7, h5, add_sub_cancel_right]
  refine ⟨⟨⟨1 - A, ∑' n : ℕ, A ^ n, h3, h2⟩, rfl⟩, ?_, bopTriOp _ hr, bop_tri_kernel hr, ?_⟩
  · rw [hinv]
    exact tsum_of_norm_bounded hexp h1
  · rw [hinv]
    calc ∑' n : ℕ, A ^ n = (∑' n : ℕ, A ^ n) * ((1 - A) * (1 + bopTriOp _ hr)) := by
          rw [h6, mul_one]
      _ = 1 + bopTriOp _ hr := by rw [← mul_assoc, h2, one_mul]

/-! ### The range of the Volterra operator -/

private theorem bop_prim_ac (f : Lp ℝ 2 unitVol) :
    AbsolutelyContinuousOnInterval (fun x => ∫ y in (0 : ℝ)..x, f y) 0 1 :=
  (bop_Lp_interval f ⟨zero_le_one, le_rfl⟩).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc

private theorem bop_prim_deriv (f : Lp ℝ 2 unitVol) :
    deriv (fun x => ∫ y in (0 : ℝ)..x, f y) =ᵐ[unitVol] f := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(bop_Lp_interval f ⟨zero_le_one, le_rfl⟩).ae_hasDerivAt_integral] with x h1 h2
  rw [uIcc_of_le zero_le_one] at h1
  exact (h1 h2 0 (left_mem_Icc.mpr zero_le_one)).deriv

/-- A continuous function that agrees with `V f` almost everywhere is the integral of `f`. -/
private theorem bop_volterra_unique (f : Lp ℝ 2 unitVol) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (h : bopVolterra f =ᵐ[unitVol] G) :
    (∀ x ∈ Icc (0 : ℝ) 1, G x = ∫ y in (0 : ℝ)..x, f y) ∧ f =ᵐ[unitVol] deriv G := by
  have h1 : EqOn (fun x => ∫ y in (0 : ℝ)..x, f y) G (Icc 0 1) := by
    refine Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one ?_ ?_ hG
    · exact (EventuallyEq.symm (bop_volterra_spec.1 f)).trans h
    · have h2 := (bop_prim_ac f).continuousOn
      rwa [uIcc_of_le zero_le_one] at h2
  refine ⟨fun x hx => (h1 hx).symm, ?_⟩
  have h2 : ∀ᵐ x ∂unitVol, x ∈ Ioo (0 : ℝ) 1 := by
    have h3 : unitVol = (volume : Measure ℝ).restrict (Ioo 0 1) :=
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
    rw [h3]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [bop_prim_deriv f, h2] with x h3 h4
  rw [← h3]
  exact Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (Icc_mem_nhds h4.1 h4.2))

private theorem bop_volterra_const {g : Lp ℝ 2 unitVol} {c : ℝ}
    (h : bopVolterra g =ᵐ[unitVol] fun _ => c) : g = 0 := by
  have h1 := (bop_volterra_unique g continuousOn_const h).2
  refine (Lp.eq_zero_iff_ae_eq_zero).mpr (h1.trans (ae_of_all _ fun x => ?_))
  exact deriv_const x c

private theorem bop_volterra_dense : DenseRange bopVolterra := by
  have h0 : Dense ((bopVolterra.range : Submodule ℝ (Lp ℝ 2 unitVol)) : Set (Lp ℝ 2 unitVol)) := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr ((Submodule.eq_bot_iff _).mpr fun g hg => ?_))
    have hg1 : ∀ f, ⟪bopVolterra f, g⟫_ℝ = 0 := fun f =>
      (Submodule.mem_orthogonal _ _).mp hg _ ⟨f, rfl⟩
    set c := ∫ y in (0 : ℝ)..1, g y with hc
    set f : Lp ℝ 2 unitVol := Lp.const 2 unitVol c - bopVolterra g with hf
    have hf1 : f =ᵐ[unitVol] fun x => c - bopVolterra g x := by
      filter_upwards [Lp.coeFn_sub (Lp.const 2 unitVol c) (bopVolterra g),
        Lp.coeFn_const 2 unitVol c] with x h1 h2
      rw [hf, h1, Pi.sub_apply, h2, Function.const_apply]
    have p1 : ∫ x in (0 : ℝ)..1, deriv (fun x => ∫ y in (0 : ℝ)..x, g y) x *
        ∫ y in (0 : ℝ)..x, f y = 0 := by
      rw [← bop_integral_unit]
      refine Eq.trans ?_ (hg1 f)
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [bop_prim_deriv g, bop_volterra_spec.1 f] with x h1 h2
      rw [h1, bop_inner_real, h2, mul_comm]
    have p2 : ∫ x, bopVolterra g x * f x ∂unitVol = c * ∫ y in (0 : ℝ)..1, f y := by
      have h1 := (bop_prim_ac g).integral_mul_deriv_eq_deriv_mul (bop_prim_ac f)
      rw [p1, intervalIntegral.integral_same, zero_mul, sub_zero, sub_zero, ← hc,
        ← bop_integral_unit] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [bop_prim_deriv f, bop_volterra_spec.1 g] with x h2 h3
      rw [h2, h3]
    have p3 : ⟪f, f⟫_ℝ = 0 := by
      have h1 : ⟪f, f⟫_ℝ = ∫ x, (c * f x - bopVolterra g x * f x) ∂unitVol := by
        rw [L2.inner_def]
        refine integral_congr_ae (hf1.mono fun x hx => ?_)
        change f x = c - bopVolterra g x at hx
        change ⟪f x, f x⟫_ℝ = c * f x - bopVolterra g x * f x
        rw [bop_inner_real, ← sub_mul, ← hx]
      have h2 : Integrable (fun x => bopVolterra g x * f x) unitVol :=
        (Lp.memLp (bopVolterra g)).integrable_mul (Lp.memLp f)
      rw [h1, integral_sub ((bop_Lp_integrable f).const_mul c) h2, p2, integral_const_mul,
        bop_integral_unit, sub_self]
    have p4 : f = 0 := inner_self_eq_zero.mp p3
    refine bop_volterra_const (c := c) ?_
    filter_upwards [hf1, Lp.eq_zero_iff_ae_eq_zero.mp p4] with x h1 h2
    rw [h2, Pi.zero_apply] at h1
    linarith
  exact h0

/-- **Proposition (the range of `V`).** The operator `V` on `L²[0, 1]` is one to one. Its range is
the space `R` of the functions `F` that are absolutely continuous on `[0, 1]` with `F(0) = 0` and
`F' ∈ L²[0, 1]`, and `V⁻¹ F = F'` on `R`. The range is dense in `L²[0, 1]`, and it is not closed.

In Lean: an element of `L²[0, 1]` is a class of functions, so the second part says that it is in the
range if and only if it is equal almost everywhere to such a function `G`. -/
@[book "prop:bop-volterra-range"]
theorem bop_volterra_range :
    Function.Injective bopVolterra ∧
    (∀ F : Lp ℝ 2 unitVol, (∃ f, bopVolterra f = F) ↔ ∃ G : ℝ → ℝ, F =ᵐ[unitVol] G ∧
      AbsolutelyContinuousOnInterval G 0 1 ∧ G 0 = 0 ∧ MemLp (deriv G) 2 unitVol) ∧
    (∀ (f : Lp ℝ 2 unitVol) (G : ℝ → ℝ), AbsolutelyContinuousOnInterval G 0 1 →
      bopVolterra f =ᵐ[unitVol] G → f =ᵐ[unitVol] deriv G) ∧
    DenseRange bopVolterra ∧ ¬ IsClosed (range bopVolterra) := by
  refine ⟨?_, fun F => ⟨?_, ?_⟩, fun f G hG h => ?_, bop_volterra_dense, fun h => ?_⟩
  · refine (injective_iff_map_eq_zero bopVolterra).mpr fun f hf => ?_
    exact bop_volterra_const (c := 0) (Lp.eq_zero_iff_ae_eq_zero.mp hf)
  · rintro ⟨f, rfl⟩
    exact ⟨_, bop_volterra_spec.1 f, bop_prim_ac f, intervalIntegral.integral_same,
      MemLp.ae_eq (EventuallyEq.symm (bop_prim_deriv f)) (Lp.memLp f)⟩
  · rintro ⟨G, h1, h2, h3, h4⟩
    refine ⟨h4.toLp _, Lp.ext ?_⟩
    filter_upwards [bop_volterra_spec.1 (h4.toLp _), h1, ae_restrict_mem measurableSet_Icc]
      with x h5 h6 h7
    have h8 : AbsolutelyContinuousOnInterval G 0 x := by
      refine h2.mono ?_
      rw [uIcc_of_le h7.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right h7.2
    have h9 : ∫ y in (0 : ℝ)..x, h4.toLp _ y = ∫ y in (0 : ℝ)..x, deriv G y := by
      rw [intervalIntegral.integral_of_le h7.1, intervalIntegral.integral_of_le h7.1]
      have h10 : Ioc (0 : ℝ) x ⊆ Icc 0 1 := fun y hy => ⟨hy.1.le, hy.2.trans h7.2⟩
      refine integral_congr_ae (h4.coeFn_toLp.filter_mono (ae_mono ?_))
      exact Measure.restrict_mono h10 le_rfl
    rw [h5, h9, h8.integral_deriv_eq_sub, h3, sub_zero, h6]
  · refine (bop_volterra_unique f ?_ h).2
    have h1 := hG.continuousOn
    rwa [uIcc_of_le zero_le_one] at h1
  · have h1 : range bopVolterra = univ := by
      rw [← h.closure_eq]
      exact bop_volterra_dense.closure_range
    obtain ⟨f, hf⟩ : Lp.const 2 unitVol (1 : ℝ) ∈ range bopVolterra := h1 ▸ mem_univ _
    have h2 : bopVolterra f =ᵐ[unitVol] fun _ => (1 : ℝ) := by
      rw [hf]
      exact Lp.coeFn_const 2 unitVol 1
    have h3 := (bop_volterra_unique f continuousOn_const h2).1 0 (left_mem_Icc.mpr zero_le_one)
    rw [intervalIntegral.integral_same] at h3
    exact one_ne_zero h3

end Math3.N7
