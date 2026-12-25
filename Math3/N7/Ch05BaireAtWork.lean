/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension
import Math3.N7.Ch01BanachSpaces

/-!
# N7 Chapter 5: Baire at Work

The statements of Chapter 5 of N7 Functional Analysis. The scalars are a field `𝕜` that is `ℝ` or
`ℂ`, and `X →L[𝕜] Y` is the space `B(X, Y)`. An operator that is defined only on a subspace
`dom T` of `X` is a partial linear map `T : X →ₗ.[𝕜] Y` with the domain `T.domain`.
All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology Set

universe u v w w'

variable {𝕜 : Type u} [RCLike 𝕜]

section General

variable {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-! ### The Banach-Steinhaus theorem -/

/-- The sequence `(T_n)` of bounded operators **converges strongly** to `T` if `T_n x → T x` for
each `x ∈ X`. -/
@[book "def:omap-strong-convergence"]
def OmapConvergesStrongly (T : ℕ → X →L[𝕜] Y) (S : X →L[𝕜] Y) : Prop :=
  ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x))

/-- The sequence `(T_n)` of bounded operators **converges in norm** to `T` if
`‖T_n - T‖ → 0`. -/
@[book "def:omap-strong-convergence"]
def OmapConvergesInNorm (T : ℕ → X →L[𝕜] Y) (S : X →L[𝕜] Y) : Prop :=
  Tendsto (fun n => ‖T n - S‖) atTop (𝓝 0)

/-- Convergence in norm gives strong convergence. -/
theorem OmapConvergesInNorm.strongly {T : ℕ → X →L[𝕜] Y} {S : X →L[𝕜] Y}
    (h : OmapConvergesInNorm T S) : OmapConvergesStrongly T S := fun x => by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := h.mul_const ‖x‖
  rw [zero_mul] at h1
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (T n - S).le_opNorm x) h1

private theorem omap_bounded_of_tendsto {Z : Type w} [NormedAddCommGroup Z] {u : ℕ → Z} {z : Z}
    (h : Tendsto u atTop (𝓝 z)) : ∃ C, ∀ n, ‖u n‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u h).exists_norm_le
  exact ⟨C, fun n => hC _ (mem_range_self n)⟩

/-- **Banach-Steinhaus theorem.** Let `X` and `Y` be Banach spaces, and let `T_n ∈ B(X, Y)`. These
two conditions are equivalent.

1. The sequence `T_n x` converges for each `x ∈ X`.
2. `sup_n ‖T_n‖ < ∞`, and `T_n x` converges for each `x` in a dense subset `D` of `X`.

If they hold, then `T x = lim_n T_n x` defines an operator `T ∈ B(X, Y)` with
`‖T‖ ≤ liminf_n ‖T_n‖`, and `T_n → T` strongly. -/
@[book "thm:omap-banach-steinhaus"]
theorem omap_banach_steinhaus [CompleteSpace X] [CompleteSpace Y] (T : ℕ → X →L[𝕜] Y) :
    ((∀ x, ∃ y, Tendsto (fun n => T n x) atTop (𝓝 y)) ↔
      (∃ C, ∀ n, ‖T n‖ ≤ C) ∧
        ∃ D : Set X, Dense D ∧ ∀ x ∈ D, ∃ y, Tendsto (fun n => T n x) atTop (𝓝 y)) ∧
    ((∀ x, ∃ y, Tendsto (fun n => T n x) atTop (𝓝 y)) →
      ∃ S : X →L[𝕜] Y, OmapConvergesStrongly T S ∧ ‖S‖ ≤ liminf (fun n => ‖T n‖) atTop) := by
  have hb : (∀ x, ∃ y, Tendsto (fun n => T n x) atTop (𝓝 y)) → ∃ C, ∀ n, ‖T n‖ ≤ C := fun h =>
    banach_steinhaus fun x => by
      obtain ⟨y, hy⟩ := h x
      exact omap_bounded_of_tendsto hy
  refine ⟨⟨fun h => ⟨hb h, univ, dense_univ, fun x _ => h x⟩, ?_⟩, fun h => ?_⟩
  · rintro ⟨⟨C, hC⟩, D, hD, h⟩ x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hδ : 0 < ε / (3 * (C + 1)) := by positivity
    obtain ⟨d, hd, hxd⟩ := Metric.dense_iff.mp hD x _ hδ
    obtain ⟨y, hy⟩ := h d hxd
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : ∀ k, dist (T k x) (T k d) ≤ ε / 3 := fun k => by
      rw [dist_eq_norm, ← map_sub]
      refine ((T k).le_opNorm _).trans ?_
      have h2 : ‖x - d‖ ≤ ε / (3 * (C + 1)) := by
        rw [← dist_eq_norm, dist_comm]
        exact (Metric.mem_ball.mp hd).le
      calc ‖T k‖ * ‖x - d‖ ≤ (C + 1) * (ε / (3 * (C + 1))) :=
            mul_le_mul ((hC k).trans (by linarith)) h2 (norm_nonneg _) (by positivity)
        _ = ε / 3 := by field_simp
    have h3 := hN m hm n hn
    have h4 := dist_triangle4 (T m x) (T m d) (T n d) (T n x)
    have h5 := h1 n
    rw [dist_comm] at h5
    linarith [h1 m]
  · choose f hf using h
    let S : X →L[𝕜] Y := continuousLinearMapOfTendsto T (tendsto_pi_nhds.mpr hf)
    have hS : OmapConvergesStrongly T S := hf
    obtain ⟨C, hC⟩ := hb fun x => ⟨f x, hf x⟩
    refine ⟨S, hS, le_of_forall_pos_le_add fun ε hε => ?_⟩
    have h1 : IsCoboundedUnder (· ≥ ·) atTop fun n => ‖T n‖ :=
      IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of ⟨C, hC⟩)
    have h2 : ∃ᶠ n in atTop, ‖T n‖ < liminf (fun n => ‖T n‖) atTop + ε :=
      frequently_lt_of_liminf_lt h1 (by linarith)
    obtain ⟨m, hm⟩ := h2.exists
    refine S.opNorm_le_bound ((norm_nonneg _).trans hm.le) fun x => ?_
    refine le_of_tendsto_of_frequently (hS x).norm (h2.mono fun n hn => ?_)
    exact (T n).le_of_opNorm_le hn.le x

/-- **Proposition (weakly bounded sets are bounded).** Let `X` be a normed space. A set `A ⊆ X` is
weakly bounded if each functional `f ∈ X'` is bounded on `A`. Each weakly bounded set is
bounded. -/
@[book "prop:omap-weakly-bounded"]
theorem omap_weakly_bounded (A : Set X)
    (hA : ∀ f : StrongDual 𝕜 X, ∃ C, ∀ x ∈ A, ‖f x‖ ≤ C) : Bornology.IsBounded A := by
  have h1 : ∃ C, ∀ x : A, ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ ≤ C :=
    banach_steinhaus fun f => by
      obtain ⟨C, hC⟩ := hA f
      exact ⟨C, fun x => hC x x.2⟩
  obtain ⟨C, hC⟩ := h1
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx => ?_⟩
  have h2 : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ = ‖x‖ :=
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).norm_map x
  rw [← h2]
  exact hC ⟨x, hx⟩

/-- **Proposition (separately continuous bilinear maps).** Let `X` be a Banach space, let `Y` and
`Z` be normed spaces, and let `b : X × Y → Z` be bilinear. Let `x ↦ b(x, y)` be bounded for each
`y`, and `y ↦ b(x, y)` be bounded for each `x`. Then there is a constant `C` with
`‖b(x, y)‖ ≤ C ‖x‖ ‖y‖`, and `b` is continuous. -/
@[book "prop:omap-bilinear"]
theorem omap_bilinear [CompleteSpace X] {Z : Type w'} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (b : X →ₗ[𝕜] Y →ₗ[𝕜] Z) (h1 : ∀ y, ∃ C, ∀ x, ‖b x y‖ ≤ C * ‖x‖)
    (h2 : ∀ x, ∃ C, ∀ y, ‖b x y‖ ≤ C * ‖y‖) :
    (∃ C, ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) ∧ Continuous fun p : X × Y => b p.1 p.2 := by
  let g : Y → X →L[𝕜] Z := fun y =>
    ((‖y‖ : 𝕜)⁻¹) • (b.flip y).mkContinuousOfExistsBound (h1 y)
  have hg : ∀ x y, ‖y‖ * ‖g y x‖ = ‖b x y‖ := fun x y => by
    change ‖y‖ * ‖((‖y‖ : 𝕜)⁻¹) • b x y‖ = _
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hy)]
  have h3 : ∃ C, ∀ y, ‖g y‖ ≤ C := banach_steinhaus fun x => by
    obtain ⟨C, hC⟩ := h2 x
    refine ⟨max C 0, fun y => ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp [g]
    · refine le_trans ?_ (le_max_left _ _)
      have h4 := hC y
      rw [← hg x y, mul_comm] at h4
      exact le_of_mul_le_mul_right h4 (norm_pos_iff.mpr hy)
  obtain ⟨C, hC⟩ := h3
  have h5 : ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖ := fun x y => by
    rw [← hg x y, mul_comm]
    exact mul_le_mul_of_nonneg_right ((g y).le_of_opNorm_le (hC y) x) (norm_nonneg y)
  exact ⟨⟨C, h5⟩, (b.mkContinuous₂ C h5).continuous₂⟩

/-! ### The open mapping theorem and the bounded inverse theorem -/

/-- **Open mapping theorem.** Let `X` and `Y` be Banach spaces, and let `T ∈ B(X, Y)` be onto.

1. `T` maps each open set of `X` to an open set of `Y`.
2. There is a constant `c` such that each `y ∈ Y` is `T x` for some `x` with
   `‖x‖ ≤ c ‖y‖`. -/
@[book "thm:omap-open-mapping"]
theorem omap_open_mapping [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y)
    (hT : Function.Surjective T) :
    (∀ U : Set X, IsOpen U → IsOpen (T '' U)) ∧ ∃ c : ℝ, ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ c * ‖y‖ := by
  obtain ⟨c, -, hc⟩ := T.exists_preimage_norm_le hT
  exact ⟨T.isOpenMap hT, c, hc⟩

/-- **Bounded inverse theorem.** Let `X` and `Y` be Banach spaces, and let `T ∈ B(X, Y)`.

1. If `T` is a bijection, then `T⁻¹` is bounded.
2. If `T` is one to one and its range is closed, then `T` is bounded below: there is a `c > 0` with
   `‖T x‖ ≥ c ‖x‖` for all `x`. -/
@[book "thm:omap-bounded-inverse"]
theorem omap_bounded_inverse [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    (Function.Bijective T → ∃ S : Y →L[𝕜] X, (∀ x, S (T x) = x) ∧ ∀ y, T (S y) = y) ∧
    (Function.Injective T → IsClosed (range T) → ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖) := by
  constructor
  · intro h
    let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr h.1)
      (LinearMap.range_eq_top.mpr h.2)
    exact ⟨e.symm, e.symm_apply_apply, e.apply_symm_apply⟩
  · intro h1 h2
    obtain ⟨K, hK⟩ := T.antilipschitz_of_injective_of_isClosed_range h1 h2
    refine ⟨((K : ℝ) + 1)⁻¹, by positivity, fun x => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    have h3 := hK.le_mul_dist x 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h3
    linarith [norm_nonneg (T x)]

private theorem omap_equiv_bound [CompleteSpace X] [CompleteSpace Y] (e : X ≃ₗ[𝕜] Y) {C : ℝ}
    (h : ∀ x, ‖e x‖ ≤ C * ‖x‖) : ∃ C', ∀ x, ‖x‖ ≤ C' * ‖e x‖ := by
  have h1 : Continuous e := AddMonoidHomClass.continuous_of_bound e C h
  let f := e.toContinuousLinearEquivOfContinuous h1
  refine ⟨‖(f.symm : Y →L[𝕜] X)‖, fun x => ?_⟩
  have h2 := (f.symm : Y →L[𝕜] X).le_opNorm (f x)
  rwa [ContinuousLinearEquiv.coe_coe, f.symm_apply_apply] at h2

end General

/-- A norm `p` on a vector space `X` is **complete** if each Cauchy sequence for `p` has a limit for
`p`. -/
def OmapCompleteNorm {X : Type v} [AddCommGroup X] [Module 𝕜 X] (p : Seminorm 𝕜 X) : Prop :=
  ∀ u : ℕ → X, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, p (u m - u n) < ε) →
    ∃ x, Tendsto (fun n => p (u n - x)) atTop (𝓝 0)

private theorem omap_complete_of_cauchy {E : Type v} [NormedAddCommGroup E]
    (h : ∀ u : ℕ → E, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε) →
      ∃ x, Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0)) : CompleteSpace E := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨x, hx⟩ := h u fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn => by rw [← dist_eq_norm]; exact hN m hm n hn⟩
  exact ⟨x, tendsto_iff_norm_sub_tendsto_zero.mpr hx⟩

private theorem omap_core {X : Type v} [AddCommGroup X] [Module 𝕜 X] (p : Seminorm 𝕜 X)
    (hp : ∀ x, p x = 0 → x = 0) : @NormedSpace.Core 𝕜 X _ _ _ ⟨p⟩ :=
  let _ : Norm X := ⟨p⟩
  { norm_nonneg := fun x => apply_nonneg p x
    norm_smul := fun c x => map_smul_eq_mul p c x
    norm_triangle := fun x y => map_add_le_add p x y
    norm_eq_zero_iff := fun x => ⟨hp x, fun h => by rw [h]; exact map_zero p⟩ }

/-- **Proposition (two complete norms).** Let `p` and `q` be norms on a vector space `X`, and let
`X` be complete for both. If `q(x) ≤ C p(x)` for all `x`, then the two norms are equivalent.

In Lean: a norm is a seminorm `p` with `p(x) = 0` only for `x = 0`. One half of the equivalence is
the hypothesis `q(x) ≤ C p(x)`, so the statement gives the other half, a bound `p(x) ≤ C' q(x)`. -/
@[book "prop:omap-equivalent-norms"]
theorem omap_equivalent_norms {X : Type v} [AddCommGroup X] [Module 𝕜 X] (p q : Seminorm 𝕜 X)
    (hp : ∀ x, p x = 0 → x = 0) (hq : ∀ x, q x = 0 → x = 0) (hpc : OmapCompleteNorm p)
    (hqc : OmapCompleteNorm q) {C : ℝ} (h : ∀ x, q x ≤ C * p x) :
    ∃ C', ∀ x, p x ≤ C' * q x := by
  have hP := @omap_complete_of_cauchy X
    (@NormedAddCommGroup.ofCore 𝕜 X _ _ _ ⟨p⟩ (omap_core p hp)) hpc
  have hQ := @omap_complete_of_cauchy X
    (@NormedAddCommGroup.ofCore 𝕜 X _ _ _ ⟨q⟩ (omap_core q hq)) hqc
  exact @omap_equiv_bound 𝕜 _ X X
    (@NormedAddCommGroup.ofCore 𝕜 X _ _ _ ⟨p⟩ (omap_core p hp))
    (@NormedSpace.ofCore 𝕜 X _ (@NormedAddCommGroup.ofCore 𝕜 X _ _ _ ⟨p⟩
      (omap_core p hp)).toSeminormedAddCommGroup _ (omap_core p hp))
    (@NormedAddCommGroup.ofCore 𝕜 X _ _ _ ⟨q⟩ (omap_core q hq))
    (@NormedSpace.ofCore 𝕜 X _ (@NormedAddCommGroup.ofCore 𝕜 X _ _ _ ⟨q⟩
      (omap_core q hq)).toSeminormedAddCommGroup _ (omap_core q hq))
    hP hQ (LinearEquiv.refl 𝕜 X) C h

/-! ### Quotients of the space of summable sequences -/

section Quotient

open scoped ENNReal

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem omap_ell1_summable (a : lp (fun _ : ℕ => 𝕜) 1) : Summable fun k => ‖a k‖ := by
  have h := (lp.memℓp a).summable (by simp)
  simpa using h

private theorem omap_ell1_norm (a : lp (fun _ : ℕ => 𝕜) 1) : ‖a‖ = ∑' k, ‖a k‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp

/-- The operator `T a = ∑ a_k x_k` from `ℓ¹` to `X`, for a sequence `(x_k)` in the unit ball. -/
private noncomputable def omapSum [CompleteSpace X] (x : ℕ → X) (hx : ∀ k, ‖x k‖ ≤ 1) :
    lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] X :=
  have h1 : ∀ (a : lp (fun _ : ℕ => 𝕜) 1) k, ‖a k • x k‖ ≤ ‖a k‖ := fun a k => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hx k)
  have h2 : ∀ a : lp (fun _ : ℕ => 𝕜) 1, Summable fun k => a k • x k := fun a =>
    Summable.of_norm_bounded (omap_ell1_summable a) (h1 a)
  LinearMap.mkContinuous
    { toFun := fun a => ∑' k, a k • x k
      map_add' := fun a b => by
        rw [← (h2 a).tsum_add (h2 b)]
        exact tsum_congr fun k => by rw [lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← (h2 a).tsum_const_smul c]
        exact tsum_congr fun k => by rw [lp.coeFn_smul, Pi.smul_apply, smul_assoc] } 1 fun a => by
    rw [one_mul, omap_ell1_norm]
    exact tsum_of_norm_bounded (omap_ell1_summable a).hasSum (h1 a)

private theorem omapSum_apply [CompleteSpace X] (x : ℕ → X) (hx : ∀ k, ‖x k‖ ≤ 1)
    (a : lp (fun _ : ℕ => 𝕜) 1) : omapSum x hx a = ∑' k, a k • x k := rfl

private theorem omapSum_single [CompleteSpace X] (x : ℕ → X) (hx : ∀ k, ‖x k‖ ≤ 1) (k : ℕ)
    (c : 𝕜) : omapSum x hx (lp.single 1 k c) = c • x k := by
  rw [omapSum_apply, tsum_eq_single k]
  · rw [lp.coeFn_single, Pi.single_eq_same]
  · intro j hj
    rw [lp.coeFn_single, Pi.single_eq_of_ne hj, zero_smul]

private theorem omapSum_surjective [CompleteSpace X] (x : ℕ → X) (hx : ∀ k, ‖x k‖ ≤ 1)
    (hd : ∀ y : X, ‖y‖ ≤ 1 → ∀ ε > 0, ∃ k, ‖y - x k‖ < ε) :
    Function.Surjective (omapSum (𝕜 := 𝕜) x hx) := by
  have h1 : ∀ y : X, ∃ k, ‖y - (‖y‖ : 𝕜) • x k‖ ≤ ‖y‖ / 2 := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hyk : (‖y‖ : 𝕜) ≠ 0 := by exact_mod_cast hy0.ne'
    obtain ⟨k, hk⟩ := hd ((‖y‖ : 𝕜)⁻¹ • y) (by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hy0.ne'])
      (1 / 2) (by norm_num)
    refine ⟨k, ?_⟩
    have h2 : y - (‖y‖ : 𝕜) • x k = (‖y‖ : 𝕜) • ((‖y‖ : 𝕜)⁻¹ • y - x k) := by
      rw [smul_sub, smul_inv_smul₀ hyk]
    rw [h2, norm_smul, RCLike.norm_ofReal, abs_norm]
    calc ‖y‖ * ‖(‖y‖ : 𝕜)⁻¹ • y - x k‖ ≤ ‖y‖ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hk.le hy0.le
      _ = ‖y‖ / 2 := by ring
  choose k hk using h1
  intro y
  let z : ℕ → X := fun n => n.rec y fun _ w => w - (‖w‖ : 𝕜) • x (k w)
  have hz : ∀ n, z (n + 1) = z n - (‖z n‖ : 𝕜) • x (k (z n)) := fun n => rfl
  have hzn : ∀ n, ‖z n‖ ≤ ‖y‖ * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => exact (mul_one ‖y‖).ge
    | succ n ih =>
      rw [hz, pow_succ, ← mul_assoc]
      linarith [hk (z n)]
  have hs : Summable fun n : ℕ => ‖y‖ * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  let c : ℕ → lp (fun _ : ℕ => 𝕜) 1 := fun n => lp.single 1 (k (z n)) (‖z n‖ : 𝕜)
  have hc : ∀ n, ‖c n‖ ≤ ‖y‖ * (1 / 2) ^ n := fun n => by
    rw [lp.norm_single (by simp), RCLike.norm_ofReal, abs_norm]
    exact hzn n
  have hcs : Summable c := Summable.of_norm_bounded hs hc
  refine ⟨∑' n, c n, ?_⟩
  have h2 : HasSum (fun n => omapSum x hx (c n)) (omapSum x hx (∑' n, c n)) :=
    hcs.hasSum.mapL (omapSum x hx)
  refine tendsto_nhds_unique h2.tendsto_sum_nat ?_
  have h3 : ∀ n, ∑ i ∈ Finset.range n, omapSum x hx (c i) = y - z n := fun n => by
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact (sub_self y).symm
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hz, omapSum_single]
      abel
  simp only [h3]
  have h4 : Tendsto z atTop (𝓝 0) := squeeze_zero_norm hzn hs.tendsto_atTop_zero
  have h5 := h4.const_sub y
  rwa [sub_zero] at h5

/-- **Proposition (quotients of `ℓ¹`).** Let `X` be a separable Banach space. There is a closed
subspace `M` of `ℓ¹` such that `ℓ¹ / M` is isomorphic to `X`.

In Lean: `BspIsomorphism` is the isomorphism of Chapter 1. The book takes `X ≠ {0}`, and the case
`X = {0}` holds too, with `M = ℓ¹`. -/
@[book "prop:omap-quotient-ell1"]
theorem omap_quotient_ell1 [CompleteSpace X] [TopologicalSpace.SeparableSpace X] :
    ∃ (M : Submodule 𝕜 (lp (fun _ : ℕ => 𝕜) 1)) (_ : IsClosed (M : Set (lp (fun _ : ℕ => 𝕜) 1)))
      (T : (lp (fun _ : ℕ => 𝕜) 1 ⧸ M) →ₗ[𝕜] X), BspIsomorphism T := by
  have : Nonempty (Metric.closedBall (0 : X) 1) := ⟨⟨0, by simp⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall (0 : X) 1)
  let x : ℕ → X := fun k => u k
  have hx : ∀ k, ‖x k‖ ≤ 1 := fun k => mem_closedBall_zero_iff.mp (u k).2
  have hs := omapSum_surjective (𝕜 := 𝕜) x hx fun y hy ε hε => by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu ⟨y, mem_closedBall_zero_iff.mpr hy⟩ ε hε
    exact ⟨k, by rw [← dist_eq_norm]; exact hk⟩
  set T := omapSum (𝕜 := 𝕜) x hx with hT
  have hM : IsClosed (T.ker : Set (lp (fun _ : ℕ => 𝕜) 1)) := T.isClosed_ker
  refine ⟨T.ker, hM, ?_⟩
  let e := LinearMap.quotKerEquivOfSurjective (T : lp (fun _ : ℕ => 𝕜) 1 →ₗ[𝕜] X) hs
  have he : Continuous e := by
    refine (Submodule.isQuotientMap_mkQ _).continuous_iff.mpr ?_
    exact T.continuous
  exact ⟨e, (bspIsomorphism_iff _).mpr ⟨e.toContinuousLinearEquivOfContinuous he, fun _ => rfl⟩⟩

end Quotient

/-! ### The closed graph theorem -/

section ClosedGraph

variable {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Let `X` and `Y` be normed spaces, let `dom T` be a subspace of `X`, and let `T : dom T → Y` be
linear. The graph of `T` is the set of the pairs `(x, T x)` with `x ∈ dom T`. The operator `T` is a
**closed operator** if its graph is closed in `X × Y`. -/
@[book "def:omap-closed-operator"]
def OmapClosedOperator (T : X →ₗ.[𝕜] Y) : Prop :=
  IsClosed {p : X × Y | ∃ x : T.domain, p = ((x : X), T x)}

/-- The closed operators of the book are those of Mathlib. -/
theorem omapClosedOperator_iff (T : X →ₗ.[𝕜] Y) : OmapClosedOperator T ↔ T.IsClosed := by
  have h : {p : X × Y | ∃ x : T.domain, p = ((x : X), T x)} = (T.graph : Set (X × Y)) := by
    ext p
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff']
    exact exists_congr fun x => eq_comm
  rw [OmapClosedOperator, h]
  rfl

/-- **Closed graph theorem.** Let `X` and `Y` be Banach spaces, and let `T : X → Y` be a linear map
on all of `X`. If `T` is a closed operator, then `T` is bounded.

In Lean: `T.toPMap ⊤` is `T` as an operator with the domain `X`. -/
@[book "thm:omap-closed-graph"]
theorem omap_closed_graph [CompleteSpace X] [CompleteSpace Y] (T : X →ₗ[𝕜] Y)
    (hT : OmapClosedOperator (T.toPMap ⊤)) : ∃ C, ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  have h1 : (T.graph : Set (X × Y)) =
      {p : X × Y | ∃ x : (T.toPMap ⊤).domain, p = ((x : X), T.toPMap ⊤ x)} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
    constructor
    · intro h
      exact ⟨⟨p.1, Submodule.mem_top⟩, Prod.ext rfl h⟩
    · rintro ⟨x, rfl⟩
      rfl
  have h2 : Continuous T := T.continuous_of_isClosed_graph (by rw [h1]; exact hT)
  exact ⟨‖(⟨T, h2⟩ : X →L[𝕜] Y)‖, (⟨T, h2⟩ : X →L[𝕜] Y).le_opNorm⟩

/-- **Hellinger-Toeplitz theorem.** A symmetric linear map `T` defined on all of a Hilbert space
`H` is bounded. -/
@[book "thm:omap-hellinger-toeplitz"]
theorem omap_hellinger_toeplitz {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (T : H →ₗ[𝕜] H) (hT : ∀ x y, inner 𝕜 (T x) y = inner 𝕜 x (T y)) :
    ∃ C, ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  have h1 : T.IsSymmetric := hT
  exact ⟨‖(⟨T, h1.continuous⟩ : H →L[𝕜] H)‖, (⟨T, h1.continuous⟩ : H →L[𝕜] H).le_opNorm⟩

/-! ### Complemented subspaces -/

/-- **Theorem (complemented subspaces and projections).** Let `X` be a Banach space.

1. Let `P : X → X` be linear with `P² = P`. If the range and the kernel of `P` are closed, then `P`
   is bounded.
2. A closed subspace `M` of `X` is complemented if and only if it is the range of a bounded
   projection.

In Lean: `BspComplemented` is the definition of Chapter 1. -/
@[book "thm:omap-complemented"]
theorem omap_complemented [CompleteSpace X] :
    (∀ P : X →ₗ[𝕜] X, (∀ x, P (P x) = P x) → IsClosed (range P) →
      IsClosed (P.ker : Set X) → ∃ C, ∀ x, ‖P x‖ ≤ C * ‖x‖) ∧
    ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) →
      (BspComplemented M ↔ ∃ P : X →L[𝕜] X, (∀ x, P (P x) = P x) ∧ range P = M) := by
  constructor
  · intro P hP hr hk
    have h1 : Continuous P := P.continuous_of_seq_closed_graph fun u x y hu hv => by
      have h2 : y ∈ range P := hr.mem_of_tendsto hv (Eventually.of_forall fun n => ⟨u n, rfl⟩)
      have h3 : x - y ∈ (P.ker : Set X) := by
        refine hk.mem_of_tendsto (hu.sub hv) (Eventually.of_forall fun n => ?_)
        change P (u n - P (u n)) = 0
        rw [map_sub, hP, sub_self]
      obtain ⟨z, rfl⟩ := h2
      have h4 : P (x - P z) = 0 := h3
      rw [map_sub, hP, sub_eq_zero] at h4
      exact h4.symm
    exact ⟨‖(⟨P, h1⟩ : X →L[𝕜] X)‖, (⟨P, h1⟩ : X →L[𝕜] X).le_opNorm⟩
  · intro M hM
    rw [bspComplemented_iff]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨M.subtypeL ∘L f, fun x => ?_, ?_⟩
      · change ((f (f x : X) : M) : X) = f x
        rw [hf]
      · ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact (f y).2
        · intro hx
          exact ⟨x, congrArg Subtype.val (hf ⟨x, hx⟩)⟩
    · rintro ⟨P, hP, hr⟩
      have h1 : ∀ x, P x ∈ M := fun x => by
        have h2 : P x ∈ range P := ⟨x, rfl⟩
        rwa [hr] at h2
      refine ⟨P.codRestrict M h1, fun x => ?_⟩
      have h3 : (x : X) ∈ range P := by
        rw [hr]
        exact x.2
      obtain ⟨z, hz⟩ := h3
      refine Subtype.ext ?_
      change P x = x
      rw [← hz, hP]

end ClosedGraph

/-! ### The inverse function theorem -/

/-- **Corollary (inverse function theorem with a bijective derivative).** Let `X` and `Y` be Banach
spaces, let `U ⊆ X` be open, let `f : U → Y` be `C¹`, and let `a ∈ U`. If `Df(a)` is a bijection of
`X` onto `Y`, then `f` has a `C¹` local inverse at `a`: there are open sets `U₀ ∋ a` and
`V₀ ∋ f(a)` and a `C¹` map `g : V₀ → U₀` such that `f` maps `U₀ ⊆ U` bijectively onto `V₀` with
the inverse `g`.

In Lean: the scalars are real, and the maps `f` and `g` are defined on the whole spaces. Only their
values on `U` and `V₀` are used. -/
@[book "cor:omap-inverse-function"]
theorem omap_inverse_function {X : Type v} {Y : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] {f : X → Y}
    {U : Set X} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {a : X} (ha : a ∈ U)
    (hb : Function.Bijective (fderiv ℝ f a)) :
    ∃ (g : Y → X) (U₀ : Set X) (V₀ : Set Y), IsOpen U₀ ∧ a ∈ U₀ ∧ U₀ ⊆ U ∧ IsOpen V₀ ∧
      f a ∈ V₀ ∧ BijOn f U₀ V₀ ∧ MapsTo g V₀ U₀ ∧ InvOn g f U₀ V₀ ∧ ContDiffOn ℝ 1 g V₀ := by
  have hfa : ∀ x ∈ U, ContDiffAt ℝ 1 f x := fun x hx => hf.contDiffAt (hU.mem_nhds hx)
  have hd : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hfa x hx).differentiableAt one_ne_zero).hasFDerivAt
  let f' : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective (fderiv ℝ f a)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hf' : (f' : X →L[ℝ] Y) = fderiv ℝ f a := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have h1 : HasFDerivAt f (f' : X →L[ℝ] Y) a := by
    rw [hf']
    exact hd a ha
  let W : Set X := U ∩ fderiv ℝ f ⁻¹' range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y)
  have hW : IsOpen W :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have haW : a ∈ W := ⟨ha, f', hf'⟩
  let e := ((hfa a ha).toOpenPartialHomeomorph f h1 one_ne_zero).restrOpen W hW
  have hes : e.source ⊆ W := fun x hx => hx.2
  have hae : a ∈ e.source :=
    ⟨(hfa a ha).mem_toOpenPartialHomeomorph_source h1 one_ne_zero, haW⟩
  refine ⟨e.symm, e.source, e.target, e.open_source, hae, fun x hx => (hes hx).1, e.open_target,
    e.map_source hae, e.bijOn, e.mapsTo_symm, e.invOn, fun y hy => ?_⟩
  have h2 := hes (e.map_target hy)
  obtain ⟨k, hk⟩ := h2.2
  refine (e.contDiffAt_symm (f₀' := k) hy ?_ (hfa _ h2.1)).contDiffWithinAt
  rw [hk]
  exact hd _ h2.1

/-! ### Difference quotients on the polynomials -/

section Polynomials

open Polynomial

/-- The space of the real polynomials with the norm `max_{[0,1]} |p|`, as a subspace of
`C[0, 1]`. -/
noncomputable def omapPolys : Submodule ℝ C(Icc (0 : ℝ) 1, ℝ) :=
  (polynomialFunctions (Icc (0 : ℝ) 1)).toSubmodule

/-- The polynomial `p` as an element of the space of the polynomials on `[0, 1]`. -/
noncomputable def omapPoly (p : ℝ[X]) : omapPolys :=
  ⟨p.toContinuousMapOn (Icc (0 : ℝ) 1), p, by simp⟩

private theorem omapPoly_apply (p : ℝ[X]) (x : Icc (0 : ℝ) 1) :
    (omapPoly p : C(Icc (0 : ℝ) 1, ℝ)) x = p.eval (x : ℝ) := rfl

private theorem omapPoly_surjective (f : omapPolys) : ∃ p, omapPoly p = f := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨p, -, hp⟩ := hf
  exact ⟨p, Subtype.ext hp⟩

/-- The point `1/k` of `[0, 1]`. -/
noncomputable def omapPt (k : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨1 / k, by positivity, by rw [one_div]; exact Nat.cast_inv_le_one k⟩

/-- The functional `T_k p = k (p(1/k) - p(0))` on the space of the polynomials. -/
noncomputable def omapQuot (k : ℕ) : omapPolys →L[ℝ] ℝ :=
  ((k : ℝ) • (ContinuousMap.evalCLM ℝ (omapPt k) -
    ContinuousMap.evalCLM ℝ (⟨0, by simp⟩ : Icc (0 : ℝ) 1))) ∘L omapPolys.subtypeL

private theorem omapQuot_apply (k : ℕ) (p : ℝ[X]) :
    omapQuot k (omapPoly p) = k * (p.eval (1 / (k : ℝ)) - p.eval 0) := rfl

private theorem omapPoly_norm_le (p : ℝ[X]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x| ≤ C) : ‖omapPoly p‖ ≤ C :=
  (ContinuousMap.norm_le _ hC).mpr fun x => h x x.2

private theorem omapPoly_le_norm (p : ℝ[X]) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |p.eval x| ≤ ‖omapPoly p‖ :=
  (omapPoly p : C(Icc (0 : ℝ) 1, ℝ)).norm_coe_le_norm ⟨x, hx⟩

/-- **Proposition (difference quotients on the polynomials).** Let `P` be the space of the real
polynomials with the norm `max_{[0,1]} |p|`, and let `T_k p = k (p(1/k) - p(0))` for `k ≥ 1`.

1. Each `T_k` is a bounded functional on `P`, with `k ≤ ‖T_k‖ ≤ 2k`.
2. For each `p ∈ P`, `T_k p → p'(0)`. So `sup_k |T_k p| < ∞`.
3. The space `P` is not complete.

In Lean: `omapPolys` is the space `P`, `omapPoly p` is `p` as an element of it, and `omapQuot k` is
`T_k`. -/
@[book "prop:omap-polynomials"]
theorem omap_polynomials :
    (∀ k : ℕ, 1 ≤ k → (∀ p : ℝ[X], omapQuot k (omapPoly p) =
      k * (p.eval (1 / (k : ℝ)) - p.eval 0)) ∧ (k : ℝ) ≤ ‖omapQuot k‖ ∧ ‖omapQuot k‖ ≤ 2 * k) ∧
    (∀ p : ℝ[X], Tendsto (fun k => omapQuot k (omapPoly p)) atTop (𝓝 (p.derivative.eval 0)) ∧
      ∃ C, ∀ k, |omapQuot k (omapPoly p)| ≤ C) ∧
    ¬CompleteSpace omapPolys := by
  have h1 : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ‖omapQuot k‖ := fun k hk => by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hk1
    have hk3 : 0 < 1 / (k : ℝ) := by positivity
    have h2 : ∀ N : ℕ, (k : ℝ) * (1 - (1 - 1 / (k : ℝ)) ^ N) ≤ ‖omapQuot k‖ := fun N => by
      have h3 : ‖omapPoly ((1 - X) ^ N)‖ ≤ 1 := by
        refine omapPoly_norm_le _ zero_le_one fun x hx => ?_
        rw [eval_pow, eval_sub, eval_one, eval_X, abs_pow]
        refine pow_le_one₀ (abs_nonneg _) ?_
        rw [abs_of_nonneg (by linarith [hx.2])]
        linarith [hx.1]
      have h4 := (omapQuot k).le_of_opNorm_le_of_le le_rfl h3
      rw [omapQuot_apply, mul_one, Real.norm_eq_abs] at h4
      have h5 := neg_abs_le ((k : ℝ) * (((1 - X : ℝ[X]) ^ N).eval (1 / (k : ℝ)) -
        ((1 - X : ℝ[X]) ^ N).eval 0))
      simp only [eval_pow, eval_sub, eval_one, eval_X, sub_zero, one_pow] at h4 h5
      linarith
    have h3 : Tendsto (fun N : ℕ => (k : ℝ) * (1 - (1 - 1 / (k : ℝ)) ^ N)) atTop
        (𝓝 (k * (1 - 0))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_sub 1).const_mul _
    rw [sub_zero, mul_one] at h3
    exact le_of_tendsto' h3 h2
  have h2 : ∀ p : ℝ[X],
      Tendsto (fun k => omapQuot k (omapPoly p)) atTop (𝓝 (p.derivative.eval 0)) := fun p => by
    have h3 : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with k hk
      have h4 : (0 : ℝ) < k := by exact_mod_cast hk
      exact (one_div_pos.mpr h4).ne'
    refine ((hasDerivAt_iff_tendsto_slope.mp (p.hasDerivAt 0)).comp h3).congr fun k => ?_
    rw [Function.comp_apply, slope_def_field, sub_zero, omapQuot_apply, div_div_eq_mul_div,
      div_one, mul_comm]
  have h3 : ∀ p : ℝ[X], ∃ C, ∀ k, |omapQuot k (omapPoly p)| ≤ C := fun p =>
    omap_bounded_of_tendsto (h2 p)
  refine ⟨fun k hk => ⟨omapQuot_apply k, h1 k hk, ?_⟩, fun p => ⟨h2 p, h3 p⟩, fun hc => ?_⟩
  · refine (omapQuot k).opNorm_le_bound (by positivity) fun f => ?_
    obtain ⟨p, rfl⟩ := omapPoly_surjective f
    rw [omapQuot_apply, Real.norm_eq_abs, abs_mul, Nat.abs_cast, mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    have h4 := omapPoly_le_norm p (omapPt k).2
    have h5 := omapPoly_le_norm p (x := 0) (by simp)
    have h6 := abs_sub (p.eval (1 / (k : ℝ))) (p.eval 0)
    change |p.eval (1 / (k : ℝ))| ≤ _ at h4
    linarith
  · obtain ⟨C, hC⟩ := banach_steinhaus (g := omapQuot) fun f => by
      obtain ⟨p, rfl⟩ := omapPoly_surjective f
      exact h3 p
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h4 := h1 (n + 1) (by omega)
    have h5 := hC (n + 1)
    push_cast at h4
    linarith

end Polynomials

/-! ### Quadrature rules -/

section Quadrature

open Polynomial

/-- A **quadrature rule** on `[0, 1]`: the nodes `x_0 < ⋯ < x_m` in `[0, 1]` and the real weights
`w_0, …, w_m`. -/
structure OmapRule where
  /-- The index of the last node. -/
  m : ℕ
  /-- The nodes. -/
  node : Fin (m + 1) → ℝ
  /-- The weights. -/
  weight : Fin (m + 1) → ℝ
  strictMono : StrictMono node
  mem : ∀ j, node j ∈ Icc (0 : ℝ) 1

/-- The value `Q f = ∑_j w_j f(x_j)` of the rule `Q`. -/
noncomputable def OmapRule.sum (Q : OmapRule) (f : ℝ → ℝ) : ℝ := ∑ j, Q.weight j * f (Q.node j)

/-- The rule as a bounded functional on `C[0, 1]`. -/
private noncomputable def omapRuleL (Q : OmapRule) : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  ∑ j, Q.weight j • ContinuousMap.evalCLM ℝ (⟨Q.node j, Q.mem j⟩ : Icc (0 : ℝ) 1)

private theorem omapRuleL_apply (Q : OmapRule) (f : C(Icc (0 : ℝ) 1, ℝ)) :
    omapRuleL Q f = ∑ j, Q.weight j * f ⟨Q.node j, Q.mem j⟩ := by
  simp [omapRuleL]

private theorem omapRule_weight_le (Q : OmapRule) : ∑ j, |Q.weight j| ≤ ‖omapRuleL Q‖ := by
  let x : Fin (Q.m + 1) → Icc (0 : ℝ) 1 := fun j => ⟨Q.node j, Q.mem j⟩
  have hx : Function.Injective x := fun i j h =>
    Q.strictMono.injective (congrArg Subtype.val h)
  let e := Equiv.ofInjective x hx
  have hfin : Finite (range x) := Finite.of_equiv _ e
  let f : C(range x, ℝ) :=
    ⟨fun y => (SignType.sign (Q.weight (e.symm y)) : ℝ), continuous_of_discreteTopology⟩
  have hf : ∀ y, f y ∈ Icc (-1 : ℝ) 1 := fun y => by
    change (SignType.sign (Q.weight (e.symm y)) : ℝ) ∈ Icc (-1 : ℝ) 1
    rcases lt_trichotomy (Q.weight (e.symm y)) 0 with h | h | h
    · rw [sign_neg h]; norm_num
    · rw [h, sign_zero]; norm_num
    · rw [sign_pos h]; norm_num
  obtain ⟨g, hg, hgf⟩ := f.exists_restrict_eq_forall_mem_of_closed hf ⟨0, by norm_num⟩
    (toFinite (range x)).isClosed
  have h1 : ∀ j, g (x j) = (SignType.sign (Q.weight j) : ℝ) := fun j => by
    have h2 := congrArg (fun k : C(range x, ℝ) => k (e j)) hgf
    have h3 : f (e j) = (SignType.sign (Q.weight j) : ℝ) := by
      change (SignType.sign (Q.weight (e.symm (e j))) : ℝ) = _
      rw [e.symm_apply_apply]
    exact h2.trans h3
  have h2 : ‖g‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun y => abs_le.mpr (hg y)
  have h3 := (omapRuleL Q).le_of_opNorm_le_of_le le_rfl h2
  rw [mul_one, omapRuleL_apply] at h3
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = Q.weight j * g (x j)
  rw [h1, self_mul_sign]

/-- **Pólya's theorem.** A sequence of rules `Q_n` converges if `Q_n f → ∫_0^1 f` for each
continuous function `f` on `[0, 1]`. The rules `Q_n` converge if and only if

1. `sup_n ∑_j |w_{n,j}| < ∞`, and
2. `Q_n p → ∫_0^1 p` for each polynomial `p`. -/
@[book "prop:omap-quadrature"]
theorem omap_quadrature (Q : ℕ → OmapRule) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      Tendsto (fun n => (Q n).sum f) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x))) ↔
    (∃ C, ∀ n, ∑ j, |(Q n).weight j| ≤ C) ∧
      ∀ p : ℝ[X], Tendsto (fun n => (Q n).sum fun x => p.eval x) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, p.eval x)) := by
  constructor
  · intro h
    refine ⟨?_, fun p => h _ p.continuous.continuousOn⟩
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => omapRuleL (Q n)) fun f => by
      have h1 : Continuous (IccExtend (zero_le_one' ℝ) f) := f.continuous.Icc_extend'
      obtain ⟨C, hC⟩ := omap_bounded_of_tendsto (h _ h1.continuousOn)
      refine ⟨C, fun n => le_trans (le_of_eq ?_) (hC n)⟩
      rw [omapRuleL_apply, OmapRule.sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [IccExtend_of_mem _ _ ((Q n).mem j)]
    exact ⟨C, fun n => (omapRule_weight_le (Q n)).trans (hC n)⟩
  · rintro ⟨⟨C, hC⟩, hp⟩ f hf
    have hC0 : 0 ≤ C := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hC 0)
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hδ : 0 < ε / (2 * (C + 2)) := by positivity
    obtain ⟨p, hpf⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf _ hδ
    set δ := ε / (2 * (C + 2)) with hδe
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hp p) (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : |(Q n).sum f - (Q n).sum fun x => p.eval x| ≤ C * δ := by
      rw [OmapRule.sum, OmapRule.sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (le_of_eq_of_le (Finset.sum_mul _ _ δ).symm (mul_le_mul_of_nonneg_right (hC n) hδ.le))
      rw [← mul_sub, abs_mul, abs_sub_comm (f _)]
      exact mul_le_mul_of_nonneg_left (hpf _ ((Q n).mem j)).le (abs_nonneg _)
    have h2 : |(∫ x in (0 : ℝ)..1, p.eval x) - ∫ x in (0 : ℝ)..1, f x| ≤ δ := by
      have hfi : IntervalIntegrable f MeasureTheory.volume 0 1 :=
        ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
      rw [← intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _) hfi]
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun x => p.eval x - f x) (C := δ) fun x hx => by
          rw [uIoc_of_le zero_le_one] at hx
          exact (hpf x ⟨hx.1.le, hx.2⟩).le
      rwa [sub_zero, abs_one, mul_one] at h3
    have h3 := hN n hn
    rw [Real.dist_eq] at h3 ⊢
    have h4 : C * δ + δ < ε / 2 := by
      have h5 : (C + 2) * δ = ε / 2 := by
        rw [hδe]
        field_simp
      linarith
    have h5 := abs_sub_le ((Q n).sum f) ((Q n).sum fun x => p.eval x) (∫ x in (0 : ℝ)..1, f x)
    have h6 := abs_sub_le ((Q n).sum fun x => p.eval x) (∫ x in (0 : ℝ)..1, p.eval x)
      (∫ x in (0 : ℝ)..1, f x)
    linarith

end Quadrature

/-! ### The derivative as a closed operator -/

section Derivative

open Polynomial

/-- The pairs `(f, g)` of continuous functions on `[0, 1]` with `f' = g` on `[0, 1]`. -/
noncomputable def omapDerivGraph :
    Submodule ℝ (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) where
  carrier := {p | ∀ t : Icc (0 : ℝ) 1,
    HasDerivWithinAt (IccExtend zero_le_one p.1) (p.2 t) (Icc 0 1) t}
  zero_mem' := fun _ => hasDerivWithinAt_const _ _ _
  add_mem' := fun {_ _} hp hq t => (hp t).add (hq t)
  smul_mem' := fun c _ hp t => (hp t).const_mul c

/-- The operator `D f = f'` from `C[0, 1]` to `C[0, 1]` with the domain `C¹[0, 1]`. -/
noncomputable def omapDeriv : C(Icc (0 : ℝ) 1, ℝ) →ₗ.[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  omapDerivGraph.toLinearPMap

/-- The primitive `t ↦ ∫_0^t g` of a continuous function on `[0, 1]`. -/
private noncomputable def omapPrim (g : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t => ∫ s in (0 : ℝ)..t, IccExtend zero_le_one g s,
    (intervalIntegral.continuous_primitive
      (fun _ _ => (g.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable _ _) _).comp
      continuous_subtype_val⟩

private theorem omapPrim_apply (g : C(Icc (0 : ℝ) 1, ℝ)) (t : Icc (0 : ℝ) 1) :
    omapPrim g t = ∫ s in (0 : ℝ)..t, IccExtend zero_le_one g s := rfl

private theorem omapPrim_continuous : Continuous omapPrim := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun q : (C(Icc (0 : ℝ) 1, ℝ) × Icc (0 : ℝ) 1) × ℝ =>
      q.1.1 (projIcc (0 : ℝ) 1 zero_le_one q.2) := by
    have h2 : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (q : C(Icc (0 : ℝ) 1, ℝ) × Icc (0 : ℝ) 1) (s : ℝ) =>
      q.1 (projIcc (0 : ℝ) 1 zero_le_one s)) h1
    (continuous_subtype_val.comp continuous_snd)

private theorem omap_mem_derivGraph {f g : C(Icc (0 : ℝ) 1, ℝ)} :
    (f, g) ∈ omapDerivGraph ↔ ∀ t, f t - f ⟨0, by simp⟩ = omapPrim g t := by
  have hg : Continuous (IccExtend (zero_le_one' ℝ) g) := g.continuous.Icc_extend'
  have hf : Continuous (IccExtend (zero_le_one' ℝ) f) := f.continuous.Icc_extend'
  have hF : ∀ t : Icc (0 : ℝ) 1, IccExtend (zero_le_one' ℝ) f t = f t := fun t =>
    IccExtend_val _ _ t
  have hG : ∀ t : Icc (0 : ℝ) 1, IccExtend (zero_le_one' ℝ) g t = g t := fun t =>
    IccExtend_val _ _ t
  constructor
  · intro h t
    rw [omapPrim_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
      hf.continuousOn (fun s hs => ?_) (hg.intervalIntegrable _ _), hF]
    · exact congrArg _ (IccExtend_of_mem zero_le_one f (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)).symm
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le t.2.2⟩
      have h1 := h ⟨s, Ioo_subset_Icc_self hs'⟩
      rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs')]
      exact h1.hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  · intro h t
    have h1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, IccExtend (zero_le_one' ℝ) g s) (g t) t := by
      have h2 := hg.integral_hasStrictDerivAt 0 (t : ℝ)
      rw [hG] at h2
      exact h2.hasDerivAt
    refine ((h1.add_const (f ⟨0, by simp⟩)).hasDerivWithinAt (s := Icc 0 1)).congr
      (fun x hx => ?_) ?_
    · rw [IccExtend_of_mem _ _ hx]
      have h2 := h ⟨x, hx⟩
      rw [omapPrim_apply] at h2
      linarith
    · rw [hF]
      have h2 := h t
      rw [omapPrim_apply] at h2
      linarith

private theorem omap_derivGraph_single (p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))
    (hp : p ∈ omapDerivGraph) (h0 : p.1 = 0) : p.2 = 0 := by
  ext t
  have h1 := hp t
  have h2 : IccExtend (zero_le_one' ℝ) p.1 = fun _ => (0 : ℝ) := by
    rw [h0]
    rfl
  rw [h2] at h1
  exact (uniqueDiffOn_Icc zero_lt_one t t.2).eq_deriv _ h1 (hasDerivWithinAt_const _ _ _)

private theorem omapDeriv_graph : omapDeriv.graph = omapDerivGraph :=
  Submodule.toLinearPMap_graph_eq _ omap_derivGraph_single

/-- The pairs `(f, D f)` are the pairs `(f, g)` of continuous functions with `f' = g`. -/
theorem omapDeriv_iff (f g : C(Icc (0 : ℝ) 1, ℝ)) :
    (∃ h : f ∈ omapDeriv.domain, omapDeriv ⟨f, h⟩ = g) ↔
      ∀ t : Icc (0 : ℝ) 1, HasDerivWithinAt (IccExtend zero_le_one f) (g t) (Icc 0 1) t := by
  have h1 : (f, g) ∈ omapDeriv.graph ↔ (f, g) ∈ omapDerivGraph := by rw [omapDeriv_graph]
  refine Iff.trans ?_ h1
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨h, h2⟩
    exact ⟨⟨f, h⟩, rfl, h2⟩
  · rintro ⟨⟨y, hy⟩, h2, h3⟩
    have h4 : y = f := h2
    subst h4
    exact ⟨hy, h3⟩

private theorem omap_poly_mem_derivGraph (p : ℝ[X]) :
    ((omapPoly p : C(Icc (0 : ℝ) 1, ℝ)), (omapPoly p.derivative : C(Icc (0 : ℝ) 1, ℝ))) ∈
      omapDerivGraph := fun t => by
  refine (p.hasDerivAt (t : ℝ)).hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · exact IccExtend_of_mem _ _ hx
  · exact IccExtend_val _ _ t

private theorem omap_poly_prim (p : ℝ[X]) :
    ∃ q : ℝ[X], q.derivative = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, ha0⟩ := hp
    obtain ⟨b, hb, hb0⟩ := hq
    exact ⟨a + b, by rw [derivative_add, ha, hb], by rw [eval_add, ha0, hb0, add_zero]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_, ?_⟩
    · rw [derivative_monomial, Nat.add_sub_cancel]
      congr 1
      have h : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    · rw [eval_monomial, zero_pow (Nat.succ_ne_zero n), mul_zero]

/-- **Proposition (the derivative is closed).** Let `D f = f'` with `dom D = C¹[0, 1]`, as an
operator from `C[0, 1]` to `C[0, 1]`, both with the max norm.

1. `D` is a closed operator.
2. `D` is not a bounded operator.
3. The restriction of `D` to the polynomials is not a closed operator.

In Lean: `omapDeriv` is `D`, the lemma `omapDeriv_iff` describes its graph, and `omapPolys` is the
space of the polynomials on `[0, 1]`. -/
@[book "prop:omap-derivative-closed"]
theorem omap_derivative_closed :
    OmapClosedOperator omapDeriv ∧
    (¬∃ C, ∀ f : omapDeriv.domain, ‖omapDeriv f‖ ≤ C * ‖f‖) ∧
    ¬OmapClosedOperator (omapDeriv.domRestrict omapPolys) := by
  have hmem : ∀ p : ℝ[X], ∃ h : (omapPoly p : C(Icc (0 : ℝ) 1, ℝ)) ∈ omapDeriv.domain,
      omapDeriv ⟨_, h⟩ = omapPoly p.derivative := fun p =>
    (omapDeriv_iff _ _).mpr (omap_poly_mem_derivGraph p)
  refine ⟨?_, ?_, fun hcl => ?_⟩
  · rw [omapClosedOperator_iff, LinearPMap.IsClosed, omapDeriv_graph]
    have h1 : (omapDerivGraph : Set (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) =
        ⋂ t : Icc (0 : ℝ) 1, {p | p.1 t - p.1 ⟨0, by simp⟩ = omapPrim p.2 t} := by
      ext ⟨f, g⟩
      rw [mem_iInter]
      exact omap_mem_derivGraph
    rw [h1]
    refine isClosed_iInter fun t => isClosed_eq ?_ ?_
    · exact ((continuous_eval_const t).comp continuous_fst).sub
        ((continuous_eval_const _).comp continuous_fst)
    · exact (continuous_eval_const t).comp (omapPrim_continuous.comp continuous_snd)
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    obtain ⟨h, h1⟩ := hmem (X ^ (n + 1))
    have h2 := hC ⟨_, h⟩
    rw [h1] at h2
    have h3 : ‖omapPoly (X ^ (n + 1))‖ ≤ 1 := omapPoly_norm_le _ zero_le_one fun x hx => by
      rw [eval_pow, eval_X, abs_pow, abs_of_nonneg hx.1]
      exact pow_le_one₀ hx.1 hx.2
    have h4 := omapPoly_le_norm (X ^ (n + 1)).derivative (x := 1) (by simp)
    have he : eval 1 (X ^ (n + 1) : ℝ[X]).derivative = (n : ℝ) + 1 := by simp
    rw [he] at h4
    have h5 := le_abs_self ((n : ℝ) + 1)
    have h6 : ‖omapPoly (X ^ (n + 1)).derivative‖ ≤ C * ‖omapPoly (X ^ (n + 1))‖ := h2
    have h7 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h8 := norm_nonneg (omapPoly (X ^ (n + 1)))
    have h9 := (mul_le_mul_of_nonneg_right hn.le h8).trans (mul_le_of_le_one_right h7 h3)
    linarith
  · let A : Set C(Icc (0 : ℝ) 1, ℝ) := (fun g => (omapPrim g, g)) ⁻¹'
      {p | ∃ x : (omapDeriv.domRestrict omapPolys).domain,
        p = ((x : C(Icc (0 : ℝ) 1, ℝ)), omapDeriv.domRestrict omapPolys x)}
    have hA : IsClosed A := hcl.preimage (omapPrim_continuous.prodMk continuous_id)
    have h1 : (omapPolys : Set C(Icc (0 : ℝ) 1, ℝ)) ⊆ A := fun g hg => by
      obtain ⟨p, hp⟩ := omapPoly_surjective ⟨g, hg⟩
      obtain ⟨q, hq, hq0⟩ := omap_poly_prim p
      obtain ⟨h, h2⟩ := hmem q
      have hpg : (omapPoly p : C(Icc (0 : ℝ) 1, ℝ)) = g := congrArg Subtype.val hp
      have h3 : omapPrim g = omapPoly q := by
        ext t
        have h4 := omap_mem_derivGraph.mp (omap_poly_mem_derivGraph q) t
        rw [hq, hpg, omapPoly_apply, omapPoly_apply, hq0, sub_zero] at h4
        exact h4.symm
      refine ⟨⟨omapPoly q, (omapPoly q).2, h⟩, Prod.ext h3 ?_⟩
      change g = omapDeriv ⟨_, h⟩
      rw [h2, hq, hpg]
    have h2 : ∀ g, g ∈ A := fun g => by
      have h3 : g ∈ (polynomialFunctions (Icc (0 : ℝ) 1)).topologicalClosure := by
        rw [polynomialFunctions_closure_eq_top]
        trivial
      exact closure_minimal h1 hA h3
    have h3 : ∀ g, g ∈ omapPolys := fun g => by
      obtain ⟨⟨f, hf1, hf2⟩, hf⟩ := h2 g
      obtain ⟨q, hq⟩ := omapPoly_surjective ⟨f, hf1⟩
      obtain ⟨h, h4⟩ := hmem q
      have hqf : (omapPoly q : C(Icc (0 : ℝ) 1, ℝ)) = f := congrArg Subtype.val hq
      have h5 : g = omapDeriv ⟨f, hf2⟩ := congrArg Prod.snd hf
      have h6 : omapDeriv ⟨f, hf2⟩ = omapPoly q.derivative := by
        rw [← h4]
        congr 1
        exact Subtype.ext hqf.symm
      rw [h5, h6]
      exact (omapPoly q.derivative).2
    refine omap_polynomials.2.2 ?_
    have h4 : (omapPolys : Set C(Icc (0 : ℝ) 1, ℝ)) = univ := eq_univ_of_forall h3
    have h5 : IsClosed (omapPolys : Set C(Icc (0 : ℝ) 1, ℝ)) := by
      rw [h4]
      exact isClosed_univ
    exact h5.completeSpace_coe

end Derivative

/-! ### The Fourier coefficients of an integrable function -/

section Fourier

open MeasureTheory
open scoped ENNReal

/-- The Lebesgue measure of the interval `[-π, π]`. -/
noncomputable abbrev omapVol : Measure ℝ :=
  (volume : Measure ℝ).restrict (Icc (-Real.pi) Real.pi)

private theorem omap_neg_pi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private theorem omap_integral {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ t, g t ∂omapVol = ∫ t in (-Real.pi)..Real.pi, g t := by
  rw [intervalIntegral.integral_of_le omap_neg_pi_le, integral_Icc_eq_integral_Ioc]

/-- The functions `1, cos t, sin t, cos 2t, sin 2t, …` in this order. -/
private noncomputable def omapTrig (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 ∨ n % 2 = 1 then Real.cos (((n + 1) / 2 : ℕ) * t) else Real.sin (((n + 1) / 2 : ℕ) * t)

private theorem omapTrig_zero (t : ℝ) : omapTrig 0 t = 1 := by simp [omapTrig]

private theorem omapTrig_cos (k : ℕ) (t : ℝ) : omapTrig (2 * k + 1) t = Real.cos ((k + 1) * t) := by
  have h : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [omapTrig, ite_eq_left (Or.inr (by omega)), h]
  push_cast
  rfl

private theorem omapTrig_sin (k : ℕ) (t : ℝ) : omapTrig (2 * k + 2) t = Real.sin ((k + 1) * t) := by
  have h : (2 * k + 2 + 1) / 2 = k + 1 := by omega
  rw [omapTrig, ite_eq_right (by omega), h]
  push_cast
  rfl

private theorem omapTrig_continuous (n : ℕ) : Continuous (omapTrig n) := by
  unfold omapTrig
  split_ifs <;> fun_prop

private theorem omapTrig_le (n : ℕ) (t : ℝ) : ‖omapTrig n t‖ ≤ 1 := by
  unfold omapTrig
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

private theorem omap_mul_integrable (f : Lp ℝ 1 omapVol) {g : ℝ → ℝ} (hg : Continuous g)
    (h1 : ∀ t, ‖g t‖ ≤ 1) : Integrable (fun t => f t * g t) omapVol :=
  (L1.integrable_coeFn f).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall h1)

private theorem omap_cos_integrable (f : Lp ℝ 1 omapVol) (a : ℝ) :
    Integrable (fun t => f t * Real.cos (a * t)) omapVol :=
  omap_mul_integrable f (by fun_prop) fun _ => Real.abs_cos_le_one _

private theorem omap_sin_integrable (f : Lp ℝ 1 omapVol) (a : ℝ) :
    Integrable (fun t => f t * Real.sin (a * t)) omapVol :=
  omap_mul_integrable f (by fun_prop) fun _ => Real.abs_sin_le_one _

private theorem omap_integral_le (f : Lp ℝ 1 omapVol) {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Icc (-Real.pi) Real.pi, ‖g t‖ ≤ C) : |∫ t, f t * g t ∂omapVol| ≤ C * ‖f‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _)
    ((L1.integrable_coeFn f).norm.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change |f t * g t| ≤ C * ‖f t‖
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg t ht) (abs_nonneg _)

/-- The integral of `f cos (a t)` times `1` plus the integral of `f sin (a t)` times `c`, over the
complex numbers. -/
private theorem omap_integral_combine (f : Lp ℝ 1 omapVol) (a : ℝ) (c : ℂ) :
    ∫ t, (((f t * Real.cos (a * t) : ℝ) : ℂ) + c * ((f t * Real.sin (a * t) : ℝ) : ℂ)) ∂omapVol =
      ((∫ t, f t * Real.cos (a * t) ∂omapVol : ℝ) : ℂ) +
        c * ((∫ t, f t * Real.sin (a * t) ∂omapVol : ℝ) : ℂ) := by
  have h1 : Integrable (fun t => ((f t * Real.cos (a * t) : ℝ) : ℂ)) omapVol :=
    (omap_cos_integrable f a).ofReal (𝕜 := ℂ)
  have h2 : Integrable (fun t => ((f t * Real.sin (a * t) : ℝ) : ℂ)) omapVol :=
    (omap_sin_integrable f a).ofReal (𝕜 := ℂ)
  refine (integral_add h1 (h2.const_mul c)).trans ?_
  rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

/-- The Riemann-Lebesgue lemma, for the cosine and the sine coefficients. -/
private theorem omap_riemann_lebesgue (f : Lp ℝ 1 omapVol) :
    Tendsto (fun k : ℕ => ∫ t, f t * Real.cos (k * t) ∂omapVol) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => ∫ t, f t * Real.sin (k * t) ∂omapVol) atTop (𝓝 0) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let g : ℝ → ℂ := indicator (Icc (-Real.pi) Real.pi) fun t => ((f t : ℝ) : ℂ)
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop.atTop_div_const hpi).mono_right atTop_le_cocompact
  have h2 := (Real.tendsto_integral_exp_smul_cocompact g).comp h1
  have h3 : ∀ k : ℕ, ∫ v : ℝ, Real.fourierChar (-(v * ((k : ℝ) / (2 * Real.pi)))) • g v =
      ((∫ t, f t * Real.cos (k * t) ∂omapVol : ℝ) : ℂ) +
        -Complex.I * ((∫ t, f t * Real.sin (k * t) ∂omapVol : ℝ) : ℂ) := fun k => by
    have h4 : ∀ v : ℝ, Real.fourierChar (-(v * ((k : ℝ) / (2 * Real.pi)))) • g v =
        indicator (Icc (-Real.pi) Real.pi) (fun t => ((f t * Real.cos (k * t) : ℝ) : ℂ) +
          -Complex.I * ((f t * Real.sin (k * t) : ℝ) : ℂ)) v := fun v => by
      by_cases hv : v ∈ Icc (-Real.pi) Real.pi
      · have h5 : 2 * Real.pi * -(v * ((k : ℝ) / (2 * Real.pi))) = -(k * v) := by
          field_simp
        change _ • indicator _ _ v = _
        rw [indicator_of_mem hv, indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply, h5,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg, smul_eq_mul]
        push_cast
        ring
      · change _ • indicator _ _ v = _
        rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]
    simp only [h4]
    rw [integral_indicator measurableSet_Icc]
    exact omap_integral_combine f k _
  have h5 : Tendsto (fun k : ℕ => ((∫ t, f t * Real.cos (k * t) ∂omapVol : ℝ) : ℂ) +
      -Complex.I * ((∫ t, f t * Real.sin (k * t) ∂omapVol : ℝ) : ℂ)) atTop (𝓝 0) :=
    h2.congr h3
  constructor
  · have h6 := (Complex.continuous_re.tendsto 0).comp h5
    refine (h6.congr fun k => ?_)
    simp
  · have h6 := ((Complex.continuous_im.tendsto 0).comp h5).neg
    rw [Complex.zero_im, neg_zero] at h6
    refine (h6.congr fun k => ?_)
    simp

private noncomputable def omapCoef (f : Lp ℝ 1 omapVol) (n : ℕ) : ℝ :=
  1 / Real.pi * ∫ t, f t * omapTrig n t ∂omapVol

private theorem omapCoef_le (f : Lp ℝ 1 omapVol) (n : ℕ) : ‖omapCoef f n‖ ≤ 1 / Real.pi * ‖f‖ := by
  have h1 := omap_integral_le f fun t _ => omapTrig_le n t
  rw [one_mul] at h1
  rw [omapCoef, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem omapCoef_tendsto (f : Lp ℝ 1 omapVol) :
    Tendsto (omapCoef f) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := omap_riemann_lebesgue f
  have h3 : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2 * b)] with n hn
    omega
  have h4 := ((h1.comp h3).abs.add (h2.comp h3).abs).const_mul (1 / Real.pi)
  rw [abs_zero, add_zero, mul_zero] at h4
  refine squeeze_zero_norm (fun n => ?_) h4
  rw [omapCoef, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Function.comp_apply]
  unfold omapTrig
  split_ifs
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- The Fourier map from `L¹[-π, π]` to `c₀`. -/
private noncomputable def omapFourier : Lp ℝ 1 omapVol →L[ℝ] bspC0 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨⟨omapCoef f, memℓp_infty ⟨1 / Real.pi * ‖f‖, by
        rintro _ ⟨n, rfl⟩
        exact omapCoef_le f n⟩⟩, omapCoef_tendsto f⟩
      map_add' := fun f g => by
        refine Subtype.ext (lp.ext (funext fun n => ?_))
        change omapCoef (f + g) n = omapCoef f n + omapCoef g n
        have h1 : ∫ t, (f + g : Lp ℝ 1 omapVol) t * omapTrig n t ∂omapVol =
            ∫ t, f t * omapTrig n t + g t * omapTrig n t ∂omapVol := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add f g] with t ht
          rw [ht, Pi.add_apply, add_mul]
        rw [omapCoef, omapCoef, omapCoef, h1, integral_add
          (omap_mul_integrable f (omapTrig_continuous n) (omapTrig_le n))
          (omap_mul_integrable g (omapTrig_continuous n) (omapTrig_le n)), mul_add]
      map_smul' := fun c f => by
        refine Subtype.ext (lp.ext (funext fun n => ?_))
        change omapCoef (c • f) n = c * omapCoef f n
        have h1 : ∫ t, (c • f : Lp ℝ 1 omapVol) t * omapTrig n t ∂omapVol =
            ∫ t, c * (f t * omapTrig n t) ∂omapVol := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c f] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [omapCoef, omapCoef, h1, integral_const_mul]
        ring } (1 / Real.pi) fun f => by
    refine lp.norm_le_of_forall_le (by positivity) fun n => ?_
    exact omapCoef_le f n

private theorem omapFourier_apply (f : Lp ℝ 1 omapVol) (n : ℕ) :
    (omapFourier f : lp (fun _ : ℕ => ℝ) ∞) n = omapCoef f n := rfl

/-- An integrable function with the Fourier coefficients `0` is `0`. -/
private theorem omap_fourier_zero (f : Lp ℝ 1 omapVol) (h : ∀ n, omapCoef f n = 0) : f = 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h0 : ∀ n, ∫ t, f t * omapTrig n t ∂omapVol = 0 := fun n => by
    have h1 := h n
    rw [omapCoef] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hc : ∀ k : ℕ, ∫ t, f t * Real.cos (k * t) ∂omapVol = 0 := fun k => by
    cases k with
    | zero =>
      have h1 := h0 0
      simp only [omapTrig_zero] at h1
      simpa using h1
    | succ k =>
      have h1 := h0 (2 * k + 1)
      simp only [omapTrig_cos] at h1
      push_cast
      exact h1
  have hs : ∀ k : ℕ, ∫ t, f t * Real.sin (k * t) ∂omapVol = 0 := fun k => by
    cases k with
    | zero => simp
    | succ k =>
      have h1 := h0 (2 * k + 2)
      simp only [omapTrig_sin] at h1
      push_cast
      exact h1
  have hcz : ∀ n : ℤ, ∫ t, f t * Real.cos (n * t) ∂omapVol = 0 := fun n => by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast hc k
    · have h1 : ∀ t : ℝ, Real.cos (((-(k : ℤ) : ℤ) : ℝ) * t) = Real.cos (k * t) := fun t => by
        push_cast
        rw [neg_mul, Real.cos_neg]
      simp only [h1]
      exact hc k
  have hsz : ∀ n : ℤ, ∫ t, f t * Real.sin (n * t) ∂omapVol = 0 := fun n => by
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast hs k
    · have h1 : ∀ t : ℝ, f t * Real.sin (((-(k : ℤ) : ℤ) : ℝ) * t) =
          -(f t * Real.sin (k * t)) := fun t => by
        push_cast
        rw [neg_mul, Real.sin_neg, mul_neg]
      simp only [h1]
      rw [integral_neg, hs k, neg_zero]
  have hi : ∀ q : C(AddCircle (2 * Real.pi), ℂ),
      Integrable (fun t : ℝ => ((f t : ℝ) : ℂ) * q (t : AddCircle (2 * Real.pi))) omapVol :=
    fun q => ((L1.integrable_coeFn f).ofReal (𝕜 := ℂ)).mul_bdd
      (q.continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable
      (Eventually.of_forall fun t => q.norm_coe_le_norm _)
  let Λ : C(AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun q => ∫ t, ((f t : ℝ) : ℂ) * q (t : AddCircle (2 * Real.pi)) ∂omapVol
      map_add' := fun q r => by
        rw [← integral_add (hi q) (hi r)]
        exact integral_congr_ae (Eventually.of_forall fun t => mul_add _ _ _)
      map_smul' := fun c q => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _) } ‖f‖
    fun q => by
      rw [L1.norm_eq_integral_norm, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
        ((L1.integrable_coeFn f).norm.mul_const _) (Eventually.of_forall fun t => ?_)
      change ‖((f t : ℝ) : ℂ) * q _‖ ≤ ‖f t‖ * ‖q‖
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (q.norm_coe_le_norm _) (norm_nonneg _)
  have hΛ : ∀ q, Λ q = ∫ t, ((f t : ℝ) : ℂ) * q (t : AddCircle (2 * Real.pi)) ∂omapVol :=
    fun q => rfl
  have h1 : ∀ n : ℤ, Λ (fourier n) = 0 := fun n => by
    have h2 : ∀ t : ℝ, ((f t : ℝ) : ℂ) * fourier n (t : AddCircle (2 * Real.pi)) =
        ((f t * Real.cos (n * t) : ℝ) : ℂ) + Complex.I * ((f t * Real.sin (n * t) : ℝ) : ℂ) :=
      fun t => by
        have h3 : (2 * (Real.pi : ℂ) * Complex.I * n * t / ((2 * Real.pi : ℝ) : ℂ)) =
            ((n * t : ℝ) : ℂ) * Complex.I := by
          have h4 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast
          field_simp
        rw [fourier_coe_apply, h3, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast
        ring
    rw [hΛ]
    simp only [h2]
    rw [omap_integral_combine, hcz, hsz]
    simp
  have h2 : ∀ q, Λ q = 0 := fun q => by
    have h3 : (Submodule.span ℂ (range (@fourier (2 * Real.pi)))).topologicalClosure ≤ Λ.ker := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) Λ.isClosed_ker
      rintro _ ⟨n, rfl⟩
      exact h1 n
    rw [span_fourier_closure_eq_top] at h3
    exact h3 Submodule.mem_top
  have h3 : ∀ᵐ t ∂omapVol, t ∈ Ioo (-Real.pi) Real.pi → f t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((L1.integrable_coeFn f).locallyIntegrable.locallyIntegrableOn _) fun g hg _ hgs => ?_
    have h4 : ∀ t ∉ Ioo (-Real.pi) Real.pi, g t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hgs h)
    let q : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨AddCircle.liftIco (2 * Real.pi) (-Real.pi) fun t => ((g t : ℝ) : ℂ),
        AddCircle.liftIco_continuous (by
          rw [h4 (-Real.pi) (by simp), h4 (-Real.pi + 2 * Real.pi) (fun h => by linarith [h.2])])
          (Complex.continuous_ofReal.comp hg.continuous).continuousOn⟩
    have h5 := h2 q
    rw [hΛ] at h5
    have h6 : ∫ t, ((f t : ℝ) : ℂ) * q (t : AddCircle (2 * Real.pi)) ∂omapVol =
        ((∫ t, g t • f t ∂omapVol : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      have h7 : ∀ᵐ t ∂omapVol, t ∈ Ico (-Real.pi) Real.pi := by
        have h8 : omapVol = (volume : Measure ℝ).restrict (Ico (-Real.pi) Real.pi) :=
          (Measure.restrict_congr_set Ico_ae_eq_Icc).symm
        rw [h8]
        exact ae_restrict_mem measurableSet_Ico
      filter_upwards [h7] with t ht
      have h9 : t ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := ⟨ht.1, by linarith [ht.2]⟩
      have h8 : q (t : AddCircle (2 * Real.pi)) = ((g t : ℝ) : ℂ) := by
        change AddCircle.liftIco (2 * Real.pi) (-Real.pi) (fun t => ((g t : ℝ) : ℂ))
          (t : AddCircle (2 * Real.pi)) = _
        exact AddCircle.liftIco_coe_apply (f := fun t : ℝ => ((g t : ℝ) : ℂ)) h9
      rw [h8, smul_eq_mul]
      push_cast
      ring
    rw [h6] at h5
    exact_mod_cast h5
  refine Lp.ext ?_
  have h4 : ∀ᵐ t ∂omapVol, t ∈ Ioo (-Real.pi) Real.pi := by
    have h8 : omapVol = (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi) :=
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
    rw [h8]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h3, h4, Lp.coeFn_zero ℝ 1 omapVol] with t h5 h6 h7
  rw [h5 h6, h7, Pi.zero_apply]

private theorem omap_integral_odd {g : ℝ → ℝ} (hg : ∀ t, g (-t) = -g t) :
    ∫ t in (-Real.pi)..Real.pi, g t = 0 := by
  have h1 := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) g
  simp only [hg] at h1
  rw [neg_neg, intervalIntegral.integral_neg] at h1
  linarith

private theorem omap_integral_cos (j : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Real.cos (j * t) = if j = 0 then 2 * Real.pi else 0 := by
  split_ifs with hj
  · subst hj
    simp
    ring
  · have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hj', integral_cos,
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi]
    simp

private theorem omap_integral_sin_sin (a b : ℕ) (ha : 1 ≤ a) :
    ∫ t in (-Real.pi)..Real.pi, Real.sin (a * t) * Real.sin (b * t) =
      if a = b then Real.pi else 0 := by
  have h1 : ∀ t : ℝ, Real.sin (a * t) * Real.sin (b * t) =
      1 / 2 * (Real.cos (((a - b : ℤ) : ℝ) * t) - Real.cos (((a + b : ℤ) : ℝ) * t)) := fun t => by
    have h2 := Real.two_mul_sin_mul_sin (a * t) (b * t)
    push_cast
    rw [sub_mul, add_mul]
    linarith
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), omap_integral_cos, omap_integral_cos,
    ite_eq_right (by omega : ¬((a : ℤ) + b = 0))]
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    ring
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    ring

private theorem omap_integral_id_sin (k : ℕ) :
    ∫ t in (-Real.pi)..Real.pi, t * Real.sin ((k + 1 : ℕ) * t) =
      2 * Real.pi * (-1) ^ k / (k + 1) := by
  set m : ℝ := ((k + 1 : ℕ) : ℝ) with hm
  have hm0 : m ≠ 0 := by positivity
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => -(t * Real.cos (m * t)) / m + Real.sin (m * t) / m ^ 2)
      (t * Real.sin (m * t)) t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => m * t) m t := by
      simpa using (hasDerivAt_id t).const_mul m
    have h3 := ((((hasDerivAt_id t).mul h2.cos).neg).div_const m).add (h2.sin.div_const (m ^ 2))
    refine h3.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h4 : Real.cos (m * Real.pi) = -(-1) ^ k := by
    rw [hm, Real.cos_nat_mul_pi, pow_succ]
    ring
  have h5 : Real.sin (m * Real.pi) = 0 := by rw [hm, Real.sin_nat_mul_pi]
  rw [mul_neg, Real.cos_neg, Real.sin_neg, h4, h5, hm]
  push_cast
  ring

/-- The function `∑_{k<N} (-1)^k sin((k+1) t)`. -/
private noncomputable def omapSaw (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1) ^ k * Real.sin ((k + 1 : ℕ) * t)

private theorem omapSaw_continuous (N : ℕ) : Continuous (omapSaw N) := by
  unfold omapSaw
  fun_prop

private theorem omapSaw_integral (N : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in (-Real.pi)..Real.pi, omapSaw N t * g t =
      ∑ k ∈ Finset.range N, (-1) ^ k *
        ∫ t in (-Real.pi)..Real.pi, Real.sin ((k + 1 : ℕ) * t) * g t := by
  simp only [omapSaw, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

private theorem omapSaw_coef (N n : ℕ) :
    |∫ t in (-Real.pi)..Real.pi, omapSaw N t * omapTrig n t| ≤ Real.pi := by
  rw [omapSaw_integral N (omapTrig_continuous n)]
  unfold omapTrig
  split_ifs
  · rw [Finset.sum_eq_zero fun k _ => ?_, abs_zero]
    · exact Real.pi_pos.le
    · rw [omap_integral_odd fun t => ?_, mul_zero]
      rw [mul_neg, Real.sin_neg, mul_neg, Real.cos_neg, neg_mul]
  · set m := (n + 1) / 2
    have h1 : ∀ k ∈ Finset.range N, (-1) ^ k * ∫ t in (-Real.pi)..Real.pi,
        Real.sin ((k + 1 : ℕ) * t) * Real.sin (m * t) =
        if k + 1 = m then (-1) ^ k * Real.pi else 0 := fun k _ => by
      rw [omap_integral_sin_sin _ _ (Nat.le_add_left 1 k), mul_ite, mul_zero]
    rw [Finset.sum_congr rfl h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    by_cases hm : ∃ k ∈ Finset.range N, k + 1 = m
    · obtain ⟨k, hk, hkm⟩ := hm
      rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => by
        rw [ite_eq_right (by omega), abs_zero]]
      rw [ite_eq_left hkm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos Real.pi_pos]
    · rw [Finset.sum_eq_zero fun k hk => ?_]
      · exact Real.pi_pos.le
      · rw [ite_eq_right fun h => hm ⟨k, hk, h⟩, abs_zero]

/-- **Proposition (the Fourier map is not onto).** For `f ∈ L¹[-π, π]` let `a_k` and `b_k` be its
Fourier coefficients, with the factor `1/π`, and let `F f = (a_0, a_1, b_1, a_2, b_2, …)`. The map
`F` is a one to one operator from `L¹[-π, π]` into `c₀`, and it is not onto `c₀`. -/
@[book "prop:omap-fourier-not-onto"]
theorem omap_fourier_not_onto : ∃ F : Lp ℝ 1 omapVol →L[ℝ] bspC0,
    (∀ f, (F f : lp (fun _ : ℕ => ℝ) ∞) 0 = 1 / Real.pi * ∫ t in (-Real.pi)..Real.pi, f t) ∧
    (∀ f (k : ℕ), (F f : lp (fun _ : ℕ => ℝ) ∞) (2 * k + 1) =
      1 / Real.pi * ∫ t in (-Real.pi)..Real.pi, f t * Real.cos ((k + 1) * t)) ∧
    (∀ f (k : ℕ), (F f : lp (fun _ : ℕ => ℝ) ∞) (2 * k + 2) =
      1 / Real.pi * ∫ t in (-Real.pi)..Real.pi, f t * Real.sin ((k + 1) * t)) ∧
    Function.Injective F ∧ ¬Function.Surjective F := by
  have hinj : Function.Injective omapFourier := by
    refine (injective_iff_map_eq_zero _).mpr fun f hf => omap_fourier_zero f fun n => ?_
    rw [← omapFourier_apply, hf]
    rfl
  refine ⟨omapFourier, fun f => ?_, fun f k => ?_, fun f k => ?_, hinj, fun hsurj => ?_⟩
  · rw [omapFourier_apply, omapCoef, omap_integral]
    simp only [omapTrig_zero, mul_one]
  · rw [omapFourier_apply, omapCoef, omap_integral]
    simp only [omapTrig_cos]
  · rw [omapFourier_apply, omapCoef, omap_integral]
    simp only [omapTrig_sin]
  · have : CompleteSpace bspC0 := bspC0_isClosed.completeSpace_coe
    obtain ⟨c, hc⟩ := (omap_open_mapping omapFourier hsurj).2
    have h1 : ∀ N : ℕ, 2 * ∑ k ∈ Finset.range N, (1 / (k + 1) : ℝ) ≤ |c| := fun N => by
      have hm : MemLp (omapSaw N) 1 omapVol := memLp_one_iff_integrable.mpr
        ((omapSaw_continuous N).continuousOn.integrableOn_compact isCompact_Icc)
      set f : Lp ℝ 1 omapVol := hm.toLp _ with hf
      have hfs : ∀ g : ℝ → ℝ, ∫ t, f t * g t ∂omapVol =
          ∫ t in (-Real.pi)..Real.pi, omapSaw N t * g t := fun g => by
        rw [← omap_integral]
        refine integral_congr_ae ?_
        filter_upwards [hm.coeFn_toLp] with t ht
        rw [hf, ht]
      have h2 : ‖omapFourier f‖ ≤ 1 := by
        refine lp.norm_le_of_forall_le zero_le_one fun n => ?_
        change ‖omapCoef f n‖ ≤ 1
        rw [omapCoef, hfs, norm_mul,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.pi), one_div,
          inv_mul_le_iff₀ Real.pi_pos, mul_one]
        exact omapSaw_coef N n
      obtain ⟨x, hx, hxc⟩ := hc (omapFourier f)
      rw [hinj hx] at hxc
      have h3 : ‖f‖ ≤ |c| := hxc.trans ((mul_le_mul_of_nonneg_right (le_abs_self c)
        (norm_nonneg _)).trans (mul_le_of_le_one_right (abs_nonneg c) h2))
      have h4 := omap_integral_le f (g := fun t => t) (C := Real.pi) fun t ht =>
        abs_le.mpr ht
      rw [hfs, omapSaw_integral N continuous_id'] at h4
      have h5 : ∀ k ∈ Finset.range N, (-1 : ℝ) ^ k * ∫ t in (-Real.pi)..Real.pi,
          Real.sin ((k + 1 : ℕ) * t) * t = 2 * Real.pi * (1 / (k + 1)) := fun k _ => by
        have h6 : ∀ t : ℝ, Real.sin ((k + 1 : ℕ) * t) * t = t * Real.sin ((k + 1 : ℕ) * t) :=
          fun t => mul_comm _ _
        have h7 : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
          rw [← mul_pow]
          norm_num
        simp only [h6]
        rw [omap_integral_id_sin]
        calc (-1 : ℝ) ^ k * (2 * Real.pi * (-1) ^ k / (k + 1))
            = (-1 : ℝ) ^ k * (-1) ^ k * (2 * Real.pi * (1 / (k + 1))) := by ring
          _ = _ := by rw [h7, one_mul]
      rw [Finset.sum_congr rfl h5, ← Finset.mul_sum] at h4
      have h6 := (le_abs_self _).trans h4
      have h7 := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
      have h8 : Real.pi * (2 * ∑ k ∈ Finset.range N, (1 / (k + 1) : ℝ)) ≤ Real.pi * |c| := by
        linarith
      exact le_of_mul_le_mul_left h8 Real.pi_pos
    obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop |c|).exists
    have h2 := h1 N
    linarith [abs_nonneg c]

end Fourier

end Math3.N7
