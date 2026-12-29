/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch13Definition

/-!
# P3 Chapter 13: the invariance theorem

This module states and proves results of Chapter 13 of the volume P3.

* The mean of the maximum of the squared path, and the law of large numbers for Brownian motion.
* Symmetry, scaling, shift and time inversion.
* Blumenthal's zero-one law.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### A maximal inequality for sums of independent steps -/

/-- The running maximum of a sequence. -/
noncomputable def brownRunMax (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n + 1 => max (brownRunMax x n) (x (n + 1))

theorem brown_le_runMax (x : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) : x k ≤ brownRunMax x n := by
  induction n with
  | zero => exact le_of_eq (congrArg x (Nat.le_zero.1 h))
  | succ n ih =>
    rcases Nat.le_succ_iff.1 h with h | h
    · exact (ih h).trans (le_max_left _ _)
    · rw [h]
      exact le_max_right _ _

/-- The sign of a number, with the value `1` at `0`. -/
noncomputable def brownSgn (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

theorem brown_sgn_mul_self (y : ℝ) : brownSgn y * y = |y| := by
  unfold brownSgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul]

theorem brown_sgn_mul_le (y z : ℝ) : brownSgn y * z ≤ |z| := by
  unfold brownSgn
  split_ifs with h
  · rw [one_mul]
    exact le_abs_self z
  · rw [neg_one_mul]
    exact neg_le_abs z

theorem brown_abs_sgn (y : ℝ) : |brownSgn y| = 1 := by
  unfold brownSgn
  split_ifs with h
  · exact abs_one
  · rw [abs_neg, abs_one]

theorem brown_sgn_measurable : Measurable brownSgn :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The inequality of Doob for one path: the square of the maximum is at most four times the
square of the end, minus a sum that has the mean `0` when the steps are independent. -/
theorem brown_doob_path (x : ℕ → ℝ) (n : ℕ) :
    brownRunMax (fun k => |x k|) n ^ 2 ≤ 4 * x n ^ 2 - 4 * ∑ k ∈ Finset.range n,
      brownRunMax (fun k => |x k|) k * brownSgn (x k) * (x (k + 1) - x k) := by
  have h0 : ∀ n, 0 ≤ brownRunMax (fun k => |x k|) n := fun n =>
    (abs_nonneg (x n)).trans (brown_le_runMax (fun k => |x k|) le_rfl)
  have h1 : 2 * ∑ k ∈ Finset.range n,
      brownRunMax (fun k => |x k|) k * brownSgn (x k) * (x (k + 1) - x k) ≤
      2 * brownRunMax (fun k => |x k|) n * |x n| - brownRunMax (fun k => |x k|) n ^ 2 := by
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, mul_zero]
      change 0 ≤ 2 * |x 0| * |x 0| - |x 0| ^ 2
      nlinarith [sq_nonneg |x 0|]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h2 : brownRunMax (fun k => |x k|) n * brownSgn (x n) * (x (n + 1) - x n) ≤
          brownRunMax (fun k => |x k|) n * (|x (n + 1)| - |x n|) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (h0 n)
        rw [mul_sub, brown_sgn_mul_self]
        linarith [brown_sgn_mul_le (x n) (x (n + 1))]
      have h3 : brownRunMax (fun k => |x k|) (n + 1) =
          max (brownRunMax (fun k => |x k|) n) |x (n + 1)| := rfl
      rw [h3]
      rcases le_total |x (n + 1)| (brownRunMax (fun k => |x k|) n) with h4 | h4
      · rw [max_eq_left h4]
        linarith
      · rw [max_eq_right h4]
        nlinarith [sq_nonneg (brownRunMax (fun k => |x k|) n - |x (n + 1)|)]
  nlinarith [sq_nonneg (brownRunMax (fun k => |x k|) n - 2 * |x n|), sq_abs (x n)]

section Doob

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Doob's inequality in `L²`** for partial sums. The past up to the step `k` is `F k`, and each
step has the mean `0` and is independent of the past. -/
theorem brown_doob [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {F : ℕ → MeasurableSpace Ω}
    (hF : ∀ k, F k ≤ mΩ) (hS : ∀ i k, i ≤ k → Measurable[F k] (S i)) (h2 : ∀ k, MemLp (S k) 2 P)
    (hD : ∀ k, Indep (F k)
      (MeasurableSpace.comap (fun ω => S (k + 1) ω - S k ω) inferInstance) P)
    (h0 : ∀ k, ∫ ω, (S (k + 1) ω - S k ω) ∂P = 0) (n : ℕ) :
    Integrable (fun ω => brownRunMax (fun k => |S k ω|) n ^ 2) P ∧
      ∫ ω, brownRunMax (fun k => |S k ω|) n ^ 2 ∂P ≤ 4 * ∫ ω, S n ω ^ 2 ∂P := by
  let M : ℕ → Ω → ℝ := fun n ω => brownRunMax (fun k => |S k ω|) n
  have hMm : ∀ n k, n ≤ k → Measurable[F k] (M n) := by
    intro n
    induction n with
    | zero => exact fun k hk => continuous_abs.measurable.comp (hS 0 k hk)
    | succ n ih =>
      intro k hk
      exact (ih k (by omega)).max (continuous_abs.measurable.comp (hS (n + 1) k hk))
  have hM2 : ∀ n, MemLp (M n) 2 P := by
    intro n
    induction n with
    | zero => exact (h2 0).abs
    | succ n ih => exact ih.sup (h2 (n + 1)).abs
  let G : ℕ → Ω → ℝ := fun k ω => M k ω * brownSgn (S k ω)
  have hGm : ∀ k, Measurable[F k] (G k) := fun k =>
    (hMm k k le_rfl).mul (brown_sgn_measurable.comp (hS k k le_rfl))
  have hG2 : ∀ k, MemLp (G k) 2 P := fun k => by
    refine (hM2 k).of_le ((hGm k).mono (hF k) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖M k ω * brownSgn (S k ω)‖ ≤ ‖M k ω‖
    rw [norm_mul, Real.norm_eq_abs (brownSgn _), brown_abs_sgn, mul_one]
  have hD2 : ∀ k, MemLp (fun ω => S (k + 1) ω - S k ω) 2 P := fun k => (h2 _).sub (h2 _)
  have hGi : ∀ k, Integrable (fun ω => G k ω * (S (k + 1) ω - S k ω)) P := fun k =>
    (hG2 k).integrable_mul (hD2 k)
  have hG0 : ∀ k, ∫ ω, G k ω * (S (k + 1) ω - S k ω) ∂P = 0 := by
    intro k
    have h3 : IndepFun (G k) (fun ω => S (k + 1) ω - S k ω) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (hD k) (hGm k).comap_le
    rw [h3.integral_fun_mul_eq_mul_integral (hG2 k).aestronglyMeasurable
      (hD2 k).aestronglyMeasurable, h0, mul_zero]
  have hMi : Integrable (fun ω => M n ω ^ 2) P := (hM2 n).integrable_sq
  have hSi : Integrable (fun ω => 4 * S n ω ^ 2) P := (h2 n).integrable_sq.const_mul 4
  have hsum : Integrable (fun ω => 4 * ∑ k ∈ Finset.range n, G k ω * (S (k + 1) ω - S k ω)) P :=
    (integrable_finsetSum _ fun k _ => hGi k).const_mul 4
  refine ⟨hMi, ?_⟩
  have h3 : ∫ ω, M n ω ^ 2 ∂P ≤ ∫ ω, (4 * S n ω ^ 2 -
      4 * ∑ k ∈ Finset.range n, G k ω * (S (k + 1) ω - S k ω)) ∂P :=
    integral_mono hMi (hSi.sub hsum) fun ω => brown_doob_path (fun k => S k ω) n
  refine h3.trans (le_of_eq ?_)
  rw [integral_sub hSi hsum, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ => hGi k, Finset.sum_eq_zero fun k _ => hG0 k]
  ring

/-- Nonnegative functions with a finite sum of the integrals tend to `0` almost everywhere. -/
theorem brown_tendsto_of_tsum {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P)
    (h : ∑' n, ∫⁻ ω, f n ω ∂P ≠ ∞) : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  rw [← lintegral_tsum hf] at h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf) h] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end Doob

/-! ### The past of a path -/

section Past

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The σ-algebra `ℱ_t = σ(B_s : s ≤ t)` of the path up to the time `t`. -/
@[instance_reducible]
def brownPast (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s : Set.Iic t, MeasurableSpace.comap (B s) inferInstance

theorem brown_past_eq (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    brownPast B t = MeasurableSpace.comap (fun ω (s : Set.Iic t) => B s ω) inferInstance :=
  (MeasurableSpace.comap_process_pi fun s : Set.Iic t => B s).symm

theorem brown_past_le (hB : ∀ t, Measurable (B t)) (t : ℝ≥0) : brownPast B t ≤ mΩ :=
  iSup_le fun s => (hB s).comap_le

theorem brown_past_measurable (B : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (h : s ≤ t) :
    Measurable[brownPast B t] (B s) :=
  measurable_iff_comap_le.2
    (le_iSup (fun s : Set.Iic t => MeasurableSpace.comap (B s) inferInstance) ⟨s, h⟩)

theorem brown_past_mono (B : ℝ≥0 → Ω → ℝ) : Monotone (brownPast B) := fun _ _ h =>
  iSup_le fun u => (brown_past_measurable B (u.2.trans h)).comap_le

/-- The path after the time `s`, seen from `B_s`, is independent of the past. -/
theorem brown_shift_indep (h : IsPreBrownianReal B P) (s : ℝ≥0) :
    Indep (brownPast B s)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (fun ω => B (s + t) ω - B s ω) inferInstance) P := by
  have h1 := (h.indepFun_shift s).symm
  rw [IndepFun_iff_Indep] at h1
  rw [brown_past_eq, ← MeasurableSpace.comap_process_pi fun (t : ℝ≥0) ω => B (s + t) ω - B s ω]
  exact h1

/-- One increment after the time `s` is independent of the past. -/
theorem brown_increment_indep (h : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (brownPast B s) (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P := by
  refine indep_of_indep_of_le_right (brown_shift_indep h s) ?_
  have h1 := le_iSup (fun t : ℝ≥0 =>
    MeasurableSpace.comap (fun ω => B (s + t) ω - B s ω) inferInstance) (t - s)
  rw [add_tsub_cancel_of_le hst] at h1
  exact h1

theorem brown_memLp (h : IsPreBrownianReal B P) (t : ℝ≥0) : MemLp (B t) 2 P :=
  (h.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem brown_second_moment [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, B t ω ^ 2 ∂P = t := by
  rw [← variance_of_integral_eq_zero (h.aemeasurable t) (h.integral_eval t),
    ← covariance_self (h.aemeasurable t), h.covariance_eval, min_self]

end Past

/-! ### The law of large numbers -/

section Lln

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The bound for the maximum over a grid. -/
theorem brown_sup_grid [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ ω, ⨆ k : Fin (n + 1), ENNReal.ofReal (B ((k : ℕ) * (T / n)) ω ^ 2) ∂P ≤
      ENNReal.ofReal (4 * T) := by
  let S : ℕ → Ω → ℝ := fun k => B (k * (T / n))
  have hmono : ∀ i k : ℕ, i ≤ k → (i : ℝ≥0) * (T / n) ≤ k * (T / n) := fun i k hik =>
    mul_le_mul_left (Nat.cast_le.2 hik) _
  have h1 := brown_doob (P := P) (S := S) (F := fun k => brownPast B (k * (T / n)))
    (fun k => brown_past_le hm _) (fun i k hik => brown_past_measurable B (hmono i k hik))
    (fun k => brown_memLp h _)
    (fun k => brown_increment_indep h (hmono k (k + 1) (Nat.le_succ k)))
    (fun k => by
      change ∫ ω, (B ((k + 1 : ℕ) * (T / n)) ω - B (k * (T / n)) ω) ∂P = 0
      rw [integral_sub (h.integrable_eval _) (h.integrable_eval _), h.integral_eval,
        h.integral_eval, sub_zero]) n
  have h2 : ∫ ω, S n ω ^ 2 ∂P = T := by
    have e : (n : ℝ≥0) * (T / n) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hn)
    change ∫ ω, B (n * (T / n)) ω ^ 2 ∂P = T
    rw [e, brown_second_moment h]
  calc ∫⁻ ω, ⨆ k : Fin (n + 1), ENNReal.ofReal (B ((k : ℕ) * (T / n)) ω ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (brownRunMax (fun k => |S k ω|) n ^ 2) ∂P := by
        refine lintegral_mono fun ω => iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
        have h3 := brown_le_runMax (fun k => |S k ω|) (Nat.lt_succ_iff.1 k.2)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = ENNReal.ofReal (∫ ω, brownRunMax (fun k => |S k ω|) n ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal h1.1 (ae_of_all _ fun ω => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (4 * T) := ENNReal.ofReal_le_ofReal (h1.2.trans (le_of_eq (by rw [h2])))

/-- The maximum of a continuous function on `[0, T]` is the limit of the maxima on the dyadic
grids. -/
theorem brown_sup_dyadic {f : ℝ≥0 → ℝ≥0∞} (hf : Continuous f) {T : ℝ≥0} (hT : 0 < T) :
    ⨆ s : Set.Iic T, f s = ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1), f ((k : ℕ) * (T / (2 ^ j : ℕ))) := by
  have hp : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => Nat.cast_ne_zero.2 (by positivity)
  refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun j => iSup_le fun k => ?_)
  · let a : ℝ := (s : ℝ≥0) / T
    have hT' : (0 : ℝ) < T := hT
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := (div_le_one hT').2 (NNReal.coe_le_coe.2 s.2)
    let u : ℕ → ℝ≥0 := fun j => (⌊a * 2 ^ j⌋₊ : ℝ≥0) * (T / (2 ^ j : ℕ))
    have hu : Tendsto u atTop (𝓝 (s : ℝ≥0)) := by
      rw [← NNReal.tendsto_coe]
      have h1 := ((tendsto_nat_floor_mul_div_atTop ha0).comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).mul_const (T : ℝ)
      have e : a * T = ((s : ℝ≥0) : ℝ) := div_mul_cancel₀ _ hT'.ne'
      rw [e] at h1
      refine h1.congr fun j => ?_
      change (⌊a * 2 ^ j⌋₊ : ℝ) / 2 ^ j * T = (((⌊a * 2 ^ j⌋₊ : ℝ≥0) * (T / (2 ^ j : ℕ)) : ℝ≥0) : ℝ)
      push_cast
      ring
    refine le_of_tendsto' ((hf.tendsto _).comp hu) fun j => ?_
    have hk : ⌊a * 2 ^ j⌋₊ < 2 ^ j + 1 := by
      refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
      push_cast
      exact mul_le_of_le_one_left (by positivity) ha1
    exact le_iSup_of_le j (le_iSup_of_le (⟨_, hk⟩ : Fin (2 ^ j + 1)) le_rfl)
  · have h1 : ((k : ℕ) : ℝ≥0) * (T / (2 ^ j : ℕ)) ≤ T := by
      calc ((k : ℕ) : ℝ≥0) * (T / (2 ^ j : ℕ)) ≤ (2 ^ j : ℕ) * (T / (2 ^ j : ℕ)) :=
            mul_le_mul_left (Nat.cast_le.2 (Nat.lt_succ_iff.1 k.2)) _
        _ = T := mul_div_cancel₀ T (hp j)
    exact le_iSup (fun s : Set.Iic T => f s) ⟨_, h1⟩

/-- The maximum of the squared path over the dyadic grid of level `j` grows with `j`. -/
theorem brown_dyadic_mono (f : ℝ≥0 → ℝ≥0∞) (T : ℝ≥0) :
    Monotone fun j : ℕ => ⨆ k : Fin (2 ^ j + 1), f ((k : ℕ) * (T / (2 ^ j : ℕ))) := by
  refine monotone_nat_of_le_succ fun j => iSup_le fun k => ?_
  have hk : 2 * (k : ℕ) < 2 ^ (j + 1) + 1 := by
    have := k.2
    rw [pow_succ]
    omega
  refine le_iSup_of_le (⟨2 * k, hk⟩ : Fin (2 ^ (j + 1) + 1)) (le_of_eq (congrArg f ?_))
  change ((k : ℕ) : ℝ≥0) * (T / (2 ^ j : ℕ)) = ((2 * (k : ℕ) : ℕ) : ℝ≥0) * (T / (2 ^ (j + 1) : ℕ))
  push_cast
  rw [pow_succ]
  field_simp

theorem brown_sup_aemeasurable (hB : BrownMotion B P) {T : ℝ≥0} (hT : 0 < T) :
    AEMeasurable (fun ω => ⨆ s : Set.Iic T, ENNReal.ofReal (B s ω ^ 2)) P := by
  refine ⟨fun ω => ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
    ENNReal.ofReal (B ((k : ℕ) * (T / (2 ^ j : ℕ))) ω ^ 2), ?_, ?_⟩
  · exact Measurable.iSup fun j => Measurable.iSup fun k =>
      ((hB.laws.gaussian.measurable _).pow_const 2).ennreal_ofReal
  · filter_upwards [hB.continuous] with ω hω
    exact brown_sup_dyadic (f := fun s => ENNReal.ofReal (B s ω ^ 2))
      (ENNReal.continuous_ofReal.comp (hω.pow 2)) hT

/-- The first part of the law of large numbers: `E[sup_{s ≤ T} B_s²] ≤ 4T`. -/
theorem brown_sup_sq [IsProbabilityMeasure P] (hB : BrownMotion B P) {T : ℝ≥0} (hT : 0 < T) :
    ∫⁻ ω, ⨆ s : Set.Iic T, ENNReal.ofReal (B s ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * T) := by
  obtain ⟨hm, h⟩ := brown_laws_iff.1 hB.laws
  have h1 : ∫⁻ ω, ⨆ s : Set.Iic T, ENNReal.ofReal (B s ω ^ 2) ∂P =
      ∫⁻ ω, ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
        ENNReal.ofReal (B ((k : ℕ) * (T / (2 ^ j : ℕ))) ω ^ 2) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hB.continuous] with ω hω
    exact brown_sup_dyadic (f := fun s => ENNReal.ofReal (B s ω ^ 2))
      (ENNReal.continuous_ofReal.comp (hω.pow 2)) hT
  have h2 : ∫⁻ ω, ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
      ENNReal.ofReal (B ((k : ℕ) * (T / (2 ^ j : ℕ))) ω ^ 2) ∂P =
      ⨆ j : ℕ, ∫⁻ ω, ⨆ k : Fin (2 ^ j + 1),
        ENNReal.ofReal (B ((k : ℕ) * (T / (2 ^ j : ℕ))) ω ^ 2) ∂P :=
    lintegral_iSup (fun j => Measurable.iSup fun k => ((hm _).pow_const 2).ennreal_ofReal)
      fun i j hij ω => brown_dyadic_mono (fun s => ENNReal.ofReal (B s ω ^ 2)) T hij
  rw [h1, h2]
  exact iSup_le fun j => brown_sup_grid hm h T (by positivity)

/-- **Proposition (law of large numbers).** Let `B` be a Brownian motion. Then for each `T > 0`,
`E[sup_{s ≤ T} B_s²] ≤ 4T`, and `B_t / t → 0` almost surely as `t → ∞`.

In Lean: the first mean is the integral of a function with values in `[0, ∞]`. -/
@[book "prop:brown-lln"]
theorem brown_lln [IsProbabilityMeasure P] (hB : BrownMotion B P) :
    (∀ T : ℝ≥0, 0 < T →
      ∫⁻ ω, ⨆ s : Set.Iic T, ENNReal.ofReal (B s ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * T)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / t) atTop (𝓝 0) := by
  refine ⟨fun T hT => brown_sup_sq hB hT, ?_⟩
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (((4 : ℝ) ^ n)⁻¹) *
    ⨆ s : Set.Iic ((2 : ℝ≥0) ^ (n + 1)), ENNReal.ofReal (B s ω ^ 2)
  have hp : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n =>
    (brown_sup_aemeasurable hB (hp (n + 1))).const_mul _
  have hY1 : ∀ n, ∫⁻ ω, Y n ω ∂P ≤ ENNReal.ofReal (8 * (1 / 2) ^ n) := by
    intro n
    have h1 : ∫⁻ ω, Y n ω ∂P = ENNReal.ofReal (((4 : ℝ) ^ n)⁻¹) *
        ∫⁻ ω, ⨆ s : Set.Iic ((2 : ℝ≥0) ^ (n + 1)), ENNReal.ofReal (B s ω ^ 2) ∂P :=
      lintegral_const_mul'' _ (brown_sup_aemeasurable hB (hp (n + 1)))
    rw [h1]
    refine (mul_le_mul_right (brown_sup_sq hB (hp (n + 1))) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    have e : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [e, one_div, inv_pow, pow_succ]
    field_simp
    norm_num
  have hY2 : ∑' n, ∫⁻ ω, Y n ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (Pi.le_def.2 hY1))
    have hs : Summable fun n : ℕ => 8 * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
    exact hs.tsum_ofReal_ne_top
  filter_upwards [brown_tendsto_of_tsum hYm hY2] with ω hω
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h1 : ∀ᶠ n in atTop, Y n ω < ENNReal.ofReal (ε ^ 2) :=
    hω.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨2 ^ N, fun t ht => ?_⟩
  have ht1 : (1 : ℝ≥0) ≤ t := (one_le_pow₀ one_le_two).trans ht
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ht1 (one_lt_two (α := ℝ≥0))
  have hnN : N ≤ n := by
    have h3 : (2 : ℝ≥0) ^ N < 2 ^ (n + 1) := lt_of_le_of_lt ht hn2
    exact Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ one_lt_two).1 h3)
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (NNReal.coe_le_coe.2 ht1)
  have h4 : ENNReal.ofReal ((B t ω / t) ^ 2) ≤ Y n ω := by
    have h5 : (B t ω / t) ^ 2 ≤ ((4 : ℝ) ^ n)⁻¹ * B t ω ^ 2 := by
      have h6 : (4 : ℝ) ^ n ≤ (t : ℝ) ^ 2 := by
        have h7 : (2 : ℝ) ^ n ≤ t := by exact_mod_cast hn1
        calc (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ (t : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
      rw [div_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h6) (sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal h5).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (le_iSup (fun s : Set.Iic ((2 : ℝ≥0) ^ (n + 1)) =>
      ENNReal.ofReal (B s ω ^ 2)) ⟨t, hn2.le⟩) _
  have h8 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (h4.trans_lt (hN n hnN))
  rw [dist_zero_right, Real.norm_eq_abs]
  exact abs_lt_of_sq_lt_sq h8 hε.le

end Lln

/-! ### The invariance theorem -/

section Invariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem brown_inv_tendsto : Tendsto (fun t : ℝ≥0 => 1 / t) (𝓝[≠] 0) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hM : (0 : ℝ≥0) < M + 1 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.2 hM))] with t ht ht2
  have ht0 : 0 < t := pos_iff_ne_zero.2 ht
  rw [one_div]
  exact le_self_add.trans ((le_inv_comm₀ hM ht0).2 (le_of_lt ht2))

/-- **Theorem (invariance of Brownian motion).** Let `B` be a Brownian motion. Then each of the
following is a Brownian motion.

1. Symmetry: `(-B_t)`.
2. Scaling: `(c^{-1/2} B_{ct})` for each `c > 0`.
3. Shift: `(B_{s+t} - B_s)` for each `s ≥ 0`. It is independent of `ℱ_s = σ(B_u : u ≤ s)`.
4. Time inversion: `X₀ = 0` and `X_t = t B_{1/t}` for `t > 0`.

In Lean: `ℱ_s` is `brownPast B s`. -/
@[book "thm:brown-invariance"]
theorem brown_invariance [IsProbabilityMeasure P] (hB : BrownMotion B P) :
    BrownMotion (fun t ω => -B t ω) P ∧
    (∀ c : ℝ≥0, 0 < c → BrownMotion (fun t ω => (√(c : ℝ))⁻¹ * B (c * t) ω) P) ∧
    (∀ s : ℝ≥0, BrownMotion (fun t ω => B (s + t) ω - B s ω) P ∧
      Indep (brownPast B s)
        (⨆ t : ℝ≥0, MeasurableSpace.comap (fun ω => B (s + t) ω - B s ω) inferInstance) P) ∧
    BrownMotion (fun t ω => if t = 0 then 0 else t * B (1 / t) ω) P := by
  obtain ⟨hm, h⟩ := brown_motion_iff.1 hB
  refine ⟨brown_motion_iff.2 ⟨fun t => (hm t).neg, h.neg⟩,
    fun c hc => brown_motion_iff.2 ⟨fun t => (hm _).const_mul _, h.smul hc.ne'⟩,
    fun s => ⟨brown_motion_iff.2 ⟨fun t => (hm _).sub (hm _), h.shift s⟩,
      brown_shift_indep h.toIsPreBrownianReal s⟩, ?_⟩
  have e : (fun (t : ℝ≥0) ω => if t = 0 then (0 : ℝ) else t * B (1 / t) ω) =
      fun (t : ℝ≥0) ω => (t : ℝ) * B (1 / t) ω := by
    funext t ω
    split_ifs with ht
    · rw [ht, NNReal.coe_zero, zero_mul]
    · rfl
  rw [e]
  refine ⟨brown_laws_iff.2 ⟨fun t => (hm _).const_mul _, h.toIsPreBrownianReal.inv⟩, ?_⟩
  filter_upwards [h.cont, (brown_lln hB).2] with ω hω hlim
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t = 0
  · rw [ht, continuousAt_iff_punctured_nhds]
    have e0 : ((0 : ℝ≥0) : ℝ) * B (1 / 0) ω = 0 := by rw [NNReal.coe_zero, zero_mul]
    rw [e0]
    refine (hlim.comp brown_inv_tendsto).congr fun s => ?_
    change B (1 / s) ω / ((1 / s : ℝ≥0) : ℝ) = s * B (1 / s) ω
    rw [NNReal.coe_div, NNReal.coe_one, div_div_eq_mul_div, div_one, mul_comm]
  · have h1 : ContinuousAt (fun s : ℝ≥0 => 1 / s) t := continuousAt_const.div continuousAt_id ht
    have h2 : ContinuousAt (fun s : ℝ≥0 => B (1 / s) ω) t :=
      ContinuousAt.comp (g := fun u => B u ω) hω.continuousAt h1
    exact NNReal.continuous_coe.continuousAt.mul h2

/-- An event of the past up to every time `ε > 0` is independent of the path at finitely many
times. -/
theorem brown_germ_fdd [IsProbabilityMeasure P] (hB : BrownMotion B P) {A : Set Ω}
    (hA : ∀ t : ℝ≥0, 0 < t → MeasurableSet[brownPast B t] A) (I : Finset ℝ≥0) :
    (P.restrict A).map (fun ω => I.restrict fun t => B t ω) =
      P A • P.map fun ω => I.restrict fun t => B t ω := by
  obtain ⟨hm, h⟩ := brown_laws_iff.1 hB.laws
  have hAm : MeasurableSet A := brown_past_le hm 1 A (hA 1 one_pos)
  let R : Ω → I → ℝ := fun ω => I.restrict fun t => B t ω
  have hR : Measurable R := Measurable.of_eval fun i => hm i
  let e : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W : ℕ → Ω → I → ℝ := fun n ω => I.restrict fun t => B (e n + t) ω - B (e n) ω
  have hW : ∀ n, Measurable (W n) := fun n => Measurable.of_eval fun i => (hm _).sub (hm _)
  have h1 : ∀ n, (P.restrict A).map (W n) = P A • P.map (W n) := by
    intro n
    have h2 := hA (e n) (he0 n)
    rw [brown_past_eq] at h2
    obtain ⟨D, hD, hDA⟩ := h2
    refine Measure.ext fun E hE => ?_
    have h3 := (h.indepFun_shift (e n)).measure_inter_preimage_eq_mul (I.restrict ⁻¹' E) D
      (Finset.measurable_restrict I hE) hD
    rw [hDA] at h3
    rw [Measure.map_apply (hW n) hE, Measure.restrict_apply (hW n hE), smul_apply,
      Measure.map_apply (hW n) hE, smul_eq_mul, mul_comm]
    exact h3
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (R ω)) := by
    filter_upwards [hB.continuous, h.eval_zero_ae_eq_zero] with ω hω h0
    refine tendsto_pi_nhds.2 fun i => ?_
    have h2 : Tendsto (fun n => B (e n + i) ω - B (e n) ω) atTop
        (𝓝 (B (0 + (i : ℝ≥0)) ω - B 0 ω)) :=
      ((hω.tendsto _).comp (he.add_const _)).sub ((hω.tendsto _).comp he)
    rw [zero_add, h0, sub_zero] at h2
    exact h2
  have : IsFiniteMeasure (P A • P.map R) := Measure.smul_finite _ (measure_ne_top P A)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hc : ∀ Q : Measure Ω, IsFiniteMeasure Q → Q ≪ P →
      Tendsto (fun n => ∫ ω, f (W n ω) ∂Q) atTop (𝓝 (∫ ω, f (R ω) ∂Q)) := by
    intro Q hQ hQP
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hW n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _) (hQP.ae_le ?_)
    filter_upwards [hlim] with ω hω
    exact (f.continuous.tendsto _).comp hω
  have hfm : ∀ Q : Measure (I → ℝ), AEStronglyMeasurable f Q := fun Q =>
    f.continuous.measurable.aestronglyMeasurable
  have h4 : ∀ n, ∫ ω, f (W n ω) ∂(P.restrict A) = (P A).toReal * ∫ ω, f (W n ω) ∂P := by
    intro n
    have h5 : ∫ x, f x ∂((P.restrict A).map (W n)) = ∫ x, f x ∂(P A • P.map (W n)) := by rw [h1]
    rw [integral_smul_measure, integral_map (hW n).aemeasurable (hfm _),
      integral_map (hW n).aemeasurable (hfm _)] at h5
    exact h5
  have h6 := tendsto_nhds_unique
    (hc (P.restrict A) inferInstance Measure.restrict_le_self.absolutelyContinuous)
    (((hc P inferInstance Measure.AbsolutelyContinuous.rfl).const_mul (P A).toReal).congr
      fun n => (h4 n).symm)
  rw [integral_smul_measure, integral_map hR.aemeasurable (hfm _),
    integral_map hR.aemeasurable (hfm _)]
  exact h6

/-- **Proposition (Blumenthal's zero-one law).** Let `ℱ_{0+} = ⋂_{t > 0} σ(B_s : s ≤ t)`. Each
event in `ℱ_{0+}` has the probability `0` or `1`. -/
@[book "prop:brown-blumenthal"]
theorem brown_blumenthal [IsProbabilityMeasure P] (hB : BrownMotion B P) {A : Set Ω}
    (hA : MeasurableSet[⨅ t : Set.Ioi (0 : ℝ≥0), brownPast B t] A) : P A = 0 ∨ P A = 1 := by
  have hA' : ∀ t : ℝ≥0, 0 < t → MeasurableSet[brownPast B t] A := fun t ht =>
    MeasurableSpace.measurableSet_iInf.1 hA ⟨t, ht⟩
  have hm := hB.laws.gaussian.measurable
  have hAm : MeasurableSet A := brown_past_le hm 1 A (hA' 1 one_pos)
  let V : Ω → ℝ≥0 → ℝ := fun ω t => B t ω
  have hV : Measurable V := Measurable.of_eval fun t => hm t
  have : IsFiniteMeasure (P A • P.map V) := Measure.smul_finite _ (measure_ne_top P A)
  have h1 : (P.restrict A).map V = P A • P.map V := by
    refine IsProjectiveLimit.unique
      (P := fun I => (P.restrict A).map fun ω => I.restrict fun t => B t ω) (fun I => ?_)
      (fun I => ?_)
    · exact Measure.map_map (Finset.measurable_restrict I) hV
    · rw [Measure.map_smul _ (Finset.measurable_restrict I).aemeasurable,
        Measure.map_map (Finset.measurable_restrict I) hV]
      exact (brown_germ_fdd hB hA' I).symm
  have h2 : MeasurableSet[MeasurableSpace.comap V inferInstance] A := by
    have h3 : brownPast B 1 ≤ MeasurableSpace.comap V inferInstance := by
      rw [MeasurableSpace.comap_process_pi fun t ω => B t ω]
      exact iSup_le fun s => le_iSup (fun t => MeasurableSpace.comap (B t) inferInstance) (s : ℝ≥0)
    exact h3 A (hA' 1 one_pos)
  obtain ⟨D, hD, hDA⟩ := h2
  have h4 : (P.restrict A).map V D = (P A • P.map V) D := by rw [h1]
  rw [Measure.map_apply hV hD, smul_apply, Measure.map_apply hV hD, hDA,
    Measure.restrict_apply hAm, inter_self, smul_eq_mul] at h4
  rcases eq_or_ne (P A) 0 with h0 | h0
  · exact Or.inl h0
  · refine Or.inr ((ENNReal.mul_right_inj h0 (measure_ne_top P A)).1 ?_)
    rw [mul_one]
    exact h4.symm

end Invariance

end Math3.P3
