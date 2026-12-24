/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration
import Math3.Core

/-!
# P4 Chapter 7: Renewal theory

This module states and proves results of Chapter 7 of the volume P4.

* Renewal processes, the counting process `N_t` and the renewal function `U(t) = E N_t`.
* The bounds `P(N_t ≥ n) ≤ e^t q^n` and `U(t) ≤ q e^t / (1 - q)` with `q = E e^{-X}`.
* A solver for the renewal equation on a grid, by the trapezoidal rule.
* Arithmetic laws and their span.
* Direct Riemann integrability, and the fact that a decreasing integrable function has it.
* A run of a renewal process up to a time `t`, with the age and the residual life.
* Regenerative processes.
* A run of the M/G/1 queue by the departure times, and the Lindley recursion.

Not stated here: the elementary renewal theorem, the renewal equation and its solution, the
central limit theorem for renewal counts, Blackwell's renewal theorem, the key renewal theorem,
the limit laws of the age and the residual life, the renewal reward theorem, the long-run
fractions of time of a regenerative process, Little's law, the Pollaczek-Khinchine formula and
the central limit theorem for Markov chains.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

section Renewal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The renewal time `S_n = X_1 + ⋯ + X_n`. Here `X i` is the gap `X_{i+1}`, so `S_0 = 0`. -/
def renewalTimeBook (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range n, X i ω

/-- The count `N_t = max {n ≥ 0 : S_n ≤ t}`, as a supremum in `ℝ≥0∞`. -/
noncomputable def renewalCountBook (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : renewalTimeBook X n ω ≤ t), (n : ℝ≥0∞)

/-- **Definition (renewal process).** Let `X_1, X_2, …` be i.i.d. random variables with
`P(X_1 > 0) = 1` and the mean `μ = E[X_1] ∈ (0, ∞]`. Let `S_0 = 0` and
`S_n = X_1 + ⋯ + X_n`. The sequence `(S_n)` is a renewal process with the gaps `X_n` and the
renewal times `S_1, S_2, …`. Its counting process is `N_t = max {n ≥ 0 : S_n ≤ t}` for
`t ≥ 0`.

In Lean: `X i` is the gap `X_{i+1}`. The predicate asks that the gaps are measurable and
independent, that they have the law of `X 0`, and that `X 0 > 0` almost surely. For such gaps
the mean lies in `(0, ∞]`, so it is not a separate condition. The renewal times are
`renewalTimeBook X n` and the count is `renewalCountBook X t`. The count is the supremum of the
`n` with `S_n ≤ t`, and this is the maximum when the set of these `n` is finite. -/
@[book "def:renw-process"]
def IsRenewalProcessBook (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
    ∀ᵐ ω ∂P, 0 < X 0 ω

/-- **Definition (renewal function).** The renewal function is `U(t) = E[N_t]` for `t ≥ 0`.

In Lean: the expectation is the integral `∫⁻` in `ℝ≥0∞` of the count `renewalCountBook`. -/
@[book "def:renw-function"]
noncomputable def renewalFunctionBook (P : Measure Ω) (X : ℕ → Ω → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, renewalCountBook X t ω ∂P

/-- The number `q = E[e^{-X}]` for a gap `X`, in `ℝ≥0∞`. -/
noncomputable def gapLaplaceBook (P : Measure Ω) (X : ℕ → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (-X 0 ω)) ∂P

theorem measurable_renewalTimeBook {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (renewalTimeBook X n) :=
  Finset.measurable_sum (range n) fun i _ ↦ hX i

theorem renewalTimeBook_mono {X : ℕ → Ω → ℝ} {ω : Ω} (h : ∀ i, 0 ≤ X i ω) :
    Monotone fun n ↦ renewalTimeBook X n ω := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun i _ _ ↦ h i

theorem IsRenewalProcessBook.ae_pos {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (h : IsRenewalProcessBook P X) : ∀ᵐ ω ∂P, ∀ i, 0 < X i ω :=
  ae_all_iff.2 fun i ↦ (h.2.2.1 i).symm.ae_mem_snd (t := Set.Ioi 0) measurableSet_Ioi h.2.2.2

theorem gapLaplaceBook_lt_one {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h : IsRenewalProcessBook P X) : gapLaplaceBook P X < 1 := by
  obtain ⟨-, -, -, hpos⟩ := h
  have hlt : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-X 0 ω)) < 1 := hpos.mono fun ω hω ↦
    ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hω))
  have hfin : gapLaplaceBook P X ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc gapLaplaceBook P X ≤ ∫⁻ _, 1 ∂P := lintegral_mono_ae (hlt.mono fun ω hω ↦ hω.le)
      _ = 1 := by simp
  calc gapLaplaceBook P X < ∫⁻ _, 1 ∂P :=
        lintegral_strict_mono (IsProbabilityMeasure.ne_zero P) aemeasurable_const hfin hlt
    _ = 1 := by simp

/-- The bound of Chernoff: `P(S_n ≤ t) ≤ e^t q^n`. -/
theorem renewalTime_chernoff_book {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (h : IsRenewalProcessBook P X) (t : ℝ) (n : ℕ) :
    P {ω | renewalTimeBook X n ω ≤ t} ≤
      ENNReal.ofReal (Real.exp t) * gapLaplaceBook P X ^ n := by
  obtain ⟨hX, hind, hid, -⟩ := h
  have hm : MeasurableSet {ω | renewalTimeBook X n ω ≤ t} :=
    measurableSet_le (measurable_renewalTimeBook hX n) measurable_const
  have hYm : ∀ i, Measurable fun ω ↦ ENNReal.ofReal (Real.exp (-X i ω)) := fun i ↦
    (Real.measurable_exp.comp (hX i).neg).ennreal_ofReal
  have hg : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x)) :=
    (Real.measurable_exp.comp measurable_neg).ennreal_ofReal
  have hYind : iIndepFun (fun i ω ↦ ENNReal.ofReal (Real.exp (-X i ω))) P :=
    hind.comp (fun _ x ↦ ENNReal.ofReal (Real.exp (-x))) fun _ ↦ hg
  have hYq : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (-X i ω)) ∂P = gapLaplaceBook P X :=
    fun i ↦ ((hid i).comp hg).lintegral_eq
  have key : ∀ ω, ENNReal.ofReal (Real.exp (t - renewalTimeBook X n ω)) =
      ENNReal.ofReal (Real.exp t) * ∏ i ∈ range n, ENNReal.ofReal (Real.exp (-X i ω)) := by
    intro ω
    unfold renewalTimeBook
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Real.exp_add, Real.exp_sum,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
  calc P {ω | renewalTimeBook X n ω ≤ t}
      = ∫⁻ ω, Set.indicator {ω | renewalTimeBook X n ω ≤ t} 1 ω ∂P :=
        (lintegral_indicator_one hm).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t - renewalTimeBook X n ω)) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ {ω | renewalTimeBook X n ω ≤ t}
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (sub_nonneg.2 hω))
        · rw [Set.indicator_of_notMem hω]
          exact zero_le
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp t) *
          ∏ i ∈ range n, ENNReal.ofReal (Real.exp (-X i ω)) ∂P := lintegral_congr key
    _ = ENNReal.ofReal (Real.exp t) *
          ∫⁻ ω, ∏ i ∈ range n, ENNReal.ofReal (Real.exp (-X i ω)) ∂P :=
        lintegral_const_mul _ (Finset.measurable_prod _ fun i _ ↦ hYm i)
    _ = ENNReal.ofReal (Real.exp t) *
          ∏ i ∈ range n, ∫⁻ ω, ENNReal.ofReal (Real.exp (-X i ω)) ∂P :=
        congrArg (fun x ↦ ENNReal.ofReal (Real.exp t) * x)
          (lintegral_prod_eq_prod_lintegral_of_indepFun (range n) _ hYind hYm)
    _ = ENNReal.ofReal (Real.exp t) * gapLaplaceBook P X ^ n := by
        simp only [hYq, Finset.prod_const, Finset.card_range]

/-- **Proposition (the renewal function is finite).** Let `q = E[e^{-X}]`. Then `q < 1`, and
for all `t ≥ 0` and `n ≥ 1`, `P(N_t ≥ n) ≤ e^t q^n` and `U(t) ≤ q e^t / (1 - q) < ∞`. So all
moments of `N_t` are finite. For `s, h ≥ 0`, `U(s + h) - U(s) ≤ 1 + U(h)`.

In Lean: The bound on `P(N_t ≥ n)` is proved for all `n`, and the bound on `U(t)` is proved in
`ℝ≥0∞`.

Partial: The finite moments of `N_t` and the window bound `U(s + h) - U(s) ≤ 1 + U(h)` are left
out. -/
@[book "prop:renw-finite"]
theorem renewal_finite_book {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h : IsRenewalProcessBook P X) {t : ℝ} (ht : 0 ≤ t) :
    gapLaplaceBook P X < 1 ∧
      (∀ n : ℕ, P {ω | (n : ℝ≥0∞) ≤ renewalCountBook X t ω} ≤
        ENNReal.ofReal (Real.exp t) * gapLaplaceBook P X ^ n) ∧
      renewalFunctionBook P X t ≤
        ENNReal.ofReal (Real.exp t) * gapLaplaceBook P X * (1 - gapLaplaceBook P X)⁻¹ ∧
      renewalFunctionBook P X t < ∞ := by
  have hq := gapLaplaceBook_lt_one h
  have hpos := h.ae_pos
  have hS := measurable_renewalTimeBook h.1
  have htail : ∀ n : ℕ, P {ω | (n : ℝ≥0∞) ≤ renewalCountBook X t ω} ≤
      P {ω | renewalTimeBook X n ω ≤ t} := by
    intro n
    refine measure_mono_ae (hpos.mono fun ω hω (hn : (n : ℝ≥0∞) ≤ renewalCountBook X t ω) ↦ ?_)
    change renewalTimeBook X n ω ≤ t
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [renewalTimeBook, Finset.range_zero, Finset.sum_empty] at hlt
      linarith
    · have hb : renewalCountBook X t ω ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
        unfold renewalCountBook
        refine iSup₂_le fun m hm ↦ ?_
        have hmn : m < n := by
          by_contra hc
          rw [not_lt] at hc
          have := renewalTimeBook_mono (fun i ↦ (hω i).le) hc
          linarith
        exact Nat.cast_le.2 (by omega)
      have := Nat.cast_le.1 (le_trans hn hb)
      omega
  have hm : ∀ m : ℕ, MeasurableSet {ω | renewalTimeBook X (m + 1) ω ≤ t} := fun m ↦
    measurableSet_le (hS _) measurable_const
  have hcount : renewalFunctionBook P X t ≤
      ∑' m : ℕ, P {ω | renewalTimeBook X (m + 1) ω ≤ t} := by
    calc renewalFunctionBook P X t
        ≤ ∫⁻ ω, ∑' m : ℕ, Set.indicator {ω | renewalTimeBook X (m + 1) ω ≤ t} 1 ω ∂P := by
          unfold renewalFunctionBook
          refine lintegral_mono_ae (hpos.mono fun ω hω ↦ ?_)
          unfold renewalCountBook
          refine iSup₂_le fun n hn ↦ ?_
          have h1 : ∀ m ∈ range n,
              Set.indicator {ω | renewalTimeBook X (m + 1) ω ≤ t} (1 : Ω → ℝ≥0∞) ω = 1 := by
            intro m hm'
            rw [Set.indicator_of_mem (show ω ∈ {ω | renewalTimeBook X (m + 1) ω ≤ t} from
              le_trans (renewalTimeBook_mono (fun i ↦ (hω i).le) (Finset.mem_range.1 hm')) hn),
              Pi.one_apply]
          calc (n : ℝ≥0∞)
              = ∑ m ∈ range n, Set.indicator {ω | renewalTimeBook X (m + 1) ω ≤ t} 1 ω := by
                rw [Finset.sum_congr rfl h1]
                simp
            _ ≤ _ := sum_le_tsum _
      _ = ∑' m : ℕ, P {ω | renewalTimeBook X (m + 1) ω ≤ t} := by
          rw [lintegral_tsum fun m ↦ (measurable_one.indicator (hm m)).aemeasurable]
          exact tsum_congr fun m ↦ lintegral_indicator_one (hm m)
  have hsum : ∑' m : ℕ, P {ω | renewalTimeBook X (m + 1) ω ≤ t} ≤
      ENNReal.ofReal (Real.exp t) * gapLaplaceBook P X * (1 - gapLaplaceBook P X)⁻¹ := by
    calc ∑' m : ℕ, P {ω | renewalTimeBook X (m + 1) ω ≤ t}
        ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp t) * gapLaplaceBook P X ^ (m + 1) :=
          tsum_le_tsum fun m ↦ renewalTime_chernoff_book h t (m + 1)
      _ = _ := by
          simp_rw [pow_succ']
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          ring
  have hfin : ENNReal.ofReal (Real.exp t) * gapLaplaceBook P X *
      (1 - gapLaplaceBook P X)⁻¹ < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hq.trans ENNReal.one_lt_top))
      (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq))
  exact ⟨hq, fun n ↦ (htail n).trans (renewalTime_chernoff_book h t n), hcount.trans hsum,
    (hcount.trans hsum).trans_lt hfin⟩

end Renewal

section Equation

/-- **Algorithm (solve a renewal equation on a grid).** The integral is replaced by the
trapezoidal rule. The unknown `Z(mh)` occurs in the term with `s = 0` and is moved to the left
side. The cost is of the order `n^2`. `Equation` solves `Z(t) = z(t) + ∫_0^t Z(t - s) f(s) ds`
at the times `0, h, …, nh`, where `f` is the density of the gaps.

In Lean: `renewalEquationBook z f h m` is the value `Z[m]` of the program, for every `m`.
The spec `renewalEquationBook_spec` shows that the values satisfy the trapezoidal form of the
equation, `Z_m = z(mh) + h (Z_m f(0) / 2 + ∑_{0<j<m} Z_{m-j} f(jh) + Z_0 f(mh) / 2)`, when
`1 - h f(0) / 2 ≠ 0`. -/
@[book "alg:renw-equation"]
noncomputable def renewalEquationBook (z f : ℝ → ℝ) (h : ℝ) : ℕ → ℝ
  | 0 => z 0
  | m + 1 => (z ((m + 1 : ℕ) * h) + h * (renewalEquationBook z f h 0 * f ((m + 1 : ℕ) * h) / 2 +
      ∑ j ∈ range m, renewalEquationBook z f h (m - j) * f ((j + 1 : ℕ) * h))) /
      (1 - h * f 0 / 2)
termination_by m => m
decreasing_by all_goals omega

theorem renewalEquationBook_succ (z f : ℝ → ℝ) (h : ℝ) (m : ℕ) :
    renewalEquationBook z f h (m + 1) =
      (z ((m + 1 : ℕ) * h) + h * (renewalEquationBook z f h 0 * f ((m + 1 : ℕ) * h) / 2 +
        ∑ j ∈ range m, renewalEquationBook z f h (m - j) * f ((j + 1 : ℕ) * h))) /
        (1 - h * f 0 / 2) := by
  rw [renewalEquationBook.eq_2]

theorem renewalEquationBook_spec (z f : ℝ → ℝ) (h : ℝ) (hd : 1 - h * f 0 / 2 ≠ 0) (m : ℕ) :
    renewalEquationBook z f h (m + 1) = z ((m + 1 : ℕ) * h) +
      h * (renewalEquationBook z f h (m + 1) * f 0 / 2 +
        ∑ j ∈ range m, renewalEquationBook z f h (m - j) * f ((j + 1 : ℕ) * h) +
        renewalEquationBook z f h 0 * f ((m + 1 : ℕ) * h) / 2) := by
  have e := renewalEquationBook_succ z f h m
  rw [eq_div_iff hd] at e
  linear_combination e

end Equation

section Arithmetic

/-- **Definition (arithmetic law).** The law of `X > 0` is an arithmetic law if
`P(X ∈ {d, 2d, 3d, …}) = 1` for some `d > 0`. The largest such `d` is the span of the law.
Otherwise the law is non-arithmetic.

In Lean: `μ` is the law of `X`. The span is `spanBook μ`, the supremum of these `d`. -/
@[book "def:renw-arithmetic"]
def IsArithmeticBook (μ : Measure ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂μ, x ∈ Set.range fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * d

/-- The span of an arithmetic law: the largest `d` with `P(X ∈ {d, 2d, …}) = 1`. -/
noncomputable def spanBook (μ : Measure ℝ) : ℝ :=
  sSup {d : ℝ | 0 < d ∧ ∀ᵐ x ∂μ, x ∈ Set.range fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * d}

end Arithmetic

section DirectRiemann

/-- The supremum of `|z|` on `[kδ, (k + 1)δ)`, in `ℝ≥0∞`. -/
noncomputable def driSupBook (z : ℝ → ℝ) (δ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ s ∈ Set.Ico ((k : ℝ) * δ) ((k + 1) * δ), ENNReal.ofReal |z s|

/-- The difference `sup z - inf z` on `[kδ, (k + 1)δ)`, as the supremum of `z s - z s'`. -/
noncomputable def driOscBook (z : ℝ → ℝ) (δ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ s ∈ Set.Ico ((k : ℝ) * δ) ((k + 1) * δ), ⨆ s' ∈ Set.Ico ((k : ℝ) * δ) ((k + 1) * δ),
    ENNReal.ofReal (z s - z s')

/-- **Definition (direct Riemann integrability).** For `z : [0, ∞) → ℝ` and `δ > 0` let
`z̄_k` and `z_k` be the supremum and the infimum of `z` on `[kδ, (k + 1)δ)`. The function `z`
is directly Riemann integrable if `δ ∑_k sup_{[kδ, (k+1)δ)} |z| < ∞` for each `δ > 0`, and
`δ ∑_{k=0}^∞ (z̄_k - z_k) → 0` as `δ → 0`.

In Lean: the sums are in `ℝ≥0∞`. The difference `z̄_k - z_k` is `driOscBook z δ k`, the
supremum of `z s - z s'` for `s, s'` in the interval, which is the same number when `z` is
bounded on the interval. The limit is taken for `δ → 0` with `δ > 0`. -/
@[book "def:renw-dri"]
def IsDirectlyRiemannBook (z : ℝ → ℝ) : Prop :=
  (∀ δ > 0, ENNReal.ofReal δ * ∑' k, driSupBook z δ k ≠ ∞) ∧
    Tendsto (fun δ ↦ ENNReal.ofReal δ * ∑' k, driOscBook z δ k) (𝓝[>] 0) (𝓝 0)

/-- **Lemma (decreasing functions).** Let `z ≥ 0` be decreasing with `z(0) < ∞` and
`∫_0^∞ z(s) ds < ∞`. Then `z` is directly Riemann integrable.

In Lean: `z` is decreasing on `[0, ∞)`, `z ≥ 0` there, and `z` is integrable on `(0, ∞)`. -/
@[book "lem:renw-dri-monotone"]
theorem isDirectlyRiemannBook_of_antitone {z : ℝ → ℝ} (hz : ∀ s, 0 ≤ s → 0 ≤ z s)
    (hmono : AntitoneOn z (Set.Ici 0)) (hint : IntegrableOn z (Set.Ioi 0)) :
    IsDirectlyRiemannBook z := by
  have hI : ∀ δ : ℝ, 0 < δ → ∀ (k : ℕ) (s : ℝ), s ∈ Set.Ico ((k : ℝ) * δ) ((k + 1) * δ) →
      0 ≤ s ∧ z s ≤ z (k * δ) ∧ z ((k + 1) * δ) ≤ z s := by
    intro δ hδ k s hs
    have h0 : 0 ≤ (k : ℝ) * δ := by positivity
    refine ⟨h0.trans hs.1, hmono (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans hs.1)) hs.1,
      hmono (Set.mem_Ici.2 (h0.trans hs.1)) (Set.mem_Ici.2 (by positivity)) hs.2.le⟩
  have hsup : ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, driSupBook z δ k ≤ ENNReal.ofReal (z (k * δ)) := by
    intro δ hδ k
    refine iSup₂_le fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h0, h1, -⟩ := hI δ hδ k s hs
    rw [abs_of_nonneg (hz s h0)]
    exact h1
  have hosc : ∀ δ : ℝ, 0 < δ → ∀ k : ℕ,
      driOscBook z δ k ≤ ENNReal.ofReal (z (k * δ) - z (((k + 1 : ℕ) : ℝ) * δ)) := by
    intro δ hδ k
    refine iSup₂_le fun s hs ↦ iSup₂_le fun s' hs' ↦ ENNReal.ofReal_le_ofReal ?_
    have h1 := (hI δ hδ k s hs).2.1
    have h2 := (hI δ hδ k s' hs').2.2
    push_cast
    linarith
  have htel : ∀ δ : ℝ, 0 < δ → ∑' k, driOscBook z δ k ≤ ENNReal.ofReal (z 0) := by
    intro δ hδ
    refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
    have hnn : ∀ k ∈ range n, 0 ≤ z (k * δ) - z (((k + 1 : ℕ) : ℝ) * δ) := by
      intro k _
      have h0 : 0 ≤ (k : ℝ) * δ := by positivity
      have h1 : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        nlinarith
      exact sub_nonneg.2 (hmono (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans h1)) h1)
    calc ∑ k ∈ range n, driOscBook z δ k
        ≤ ∑ k ∈ range n, ENNReal.ofReal (z (k * δ) - z (((k + 1 : ℕ) : ℝ) * δ)) :=
          Finset.sum_le_sum fun k _ ↦ hosc δ hδ k
      _ = ENNReal.ofReal (∑ k ∈ range n, (z (k * δ) - z (((k + 1 : ℕ) : ℝ) * δ))) :=
          (ENNReal.ofReal_sum_of_nonneg hnn).symm
      _ ≤ ENNReal.ofReal (z 0) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_range_sub' (fun i : ℕ ↦ z (i * δ)) n]
          have := hz (n * δ) (by positivity)
          simp only [Nat.cast_zero, zero_mul]
          linarith
  have hpartial : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ,
      ∑ k ∈ range n, z (k * δ) ≤ z 0 + δ⁻¹ * ∫ s in Set.Ioi 0, z s := by
    intro δ hδ n
    have hint0 : 0 ≤ ∫ s in Set.Ioi 0, z s :=
      setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hz s (le_of_lt hs)
    have hz0 := hz 0 le_rfl
    have hδi := inv_nonneg.2 hδ.le
    cases n with
    | zero =>
      rw [Finset.sum_range_zero]
      have := mul_nonneg hδi hint0
      linarith
    | succ m =>
      rw [Finset.sum_range_succ']
      have hanti : AntitoneOn (fun x ↦ z (x * δ)) (Set.Icc 0 (0 + (m : ℝ))) :=
        fun a ha b hb hab ↦ hmono (Set.mem_Ici.2 (mul_nonneg ha.1 hδ.le))
          (Set.mem_Ici.2 (mul_nonneg hb.1 hδ.le)) (mul_le_mul_of_nonneg_right hab hδ.le)
      have hs := hanti.sum_le_integral
      simp only [zero_add] at hs
      rw [intervalIntegral.integral_comp_mul_right (f := z) hδ.ne', zero_mul, smul_eq_mul] at hs
      have hle : ∫ x in (0 : ℝ)..m * δ, z x ≤ ∫ s in Set.Ioi 0, z s := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hz s (le_of_lt hs))
          (ae_of_all _ fun x hx ↦ Set.Ioc_subset_Ioi_self hx)
      have := mul_le_mul_of_nonneg_left hle hδi
      simp only [Nat.cast_zero, zero_mul]
      linarith
  have hupper : ∀ δ : ℝ, 0 < δ →
      ∑' k, driSupBook z δ k ≤ ENNReal.ofReal (z 0 + δ⁻¹ * ∫ s in Set.Ioi 0, z s) := by
    intro δ hδ
    refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
    calc ∑ k ∈ range n, driSupBook z δ k ≤ ∑ k ∈ range n, ENNReal.ofReal (z (k * δ)) :=
          Finset.sum_le_sum fun k _ ↦ hsup δ hδ k
      _ = ENNReal.ofReal (∑ k ∈ range n, z (k * δ)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hz _ (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hpartial δ hδ n)
  refine ⟨fun δ hδ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hupper δ hδ)), ?_⟩
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ * z 0)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ δ * z 0) (𝓝 0) (𝓝 (0 * z 0)) := tendsto_id.mul_const _
    rw [zero_mul] at h0
    have h1 := (ENNReal.tendsto_ofReal h0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  rw [ENNReal.ofReal_mul hδ'.le]
  gcongr
  exact htel δ hδ'

end DirectRiemann

section Simulate

/-- One step of the run: the gap `g i` is drawn after the time `last`. -/
noncomputable def renewalSimAuxBook (g : ℕ → ℝ) (t : ℝ) :
    ℕ → ℕ → ℝ → List ℝ → Option (List ℝ × ℝ × ℝ)
  | 0, _, _, _ => none
  | fuel + 1, i, last, times =>
    if t < last + g i then some (times, t - last, last + g i - t)
    else renewalSimAuxBook g t fuel (i + 1) (last + g i) (times ++ [last + g i])

theorem renewalSimAuxBook_spec (g : ℕ → ℝ) (t : ℝ) :
    ∀ (fuel i : ℕ) (last : ℝ) (times ts : List ℝ) (a r : ℝ),
      renewalSimAuxBook g t fuel i last times = some (ts, a, r) → ∃ j, a + r = g j ∧ 0 < r
  | 0, _, _, _, _, _, _, h => by simp [renewalSimAuxBook] at h
  | fuel + 1, i, last, times, ts, a, r, h => by
    rw [renewalSimAuxBook] at h
    split_ifs at h with ht
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨i, by ring, by linarith⟩
    · exact renewalSimAuxBook_spec g t fuel _ _ _ ts a r h

/-- **Algorithm (simulate a renewal process).** The gaps are drawn until the sum passes `t`.
The last gap gives the age and the residual life at the time `t`. `Simulate` returns the
renewal times in `(0, t]`, and the age and the residual life at the time `t`.

In Lean: the gaps are given as a sequence `g`, and `fuel` bounds the number of draws; the value
is `none` when the fuel runs out. The spec `renewalSimulateBook_spec` shows that the age and
the residual life add up to the last gap, and that the residual life is positive. -/
@[book "alg:renw-simulate"]
noncomputable def renewalSimulateBook (g : ℕ → ℝ) (t : ℝ) (fuel : ℕ) :
    Option (List ℝ × ℝ × ℝ) :=
  renewalSimAuxBook g t fuel 0 0 []

theorem renewalSimulateBook_spec {g : ℕ → ℝ} {t : ℝ} {fuel : ℕ} {ts : List ℝ} {a r : ℝ}
    (h : renewalSimulateBook g t fuel = some (ts, a, r)) : ∃ j, a + r = g j ∧ 0 < r :=
  renewalSimAuxBook_spec g t fuel 0 0 [] ts a r h

end Simulate

section Regenerative

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- The cycle `(X_n, (Q_{S_{n-1} + s})_{0 ≤ s < X_n})`, with the path written on `[0, 1)` as
`u ↦ Q_{S_{n-1} + u X_n}`. Here `X n` is the gap `X_{n+1}`. -/
def renewalCycleBook (Q : ℝ → Ω → E) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ℝ × (Set.Ico (0 : ℝ) 1 → E) :=
  (X n ω, fun u ↦ Q (renewalTimeBook X n ω + (u : ℝ) * X n ω) ω)

/-- **Definition (regenerative process).** Let `(Q_t)_{t ≥ 0}` be a process with values in a
measurable space `E`, with `(t, ω) ↦ Q_t(ω)` measurable. It is a regenerative process if there
is a renewal process `(S_n)` such that the cycles `(X_n, (Q_{S_{n-1} + s})_{0 ≤ s < X_n})`,
`n ≥ 1`, are i.i.d. The times `S_n` are its regeneration times.

In Lean: the renewal process is given by its gaps `X`. The path of a cycle has the length
`X_n`, so it is written on the fixed interval `[0, 1)` as `u ↦ Q_{S_{n-1} + u X_n}`
(`renewalCycleBook`). Since `X_n > 0`, this pair gives the cycle back. The process is defined
for all real `t`, and only `t ≥ 0` is used. -/
@[book "def:renw-regenerative"]
def IsRegenerativeBook [MeasurableSpace E] (P : Measure Ω) (Q : ℝ → Ω → E)
    (X : ℕ → Ω → ℝ) : Prop :=
  Measurable (fun p : ℝ × Ω ↦ Q p.1 p.2) ∧ IsRenewalProcessBook P X ∧
    iIndepFun (renewalCycleBook Q X) P ∧
    ∀ n, IdentDistrib (renewalCycleBook Q X n) (renewalCycleBook Q X 0) P P

end Regenerative

section MG1

/-- The arrival time `a_n = A_0 + ⋯ + A_n` of the customer `n`, for the gaps `A k`. -/
def mg1ArrivalBook (A : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), A k

/-- The departure time of the customer `n`: `D_0 = a_0 + B_0` and
`D_{n+1} = max(D_n, a_{n+1}) + B_{n+1}`, for the service times `B k`. -/
noncomputable def mg1DepartureBook (A B : ℕ → ℝ) : ℕ → ℝ
  | 0 => mg1ArrivalBook A 0 + B 0
  | n + 1 => max (mg1DepartureBook A B n) (mg1ArrivalBook A (n + 1)) + B (n + 1)

/-- The time in the queue of the customer `n`: `W_n = D_n - B_n - a_n`. -/
noncomputable def mg1QueueWaitBook (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  mg1DepartureBook A B n - B n - mg1ArrivalBook A n

/-- The Lindley recursion `W_{n+1} = max(W_n + B_n - A_{n+1}, 0)`. -/
theorem mg1_lindley_book (A B : ℕ → ℝ) (n : ℕ) :
    mg1QueueWaitBook A B (n + 1) = max (mg1QueueWaitBook A B n + B n - A (n + 1)) 0 := by
  have ha : mg1ArrivalBook A (n + 1) = mg1ArrivalBook A n + A (n + 1) :=
    Finset.sum_range_succ A (n + 1)
  have hd : mg1DepartureBook A B (n + 1) =
      max (mg1DepartureBook A B n) (mg1ArrivalBook A (n + 1)) + B (n + 1) := rfl
  unfold mg1QueueWaitBook
  rw [hd, ha]
  rcases le_total (mg1DepartureBook A B n) (mg1ArrivalBook A n + A (n + 1)) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-- The state of the program: the last arrival, the time when the server is free, the area,
the departure times of the customers in the system, and the sum of the times in the system. -/
structure Mg1StateBook where
  /-- The last arrival time. -/
  arrival : ℝ
  /-- The time when the server is free again. -/
  free : ℝ
  /-- The area under the number in the system. -/
  area : ℝ
  /-- The departure times of the customers in the system, in order. -/
  leave : List ℝ
  /-- The sum of the times in the system. -/
  wait : ℝ

/-- One customer: the gap `A k` and the service time `B k`. -/
noncomputable def mg1StepBook (A B : ℕ → ℝ) (k : ℕ) (s : Mg1StateBook) : Mg1StateBook :=
  let next := s.arrival + A k
  let free := max s.free next + B k
  { arrival := next
    free := free
    area := s.area + s.leave.length * (next - s.arrival) -
      ((s.leave.takeWhile (fun d ↦ decide (d ≤ next))).map (next - ·)).sum
    leave := s.leave.dropWhile (fun d ↦ decide (d ≤ next)) ++ [free]
    wait := s.wait + (free - next) }

/-- The state after `n` customers. -/
noncomputable def mg1StateAtBook (A B : ℕ → ℝ) : ℕ → Mg1StateBook
  | 0 => ⟨0, 0, 0, [], 0⟩
  | k + 1 => mg1StepBook A B k (mg1StateAtBook A B k)

/-- **Algorithm (simulate an M/G/1 queue).** The state is the list of the departure times of
the customers in the system. The program finds `L` as an area and `W` as an average over
customers. `MG1` returns the mean number `L` in the system up to the arrival of the customer
`n`, and the mean time `W` in the system of the `n` customers. The arrivals have the rate `λ`.

In Lean: The gaps `A k` and the service times `B k` are given as sequences, and `mg1Book A B n` is
the pair `(L, W)`. For gaps `A k ≥ 0` the spec `mg1StateAtBook_spec` shows that the program finds
the arrival times and the departure times `mg1DepartureBook`, whose times in the queue obey the
Lindley recursion (`mg1_lindley_book`), and `mg1_wait_book` shows that `W` is the mean of
`D_k - a_k`. The value `L` is computed as in the book.

Partial: The relation of `L` to the number in the system is left out. -/
@[book "alg:renw-mg1"]
noncomputable def mg1Book (A B : ℕ → ℝ) (n : ℕ) : ℝ × ℝ :=
  ((mg1StateAtBook A B n).area / (mg1StateAtBook A B n).arrival,
    (mg1StateAtBook A B n).wait / n)

theorem mg1StateAtBook_spec {A B : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) : ∀ n : ℕ,
    (mg1StateAtBook A B (n + 1)).arrival = mg1ArrivalBook A n ∧
      (mg1StateAtBook A B (n + 1)).free = mg1DepartureBook A B n
  | 0 => by
    refine ⟨?_, ?_⟩
    · change 0 + A 0 = mg1ArrivalBook A 0
      rw [zero_add, mg1ArrivalBook, Finset.sum_range_one]
    · change max 0 (0 + A 0) + B 0 = mg1ArrivalBook A 0 + B 0
      rw [zero_add, max_eq_right (hA 0), mg1ArrivalBook, Finset.sum_range_one]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := mg1StateAtBook_spec hA n
    have ha : mg1ArrivalBook A (n + 1) = mg1ArrivalBook A n + A (n + 1) :=
      Finset.sum_range_succ A (n + 1)
    refine ⟨?_, ?_⟩
    · change (mg1StateAtBook A B (n + 1)).arrival + A (n + 1) = _
      rw [h1, ha]
    · change max (mg1StateAtBook A B (n + 1)).free
          ((mg1StateAtBook A B (n + 1)).arrival + A (n + 1)) + B (n + 1) =
        max (mg1DepartureBook A B n) (mg1ArrivalBook A (n + 1)) + B (n + 1)
      rw [h1, h2, ← ha]

theorem mg1_wait_book {A B : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) : ∀ n : ℕ,
    (mg1StateAtBook A B n).wait = ∑ k ∈ range n, (mg1DepartureBook A B k - mg1ArrivalBook A k)
  | 0 => by
    change (0 : ℝ) = _
    rw [Finset.sum_range_zero]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := mg1StateAtBook_spec (B := B) hA n
    rw [Finset.sum_range_succ, ← mg1_wait_book hA n, ← h1, ← h2]
    rfl

end MG1

end Math3.P4
