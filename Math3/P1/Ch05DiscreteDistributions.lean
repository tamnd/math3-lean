/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Polynomial.Pochhammer
import Math3.Core

/-!
# P1 Chapter 5: Discrete distributions

This module states and proves the results of Chapter 5 of the volume P1.

* A random variable with values in `ℕ` is a measurable map `X : Ω → ℕ` on a space with a
  probability measure `P`. Its law is given by the numbers `P.real {ω | X ω = k}`. The first
  section shows that these numbers add up to 1, and computes the mean and the variance of `X`
  from them.
* `DlBernoulli`, `DlBinomial`, `DlGeometric`, `DlNegBinomial`, `DlHypergeometric` and
  `DlPoisson` say that `X` has the law of the book. The probabilities are `dlBinomialPmf`,
  `dlGeometricPmf`, `dlNegBinomialPmf`, `dlHypergeometricPmf` and `dlPoissonPmf`; they agree
  with Mathlib's `binomial`, `geometricMeasure` and `poissonMeasure`.
* The means and the variances of the table of the chapter, the shape of the binomial
  probabilities, and the lack of memory of the geometric law (`DlMemoryless`).
* The limits: the hypergeometric law tends to the binomial law, the binomial law tends to the
  Poisson law, and the counts and the waits of the slot model tend to the Poisson and the
  exponential tails.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace Math3.P1

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Variables with values in `ℕ` -/

section Helpers

variable {P : Measure Ω} {X : Ω → ℕ}

theorem dl_measurableSet_eq (hX : Measurable X) (k : ℕ) : MeasurableSet {ω | X ω = k} :=
  hX (measurableSet_singleton k)

theorem dl_measurableSet_lt (hX : Measurable X) (m : ℕ) : MeasurableSet {ω | m < X ω} :=
  hX measurableSet_Ioi

/-- The conditional probability `P(t | s) = P(s ∩ t) / P(s)` with real values. -/
theorem dl_cond_real {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (P[|s]).real t = (P.real s)⁻¹ * P.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp only [measureReal_def]

variable [IsProbabilityMeasure P]

/-- The probabilities `P(X = k)` of a variable with values in `ℕ` add up to 1. -/
theorem dl_hasSum_prob (hX : Measurable X) : HasSum (fun k => P.real {ω | X ω = k}) 1 := by
  have h1 : ∑' k, P {ω | X ω = k} = 1 := by
    have h := tsum_measure_preimage_singleton (μ := P) (s := Set.univ) Set.countable_univ
      (f := X) (fun y _ => hX (measurableSet_singleton y))
    rw [tsum_univ (f := fun k => P (X ⁻¹' {k}))] at h
    change ∑' k, P (X ⁻¹' {k}) = 1
    simpa using h
  have h2 := ENNReal.hasSum_toReal (f := fun k => P {ω | X ω = k})
    (by rw [h1]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top P _), h1, ENNReal.toReal_one] at h2
  exact h2

/-- If the numbers `w k` for `k ≤ n` are the probabilities `P(X = k)` and add up to 1, then
`P(X = k) = 0` for each `k > n`. -/
theorem dl_prob_eq_zero (hX : Measurable X) {n : ℕ} {w : ℕ → ℝ}
    (hw : ∑ k ∈ range (n + 1), w k = 1) (h : ∀ k ≤ n, P.real {ω | X ω = k} = w k) {k : ℕ}
    (hk : n < k) : P.real {ω | X ω = k} = 0 := by
  by_contra hne
  have hS : HasSum (fun j => if j ≤ n then w j else 0) 1 := by
    have h' : HasSum (fun j => if j ≤ n then w j else 0)
        (∑ j ∈ range (n + 1), if j ≤ n then w j else 0) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by
        simp only [mem_range] at hj
        simp only [show ¬ j ≤ n by omega, ↓reduceIte]
    convert h' using 1
    rw [← hw]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    simp only [show j ≤ n by omega, ↓reduceIte]
  have hle : (fun j => if j ≤ n then w j else 0) ≤ fun j => P.real {ω | X ω = j} := by
    intro j
    by_cases hj : j ≤ n
    · simp only [hj, ↓reduceIte]
      rw [h j hj]
    · simp only [hj, ↓reduceIte]
      exact measureReal_nonneg
  have hlt : (if k ≤ n then w k else 0) < P.real {ω | X ω = k} := by
    simp only [show ¬ k ≤ n by omega, ↓reduceIte]
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  exact lt_irrefl _ (hasSum_lt hle hlt hS (dl_hasSum_prob hX))

/-- For such a variable, a sum over the values of `X` is a finite sum. -/
theorem dl_tsum_eq_sum (hX : Measurable X) {n : ℕ} {w : ℕ → ℝ}
    (hw : ∑ k ∈ range (n + 1), w k = 1) (h : ∀ k ≤ n, P.real {ω | X ω = k} = w k)
    (f : ℕ → ℝ) :
    ∑' k, P.real {ω | X ω = k} * f k = ∑ k ∈ range (n + 1), w k * f k := by
  rw [tsum_eq_sum (s := range (n + 1))]
  · refine sum_congr rfl fun k hk => ?_
    simp only [mem_range] at hk
    rw [h k (by omega)]
  · intro k hk
    simp only [mem_range] at hk
    rw [dl_prob_eq_zero hX hw h (by omega), zero_mul]

theorem dl_summable_of_le (hX : Measurable X) {n : ℕ} {w : ℕ → ℝ}
    (hw : ∑ k ∈ range (n + 1), w k = 1) (h : ∀ k ≤ n, P.real {ω | X ω = k} = w k)
    (f : ℕ → ℝ) : Summable (fun k => P.real {ω | X ω = k} * f k) := by
  refine summable_of_ne_finset_zero (s := range (n + 1)) fun k hk => ?_
  simp only [mem_range] at hk
  rw [dl_prob_eq_zero hX hw h (by omega), zero_mul]

/-- The expectation of `f(X)` is the sum of `f(k) P(X = k)`. Both sides are `0` when the sum
does not converge absolutely. -/
theorem dl_integral_eq (hX : Measurable X) (f : ℕ → ℝ) :
    ∫ ω, f (X ω) ∂P = ∑' k, P.real {ω | X ω = k} * f k := by
  rw [← integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  conv_lhs => rw [← Measure.sum_smul_dirac (P.map X)]
  rw [integral_sum_dirac (fun k => measure_ne_top _ _)]
  congr with k
  rw [smul_eq_mul, ← measureReal_def, map_measureReal_apply hX (measurableSet_singleton k)]
  rfl

/-- The variable `f(X)` is integrable when the sum of `|f(k)| P(X = k)` converges. -/
theorem dl_integrable_iff (hX : Measurable X) (f : ℕ → ℝ) :
    Integrable (fun ω => f (X ω)) P ↔ Summable (fun k => P.real {ω | X ω = k} * |f k|) := by
  refine (integrable_map_measure (μ := P) (f := X) (g := f)
    Measurable.of_discrete.aestronglyMeasurable hX.aemeasurable).symm.trans ?_
  conv_lhs => rw [← Measure.sum_smul_dirac (P.map X)]
  rw [integrable_sum_dirac_iff (fun k => measure_ne_top _ _)]
  refine summable_congr fun k => ?_
  rw [← measureReal_def, map_measureReal_apply hX (measurableSet_singleton k), Real.norm_eq_abs]
  rfl

/-- If `E[X]` is finite, the variable `X` is integrable. -/
theorem dl_integrable (hX : Measurable X) {a : ℝ}
    (h : HasSum (fun k : ℕ => P.real {ω | X ω = k} * (k : ℝ)) a) :
    Integrable (fun ω => (X ω : ℝ)) P := by
  refine (dl_integrable_iff hX (fun k : ℕ => (k : ℝ))).2 ?_
  refine h.summable.congr fun k => ?_
  rw [abs_of_nonneg (by positivity)]

/-- The variance of `X` is `E[X²] - E[X]²`, as sums over the values, when `E[X²]` is finite. -/
theorem dl_variance_eq (hX : Measurable X)
    (h2 : Summable (fun k : ℕ => P.real {ω | X ω = k} * (k : ℝ) ^ 2)) :
    variance (fun ω => (X ω : ℝ)) P =
      (∑' k : ℕ, P.real {ω | X ω = k} * (k : ℝ) ^ 2) -
        (∑' k : ℕ, P.real {ω | X ω = k} * (k : ℝ)) ^ 2 := by
  have hm : AEStronglyMeasurable (fun ω => (X ω : ℝ)) P :=
    (measurable_from_nat.comp hX).aestronglyMeasurable
  have hL : MemLp (fun ω => (X ω : ℝ)) 2 P := by
    rw [memLp_two_iff_integrable_sq hm]
    refine (dl_integrable_iff hX (fun k : ℕ => (k : ℝ) ^ 2)).2 ?_
    refine h2.congr fun k => ?_
    rw [abs_of_nonneg (by positivity)]
  rw [variance_eq_sub hL]
  have e2 := dl_integral_eq (P := P) hX (fun k : ℕ => (k : ℝ) ^ 2)
  have e1 := dl_integral_eq (P := P) hX (fun k : ℕ => (k : ℝ))
  simp only [Pi.pow_apply]
  rw [e1, e2]

/-- The mean and the variance of a variable that takes the values `0, …, n` with the
probabilities `w 0, …, w n`. -/
theorem dl_mean_variance_of_le (hX : Measurable X) {n : ℕ} {w : ℕ → ℝ}
    (hw : ∑ k ∈ range (n + 1), w k = 1) (h : ∀ k ≤ n, P.real {ω | X ω = k} = w k) :
    ∫ ω, (X ω : ℝ) ∂P = ∑ k ∈ range (n + 1), w k * k ∧
      variance (fun ω => (X ω : ℝ)) P =
        ∑ k ∈ range (n + 1), w k * (k : ℝ) ^ 2 - (∑ k ∈ range (n + 1), w k * k) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [dl_integral_eq hX (fun k : ℕ => (k : ℝ)), dl_tsum_eq_sum hX hw h]
  · rw [dl_variance_eq hX (dl_summable_of_le hX hw h _), dl_tsum_eq_sum hX hw h,
      dl_tsum_eq_sum hX hw h (fun k : ℕ => (k : ℝ))]

/-- A sum over `ℕ` whose first term is `0` may start at `1`. -/
theorem dl_hasSum_shift {g : ℕ → ℝ} (h0 : g 0 = 0) {a : ℝ} (h : HasSum (fun k => g (k + 1)) a) :
    HasSum g a := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa [h0] using h

end Helpers

/-- **Definition (Bernoulli distribution).** Let `0 ≤ p ≤ 1`. A random variable `X` has the
Bernoulli distribution with the parameter `p` if `P(X = 1) = p` and `P(X = 0) = 1 - p`. We write
`X ∼ Ber(p)`.

In Lean: `X` takes values in `ℕ`, and the bounds on `p` follow from the two equations. -/
@[book "def:bernoulli"]
def DlBernoulli (P : Measure Ω) (X : Ω → ℕ) (p : ℝ) : Prop :=
  P.real {ω | X ω = 1} = p ∧ P.real {ω | X ω = 0} = 1 - p

/-- The binomial probabilities `C(n, k) pᵏ (1 - p)ⁿ⁻ᵏ`. -/
noncomputable def dlBinomialPmf (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  n.choose k * p ^ k * (1 - p) ^ (n - k)

/-- **Definition (Binomial distribution).** Let `n ≥ 1` be an integer and `0 ≤ p ≤ 1`. A random
variable `X` has the binomial distribution with the parameters `n` and `p` if
`P(X = k) = C(n, k) pᵏ (1 - p)ⁿ⁻ᵏ` for `k = 0, 1, …, n`. We write `X ∼ Bin(n, p)`.

In Lean: the bounds on `n` and `p` are not part of the definition. -/
@[book "def:binomial"]
def DlBinomial (P : Measure Ω) (X : Ω → ℕ) (n : ℕ) (p : ℝ) : Prop :=
  ∀ k ≤ n, P.real {ω | X ω = k} = dlBinomialPmf n p k

/-- The binomial probabilities of the book are those of Mathlib's `binomial`. -/
theorem dlBinomialPmf_eq_binomial (n : ℕ) (p : unitInterval) (k : ℕ) :
    dlBinomialPmf n p k = (binomial n p).real {k} := by
  rw [binomial_real_singleton, dlBinomialPmf]

/-- The law `Bin(1, p)` is `Ber(p)`. -/
theorem dlBinomial_one_iff {P : Measure Ω} {X : Ω → ℕ} {p : ℝ} :
    DlBinomial P X 1 p ↔ DlBernoulli P X p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [dlBinomialPmf] using h 1 le_rfl
    · simpa [dlBinomialPmf] using h 0 zero_le_one
  · rintro ⟨h1, h0⟩ k hk
    interval_cases k
    · simpa [dlBinomialPmf] using h0
    · simpa [dlBinomialPmf] using h1

/-- The binomial probabilities add up to 1, by the binomial theorem. -/
theorem dl_sum_binomialPmf (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), dlBinomialPmf n p k = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [dlBinomialPmf]
  ring

/-- The identity `(k + 1) C(m + 1, k + 1) = (m + 1) C(m, k)` for the binomial probabilities. -/
theorem dl_binomialPmf_succ_mul (m k : ℕ) (p : ℝ) :
    dlBinomialPmf (m + 1) p (k + 1) * ((k : ℝ) + 1) = (m + 1) * p * dlBinomialPmf m p k := by
  unfold dlBinomialPmf
  have h' : ((m + 1).choose (k + 1) : ℝ) * (k + 1) = (m + 1) * m.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  rw [show m + 1 - (k + 1) = m - k by omega]
  linear_combination (p * p ^ k * (1 - p) ^ (m - k)) * h'

/-- A sum `Σ k b(k) g(k)` with the factor `k` moves from `Bin(m + 1, p)` to `Bin(m, p)`. -/
theorem dl_binomial_shift (m : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ range (m + 2), dlBinomialPmf (m + 1) p k * (k : ℝ) * g k =
      (m + 1) * p * ∑ k ∈ range (m + 1), dlBinomialPmf m p k * g (k + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have h := dl_binomialPmf_succ_mul m k p
  push_cast
  rw [h]
  ring

theorem dl_sum_binomialPmf_mul (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), dlBinomialPmf n p k * (k : ℝ) = n * p := by
  rcases n with _ | m
  · simp
  · have h := dl_binomial_shift m p (fun _ => 1)
    simp only [mul_one] at h
    rw [h, dl_sum_binomialPmf]
    push_cast
    ring

theorem dl_sum_binomialPmf_mul_sq (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), dlBinomialPmf n p k * (k : ℝ) ^ 2 = n * p * (1 - p) + (n * p) ^ 2 := by
  rcases n with _ | m
  · simp
  · have h := dl_binomial_shift m p (fun k => (k : ℝ))
    have e : ∀ k : ℕ, dlBinomialPmf (m + 1) p k * (k : ℝ) ^ 2 =
        dlBinomialPmf (m + 1) p k * (k : ℝ) * (k : ℝ) := fun k => by ring
    simp only [e, h]
    have e2 : ∀ k : ℕ, dlBinomialPmf m p k * ((k + 1 : ℕ) : ℝ) =
        dlBinomialPmf m p k * (k : ℝ) + dlBinomialPmf m p k := fun k => by push_cast; ring
    simp only [e2, sum_add_distrib, dl_sum_binomialPmf_mul, dl_sum_binomialPmf]
    push_cast
    ring

section BinomialLaw

variable {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}

/-- A random variable `X` has the law `Bin(n, p)` of the book exactly when it has the law
`binomial n p` of Mathlib. -/
theorem dlBinomial_iff_hasLaw (hX : Measurable X) (n : ℕ) (p : unitInterval) :
    DlBinomial P X n p ↔ HasLaw X (binomial n p) P := by
  constructor
  · intro h
    refine ⟨hX.aemeasurable, Measure.ext_of_measureReal_singleton fun k => ?_⟩
    rw [map_measureReal_apply hX (measurableSet_singleton k), ← dlBinomialPmf_eq_binomial]
    change P.real {ω | X ω = k} = _
    by_cases hk : k ≤ n
    · exact h k hk
    · rw [dl_prob_eq_zero hX (dl_sum_binomialPmf n p) h (by omega), dlBinomialPmf,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · intro h k _
    rw [dlBinomialPmf_eq_binomial, ← h.map_eq, map_measureReal_apply hX
      (measurableSet_singleton k)]
    rfl

/-- **Theorem (Mean and variance of the binomial law).** If `X ∼ Bin(n, p)`, then `E[X] = np`
and `Var(X) = np(1 - p)`.

In Lean: the bounds `0 ≤ p ≤ 1` are not a hypothesis, since the proof does not need them. -/
@[book "thm:binomial-mean-variance"]
theorem dl_binomial_mean_variance (hX : Measurable X) {n : ℕ} {p : ℝ}
    (h : DlBinomial P X n p) :
    ∫ ω, (X ω : ℝ) ∂P = n * p ∧ variance (fun ω => (X ω : ℝ)) P = n * p * (1 - p) := by
  obtain ⟨h1, h2⟩ := dl_mean_variance_of_le hX (dl_sum_binomialPmf n p) h
  rw [h1, h2, dl_sum_binomialPmf_mul, dl_sum_binomialPmf_mul_sq]
  exact ⟨rfl, by ring⟩

end BinomialLaw


/-- The ratio of two neighbouring binomial probabilities:
`(k + 1)(1 - p) b(k + 1) = (n - k) p b(k)` for `k < n`. -/
theorem dl_binomialPmf_step {n k : ℕ} (hk : k < n) (p : ℝ) :
    ((k : ℝ) + 1) * (1 - p) * dlBinomialPmf n p (k + 1) =
      ((n : ℝ) - k) * p * dlBinomialPmf n p k := by
  unfold dlBinomialPmf
  have h' : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
    have := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
  rw [show n - (k + 1) = j by omega, hj]
  linear_combination (p * p ^ k * (1 - p) ^ (j + 1)) * h'

theorem dl_binomialPmf_pos {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < dlBinomialPmf n p k := by
  unfold dlBinomialPmf
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have : (0 : ℝ) < 1 - p := by linarith
  positivity

/-- The sign of `b(k + 1) - b(k)` is the sign of `(n + 1)p - 1 - k`. -/
theorem dl_binomialPmf_diff {n k : ℕ} (hk : k < n) (p : ℝ) :
    ((k : ℝ) + 1) * (1 - p) * (dlBinomialPmf n p (k + 1) - dlBinomialPmf n p k) =
      dlBinomialPmf n p k * (((n : ℝ) + 1) * p - 1 - k) := by
  linear_combination dl_binomialPmf_step hk p

/-- The shape of the binomial probabilities, for the numbers `b(k)` themselves. -/
theorem dl_binomialPmf_mode {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k < n, (k : ℝ) < (n + 1) * p - 1 → dlBinomialPmf n p k < dlBinomialPmf n p (k + 1)) ∧
    (∀ k < n, (n + 1) * p - 1 < k → dlBinomialPmf n p (k + 1) < dlBinomialPmf n p k) ∧
    (∀ k ≤ n, dlBinomialPmf n p k ≤ dlBinomialPmf n p ⌊(n + 1) * p⌋₊) ∧
    (∀ m : ℕ, (m : ℝ) = (n + 1) * p → dlBinomialPmf n p (m - 1) = dlBinomialPmf n p m) := by
  have hq : 0 < 1 - p := by linarith
  have up : ∀ k < n, (k : ℝ) ≤ (n + 1) * p - 1 →
      dlBinomialPmf n p k ≤ dlBinomialPmf n p (k + 1) := by
    intro k hk hkp
    have key := dl_binomialPmf_diff hk p
    have hb := dl_binomialPmf_pos hk.le hp0 hp1
    have hD : 0 < ((k : ℝ) + 1) * (1 - p) := by positivity
    have : 0 ≤ dlBinomialPmf n p k * (((n : ℝ) + 1) * p - 1 - k) :=
      mul_nonneg hb.le (by linarith)
    nlinarith
  have upS : ∀ k < n, (k : ℝ) < (n + 1) * p - 1 →
      dlBinomialPmf n p k < dlBinomialPmf n p (k + 1) := by
    intro k hk hkp
    have key := dl_binomialPmf_diff hk p
    have hb := dl_binomialPmf_pos hk.le hp0 hp1
    have hD : 0 < ((k : ℝ) + 1) * (1 - p) := by positivity
    have : 0 < dlBinomialPmf n p k * (((n : ℝ) + 1) * p - 1 - k) :=
      mul_pos hb (by linarith)
    nlinarith
  have downS : ∀ k < n, (n + 1) * p - 1 < k →
      dlBinomialPmf n p (k + 1) < dlBinomialPmf n p k := by
    intro k hk hkp
    have key := dl_binomialPmf_diff hk p
    have hb := dl_binomialPmf_pos hk.le hp0 hp1
    have hD : 0 < ((k : ℝ) + 1) * (1 - p) := by positivity
    have : dlBinomialPmf n p k * (((n : ℝ) + 1) * p - 1 - k) < 0 :=
      mul_neg_of_pos_of_neg hb (by linarith)
    nlinarith
  refine ⟨upS, downS, ?_, ?_⟩
  · set m0 := ⌊((n : ℝ) + 1) * p⌋₊ with hm0
    have hnn : 0 ≤ ((n : ℝ) + 1) * p := by positivity
    have hle : (m0 : ℝ) ≤ (n + 1) * p := Nat.floor_le hnn
    have hlt : (n + 1) * p < (m0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm0n : m0 ≤ n := by
      have : ((n : ℝ) + 1) * p < (n : ℝ) + 1 := by nlinarith
      have : (m0 : ℝ) < (n : ℝ) + 1 := lt_of_le_of_lt hle this
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have below : ∀ j ≤ m0, dlBinomialPmf n p j ≤ dlBinomialPmf n p m0 := by
      have step : ∀ d j, j + d = m0 → dlBinomialPmf n p j ≤ dlBinomialPmf n p m0 := by
        intro d
        induction d with
        | zero => intro j hj; simp only [add_zero] at hj; rw [hj]
        | succ d ih =>
          intro j hj
          refine (up j (by omega) ?_).trans (ih (j + 1) (by omega))
          have : ((j + 1 : ℕ) : ℝ) ≤ m0 := by exact_mod_cast (show j + 1 ≤ m0 by omega)
          push_cast at this
          linarith
      intro j hj
      exact step (m0 - j) j (by omega)
    have above : ∀ j, m0 ≤ j → j ≤ n → dlBinomialPmf n p j ≤ dlBinomialPmf n p m0 := by
      intro j hj hjn
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        refine le_trans (downS j (by omega) ?_).le (ih (by omega))
        have : (m0 : ℝ) ≤ j := by exact_mod_cast hj
        linarith
    intro k hk
    rcases le_total k m0 with h | h
    · exact below k h
    · exact above k h hk
  · intro m hm
    have hpos : (0 : ℝ) < m := by rw [hm]; positivity
    have hm1 : 1 ≤ m := by exact_mod_cast hpos
    have hmn : m - 1 < n := by
      have : ((n : ℝ) + 1) * p < (n : ℝ) + 1 := by nlinarith
      have : (m : ℝ) < (n : ℝ) + 1 := by rw [hm]; exact this
      have : m < n + 1 := by exact_mod_cast this
      omega
    have key := dl_binomialPmf_diff hmn p
    have hc : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1]
      simp
    rw [hc, show m - 1 + 1 = m by omega] at key
    have hD : 0 < ((m : ℝ) - 1 + 1) * (1 - p) := by
      have : (0 : ℝ) < (m : ℝ) - 1 + 1 := by linarith
      positivity
    have h0 : ((m : ℝ) - 1 + 1) * (1 - p) * (dlBinomialPmf n p m - dlBinomialPmf n p (m - 1))
        = 0 := by rw [key, ← hm]; ring
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hD.ne'
    · linarith

/-- **Proposition (The binomial probabilities rise, then fall).** Let `X ∼ Bin(n, p)` with
`0 < p < 1`, and let `b(k) = P(X = k)`. Then `b(k + 1) > b(k)` when `k < (n + 1)p - 1`, and
`b(k + 1) < b(k)` when `k > (n + 1)p - 1`. So `b` is largest at `k = ⌊(n + 1)p⌋`, and also at
`(n + 1)p - 1` when `(n + 1)p` is an integer.

In Lean: the comparisons are stated for `0 ≤ k < n`, where both `b(k)` and `b(k + 1)` are
given by the formula, and the largest value is compared with each `b(k)` for `k ≤ n`. -/
@[book "prop:dl-binomial-mode"]
theorem dl_binomial_mode {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : ℝ}
    (h : DlBinomial P X n p) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k < n, (k : ℝ) < (n + 1) * p - 1 →
      P.real {ω | X ω = k} < P.real {ω | X ω = k + 1}) ∧
    (∀ k < n, (n + 1) * p - 1 < k →
      P.real {ω | X ω = k + 1} < P.real {ω | X ω = k}) ∧
    (⌊(n + 1) * p⌋₊ ≤ n ∧
      ∀ k ≤ n, P.real {ω | X ω = k} ≤ P.real {ω | X ω = ⌊(n + 1) * p⌋₊}) ∧
    (∀ m : ℕ, (m : ℝ) = (n + 1) * p →
      1 ≤ m ∧ m ≤ n ∧ P.real {ω | X ω = m - 1} = P.real {ω | X ω = m}) := by
  obtain ⟨h1, h2, h3, h4⟩ := dl_binomialPmf_mode (n := n) hp0 hp1
  have hlt : ((n : ℝ) + 1) * p < (n : ℝ) + 1 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith
  have hm0n : ⌊((n : ℝ) + 1) * p⌋₊ ≤ n := by
    have : ⌊((n : ℝ) + 1) * p⌋₊ < n + 1 := by
      rw [Nat.floor_lt (by positivity)]
      exact_mod_cast hlt
    omega
  refine ⟨fun k hk hkp => ?_, fun k hk hkp => ?_, ⟨hm0n, fun k hk => ?_⟩, fun m hm => ?_⟩
  · rw [h k hk.le, h (k + 1) hk]
    exact h1 k hk hkp
  · rw [h k hk.le, h (k + 1) hk]
    exact h2 k hk hkp
  · rw [h k hk, h _ hm0n]
    exact h3 k hk
  · have hpos : (0 : ℝ) < m := by rw [hm]; positivity
    have hm1 : 1 ≤ m := by exact_mod_cast hpos
    have hmn : m ≤ n := by
      have : (m : ℝ) < (n : ℝ) + 1 := by rw [hm]; exact hlt
      have : m < n + 1 := by exact_mod_cast this
      omega
    refine ⟨hm1, hmn, ?_⟩
    rw [h _ (by omega), h m hmn]
    exact h4 m hm

/-! ### Geometric and negative binomial -/

/-- The geometric probabilities `(1 - p)ⁿ⁻¹ p`. -/
noncomputable def dlGeometricPmf (p : ℝ) (n : ℕ) : ℝ :=
  (1 - p) ^ (n - 1) * p

/-- **Definition (Geometric distribution).** Let `0 < p ≤ 1`. A random variable `T` has the
geometric distribution with the parameter `p` if `P(T = n) = (1 - p)ⁿ⁻¹ p` for
`n = 1, 2, 3, …`. We write `T ∼ Geom(p)`.

In Lean: the bounds on `p` are hypotheses of the results, not part of the definition. -/
@[book "def:geometric"]
def DlGeometric (P : Measure Ω) (T : Ω → ℕ) (p : ℝ) : Prop :=
  ∀ n, 1 ≤ n → P.real {ω | T ω = n} = dlGeometricPmf p n

/-- The geometric law of the book counts the trials; Mathlib's `geometricMeasure` counts the
failures before the first success, so it is shifted by one. -/
theorem dlGeometricPmf_eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    dlGeometricPmf p (n + 1) = (geometricMeasure p).real {n} := by
  rw [geometricMeasure_real_singleton hp, dlGeometricPmf, Nat.add_sub_cancel]

theorem dl_norm_one_sub_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : ‖1 - p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- The geometric probabilities add up to 1. -/
theorem dl_hasSum_geometric {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => (1 - p) ^ n * p) 1 := by
  have hg := (hasSum_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith)).mul_right p
  rwa [sub_sub_cancel, inv_mul_cancel₀ hp0.ne'] at hg

theorem dl_hasSum_geometric_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => (1 - p) ^ n * p * ((n : ℝ) + 1)) (1 / p) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (dl_norm_one_sub_lt hp0 hp1)).mul_right p
  have h0 := dl_hasSum_geometric hp0 hp1
  rw [sub_sub_cancel] at h1
  convert h1.add h0 using 1
  · ext n
    ring
  · field_simp
    ring

theorem dl_hasSum_geometric_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => (1 - p) ^ n * p * ((n : ℝ) + 1) ^ 2) ((2 - p) / p ^ 2) := by
  have hr := dl_norm_one_sub_lt hp0 hp1
  have h2 := (hasSum_sq_mul_geometric_of_norm_lt_one hr).mul_right p
  have h1 := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_right p).mul_left 2
  have h0 := dl_hasSum_geometric hp0 hp1
  rw [sub_sub_cancel] at h1 h2
  convert (h2.add h1).add h0 using 1
  · ext n
    ring
  · field_simp
    ring

section GeometricLaw

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℕ} {p : ℝ}

omit [IsProbabilityMeasure P] in
theorem DlGeometric.prob_succ (h : DlGeometric P T p) (n : ℕ) :
    P.real {ω | T ω = n + 1} = (1 - p) ^ n * p := by
  rw [h (n + 1) (by omega), dlGeometricPmf, Nat.add_sub_cancel]

theorem DlGeometric.prob_zero (hT : Measurable T) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : DlGeometric P T p) : P.real {ω | T ω = 0} = 0 := by
  have h1 := dl_hasSum_prob (P := P) hT
  have h2 : HasSum (fun n => P.real {ω | T ω = n}) (1 + P.real {ω | T ω = 0}) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [range_one, sum_singleton, add_sub_cancel_right]
    convert dl_hasSum_geometric hp0 hp1 using 1
    ext n
    exact h.prob_succ n
  linarith [h1.unique h2]

omit [IsProbabilityMeasure P] in
theorem DlGeometric.hasSum_mean (h : DlGeometric P T p) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => P.real {ω | T ω = n} * (n : ℝ)) (1 / p) := by
  refine dl_hasSum_shift (by simp) ?_
  convert dl_hasSum_geometric_mean hp0 hp1 using 1
  ext n
  rw [h.prob_succ]
  push_cast
  ring

omit [IsProbabilityMeasure P] in
theorem DlGeometric.hasSum_sq (h : DlGeometric P T p) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun n : ℕ => P.real {ω | T ω = n} * (n : ℝ) ^ 2) ((2 - p) / p ^ 2) := by
  refine dl_hasSum_shift (by simp) ?_
  convert dl_hasSum_geometric_sq hp0 hp1 using 1
  ext n
  rw [h.prob_succ]
  push_cast
  ring

theorem DlGeometric.integral_eq (hT : Measurable T) (h : DlGeometric P T p) (hp0 : 0 < p)
    (hp1 : p ≤ 1) : ∫ ω, (T ω : ℝ) ∂P = 1 / p := by
  rw [dl_integral_eq hT (fun k : ℕ => (k : ℝ)), (h.hasSum_mean hp0 hp1).tsum_eq]

/-- **Proposition (Mean and variance of the geometric law).** If `T ∼ Geom(p)`, then
`E[T] = 1 / p` and `Var(T) = (1 - p) / p²`. -/
@[book "prop:dl-geometric-mean-variance"]
theorem dl_geometric_mean_variance (hT : Measurable T) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : DlGeometric P T p) :
    ∫ ω, (T ω : ℝ) ∂P = 1 / p ∧ variance (fun ω => (T ω : ℝ)) P = (1 - p) / p ^ 2 := by
  refine ⟨h.integral_eq hT hp0 hp1, ?_⟩
  rw [dl_variance_eq hT (h.hasSum_sq hp0 hp1).summable, (h.hasSum_sq hp0 hp1).tsum_eq,
    (h.hasSum_mean hp0 hp1).tsum_eq]
  field_simp
  ring

/-- The tail of the geometric law: `P(T > m) = (1 - p)ᵐ`. -/
theorem DlGeometric.tail (hT : Measurable T) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : DlGeometric P T p) (m : ℕ) : P.real {ω | m < T ω} = (1 - p) ^ m := by
  induction m with
  | zero =>
    have e : {ω | 0 < T ω} = {ω | T ω = 0}ᶜ := by
      ext ω
      simp [Nat.pos_iff_ne_zero]
    rw [e, probReal_compl_eq_one_sub (dl_measurableSet_eq hT 0), h.prob_zero hT hp0 hp1]
    simp
  | succ m ih =>
    have hu : {ω | m < T ω} = {ω | m + 1 < T ω} ∪ {ω | T ω = m + 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    have hd : Disjoint {ω | m + 1 < T ω} {ω | T ω = m + 1} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
    rw [hu, measureReal_union hd (dl_measurableSet_eq hT _), h.prob_succ] at ih
    rw [pow_succ]
    linarith

end GeometricLaw

/-- **Definition (Memoryless).** A random variable `T` with values in `{1, 2, 3, …}` is
memoryless if `P(T > m + n | T > m) = P(T > n)` for all integers `m, n ≥ 0` with
`P(T > m) > 0`.

In Lean: `T` takes values in `ℕ`, and the condition that it takes values in `{1, 2, 3, …}` is
`P(T = 0) = 0`. -/
@[book "def:memoryless"]
def DlMemoryless (P : Measure Ω) (T : Ω → ℕ) : Prop :=
  P.real {ω | T ω = 0} = 0 ∧
    ∀ m n : ℕ, 0 < P.real {ω | m < T ω} →
      (P[|{ω | m < T ω}]).real {ω | m + n < T ω} = P.real {ω | n < T ω}

/-- **Theorem (The geometric law has no memory).** If `T ∼ Geom(p)` with `0 < p < 1`, then `T`
is memoryless. Moreover, for `m ≥ 0`, the conditional law of `T - m` given `T > m` is again
`Geom(p)`.

In Lean: the conditional law is the law of `T - m` under the measure `P[|T > m]`. -/
@[book "thm:geometric-memoryless"]
theorem dl_geometric_memoryless {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℕ} {p : ℝ}
    (hT : Measurable T) (hp0 : 0 < p) (hp1 : p < 1) (h : DlGeometric P T p) :
    DlMemoryless P T ∧ ∀ m : ℕ, DlGeometric (P[|{ω | m < T ω}]) (fun ω => T ω - m) p := by
  have hp1' := hp1.le
  have hq : (1 - p) ≠ 0 := by linarith
  refine ⟨⟨h.prob_zero hT hp0 hp1', fun m n _ => ?_⟩, fun m n hn => ?_⟩
  · rw [dl_cond_real (dl_measurableSet_lt hT m)]
    have e : {ω | m < T ω} ∩ {ω | m + n < T ω} = {ω | m + n < T ω} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      omega
    rw [e, h.tail hT hp0 hp1', h.tail hT hp0 hp1', h.tail hT hp0 hp1', pow_add]
    field_simp
  · rw [dl_cond_real (dl_measurableSet_lt hT m)]
    have e : {ω | m < T ω} ∩ {ω | T ω - m = n} = {ω | T ω = m + (n - 1) + 1} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      omega
    rw [e, h.prob_succ, h.tail hT hp0 hp1', dlGeometricPmf, pow_add]
    field_simp

/-- The negative binomial probabilities `C(n - 1, r - 1) pʳ (1 - p)ⁿ⁻ʳ`. -/
noncomputable def dlNegBinomialPmf (r : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (n - 1).choose (r - 1) * p ^ r * (1 - p) ^ (n - r)

/-- **Definition (Negative binomial distribution).** Let `r ≥ 1` be an integer and
`0 < p ≤ 1`. A random variable `N` has the negative binomial distribution with the parameters
`r` and `p` if `P(N = n) = C(n - 1, r - 1) pʳ (1 - p)ⁿ⁻ʳ` for `n = r, r + 1, r + 2, …`. We write
`N ∼ NegBin(r, p)`.

In Lean: the bounds on `r` and `p` are not part of the definition. -/
@[book "def:negative-binomial"]
def DlNegBinomial (P : Measure Ω) (N : Ω → ℕ) (r : ℕ) (p : ℝ) : Prop :=
  ∀ n, r ≤ n → P.real {ω | N ω = n} = dlNegBinomialPmf r p n

/-- The law `NegBin(1, p)` is `Geom(p)`. -/
theorem dlNegBinomial_one_iff {P : Measure Ω} {N : Ω → ℕ} {p : ℝ} :
    DlNegBinomial P N 1 p ↔ DlGeometric P N p := by
  have e : ∀ n, dlNegBinomialPmf 1 p n = dlGeometricPmf p n := fun n => by
    rw [dlNegBinomialPmf, dlGeometricPmf]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one]
    ring
  simp only [DlNegBinomial, DlGeometric, e]

/-- **Proposition (The r-th success is a sum of r waits).** Let `G₁ = N₁` and
`Gⱼ = Nⱼ - Nⱼ₋₁` for `j ≥ 2` be the waits between successive successes. Each `Gⱼ` has the law
`Geom(p)`. So `N_r = G₁ + ⋯ + G_r` and `E[N_r] = r / p`.

In Lean: `N j` is the time of the `j`-th success, with `N 0 = 0`, and the wait
`G (j + 1) = N (j + 1) - N j`.

Partial: That each wait has the law `Geom(p)` is a hypothesis, so this first claim is left out. The
sequence of trials is not modelled. -/
theorem dl_negBinomial_sum {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ → Ω → ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (h0 : ∀ ω, N 0 ω = 0) (hmono : ∀ ω, Monotone (fun j => N j ω))
    (hG : ∀ j, Measurable (fun ω => N (j + 1) ω - N j ω))
    (hgeom : ∀ j, DlGeometric P (fun ω => N (j + 1) ω - N j ω) p) (r : ℕ) :
    (∀ ω, N r ω = ∑ j ∈ range r, (N (j + 1) ω - N j ω)) ∧
      ∫ ω, (N r ω : ℝ) ∂P = r / p := by
  have hsum : ∀ ω, N r ω = ∑ j ∈ range r, (N (j + 1) ω - N j ω) := by
    intro ω
    have := sum_range_tsub (hmono ω) r
    simp only [h0, Nat.sub_zero] at this
    exact this.symm
  refine ⟨hsum, ?_⟩
  have e : (fun ω => (N r ω : ℝ)) = fun ω => ∑ j ∈ range r, ((N (j + 1) ω - N j ω : ℕ) : ℝ) := by
    ext ω
    rw [hsum ω, Nat.cast_sum]
  rw [e, integral_finsetSum _ fun j _ => dl_integrable (hG j) ((hgeom j).hasSum_mean hp0 hp1)]
  simp only [fun j => (hgeom j).integral_eq (hG j) hp0 hp1, sum_const, card_range, nsmul_eq_mul]
  ring

/-! ### Hypergeometric -/

/-- The hypergeometric probabilities `C(K, k) C(N - K, n - k) / C(N, n)`. -/
noncomputable def dlHypergeometricPmf (N K n k : ℕ) : ℝ :=
  (K.choose k * (N - K).choose (n - k) : ℝ) / N.choose n

/-- **Definition (Hypergeometric distribution).** Let `N ≥ 1`, `0 ≤ K ≤ N` and `1 ≤ n ≤ N` be
integers. A random variable `X` has the hypergeometric distribution with the parameters `N`,
`K` and `n` if `P(X = k) = C(K, k) C(N - K, n - k) / C(N, n)` for `k = 0, 1, …, n`, with the
convention `C(a, b) = 0` for `b > a`. We write `X ∼ Hyp(N, K, n)`.

In Lean: `Nat.choose` follows the convention `C(a, b) = 0` for `b > a`, and the bounds on `N`,
`K` and `n` are hypotheses of the results, not part of the definition. -/
@[book "def:hypergeometric"]
def DlHypergeometric (P : Measure Ω) (X : Ω → ℕ) (N K n : ℕ) : Prop :=
  ∀ k ≤ n, P.real {ω | X ω = k} = dlHypergeometricPmf N K n k

/-- Vandermonde's identity, as a sum over `k = 0, …, m`. -/
theorem dl_vandermonde (a b m : ℕ) :
    ∑ k ∈ range (m + 1), a.choose k * b.choose (m - k) = (a + b).choose m := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem dl_sum_mul_choose (a b m : ℕ) :
    ∑ k ∈ range (m + 1 + 1), k * (a.choose k * b.choose (m + 1 - k)) =
      a * (a + b - 1).choose m := by
  rcases a with _ | a
  · simp only [Nat.zero_mul]
    refine sum_eq_zero fun k _ => ?_
    rcases k with _ | k <;> simp
  · rw [sum_range_succ']
    simp only [Nat.zero_mul, add_zero]
    rw [show a + 1 + b - 1 = a + b by omega, ← dl_vandermonde, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show m + 1 - (j + 1) = m - j by omega]
    have := Nat.add_one_mul_choose_eq a j
    calc (j + 1) * ((a + 1).choose (j + 1) * b.choose (m - j))
        = ((a + 1).choose (j + 1) * (j + 1)) * b.choose (m - j) := by ring
      _ = (a + 1) * (a.choose j * b.choose (m - j)) := by rw [← this]; ring

theorem dl_sum_mul_sub_choose (a b m : ℕ) :
    ∑ k ∈ range (m + 2 + 1), k * (k - 1) * (a.choose k * b.choose (m + 2 - k)) =
      a * (a - 1) * (a + b - 2).choose m := by
  rcases a with _ | a
  · simp only [Nat.zero_mul]
    refine sum_eq_zero fun k _ => ?_
    rcases k with _ | k <;> simp
  · rw [sum_range_succ']
    have e : ∀ j ∈ range (m + 2), (j + 1) * (j + 1 - 1) *
        ((a + 1).choose (j + 1) * b.choose (m + 2 - (j + 1))) =
        (a + 1) * (j * (a.choose j * b.choose (m + 1 - j))) := by
      intro j _
      rw [Nat.add_sub_cancel, show m + 2 - (j + 1) = m + 1 - j by omega]
      have := Nat.add_one_mul_choose_eq a j
      calc (j + 1) * j * ((a + 1).choose (j + 1) * b.choose (m + 1 - j))
          = ((a + 1).choose (j + 1) * (j + 1)) * j * b.choose (m + 1 - j) := by ring
        _ = (a + 1) * (j * (a.choose j * b.choose (m + 1 - j))) := by rw [← this]; ring
    rw [sum_congr rfl e, ← mul_sum, dl_sum_mul_choose,
      show a + 1 + b - 2 = a + b - 1 by omega, Nat.add_sub_cancel]
    simp only [Nat.zero_mul, add_zero]
    ring

theorem dl_cast_mul_pred (k : ℕ) : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rcases k with _ | k
  · simp
  · push_cast
    ring

/-- The hypergeometric probabilities add up to 1, by Vandermonde's identity. -/
theorem dl_sum_hypergeometricPmf {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), dlHypergeometricPmf N K n k = 1 := by
  have hC : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hV := dl_vandermonde K (N - K) n
  rw [Nat.add_sub_cancel' hK] at hV
  simp only [dlHypergeometricPmf, ← sum_div]
  rw [div_eq_one_iff_eq hC]
  exact_mod_cast hV

theorem dl_sum_hypergeometricPmf_mul {N K n : ℕ} (hK : K ≤ N) (hn1 : 1 ≤ n) (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), dlHypergeometricPmf N K n k * k = n * ((K : ℝ) / N) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hC : (N.choose (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have h1 := dl_sum_mul_choose K (N - K) m
  rw [Nat.add_sub_cancel' hK] at h1
  have hS : ∑ k ∈ range (m + 1 + 1), dlHypergeometricPmf N K (m + 1) k * k =
      ((K * (N - 1).choose m : ℕ) : ℝ) / N.choose (m + 1) := by
    rw [← h1]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [dlHypergeometricPmf]
    ring
  have hid : (N : ℝ) * (N - 1).choose m = N.choose (m + 1) * (m + 1) := by
    have := Nat.add_one_mul_choose_eq (N - 1) m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at this
    exact_mod_cast this
  rw [hS]
  push_cast
  field_simp
  linear_combination (K : ℝ) * hid

theorem dl_sum_hypergeometricPmf_mul_pred {N K n : ℕ} (hK : K ≤ N) (hn1 : 2 ≤ n)
    (hn : n ≤ N) :
    ∑ k ∈ range (n + 1), dlHypergeometricPmf N K n k * ((k : ℝ) * ((k : ℝ) - 1)) =
      (K : ℝ) * ((K : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    linarith
  have hC : (N.choose (m + 2) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have h1 := dl_sum_mul_sub_choose K (N - K) m
  rw [Nat.add_sub_cancel' hK] at h1
  have hS : ∑ k ∈ range (m + 2 + 1),
      dlHypergeometricPmf N K (m + 2) k * ((k : ℝ) * ((k : ℝ) - 1)) =
      ((K * (K - 1) * (N - 2).choose m : ℕ) : ℝ) / N.choose (m + 2) := by
    rw [← h1, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [dlHypergeometricPmf, Nat.cast_mul (k * (k - 1)), dl_cast_mul_pred]
    push_cast
    ring
  have hid1 : ((N : ℝ) - 1) * (N - 2).choose m = (N - 1).choose (m + 1) * (m + 1) := by
    have := Nat.add_one_mul_choose_eq (N - 2) m
    rw [show N - 2 + 1 = N - 1 by omega] at this
    have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [← hc]
    exact_mod_cast this
  have hid2 : (N : ℝ) * (N - 1).choose (m + 1) = N.choose (m + 2) * (m + 2) := by
    have := Nat.add_one_mul_choose_eq (N - 1) (m + 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at this
    exact_mod_cast this
  rw [hS, Nat.cast_mul (K * (K - 1)), dl_cast_mul_pred]
  push_cast
  field_simp
  linear_combination (K : ℝ) * ((K : ℝ) - 1) * ((N : ℝ) * hid1 + (m + 1) * hid2)

section HypergeometricLaw

variable {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}

/-- **Proposition (Mean and variance of the hypergeometric law).** Let `X ∼ Hyp(N, K, n)`, and
let `p = K / N`. Then `E[X] = np` and `Var(X) = np(1 - p) (N - n) / (N - 1)`, where the last
factor is read as 1 when `N = 1`.

In Lean: for `N = 1` the division gives `0 / 0 = 0` instead of 1, but then `p` is 0 or 1, so
`np(1 - p) = 0` and both readings give `Var(X) = 0`. -/
@[book "prop:dl-hypergeometric-mean-variance"]
theorem dl_hypergeometric_mean_variance (hX : Measurable X) {N K n : ℕ} (hK : K ≤ N)
    (hn1 : 1 ≤ n) (hn : n ≤ N) (h : DlHypergeometric P X N K n) :
    ∫ ω, (X ω : ℝ) ∂P = n * ((K : ℝ) / N) ∧
      variance (fun ω => (X ω : ℝ)) P =
        n * ((K : ℝ) / N) * (1 - (K : ℝ) / N) * (((N : ℝ) - n) / ((N : ℝ) - 1)) := by
  obtain ⟨h1, h2⟩ := dl_mean_variance_of_le hX (dl_sum_hypergeometricPmf hK hn) h
  have hm := dl_sum_hypergeometricPmf_mul hK hn1 hn
  refine ⟨h1.trans hm, ?_⟩
  rw [h2, hm]
  have hsq : ∀ k : ℕ, dlHypergeometricPmf N K n k * (k : ℝ) ^ 2 =
      dlHypergeometricPmf N K n k * ((k : ℝ) * ((k : ℝ) - 1)) +
        dlHypergeometricPmf N K n k * k := fun k => by ring
  simp only [hsq, sum_add_distrib, hm]
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n = 1`: the variable takes the values 0 and 1.
    obtain rfl : n = 1 := by omega
    have h0 : ∑ k ∈ range (1 + 1), dlHypergeometricPmf N K 1 k * ((k : ℝ) * ((k : ℝ) - 1)) =
        0 := by
      simp [sum_range_succ]
    rw [h0]
    rcases Nat.lt_or_ge N 2 with hN2 | hN2
    · obtain rfl : N = 1 := by omega
      have hK1 : (K : ℝ) * ((K : ℝ) - 1) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hK with rfl | rfl <;> simp
      simp only [Nat.cast_one, div_one, sub_self, div_zero, mul_zero]
      linear_combination -hK1
    · have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
        linarith
      push_cast
      field_simp
      ring
  · rw [dl_sum_hypergeometricPmf_mul_pred hK hn2 hn]
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      linarith
    field_simp
    ring

end HypergeometricLaw

/-- The falling factorial `a (a - 1) ⋯ (a - j + 1)` divided by `Nʲ` tends to `cʲ` when
`a / N → c`. -/
theorem dl_tendsto_descFactorial_div {a : ℕ → ℕ} {c : ℝ}
    (ha : Tendsto (fun N : ℕ => (a N : ℝ) / N) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun N : ℕ => ((a N).descFactorial j : ℝ) / (N : ℝ) ^ j) atTop (𝓝 (c ^ j)) := by
  have e : ∀ N : ℕ, ((a N).descFactorial j : ℝ) / (N : ℝ) ^ j =
      ∏ i ∈ range j, ((a N : ℝ) / N - i / N) := by
    intro N
    rw [← descPochhammer_eval_eq_descFactorial ℝ, descPochhammer_eval_eq_prod_range,
      show (N : ℝ) ^ j = ∏ _i ∈ range j, (N : ℝ) by rw [prod_const, card_range],
      ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [sub_div]
  have hc : c ^ j = ∏ _i ∈ range j, (c - 0) := by
    rw [prod_const, card_range, sub_zero]
  rw [show (fun N : ℕ => ((a N).descFactorial j : ℝ) / (N : ℝ) ^ j) =
    fun N : ℕ => ∏ i ∈ range j, ((a N : ℝ) / N - i / N) from funext e, hc]
  exact tendsto_finsetProd _ fun i _ => ha.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))

/-- The hypergeometric probabilities tend to the binomial probabilities. -/
theorem dl_hypergeometricPmf_tendsto {K : ℕ → ℕ} {p : ℝ} (hK : ∀ N, K N ≤ N)
    (hp : Tendsto (fun N : ℕ => (K N : ℝ) / N) atTop (𝓝 p)) {n k : ℕ} (hk : k ≤ n) :
    Tendsto (fun N => dlHypergeometricPmf N (K N) n k) atTop (𝓝 (dlBinomialPmf n p k)) := by
  have hq : Tendsto (fun N : ℕ => ((N - K N : ℕ) : ℝ) / N) atTop (𝓝 (1 - p)) := by
    refine (tendsto_const_nhds.sub hp).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (hK N)]
    field_simp
  have hone : Tendsto (fun N : ℕ => ((N : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    rw [div_self this]
  have h1 := dl_tendsto_descFactorial_div hp k
  have h2 := dl_tendsto_descFactorial_div hq (n - k)
  have h3 := dl_tendsto_descFactorial_div (a := fun N => N) hone n
  have hlim := ((h1.mul h2).div h3 (by simp)).const_mul (n.choose k : ℝ)
  have hval : dlBinomialPmf n p k = n.choose k * (p ^ k * (1 - p) ^ (n - k) / 1 ^ n) := by
    rw [dlBinomialPmf, one_pow, div_one, mul_assoc]
  rw [hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max n 1)] with N hN
  have hNn : n ≤ N := le_of_max_le_left hN
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 1 ≤ N := le_of_max_le_right hN
    positivity
  have hc : ∀ a j : ℕ, (a.choose j : ℝ) = (a.descFactorial j : ℝ) / (j.factorial : ℝ) := by
    intro a j
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  have hD : (0 : ℝ) < N.descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hNn)
  have hfact : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hpow : (N : ℝ) ^ n = (N : ℝ) ^ k * (N : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  simp only [Pi.div_apply]
  rw [dlHypergeometricPmf, hc (K N) k, hc (N - K N) (n - k), hc N n, hpow, ← hfact]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  have : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Proposition (The hypergeometric law tends to the binomial law).** Fix `n ≥ 1` and
`0 ≤ k ≤ n`. For each `N` let `X_N ∼ Hyp(N, K_N, n)`, and suppose that `K_N / N → p` as
`N → ∞`. Then `P(X_N = k) → C(n, k) pᵏ (1 - p)ⁿ⁻ᵏ`.

In Lean: `X_N ∼ Hyp(N, K_N, n)` is assumed for `N ≥ n`, with `K_N ≤ N` for each `N`. The bound
`n ≥ 1` is not used. -/
@[book "prop:hypergeometric-binomial-limit"]
theorem dl_hypergeometric_binomial_limit {P : Measure Ω} {X : ℕ → Ω → ℕ} {K : ℕ → ℕ}
    {n k : ℕ} {p : ℝ} (hk : k ≤ n) (hK : ∀ N, K N ≤ N)
    (hX : ∀ N, n ≤ N → DlHypergeometric P (X N) N (K N) n)
    (hp : Tendsto (fun N : ℕ => (K N : ℝ) / N) atTop (𝓝 p)) :
    Tendsto (fun N => P.real {ω | X N ω = k}) atTop
      (𝓝 (n.choose k * p ^ k * (1 - p) ^ (n - k))) := by
  refine (dl_hypergeometricPmf_tendsto hK hp hk).congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [hX N hN k hk]

/-! ### Poisson -/

/-- The Poisson probabilities `e^(-r) rᵏ / k!`. -/
noncomputable def dlPoissonPmf (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * r ^ k / k.factorial

/-- **Definition (Poisson distribution).** Let `λ > 0`. A random variable `X` with values in
`{0, 1, 2, …}` has the Poisson distribution with the parameter `λ` if
`P(X = k) = e^(-λ) λᵏ / k!` for `k = 0, 1, 2, …`. We write `X ∼ Poisson(λ)`.

In Lean: the parameter is called `r`, and the bound `r > 0` is not part of the definition. -/
@[book "def:poisson"]
def DlPoisson (P : Measure Ω) (X : Ω → ℕ) (r : ℝ) : Prop :=
  ∀ k, P.real {ω | X ω = k} = dlPoissonPmf r k

/-- The Poisson probabilities of the book are those of Mathlib's `poissonMeasure`. -/
theorem dlPoissonPmf_eq_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    dlPoissonPmf r k = (poissonMeasure r).real {k} := by
  rw [poissonMeasure_real_singleton, dlPoissonPmf]

/-- A random variable `X` has the law `Poisson(r)` of the book exactly when it has the law
`poissonMeasure r` of Mathlib. -/
theorem dlPoisson_iff_hasLaw {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) (r : ℝ≥0) : DlPoisson P X r ↔ HasLaw X (poissonMeasure r) P := by
  constructor
  · intro h
    refine ⟨hX.aemeasurable, Measure.ext_of_measureReal_singleton fun k => ?_⟩
    rw [map_measureReal_apply hX (measurableSet_singleton k), ← dlPoissonPmf_eq_poissonMeasure]
    exact h k
  · intro h k
    rw [dlPoissonPmf_eq_poissonMeasure, ← h.map_eq, map_measureReal_apply hX
      (measurableSet_singleton k)]
    rfl

theorem dl_hasSum_poissonPmf (r : ℝ) : HasSum (dlPoissonPmf r) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  convert h using 1
  ext k
  rw [dlPoissonPmf]
  ring

theorem dl_poissonPmf_succ (r : ℝ) (k : ℕ) :
    dlPoissonPmf r (k + 1) * ((k : ℝ) + 1) = r * dlPoissonPmf r k := by
  rw [dlPoissonPmf, dlPoissonPmf, Nat.factorial_succ]
  push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem dl_hasSum_poissonPmf_mul (r : ℝ) :
    HasSum (fun k : ℕ => dlPoissonPmf r k * k) r := by
  refine dl_hasSum_shift (by simp) ?_
  convert (dl_hasSum_poissonPmf r).mul_left r using 1
  · ext k
    push_cast
    rw [dl_poissonPmf_succ]
  · ring

theorem dl_hasSum_poissonPmf_mul_sq (r : ℝ) :
    HasSum (fun k : ℕ => dlPoissonPmf r k * (k : ℝ) ^ 2) (r * (r + 1)) := by
  refine dl_hasSum_shift (by simp) ?_
  convert ((dl_hasSum_poissonPmf_mul r).add (dl_hasSum_poissonPmf r)).mul_left r using 1
  ext k
  push_cast
  rw [show dlPoissonPmf r (k + 1) * ((k : ℝ) + 1) ^ 2 =
    dlPoissonPmf r (k + 1) * ((k : ℝ) + 1) * ((k : ℝ) + 1) by ring, dl_poissonPmf_succ]
  ring

/-- **Theorem (Mean and variance of the Poisson law).** Let `X ∼ Poisson(λ)`. Then `E[X] = λ`
and `Var(X) = λ`.

In Lean: the parameter is called `r`, and the proof does not use `r > 0`. -/
@[book "thm:poisson-mean-variance"]
theorem dl_poisson_mean_variance {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : Measurable X) {r : ℝ} (h : DlPoisson P X r) :
    ∫ ω, (X ω : ℝ) ∂P = r ∧ variance (fun ω => (X ω : ℝ)) P = r := by
  have h' : ∀ k, P.real {ω | X ω = k} = dlPoissonPmf r k := h
  have e1 : HasSum (fun k : ℕ => P.real {ω | X ω = k} * (k : ℝ)) r := by
    simpa only [h'] using dl_hasSum_poissonPmf_mul r
  have e2 : HasSum (fun k : ℕ => P.real {ω | X ω = k} * (k : ℝ) ^ 2) (r * (r + 1)) := by
    simpa only [h'] using dl_hasSum_poissonPmf_mul_sq r
  refine ⟨?_, ?_⟩
  · rw [dl_integral_eq hX (fun k : ℕ => (k : ℝ)), e1.tsum_eq]
  · rw [dl_variance_eq hX e2.summable, e1.tsum_eq, e2.tsum_eq]
    ring

/-- **Theorem (Poisson limit theorem).** Let `λ > 0`, and let `pₙ ∈ [0, 1]` be numbers with
`n pₙ → λ` as `n → ∞`. Let `Xₙ ∼ Bin(n, pₙ)`. Then for each `k = 0, 1, 2, …`,
`P(Xₙ = k) → e^(-λ) λᵏ / k!`.

In Lean: the parameter is called `r`. The proof uses only `n pₙ → r`, so the bounds `r > 0` and
`0 ≤ pₙ ≤ 1` are not hypotheses. -/
@[book "thm:poisson-limit"]
theorem dl_poisson_limit {P : Measure Ω} {X : ℕ → Ω → ℕ} {p : ℕ → ℝ} {r : ℝ}
    (hX : ∀ n, DlBinomial P (X n) n (p n))
    (hr : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n => P.real {ω | X n ω = k}) atTop (𝓝 (dlPoissonPmf r k)) := by
  refine (tendsto_choose_mul_pow_of_tendsto_mul_atTop k hr).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [hX n k hn, dlBinomialPmf]

/-! ### The slot model -/

theorem dl_tendsto_floor_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * t⌋₊ : ℝ) / n) atTop (𝓝 t) := by
  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht).comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, mul_comm t]

theorem dl_tendsto_floor_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ⌊(n : ℝ) * t⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht)

/-- `(1 - r / n)^(⌊n t⌋ - k) → e^(-r t)`. -/
theorem dl_tendsto_one_sub_pow_floor {r t : ℝ} (ht : 0 < t) (k : ℕ) :
    Tendsto (fun n : ℕ => (1 - r / n) ^ (⌊(n : ℝ) * t⌋₊ - k)) atTop
      (𝓝 (Real.exp (-(r * t)))) := by
  have hA : Tendsto (fun n : ℕ => (1 - r / n) ^ n) atTop (𝓝 (Real.exp (-r))) := by
    have hg : Tendsto (fun n : ℕ => (n : ℝ) * (-r / n)) atTop (𝓝 (-r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    refine (Real.tendsto_one_add_pow_exp_of_tendsto hg).congr fun n => ?_
    rw [neg_div, ← sub_eq_add_neg]
  have hB : Tendsto (fun n : ℕ => ((⌊(n : ℝ) * t⌋₊ - k : ℕ) : ℝ) / n) atTop (𝓝 t) := by
    have h := (dl_tendsto_floor_div ht.le).sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [(dl_tendsto_floor_atTop ht).eventually_ge_atTop k] with n hn
    rw [Nat.cast_sub hn, sub_div]
  have hC := hA.rpow hB (Or.inl (Real.exp_pos _).ne')
  rw [← Real.exp_mul, neg_mul] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈r⌉₊] with n hn hnr
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb : 0 ≤ 1 - r / n := by
    have : r ≤ n := (Nat.le_ceil r).trans (by exact_mod_cast hnr)
    rw [sub_nonneg, div_le_one hn0]
    exact this
  rw [← Real.rpow_natCast (1 - r / n) n, ← Real.rpow_mul hb, mul_div_cancel₀ _ hn0.ne',
    Real.rpow_natCast]

/-- `C(⌊n t⌋, k) (r / n)ᵏ → (r t)ᵏ / k!`. -/
theorem dl_tendsto_choose_floor {r t : ℝ} (ht : 0 < t) (k : ℕ) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * t⌋₊.choose k : ℝ) * (r / n) ^ k) atTop
      (𝓝 ((r * t) ^ k / k.factorial)) := by
  have e1 := ((isEquivalent_choose k).comp_tendsto (dl_tendsto_floor_atTop ht)).mul
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (r / n) ^ k))
  have e2 : (fun n : ℕ => ((⌊(n : ℝ) * t⌋₊ : ℝ) ^ k / k.factorial) * (r / n) ^ k) =ᶠ[atTop]
      fun n : ℕ => ((⌊(n : ℝ) * t⌋₊ : ℝ) / n * r) ^ k / k.factorial :=
    Eventually.of_forall fun n => by ring
  have e := e1.trans e2.isEquivalent
  refine (Asymptotics.IsEquivalent.tendsto_nhds_iff e).2 ?_
  have := (((dl_tendsto_floor_div ht.le).mul_const r).pow k).div_const (k.factorial : ℝ)
  rwa [mul_comm t r] at this

/-- **Proposition (Counts and waits in the slot model).** Let `λ > 0` and `t > 0`.

1. `Nₙ(t) ∼ Bin(⌊nt⌋, λ / n)`, and `P(Nₙ(t) = k) → e^(-λt) (λt)ᵏ / k!` for each `k`, as
   `n → ∞`.
2. `n Tₙ ∼ Geom(λ / n)`, and `P(Tₙ > t) → e^(-λt)` as `n → ∞`.
3. The counts of events in disjoint intervals of time are independent.

In Lean: the parameter is called `r`. The laws `Nₙ(t) ∼ Bin(⌊nt⌋, r / n)` and `n Tₙ ∼ Geom(r / n)`
are hypotheses on the variables `N n` and `G n = n Tₙ`, and part 1 and part 2 prove the limits. For
part 3 the events `H i` that slot `i` holds an event are independent, and the counts over two
disjoint sets of slots `S` and `T` are independent.

Partial: The slot model is not built. That the counts and the waits have these two laws is left
out. -/
@[book "prop:dl-slots-limit"]
theorem dl_slots_limit {P : Measure Ω} [IsProbabilityMeasure P] {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) :
    (∀ N : ℕ → Ω → ℕ, (∀ n, DlBinomial P (N n) ⌊(n : ℝ) * t⌋₊ (r / n)) → ∀ k : ℕ,
      Tendsto (fun n => P.real {ω | N n ω = k}) atTop
        (𝓝 (Real.exp (-(r * t)) * (r * t) ^ k / k.factorial))) ∧
    (∀ G : ℕ → Ω → ℕ, (∀ n, Measurable (G n)) → (∀ n, DlGeometric P (G n) (r / n)) →
      Tendsto (fun n => P.real {ω | t < (G n ω : ℝ) / n}) atTop
        (𝓝 (Real.exp (-(r * t))))) ∧
    (∀ H : ℕ → Set Ω, (∀ i, MeasurableSet (H i)) → iIndepSet H P →
      ∀ S T : Finset ℕ, Disjoint S T →
        IndepFun (fun ω => ∑ i ∈ S, (H i).indicator (fun _ => (1 : ℕ)) ω)
          (fun ω => ∑ i ∈ T, (H i).indicator (fun _ => (1 : ℕ)) ω) P) := by
  refine ⟨fun N hN k => ?_, fun G hG hgeom => ?_, fun H hH hind S T hST => ?_⟩
  · have h := (dl_tendsto_choose_floor (r := r) ht k).mul
      (dl_tendsto_one_sub_pow_floor (r := r) ht k)
    rw [show Real.exp (-(r * t)) * (r * t) ^ k / k.factorial =
      (r * t) ^ k / k.factorial * Real.exp (-(r * t)) by ring]
    refine h.congr' ?_
    filter_upwards [(dl_tendsto_floor_atTop ht).eventually_ge_atTop k] with n hn
    rw [hN n k hn, dlBinomialPmf, mul_assoc]
  · have h := dl_tendsto_one_sub_pow_floor (r := r) ht 0
    simp only [Nat.sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈r⌉₊] with n hn hnr
    have hn0 : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hq0 : 0 < r / n := div_pos hr hn0
    have hq1 : r / n ≤ 1 := by
      have : r ≤ n := (Nat.le_ceil r).trans (by exact_mod_cast hnr)
      rw [div_le_one hn0]
      exact this
    have e : {ω | t < (G n ω : ℝ) / n} = {ω | ⌊(n : ℝ) * t⌋₊ < G n ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [lt_div_iff₀ hn0, Nat.floor_lt (by positivity), mul_comm]
    rw [e, (hgeom n).tail (hG n) hq0 hq1]
  · have h1 := hind.iIndepFun_indicator (β := ℕ) (m := inferInstance)
    have h2 := h1.indepFun_finset S T hST fun i => measurable_const.indicator (hH i)
    have h3 := h2.comp (φ := fun x : S → ℕ => ∑ i, x i) (ψ := fun x : T → ℕ => ∑ i, x i)
      (by fun_prop) (by fun_prop)
    convert h3 using 1
    · ext ω
      exact (Finset.sum_coe_sort S _).symm
    · ext ω
      exact (Finset.sum_coe_sort T _).symm

end Math3.P1
