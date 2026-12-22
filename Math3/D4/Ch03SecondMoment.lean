/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Math3.Core

/-!
# D4 Chapter 3: the second moment method

This module states and proves results of Chapter 3 of the volume D4.

* The second moment bound `P(X = 0) ≤ Var X / (E X)²`, from Chebyshev's inequality.
* The sums `μ` and `Δ` of a family of events with a relation of dependence, and the bound
  `Var X ≤ μ + Δ` for the number `X` of the events that occur.
* The inequality of Paley and Zygmund.
* Sets with distinct subset sums.

Not stated here: the thresholds for `K_4` and for small subgraphs of `G(n, p)`, the theorem of
Hardy and Ramanujan on the number of prime factors, the bound of Erdős and Moser on sets with
distinct subset sums, the clique number of `G(n, 1/2)`, and the correlated cases.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The second moment bound.** Let `X` be a random variable with `E[X²] < ∞` and `E X > 0`.
Then `P(X = 0) ≤ P(|X - E X| ≥ E X) ≤ Var X / (E X)²`. More generally, for each `ε > 0`,
`P(|X - E X| ≥ ε E X) ≤ Var X / (ε² (E X)²)`.

In Lean: `E[X²] < ∞` is `MemLp X 2 P`. -/
@[book "thm:smm-second-moment"]
theorem second_moment_book [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hE : 0 < P[X]) :
    P {ω | X ω = 0} ≤ P {ω | P[X] ≤ |X ω - P[X]|} ∧
      P {ω | P[X] ≤ |X ω - P[X]|} ≤ ENNReal.ofReal (variance X P / P[X] ^ 2) ∧
      ∀ ε > 0, P {ω | ε * P[X] ≤ |X ω - P[X]|} ≤
        ENNReal.ofReal (variance X P / (ε ^ 2 * P[X] ^ 2)) := by
  refine ⟨measure_mono fun ω (h : X ω = 0) => ?_, meas_ge_le_variance_div_sq hX hE,
    fun ε hε => ?_⟩
  · simp [Set.mem_ofPred_eq, h, abs_of_pos hE]
  · rw [← mul_pow]
    exact meas_ge_le_variance_div_sq hX (mul_pos hε hE)

variable {I : Type*} [Fintype I]

/-- The sum `μ = ∑ P(A_i)` of the probabilities of a finite family of events. -/
noncomputable def muBook (P : Measure Ω) (A : I → Set Ω) : ℝ :=
  ∑ i, P.real (A i)

/-- **The sum over dependent pairs.** Let `(A_i)_{i ∈ I}` be events, for a finite set `I`. Let
`∼` be a symmetric relation on `I`, with `i ≁ i`, such that `A_i` and `A_j` are independent
whenever `i ≠ j` and `i ≁ j`. Then `μ = ∑_{i ∈ I} P(A_i)` and
`Δ = ∑_{(i, j) : i ∼ j} P(A_i ∩ A_j)`, where `Δ` is a sum over the ordered pairs. Here `i ∼ j`
is read "`i` and `j` may be dependent".

In Lean: `μ` is `muBook` and `Δ` is `deltaBook`; the conditions on `∼` are hypotheses of the
results that use them. -/
@[book "def:smm-delta"]
noncomputable def deltaBook (P : Measure Ω) (A : I → Set Ω) (r : I → I → Prop)
    [DecidableRel r] : ℝ :=
  ∑ i, ∑ j with r i j, P.real (A i ∩ A j)

/-- The count `X = ∑ 1_{A_i}` of the events that occur. -/
noncomputable def countBook (A : I → Set Ω) (ω : Ω) : ℝ :=
  ∑ i, (A i).indicator 1 ω

omit [Fintype I] in
theorem memLp_indicator_one [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    MemLp (A.indicator (1 : Ω → ℝ)) 2 P :=
  memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))

theorem memLp_countBook [IsProbabilityMeasure P] {A : I → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) : MemLp (countBook A) 2 P :=
  memLp_finsetSum _ fun i _ => memLp_indicator_one (hA i)

/-- **The variance of a count.** Let `X = ∑_{i ∈ I} 1_{A_i}`, with `μ` and `Δ` as in
`def:smm-delta`. Then `E X = μ` and `Var X ≤ μ + Δ`. So, if `μ > 0`, then
`P(X = 0) ≤ 1/μ + Δ/μ²`.

In Lean: the relation needs neither symmetry nor `i ≁ i`, and independence is asked only of the
pairs `i ≠ j` with `i ≁ j`. -/
@[book "prop:smm-variance-indicators"]
theorem variance_count_book [IsProbabilityMeasure P] {A : I → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (r : I → I → Prop) [DecidableRel r]
    (hind : ∀ i j, i ≠ j → ¬ r i j → IndepSet (A i) (A j) P) :
    P[countBook A] = muBook P A ∧
      variance (countBook A) P ≤ muBook P A + deltaBook P A r ∧
      (0 < muBook P A → P {ω | countBook A ω = 0} ≤
        ENNReal.ofReal (1 / muBook P A + deltaBook P A r / muBook P A ^ 2)) := by
  classical
  have hE : P[countBook A] = muBook P A := by
    unfold countBook muBook
    rw [integral_finsetSum _ fun i _ => (memLp_indicator_one (hA i)).integrable one_le_two]
    simp [integral_indicator_one (hA _)]
  have hcov : ∀ i j, cov[(A i).indicator (1 : Ω → ℝ), (A j).indicator 1; P] =
      P.real (A i ∩ A j) - P.real (A i) * P.real (A j) := by
    intro i j
    rw [covariance_eq_sub (memLp_indicator_one (hA i)) (memLp_indicator_one (hA j)),
      ← Set.inter_indicator_one, integral_indicator_one ((hA i).inter (hA j)),
      integral_indicator_one (hA i), integral_indicator_one (hA j)]
  have hterm : ∀ i j, cov[(A i).indicator (1 : Ω → ℝ), (A j).indicator 1; P] ≤
      (if i = j then P.real (A i) else 0) + (if r i j then P.real (A i ∩ A j) else 0) := by
    intro i j
    rw [hcov]
    have h1 : 0 ≤ P.real (A i) * P.real (A j) := by positivity
    have h2 : 0 ≤ P.real (A i ∩ A j) := measureReal_nonneg
    by_cases hij : i = j
    · subst hij
      have h3 : 0 ≤ P.real (A i) := measureReal_nonneg
      simp only [Set.inter_self, ite_true]
      split_ifs <;> linarith
    · by_cases hr : r i j
      · simp only [hij, hr, ite_false, ite_true]
        linarith
      · simp only [hij, hr, ite_false, add_zero]
        rw [measureReal_def, measureReal_def, measureReal_def,
          (hind i j hij hr).measure_inter_eq_mul, ENNReal.toReal_mul, sub_self]
  have hvar : variance (countBook A) P ≤ muBook P A + deltaBook P A r := by
    have : countBook A = fun ω => ∑ i, (A i).indicator (1 : Ω → ℝ) ω := rfl
    rw [this, variance_fun_sum fun i => memLp_indicator_one (hA i)]
    calc ∑ i, ∑ j, cov[(A i).indicator (1 : Ω → ℝ), (A j).indicator 1; P]
        ≤ ∑ i, ∑ j, ((if i = j then P.real (A i) else 0) +
          (if r i j then P.real (A i ∩ A j) else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = muBook P A + deltaBook P A r := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            muBook, deltaBook, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine ⟨hE, hvar, fun hμ => ?_⟩
  obtain ⟨h1, h2, -⟩ := second_moment_book (memLp_countBook hA) (hE ▸ hμ)
  refine (h1.trans h2).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hE, div_add_div _ _ hμ.ne' (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have := mul_le_mul_of_nonneg_right hvar (by positivity : (0 : ℝ) ≤ muBook P A * muBook P A ^ 2)
  nlinarith [this]

/-- **Paley and Zygmund.** Let `X ≥ 0` be a random variable with `0 < E[X²] < ∞`, and let
`0 ≤ θ < 1`. Then `P(X > θ E X) ≥ (1 - θ)² (E X)² / E[X²]`.

In Lean: a random variable is a measurable function, and `E[X²] < ∞` is `MemLp X 2 P`. -/
@[book "thm:smm-paley-zygmund"]
theorem paley_zygmund_book [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX : MemLp X 2 P) (hX2 : 0 < P[X ^ 2]) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (1 - θ) ^ 2 * P[X] ^ 2 / P[X ^ 2] ≤ P.real {ω | θ * P[X] < X ω} := by
  set B := {ω | θ * P[X] < X ω} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hXm
  have hXi : Integrable X P := hX.integrable one_le_two
  have hE0 : 0 ≤ P[X] := integral_nonneg hX0
  -- the part of `E X` off `B` is at most `θ E X`
  have hoff : ∫ ω in Bᶜ, X ω ∂P ≤ θ * P[X] := by
    calc ∫ ω in Bᶜ, X ω ∂P ≤ ∫ _ in Bᶜ, θ * P[X] ∂P :=
          setIntegral_mono_on hXi.integrableOn (integrableOn_const) hBm.compl
            fun ω hω => not_lt.1 hω
      _ = P.real Bᶜ * (θ * P[X]) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (θ * P[X]) := mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = θ * P[X] := one_mul _
  -- the part on `B`, by Cauchy and Schwarz
  have hon : ∫ ω in B, X ω ∂P ≤ √(P[X ^ 2]) * √(P.real B) := by
    rw [← integral_indicator hBm]
    have hmul : B.indicator X = fun ω => X ω * B.indicator (1 : Ω → ℝ) ω := by
      funext ω
      by_cases hω : ω ∈ B <;> simp [hω]
    rw [hmul]
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
      (f := X) (g := B.indicator (1 : Ω → ℝ)) (Filter.Eventually.of_forall hX0)
      (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      (by simpa using hX) (by simpa using memLp_indicator_one (P := P) hBm)
    have hsq : ∀ ω, B.indicator (1 : Ω → ℝ) ω ^ (2 : ℝ) = B.indicator 1 ω := by
      intro ω
      by_cases hω : ω ∈ B <;> simp [hω]
    have hX2' : ∀ ω, X ω ^ (2 : ℝ) = (X ^ 2) ω := fun ω => by
      rw [Pi.pow_apply, ← Real.rpow_natCast]
      norm_num
    simp only [hsq, hX2', integral_indicator_one hBm] at hH
    rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hsplit : ∫ ω in B, X ω ∂P + ∫ ω in Bᶜ, X ω ∂P = P[X] := integral_add_compl hBm hXi
  -- `(1 - θ) E X ≤ √(E X²) √(P B)`, then square
  have hkey : (1 - θ) * P[X] ≤ √(P[X ^ 2]) * √(P.real B) := by linarith
  have hsq : ((1 - θ) * P[X]) ^ 2 ≤ P[X ^ 2] * P.real B := by
    have h0 : 0 ≤ (1 - θ) * P[X] := mul_nonneg (by linarith) hE0
    calc ((1 - θ) * P[X]) ^ 2 ≤ (√(P[X ^ 2]) * √(P.real B)) ^ 2 := pow_le_pow_left₀ h0 hkey 2
      _ = P[X ^ 2] * P.real B := by
        rw [mul_pow, Real.sq_sqrt hX2.le, Real.sq_sqrt measureReal_nonneg]
  rw [div_le_iff₀ hX2]
  nlinarith [hsq]

/-- **Distinct subset sums.** A set `{x_1, …, x_k}` of `k` positive integers is a set with
distinct subset sums when its `2^k` subsets have `2^k` different sums. Here the empty subset has
the sum 0. -/
@[book "def:smm-distinct-sums"]
def HasDistinctSubsetSumsBook (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 0 < x) ∧ Set.InjOn (fun T : Finset ℕ => ∑ x ∈ T, x) S.powerset

end Math3.D4
