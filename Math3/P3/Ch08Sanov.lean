/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Math3.P3.Ch08Cramer

/-!
# P3 Chapter 8: relative entropy and Sanov's theorem

This module states and proves results of Chapter 8 of the volume P3.

* Types and the relative entropy.
* Gibbs's inequality.
* The method of types and Sanov's theorem on a finite alphabet.
* The contraction principle on a finite alphabet.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Nat

variable {A : Type*} [Fintype A]

section Entropy

/-- The simplex of the laws on a finite alphabet `A`: the vectors with entries `≥ 0` and the
sum `1`. -/
def ldevSimplex (A : Type*) [Fintype A] : Set (A → ℝ) := {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

theorem ldevSimplex_measurableSet (A : Type*) [Fintype A] : MeasurableSet (ldevSimplex A) := by
  have h1 : IsClosed {w : A → ℝ | ∀ a, 0 ≤ w a} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have h2 : IsClosed {w : A → ℝ | ∑ a, w a = 1} :=
    isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
  have h3 : ldevSimplex A = {w | ∀ a, 0 ≤ w a} ∩ {w | ∑ a, w a = 1} := Set.ext fun _ => Iff.rfl
  rw [h3]
  exact (h1.inter h2).measurableSet

/-- **Definition (relative entropy).** Let `ν` and `μ` be laws on `A`. The relative entropy of `ν`
with respect to `μ` is `H(ν | μ) = ∑_a ν_a log(ν_a / μ_a)`, with `0 log 0 = 0`, and `H(ν | μ) = ∞`
if `ν_a > 0 = μ_a` for some `a`. In Lean: a law on the finite alphabet `A` is a vector of the
simplex `ldevSimplex A`. The declaration `ldevKl` has the definition for laws on any space. -/
@[book "def:ldev-relative-entropy"]
noncomputable def ldevEntropy (ν μ : A → ℝ) : EReal :=
  open Classical in
  if ∀ a, μ a = 0 → ν a = 0 then ((∑ a, ν a * Real.log (ν a / μ a) : ℝ) : EReal) else ⊤

/-- **Definition (relative entropy), general laws.** For laws on any space,
`H(ν | μ) = ∫ log(dν/dμ) dν` if `ν` has a density with respect to `μ`, and `∞` otherwise. In Lean:
this is Mathlib's `InformationTheory.klDiv`, and `ldev_klDiv_spec` proves this form of it. -/
@[book "def:ldev-relative-entropy"]
noncomputable abbrev ldevKl {E : Type*} [MeasurableSpace E] (ν μ : Measure E) : ℝ≥0∞ :=
  InformationTheory.klDiv ν μ

/-- The relative entropy of general laws is `∫ log(dν/dμ) dν` if `ν` has a density with respect to
`μ`, and `∞` otherwise. When the logarithm of the density is not integrable, its integral is `∞`,
since the integral of the negative part is always finite. -/
theorem ldev_klDiv_spec {E : Type*} [MeasurableSpace E] (ν μ : Measure E) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    (ν ≪ μ → Integrable (fun y => Real.log (ν.rnDeriv μ y).toReal) ν →
      ((ldevKl ν μ : ℝ≥0∞) : EReal) =
        ((∫ y, Real.log (ν.rnDeriv μ y).toReal ∂ν : ℝ) : EReal)) ∧
    (ν ≪ μ → ¬ Integrable (fun y => Real.log (ν.rnDeriv μ y).toReal) ν →
      ldevKl ν μ = ⊤) ∧
    (¬ ν ≪ μ → ldevKl ν μ = ⊤) := by
  unfold ldevKl
  refine ⟨fun h hi => ?_, fun _ hi => InformationTheory.klDiv_of_not_integrable hi,
    fun h => InformationTheory.klDiv_of_not_ac h⟩
  have h1 : InformationTheory.klDiv ν μ ≠ ⊤ := InformationTheory.klDiv_ne_top h hi
  have h2 := InformationTheory.toReal_klDiv_of_measure_eq h (by simp)
  rw [← ENNReal.ofReal_toReal h1, EReal.coe_ennreal_ofReal, h2]
  refine congrArg _ (max_eq_left ?_)
  rw [← h2]
  exact ENNReal.toReal_nonneg

theorem ldevEntropy_of_ac {ν μ : A → ℝ} (h : ∀ a, μ a = 0 → ν a = 0) :
    ldevEntropy ν μ = ((∑ a, ν a * Real.log (ν a / μ a) : ℝ) : EReal) := by
  rw [ldevEntropy, ite_eq_left h]

theorem ldevEntropy_of_not {ν μ : A → ℝ} (h : ¬ ∀ a, μ a = 0 → ν a = 0) :
    ldevEntropy ν μ = ⊤ := by
  rw [ldevEntropy, ite_eq_right h]

theorem ldev_entropy_term_le {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (h : μ = 0 → ν = 0) :
    ν - μ ≤ ν * Real.log (ν / μ) := by
  rcases hν.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_sub]
    exact neg_nonpos.2 hμ
  · have hμ0 : 0 < μ := lt_of_le_of_ne hμ fun h1 => h0.ne' (h h1.symm)
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hμ0 h0)) hν
    have h2 : Real.log (μ / ν) = -Real.log (ν / μ) := by rw [← Real.log_inv, inv_div]
    have h3 : ν * (μ / ν - 1) = μ - ν := by
      field_simp
    rw [h2, h3] at h1
    linarith

theorem ldev_entropy_term_lt {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (h : μ = 0 → ν = 0)
    (hne : ν ≠ μ) : ν - μ < ν * Real.log (ν / μ) := by
  have hμ0 : 0 < μ := lt_of_le_of_ne hμ fun h1 => hne (by rw [h h1.symm, h1])
  rcases hν.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_sub]
    exact neg_neg_of_pos hμ0
  · have h4 : μ / ν ≠ 1 := fun h5 => hne ((div_eq_one_iff_eq h0.ne').1 h5).symm
    have h1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hμ0 h0) h4) h0
    have h2 : Real.log (μ / ν) = -Real.log (ν / μ) := by rw [← Real.log_inv, inv_div]
    have h3 : ν * (μ / ν - 1) = μ - ν := by
      field_simp
    rw [h2, h3] at h1
    linarith

theorem ldevEntropy_nonneg {ν μ : A → ℝ} (hν : ν ∈ ldevSimplex A) (hμ : μ ∈ ldevSimplex A) :
    0 ≤ ldevEntropy ν μ := by
  by_cases h : ∀ a, μ a = 0 → ν a = 0
  · rw [ldevEntropy_of_ac h, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      ldev_entropy_term_le (hν.1 a) (hμ.1 a) (h a)
    rwa [Finset.sum_sub_distrib, hν.2, hμ.2, sub_self] at h1
  · rw [ldevEntropy_of_not h]
    exact le_top

theorem ldevEntropy_eq_zero_iff {ν μ : A → ℝ} (hν : ν ∈ ldevSimplex A)
    (hμ : μ ∈ ldevSimplex A) : ldevEntropy ν μ = 0 ↔ ν = μ := by
  constructor
  · intro h0
    by_cases h : ∀ a, μ a = 0 → ν a = 0
    · rw [ldevEntropy_of_ac h, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
      by_contra hne
      obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
      have h1 := Finset.sum_lt_sum (fun a (_ : a ∈ Finset.univ) =>
        ldev_entropy_term_le (hν.1 a) (hμ.1 a) (h a))
        ⟨b, Finset.mem_univ b, ldev_entropy_term_lt (hν.1 b) (hμ.1 b) (h b) hb⟩
      rw [Finset.sum_sub_distrib, hν.2, hμ.2, sub_self, h0] at h1
      exact lt_irrefl _ h1
    · rw [ldevEntropy_of_not h] at h0
      exact absurd h0 EReal.top_ne_zero
  · intro h
    rw [h, ldevEntropy_of_ac fun _ h1 => h1, ← EReal.coe_zero]
    refine congrArg _ (Finset.sum_eq_zero fun a _ => ?_)
    by_cases h1 : μ a = 0
    · rw [h1, zero_mul]
    · rw [div_self h1, Real.log_one, mul_zero]

/-- The function `Λ(θ) = log ∑_a μ_a e^{θ f(a)}` of a finite law. -/
noncomputable def ldevFinCumulant (μ f : A → ℝ) (θ : ℝ) : ℝ :=
  Real.log (∑ a, μ a * Real.exp (θ * f a))

/-- The tilted law on a finite alphabet, with the masses `μ_a e^{θ f(a) - Λ(θ)}`. -/
noncomputable def ldevFinTilt (μ f : A → ℝ) (θ : ℝ) (a : A) : ℝ :=
  μ a * Real.exp (θ * f a - ldevFinCumulant μ f θ)

theorem ldev_fin_sum_pos {μ : A → ℝ} (hμ : μ ∈ ldevSimplex A) (f : A → ℝ) (θ : ℝ) :
    0 < ∑ a, μ a * Real.exp (θ * f a) := by
  have h1 : ∃ a, μ a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 := hμ.2
    rw [Finset.sum_eq_zero fun a _ => hcon a] at h2
    exact zero_ne_one h2
  obtain ⟨b, hb⟩ := h1
  exact Finset.sum_pos' (fun a _ => mul_nonneg (hμ.1 a) (Real.exp_pos _).le)
    ⟨b, Finset.mem_univ b, mul_pos (lt_of_le_of_ne (hμ.1 b) (Ne.symm hb)) (Real.exp_pos _)⟩

theorem ldevFinTilt_eq {μ : A → ℝ} (hμ : μ ∈ ldevSimplex A) (f : A → ℝ) (θ : ℝ) (a : A) :
    ldevFinTilt μ f θ a =
      μ a * Real.exp (θ * f a) / ∑ b, μ b * Real.exp (θ * f b) := by
  rw [ldevFinTilt, ldevFinCumulant, Real.exp_sub, Real.exp_log (ldev_fin_sum_pos hμ f θ),
    mul_div_assoc]

theorem ldevFinTilt_mem {μ : A → ℝ} (hμ : μ ∈ ldevSimplex A) (f : A → ℝ) (θ : ℝ) :
    ldevFinTilt μ f θ ∈ ldevSimplex A := by
  refine ⟨fun a => mul_nonneg (hμ.1 a) (Real.exp_pos _).le, ?_⟩
  simp_rw [ldevFinTilt_eq hμ]
  rw [← Finset.sum_div, div_self (ldev_fin_sum_pos hμ f θ).ne']

theorem ldev_gibbs_identity {ν : A → ℝ} (hν : ν ∈ ldevSimplex A) (μ f : A → ℝ) (θ : ℝ) :
    ldevEntropy ν μ = ((θ * ∑ a, ν a * f a - ldevFinCumulant μ f θ : ℝ) : EReal) +
      ldevEntropy ν (ldevFinTilt μ f θ) := by
  have h0 : ∀ a, ldevFinTilt μ f θ a = 0 ↔ μ a = 0 := fun a => by
    rw [ldevFinTilt, mul_eq_zero, or_iff_left (Real.exp_pos _).ne']
  by_cases h : ∀ a, μ a = 0 → ν a = 0
  · rw [ldevEntropy_of_ac h, ldevEntropy_of_ac fun a ha => h a ((h0 a).1 ha), ← EReal.coe_add]
    refine congrArg _ ?_
    have h1 : ∀ a, ν a * Real.log (ν a / μ a) = (θ * (ν a * f a) - ν a * ldevFinCumulant μ f θ) +
        ν a * Real.log (ν a / ldevFinTilt μ f θ a) := fun a => by
      by_cases ha : ν a = 0
      · rw [ha]
        ring
      · have hb : μ a ≠ 0 := fun h2 => ha (h a h2)
        rw [Real.log_div ha hb, Real.log_div ha (fun h2 => hb ((h0 a).1 h2)), ldevFinTilt,
          Real.log_mul hb (Real.exp_pos _).ne', Real.log_exp]
        ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hν.2, one_mul]
  · rw [ldevEntropy_of_not h, ldevEntropy_of_not fun h2 => h fun a ha => h2 a ((h0 a).2 ha),
      EReal.coe_add_top]

/-- **Proposition (Gibbs's inequality).** Let `ν` and `μ` be laws on `A`. 1. `H(ν | μ) ≥ 0`, with
equality only for `ν = μ`. 2. Let `f : A → ℝ`, let `θ ∈ ℝ`, let `Λ(θ) = log ∑_a μ_a e^{θ f(a)}`, and
let `μ_θ` be the tilted law with the masses `μ_a e^{θ f(a) - Λ(θ)}`. Then
`H(ν | μ) = θ ∑_a ν_a f(a) - Λ(θ) + H(ν | μ_θ)`. -/
@[book "prop:ldev-gibbs"]
theorem ldev_gibbs {ν μ : A → ℝ} (hν : ν ∈ ldevSimplex A) (hμ : μ ∈ ldevSimplex A) :
    (0 ≤ ldevEntropy ν μ ∧ (ldevEntropy ν μ = 0 ↔ ν = μ)) ∧
    ∀ (f : A → ℝ) (θ : ℝ), ldevFinTilt μ f θ ∈ ldevSimplex A ∧
      ldevEntropy ν μ = ((θ * ∑ a, ν a * f a - ldevFinCumulant μ f θ : ℝ) : EReal) +
        ldevEntropy ν (ldevFinTilt μ f θ) :=
  ⟨⟨ldevEntropy_nonneg hν hμ, ldevEntropy_eq_zero_iff hν hμ⟩,
    fun f θ => ⟨ldevFinTilt_mem hμ f θ, ldev_gibbs_identity hν μ f θ⟩⟩

end Entropy

section Types

variable [DecidableEq A]

/-- The number of indices `i` with `x_i = a`. -/
def ldevCount {n : ℕ} (x : Fin n → A) (a : A) : ℕ :=
  (Finset.univ.filter fun i => x i = a).card

/-- **Definition (types).** The type of a sequence `x = (x_1, …, x_n) ∈ A^n` is the law `L(x)` on
`A` with the masses `L(x)_a = #{i : x_i = a} / n`. -/
@[book "def:ldev-type"]
noncomputable def ldevType {n : ℕ} (x : Fin n → A) (a : A) : ℝ :=
  ldevCount x a / n

omit [DecidableEq A] in
/-- **Definition (types), continued.** A law `ν` on `A` is a type of length `n` if each `n ν_a` is
an integer. -/
@[book "def:ldev-type"]
def LdevIsType (n : ℕ) (ν : A → ℝ) : Prop :=
  ν ∈ ldevSimplex A ∧ ∀ a, ∃ m : ℤ, (n : ℝ) * ν a = m

/-- **Definition (types), continued.** The type class of `ν` is
`T_n(ν) = {x ∈ A^n : L(x) = ν}`. -/
@[book "def:ldev-type"]
def ldevTypeClass (n : ℕ) (ν : A → ℝ) : Set (Fin n → A) :=
  {x | ldevType x = ν}

/-- **Definition (types), continued.** The empirical law of the sample is
`L_n = L(X_1, …, X_n)`. -/
@[book "def:ldev-type"]
noncomputable def ldevEmpirical {Ω : Type*} {n : ℕ} (X : Fin n → Ω → A) (ω : Ω) : A → ℝ :=
  ldevType fun i => X i ω

theorem ldev_sum_count {n : ℕ} (x : Fin n → A) : ∑ a, ldevCount x a = n := by
  have h := Finset.sum_fiberwise' (Finset.univ : Finset (Fin n)) x fun _ : A => 1
  simpa [ldevCount] using h

theorem ldev_prod_count {M : Type*} [CommMonoid M] {n : ℕ} (x : Fin n → A) (g : A → M) :
    ∏ i, g (x i) = ∏ a, g a ^ ldevCount x a := by
  rw [← Finset.prod_fiberwise' Finset.univ x g]
  exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_const, ldevCount]

omit [DecidableEq A] in
theorem LdevIsType.exists_nat {n : ℕ} {ν : A → ℝ} (h : LdevIsType n ν) :
    ∃ m : A → ℕ, (∀ a, (n : ℝ) * ν a = m a) ∧ ∑ a, m a = n := by
  have h1 : ∀ a, ∃ m : ℕ, (n : ℝ) * ν a = m := fun a => by
    obtain ⟨m, hm⟩ := h.2 a
    have h2 : (0 : ℝ) ≤ m := by
      rw [← hm]
      exact mul_nonneg (Nat.cast_nonneg n) (h.1.1 a)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast h2 : 0 ≤ m)
    exact ⟨k, by rw [hm, hk, Int.cast_natCast]⟩
  choose m hm using h1
  refine ⟨m, hm, ?_⟩
  have h3 : (∑ a, (m a : ℝ)) = n := by
    rw [← Finset.sum_congr rfl fun a _ => hm a, ← Finset.mul_sum, h.1.2, mul_one]
  exact_mod_cast h3

omit [Fintype A] in
theorem ldevType_eq_iff {n : ℕ} (hn : 1 ≤ n) {ν : A → ℝ} {m : A → ℕ}
    (hm : ∀ a, (n : ℝ) * ν a = m a) (x : Fin n → A) :
    ldevType x = ν ↔ ∀ a, ldevCount x a = m a := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  rw [funext_iff]
  refine forall_congr' fun a => ?_
  rw [ldevType, div_eq_iff hn0, mul_comm, hm a, Nat.cast_inj]

theorem ldevType_isType {n : ℕ} (hn : 1 ≤ n) (x : Fin n → A) : LdevIsType n (ldevType x) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  refine ⟨⟨fun a => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩,
    fun a => ⟨ldevCount x a, ?_⟩⟩
  · simp_rw [ldevType]
    rw [← Finset.sum_div, ← Nat.cast_sum, ldev_sum_count, div_self hn0]
  · rw [ldevType, mul_div_cancel₀ _ hn0, Int.cast_natCast]

omit [DecidableEq A] in
theorem ldev_isType_of_nat {n : ℕ} (hn : 1 ≤ n) {m : A → ℕ} (hm : ∑ a, m a = n) :
    LdevIsType n fun a => (m a : ℝ) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  refine ⟨⟨fun a => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩, fun a => ⟨m a, ?_⟩⟩
  · rw [← Finset.sum_div, ← Nat.cast_sum, hm, div_self hn0]
  · rw [mul_div_cancel₀ _ hn0, Int.cast_natCast]

theorem ldev_card_piAntidiag [Nonempty A] (n : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset A) n).card =
      (n + Fintype.card A - 1).choose (Fintype.card A - 1) := by
  have h1 : (Finset.finsuppAntidiag (Finset.univ : Finset A) n).card =
      (Finset.piAntidiag (Finset.univ : Finset A) n).card := by
    refine Finset.card_bij (fun f _ => ⇑f) (fun f hf => ?_)
      (fun f _ g _ h => DFunLike.coe_injective h) fun g hg => ?_
    · rw [Finset.mem_finsuppAntidiag] at hf
      exact Finset.mem_piAntidiag.2 ⟨hf.1, fun i _ => Finset.mem_univ i⟩
    · refine ⟨Finsupp.equivFunOnFinite.symm g, ?_, rfl⟩
      exact Finset.mem_finsuppAntidiag.2 ⟨(Finset.mem_piAntidiag.1 hg).1, Finset.subset_univ _⟩
  have hk : 0 < Fintype.card A := Fintype.card_pos
  rw [← h1, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, add_comm n]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem ldev_card_piAntidiag_le (n : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset A) n).card ≤ (n + 1) ^ Fintype.card A := by
  have h1 : Finset.piAntidiag (Finset.univ : Finset A) n ⊆
      Fintype.piFinset fun _ : A => Finset.range (n + 1) := fun m hm => by
    refine Fintype.mem_piFinset.2 fun a => Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_)
    rw [← (Finset.mem_piAntidiag.1 hm).1]
    exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  refine (Finset.card_le_card h1).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]

/-- The number of sequences with the counts `m` is the multinomial coefficient. -/
theorem ldev_card_class {n : ℕ} {m : A → ℕ} (hm : ∑ a, m a = n) :
    (Finset.univ.filter fun x : Fin n → A => ldevCount x = m).card =
      Nat.multinomial Finset.univ m := by
  have hmon : ∀ k : A → ℕ, ∏ a, (MvPolynomial.X a : MvPolynomial A ℕ) ^ k a =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := fun k => by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  have h1 := Fintype.sum_pow (fun a => (MvPolynomial.X a : MvPolynomial A ℕ)) n
  rw [Finset.sum_pow_eq_sum_piAntidiag] at h1
  have h2 := congrArg (fun p : MvPolynomial A ℕ => p.coeff (Finsupp.equivFunOnFinite.symm m)) h1
  beta_reduce at h2
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at h2
  have h3 : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset A) n,
      ((Nat.multinomial Finset.univ k : MvPolynomial A ℕ) *
        ∏ a, (MvPolynomial.X a : MvPolynomial A ℕ) ^ k a).coeff
          (Finsupp.equivFunOnFinite.symm m) =
      if k = m then Nat.multinomial Finset.univ k else 0 := fun k _ => by
    rw [hmon, ← nsmul_eq_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    by_cases h : k = m
    · simp [h]
    · simp [h, Finsupp.equivFunOnFinite.symm.injective.eq_iff]
  have h4 : ∀ x : Fin n → A,
      (∏ i, (MvPolynomial.X (x i) : MvPolynomial A ℕ)).coeff
        (Finsupp.equivFunOnFinite.symm m) =
      if ldevCount x = m then 1 else 0 := fun x => by
    rw [ldev_prod_count x fun a => (MvPolynomial.X a : MvPolynomial A ℕ), hmon,
      MvPolynomial.coeff_monomial]
    by_cases h : ldevCount x = m
    · simp [h]
    · simp [h, Finsupp.equivFunOnFinite.symm.injective.eq_iff]
  rw [Finset.sum_congr rfl h3, Finset.sum_congr rfl fun x _ => h4 x, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_piAntidiag.2 ⟨hm, fun i _ => Finset.mem_univ i⟩),
    Finset.sum_boole] at h2
  simpa using h2.symm

/-- `m! m^l ≤ l! m^m`. -/
theorem ldev_factorial_mul_pow_le (m l : ℕ) : m ! * m ^ l ≤ l ! * m ^ m := by
  rcases le_total m l with h | h
  · have h1 := Nat.factorial_mul_pow_sub_le_factorial h
    calc m ! * m ^ l = m ! * m ^ (l - m) * m ^ m := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ l ! * m ^ m := Nat.mul_le_mul_right _ h1
  · have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le m l)
    rw [Nat.sub_sub_self h] at h1
    calc m ! * m ^ l = l ! * m.descFactorial (m - l) * m ^ l := by rw [h1]
      _ ≤ l ! * m ^ (m - l) * m ^ l :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
      _ = l ! * m ^ m := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

omit [DecidableEq A] in
theorem ldev_multinomial_le {n : ℕ} {m l : A → ℕ} (hm : ∑ a, m a = n) (hl : ∑ a, l a = n) :
    Nat.multinomial Finset.univ l * ∏ a, m a ^ l a ≤
      Nat.multinomial Finset.univ m * ∏ a, m a ^ m a := by
  have h1 := Nat.multinomial_spec Finset.univ m
  have h2 := Nat.multinomial_spec Finset.univ l
  rw [hm] at h1
  rw [hl] at h2
  have hpm : 0 < ∏ a, (m a)! := Finset.prod_pos fun a _ => Nat.factorial_pos _
  have hpl : 0 < ∏ a, (l a)! := Finset.prod_pos fun a _ => Nat.factorial_pos _
  have h3 : ∏ a, ((m a)! * m a ^ l a) ≤ ∏ a, ((l a)! * m a ^ m a) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun a _ => ldev_factorial_mul_pow_le _ _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h3
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hpl hpm)
  calc (∏ a, (l a)!) * (∏ a, (m a)!) * (Nat.multinomial Finset.univ l * ∏ a, m a ^ l a) =
        ((∏ a, (l a)!) * Nat.multinomial Finset.univ l) *
          ((∏ a, (m a)!) * ∏ a, m a ^ l a) := by ring
    _ ≤ ((∏ a, (l a)!) * Nat.multinomial Finset.univ l) *
          ((∏ a, (l a)!) * ∏ a, m a ^ m a) := Nat.mul_le_mul_left _ h3
    _ = ((∏ a, (m a)!) * Nat.multinomial Finset.univ m) *
          ((∏ a, (l a)!) * ∏ a, m a ^ m a) := by rw [h1, h2]
    _ = _ := by ring

/-- The number of sequences of a type, times the probability of each under the type, lies between
`(n + 1)^{-k}` and `1`. -/
theorem ldev_class_bounds {n : ℕ} {m : A → ℕ} (hm : ∑ a, m a = n) :
    (Finset.univ.filter fun x : Fin n → A => ldevCount x = m).card * ∏ a, m a ^ m a ≤ n ^ n ∧
    n ^ n ≤ (n + 1) ^ Fintype.card A *
      ((Finset.univ.filter fun x : Fin n → A => ldevCount x = m).card * ∏ a, m a ^ m a) := by
  have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset A) m n
  rw [hm] at h1
  have hmem : m ∈ Finset.piAntidiag (Finset.univ : Finset A) n :=
    Finset.mem_piAntidiag.2 ⟨hm, fun i _ => Finset.mem_univ i⟩
  rw [ldev_card_class hm]
  constructor
  · rw [h1]
    exact Finset.single_le_sum (f := fun k : A → ℕ => Nat.multinomial Finset.univ k *
      ∏ a, m a ^ k a) (fun _ _ => Nat.zero_le _) hmem
  · rw [h1]
    refine (Finset.sum_le_card_nsmul _ _ _ fun l hl =>
      ldev_multinomial_le hm (Finset.mem_piAntidiag.1 hl).1).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (ldev_card_piAntidiag_le n)

omit [DecidableEq A] in
/-- `∏ μ_a^{n ν_a} n^n = e^{-nH(ν | μ)} ∏ (n ν_a)^{n ν_a}` for a type `ν`. -/
theorem ldev_exp_entropy {n : ℕ} (hn : 1 ≤ n) {ν μ : A → ℝ} (hμ : ∀ a, 0 ≤ μ a) {m : A → ℕ}
    (hm : ∀ a, (n : ℝ) * ν a = m a) (hsum : ∑ a, m a = n) (h : ∀ a, μ a = 0 → ν a = 0) :
    (∏ a, μ a ^ m a) * (n : ℝ) ^ n =
      Real.exp (-(n * ∑ a, ν a * Real.log (ν a / μ a))) * ∏ a, (m a : ℝ) ^ m a := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ n = ∏ a, (n : ℝ) ^ m a := by rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rcases Nat.eq_zero_or_pos (m a) with h0 | h0
  · have h2 : ν a = 0 := by
      have h3 := hm a
      rw [h0, Nat.cast_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left hn0.ne'
    simp [h0, h2]
  · have hm0 : (0 : ℝ) < m a := by exact_mod_cast h0
    have hν0 : 0 < ν a := by
      rw [← hm a] at hm0
      exact pos_of_mul_pos_right hm0 hn0.le
    have hμ0 : 0 < μ a := lt_of_le_of_ne (hμ a) fun h2 => hν0.ne' (h a h2.symm)
    have h2 : -((n : ℝ) * (ν a * Real.log (ν a / μ a))) = m a * Real.log (μ a / ν a) := by
      rw [← mul_assoc, hm a, ← inv_div, Real.log_inv]
      ring
    rw [h2, Real.exp_nat_mul, Real.exp_log (div_pos hμ0 hν0), ← mul_pow, ← mul_pow, ← hm a]
    congr 1
    field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace A]
  [MeasurableSingletonClass A]

omit [Fintype A] [DecidableEq A] in
theorem ldev_prob_seq {n : ℕ} {X : Fin n → Ω → A} (hind : iIndepFun X P) {μ : A → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hlaw : ∀ i a, P {ω | X i ω = a} = ENNReal.ofReal (μ a))
    (x : Fin n → A) : P {ω | ∀ i, X i ω = x i} = ENNReal.ofReal (∏ i, μ (x i)) := by
  have h1 := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => {x i})
    fun i _ => measurableSet_singleton _
  have h2 : ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' {x i} = {ω | ∀ i, X i ω = x i} := by
    ext ω
    simp
  rw [h2] at h1
  rw [h1, ENNReal.ofReal_prod_of_nonneg fun i _ => hμ _]
  exact Finset.prod_congr rfl fun i _ => hlaw i (x i)

theorem ldev_prob_type {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → A} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {μ : A → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hlaw : ∀ i a, P {ω | X i ω = a} = ENNReal.ofReal (μ a)) {ν : A → ℝ} {m : A → ℕ}
    (hm : ∀ a, (n : ℝ) * ν a = m a) :
    P {ω | ldevEmpirical X ω = ν} = ENNReal.ofReal
      ((Finset.univ.filter fun x : Fin n → A => ldevCount x = m).card * ∏ a, μ a ^ m a) := by
  have h1 : {ω | ldevEmpirical X ω = ν} =
      ⋃ x ∈ Finset.univ.filter fun x : Fin n → A => ldevCount x = m, {ω | ∀ i, X i ω = x i} := by
    ext ω
    have h2 : ω ∈ {ω | ldevEmpirical X ω = ν} ↔ ldevCount (fun i => X i ω) = m :=
      (ldevType_eq_iff hn hm _).trans funext_iff.symm
    rw [h2]
    constructor
    · intro h
      exact mem_iUnion₂.2 ⟨fun i => X i ω, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        fun i => rfl⟩
    · intro h
      obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 h
      have h4 : (fun i => X i ω) = x := funext h3
      rw [h4]
      exact (Finset.mem_filter.1 hx).2
  rw [h1, measure_biUnion_finset]
  · have h5 : ∀ x ∈ Finset.univ.filter fun x : Fin n → A => ldevCount x = m,
        P {ω | ∀ i, X i ω = x i} = ENNReal.ofReal (∏ a, μ a ^ m a) := fun x hx => by
      rw [ldev_prob_seq hind hμ hlaw, ldev_prod_count x μ, (Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro x _ y _ hxy
    refine Set.disjoint_left.2 fun ω h2 h3 => hxy (funext fun i => ?_)
    exact (h2 i).symm.trans (h3 i)
  · intro x _
    have h6 : {ω | ∀ i, X i ω = x i} = ⋂ i, X i ⁻¹' {x i} := by
      ext ω
      simp
    rw [h6]
    exact MeasurableSet.iInter fun i => hX i (measurableSet_singleton _)

omit [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem ldev_exp_neg_mul_top {n : ℕ} (hn : 1 ≤ n) : EReal.exp (-((n : EReal) * ⊤)) = 0 := by
  rw [EReal.mul_top_of_pos (by exact_mod_cast hn), EReal.neg_top, EReal.exp_bot]

omit [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem ldev_exp_neg_mul_coe (n : ℕ) (r : ℝ) :
    EReal.exp (-((n : EReal) * (r : EReal))) = ENNReal.ofReal (Real.exp (-(n * r))) := by
  rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe]

/-- `(n + 1)^{-k} e^{-nH(ν | μ)} ≤ P(L_n = ν) ≤ e^{-nH(ν | μ)}` for a type `ν`. -/
theorem ldev_type_bounds {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → A} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {μ : A → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hlaw : ∀ i a, P {ω | X i ω = a} = ENNReal.ofReal (μ a)) {ν : A → ℝ} (hν : LdevIsType n ν) :
    ENNReal.ofReal (((n : ℝ) + 1) ^ Fintype.card A)⁻¹ *
        EReal.exp (-((n : EReal) * ldevEntropy ν μ)) ≤ P {ω | ldevEmpirical X ω = ν} ∧
      P {ω | ldevEmpirical X ω = ν} ≤ EReal.exp (-((n : EReal) * ldevEntropy ν μ)) := by
  obtain ⟨m, hm, hsum⟩ := hν.exists_nat
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ldev_prob_type hn hX hind hμ hlaw hm]
  by_cases h : ∀ a, μ a = 0 → ν a = 0
  · obtain ⟨hb1, hb2⟩ := ldev_class_bounds (n := n) hsum
    set N := (Finset.univ.filter fun x : Fin n → A => ldevCount x = m).card
    have h1 := ldev_exp_entropy hn hμ hm hsum h
    rw [ldevEntropy_of_ac h, ldev_exp_neg_mul_coe]
    set e := Real.exp (-(n * ∑ a, ν a * Real.log (ν a / μ a)))
    have he : 0 < e := Real.exp_pos _
    set D : ℝ := ∏ a, (m a : ℝ) ^ m a with hD
    have hb1' : (N : ℝ) * D ≤ (n : ℝ) ^ n := by
      rw [hD]
      exact_mod_cast hb1
    have hb2' : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ Fintype.card A * (N * D) := by
      rw [hD]
      exact_mod_cast hb2
    have hnn : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn0 _
    have h2 : (N : ℝ) * ∏ a, μ a ^ m a = e * (N * D) / (n : ℝ) ^ n := by
      rw [eq_div_iff hnn.ne', mul_assoc, h1]
      ring
    have hk : (0 : ℝ) < ((n : ℝ) + 1) ^ Fintype.card A := by positivity
    rw [h2]
    constructor
    · rw [← ENNReal.ofReal_mul (inv_pos.2 hk).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hnn, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hk]
      calc e * (n : ℝ) ^ n ≤ e * (((n : ℝ) + 1) ^ Fintype.card A * (N * D)) :=
            mul_le_mul_of_nonneg_left hb2' he.le
        _ = _ := by ring
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hnn]
      exact mul_le_mul_of_nonneg_left hb1' he.le
  · rw [ldevEntropy_of_not h, ldev_exp_neg_mul_top hn, mul_zero]
    refine ⟨zero_le, ?_⟩
    push Not at h
    obtain ⟨a, ha, ha'⟩ := h
    have h1 : m a ≠ 0 := fun h2 => by
      have h3 := hm a
      rw [h2, Nat.cast_zero] at h3
      exact ha' ((mul_eq_zero.1 h3).resolve_left hn0.ne')
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, zero_pow h1]), mul_zero,
      ENNReal.ofReal_zero]

/-- The entropy `h(ν) = -∑_a ν_a log ν_a`. -/
noncomputable def ldevShannon (ν : A → ℝ) : ℝ :=
  -∑ a, ν a * Real.log (ν a)

/-- **Proposition (counting types).** 1. There are `(n + k - 1 choose k - 1)` types of length `n` on
`k` letters, and this is at most `(n + 1)^k`. 2. Let `ν` be a type of length `n`, and let
`x ∈ T_n(ν)`. Then `P((X_1, …, X_n) = x) = e^{-n(h(ν) + H(ν | μ))}`, where
`h(ν) = -∑_a ν_a log ν_a`. 3. For each type `ν` of length `n`,
`(n + 1)^{-k} e^{-nH(ν | μ)} ≤ P(L_n = ν) ≤ e^{-nH(ν | μ)}`. Here `X_1, …, X_n` are i.i.d. with the
law `μ` on the alphabet with `k` letters, and `n ≥ 1`. -/
@[book "prop:ldev-types-count"]
theorem ldev_types_count [Nonempty A] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → A}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {μ : A → ℝ} (hμ : μ ∈ ldevSimplex A)
    (hlaw : ∀ i a, P {ω | X i ω = a} = ENNReal.ofReal (μ a)) :
    ({ν : A → ℝ | LdevIsType n ν}.ncard = (n + Fintype.card A - 1).choose (Fintype.card A - 1) ∧
      (n + Fintype.card A - 1).choose (Fintype.card A - 1) ≤ (n + 1) ^ Fintype.card A) ∧
    (∀ ν : A → ℝ, LdevIsType n ν → ∀ x ∈ ldevTypeClass n ν, P {ω | ∀ i, X i ω = x i} =
      EReal.exp (-((n : EReal) * ((ldevShannon ν : EReal) + ldevEntropy ν μ)))) ∧
    ∀ ν : A → ℝ, LdevIsType n ν →
      ENNReal.ofReal (((n : ℝ) + 1) ^ Fintype.card A)⁻¹ *
          EReal.exp (-((n : EReal) * ldevEntropy ν μ)) ≤ P {ω | ldevEmpirical X ω = ν} ∧
        P {ω | ldevEmpirical X ω = ν} ≤ EReal.exp (-((n : EReal) * ldevEntropy ν μ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨?_, ?_⟩, fun ν hν x hx => ?_, fun ν hν => ldev_type_bounds hn hX hind hμ.1 hlaw hν⟩
  · have h1 : {ν : A → ℝ | LdevIsType n ν} = (fun (m : A → ℕ) (a : A) => (m a : ℝ) / n) ''
        (Finset.piAntidiag (Finset.univ : Finset A) n : Set (A → ℕ)) := by
      ext ν
      constructor
      · intro hν
        obtain ⟨m, hm, hsum⟩ := LdevIsType.exists_nat hν
        refine ⟨m, Finset.mem_coe.2 (Finset.mem_piAntidiag.2
          ⟨hsum, fun i _ => Finset.mem_univ i⟩), funext fun a => ?_⟩
        change (m a : ℝ) / n = ν a
        rw [← hm a, mul_div_cancel_left₀ _ hn0.ne']
      · rintro ⟨m, hm, rfl⟩
        exact ldev_isType_of_nat hn (Finset.mem_piAntidiag.1 (Finset.mem_coe.1 hm)).1
    have h2 : Function.Injective fun (m : A → ℕ) (a : A) => (m a : ℝ) / n := fun m l h => by
      funext a
      have h3 : (m a : ℝ) / n = l a / n := congrFun h a
      rw [div_left_inj₀ hn0.ne'] at h3
      exact_mod_cast h3
    rw [h1, Set.ncard_image_of_injective _ h2, Set.ncard_coe_finset, ldev_card_piAntidiag]
  · rw [← ldev_card_piAntidiag]
    exact ldev_card_piAntidiag_le n
  · obtain ⟨m, hm, hsum⟩ := hν.exists_nat
    have h1 : ldevCount x = m := funext ((ldevType_eq_iff hn hm x).1 hx)
    rw [ldev_prob_seq hind hμ.1 hlaw, ldev_prod_count x μ, h1]
    by_cases h : ∀ a, μ a = 0 → ν a = 0
    · rw [ldevEntropy_of_ac h, ← EReal.coe_add, ldev_exp_neg_mul_coe]
      congr 1
      rw [ldevShannon, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun a _ => ?_
      rcases Nat.eq_zero_or_pos (m a) with h0 | h0
      · have h2 : ν a = 0 := by
          have h3 := hm a
          rw [h0, Nat.cast_zero] at h3
          exact (mul_eq_zero.1 h3).resolve_left hn0.ne'
        simp [h0, h2]
      · have hm0 : (0 : ℝ) < m a := by exact_mod_cast h0
        have hν0 : 0 < ν a := by
          rw [← hm a] at hm0
          exact pos_of_mul_pos_right hm0 hn0.le
        have hμ0 : 0 < μ a := lt_of_le_of_ne (hμ.1 a) fun h2 => hν0.ne' (h a h2.symm)
        have h2 : -((n : ℝ) * (-(ν a * Real.log (ν a)) + ν a * Real.log (ν a / μ a))) =
            m a * Real.log (μ a) := by
          rw [Real.log_div hν0.ne' hμ0.ne', ← hm a]
          ring
        rw [h2, Real.exp_nat_mul, Real.exp_log hμ0]
    · rw [ldevEntropy_of_not h, EReal.coe_add_top, ldev_exp_neg_mul_top hn]
      push Not at h
      obtain ⟨a, ha, ha'⟩ := h
      have h2 : m a ≠ 0 := fun h2 => by
        have h3 := hm a
        rw [h2, Nat.cast_zero] at h3
        exact ha' ((mul_eq_zero.1 h3).resolve_left hn0.ne')
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, zero_pow h2]), ENNReal.ofReal_zero]

end Types

section Sanov

variable [DecidableEq A] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace A]
  [MeasurableSingletonClass A] {X : ℕ → Ω → A} {μ : A → ℝ}

omit [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The relative entropy is a continuous function of `ν` when all masses of `μ` are positive. -/
theorem ldevEntropy_continuous (hpos : ∀ a, 0 < μ a) :
    Continuous fun ν : A → ℝ => ∑ a, ν a * Real.log (ν a / μ a) := by
  have h1 : (fun ν : A → ℝ => ∑ a, ν a * Real.log (ν a / μ a)) =
      fun ν => ∑ a, (ν a * Real.log (ν a) - ν a * Real.log (μ a)) := by
    funext ν
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : ν a = 0
    · rw [h]
      ring
    · rw [Real.log_div h (hpos a).ne']
      ring
  rw [h1]
  exact continuous_finsetSum _ fun a _ =>
    (Real.continuous_mul_log.comp (continuous_apply a)).sub
      ((continuous_apply a).mul continuous_const)

omit [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem ldevEntropy_eq_coe (hpos : ∀ a, 0 < μ a) (ν : A → ℝ) :
    ldevEntropy ν μ = ((∑ a, ν a * Real.log (ν a / μ a) : ℝ) : EReal) :=
  ldevEntropy_of_ac fun a h => absurd h (hpos a).ne'

theorem ldev_sanov_upper (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hμ : μ ∈ ldevSimplex A) (hlaw : ∀ i a, P {ω | X i ω = a} = ENNReal.ofReal (μ a)) {n : ℕ}
    (hn : 1 ≤ n) (Γ : Set (ldevSimplex A)) :
    P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ} ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ Fintype.card A) *
        EReal.exp (-((n : EReal) * ⨅ ν ∈ Γ, ldevEntropy (ν : A → ℝ) μ)) := by
  classical
  set I := ⨅ ν ∈ Γ, ldevEntropy (ν : A → ℝ) μ with hI
  have hind' : iIndepFun (fun i : Fin n => X i) P := hind.precomp Fin.val_injective
  set S := (Finset.piAntidiag (Finset.univ : Finset A) n).filter
    fun m => (fun a => (m a : ℝ) / n) ∈ Subtype.val '' Γ with hS
  have h1 : {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ} ⊆
      ⋃ m ∈ S, {ω | ldevEmpirical (fun i : Fin n => X i) ω = fun a => (m a : ℝ) / n} :=
    fun ω hω => by
      refine mem_iUnion₂.2 ⟨ldevCount fun i : Fin n => X i ω, Finset.mem_filter.2
        ⟨Finset.mem_piAntidiag.2 ⟨ldev_sum_count _, fun i _ => Finset.mem_univ i⟩, hω⟩, rfl⟩
  have h2 : ∀ m ∈ S, P {ω | ldevEmpirical (fun i : Fin n => X i) ω = fun a => (m a : ℝ) / n} ≤
      EReal.exp (-((n : EReal) * I)) := fun m hm => by
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    have h3 := (ldev_type_bounds hn (fun i : Fin n => hX i) hind' hμ.1 (fun i => hlaw i)
      (ldev_isType_of_nat hn (Finset.mem_piAntidiag.1 hm1).1)).2
    refine h3.trans (ldev_exp_neg_anti n ?_)
    obtain ⟨ν, hν, hν'⟩ := hm2
    rw [← hν']
    exact iInf₂_le ν hν
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_))
  rw [nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := (Finset.card_filter_le (Finset.piAntidiag (Finset.univ : Finset A) n)
    fun m => (fun a => (m a : ℝ) / n) ∈ Subtype.val '' Γ).trans (ldev_card_piAntidiag_le n)
  exact_mod_cast h4

omit [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Each law on `A` is a limit of types of length `n`. -/
theorem ldev_exists_types {ν : A → ℝ} (hν : ν ∈ ldevSimplex A) :
    ∃ t : ℕ → A → ℝ, (∀ n, 1 ≤ n → LdevIsType n (t n)) ∧ Tendsto t atTop (𝓝 ν) := by
  classical
  have hne : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := hν.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨b⟩ := hne
  set S := Finset.univ.erase b with hS
  set t : ℕ → A → ℝ := fun n a =>
    if a = b then 1 - ∑ c ∈ S, (⌊ν c * n⌋₊ : ℝ) / n else (⌊ν a * n⌋₊ : ℝ) / n with ht
  have hsumν : ν b + ∑ c ∈ S, ν c = 1 := by
    rw [hS, Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    exact hν.2
  have hfl : ∀ n : ℕ, 1 ≤ n → ∀ c, (⌊ν c * n⌋₊ : ℝ) / n ≤ ν c := fun n hn c => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn0]
    exact Nat.floor_le (mul_nonneg (hν.1 c) hn0.le)
  refine ⟨t, fun n hn => ⟨⟨fun a => ?_, ?_⟩, fun a => ?_⟩, tendsto_pi_nhds.2 fun a => ?_⟩
  · by_cases h : a = b
    · simp only [ht, ite_eq_left h]
      have h1 := Finset.sum_le_sum fun c (_ : c ∈ S) => hfl n hn c
      have h2 := hν.1 b
      linarith
    · simp only [ht, ite_eq_right h]
      positivity
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← hS]
    have h1 : ∑ c ∈ S, t n c = ∑ c ∈ S, (⌊ν c * n⌋₊ : ℝ) / n :=
      Finset.sum_congr rfl fun c hc => ite_eq_right (Finset.ne_of_mem_erase hc)
    have h2 : t n b = 1 - ∑ c ∈ S, (⌊ν c * n⌋₊ : ℝ) / n := ite_eq_left rfl
    rw [h1, h2]
    ring
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    by_cases h : a = b
    · refine ⟨n - ∑ c ∈ S, (⌊ν c * n⌋₊ : ℤ), ?_⟩
      simp only [ht, ite_eq_left h]
      rw [← Finset.sum_div, mul_sub, mul_one, mul_div_cancel₀ _ hn0]
      push_cast
      rfl
    · refine ⟨⌊ν a * n⌋₊, ?_⟩
      simp only [ht, ite_eq_right h]
      rw [mul_div_cancel₀ _ hn0, Int.cast_natCast]
  · have hlim : ∀ c, Tendsto (fun n : ℕ => (⌊ν c * n⌋₊ : ℝ) / n) atTop (𝓝 (ν c)) := fun c =>
      (tendsto_nat_floor_mul_div_atTop (hν.1 c)).comp tendsto_natCast_atTop_atTop
    by_cases h : a = b
    · simp only [ht, ite_eq_left h]
      have h1 : ν a = 1 - ∑ c ∈ S, ν c := by
        rw [h]
        linarith
      rw [h1]
      exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun c _ => hlim c)
    · simp only [ht, ite_eq_right h]
      exact hlim a

theorem ldev_log_succ_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
  have h4 := (h1.comp h2).mul h3
  rw [zero_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  simp only [Function.comp_apply]
  field_simp

theorem ldev_sanov_lower (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hμ : μ ∈ ldevSimplex A) (hpos : ∀ a, 0 < μ a)
    (hlaw : ∀ i a, P {ω | X i ω = a} = ENNReal.ofReal (μ a)) (Γ : Set (ldevSimplex A)) :
    -⨅ ν ∈ interior Γ, ldevEntropy (ν : A → ℝ) μ ≤ liminf (fun n : ℕ => ENNReal.log
      (P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ}) / (n : EReal))
        atTop := by
  refine EReal.neg_le_of_neg_le (le_iInf₂ fun ν hν => EReal.neg_le_of_neg_le ?_)
  obtain ⟨t, ht1, ht2⟩ := ldev_exists_types ν.2
  set H : (A → ℝ) → ℝ := fun ν => ∑ a, ν a * Real.log (ν a / μ a) with hH
  have hHc : Continuous H := ldevEntropy_continuous hpos
  rw [ldevEntropy_eq_coe hpos, ← EReal.coe_neg]
  have hb : Tendsto (fun n : ℕ => -(Fintype.card A * (Real.log ((n : ℝ) + 1) / n)) - H (t n))
      atTop (𝓝 (-H ν)) := by
    simpa using (ldev_log_succ_div.const_mul (Fintype.card A : ℝ)).neg.sub
      ((hHc.tendsto _).comp ht2)
  refine ldev_le_liminf hb ?_
  obtain ⟨V, hV, hVΓ⟩ := mem_nhds_induced _ _ _ |>.1 (mem_interior_iff_mem_nhds.1 hν)
  filter_upwards [ht2.eventually_mem hV, eventually_ge_atTop 1] with n hnV hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h1 := (ldev_type_bounds hn (fun i : Fin n => hX i) (hind.precomp Fin.val_injective) hμ.1
    (fun i => hlaw i) (ht1 n hn)).1
  have h2 : {ω | ldevEmpirical (fun i : Fin n => X i) ω = t n} ⊆
      {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ} := fun ω hω => by
    have h3 : ldevEmpirical (fun i : Fin n => X i) ω = t n := hω
    change ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ
    rw [h3]
    exact ⟨⟨t n, (ht1 n hn).1⟩, hVΓ hnV, rfl⟩
  refine le_trans (le_of_eq ?_) (h1.trans (measure_mono h2))
  rw [ldevEntropy_eq_coe hpos, ldev_exp_neg_mul_coe, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : (n : ℝ) * (-(Fintype.card A * (Real.log ((n : ℝ) + 1) / n)) - H (t n)) =
      -(Fintype.card A * Real.log ((n : ℝ) + 1)) + -(n * H (t n)) := by
    field_simp
    ring
  rw [h4, Real.exp_add, Real.exp_neg (_ * _), Real.exp_nat_mul, Real.exp_log hn1]

/-- The law of `L_n` on the simplex. -/
noncomputable def ldevEmpiricalLaw (X : ℕ → Ω → A) (P : Measure Ω) (n : ℕ) :
    Measure (ldevSimplex A) :=
  (P.map (ldevEmpirical fun i : Fin n => X i)).comap Subtype.val

theorem ldevEmpiricalLaw_apply (hX : ∀ i, Measurable (X i)) (n : ℕ) {Γ : Set (ldevSimplex A)}
    (hΓ : MeasurableSet Γ) : ldevEmpiricalLaw X P n Γ =
      P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ} := by
  have hm : MeasurableSet (ldevSimplex A) := ldevSimplex_measurableSet A
  have h1 : Measurable (ldevType : (Fin n → A) → A → ℝ) := Measurable.of_discrete
  have h2 : Measurable (ldevEmpirical fun i : Fin n => X i) :=
    h1.comp (measurable_pi_iff.2 fun i => hX i)
  rw [ldevEmpiricalLaw, comap_subtype_coe_apply hm, Measure.map_apply h2 (hm.subtype_image hΓ)]
  rfl

/-- **Theorem (Sanov's theorem on a finite alphabet).** Let `μ` be a law on `A` with `μ_a > 0` for
each `a`, and let `L_n` be the empirical law of `n` i.i.d. letters with the law `μ`. For each set
`Γ ⊆ Δ`, with the interior `Γ°` relative to `Δ`, `-inf_{ν ∈ Γ°} H(ν | μ) ≤
liminf (1/n) log P(L_n ∈ Γ) ≤ limsup (1/n) log P(L_n ∈ Γ) ≤ -inf_{ν ∈ Γ} H(ν | μ)`. In particular,
the laws of `L_n` satisfy the large deviation principle on `Δ` with the rate function `H(· | μ)`. In
Lean: `Δ` is the standard simplex with the topology of a subspace, and the letters are
`X 0, X 1, …`. -/
@[book "thm:ldev-sanov"]
theorem ldev_sanov (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hμ : μ ∈ ldevSimplex A)
    (hpos : ∀ a, 0 < μ a) (hlaw : ∀ i a, P {ω | X i ω = a} = ENNReal.ofReal (μ a)) :
    (∀ Γ : Set (ldevSimplex A),
      -⨅ ν ∈ interior Γ, ldevEntropy (ν : A → ℝ) μ ≤ liminf (fun n : ℕ => ENNReal.log
        (P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ}) / (n : EReal)) atTop ∧
      liminf (fun n : ℕ => ENNReal.log
        (P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ}) / (n : EReal)) atTop ≤
        limsup (fun n : ℕ => ENNReal.log
        (P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ}) / (n : EReal)) atTop ∧
      limsup (fun n : ℕ => ENNReal.log
        (P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ}) / (n : EReal)) atTop ≤
        -⨅ ν ∈ Γ, ldevEntropy (ν : A → ℝ) μ) ∧
    ldevPrinciple (ldevEmpiricalLaw X P) fun ν => ldevEntropy (ν : A → ℝ) μ := by
  have hup : ∀ Γ : Set (ldevSimplex A), limsup (fun n : ℕ => ENNReal.log
      (P {ω | ldevEmpirical (fun i : Fin n => X i) ω ∈ Subtype.val '' Γ}) / (n : EReal)) atTop ≤
      -⨅ ν ∈ Γ, ldevEntropy (ν : A → ℝ) μ := fun Γ => by
    refine ldev_limsup_le (C := fun n => ((n : ℝ) + 1) ^ Fintype.card A)
      (fun n => by positivity) ?_ ?_
    · have h1 := ldev_log_succ_div.const_mul (Fintype.card A : ℝ)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [Real.log_pow, mul_div_assoc]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact ldev_sanov_upper hX hind hμ hlaw hn Γ
  refine ⟨fun Γ => ⟨ldev_sanov_lower hX hind hμ hpos hlaw Γ,
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault), hup Γ⟩,
    ⟨?_, fun ν => ldevEntropy_nonneg ν.2 hμ, fun F hF => ?_, fun G hG => ?_⟩⟩
  · simp_rw [ldevEntropy_eq_coe hpos]
    exact (continuous_coe_real_ereal.comp
      ((ldevEntropy_continuous hpos).comp continuous_subtype_val)).lowerSemicontinuous
  · simp_rw [ldevEmpiricalLaw_apply hX _ hF.measurableSet]
    exact hup F
  · simp_rw [ldevEmpiricalLaw_apply hX _ hG.measurableSet]
    have h1 := ldev_sanov_lower hX hind hμ hpos hlaw G
    rwa [hG.interior_eq] at h1

end Sanov

section Contraction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace A]
  [MeasurableSingletonClass A] {X : Ω → A} {μ : A → ℝ}

theorem ldev_fin_cgf [IsProbabilityMeasure P] (hX : Measurable X) (hμ : ∀ a, 0 ≤ μ a)
    (hlaw : ∀ a, P {ω | X ω = a} = ENNReal.ofReal (μ a)) (f : A → ℝ) :
    (∀ θ, θ ∈ integrableExpSet (fun ω => f (X ω)) P) ∧
      cgf (fun ω => f (X ω)) P = ldevFinCumulant μ f := by
  have hp : IsProbabilityMeasure (P.map X) := inferInstance
  have hi : ∀ g : A → ℝ, Integrable g (P.map X) := fun g => Integrable.of_finite
  constructor
  · intro θ
    exact (integrable_map_measure (hi fun a => Real.exp (θ * f a)).aestronglyMeasurable
      hX.aemeasurable).1 (hi _)
  · funext θ
    have h1 : ∫ ω, Real.exp (θ * f (X ω)) ∂P = ∫ a, Real.exp (θ * f a) ∂(P.map X) :=
      (integral_map hX.aemeasurable (hi fun a => Real.exp (θ * f a)).aestronglyMeasurable).symm
    rw [cgf, mgf, h1, integral_fintype (hi _), ldevFinCumulant]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton a), smul_eq_mul]
    change (P {ω | X ω = a}).toReal * _ = _
    rw [hlaw a, ENNReal.toReal_ofReal (hμ a)]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem ldev_fin_deriv (hμ : μ ∈ ldevSimplex A) (f : A → ℝ) (θ : ℝ) :
    deriv (ldevFinCumulant μ f) θ = ∑ a, ldevFinTilt μ f θ a * f a := by
  have h1 : HasDerivAt (fun θ => ∑ a, μ a * Real.exp (θ * f a))
      (∑ a, μ a * (Real.exp (θ * f a) * f a)) θ := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.const_mul _ ?_
    have h2 : HasDerivAt (fun θ : ℝ => θ * f a) (f a) θ :=
      ((hasDerivAt_id θ).mul_const (f a)).congr_deriv (one_mul _)
    exact h2.exp
  have h3 := (h1.log (ldev_fin_sum_pos hμ f θ).ne').deriv
  change deriv (fun θ => Real.log (∑ a, μ a * Real.exp (θ * f a))) θ = _
  rw [h3, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ldevFinTilt_eq hμ]
  ring

/-- A real number cancels in a sum in `[-∞, ∞]`. -/
theorem ldev_coe_add_cancel {c : ℝ} {y : EReal} (h : (c : EReal) + y = c + 0) : y = 0 := by
  have h1 : ((-c : ℝ) : EReal) + ((c : EReal) + y) = ((-c : ℝ) : EReal) + ((c : EReal) + 0) := by
    rw [h]
  rwa [← add_assoc, ← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add,
    zero_add] at h1

/-- **Theorem (the contraction principle on a finite alphabet).** Let `A ⊆ ℝ` be finite, let `μ` be
a law on `A` with `μ_a > 0` for each `a`, and let `I` be its rate function. For each `x` strictly
between `min A` and `max A`, `I(x) = min {H(ν | μ) : ν ∈ Δ, ∑_a a ν_a = x}`, and the minimum is
attained only at the tilted law `μ_θ` with `Λ'(θ) = x`. In Lean: `I` is the rate function of a
random variable `X` with the law `μ`, and the hypotheses on `x` say that `A` has a number below `x`
and a number above `x`. -/
@[book "thm:ldev-contraction"]
theorem ldev_contraction [IsProbabilityMeasure P] {A : Finset ℝ} {μ : A → ℝ}
    (hμ : μ ∈ ldevSimplex A) (hpos : ∀ a, 0 < μ a) {X : Ω → A} (hX : Measurable X)
    (hlaw : ∀ a, P {ω | X ω = a} = ENNReal.ofReal (μ a)) {x : ℝ} (h1 : ∃ a ∈ A, a < x)
    (h2 : ∃ a ∈ A, x < a) :
    IsLeast {h : EReal | ∃ ν ∈ ldevSimplex A, ∑ a : A, (a : ℝ) * ν a = x ∧ h = ldevEntropy ν μ}
      (ldevRate (fun ω => (X ω : ℝ)) P x) ∧
    (∃ θ, deriv (fun t => (ldevCumulant (fun ω => (X ω : ℝ)) P t).toReal) θ = x) ∧
    ∀ θ, deriv (fun t => (ldevCumulant (fun ω => (X ω : ℝ)) P t).toReal) θ = x →
      ∀ ν ∈ ldevSimplex A, ∑ a : A, (a : ℝ) * ν a = x →
        (ldevEntropy ν μ = ldevRate (fun ω => (X ω : ℝ)) P x ↔
          ν = fun a => μ a * Real.exp (θ * a -
            (ldevCumulant (fun ω => (X ω : ℝ)) P θ).toReal)) := by
  set f : A → ℝ := fun a => (a : ℝ) with hf
  obtain ⟨hD, hc⟩ := ldev_fin_cgf hX hμ.1 hlaw f
  have huniv : integrableExpSet (fun ω => f (X ω)) P = univ := eq_univ_of_forall hD
  have hreal : (fun t => (ldevCumulant (fun ω => f (X ω)) P t).toReal) = ldevFinCumulant μ f := by
    rw [← hc]
    exact funext fun t => ldev_toReal_of_mem (hD t)
  have hrate : ∀ θ, deriv (ldevFinCumulant μ f) θ = x →
      ldevRate (fun ω => f (X ω)) P x = ((θ * x - ldevFinCumulant μ f θ : ℝ) : EReal) :=
    fun θ hθ => by
      rw [← hc] at hθ ⊢
      exact ldevRate_eq_of_deriv (by simp [huniv]) hθ
  have hgibbs : ∀ θ, ∀ ν ∈ ldevSimplex A, ∑ a : A, (a : ℝ) * ν a = x → ldevEntropy ν μ =
      ((θ * x - ldevFinCumulant μ f θ : ℝ) : EReal) + ldevEntropy ν (ldevFinTilt μ f θ) :=
    fun θ ν hν hx => by
      have h3 : ∑ a, ν a * f a = x := by
        rw [← hx]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [ldev_gibbs_identity hν μ f θ, h3]
  have hiff : ∀ θ, deriv (ldevFinCumulant μ f) θ = x → ∀ ν ∈ ldevSimplex A,
      ∑ a : A, (a : ℝ) * ν a = x →
        (ldevEntropy ν μ = ldevRate (fun ω => f (X ω)) P x ↔ ν = ldevFinTilt μ f θ) :=
    fun θ hθ ν hν hx => by
      rw [hrate θ hθ, hgibbs θ ν hν hx, ← ldevEntropy_eq_zero_iff hν (ldevFinTilt_mem hμ f θ)]
      constructor
      · intro h3
        have h4 : ((θ * x - ldevFinCumulant μ f θ : ℝ) : EReal) +
            ldevEntropy ν (ldevFinTilt μ f θ) =
            ((θ * x - ldevFinCumulant μ f θ : ℝ) : EReal) + 0 := by rw [h3, add_zero]
        exact ldev_coe_add_cancel h4
      · intro h3
        rw [h3, add_zero]
  have hmass : ∀ a, P {ω | X ω = a} ≠ 0 := fun a => by
    rw [hlaw a]
    exact (ENNReal.ofReal_pos.2 (hpos a)).ne'
  have hex : ∃ θ, deriv (ldevFinCumulant μ f) θ = x := by
    obtain ⟨a, haA, ha⟩ := h1
    obtain ⟨b, hbA, hb⟩ := h2
    rw [← hc]
    refine ldev_exists_tilt hD (fun h3 => hmass ⟨b, hbA⟩ (measure_mono_null (fun ω hω => ?_) h3))
      fun h3 => hmass ⟨a, haA⟩ (measure_mono_null (fun ω hω => ?_) h3)
    · have h4 : X ω = ⟨b, hbA⟩ := hω
      change x < f (X ω)
      rw [h4]
      exact hb
    · have h4 : X ω = ⟨a, haA⟩ := hω
      change f (X ω) < x
      rw [h4]
      exact ha
  rw [hreal]
  refine ⟨⟨?_, ?_⟩, hex, fun θ hθ ν hν hx => ?_⟩
  · obtain ⟨θ, hθ⟩ := hex
    have h3 : ∑ a : A, (a : ℝ) * ldevFinTilt μ f θ a = x := by
      rw [← hθ, ldev_fin_deriv hμ f θ]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    exact ⟨ldevFinTilt μ f θ, ldevFinTilt_mem hμ f θ, h3,
      ((hiff θ hθ _ (ldevFinTilt_mem hμ f θ) h3).2 rfl).symm⟩
  · rintro h ⟨ν, hν, hx, rfl⟩
    obtain ⟨θ, hθ⟩ := hex
    change ldevRate (fun ω => f (X ω)) P x ≤ _
    rw [hrate θ hθ, hgibbs θ ν hν hx]
    exact le_add_of_nonneg_right (ldevEntropy_nonneg hν (ldevFinTilt_mem hμ f θ))
  · have h3 : (ldevCumulant (fun ω => f (X ω)) P θ).toReal = ldevFinCumulant μ f θ :=
      congrFun hreal θ
    rw [h3]
    exact hiff θ hθ ν hν hx

end Contraction

end Math3.P3
