/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch02EulerMaclaurin
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# N23 Chapter 2: the remainder of the formula of Euler and Maclaurin

The form of the remainder with `B_{2 m + 2} - B̃_{2 m + 2}`, its bounds, the sign of the error for
functions with derivatives of one sign, and the constant of a sum.

The statements are first shown for a chain `F 0, F 1, …` of functions, where each is the
derivative of the one before, and then for the derivatives `iteratedDerivWithin` on an interval.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real Nat

/-! ## The size of the Bernoulli polynomials of even degree -/

/-- `|B_{2 k}(x)| ≤ |B_{2 k}|` on `[0, 1]`. -/
theorem abs_bernoulliFun_le {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * k) x| ≤ |(bernoulli (2 * k) : ℝ)| := by
  have h1 := hasSum_one_div_nat_pow_mul_cos hk hx
  have h0 := hasSum_one_div_nat_pow_mul_cos hk (left_mem_Icc.2 (zero_le_one' ℝ))
  simp only [mul_zero, Real.cos_zero, mul_one] at h0
  change HasSum _ ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! *
    bernoulliFun (2 * k) x) at h1
  change HasSum _ ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! *
    bernoulliFun (2 * k) 0) at h0
  rw [bernoulliFun_eval_zero] at h0
  have hb (n : ℕ) : |1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * π * n * x)| ≤
      1 / (n : ℝ) ^ (2 * k) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (2 * k))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have h3 : |(-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! * bernoulliFun (2 * k) x| ≤
      (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! * (bernoulli (2 * k) : ℝ) := by
    rw [← h1.tsum_eq, ← h0.tsum_eq, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded h0.summable.hasSum hb
  have h4 := h3.trans (le_abs_self _)
  have hp : 0 < |(-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)!| := by
    have := Real.pi_pos
    exact abs_pos.2 (by positivity)
  rw [abs_mul, abs_mul] at h4
  exact le_of_mul_le_mul_left h4 hp

/-- `2 |B_{2 k}| / (2 k)! ≤ 8 / (2 π) ^ (2 k)`. -/
theorem two_mul_abs_bernoulli_div_le {k : ℕ} (hk : k ≠ 0) :
    2 * |(bernoulli (2 * k) : ℝ)| / (2 * k)! ≤ 8 / (2 * π) ^ (2 * k) := by
  have h0 := hasSum_one_div_nat_pow_mul_cos hk (left_mem_Icc.2 (zero_le_one' ℝ))
  simp only [mul_zero, Real.cos_zero, mul_one] at h0
  change HasSum _ ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! *
    bernoulliFun (2 * k) 0) at h0
  rw [bernoulliFun_eval_zero] at h0
  have h1 : (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! * (bernoulli (2 * k) : ℝ) ≤
      π ^ 2 / 6 := by
    refine hasSum_le (fun n => ?_) h0 hasSum_zeta_two
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_pow (by lia), zero_pow (by lia)]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ this (by lia))
  have hpi := Real.pi_pos
  have h2 : (2 * π) ^ (2 * k) / 2 / (2 * k)! * |(bernoulli (2 * k) : ℝ)| ≤ 2 := by
    have h3 : (2 * π) ^ (2 * k) / 2 / (2 * k)! * |(bernoulli (2 * k) : ℝ)| =
        |(-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! * (bernoulli (2 * k) : ℝ)| := by
      rw [abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : 0 < (2 * π) ^ (2 * k)), abs_two, Nat.abs_cast]
    have h4 : 0 ≤ (-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! *
        (bernoulli (2 * k) : ℝ) := h0.nonneg fun n => by positivity
    rw [h3, abs_of_nonneg h4]
    refine h1.trans ?_
    have := Real.pi_lt_d2
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hf : (0 : ℝ) < (2 * k)! := by positivity
  have h5 : (2 * π) ^ (2 * k) / 2 / (2 * k)! * |(bernoulli (2 * k) : ℝ)| * (4 * (2 * k)!) =
      2 * |(bernoulli (2 * k) : ℝ)| * (2 * π) ^ (2 * k) := by
    field_simp
    ring
  rw [← h5]
  nlinarith

/-- `0 ≤ (-1) ^ m (B_{2 m + 2} - B̃_{2 m + 2}(x)) ≤ 2 |B_{2 m + 2}|`. -/
theorem bernoulli_sub_periodic_bounds (m : ℕ) (x : ℝ) :
    0 ≤ (-1 : ℝ) ^ m * (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x) ∧
      (-1 : ℝ) ^ m * (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x) ≤
        2 * ((-1 : ℝ) ^ m * bernoulli (2 * m + 2)) := by
  have hs := eums_sign (m := m + 1) (by lia)
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hs
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h1 := abs_bernoulliFun_le (k := m + 1) (by lia) hx
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h1
  have h5 : (-1 : ℝ) ^ m * (bernoulli (2 * m + 2) : ℝ) = |(bernoulli (2 * m + 2) : ℝ)| := by
    have h6 := hs.2.2.2.2
    rw [show (-1 : ℝ) ^ (m + 1 + 1) = (-1) ^ m by ring] at h6
    rw [← abs_of_pos h6, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  constructor
  · rcases (Int.fract_nonneg x).eq_or_lt with h | h
    · rw [periodicBernoulli, ← h, bernoulliFun_eval_zero, sub_self, mul_zero]
    · have h2 := hs.2.1 _ h (Int.fract_lt_one x)
      rw [periodicBernoulli]
      rw [pow_succ] at h2
      linarith
  · have h2 : -|bernoulliFun (2 * m + 2) (Int.fract x)| ≤
        (-1 : ℝ) ^ m * bernoulliFun (2 * m + 2) (Int.fract x) := by
      have h3 := neg_abs_le ((-1 : ℝ) ^ m * bernoulliFun (2 * m + 2) (Int.fract x))
      rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h3
    rw [periodicBernoulli, mul_sub]
    linarith

theorem measurable_periodicBernoulli (n : ℕ) : Measurable (periodicBernoulli n) :=
  (continuous_bernoulliFun n).measurable.comp measurable_fract

/-! ## The terms and the error -/

/-- The correction term `T_j = B_{2 j} / (2 j)! (F_{2 j - 1}(b) - F_{2 j - 1}(a))` for a chain
`F 0, F 1, …`. -/
noncomputable def emChainTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → ℝ → E) (a b : ℝ) (j : ℕ) : E :=
  ((bernoulli (2 * j) : ℝ) / (2 * j)!) • (F (2 * j - 1) b - F (2 * j - 1) a)

/-- The error `E_m = ∑_{k = a}^b F_0(k) - ∫_a^b F_0 - (F_0(a) + F_0(b)) / 2 - ∑_{j = 1}^m T_j` for a
chain `F 0, F 1, …`. -/
noncomputable def emChainError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → ℝ → E) (a b : ℤ) (m : ℕ) : E :=
  ∑ k ∈ Finset.Icc a b, F 0 k - (∫ x in (a : ℝ)..b, F 0 x) - (1 / 2 : ℝ) • (F 0 a + F 0 b) -
    ∑ j ∈ Finset.Icc 1 m, emChainTerm F a b j

/-- The correction term `T_j = B_{2 j} / (2 j)! (f^{(2 j - 1)}(b) - f^{(2 j - 1)}(a))` for a
function on `[a, b]`. -/
noncomputable def emTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℤ) (j : ℕ) : E :=
  ((bernoulli (2 * j) : ℝ) / (2 * j)!) • (iteratedDerivWithin (2 * j - 1) f (Icc (a : ℝ) b) b -
    iteratedDerivWithin (2 * j - 1) f (Icc (a : ℝ) b) a)

/-- The error `E_m = ∑_{k = a}^b f(k) - ∫_a^b f - (f(a) + f(b)) / 2 - ∑_{j = 1}^m T_j`. -/
noncomputable def emError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℤ) (m : ℕ) : E :=
  ∑ k ∈ Finset.Icc a b, f k - (∫ x in (a : ℝ)..b, f x) - (1 / 2 : ℝ) • (f a + f b) -
    ∑ j ∈ Finset.Icc 1 m, emTerm f a b j

theorem emError_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (a b : ℤ)
    (m : ℕ) : emError f a b m =
      emChainError (fun j => iteratedDerivWithin j f (Icc (a : ℝ) b)) a b m := by
  simp only [emError, emChainError, iteratedDerivWithin_zero]
  rfl

/-- The sum over the orders `1, …, 2 m + 2` has only the term of order `1` and the terms of even
order. -/
theorem sum_bernoulli_even (D : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m + 2), (-1) ^ j * (bernoulli j : ℂ) / j ! * D (j - 1) =
      1 / 2 * D 0 + ∑ j ∈ Finset.Icc 1 (m + 1),
        (bernoulli (2 * j) : ℂ) / (2 * j)! * D (2 * j - 1) := by
  induction m with
  | zero =>
    rw [show 2 * 0 + 2 = 1 + 1 by rfl, Finset.sum_Icc_succ_top (by lia), Finset.Icc_self,
      Finset.sum_singleton, Finset.sum_singleton, bernoulli_one]
    norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by ring, Finset.sum_Icc_succ_top (by lia),
      Finset.sum_Icc_succ_top (by lia), ih, Finset.sum_Icc_succ_top (b := m + 1) (by lia),
      bernoulli_eq_zero_of_odd (n := 2 * m + 2 + 1) ⟨m + 1, by ring⟩ (by lia),
      show 2 * (m + 1 + 1) = 2 * m + 2 + 1 + 1 by ring,
      Even.neg_one_pow (n := 2 * m + 2 + 1 + 1) ⟨m + 2, by ring⟩]
    push_cast
    ring

/-- `(B_{2 m + 2} - B̃_{2 m + 2}) g` is integrable for a continuous `g`. -/
theorem intervalIntegrable_bernoulli_sub_mul (m : ℕ) {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) : IntervalIntegrable (fun x =>
      ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) * g x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Integrable.bdd_mul (c := 2 * ((-1 : ℝ) ^ m * bernoulli (2 * m + 2)))
    (hg.integrableOn_compact isCompact_Icc) ?_ (Eventually.of_forall fun x => ?_)
  · exact (Complex.measurable_ofReal.comp
      (measurable_const.sub (measurable_periodicBernoulli _))).aestronglyMeasurable
  · have h := bernoulli_sub_periodic_bounds m x
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |(bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ)| =
          |(-1 : ℝ) ^ m * (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ _ := by
          rw [abs_of_nonneg h.1]
          exact h.2

/-- The last term is `T_{m + 1} = B_{2 m + 2} / (2 m + 2)! ∫ F_{2 m + 2}`. -/
theorem emChainTerm_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → ℝ → E) {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    (hc : ∀ j ≤ 2 * m + 2, ContinuousOn (F j) (Icc a b))
    (hd : ∀ j < 2 * m + 2, ∀ x ∈ Ioo a b, HasDerivAt (F j) (F (j + 1) x) x) :
    emChainTerm F a b (m + 1) =
      ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)!) • ∫ x in a..b, F (2 * m + 2) x := by
  rw [emChainTerm, show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 - 1 = 2 * m + 1 by lia,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc _ (by lia))
      (hd (2 * m + 1) (by lia))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hc _ le_rfl))]

/-- The remainder for a chain of functions:
`E_m = 1 / (2 m + 2)! ∫ (B_{2 m + 2} - B̃_{2 m + 2}) F_{2 m + 2}`. -/
theorem emChainError_eq (F : ℕ → ℝ → ℂ) {a b : ℤ} (hab : a ≤ b) (m : ℕ)
    (hc : ∀ j ≤ 2 * m + 2, ContinuousOn (F j) (Icc (a : ℝ) b))
    (hd : ∀ j < 2 * m + 2, ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt (F j) (F (j + 1) x) x) :
    emChainError F a b m = 1 / (2 * m + 2)! * ∫ x in (a : ℝ)..b,
      ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) * F (2 * m + 2) x := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h := euler_maclaurin_chain F hab (m := 2 * m + 2) (by lia) hc hd
  have hsum : ∑ k ∈ Finset.Icc a b, F 0 k = F 0 a + ∑ k ∈ Finset.Ioc a b, F 0 k := by
    rw [← Finset.insert_left_Ioc hab, Finset.sum_insert (by simp)]
  have hT := emChainTerm_succ F hab' m hc hd
  rw [emChainTerm] at hT
  have hi := intervalIntegrable_bernoulli_sub_mul m hab' (hc _ le_rfl)
  have hi0 : IntervalIntegrable (F (2 * m + 2)) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab']; exact hc _ le_rfl)
  have hsub : (∫ x in (a : ℝ)..b, (periodicBernoulli (2 * m + 2) x : ℂ) * F (2 * m + 2) x) =
      (bernoulli (2 * m + 2) : ℂ) * (∫ x in (a : ℝ)..b, F (2 * m + 2) x) -
      ∫ x in (a : ℝ)..b, ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) *
        F (2 * m + 2) x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi0.const_mul (bernoulli (2 * m + 2) : ℂ)) hi]
    refine intervalIntegral.integral_congr fun x _ => ?_
    push_cast
    ring
  rw [emChainError, hsum, h, hsub,
    sum_bernoulli_even (fun j => F j b - F j a), Finset.sum_Icc_succ_top (by lia)]
  simp only [emChainTerm, Complex.real_smul] at hT ⊢
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hT ⊢
  have e : ∑ j ∈ Finset.Icc 1 m, (((bernoulli (2 * j) : ℝ) / (2 * j)! : ℝ) : ℂ) *
      (F (2 * j - 1) b - F (2 * j - 1) a) = ∑ j ∈ Finset.Icc 1 m,
      (bernoulli (2 * j) : ℂ) / (2 * j)! * (F (2 * j - 1) b - F (2 * j - 1) a) :=
    Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [e]
  push_cast at hT ⊢
  rw [show (-1 : ℂ) ^ (2 * m + 2 + 1) = -1 from Odd.neg_one_pow ⟨m + 1, by ring⟩]
  linear_combination hT

/-- The bounds of the remainder for a chain of functions. -/
theorem norm_emChainError_le (F : ℕ → ℝ → ℂ) {a b : ℤ} (hab : a ≤ b) (m : ℕ)
    (hc : ∀ j ≤ 2 * m + 2, ContinuousOn (F j) (Icc (a : ℝ) b))
    (hd : ∀ j < 2 * m + 2, ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt (F j) (F (j + 1) x) x) :
    ‖emChainError F a b m‖ ≤
      2 * |(bernoulli (2 * m + 2) : ℝ)| / (2 * m + 2)! * ∫ x in (a : ℝ)..b, ‖F (2 * m + 2) x‖ := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [emChainError_eq F hab m hc hd, norm_mul, norm_div, norm_one, Complex.norm_natCast,
    show 2 * |(bernoulli (2 * m + 2) : ℝ)| / (2 * m + 2)! * (∫ x in (a : ℝ)..b,
      ‖F (2 * m + 2) x‖) = 1 / (2 * m + 2)! * ∫ x in (a : ℝ)..b,
      2 * |(bernoulli (2 * m + 2) : ℝ)| * ‖F (2 * m + 2) x‖ by
      rw [intervalIntegral.integral_const_mul]; ring]
  gcongr
  refine intervalIntegral.norm_integral_le_of_norm_le hab' (Eventually.of_forall fun x _ => ?_)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab']; exact (hc _ le_rfl).norm.const_mul _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  have h := bernoulli_sub_periodic_bounds m x
  calc |(bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ)| =
        |(-1 : ℝ) ^ m * (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ 2 * ((-1 : ℝ) ^ m * bernoulli (2 * m + 2)) := by
        rw [abs_of_nonneg h.1]
        exact h.2
    _ ≤ _ := by
        have h2 := le_abs_self ((-1 : ℝ) ^ m * (bernoulli (2 * m + 2) : ℝ))
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h2
        linarith

/-- The derivatives of a function on `[a, b]` are a chain. -/
theorem chain_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {N : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ N f (Icc a b)) :
    (∀ j ≤ N, ContinuousOn (iteratedDerivWithin j f (Icc a b)) (Icc a b)) ∧
    ∀ j < N, ∀ x ∈ Ioo a b, HasDerivAt (iteratedDerivWithin j f (Icc a b))
      (iteratedDerivWithin (j + 1) f (Icc a b) x) x := by
  have hu := uniqueDiffOn_Icc hab
  refine ⟨fun j hj => hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hu,
    fun j hj x hx => ?_⟩
  have h2 := (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hu x
    (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ] at h2
  exact h2.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- *The remainder.* Let `a < b` be integers, let `m ≥ 0`, and let `f : [a, b] → ℂ` have `2 m + 2`
continuous derivatives. With the error `E_m` of `emError`,
`E_m = 1 / (2 m + 2)! ∫_a^b (B_{2 m + 2} - B̃_{2 m + 2}(x)) f^{(2 m + 2)}(x) dx` and
`|E_m| ≤ 2 |B_{2 m + 2}| / (2 m + 2)! ∫_a^b |f^{(2 m + 2)}|`, and this is at most
`8 / (2 π) ^ (2 m + 2) ∫_a^b |f^{(2 m + 2)}|`. -/
@[book "cor:eums-remainder"]
theorem eums_remainder {a b : ℤ} (hab : a < b) (m : ℕ) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ (2 * m + 2 : ℕ) f (Icc (a : ℝ) b)) :
    emError f a b m = 1 / (2 * m + 2)! * (∫ x in (a : ℝ)..b,
      ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) *
        iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x) ∧
    ‖emError f a b m‖ ≤ 2 * |(bernoulli (2 * m + 2) : ℝ)| / (2 * m + 2)! *
      ∫ x in (a : ℝ)..b, ‖iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x‖ ∧
    2 * |(bernoulli (2 * m + 2) : ℝ)| / (2 * m + 2)! *
      (∫ x in (a : ℝ)..b, ‖iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x‖) ≤
        8 / (2 * π) ^ (2 * m + 2) *
          ∫ x in (a : ℝ)..b, ‖iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x‖ := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨hc, hd⟩ := chain_iteratedDerivWithin hab' hf
  rw [emError_eq]
  refine ⟨emChainError_eq _ hab.le m hc hd, norm_emChainError_le _ hab.le m hc hd, ?_⟩
  exact mul_le_mul_of_nonneg_right (two_mul_abs_bernoulli_div_le (k := m + 1) (by lia))
    (intervalIntegral.integral_nonneg hab'.le fun x _ => norm_nonneg _)

/-! ## The sign of the error -/

/-- A real chain as a complex chain. -/
theorem emChainError_ofReal (F : ℕ → ℝ → ℝ) (a b : ℤ) (m : ℕ) :
    emChainError (fun j x => (F j x : ℂ)) a b m = (emChainError F a b m : ℝ) := by
  simp only [emChainError, emChainTerm, Complex.real_smul, smul_eq_mul,
    intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- The remainder for a real chain. -/
theorem emChainError_real (F : ℕ → ℝ → ℝ) {a b : ℤ} (hab : a ≤ b) (m : ℕ)
    (hc : ∀ j ≤ 2 * m + 2, ContinuousOn (F j) (Icc (a : ℝ) b))
    (hd : ∀ j < 2 * m + 2, ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt (F j) (F (j + 1) x) x) :
    IntervalIntegrable (fun x => (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x) *
      F (2 * m + 2) x) volume a b ∧
    emChainError F a b m = 1 / (2 * m + 2)! * ∫ x in (a : ℝ)..b,
      (bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x) * F (2 * m + 2) x := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hc' (j : ℕ) (hj : j ≤ 2 * m + 2) :
      ContinuousOn (fun x => (F j x : ℂ)) (Icc (a : ℝ) b) :=
    Complex.continuous_ofReal.comp_continuousOn (hc j hj)
  constructor
  · have h := intervalIntegrable_bernoulli_sub_mul m hab' (hc' _ le_rfl)
    rw [intervalIntegrable_iff] at h ⊢
    refine h.re.congr (Eventually.of_forall fun x => ?_)
    simp only [← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  · have h := emChainError_eq (fun j x => (F j x : ℂ)) hab m hc'
      (fun j hj x hx => (hd j hj x hx).ofReal_comp)
    rw [emChainError_ofReal] at h
    simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at h
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    ring

/-- The sign of the error for a chain: `E_m T_{m + 1} ≥ 0` and `|E_m| ≤ 2 |T_{m + 1}|`. More
exactly, with `σ = ±1` the sign of `F_{2 m + 2}`, the numbers `(-1) ^ m σ E_m` and
`(-1) ^ m σ T_{m + 1}` are not negative. -/
theorem emChainError_sign (F : ℕ → ℝ → ℝ) {a b : ℤ} (hab : a ≤ b) (m : ℕ)
    (hc : ∀ j ≤ 2 * m + 2, ContinuousOn (F j) (Icc (a : ℝ) b))
    (hd : ∀ j < 2 * m + 2, ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt (F j) (F (j + 1) x) x) {σ : ℝ}
    (hF : ∀ x ∈ Icc (a : ℝ) b, 0 ≤ σ * F (2 * m + 2) x) :
    0 ≤ (-1) ^ m * σ * emChainError F a b m ∧ 0 ≤ (-1) ^ m * σ * emChainTerm F a b (m + 1) ∧
      (-1) ^ m * σ * emChainError F a b m ≤ 2 * ((-1) ^ m * σ * emChainTerm F a b (m + 1)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  obtain ⟨hi, he⟩ := emChainError_real F hab m hc hd
  have hT := emChainTerm_succ F hab' m hc hd
  have hi0 : IntervalIntegrable (F (2 * m + 2)) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab']; exact hc _ le_rfl)
  have hB : 0 < (-1 : ℝ) ^ m * bernoulli (2 * m + 2) := by
    have h6 := (eums_sign (m := m + 1) (by lia)).2.2.2.2
    rwa [show 2 * (m + 1) = 2 * m + 2 by ring, show (-1 : ℝ) ^ (m + 1 + 1) = (-1) ^ m by ring] at h6
  have e1 : (-1) ^ m * σ * emChainError F a b m = 1 / (2 * m + 2)! * ∫ x in (a : ℝ)..b,
      (-1 : ℝ) ^ m * σ * ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x) *
        F (2 * m + 2) x) := by
    rw [he, intervalIntegral.integral_const_mul]
    ring
  have e2 : (-1) ^ m * σ * emChainTerm F a b (m + 1) = 1 / (2 * m + 2)! * ∫ x in (a : ℝ)..b,
      ((-1 : ℝ) ^ m * bernoulli (2 * m + 2)) * σ * F (2 * m + 2) x := by
    rw [hT, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  rw [e1, e2]
  refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab' fun x hx => ?_),
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab' fun x hx => ?_), ?_⟩
  · have := mul_nonneg (bernoulli_sub_periodic_bounds m x).1 (hF x hx)
    linarith
  · have := mul_nonneg hB.le (hF x hx)
    linarith
  · rw [show 2 * (1 / ((2 * m + 2)! : ℝ) * ∫ x in (a : ℝ)..b,
        ((-1 : ℝ) ^ m * bernoulli (2 * m + 2)) * σ * F (2 * m + 2) x) =
        1 / ((2 * m + 2)! : ℝ) * ∫ x in (a : ℝ)..b,
          2 * ((-1 : ℝ) ^ m * bernoulli (2 * m + 2)) * σ * F (2 * m + 2) x by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring]
    gcongr
    refine intervalIntegral.integral_mono_on hab' (hi.const_mul _) (hi0.const_mul _) fun x hx => ?_
    have := mul_le_mul_of_nonneg_right (bernoulli_sub_periodic_bounds m x).2 (hF x hx)
    linarith

/-- `E_m = T_{m + 1} + E_{m + 1}`. -/
theorem emChainError_step (F : ℕ → ℝ → ℝ) (a b : ℤ) (m : ℕ) :
    emChainError F a b m = emChainTerm F a b (m + 1) + emChainError F a b (m + 1) := by
  rw [emChainError, emChainError, Finset.sum_Icc_succ_top (by lia)]
  ring

/-- The error lies between `0` and the first omitted term, for a chain with `F_{2 m + 2}` and
`F_{2 m + 4}` of the same sign. -/
theorem emChainError_theta (F : ℕ → ℝ → ℝ) {a b : ℤ} (hab : a ≤ b) (m : ℕ)
    (hc : ∀ j ≤ 2 * m + 4, ContinuousOn (F j) (Icc (a : ℝ) b))
    (hd : ∀ j < 2 * m + 4, ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt (F j) (F (j + 1) x) x)
    (hF : (∀ x ∈ Icc (a : ℝ) b, 0 ≤ F (2 * m + 2) x ∧ 0 ≤ F (2 * m + 4) x) ∨
      ∀ x ∈ Icc (a : ℝ) b, F (2 * m + 2) x ≤ 0 ∧ F (2 * m + 4) x ≤ 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ emChainError F a b m = θ * emChainTerm F a b (m + 1) := by
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ (∀ x ∈ Icc (a : ℝ) b, 0 ≤ σ * F (2 * m + 2) x) ∧
      ∀ x ∈ Icc (a : ℝ) b, 0 ≤ σ * F (2 * (m + 1) + 2) x := by
    rcases hF with h | h
    · exact ⟨1, one_ne_zero, fun x hx => by simpa using (h x hx).1,
        fun x hx => by simpa [show 2 * (m + 1) + 2 = 2 * m + 4 by ring] using (h x hx).2⟩
    · exact ⟨-1, by norm_num, fun x hx => by simpa using (h x hx).1,
        fun x hx => by simpa [show 2 * (m + 1) + 2 = 2 * m + 4 by ring] using (h x hx).2⟩
  have h1 := emChainError_sign F hab m (fun j hj => hc j (by lia)) (fun j hj => hd j (by lia)) hσ1
  have h2 := emChainError_sign F hab (m + 1) (fun j hj => hc j (by lia))
    (fun j hj => hd j (by lia)) hσ2
  have h3 := emChainError_step F a b m
  set c : ℝ := (-1) ^ m * σ with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hσ0
  rw [show (-1 : ℝ) ^ (m + 1) * σ = -c by rw [hcdef]; ring] at h2
  have h4 : c * emChainError F a b m ≤ c * emChainTerm F a b (m + 1) := by
    rw [h3, mul_add]
    linarith [h2.1]
  rcases h1.2.1.eq_or_lt with h5 | h5
  · have h6 : emChainTerm F a b (m + 1) = 0 := (mul_eq_zero.1 h5.symm).resolve_left hc0
    have h7 : emChainError F a b m = 0 :=
      (mul_eq_zero.1 (le_antisymm (h4.trans h5.ge) h1.1)).resolve_left hc0
    exact ⟨0, le_rfl, zero_le_one, by rw [h7, zero_mul]⟩
  · refine ⟨c * emChainError F a b m / (c * emChainTerm F a b (m + 1)),
      div_nonneg h1.1 h5.le, (div_le_one h5).2 h4, ?_⟩
    have h6 : emChainTerm F a b (m + 1) ≠ 0 := right_ne_zero_of_mul h5.ne'
    field_simp

/-- *The sign of the error.* Let `a < b` be integers, let `m ≥ 0`, and let `f : [a, b] → ℝ`.
1. Let `f` have `2 m + 2` continuous derivatives, with `f^{(2 m + 2)} ≥ 0` on `[a, b]` or
   `f^{(2 m + 2)} ≤ 0` on `[a, b]`. Then `E_m T_{m + 1} ≥ 0` and `|E_m| ≤ 2 |T_{m + 1}|`.
2. Let `f` have `2 m + 4` continuous derivatives. Let `f^{(2 m + 2)}` and `f^{(2 m + 4)}` both be
   `≥ 0` on `[a, b]`, or both be `≤ 0`. Then `E_m = θ T_{m + 1}` with a number `0 ≤ θ ≤ 1`. -/
@[book "thm:eums-sign-of-error"]
theorem eums_sign_of_error {a b : ℤ} (hab : a < b) (m : ℕ) {f : ℝ → ℝ} :
    (ContDiffOn ℝ (2 * m + 2 : ℕ) f (Icc (a : ℝ) b) →
      ((∀ x ∈ Icc (a : ℝ) b, 0 ≤ iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x) ∨
        ∀ x ∈ Icc (a : ℝ) b, iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x ≤ 0) →
      0 ≤ emError f a b m * emTerm f a b (m + 1) ∧
        |emError f a b m| ≤ 2 * |emTerm f a b (m + 1)|) ∧
    (ContDiffOn ℝ (2 * m + 4 : ℕ) f (Icc (a : ℝ) b) →
      ((∀ x ∈ Icc (a : ℝ) b, 0 ≤ iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x ∧
          0 ≤ iteratedDerivWithin (2 * m + 4) f (Icc (a : ℝ) b) x) ∨
        ∀ x ∈ Icc (a : ℝ) b, iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x ≤ 0 ∧
          iteratedDerivWithin (2 * m + 4) f (Icc (a : ℝ) b) x ≤ 0) →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ emError f a b m = θ * emTerm f a b (m + 1)) := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  constructor
  · intro hf hs
    obtain ⟨hc, hd⟩ := chain_iteratedDerivWithin hab' hf
    obtain ⟨σ, hσ, hσ1⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ x ∈ Icc (a : ℝ) b,
        0 ≤ σ * iteratedDerivWithin (2 * m + 2) f (Icc (a : ℝ) b) x := by
      rcases hs with h | h
      · exact ⟨1, abs_one, fun x hx => by simpa using h x hx⟩
      · exact ⟨-1, by simp, fun x hx => by simpa using h x hx⟩
    have h := emChainError_sign (fun j => iteratedDerivWithin j f (Icc (a : ℝ) b)) hab.le m hc hd
      hσ1
    rw [← emError_eq] at h
    change 0 ≤ _ ∧ 0 ≤ (-1) ^ m * σ * emTerm f a b (m + 1) ∧
      _ ≤ 2 * ((-1) ^ m * σ * emTerm f a b (m + 1)) at h
    have hc1 : |(-1 : ℝ) ^ m * σ| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hσ]
    have hc2 : ((-1 : ℝ) ^ m * σ) * ((-1 : ℝ) ^ m * σ) = 1 := by
      rw [← abs_mul_abs_self, hc1, one_mul]
    have ha (y : ℝ) (hy : 0 ≤ (-1 : ℝ) ^ m * σ * y) : |y| = (-1 : ℝ) ^ m * σ * y := by
      rw [← abs_of_nonneg hy, abs_mul _ y, hc1, one_mul]
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) ≤ ((-1) ^ m * σ * emError f a b m) * ((-1) ^ m * σ * emTerm f a b (m + 1)) :=
            mul_nonneg h.1 h.2.1
        _ = ((-1 : ℝ) ^ m * σ) * ((-1 : ℝ) ^ m * σ) *
            (emError f a b m * emTerm f a b (m + 1)) := by ring
        _ = _ := by rw [hc2, one_mul]
    · rw [ha _ h.1, ha _ h.2.1]
      exact h.2.2
  · intro hf hs
    obtain ⟨hc, hd⟩ := chain_iteratedDerivWithin hab' hf
    have h := emChainError_theta (fun j => iteratedDerivWithin j f (Icc (a : ℝ) b)) hab.le m hc hd
      hs
    rw [← emError_eq] at h
    exact h

end Math3.N23
