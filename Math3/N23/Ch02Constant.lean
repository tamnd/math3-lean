/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch02Remainder

/-!
# N23 Chapter 2: the constant of a sum

The constant `C` in the Euler-Maclaurin formula on a half-line `[a, ∞)`, with the integral over
`[n, ∞)` as the remainder, and with a bound by the first omitted term.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real Nat

/-- The derivatives of a function on `[a, ∞)` form a chain on each interval in it. -/
theorem chain_iteratedDerivWithin_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {N : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ N f (Ici a)) :
    (∀ j ≤ N, ContinuousOn (iteratedDerivWithin j f (Ici a)) (Ici a)) ∧
    ∀ j < N, ∀ x ∈ Ioi a, HasDerivAt (iteratedDerivWithin j f (Ici a))
      (iteratedDerivWithin (j + 1) f (Ici a) x) x := by
  have hu := uniqueDiffOn_Ici a
  refine ⟨fun j hj => hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hu,
    fun j hj x hx => ?_⟩
  have h2 := (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hu x
    (Ioi_subset_Ici_self hx)).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ] at h2
  exact h2.hasDerivAt (Ici_mem_nhds hx)

theorem abs_periodicBernoulli_le {k : ℕ} (hk : k ≠ 0) (x : ℝ) :
    |periodicBernoulli (2 * k) x| ≤ |(bernoulli (2 * k) : ℝ)| :=
  abs_bernoulliFun_le hk ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

theorem integrableOn_periodicBernoulli_mul {k : ℕ} (hk : k ≠ 0) {g : ℝ → ℂ} {s : Set ℝ}
    (hg : IntegrableOn g s) :
    IntegrableOn (fun x => (periodicBernoulli (2 * k) x : ℂ) * g x) s := by
  refine Integrable.bdd_mul (c := |(bernoulli (2 * k) : ℝ)|) hg
    (Complex.measurable_ofReal.comp (measurable_periodicBernoulli _)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_periodicBernoulli_le hk x

/-- The partial expression `∑_{k = a}^n F_0(k) - ∫_a^n F_0 - F_0(n) / 2 - ∑_{j = 1}^m
B_{2 j} / (2 j)! F_{2 j - 1}(n)` for a chain `F 0, F 1, …`. -/
noncomputable def emPartial (F : ℕ → ℝ → ℝ) (a : ℤ) (m : ℕ) (n : ℤ) : ℝ :=
  ∑ k ∈ Finset.Icc a n, F 0 k - (∫ x in (a : ℝ)..n, F 0 x) - F 0 n / 2 -
    ∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℝ) / (2 * j)! * F (2 * j - 1) n

/-- The difference of two values of `emPartial` is the error on the interval between them. -/
theorem emPartial_sub (F : ℕ → ℝ → ℝ) {a n N : ℤ} (han : a ≤ n) (hnN : n ≤ N) (m : ℕ)
    (hc : ContinuousOn (F 0) (Ici (a : ℝ))) :
    emPartial F a m N - emPartial F a m n = emChainError F n N m := by
  have h1 : ∑ k ∈ Finset.Icc a N, F 0 k =
      ∑ k ∈ Finset.Icc a n, F 0 k + ∑ k ∈ Finset.Icc n N, F 0 k - F 0 n := by
    have h2 : ∑ k ∈ Finset.Icc n N, F 0 k = F 0 n + ∑ k ∈ Finset.Ioc n N, F 0 k := by
      rw [← Finset.insert_left_Ioc hnN, Finset.sum_insert (by simp)]
    have h3 : Finset.Icc a N = Finset.Icc a n ∪ Finset.Ioc n N := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      lia
    have h4 : Disjoint (Finset.Icc a n) (Finset.Ioc n N) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ioc] at hk'
      lia
    rw [h2, h3, Finset.sum_union h4]
    ring
  have hi (u v : ℤ) (hu : a ≤ u) (huv : u ≤ v) : IntervalIntegrable (F 0) volume u v := by
    refine ContinuousOn.intervalIntegrable (hc.mono ?_)
    rw [uIcc_of_le (by exact_mod_cast huv)]
    intro x hx
    exact (Int.cast_le.2 hu).trans hx.1
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hi a n le_rfl han) (hi n N han hnN)
  simp only [emPartial, emChainError, emChainTerm, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h1, ← h5]
  ring

/-- *The constant of a sum.* Let `a` be an integer.

1. Let `m ≥ 1`, and let `f : [a, ∞) → ℂ` have `2 m` continuous derivatives with
`∫_a^∞ |f^{(2 m)}| < ∞`. Then there is a number `C` such that for all integers `n ≥ a`
`∑_{k = a}^n f(k) = C + ∫_a^n f + f(n) / 2 + ∑_{j = 1}^m B_{2 j} / (2 j)! f^{(2 j - 1)}(n) +
1 / (2 m)! ∫_n^∞ B̃_{2 m} f^{(2 m)}`, where the last integral converges absolutely.
2. Let `m ≥ 0`, and let `f : [a, ∞) → ℝ` have `2 m + 4` continuous derivatives. Let `f^{(2 m + 2)}`
and `f^{(2 m + 4)}` both be `≥ 0`, or both be `≤ 0`, and let `f^{(2 m + 1)}(x) → 0` as `x → ∞`.
Then there is a number `C` such that for each integer `n ≥ a` there is a `θ ∈ [0, 1]` with
`C = ∑_{k = a}^n f(k) - ∫_a^n f - f(n) / 2 - ∑_{j = 1}^m B_{2 j} / (2 j)! f^{(2 j - 1)}(n) -
θ B_{2 m + 2} / (2 m + 2)! f^{(2 m + 1)}(n)`.

The derivatives are the derivatives within `[a, ∞)`. -/
@[book "prop:eums-constant"]
theorem eums_constant (a : ℤ) :
    (∀ (m : ℕ) (f : ℝ → ℂ), 1 ≤ m → ContDiffOn ℝ (2 * m : ℕ) f (Ici (a : ℝ)) →
      IntegrableOn (iteratedDerivWithin (2 * m) f (Ici (a : ℝ))) (Ioi (a : ℝ)) →
      ∃ C : ℂ, ∀ n : ℤ, a ≤ n →
        IntegrableOn (fun x => (periodicBernoulli (2 * m) x : ℂ) *
          iteratedDerivWithin (2 * m) f (Ici (a : ℝ)) x) (Ioi (n : ℝ)) ∧
        ∑ k ∈ Finset.Icc a n, f k = C + (∫ x in (a : ℝ)..n, f x) + f n / 2 +
          ∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℂ) / (2 * j)! *
            iteratedDerivWithin (2 * j - 1) f (Ici (a : ℝ)) n +
          1 / (2 * m)! * ∫ x in Ioi (n : ℝ), (periodicBernoulli (2 * m) x : ℂ) *
            iteratedDerivWithin (2 * m) f (Ici (a : ℝ)) x) ∧
    ∀ (m : ℕ) (f : ℝ → ℝ), ContDiffOn ℝ (2 * m + 4 : ℕ) f (Ici (a : ℝ)) →
      ((∀ x ∈ Ici (a : ℝ), 0 ≤ iteratedDerivWithin (2 * m + 2) f (Ici (a : ℝ)) x ∧
          0 ≤ iteratedDerivWithin (2 * m + 4) f (Ici (a : ℝ)) x) ∨
        ∀ x ∈ Ici (a : ℝ), iteratedDerivWithin (2 * m + 2) f (Ici (a : ℝ)) x ≤ 0 ∧
          iteratedDerivWithin (2 * m + 4) f (Ici (a : ℝ)) x ≤ 0) →
      Tendsto (iteratedDerivWithin (2 * m + 1) f (Ici (a : ℝ))) atTop (𝓝 0) →
      ∃ C : ℝ, ∀ n : ℤ, a ≤ n → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
        C = ∑ k ∈ Finset.Icc a n, f k - (∫ x in (a : ℝ)..n, f x) - f n / 2 -
          ∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℝ) / (2 * j)! *
            iteratedDerivWithin (2 * j - 1) f (Ici (a : ℝ)) n -
          θ * ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)! *
            iteratedDerivWithin (2 * m + 1) f (Ici (a : ℝ)) n) := by
  constructor
  · intro m f hm hf hint
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by lia⟩
    obtain ⟨hc, hd⟩ := chain_iteratedDerivWithin_Ici hf
    set F : ℕ → ℝ → ℂ := fun j => iteratedDerivWithin j f (Ici (a : ℝ)) with hF
    have hF0 : F 0 = f := by
      rw [hF]
      exact iteratedDerivWithin_zero
    have hi (n : ℤ) (hn : a ≤ n) : IntegrableOn (fun x =>
        (periodicBernoulli (2 * (p + 1)) x : ℂ) * F (2 * (p + 1)) x) (Ioi (n : ℝ)) :=
      integrableOn_periodicBernoulli_mul p.succ_ne_zero
        (hint.mono_set (Ioi_subset_Ioi (Int.cast_le.2 hn)))
    refine ⟨f a / 2 - ∑ j ∈ Finset.Icc 1 (p + 1), (bernoulli (2 * j) : ℂ) / (2 * j)! *
        F (2 * j - 1) a - 1 / (2 * (p + 1))! * ∫ x in Ioi (a : ℝ),
          (periodicBernoulli (2 * (p + 1)) x : ℂ) * F (2 * (p + 1)) x, fun n hn => ⟨hi n hn, ?_⟩⟩
    have hsub : Icc (a : ℝ) n ⊆ Ici (a : ℝ) := fun x hx => hx.1
    have h1 := euler_maclaurin_chain F hn (m := 2 * (p + 1)) (by lia)
      (fun j hj => (hc j hj).mono hsub) (fun j hj x hx => hd j hj x hx.1)
    have h2 := sum_bernoulli_even (fun j => F j n - F j a) p
    rw [show 2 * p + 2 = 2 * (p + 1) by ring] at h2
    have h3 := intervalIntegral.integral_interval_add_Ioi (hi a le_rfl) (hi n hn)
    have h4 : ∑ k ∈ Finset.Icc a n, F 0 k = F 0 a + ∑ k ∈ Finset.Ioc a n, F 0 k := by
      rw [← Finset.insert_left_Ioc hn, Finset.sum_insert (by simp)]
    simp only [mul_sub, Finset.sum_sub_distrib] at h1 h2
    rw [h2, Odd.neg_one_pow (n := 2 * (p + 1) + 1) ⟨p + 1, rfl⟩] at h1
    rw [hF0] at h1 h4
    rw [hF0] at h2
    rw [h4, h1, ← h3]
    ring
  · intro m f hf hs hlim
    obtain ⟨hc, hd⟩ := chain_iteratedDerivWithin_Ici hf
    set F : ℕ → ℝ → ℝ := fun j => iteratedDerivWithin j f (Ici (a : ℝ)) with hF
    have hF0 : F 0 = f := by
      rw [hF]
      exact iteratedDerivWithin_zero
    set B : ℝ := (bernoulli (2 * m + 2) : ℝ) / (2 * m + 2)! with hB
    have key (n N : ℤ) (hn : a ≤ n) (hN : n ≤ N) : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
        emPartial F a m N - emPartial F a m n =
          θ * (B * (F (2 * m + 1) N - F (2 * m + 1) n)) := by
      have hsub : Icc (n : ℝ) N ⊆ Ici (a : ℝ) := fun x hx => (Int.cast_le.2 hn).trans hx.1
      obtain ⟨θ, h0, h1, h2⟩ := emChainError_theta F hN m (fun j hj => (hc j hj).mono hsub)
        (fun j hj x hx => hd j hj x (lt_of_le_of_lt (Int.cast_le.2 hn) hx.1))
        (hs.imp (fun h x hx => h x (hsub hx)) (fun h x hx => h x (hsub hx)))
      refine ⟨θ, h0, h1, ?_⟩
      rw [emPartial_sub F hn hN m (hc 0 (by lia)), h2, emChainTerm, smul_eq_mul]
      rfl
    have hlim' : Tendsto (fun n : ℤ => B * F (2 * m + 1) n) atTop (𝓝 0) := by
      have := (hlim.comp tendsto_intCast_atTop_atTop).const_mul B
      rwa [mul_zero] at this
    have hcauchy : CauchySeq (emPartial F a m) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      have h1 := (Metric.tendsto_nhds.1 hlim' (ε / 2) (half_pos hε)).and (eventually_ge_atTop a)
      obtain ⟨n, hn⟩ := eventually_atTop.1 h1
      refine ⟨n, fun N hN => ?_⟩
      obtain ⟨θ, h0, h1, h2⟩ := key n N (hn n le_rfl).2 hN
      have h3 := (hn n le_rfl).1
      have h4 := (hn N hN).1
      rw [Real.dist_eq, sub_zero] at h3 h4
      rw [Real.dist_eq, h2, abs_mul, abs_of_nonneg h0, mul_sub]
      have h5 := norm_sub_le (B * F (2 * m + 1) N) (B * F (2 * m + 1) n)
      simp only [Real.norm_eq_abs] at h5
      have h6 := mul_le_mul_of_nonneg_right h1
        (abs_nonneg (B * F (2 * m + 1) N - B * F (2 * m + 1) n))
      linarith
    obtain ⟨C, hC⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨C, fun n hn => ?_⟩
    set X := C - emPartial F a m n with hX
    set Y := -(B * F (2 * m + 1) n) with hY
    have hXY : 0 ≤ X * (Y - X) := by
      have h1 : Tendsto (fun N : ℤ => (emPartial F a m N - emPartial F a m n) *
          (B * F (2 * m + 1) N - B * F (2 * m + 1) n -
            (emPartial F a m N - emPartial F a m n))) atTop
              (𝓝 (X * (0 - B * F (2 * m + 1) n - X))) :=
        (hC.sub_const _).mul ((hlim'.sub_const _).sub (hC.sub_const _))
      rw [zero_sub] at h1
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      obtain ⟨θ, h0, h1, h2⟩ := key n N hn hN
      have h3 : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (sub_nonneg.2 h1)
      rw [h2, show θ * (B * (F (2 * m + 1) N - F (2 * m + 1) n)) *
        (B * F (2 * m + 1) N - B * F (2 * m + 1) n -
          θ * (B * (F (2 * m + 1) N - F (2 * m + 1) n))) =
        θ * (1 - θ) * (B * (F (2 * m + 1) N - F (2 * m + 1) n)) ^ 2 by ring]
      exact mul_nonneg h3 (sq_nonneg _)
    obtain ⟨θ, h0, h1, h2⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ X = θ * Y := by
      rcases eq_or_ne Y 0 with h | h
      · refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [h] at hXY
        nlinarith [sq_nonneg X]
      · have hY2 : 0 < Y ^ 2 := by positivity
        refine ⟨X / Y, ?_, ?_, (div_mul_cancel₀ _ h).symm⟩
        · rw [show X / Y = X * Y / Y ^ 2 by field_simp]
          exact div_nonneg (by nlinarith [sq_nonneg X]) hY2.le
        · rw [show X / Y = X * Y / Y ^ 2 by field_simp, div_le_one hY2]
          nlinarith [sq_nonneg (X - Y)]
    refine ⟨θ, h0, h1, ?_⟩
    have h3 : C = emPartial F a m n + θ * Y := by
      rw [← h2, hX]
      ring
    rw [h3, emPartial, hF0, hY]
    ring

end Math3.N23
