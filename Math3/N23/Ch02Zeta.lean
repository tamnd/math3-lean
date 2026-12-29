/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Math3.N23.Ch01Digamma
import Math3.N23.Ch02Constant

/-!
# N23 Chapter 2: The Euler-Maclaurin formula for the zeta function

The formula for `ζ(s)` with `m` corrections and the integral of a periodic Bernoulli function, for
`Re s > 1 - 2 m` and `s ≠ 1`, and the bound for the error by the first omitted term.

For `Re s > 1` the formula is the Euler-Maclaurin formula for the function `x ^ (-s)`. Both sides
are holomorphic in the half-plane without the point `1`, so the identity theorem gives the rest.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Real Nat

/-! ## The powers and their derivatives -/

/-- The chain of the derivatives of `x ^ (-s)`:
`F_j(x) = (-1) ^ j s (s + 1) ⋯ (s + j - 1) x ^ (-s - j)`. -/
noncomputable def zetaChain (s : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  (-1) ^ j * (ascPochhammer ℂ j).eval s * (x : ℂ) ^ (-s - j)

theorem hasDerivAt_ofReal_cpow (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := c)
    (Complex.ofReal_mem_slitPlane.2 hx)).comp_ofReal
  simpa only [id_eq, mul_one] using h

theorem hasDerivAt_zetaChain (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (zetaChain s j) (zetaChain s (j + 1) x) x := by
  have h := (hasDerivAt_ofReal_cpow (-s - j) hx).const_mul
    ((-1) ^ j * (ascPochhammer ℂ j).eval s)
  have h1 : zetaChain s (j + 1) x = (-1) ^ j * (ascPochhammer ℂ j).eval s *
      ((-s - j) * (x : ℂ) ^ (-s - j - 1)) := by
    rw [zetaChain, ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one,
      show -s - ((j : ℂ) + 1) = -s - j - 1 by ring]
    ring
  rw [h1]
  exact h

theorem continuousOn_zetaChain (s : ℂ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (zetaChain s j) (Ici a) := fun _ hx =>
  (hasDerivAt_zetaChain s j (ha.trans_le hx)).continuousAt.continuousWithinAt

theorem tendsto_zetaChain (s : ℂ) (j : ℕ) (hs : 0 < s.re) :
    Tendsto (zetaChain s j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ) ^ (-s - j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hp : 0 < s.re + j := by positivity
    refine (tendsto_rpow_neg_atTop hp).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    congr 1
    rw [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
    ring
  have h2 := h1.const_mul ((-1) ^ j * (ascPochhammer ℂ j).eval s)
  rw [mul_zero] at h2
  exact h2

/-! ## The remainder integral -/

/-- The integrand of the remainder. -/
noncomputable def zetaKernel (m : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  (periodicBernoulli (2 * m) x : ℂ) * (x : ℂ) ^ (-s - 2 * m)

theorem re_neg_sub_two_mul (s : ℂ) (m : ℕ) : (-s - 2 * m).re = -s.re - 2 * m := by
  have h : ((2 : ℂ) * m) = ((2 * m : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.sub_re, Complex.neg_re, h, Complex.ofReal_re]

theorem integrableOn_zetaKernel {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {s : ℂ}
    (hs : 1 - 2 * m < s.re) : IntegrableOn (zetaKernel m s) (Ioi (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine integrableOn_periodicBernoulli_mul (by lia) (integrableOn_Ioi_cpow_of_lt ?_ hN0)
  rw [re_neg_sub_two_mul]
  linarith

theorem norm_zetaKernel_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} {r x : ℝ} (hx : 1 ≤ x) (hr : r ≤ s.re) :
    ‖zetaKernel m s x‖ ≤ |(bernoulli (2 * m) : ℝ)| * x ^ (-r - 2 * m) := by
  rw [zetaKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), re_neg_sub_two_mul]
  exact mul_le_mul (abs_periodicBernoulli_le (by lia) x)
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (Real.rpow_nonneg (by linarith) _)
    (abs_nonneg _)

theorem isOpen_halfPlane_one_sub (m : ℕ) : IsOpen {s : ℂ | 1 - 2 * (m : ℝ) < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem differentiableOn_integral_zetaKernel {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    DifferentiableOn ℂ (fun s => ∫ x in Ioi (N : ℝ), zetaKernel m s x)
      {s : ℂ | 1 - 2 * (m : ℝ) < s.re} := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hmeas : ∀ s : ℂ, Measurable (zetaKernel m s) := fun s =>
    (Complex.measurable_ofReal.comp (measurable_periodicBernoulli _)).mul
      (Complex.measurable_ofReal.pow_const _)
  have h := (gmfn_parameter (isOpen_halfPlane_one_sub m)
    (f := fun t s => (Ioi (N : ℝ)).indicator (zetaKernel m s) t) ?_ ?_ ?_).1
  · refine h.congr fun s _ => ?_
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi hN0.le)]
  · exact fun s _ => ((hmeas s).indicator measurableSet_Ioi).aestronglyMeasurable
  · intro t ht
    by_cases htN : t ∈ Ioi (N : ℝ)
    · have h1 : (fun s => (Ioi (N : ℝ)).indicator (zetaKernel m s) t) =
          fun s : ℂ => (periodicBernoulli (2 * m) t : ℂ) * (t : ℂ) ^ (-s - 2 * m) :=
        funext fun s => indicator_of_mem htN _
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
      change DifferentiableOn ℂ (fun s => (Ioi (N : ℝ)).indicator (zetaKernel m s) t) _
      rw [h1]
      refine DifferentiableOn.const_mul (fun s _ => ?_) _
      exact (DifferentiableAt.const_cpow (by fun_prop) (Or.inl ht0)).differentiableWithinAt
    · have h1 : (fun s => (Ioi (N : ℝ)).indicator (zetaKernel m s) t) = fun _ => (0 : ℂ) :=
        funext fun s => indicator_of_notMem htN _
      change DifferentiableOn ℂ (fun s => (Ioi (N : ℝ)).indicator (zetaKernel m s) t) _
      rw [h1]
      exact differentiableOn_const _
  · intro K hKD hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, integrableOn_zero, fun t _ z hz => absurd hz (notMem_empty z)⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    have hz₀D : 1 - 2 * (m : ℝ) < z₀.re := hKD hz₀
    refine ⟨(Ioi (N : ℝ)).indicator
      fun t => |(bernoulli (2 * m) : ℝ)| * t ^ (-z₀.re - 2 * m), ?_, fun t _ z hz => ?_⟩
    · have h1 : IntegrableOn (fun t : ℝ => t ^ (-z₀.re - 2 * m)) (Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hN0
      have h2 : IntegrableOn (fun t : ℝ => |(bernoulli (2 * m) : ℝ)| * t ^ (-z₀.re - 2 * m))
          (Ioi (N : ℝ)) := h1.const_mul _
      exact (h2.integrable_indicator measurableSet_Ioi).integrableOn
    · by_cases htN : t ∈ Ioi (N : ℝ)
      · rw [indicator_of_mem htN, indicator_of_mem htN]
        exact norm_zetaKernel_le hm (hN1.trans (le_of_lt htN)) (hmin hz)
      · rw [indicator_of_notMem htN, indicator_of_notMem htN, norm_zero]

/-! ## The right side of the formula -/

/-- The correction term `T_j(s) = B_{2 j} / (2 j)! (s)_{2 j - 1} N ^ (-s - 2 j + 1)`. -/
noncomputable def zetaTerm (N j : ℕ) (s : ℂ) : ℂ :=
  (bernoulli (2 * j) : ℂ) / (2 * j)! * (ascPochhammer ℂ (2 * j - 1)).eval s *
    (N : ℂ) ^ (-s - 2 * j + 1)

/-- The approximation `Z_m(s)` of `ζ(s)`: the sum of `n ^ (-s)` for `1 ≤ n ≤ N - 1`, plus
`N ^ (-s) / 2 + N ^ (1 - s) / (s - 1)`, plus the terms `T_1(s), …, T_m(s)`. -/
noncomputable def zetaApprox (N m : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ s + (N : ℂ) ^ (-s) / 2 + (N : ℂ) ^ (1 - s) / (s - 1) +
    ∑ j ∈ Finset.Icc 1 m, zetaTerm N j s

theorem differentiable_const_cpow {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun s => (n : ℂ) ^ f s := fun s =>
  (hf s).const_cpow (Or.inl (by exact_mod_cast (by lia : n ≠ 0)))

theorem differentiable_zetaTerm {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    Differentiable ℂ (zetaTerm N j) := by
  have h1 : Differentiable ℂ fun s : ℂ => (ascPochhammer ℂ (2 * j - 1)).eval s :=
    Polynomial.differentiable _
  have h2 : Differentiable ℂ fun s : ℂ => (N : ℂ) ^ (-s - 2 * j + 1) :=
    differentiable_const_cpow hN (by fun_prop)
  exact (h1.const_mul _).mul h2

theorem differentiableOn_zetaApprox {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    DifferentiableOn ℂ (zetaApprox N m) {s : ℂ | s ≠ 1} := by
  have h1 : Differentiable ℂ fun s : ℂ => ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ s := by
    refine Differentiable.fun_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
    exact (differentiable_const 1).div (differentiable_const_cpow hn1 differentiable_id)
      fun s => by simp [Complex.cpow_eq_zero_iff, hn0]
  have h2 : Differentiable ℂ fun s : ℂ => (N : ℂ) ^ (-s) / 2 :=
    (differentiable_const_cpow hN (by fun_prop)).div_const 2
  have h3 : DifferentiableOn ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) {s : ℂ | s ≠ 1} := by
    have h4 : Differentiable ℂ fun s : ℂ => (N : ℂ) ^ (1 - s) :=
      differentiable_const_cpow hN (by fun_prop)
    have h5 : Differentiable ℂ fun s : ℂ => s - 1 := by fun_prop
    exact h4.differentiableOn.div h5.differentiableOn fun s hs => sub_ne_zero.2 hs
  have h4 : Differentiable ℂ fun s : ℂ => ∑ j ∈ Finset.Icc 1 m, zetaTerm N j s :=
    Differentiable.fun_sum fun j _ => differentiable_zetaTerm hN j
  exact ((h1.add h2).differentiableOn.add h3).add h4.differentiableOn

/-! ## The formula for `Re s > 1` -/

theorem sum_Ioc_zetaChain (s : ℂ) (N i : ℕ) :
    ∑ k ∈ Finset.Ioc (N : ℤ) ((N + i : ℕ) : ℤ), zetaChain s 0 k =
      ∑ n ∈ Finset.range (N + i + 1), 1 / (n : ℂ) ^ s -
        ∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : Finset.Ioc (N : ℤ) ((N + (i + 1) : ℕ) : ℤ) =
        insert ((N + i + 1 : ℕ) : ℤ) (Finset.Ioc (N : ℤ) ((N + i : ℕ) : ℤ)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      push_cast
      lia
    have h2 : ((N + i + 1 : ℕ) : ℤ) ∉ Finset.Ioc (N : ℤ) ((N + i : ℕ) : ℤ) := by
      simp only [Finset.mem_Ioc]
      push_cast
      lia
    have h3 : zetaChain s 0 (((N + i + 1 : ℕ) : ℤ) : ℝ) = 1 / ((N + i + 1 : ℕ) : ℂ) ^ s := by
      have h4 : (((((N + i + 1 : ℕ) : ℤ) : ℝ)) : ℂ) = ((N + i + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [zetaChain, h4, pow_zero, ascPochhammer_zero, Polynomial.eval_one, one_mul, one_mul,
        Nat.cast_zero, sub_zero, Complex.cpow_neg, one_div]
    rw [h1, Finset.sum_insert h2, ih, h3, show N + (i + 1) + 1 = N + i + 1 + 1 by ring,
      Finset.sum_range_succ _ (N + i + 1)]
    ring

theorem riemannZeta_eq_zetaApprox_of_one_lt {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    riemannZeta s = zetaApprox N (m + 1) s - (ascPochhammer ℂ (2 * m + 2)).eval s /
      (2 * m + 2)! * ∫ x in Ioi (N : ℝ), zetaKernel (m + 1) s x := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs
    linarith
  have hb : Tendsto (fun i : ℕ => ((N + i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id)
  -- the formula on `[N, N + i]`
  have hform : ∀ i : ℕ, ∑ n ∈ Finset.range (N + i + 1), 1 / (n : ℂ) ^ s -
      ∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s =
      (∫ x in (N : ℝ)..((N + i : ℕ) : ℝ), zetaChain s 0 x) +
      (1 / 2 * (zetaChain s 0 ((N + i : ℕ) : ℝ) - zetaChain s 0 N) +
        ∑ j ∈ Finset.Icc 1 (m + 1), (bernoulli (2 * j) : ℂ) / (2 * j)! *
          (zetaChain s (2 * j - 1) ((N + i : ℕ) : ℝ) - zetaChain s (2 * j - 1) N)) +
      (-1 : ℂ) ^ (2 * m + 2 + 1) / (2 * m + 2)! * ∫ x in (N : ℝ)..((N + i : ℕ) : ℝ),
        (periodicBernoulli (2 * m + 2) x : ℂ) * zetaChain s (2 * m + 2) x := by
    intro i
    have h := euler_maclaurin_chain (zetaChain s) (a := (N : ℤ)) (b := ((N + i : ℕ) : ℤ))
      (by push_cast; lia) (m := 2 * m + 2) (by lia)
      (fun j _ => (continuousOn_zetaChain s j (a := (((N : ℤ) : ℝ))) (by exact_mod_cast hN)).mono
        Icc_subset_Ici_self)
      (fun j _ x hx => hasDerivAt_zetaChain s j
        (lt_trans (by exact_mod_cast hN) hx.1))
    rw [sum_Ioc_zetaChain, sum_bernoulli_even
      (fun j => zetaChain s j (((N + i : ℕ) : ℤ) : ℝ) - zetaChain s j ((N : ℤ) : ℝ)) m] at h
    simp only [Int.cast_natCast] at h
    exact h
  -- the limits
  have hL : Tendsto (fun i : ℕ => ∑ n ∈ Finset.range (N + i + 1), 1 / (n : ℂ) ^ s -
      ∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) atTop
      (𝓝 (riemannZeta s - ∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s)) := by
    have h1 : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs]
      exact (Complex.summable_one_div_nat_cpow.2 hs).hasSum
    have h2 : Tendsto (fun i : ℕ => N + i + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => (by lia : i ≤ N + i + 1)) tendsto_id
    exact (h1.tendsto_sum_nat.comp h2).sub_const _
  have hF0 : ∀ x : ℝ, zetaChain s 0 x = (x : ℂ) ^ (-s) := fun x => by
    rw [zetaChain, pow_zero, ascPochhammer_zero, Polynomial.eval_one, one_mul, one_mul,
      Nat.cast_zero, sub_zero]
  have hI0 : Tendsto (fun i : ℕ => ∫ x in (N : ℝ)..((N + i : ℕ) : ℝ), zetaChain s 0 x) atTop
      (𝓝 ((N : ℂ) ^ (1 - s) / (s - 1))) := by
    have hlt : (-s).re < -1 := by rw [Complex.neg_re]; linarith
    have h1 := intervalIntegral_tendsto_integral_Ioi (N : ℝ)
      (integrableOn_Ioi_cpow_of_lt hlt hN0) hb
    rw [integral_Ioi_cpow_of_lt hlt hN0, Complex.ofReal_natCast,
      show -s + 1 = 1 - s by ring, show -(N : ℂ) ^ (1 - s) / (1 - s) =
        (N : ℂ) ^ (1 - s) / (s - 1) by rw [neg_div, ← div_neg, neg_sub]] at h1
    simp only [hF0]
    exact h1
  have hD : ∀ j : ℕ, Tendsto (fun i : ℕ => zetaChain s j ((N + i : ℕ) : ℝ) - zetaChain s j N)
      atTop (𝓝 (0 - zetaChain s j N)) := fun j =>
    ((tendsto_zetaChain s j (by linarith)).comp hb).sub_const _
  have hker : ∀ x : ℝ, (periodicBernoulli (2 * m + 2) x : ℂ) * zetaChain s (2 * m + 2) x =
      (ascPochhammer ℂ (2 * m + 2)).eval s * zetaKernel (m + 1) s x := fun x => by
    rw [zetaChain, zetaKernel, show 2 * (m + 1) = 2 * m + 2 by ring,
      show (-1 : ℂ) ^ (2 * m + 2) = 1 by rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; simp,
      show -s - ((2 * m + 2 : ℕ) : ℂ) = -s - 2 * ((m + 1 : ℕ) : ℂ) by push_cast; ring]
    ring
  have hR : Tendsto (fun i : ℕ => ∫ x in (N : ℝ)..((N + i : ℕ) : ℝ),
      (periodicBernoulli (2 * m + 2) x : ℂ) * zetaChain s (2 * m + 2) x) atTop
      (𝓝 ((ascPochhammer ℂ (2 * m + 2)).eval s *
        ∫ x in Ioi (N : ℝ), zetaKernel (m + 1) s x)) := by
    have h1 : IntegrableOn (zetaKernel (m + 1) s) (Ioi (N : ℝ)) :=
      integrableOn_zetaKernel hN (by lia) (by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    simp only [hker, intervalIntegral.integral_const_mul]
    exact (intervalIntegral_tendsto_integral_Ioi (N : ℝ) h1 hb).const_mul _
  have hsum := tendsto_finsetSum (Finset.Icc 1 (m + 1)) fun j _ =>
    (hD (2 * j - 1)).const_mul ((bernoulli (2 * j) : ℂ) / (2 * j)!)
  have hlim := (hI0.add (((hD 0).const_mul (1 / 2)).add hsum)).add
    (hR.const_mul ((-1 : ℂ) ^ (2 * m + 2 + 1) / (2 * m + 2)!))
  have heq := tendsto_nhds_unique hL (hlim.congr fun i => (hform i).symm)
  -- the end
  have hr : ∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s =
      ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ s + (N : ℂ) ^ (-s) := by
    rw [Finset.sum_range_succ, Complex.cpow_neg, one_div ((N : ℂ) ^ s)]
    congr 1
    have h1 : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      lia
    rw [h1, Finset.sum_insert (by simp), Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
  have ht : ∑ j ∈ Finset.Icc 1 (m + 1), (bernoulli (2 * j) : ℂ) / (2 * j)! *
      (0 - zetaChain s (2 * j - 1) N) = ∑ j ∈ Finset.Icc 1 (m + 1), zetaTerm N j s := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have h1 : (-1 : ℂ) ^ (2 * j - 1) = -1 := Odd.neg_one_pow ⟨j - 1, by lia⟩
    have h2 : -s - ((2 * j - 1 : ℕ) : ℂ) = -s - 2 * j + 1 := by
      rw [Nat.cast_sub (by lia)]
      push_cast
      ring
    rw [zetaChain, zetaTerm, h1, h2, Complex.ofReal_natCast]
    ring
  have hsg : (-1 : ℂ) ^ (2 * m + 2 + 1) = -1 := Odd.neg_one_pow ⟨m + 1, by ring⟩
  rw [ht, hr, hF0, Complex.ofReal_natCast, hsg] at heq
  rw [zetaApprox]
  linear_combination heq

/-! ## The half-plane without the point `1` -/

theorem isPreconnected_halfPlane_sdiff_one {σ : ℝ} (hσ : σ < 1) :
    IsPreconnected {s : ℂ | σ < s.re ∧ s ≠ 1} := by
  have hre : IsLinearMap ℝ Complex.re := ⟨Complex.add_re, fun c z => by simp⟩
  have him : IsLinearMap ℝ Complex.im := ⟨Complex.add_im, fun c z => by simp⟩
  have hA : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_gt hre 1).isPreconnected
  have hB : IsPreconnected ({s : ℂ | σ < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_gt hre σ).inter (convex_halfSpace_gt him 0)).isPreconnected
  have hC : IsPreconnected ({s : ℂ | σ < s.re} ∩ {s : ℂ | s.im < 0}) :=
    ((convex_halfSpace_gt hre σ).inter (convex_halfSpace_lt him 0)).isPreconnected
  have hE : IsPreconnected ({s : ℂ | σ < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_gt hre σ).inter (convex_halfSpace_lt hre 1)).isPreconnected
  have h1 := hA.union (2 + Complex.I) (by simp) (by constructor <;> simp; linarith) hB
  have h2 := h1.union (2 - Complex.I) (Or.inl (by simp)) (by constructor <;> simp; linarith) hC
  have h3 := h2.union (((σ + 1) / 2 : ℝ) + Complex.I)
    (Or.inl (Or.inr (by constructor <;> simp; linarith)))
    (by constructor <;> simp <;> linarith) hE
  convert h3 using 1
  ext s
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
  constructor
  · rintro ⟨hs, hs1⟩
    rcases lt_trichotomy s.im 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hs, h⟩)
    · rcases lt_trichotomy s.re 1 with h' | h' | h'
      · exact Or.inr ⟨hs, h'⟩
      · exact absurd (Complex.ext h' h) hs1
      · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inl (Or.inl (Or.inr ⟨hs, h⟩))
  · rintro (((h | h) | h) | h)
    · refine ⟨by linarith, ?_⟩
      rintro rfl
      simp at h
    · refine ⟨h.1, ?_⟩
      rintro rfl
      simp at h
    · refine ⟨h.1, ?_⟩
      rintro rfl
      simp at h
    · refine ⟨h.1, ?_⟩
      rintro rfl
      simp at h

theorem riemannZeta_eq_zetaApprox {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {s : ℂ}
    (hs : 1 - 2 * m < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = zetaApprox N m s - (ascPochhammer ℂ (2 * m)).eval s /
      (2 * m)! * ∫ x in Ioi (N : ℝ), zetaKernel m s x := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set U : Set ℂ := {s : ℂ | 1 - 2 * (m : ℝ) < s.re ∧ s ≠ 1} with hU
  have hUo : IsOpen U := (isOpen_halfPlane_one_sub m).inter isOpen_ne
  have hUc : IsPreconnected U := isPreconnected_halfPlane_sdiff_one (by linarith)
  have hf : DifferentiableOn ℂ riemannZeta U := fun z hz =>
    (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun s => zetaApprox N m s - (ascPochhammer ℂ (2 * m)).eval s /
      (2 * m)! * ∫ x in Ioi (N : ℝ), zetaKernel m s x) U := by
    have h1 : Differentiable ℂ fun s : ℂ => (ascPochhammer ℂ (2 * m)).eval s / (2 * m)! :=
      (Polynomial.differentiable _).div_const _
    exact ((differentiableOn_zetaApprox hN m).mono fun z (hz : z ∈ U) => hz.2).sub
      (h1.differentiableOn.mul
        ((differentiableOn_integral_zetaKernel hN hm).mono fun z (hz : z ∈ U) => hz.1))
  have h2 : (2 : ℂ) ∈ U := by
    refine ⟨?_, by norm_num⟩
    rw [Complex.re_ofNat]
    linarith
  have hev : riemannZeta =ᶠ[𝓝 2] fun s => zetaApprox N m s - (ascPochhammer ℂ (2 * m)).eval s /
      (2 * m)! * ∫ x in Ioi (N : ℝ), zetaKernel m s x := by
    have h3 : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [h3] with z hz
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by lia⟩
    exact riemannZeta_eq_zetaApprox_of_one_lt hN k hz
  exact (hf.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hUo) hUc h2
    hev ⟨hs, hs1⟩

/-- *The Euler-Maclaurin formula for the zeta function.* Let `N ≥ 1` and `m ≥ 1` be integers, and
let `s ∈ ℂ` with `Re s > 1 - 2 m` and `s ≠ 1`. Then
`ζ(s) = ∑_{n = 1}^{N - 1} 1 / n ^ s + N ^ (-s) / 2 + N ^ (1 - s) / (s - 1)
  + ∑_{j = 1}^m B_{2 j} / (2 j)! (s)_{2 j - 1} N ^ (-s - 2 j + 1)
  - (s)_{2 m} / (2 m)! ∫_N^∞ B̃_{2 m}(x) x ^ (-s - 2 m) dx`,
and the integral converges absolutely. -/
@[book "thm:eums-zeta"]
theorem eums_zeta {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {s : ℂ} (hs : 1 - 2 * m < s.re)
    (hs1 : s ≠ 1) :
    IntegrableOn (fun x : ℝ => (periodicBernoulli (2 * m) x : ℂ) * (x : ℂ) ^ (-s - 2 * m))
      (Ioi (N : ℝ)) ∧
    riemannZeta s = ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ s + (N : ℂ) ^ (-s) / 2 +
      (N : ℂ) ^ (1 - s) / (s - 1) +
      ∑ j ∈ Finset.Icc 1 m, (bernoulli (2 * j) : ℂ) / (2 * j)! *
        (ascPochhammer ℂ (2 * j - 1)).eval s * (N : ℂ) ^ (-s - 2 * j + 1) -
      (ascPochhammer ℂ (2 * m)).eval s / (2 * m)! *
        ∫ x in Ioi (N : ℝ), (periodicBernoulli (2 * m) x : ℂ) * (x : ℂ) ^ (-s - 2 * m) :=
  ⟨integrableOn_zetaKernel hN hm hs, riemannZeta_eq_zetaApprox hN hm hs hs1⟩

/-! ## The error bound -/

/-- Two integrations by parts on an interval between two integers: the integral of
`B̃_{2 m + 2}(x) x ^ (-p)` has the sign of `(-1) ^ m`. -/
theorem integral_bernoulliFun_mul_rpow_nonneg (m : ℕ) {k p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    0 ≤ (-1) ^ m * ∫ x in k..(k + 1), bernoulliFun (2 * m + 2) (x - k) * x ^ (-p) := by
  set b : ℝ := ((bernoulli (2 * m + 4) : ℚ) : ℝ) with hb
  set W : ℝ → ℝ := fun x => x ^ (-p) * (bernoulliFun (2 * m + 3) (x - k) / (2 * m + 3)) -
    -p * x ^ (-p - 1) * ((bernoulliFun (2 * m + 4) (x - k) - b) / ((2 * m + 3) * (2 * m + 4)))
    with hW
  set g : ℝ → ℝ := fun x => (bernoulliFun (2 * m + 4) (x - k) - b) /
    ((2 * m + 3) * (2 * m + 4)) * (p * (p + 1) * x ^ (-p - 1 - 1)) with hg
  have hk1 : k ≤ k + 1 := by linarith
  have hpos : ∀ x ∈ uIcc k (k + 1), 0 < x := fun x hx => by
    rw [uIcc_of_le hk1] at hx
    exact hk.trans_le hx.1
  have hB : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x => bernoulliFun n (x - k))
      (n * bernoulliFun (n - 1) (x - k)) x := fun n x => by
    have h := (hasDerivAt_bernoulliFun n (x - k)).comp x ((hasDerivAt_id' x).sub_const k)
    rwa [mul_one] at h
  have hd : ∀ x ∈ uIcc k (k + 1), HasDerivAt W
      (bernoulliFun (2 * m + 2) (x - k) * x ^ (-p) - g x) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-p)) (-p * x ^ (-p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0)
    have h2 : HasDerivAt (fun x : ℝ => x ^ (-p - 1)) ((-p - 1) * x ^ (-p - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0)
    have h3 := (hB (2 * m + 3) x).div_const (2 * m + 3)
    have h4 := ((hB (2 * m + 4) x).sub_const b).div_const ((2 * m + 3) * (2 * m + 4))
    have h5 := (h1.mul h3).sub ((h2.const_mul (-p)).mul h4)
    refine h5.congr_deriv ?_
    rw [hg, show 2 * m + 3 - 1 = 2 * m + 2 by lia, show 2 * m + 4 - 1 = 2 * m + 3 by lia]
    have h6 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have h7 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hcp : ∀ q : ℝ, ContinuousOn (fun x : ℝ => x ^ q) (uIcc k (k + 1)) := fun q =>
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hcB : ∀ n : ℕ, Continuous fun x : ℝ => bernoulliFun n (x - k) := fun n =>
    (continuous_bernoulliFun n).comp (continuous_id.sub continuous_const)
  have hi1 : IntervalIntegrable (fun x => bernoulliFun (2 * m + 2) (x - k) * x ^ (-p)) volume
      k (k + 1) := ((hcB _).continuousOn.mul (hcp _)).intervalIntegrable
  have hi2 : IntervalIntegrable g volume k (k + 1) :=
    ((((hcB (2 * m + 4)).sub continuous_const).div_const _).continuousOn.mul
      ((hcp _).const_mul _)).intervalIntegrable
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  have hodd : (bernoulli (2 * m + 3) : ℝ) = 0 := by
    rw [bernoulli_eq_zero_of_odd ⟨m + 1, by ring⟩ (by lia), Rat.cast_zero]
  have hW0 : W k = 0 := by
    simp only [hW, sub_self, bernoulliFun_eval_zero, hodd, hb, zero_div, mul_zero]
  have hW1 : W (k + 1) = 0 := by
    simp only [hW, add_sub_cancel_left, bernoulliFun_endpoints_eq_of_ne_one
      (by lia : 2 * m + 3 ≠ 1), bernoulliFun_endpoints_eq_of_ne_one (by lia : 2 * m + 4 ≠ 1),
      bernoulliFun_eval_zero, hodd, hb, sub_self, zero_div, mul_zero]
  rw [intervalIntegral.integral_sub hi1 hi2, hW0, hW1, sub_self, sub_eq_zero] at hint
  rw [hint, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_nonneg hk1 fun x hx => ?_
  have hx0 : 0 < x := hk.trans_le hx.1
  have hs := eums_sign (m := m + 2) (by lia)
  rw [show 2 * (m + 2) = 2 * m + 4 by ring, show (-1 : ℝ) ^ (m + 2) = (-1) ^ m by ring] at hs
  have h1 : 0 ≤ (-1) ^ m * (bernoulliFun (2 * m + 4) (x - k) - b) := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, sub_self, hs.2.2.1, mul_zero]
    · rcases hx.2.eq_or_lt with h' | h'
      · rw [h', add_sub_cancel_left, hs.2.2.2.1, mul_zero]
      · exact (hs.2.1 (x - k) (by linarith) (by linarith)).le
  have h2 : (-1) ^ m * g x = (-1) ^ m * (bernoulliFun (2 * m + 4) (x - k) - b) /
      ((2 * m + 3) * (2 * m + 4)) * (p * (p + 1) * x ^ (-p - 1 - 1)) := by
    rw [hg]
    ring
  rw [h2]
  have h3 : 0 ≤ x ^ (-p - 1 - 1) := Real.rpow_nonneg hx0.le _
  positivity

theorem integrableOn_periodicBernoulli_mul_rpow {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {p : ℝ}
    (hp : 1 < p) :
    IntegrableOn (fun x => periodicBernoulli (2 * m + 2) x * x ^ (-p)) (Ioi (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine Integrable.bdd_mul (c := |(bernoulli (2 * m + 2) : ℝ)|)
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN0)
    (measurable_periodicBernoulli _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_periodicBernoulli_le (k := m + 1) (by lia) x

theorem integral_periodicBernoulli_mul_rpow_nonneg {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {p : ℝ}
    (hp : 1 < p) :
    0 ≤ (-1) ^ m * ∫ x in Ioi (N : ℝ), periodicBernoulli (2 * m + 2) x * x ^ (-p) := by
  have hi := integrableOn_periodicBernoulli_mul_rpow hN m hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : Tendsto (fun i : ℕ => ((N + i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id)
  have hii : ∀ a b : ℝ, (N : ℝ) ≤ a → a ≤ b → IntervalIntegrable
      (fun x => periodicBernoulli (2 * m + 2) x * x ^ (-p)) volume a b := fun a b ha hab =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hi.mono_set fun x hx => ha.trans_lt hx.1)
  have hfin : ∀ i : ℕ, 0 ≤ (-1) ^ m * ∫ x in (N : ℝ)..((N + i : ℕ) : ℝ),
      periodicBernoulli (2 * m + 2) x * x ^ (-p) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : (N : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N i
      have h2 : ((N + (i + 1) : ℕ) : ℝ) = ((N + i : ℕ) : ℝ) + 1 := by push_cast; ring
      have h3 : ∫ x in ((N + i : ℕ) : ℝ)..(((N + i : ℕ) : ℝ) + 1),
          periodicBernoulli (2 * m + 2) x * x ^ (-p) =
          ∫ x in ((N + i : ℕ) : ℝ)..(((N + i : ℕ) : ℝ) + 1),
            bernoulliFun (2 * m + 2) (x - ((N + i : ℕ) : ℝ)) * x ^ (-p) := by
        have hle : ((N + i : ℕ) : ℝ) ≤ ((N + i : ℕ) : ℝ) + 1 := by linarith
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have h4 := periodicBernoulli_of_mem_Ico (2 * m + 2) ((N + i : ℕ) : ℤ) (x := x)
          ⟨by rw [Int.cast_natCast]; exact hx.1.le, by rw [Int.cast_natCast]; exact hx.2⟩
        rw [Int.cast_natCast] at h4
        change periodicBernoulli (2 * m + 2) x * x ^ (-p) = _ * x ^ (-p)
        rw [h4]
      rw [h2, ← intervalIntegral.integral_add_adjacent_intervals
        (hii _ _ le_rfl h1) (hii _ _ h1 (by linarith)), mul_add, h3]
      exact add_nonneg ih (integral_bernoulliFun_mul_rpow_nonneg m (hN0.trans_le h1) (by linarith))
  exact ge_of_tendsto' ((intervalIntegral_tendsto_integral_Ioi (N : ℝ) hi hb).const_mul _) hfin

theorem integral_abs_bernoulli_sub_mul_rpow_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {p : ℝ}
    (hp : 1 < p) :
    ∫ x in Ioi (N : ℝ), |(bernoulli (2 * m + 2) : ℝ) - periodicBernoulli (2 * m + 2) x| *
      x ^ (-p) ≤ |(bernoulli (2 * m + 2) : ℝ)| * ((N : ℝ) ^ (1 - p) / (p - 1)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := integrableOn_periodicBernoulli_mul_rpow hN m hp
  have hr : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hN0
  have hone : ∀ y : ℝ, 0 ≤ (-1) ^ m * y → |y| = (-1) ^ m * y := fun y hy => by
    rw [← abs_of_nonneg hy, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hs := (eums_sign (m := m + 1) (by lia)).2.2.2.2
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, show (-1 : ℝ) ^ (m + 1 + 1) = (-1) ^ m by ring] at hs
  have h1 : ∫ x in Ioi (N : ℝ), |(bernoulli (2 * m + 2) : ℝ) - periodicBernoulli (2 * m + 2) x| *
      x ^ (-p) = (-1) ^ m * (bernoulli (2 * m + 2) * ∫ x in Ioi (N : ℝ), x ^ (-p)) -
        (-1) ^ m * ∫ x in Ioi (N : ℝ), periodicBernoulli (2 * m + 2) x * x ^ (-p) := by
    rw [← mul_sub, ← integral_const_mul, ← integral_sub (hr.const_mul _) hi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change |(bernoulli (2 * m + 2) : ℝ) - periodicBernoulli (2 * m + 2) x| * x ^ (-p) = _
    rw [hone _ (bernoulli_sub_periodic_bounds m x).1]
    ring
  have h2 : ∫ x in Ioi (N : ℝ), x ^ (-p) = (N : ℝ) ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hN0, show -p + 1 = 1 - p by ring, neg_div, ← div_neg,
      neg_sub]
  rw [h1, h2, hone _ hs.le, ← mul_assoc]
  linarith [integral_periodicBernoulli_mul_rpow_nonneg hN m hp]

/-- *An error bound for the zeta function.* Let `N ≥ 1` and `m ≥ 0` be integers, and let
`s = σ + i t` with `σ > -2 m - 1` and `s ≠ 1`. Then
`|ζ(s) - Z_m(s)| ≤ |s + 2 m + 1| / (σ + 2 m + 1) |T_{m + 1}(s)|`. -/
@[book "prop:eums-zeta-error"]
theorem eums_zeta_error {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {s : ℂ} (hs : -2 * m - 1 < s.re)
    (hs1 : s ≠ 1) :
    ‖riemannZeta s - zetaApprox N m s‖ ≤
      ‖s + 2 * m + 1‖ / (s.re + 2 * m + 1) * ‖zetaTerm N (m + 1) s‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : ((N : ℝ) : ℂ) = N := Complex.ofReal_natCast N
  have hs2 : 1 - 2 * ((m + 1 : ℕ) : ℝ) < s.re := by push_cast; linarith
  set P : ℂ := (ascPochhammer ℂ (2 * m + 2)).eval s with hP
  set Q : ℂ := (ascPochhammer ℂ (2 * m + 1)).eval s with hQ
  have hPQ : P = Q * (s + 2 * m + 1) := by
    rw [hP, ascPochhammer_succ_eval]
    push_cast
    ring
  have hre : (-s - 2 * ((m + 1 : ℕ) : ℂ)).re = -(s.re + 2 * m + 2) := by
    rw [re_neg_sub_two_mul]
    push_cast
    ring
  have hlt : (-s - 2 * ((m + 1 : ℕ) : ℂ)).re < -1 := by rw [hre]; linarith
  have hne : s + 2 * m + 1 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 : (s + 2 * m + 1).re = s.re + 2 * m + 1 := by
      have h3 : ((2 : ℂ) * m) = ((2 * m : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.add_re, Complex.add_re, h3, Complex.ofReal_re, Complex.one_re]
    rw [h2, Complex.zero_re] at h1
    linarith
  have hic : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ))) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hlt hN0
  have hik := integrableOn_zetaKernel hN (by lia : 1 ≤ m + 1) hs2
  have hJ : ∫ x in Ioi (N : ℝ), (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ)) =
      (N : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ) + 1) / (s + 2 * m + 1) := by
    rw [integral_Ioi_cpow_of_lt hlt hN0, hNc,
      show -s - 2 * ((m + 1 : ℕ) : ℂ) + 1 = -(s + 2 * m + 1) by push_cast; ring, neg_div_neg_eq]
  have hT : zetaTerm N (m + 1) s = P / (2 * m + 2)! *
      ∫ x in Ioi (N : ℝ), (bernoulli (2 * m + 2) : ℂ) * (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ)) := by
    rw [integral_const_mul, hJ, zetaTerm, show 2 * (m + 1) = 2 * m + 2 by ring,
      show 2 * m + 2 - 1 = 2 * m + 1 by lia, ← hQ, hPQ]
    field_simp
  have hdiff : riemannZeta s - zetaApprox N m s = P / (2 * m + 2)! *
      ∫ x in Ioi (N : ℝ), ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ)) := by
    have h1 : ∫ x in Ioi (N : ℝ), ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) :
        ℂ) * (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ)) =
        (∫ x in Ioi (N : ℝ), (bernoulli (2 * m + 2) : ℂ) *
          (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ))) -
          ∫ x in Ioi (N : ℝ), zetaKernel (m + 1) s x := by
      rw [← integral_sub (hic.const_mul _) hik]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change _ = (bernoulli (2 * m + 2) : ℂ) * (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ)) -
        (periodicBernoulli (2 * m + 2) x : ℂ) * (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ))
      push_cast
      ring
    rw [h1, mul_sub, ← hT, riemannZeta_eq_zetaApprox hN (by lia : 1 ≤ m + 1) hs2 hs1, zetaApprox,
      zetaApprox, Finset.sum_Icc_succ_top (by lia)]
    change _ - P / (2 * m + 2)! * _ - _ = _
    ring
  have hp : 1 < s.re + 2 * m + 2 := by linarith
  have hnorm : ‖∫ x in Ioi (N : ℝ), ((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) :
      ℂ) * (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ))‖ ≤
      |(bernoulli (2 * m + 2) : ℝ)| * ((N : ℝ) ^ (1 - (s.re + 2 * m + 2)) /
        (s.re + 2 * m + 2 - 1)) := by
    refine le_trans (norm_integral_le_integral_norm _) (le_trans (le_of_eq ?_)
      (integral_abs_bernoulli_sub_mul_rpow_le hN m hp))
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    change ‖((bernoulli (2 * m + 2) - periodicBernoulli (2 * m + 2) x : ℝ) : ℂ) *
      (x : ℂ) ^ (-s - 2 * ((m + 1 : ℕ) : ℂ))‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (hN0.trans hx), hre]
  have hTn : ‖zetaTerm N (m + 1) s‖ = |(bernoulli (2 * m + 2) : ℝ)| / (2 * m + 2)! * ‖Q‖ *
      (N : ℝ) ^ (1 - (s.re + 2 * m + 2)) := by
    have h1 : (bernoulli (2 * m + 2) : ℂ) = ((bernoulli (2 * m + 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [zetaTerm, show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 - 1 = 2 * m + 1 by lia, ← hQ,
      norm_mul, norm_mul, norm_div, h1, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
      ← hNc, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    congr 2
    rw [Complex.add_re, hre, Complex.one_re]
    ring
  rw [hdiff, norm_mul, norm_div, Complex.norm_natCast, hPQ, norm_mul, hTn]
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans (le_of_eq ?_)
  rw [show s.re + 2 * m + 2 - 1 = s.re + 2 * m + 1 by ring]
  ring

end Math3.N23
