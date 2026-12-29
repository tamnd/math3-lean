/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch02Remainder

/-!
# N23 Chapter 3: a smooth cutoff of the sum of all `n`

The sum `∑ n η(n / N)` for a function `η` with compact support is `N² ∫ x η(x) dx - 1 / 12` up to an
error of the order `1 / N²`. The proof is the Euler-Maclaurin formula of order 4.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Nat

/-- The derivatives of a function that is `0` for `x ≥ L` are `0` for `x > L`. -/
theorem iteratedDerivWithin_eq_zero_of_gt {η : ℝ → ℂ} {L : ℝ} (hL : ∀ x, L ≤ x → η x = 0)
    (j : ℕ) : ∀ x, L < x → iteratedDerivWithin j η (Ici 0) x = 0 := by
  induction j with
  | zero => exact fun x hx => by rw [iteratedDerivWithin_zero, hL x hx.le]
  | succ j ih =>
    intro x hx
    have h1 : iteratedDerivWithin j η (Ici 0) =ᶠ[𝓝[Ici 0] x] fun _ => (0 : ℂ) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hy using ih y hy
    rw [iteratedDerivWithin_succ, h1.derivWithin_eq (ih x hx), derivWithin_fun_const,
      Pi.zero_apply]

/-- The chain of the derivatives of `x ↦ x η(x / N)`. -/
noncomputable def cutoffChain (η : ℝ → ℂ) (N : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  x * iteratedDerivWithin j η (Ici 0) (x / N) / (N : ℂ) ^ j +
    j * iteratedDerivWithin (j - 1) η (Ici 0) (x / N) / (N : ℂ) ^ (j - 1)

theorem continuousOn_cutoffChain {η : ℝ → ℂ} (hη : ContDiffOn ℝ 4 η (Ici 0)) {N : ℝ} (hN : 0 < N)
    {j : ℕ} (hj : j ≤ 4) : ContinuousOn (cutoffChain η N j) (Ici 0) := by
  have h1 (i : ℕ) (hi : i ≤ 4) :
      ContinuousOn (fun x => iteratedDerivWithin i η (Ici 0) (x / N)) (Ici 0) :=
    (hη.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) (uniqueDiffOn_Ici 0)).comp
      (by fun_prop) fun x hx => div_nonneg hx hN.le
  exact ((Complex.continuous_ofReal.continuousOn.mul (h1 j hj)).div_const _).add
    ((continuousOn_const.mul (h1 (j - 1) (by lia))).div_const _)

theorem hasDerivAt_cutoffChain {η : ℝ → ℂ} (hη : ContDiffOn ℝ 4 η (Ici 0)) {N : ℝ} (hN : 0 < N)
    {j : ℕ} (hj : j < 4) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cutoffChain η N j) (cutoffChain η N (j + 1) x) x := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 (i : ℕ) (hi : i < 4) :
      HasDerivAt (fun x => iteratedDerivWithin i η (Ici 0) (x / N))
        ((N : ℂ)⁻¹ * iteratedDerivWithin (i + 1) η (Ici 0) (x / N)) x := by
    have h2 : 0 < x / N := div_pos hx hN
    have h3 := (hη.differentiableOn_iteratedDerivWithin (by exact_mod_cast hi)
      (uniqueDiffOn_Ici 0) (x / N) h2.le).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at h3
    have h4 := h3.hasDerivAt (Ici_mem_nhds h2)
    have h5 : HasDerivAt (fun x : ℝ => x / N) (1 / N) x := (hasDerivAt_id x).div_const N
    have h6 := HasDerivAt.scomp x h4 h5
    rw [Complex.real_smul, one_div, Complex.ofReal_inv] at h6
    exact h6
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h2 := (hid.mul (h1 j hj)).div_const ((N : ℂ) ^ j)
  cases j with
  | zero =>
    have h3 : cutoffChain η N 0 = fun x : ℝ =>
        ((x : ℂ) * iteratedDerivWithin 0 η (Ici 0) (x / N)) / (N : ℂ) ^ 0 := by
      funext y
      simp [cutoffChain]
    rw [h3]
    refine h2.congr_deriv ?_
    simp only [cutoffChain, Nat.add_sub_cancel, pow_zero]
    push_cast
    field_simp
    ring
  | succ i =>
    have h3 := ((h1 i (by lia)).const_mul ((i + 1 : ℕ) : ℂ)).div_const ((N : ℂ) ^ i)
    refine (h2.add h3).congr_deriv ?_
    simp only [cutoffChain, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- *Smooth cutoff of the sum of all n.* Let `η : [0, ∞) → ℂ` have compact support, four continuous
derivatives (one-sided at `0`) and `η(0) = 1`. Then for all real `N > 0` the sum `∑ n η(n / N)` has
only finitely many terms that are not `0`, and
`∑_{n ≥ 1} n η(n / N) = N² ∫_0^∞ x η(x) dx - 1 / 12 + O(1 / N²)`, where the constant in `O` depends
on `η`. For the error `ρ_N` we have
`|ρ_N - η''(0) / (240 N²)| ≤ 1 / (720 N²) ∫_0^∞ |4 η'''(x) + x η''''(x)| dx`. Here the derivatives
are those within `[0, ∞)`, and the integrals converge. -/
@[book "thm:smby-smooth-cutoff"]
theorem smby_smooth_cutoff {η : ℝ → ℂ} (hη : ContDiffOn ℝ 4 η (Ici 0)) (h0 : η 0 = 1)
    (hs : ∃ L, ∀ x, L ≤ x → η x = 0) :
    IntegrableOn (fun x : ℝ => (x : ℂ) * η x) (Ioi 0) ∧
    IntegrableOn (fun x : ℝ => 4 * iteratedDerivWithin 3 η (Ici 0) x +
      x * iteratedDerivWithin 4 η (Ici 0) x) (Ioi 0) ∧
    (∀ N : ℝ, 0 < N → (Function.support fun n : ℕ => (n : ℂ) * η (n / N)).Finite ∧
      ‖∑' n : ℕ, (n : ℂ) * η (n / N) - (N ^ 2 * (∫ x in Ioi (0 : ℝ), (x : ℂ) * η x) - 1 / 12) -
        iteratedDerivWithin 2 η (Ici 0) 0 / (240 * N ^ 2)‖ ≤ 1 / (720 * N ^ 2) *
          ∫ x in Ioi (0 : ℝ), ‖4 * iteratedDerivWithin 3 η (Ici 0) x +
            x * iteratedDerivWithin 4 η (Ici 0) x‖) ∧
    ∃ C : ℝ, ∀ N : ℝ, 0 < N → ‖∑' n : ℕ, (n : ℂ) * η (n / N) -
      (N ^ 2 * (∫ x in Ioi (0 : ℝ), (x : ℂ) * η x) - 1 / 12)‖ ≤ C / N ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := hs
  set L := max L₀ 1 with hLdef
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL (x : ℝ) (hx : L ≤ x) : η x = 0 := hL₀ x ((le_max_left _ _).trans hx)
  have hD := iteratedDerivWithin_eq_zero_of_gt hL
  set D : ℕ → ℝ → ℂ := fun j => iteratedDerivWithin j η (Ici 0) with hDdef
  have hD0 : D 0 = η := iteratedDerivWithin_zero
  have hDc (i : ℕ) (hi : i ≤ 4) : ContinuousOn (D i) (Ici 0) :=
    hη.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) (uniqueDiffOn_Ici 0)
  set G : ℝ → ℂ := fun x => 4 * D 3 x + x * D 4 x with hG
  set P : ℝ → ℂ := fun x => x * η x with hP
  have hGc : ContinuousOn G (Ici 0) :=
    (continuousOn_const.mul (hDc 3 (by lia))).add
      (Complex.continuous_ofReal.continuousOn.mul (hDc 4 le_rfl))
  have hPc : ContinuousOn P (Ici 0) := Complex.continuous_ofReal.continuousOn.mul hη.continuousOn
  have hG0 (x : ℝ) (hx : L < x) : G x = 0 := by
    simp only [hG, hDdef]
    rw [hD 3 x hx, hD 4 x hx]
    ring
  have hP0 (x : ℝ) (hx : L < x) : P x = 0 := by
    simp only [hP]
    rw [hL x hx.le, mul_zero]
  -- integrals over a long interval
  have hint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
      (hf : ContinuousOn f (Ici 0)) (hf0 : ∀ x, L < x → f x = 0) :
      IntegrableOn f (Ioi 0) ∧ ∀ c, L < c → ∫ x in (0 : ℝ)..c, f x = ∫ x in Ioi (0 : ℝ), f x := by
    have h1 : IntegrableOn f (Ioc 0 L) :=
      ((hf.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have h2 : IntegrableOn f (Ioi L) :=
      integrableOn_zero.congr_fun (fun x hx => (hf0 x hx).symm) measurableSet_Ioi
    refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ L)]; exact h1.union h2,
      fun c hc => ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun x hx => hf0 x ?_).symm
    by_contra h
    exact hx.2 ⟨hx.1, (not_lt.1 h).trans hc.le⟩
  have hmain (N : ℝ) (hN : 0 < N) :
      (Function.support fun n : ℕ => (n : ℂ) * η (n / N)).Finite ∧
      ‖∑' n : ℕ, (n : ℂ) * η (n / N) - (N ^ 2 * (∫ x in Ioi (0 : ℝ), P x) - 1 / 12) -
        D 2 0 / (240 * N ^ 2)‖ ≤ 1 / (720 * N ^ 2) * ∫ x in Ioi (0 : ℝ), ‖G x‖ := by
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    obtain ⟨B, hB⟩ := exists_nat_gt (N * L)
    have hBN : L < B / N := by rwa [lt_div_iff₀ hN, mul_comm]
    have hz (n : ℕ) (hn : n ∉ Finset.Icc 0 B) : (n : ℂ) * η (n / N) = 0 := by
      have h1 : B ≤ n := by
        rw [Finset.mem_Icc] at hn
        lia
      have h2 : (B : ℝ) / N ≤ n / N := by gcongr
      rw [hL _ (hBN.le.trans h2), mul_zero]
    refine ⟨(Finset.finite_toSet (Finset.Icc 0 B)).subset fun n hn => ?_, ?_⟩
    · by_contra h
      exact hn (hz n h)
    set F := cutoffChain η N with hF
    have hFz (j : ℕ) : F j 0 = j * D (j - 1) 0 / (N : ℂ) ^ (j - 1) := by
      simp [hF, cutoffChain, hDdef]
    have hFB (j : ℕ) : F j (B : ℝ) = 0 := by
      simp only [hF, cutoffChain]
      rw [hD j _ hBN, hD (j - 1) _ hBN]
      simp
    have hB0 : (0 : ℤ) ≤ (B : ℤ) := by lia
    have hBr : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have h1 := emChainError_eq F hB0 1
      (fun j hj => (continuousOn_cutoffChain hη hN hj).mono fun x hx => by
        have := hx.1
        rwa [Int.cast_zero] at this)
      (fun j hj x hx => hasDerivAt_cutoffChain hη hN hj (by
        have := hx.1
        rwa [Int.cast_zero] at this))
    have hsum : ∑ k ∈ Finset.Icc (0 : ℤ) B, F 0 k = ∑' n : ℕ, (n : ℂ) * η (n / N) := by
      rw [tsum_eq_sum (s := Finset.Icc 0 B) hz]
      refine (Finset.sum_nbij (fun n : ℕ => (n : ℤ)) (fun n hn => ?_)
        (fun x _ y _ h => Nat.cast_injective h) (fun k hk => ?_) fun n _ => ?_).symm
      · rw [Finset.mem_Icc] at hn ⊢
        lia
      · rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k.toNat, by rw [Finset.mem_coe, Finset.mem_Icc]; lia, by
          change ((k.toNat : ℕ) : ℤ) = k
          lia⟩
      simp only [hF, cutoffChain, iteratedDerivWithin_zero]
      simp
    have hF0 : ∫ x in (0 : ℝ)..B, F 0 x = N ^ 2 * ∫ x in Ioi (0 : ℝ), P x := by
      have h2 := intervalIntegral.integral_comp_div (a := 0) (b := (B : ℝ)) P hN.ne'
      rw [zero_div, (hint hPc hP0).2 _ hBN, Complex.real_smul] at h2
      rw [pow_two, mul_assoc, ← h2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hF, cutoffChain, hP, iteratedDerivWithin_zero]
      push_cast
      field_simp
      simp
    have hF4 (x : ℝ) : F 4 x = G (x / N) / (N : ℂ) ^ 3 := by
      simp only [hF, cutoffChain, hG, hDdef]
      push_cast
      field_simp
      ring
    have hF4c : ContinuousOn (F 4) (Icc 0 (B : ℝ)) :=
      (continuousOn_cutoffChain hη hN le_rfl).mono Icc_subset_Ici_self
    have hF4i : IntervalIntegrable (F 4) volume 0 B :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hBr]; exact hF4c)
    have hF3 : ∫ x in (0 : ℝ)..B, F 4 x = -(3 * D 2 0 / (N : ℂ) ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hBr
        ((continuousOn_cutoffChain hη hN (j := 3) (by lia)).mono Icc_subset_Ici_self)
        (fun x hx => hasDerivAt_cutoffChain hη hN (j := 3) (by lia) hx.1) hF4i]
      change F 3 B - F 3 0 = _
      rw [hFB, hFz]
      norm_num
    have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by lia), bernoulli'_four]
      norm_num
    have hb2 : (bernoulli 2 : ℝ) = 1 / 6 := by
      rw [bernoulli_two]
      norm_num
    have hpb (x : ℝ) : |periodicBernoulli 4 x| ≤ 1 / 30 := by
      have h2 := abs_bernoulliFun_le (k := 2) two_ne_zero
        (⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : Int.fract x ∈ Icc (0 : ℝ) 1)
      rw [show 2 * 2 = 4 from rfl, hb4] at h2
      refine h2.trans (le_of_eq ?_)
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by norm_num)]
    -- the integral with the periodic function
    set J : ℂ := ∫ x in (0 : ℝ)..B, (periodicBernoulli 4 x : ℂ) * F 4 x with hJ
    have hJi : IntervalIntegrable (fun x => (periodicBernoulli 4 x : ℂ) * F 4 x) volume 0 B := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hBr]
      refine Integrable.bdd_mul (c := 1 / 30) (hF4c.integrableOn_compact isCompact_Icc) ?_
        (Eventually.of_forall fun x => ?_)
      · exact (Complex.measurable_ofReal.comp (measurable_periodicBernoulli 4)).aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact hpb x
    have h2 : ∑' n : ℕ, (n : ℂ) * η (n / N) - (N ^ 2 * (∫ x in Ioi (0 : ℝ), P x) - 1 / 12) -
        D 2 0 / (240 * N ^ 2) = -(1 / 24 * J) := by
      have h3 : (∫ x in (0 : ℝ)..B, ((bernoulli 4 - periodicBernoulli 4 x : ℝ) : ℂ) * F 4 x) =
          (-1 / 30) * -(3 * D 2 0 / (N : ℂ) ^ 2) - J := by
        rw [← hF3, hJ, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hF4i.const_mul (-1 / 30 : ℂ)) hJi]
        refine intervalIntegral.integral_congr fun x _ => ?_
        change ((bernoulli 4 - periodicBernoulli 4 x : ℝ) : ℂ) * F 4 x =
          -1 / 30 * F 4 x - (periodicBernoulli 4 x : ℂ) * F 4 x
        rw [hb4]
        push_cast
        ring
      rw [show 2 * 1 + 2 = 4 from rfl, emChainError, hsum, Finset.Icc_self, Finset.sum_singleton,
        emChainTerm, show 2 * 1 = 2 from rfl, show 2 - 1 = 1 from rfl, Int.cast_zero,
        Int.cast_natCast, h3, hF0, hFB, hFB, hFz, hFz, hb2, hD0, h0, Complex.real_smul,
        Complex.real_smul] at h1
      have e4 : ((4 ! : ℕ) : ℂ) = 24 := by norm_num [Nat.factorial]
      have e2 : ((2 ! : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [e4, e2] at h1
      push_cast at h1
      simp only [zero_mul, zero_div, add_zero, mul_zero, sub_zero, pow_zero] at h1
      field_simp at h1 ⊢
      linear_combination 8 * h1
    rw [h2, norm_neg, norm_mul]
    have h3 : ‖J‖ ≤ ∫ x in (0 : ℝ)..B, 1 / 30 * (‖G (x / N)‖ / N ^ 3) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hBr (Eventually.of_forall fun x _ => ?_)
        ?_
      · have h4 : ‖F 4 x‖ = ‖G (x / N)‖ / N ^ 3 := by
          rw [hF4, norm_div, norm_pow, Complex.norm_of_nonneg hN.le]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h4]
        exact mul_le_mul_of_nonneg_right (hpb x) (by positivity)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hBr]
        have h4 : ContinuousOn (fun x : ℝ => ‖G (x / N)‖) (Icc 0 (B : ℝ)) :=
          ContinuousOn.comp (t := Ici 0) (g := fun x => ‖G x‖) (f := fun x => x / N) hGc.norm
            (by fun_prop) fun x hx => div_nonneg hx.1 hN.le
        exact continuousOn_const.mul (h4.div_const _)
    have h4 : ∫ x in (0 : ℝ)..B, 1 / 30 * (‖G (x / N)‖ / N ^ 3) =
        1 / (30 * N ^ 2) * ∫ x in Ioi (0 : ℝ), ‖G x‖ := by
      have h5 := intervalIntegral.integral_comp_div (a := 0) (b := (B : ℝ)) (fun x => ‖G x‖) hN.ne'
      rw [zero_div, (hint hGc.norm fun x hx => by rw [hG0 x hx, norm_zero]).2 _ hBN,
        smul_eq_mul] at h5
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, h5]
      field_simp
    rw [h4] at h3
    have h5 : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
    rw [h5]
    calc 1 / 24 * ‖J‖ ≤ 1 / 24 * (1 / (30 * N ^ 2) * ∫ x in Ioi (0 : ℝ), ‖G x‖) := by gcongr
      _ = _ := by
        field_simp
        ring
  refine ⟨(hint hPc hP0).1, (hint hGc hG0).1, hmain,
    ‖D 2 0‖ / 240 + 1 / 720 * ∫ x in Ioi (0 : ℝ), ‖G x‖, fun N hN => ?_⟩
  have h1 := (hmain N hN).2
  have h2 := norm_add_le (∑' n : ℕ, (n : ℂ) * η (n / N) -
    (N ^ 2 * (∫ x in Ioi (0 : ℝ), P x) - 1 / 12) - D 2 0 / (240 * N ^ 2)) (D 2 0 / (240 * N ^ 2))
  rw [sub_add_cancel] at h2
  refine h2.trans ((add_le_add_left h1 _).trans (le_of_eq ?_))
  rw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hN.le, Complex.norm_ofNat]
  field_simp
  ring

end Math3.N23
