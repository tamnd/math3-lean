/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.AddCircle
import Math3.N23.Ch13JacksonInterval

/-!
# N23 Chapter 13: Saturation and slow convergence

The Fejér means have no error of a smaller order than `1 / n`, except for constant functions. The
best approximation has no such limit, and in the other direction its errors can be as large as we
like (Bernstein's lethargy theorem).
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory AddCircle

/-! ## The Fejér means -/

section Fejer

variable {T : ℝ} [hT : Fact (0 < T)]

theorem integrable_continuousMap (f : C(AddCircle T, ℂ)) : Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Fourier coefficient with the index `k` as a linear map. -/
noncomputable def coeffLin (k : ℤ) : C(AddCircle T, ℂ) →ₗ[ℂ] ℂ where
  toFun f := fourierCoeff f k
  map_add' f g := by
    rw [ContinuousMap.coe_add, fourierCoeff.add (integrable_continuousMap f)
      (integrable_continuousMap g), Pi.add_apply]
  map_smul' c f := by
    rw [ContinuousMap.coe_smul, fourierCoeff.const_smul, RingHom.id_apply]

theorem coeffLin_apply (k : ℤ) (f : C(AddCircle T, ℂ)) : coeffLin k f = fourierCoeff f k := rfl

theorem norm_coeffLin_le (k : ℤ) (f : C(AddCircle T, ℂ)) : ‖coeffLin k f‖ ≤ ‖f‖ := by
  rw [coeffLin_apply, fourierCoeff]
  have h := norm_integral_le_of_norm_le_const (μ := (haarAddCircle : Measure (AddCircle T)))
    (f := fun t => fourier (-k) t • f t) (C := ‖f‖) (Eventually.of_forall fun t => ?_)
  · simpa using h
  · rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact f.norm_coe_le_norm t

/-- The partial sum `S_k f = ∑_{|j| ≤ k} c_j e_j` of the Fourier series. -/
noncomputable def fourierPartialSum (k : ℕ) (f : C(AddCircle T, ℂ)) : C(AddCircle T, ℂ) :=
  ∑ j ∈ Finset.Icc (-(k : ℤ)) k, fourierCoeff f j • fourier j

/-- The Fejér mean `σ_n f = 1/(n+1) ∑_{k ≤ n} S_k f`. -/
noncomputable def fejerMean (n : ℕ) (f : C(AddCircle T, ℂ)) : C(AddCircle T, ℂ) :=
  ((n : ℂ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), fourierPartialSum k f

theorem coeffLin_fourierPartialSum (j : ℤ) (k : ℕ) (f : C(AddCircle T, ℂ)) :
    coeffLin j (fourierPartialSum k f) = if j.natAbs ≤ k then fourierCoeff f j else 0 := by
  have h (i : ℤ) : coeffLin j (fourierCoeff f i • fourier (T := T) i) =
      if j = i then fourierCoeff f i else 0 := by
    rw [map_smul, coeffLin_apply, fourierCoeff_fourier, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  rw [fourierPartialSum, map_sum]
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  congr 1
  rw [Finset.mem_Icc]
  exact propext (by lia)

theorem sum_range_ite_le (m N : ℕ) (c : ℂ) :
    ∑ k ∈ Finset.range N, (if m ≤ k then c else 0) = ((N - m : ℕ) : ℂ) * c := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [Nat.succ_sub h]
      push_cast
      ring
    · rw [add_zero, Nat.sub_eq_zero_of_le (by lia : N ≤ m), Nat.sub_eq_zero_of_le (by lia)]

/-- The Fourier coefficients of `σ_n f - f`. -/
theorem coeffLin_fejerMean_sub (j : ℤ) (n : ℕ) (f : C(AddCircle T, ℂ)) :
    coeffLin j (fejerMean n f - f) =
      -((min j.natAbs (n + 1) : ℕ) / ((n : ℂ) + 1) * fourierCoeff f j) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [map_sub, fejerMean, map_smul, map_sum]
  simp_rw [coeffLin_fourierPartialSum]
  rw [sum_range_ite_le, coeffLin_apply, smul_eq_mul]
  have h : ((n + 1 - j.natAbs : ℕ) : ℂ) + (min j.natAbs (n + 1) : ℕ) = n + 1 := by
    rw [← Nat.cast_add]
    have : n + 1 - j.natAbs + min j.natAbs (n + 1) = n + 1 := by lia
    rw [this]
    push_cast
    rfl
  field_simp
  linear_combination (fourierCoeff f j) * h

/-- **Saturation of the Fejér means, part 1.** Let `f` be continuous and periodic. If
`‖σ_n f - f‖ = o(1/n)`, then `f` is constant.

Partial: This is part 1 of the proposition. Part 2 is `fejer_error_le`. -/
@[book "prop:jkbn-saturation"]
theorem fejer_saturation (f : C(AddCircle T, ℂ))
    (h : (fun n : ℕ => ‖fejerMean n f - f‖) =o[atTop] fun n : ℕ => 1 / (n : ℝ)) :
    ∃ c, ∀ x, f x = c := by
  have hc (j : ℤ) (hj : j ≠ 0) : fourierCoeff f j = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    have h1 := (h.bound (half_pos hε)).and (eventually_ge_atTop (j.natAbs + 1))
    obtain ⟨n, hn, hjn⟩ := h1.exists
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by lia : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by lia : 1 ≤ n)
    rw [norm_norm, Real.norm_of_nonneg (by positivity)] at hn
    have h2 := (norm_coeffLin_le j _).trans hn
    have hm : min j.natAbs (n + 1) = j.natAbs := by lia
    have hj1 : (1 : ℝ) ≤ j.natAbs := by exact_mod_cast (by lia : 1 ≤ j.natAbs)
    have h3 : ‖(n : ℂ) + 1‖ = n + 1 := by
      have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_natCast]
      push_cast
      rfl
    rw [coeffLin_fejerMean_sub, hm, norm_neg, norm_mul, norm_div, h3, Complex.norm_natCast,
      mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hn0] at h2
    have h4 : ‖fourierCoeff f j‖ * n ≤ j.natAbs * ‖fourierCoeff f j‖ * n := by
      have := mul_le_mul_of_nonneg_right hj1 (norm_nonneg (fourierCoeff f j))
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_right this hn0.le
    have h5 : ε / 2 * (n + 1) ≤ ε * n := by nlinarith
    rw [zero_add]
    exact le_of_mul_le_mul_right (h4.trans (h2.trans h5)) hn0
  have hs : Summable (fourierCoeff f) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => hc j (by simpa using hj)
  refine ⟨fourierCoeff f 0, fun x => ?_⟩
  have h1 := has_pointwise_sum_fourier_series_of_summable hs x
  have h2 := hasSum_single (f := fun i => fourierCoeff f i • fourier i x) 0 fun j hj => by
    rw [hc j hj, zero_smul]
  rw [h1.unique h2, fourier_zero, smul_eq_mul, mul_one]

/-- **Saturation of the Fejér means, part 2.** If `∑ |k| |c_k| < ∞` for the Fourier coefficients
`c_k` of `f`, then `‖σ_n f - f‖ ≤ 1/(n+1) ∑ |k| |c_k|`.

Partial: This is part 2 of the proposition. Part 1 is `fejer_saturation`. -/
@[book "prop:jkbn-saturation"]
theorem fejer_error_le (f : C(AddCircle T, ℂ))
    (h : Summable fun k : ℤ => |(k : ℝ)| * ‖fourierCoeff f k‖) (n : ℕ) :
    ‖fejerMean n f - f‖ ≤ 1 / ((n : ℝ) + 1) * ∑' k : ℤ, |(k : ℝ)| * ‖fourierCoeff f k‖ := by
  set g := fejerMean n f - f with hg
  have hb (k : ℤ) : ‖fourierCoeff g k‖ ≤
      1 / ((n : ℝ) + 1) * (|(k : ℝ)| * ‖fourierCoeff f k‖) := by
    have h3 : ‖(n : ℂ) + 1‖ = n + 1 := by
      have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_natCast]
      push_cast
      rfl
    rw [← coeffLin_apply, hg, coeffLin_fejerMean_sub, norm_neg, norm_mul, norm_div, h3,
      Complex.norm_natCast, div_mul_eq_mul_div, one_div_mul_eq_div]
    have h4 : ((min k.natAbs (n + 1) : ℕ) : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast min_le_left _ _
    gcongr
  have hs := h.mul_left (1 / ((n : ℝ) + 1))
  have h1 := hasSum_fourier_series_of_summable (Summable.of_norm_bounded hs hb)
  rw [← tsum_mul_left, ← h1.tsum_eq]
  refine tsum_of_norm_bounded hs.hasSum fun k => ?_
  rw [norm_smul, fourier_norm, mul_one]
  exact hb k

end Fejer

/-! ## Saturation -/

section Saturation

variable {𝕜 K : Type*} [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K]

/-- **Saturation.** Let `A_0, A_1, …` be linear maps from the space of the continuous functions on
`K` to itself, and let `φ_n > 0` with `φ_n → 0`. The sequence is saturated with the order `φ_n` if
two things hold. If `‖A_n f - f‖ = o(φ_n)`, then `A_n f = f` for all `n`. And there is an `f` with
`‖A_n f - f‖ = O(φ_n)` and `A_n f ≠ f` for some `n`.

Partial: This is the notion of a saturated sequence, for the space of all continuous functions on a
compact space. Two parts are left out here: other spaces of continuous functions, and the saturation
class, which is `saturationClass`. -/
@[book "def:jkbn-saturation"]
structure IsSaturated (A : ℕ → C(K, 𝕜) →ₗ[𝕜] C(K, 𝕜)) (φ : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < φ n
  tendsto : Tendsto φ atTop (𝓝 0)
  eq_of_isLittleO : ∀ f, (fun n => ‖A n f - f‖) =o[atTop] φ → ∀ n, A n f = f
  exists_isBigO : ∃ f, (fun n => ‖A n f - f‖) =O[atTop] φ ∧ ∃ n, A n f ≠ f

/-- The saturation class: the set of all `f` with `‖A_n f - f‖ = O(φ_n)`.

Partial: This is the saturation class, for the space of all continuous functions on a compact space.
Two parts are left out here: other spaces of continuous functions, and the notion of a saturated
sequence, which is `IsSaturated`. -/
@[book "def:jkbn-saturation"]
def saturationClass (A : ℕ → C(K, 𝕜) →ₗ[𝕜] C(K, 𝕜)) (φ : ℕ → ℝ) : Set C(K, 𝕜) :=
  {f | (fun n => ‖A n f - f‖) =O[atTop] φ}

end Saturation

/-! ## Slow convergence -/

/-- The lower bound for `E_n(f)` by the points `cos (j π / N)` with `N > n`: if `f(cos θ)` is at
these points a trigonometric polynomial of degree below `N` plus `(-1) ^ j A`, then
`A ≤ E_n(f)`. -/
theorem le_polyError_of_nodes {n N : ℕ} (hN : n ≤ N) {f : ℝ → ℝ}
    (hb : IsBoundedFun (Icc (-1) 1) f) {g : ℝ → ℝ} (hg : g ∈ realTrigPoly N) {A : ℝ}
    (h : ∀ j : ℕ, f (Real.cos (j * halfStep N)) = g (j * halfStep N) + (-1) ^ j * A) :
    A ≤ polyError n f := by
  refine le_polyError hb fun p hp M hM => ?_
  have h1 : (fun θ => p.eval (Real.cos θ)) - g ∈ realTrigPoly N :=
    sub_mem (eval_cos_mem_realTrigPoly (hp.trans hN)) hg
  set S := (fun θ => p.eval (Real.cos θ)) - g with hS
  have h2 : ∑ j ∈ Finset.range (2 * (N + 1)), (-1) ^ j * S (j * halfStep N) = 0 := by
    have := sum_neg_one_pow_mul N (mem_realTrigPoly.1 h1)
    exact_mod_cast this
  have h3 (j : ℕ) : A - (-1) ^ j * S (j * halfStep N) =
      (-1) ^ j * (f (Real.cos (j * halfStep N)) - p.eval (Real.cos (j * halfStep N))) := by
    have h4 : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by
      rw [← mul_pow]
      simp
    rw [h, hS, Pi.sub_apply]
    linear_combination (-A) * h4
  have h5 : ∑ j ∈ Finset.range (2 * (N + 1)), (A - (-1) ^ j * S (j * halfStep N)) ≤
      (2 * (N + 1) : ℕ) * M := by
    have h6 := Finset.sum_le_card_nsmul (Finset.range (2 * (N + 1)))
      (fun j => A - (-1) ^ j * S (j * halfStep N)) M fun j _ => ?_
    · rwa [Finset.card_range, nsmul_eq_mul] at h6
    · rw [h3]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hM _ (Real.cos_mem_Icc _)
  rw [Finset.sum_sub_distrib, h2, sub_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- **Bernstein's lethargy theorem.** Let `ε_0, ε_1, …` be positive numbers with `ε_n → 0`. There
is an `f ∈ C[-1, 1]` with `E_n(f) ≥ ε_n` for all `n ≥ 0`. -/
@[book "thm:jkbn-lethargy"]
theorem lethargy {ε : ℕ → ℝ} (hpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧ ∀ n, ε n ≤ polyError n f := by
  -- The least numbers above the `ε n` that do not increase.
  have hbdd (n : ℕ) : BddAbove (range fun j => ε (n + j)) := by
    obtain ⟨M, hM⟩ := hε.bddAbove_range
    refine ⟨M, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hM ⟨_, rfl⟩
  set e : ℕ → ℝ := fun n => ⨆ j, ε (n + j) with he
  have hle (n m : ℕ) (h : n ≤ m) : ε m ≤ e n := by
    have : ε (n + (m - n)) ≤ e n := le_ciSup (hbdd n) (m - n)
    rwa [Nat.add_sub_cancel' h] at this
  have hanti : Antitone e := fun n m h => ciSup_le fun j => hle n _ (h.trans (Nat.le_add_right _ _))
  have he0 (n : ℕ) : 0 ≤ e n := (hpos n).le.trans (hle n n le_rfl)
  have het : Tendsto e atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε (δ / 2) (half_pos hδ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (he0 n)]
    refine lt_of_le_of_lt (ciSup_le fun j => ?_) (half_lt_self hδ)
    have := hN (n + j) (hn.trans (Nat.le_add_right _ _))
    rw [Real.dist_0_eq_abs] at this
    exact (le_abs_self _).trans this.le
  -- The numbers `b 0 = e 0` and `b (k + 1) = e (3 ^ k)`, and the coefficients of the series.
  let b : ℕ → ℝ := fun k => Nat.casesOn k (e 0) fun k => e (3 ^ k)
  have hb1 (k : ℕ) : b (k + 1) = e (3 ^ k) := rfl
  have hbt : Tendsto b atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact het.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hba (k : ℕ) : 0 ≤ b k - b (k + 1) := by
    rcases k with _ | k
    · exact sub_nonneg.2 (hanti (Nat.zero_le _))
    · exact sub_nonneg.2 (hanti (Nat.pow_le_pow_right (by norm_num) k.le_succ))
  have hsum (m : ℕ) : HasSum (fun k => b (k + m) - b (k + m + 1)) (b m) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => hba _]
    have h1 (N : ℕ) : ∑ k ∈ Finset.range N, (b (k + m) - b (k + m + 1)) = b m - b (N + m) := by
      have := Finset.sum_range_sub' (fun k => b (k + m)) N
      simp only [zero_add] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_right_comm]
    simp_rw [h1]
    have h2 := ((tendsto_add_atTop_iff_nat m).2 hbt).const_sub (b m)
    rwa [sub_zero] at h2
  set c : ℕ → ℝ := fun k => b k - b (k + 1) with hc
  have hcs : Summable c := (hsum 0).summable
  set f : ℝ → ℝ := fun x => ∑' k, c k * Real.cos ((3 ^ k : ℕ) * Real.arccos x) with hf
  have hbound (k : ℕ) (x : ℝ) : ‖c k * Real.cos ((3 ^ k : ℕ) * Real.arccos x)‖ ≤ c k := by
    rw [norm_mul, Real.norm_of_nonneg (hba k)]
    exact mul_le_of_le_one_right (hba k) (Real.abs_cos_le_one _)
  have hfc : Continuous f :=
    continuous_tsum (fun k => by fun_prop) hcs hbound
  refine ⟨f, hfc.continuousOn, fun n => ?_⟩
  -- The least `m` with `3 ^ m > n`.
  obtain ⟨m, hm1, hm2⟩ : ∃ m, n < 3 ^ m ∧ ε n ≤ b m := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0, by norm_num, hle 0 0 le_rfl⟩
    · obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (x := n) (y := 3) hn (by norm_num)
      exact ⟨k + 1, h2, (hle _ _ h1).trans_eq (hb1 k).symm⟩
  refine hm2.trans ?_
  have h3m : 3 ^ m - 1 + 1 = 3 ^ m := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
  set N := 3 ^ m - 1 with hN
  have hNc : (N : ℝ) + 1 = 3 ^ m := by exact_mod_cast h3m
  refine le_polyError_of_nodes (N := N) (g := fun θ => ∑ k ∈ Finset.range m,
    c k * Real.cos ((3 ^ k : ℕ) * θ)) (by lia) (isBoundedFun_Icc hfc.continuousOn) ?_ fun j => ?_
  · have h1 : (fun θ => ∑ k ∈ Finset.range m, c k * Real.cos ((3 ^ k : ℕ) * θ)) =
        ∑ k ∈ Finset.range m, c k • fun θ => Real.cos ((3 ^ k : ℕ) * θ) := by
      funext θ
      rw [Finset.sum_apply]
      rfl
    rw [h1]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (mem_realTrigPoly.2 ?_)
    have h2 : 3 ^ k < 3 ^ m := Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.1 hk)
    convert cos_mem_trigPoly (n := N) (k := 3 ^ k) (by lia) using 1
    funext θ
    push_cast
    rfl
  · have h1 (k : ℕ) (hk : m ≤ k) : Real.cos ((3 ^ k : ℕ) * (j * halfStep N)) = (-1) ^ j := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h2 : ((3 ^ (m + i) : ℕ) : ℝ) * (j * halfStep N) = (3 ^ i * j : ℕ) * Real.pi := by
        rw [← mul_halfStep N, hNc]
        push_cast
        ring
      rw [h2, Real.cos_nat_mul_pi, pow_mul, Odd.neg_one_pow (Odd.pow (by decide))]
    have h2 (k : ℕ) : Real.cos ((3 ^ k : ℕ) * Real.arccos (Real.cos (j * halfStep N))) =
        Real.cos ((3 ^ k : ℕ) * (j * halfStep N)) := by
      have h5 := Polynomial.Chebyshev.T_real_cos (Real.arccos (Real.cos (j * halfStep N)))
        (3 ^ k : ℕ)
      rw [Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _),
        Polynomial.Chebyshev.T_real_cos] at h5
      exact_mod_cast h5.symm
    have h3 : Summable fun k => c k * Real.cos ((3 ^ k : ℕ) * (j * halfStep N)) := by
      refine Summable.of_norm_bounded hcs fun k => ?_
      rw [← h2]
      exact hbound k _
    have h4 : HasSum (fun k => c (k + m) * Real.cos ((3 ^ (k + m) : ℕ) * (j * halfStep N)))
        (b m * (-1) ^ j) := by
      refine ((hsum m).mul_right ((-1) ^ j)).congr_fun fun k => ?_
      rw [h1 _ (Nat.le_add_left _ _)]
    simp only [hf]
    simp_rw [h2]
    rw [← h3.sum_add_tsum_nat_add m, h4.tsum_eq, mul_comm (b m)]

end Math3.N23
