/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch08Complete
import Math3.N23.Ch08Measure
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# N23 Chapter 8: Favard's theorem

From the recurrence back to the measure. The eigenvalues of the Jacobi matrix give measures with
finitely many points. The theorem of Prokhorov gives a limit of these measures, and the moments of
even order show that no moment is lost.
-/

namespace Math3.N23

open MeasureTheory Polynomial Set Filter Topology

/-! ## Limits of measures whose moments are constant in the end -/

/-- The number `y`, cut off at `-R` and at `R`. -/
private noncomputable def cutOff (R y : ℝ) : ℝ := max (-R) (min R y)

private theorem abs_cutOff_le {R : ℝ} (hR : 0 < R) (y : ℝ) : |cutOff R y| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_sub_cutOff_le {R : ℝ} (hR : 0 < R) (y : ℝ) :
    |y - cutOff R y| ≤ y ^ 2 / R := by
  have h0 : 0 ≤ y ^ 2 / R := by positivity
  rw [cutOff]
  rcases le_total R y with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hR]
    nlinarith
  · rw [min_eq_right h]
    rcases le_total (-R) y with h1 | h1
    · rw [max_eq_right h1, sub_self, abs_zero]
      exact h0
    · rw [max_eq_left h1, abs_of_nonpos (by linarith), le_div_iff₀ hR]
      nlinarith

private theorem continuous_cutOff (R : ℝ) (f : ℝ[X]) :
    Continuous fun x : ℝ => cutOff R (f.eval x) :=
  continuous_const.max (continuous_const.min f.continuous)

private theorem integrable_cutOff (ν : Measure ℝ) [IsFiniteMeasure ν] {R : ℝ} (hR : 0 < R)
    (f : ℝ[X]) : Integrable (fun x : ℝ => cutOff R (f.eval x)) ν :=
  Integrable.of_bound (continuous_cutOff R f).aestronglyMeasurable R
    (ae_of_all _ fun _ => abs_cutOff_le hR _)

private theorem abs_integral_sub_cutOff_le {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}
    (hR : 0 < R) {f : ℝ[X]} (hf : Integrable (fun x => f.eval x) ν)
    (hf2 : Integrable (fun x => (f ^ 2).eval x) ν) :
    |∫ x, f.eval x ∂ν - ∫ x, cutOff R (f.eval x) ∂ν| ≤ (∫ x, (f ^ 2).eval x ∂ν) / R := by
  rw [← integral_sub hf (integrable_cutOff ν hR f), ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun x => abs_nonneg _) (hf2.div_const R) (ae_of_all _ fun x => ?_))
  change |f.eval x - cutOff R (f.eval x)| ≤ (f ^ 2).eval x / R
  rw [eval_pow]
  exact abs_sub_cutOff_le hR _

private theorem isTight_of_second_moment {S : Set (ProbabilityMeasure ℝ)} {s : ℝ} (hs : 0 ≤ s)
    (hi : ∀ ν ∈ S, Integrable (fun x : ℝ => x ^ 2) (ν : Measure ℝ))
    (h : ∀ ν ∈ S, ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) ≤ s) :
    IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hm : min ε 1 ≠ ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hm0 : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε one_pos).ne' hm
  set δ := (min ε 1).toReal with hδ
  set r := s / δ + 1 with hr
  have hr1 : 1 ≤ r := by
    have : 0 ≤ s / δ := div_nonneg hs hm0.le
    linarith
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall 0 r, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := (ν : Measure ℝ))
    (ae_of_all _ fun x : ℝ => sq_nonneg x) (hi ν hν) (r ^ 2)
  have h2 : (Metric.closedBall (0 : ℝ) r)ᶜ ⊆ {x : ℝ | r ^ 2 ≤ x ^ 2} := by
    intro x hx
    have h3 : r < |x| := by simpa using hx
    change r ^ 2 ≤ x ^ 2
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (by linarith) h3.le 2
  have h4 : (ν : Measure ℝ).real {x : ℝ | r ^ 2 ≤ x ^ 2} ≤ δ := by
    have h5 : s ≤ δ * r ^ 2 := by
      have h6 : s ≤ δ * r := by
        rw [hr, mul_add, mul_div_cancel₀ _ hm0.ne']
        linarith
      nlinarith
    have h7 : r ^ 2 * (ν : Measure ℝ).real {x : ℝ | r ^ 2 ≤ x ^ 2} ≤ r ^ 2 * δ := by
      linarith [h ν hν]
    exact le_of_mul_le_mul_left h7 (by positivity)
  refine (measure_mono h2).trans (le_trans ?_ (min_le_left ε 1))
  rw [← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h4

/-- If the integral of each polynomial is constant in the end along a sequence of probability
measures, then these constants are the integrals for one probability measure. -/
theorem exists_probabilityMeasure_of_eventually_eq {μs : ℕ → ProbabilityMeasure ℝ}
    (hi : ∀ (n : ℕ) (f : ℝ[X]), Integrable (fun x => f.eval x) (μs n : Measure ℝ))
    {s : ℝ[X] → ℝ} (h : ∀ f : ℝ[X], ∀ᶠ n in atTop, ∫ x, f.eval x ∂(μs n : Measure ℝ) = s f) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ f : ℝ[X], Integrable (fun x => f.eval x) (μ : Measure ℝ) ∧
      ∫ x, f.eval x ∂(μ : Measure ℝ) = s f := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h (X ^ 2))
  have hX : ∀ x : ℝ, (X ^ 2 : ℝ[X]).eval x = x ^ 2 := fun x => by rw [eval_pow, eval_X]
  have hs0 : 0 ≤ s (X ^ 2) := by
    rw [← hn₀ n₀ le_rfl]
    exact integral_nonneg fun x => by
      rw [hX]
      exact sq_nonneg x
  have ht : IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) |
      ν ∈ Set.range fun n => μs (n + n₀)} := by
    refine isTight_of_second_moment hs0 ?_ ?_
    · rintro _ ⟨n, rfl⟩
      have := hi (n + n₀) (X ^ 2)
      simp only [hX] at this
      exact this
    · rintro _ ⟨n, rfl⟩
      have := hn₀ (n + n₀) (Nat.le_add_left _ _)
      simp only [hX] at this
      exact this.le
  obtain ⟨μ, -, η, hη, hμ⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (x := fun n => μs (n + n₀)) fun n => subset_closure ⟨n, rfl⟩
  have hη' : Tendsto (fun n => η n + n₀) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (η n) n₀) hη.tendsto_atTop
  have hev : ∀ f : ℝ[X], ∀ᶠ n in atTop, ∫ x, f.eval x ∂(μs (η n + n₀) : Measure ℝ) = s f :=
    fun f => hη'.eventually (h f)
  have hsq : ∀ f : ℝ[X], Integrable (fun x => (f ^ 2).eval x) (μ : Measure ℝ) := by
    intro f
    have hnn : ∀ x, 0 ≤ (f ^ 2).eval x := fun x => by
      rw [eval_pow]
      exact sq_nonneg _
    refine ⟨(f ^ 2).continuous.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μs := fun n => (μs (η n + n₀) : Measure ℝ)) (f ^ 2).continuous hnn
        fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans_lt ?_
    have h1 : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal ((f ^ 2).eval x) ∂(μs (η n + n₀) : Measure ℝ) =
        ENNReal.ofReal (s (f ^ 2)) := by
      filter_upwards [hev (f ^ 2)] with n hn
      rw [← hn, ofReal_integral_eq_lintegral_ofReal (hi _ _) (ae_of_all _ hnn)]
    rw [liminf_congr h1, liminf_const]
    exact ENNReal.ofReal_lt_top
  have hint : ∀ f : ℝ[X], Integrable (fun x => f.eval x) (μ : Measure ℝ) := by
    intro f
    refine ((integrable_const (1 : ℝ)).add (hsq f)).mono' f.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    change |f.eval x| ≤ 1 + (f ^ 2).eval x
    rw [eval_pow, ← sq_abs]
    nlinarith [sq_nonneg (|f.eval x| - 1), abs_nonneg (f.eval x)]
  refine ⟨μ, fun f => ⟨hint f, ?_⟩⟩
  set T := s (f ^ 2) + ∫ x, (f ^ 2).eval x ∂(μ : Measure ℝ) with hT
  have hb : ∀ R : ℝ, 0 < R → |∫ x, f.eval x ∂(μ : Measure ℝ) - s f| ≤ T / R := by
    intro R hR
    have h1 := abs_integral_sub_cutOff_le hR (hint f) (hsq f)
    let g : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => cutOff R (f.eval x))
        (continuous_cutOff R f) R fun x => abs_cutOff_le hR _
    have h2 : Tendsto (fun n => ∫ x, cutOff R (f.eval x) ∂(μs (η n + n₀) : Measure ℝ)) atTop
        (𝓝 (∫ x, cutOff R (f.eval x) ∂(μ : Measure ℝ))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ g
    have h3 : |s f - ∫ x, cutOff R (f.eval x) ∂(μ : Measure ℝ)| ≤ s (f ^ 2) / R := by
      refine le_of_tendsto (h2.const_sub (s f)).abs ?_
      filter_upwards [hev f, hev (f ^ 2)] with n hn hn2
      rw [← hn, ← hn2]
      exact abs_integral_sub_cutOff_le hR (hi _ f) (hi _ (f ^ 2))
    rw [abs_sub_comm] at h3
    rw [hT, add_div]
    have h4 := abs_sub_le (∫ x, f.eval x ∂(μ : Measure ℝ))
      (∫ x, cutOff R (f.eval x) ∂(μ : Measure ℝ)) (s f)
    linarith
  have hlim : Tendsto (fun R : ℝ => T / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h5 : |∫ x, f.eval x ∂(μ : Measure ℝ) - s f| ≤ 0 :=
    ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hb)
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)

/-! ## The polynomials of a recurrence -/

section recurrence

variable {a b : ℕ → ℝ} {P : ℕ → ℝ[X]}

private theorem favard_degree (ha : ∀ n, 0 < a (n + 1)) (h0 : P 0 = 1)
    (hP : ∀ n, C (a (n + 1)) * P (n + 1) = (X - C (b n)) * P n - C (a n) * prevPoly P n) :
    ∀ n, (P n).natDegree = n ∧ 0 < (P n).leadingCoeff := by
  have step : ∀ n, (P n).natDegree = n → 0 < (P n).leadingCoeff →
      (C (a n) * prevPoly P n).natDegree < n + 1 →
      (P (n + 1)).natDegree = n + 1 ∧ 0 < (P (n + 1)).leadingCoeff := by
    intro n hd hl hr
    have hne : P n ≠ 0 := leadingCoeff_ne_zero.1 hl.ne'
    have h1 : ((X - C (b n)) * P n).natDegree = n + 1 := by
      rw [natDegree_mul (X_sub_C_ne_zero _) hne, natDegree_X_sub_C, hd, add_comm]
    have h2 : (C (a n) * prevPoly P n).natDegree < ((X - C (b n)) * P n).natDegree := by rwa [h1]
    constructor
    · rw [← natDegree_C_mul (p := P (n + 1)) (ha n).ne', hP,
        natDegree_sub_eq_left_of_natDegree_lt h2, h1]
    · have h3 := congrArg leadingCoeff (hP n)
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree h2), leadingCoeff_mul, leadingCoeff_mul,
        leadingCoeff_C, leadingCoeff_X_sub_C, one_mul] at h3
      rw [← h3] at hl
      exact pos_of_mul_pos_right hl (ha n).le
  have key : ∀ n, ((P n).natDegree = n ∧ 0 < (P n).leadingCoeff) ∧
      (P (n + 1)).natDegree = n + 1 ∧ 0 < (P (n + 1)).leadingCoeff := by
    intro n
    induction n with
    | zero =>
      have h1 : (P 0).natDegree = 0 ∧ 0 < (P 0).leadingCoeff := by simp [h0]
      exact ⟨h1, step 0 h1.1 h1.2 (by simp [prevPoly])⟩
    | succ n ih =>
      refine ⟨ih.2, step (n + 1) ih.2.1 ih.2.2 ?_⟩
      refine (natDegree_C_mul_le _ _).trans_lt ?_
      change (P n).natDegree < _
      rw [ih.1.1]
      lia
  exact fun n => (key n).1

/-- The integral of a polynomial is its coefficient `c_0` with respect to `p_0, p_1, …`. -/
private theorem integral_sum_eq {ν : Measure ℝ} (h0 : P 0 = 1)
    (hi : ∀ f : ℝ[X], Integrable (fun x => f.eval x) ν) {N : ℕ}
    (ho : ∀ j ≤ N, ∫ x, (P j).eval x * (P 0).eval x ∂ν = if j = 0 then 1 else 0)
    (c : ℕ → ℝ) {n : ℕ} (hn : n ≤ N) :
    ∫ x, (∑ j ∈ Finset.range (n + 1), C (c j) * P j).eval x ∂ν = c 0 := by
  have h1 : ∀ x : ℝ, (∑ j ∈ Finset.range (n + 1), C (c j) * P j).eval x =
      ∑ j ∈ Finset.range (n + 1), c j * (P j).eval x := fun x => by
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by rw [eval_mul, eval_C]
  simp only [h1]
  rw [integral_finsetSum _ fun j _ => (hi (P j)).const_mul (c j)]
  have h2 : ∀ j ∈ Finset.range (n + 1), ∫ x, c j * (P j).eval x ∂ν = if j = 0 then c 0 else 0 := by
    intro j hj
    have h3 := ho j (by have := Finset.mem_range.1 hj; lia)
    rw [h0] at h3
    simp only [eval_one, mul_one] at h3
    rw [integral_const_mul, h3]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', ite_eq_left (by simp)]

/-! ## The measures of the Jacobi matrices -/

private theorem isHermitian_jacobiMatrix (a b : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix a b n).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, jacobiMatrix, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> first | rfl | lia

/-- The entries of an eigenvector of the Jacobi matrix are the values of the polynomials. -/
private theorem eigenvector_eq (ha : ∀ n, 0 < a (n + 1)) (h0 : P 0 = 1)
    (hP : ∀ n, C (a (n + 1)) * P (n + 1) = (X - C (b n)) * P n - C (a n) * prevPoly P n)
    {N : ℕ} {w : ℕ → ℝ} {t : ℝ}
    (hw : (jacobiMatrix a b (N + 1)).mulVec (fun i : Fin (N + 1) => w i) =
      t • fun i : Fin (N + 1) => w i) :
    ∀ j ≤ N, w j = (P j).eval t * w 0 := by
  have hrow : ∀ j, j < N → a (j + 1) * w (j + 1) =
      (t - b j) * w j - if 0 < j then a j * w (j - 1) else 0 := by
    intro j hj
    have h1 := congrFun hw ⟨j, by lia⟩
    rw [jacobiMatrix_mulVec_real, Pi.smul_apply, smul_eq_mul] at h1
    simp only [ite_eq_left (show j + 1 < N + 1 by lia)] at h1
    linarith
  have hev : ∀ j, a (j + 1) * (P (j + 1)).eval t =
      (t - b j) * (P j).eval t - a j * (prevPoly P j).eval t := by
    intro j
    have h1 := congrArg (eval t) (hP j)
    simpa only [eval_mul, eval_sub, eval_C, eval_X] using h1
  have key : ∀ j, (j ≤ N → w j = (P j).eval t * w 0) ∧
      (j + 1 ≤ N → w (j + 1) = (P (j + 1)).eval t * w 0) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ => by rw [h0, eval_one, one_mul], fun h1 => ?_⟩
      refine mul_left_cancel₀ (ha 0).ne' ?_
      rw [hrow 0 (by lia), ← mul_assoc, hev 0, h0]
      simp [prevPoly]
    | succ j ih =>
      refine ⟨ih.2, fun h1 => ?_⟩
      refine mul_left_cancel₀ (ha (j + 1)).ne' ?_
      rw [hrow (j + 1) (by lia), ← mul_assoc, hev (j + 1), ite_eq_left j.succ_pos,
        Nat.add_sub_cancel, ih.2 (by lia), ih.1 (by lia)]
      change _ = (_ - a (j + 1) * (P j).eval t) * w 0
      ring
  exact fun j => (key j).1

/-- An eigenvalue of the Jacobi matrix is at most `B + 2A`. -/
private theorem abs_eigenvalue_le {A B : ℝ} (ha : ∀ n, 0 < a (n + 1)) (hA : ∀ n, a (n + 1) ≤ A)
    (hB : ∀ n, |b n| ≤ B) {N : ℕ} {w : ℕ → ℝ} {t : ℝ}
    (hw : (jacobiMatrix a b (N + 1)).mulVec (fun i : Fin (N + 1) => w i) =
      t • fun i : Fin (N + 1) => w i) (hne : ∃ i : Fin (N + 1), w i ≠ 0) : |t| ≤ B + 2 * A := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i : Fin (N + 1) => |w i|
  obtain ⟨i, hi⟩ := hne
  have hwj : 0 < |w j| := (abs_pos.2 hi).trans_le (hj i)
  have hA0 : 0 < A := (ha 0).trans_le (hA 0)
  have h1 := congrFun hw j
  rw [jacobiMatrix_mulVec_real, Pi.smul_apply, smul_eq_mul] at h1
  have b1 : |b j * w j| ≤ B * |w j| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB j) (abs_nonneg _)
  have b2 : |if (j : ℕ) + 1 < N + 1 then a (j + 1) * w (j + 1) else 0| ≤ A * |w j| := by
    split_ifs with h
    · rw [abs_mul, abs_of_pos (ha j)]
      exact mul_le_mul (hA j) (hj ⟨j + 1, h⟩) (abs_nonneg _) hA0.le
    · rw [abs_zero]
      positivity
  have b3 : |if 0 < (j : ℕ) then a j * w (j - 1) else 0| ≤ A * |w j| := by
    split_ifs with h
    · obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨j - 1, by lia⟩
      have h2 := hj ⟨m, by have := j.2; lia⟩
      have h3 : (j : ℕ) - 1 = m := by lia
      rw [h3, abs_mul]
      refine mul_le_mul ?_ h2 (abs_nonneg _) hA0.le
      rw [hm, abs_of_pos (ha m)]
      exact hA m
    · rw [abs_zero]
      positivity
  have h2 : |t| * |w j| ≤ (B + 2 * A) * |w j| := by
    rw [← abs_mul, ← h1]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_add_le (b j * w j)
      (if (j : ℕ) + 1 < N + 1 then a (j + 1) * w (j + 1) else 0)]
  exact le_of_mul_le_mul_right h2 hwj

/-- The measure `μ_N` with finitely many points that has the first orthonormal polynomials. -/
private theorem exists_finite_measure (ha : ∀ n, 0 < a (n + 1)) (h0 : P 0 = 1)
    (hP : ∀ n, C (a (n + 1)) * P (n + 1) = (X - C (b n)) * P n - C (a n) * prevPoly P n) (N : ℕ) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ f : ℝ[X], Integrable (fun x => f.eval x) (ν : Measure ℝ)) ∧
      (∀ i ≤ N, ∀ j ≤ N, ∫ x, (P i).eval x * (P j).eval x ∂(ν : Measure ℝ) =
        if i = j then 1 else 0) ∧
      ∀ A B : ℝ, (∀ n, a (n + 1) ≤ A) → (∀ n, |b n| ≤ B) → ∀ m : ℕ,
        ∫ x, x ^ m ∂(ν : Measure ℝ) ≤ (B + 2 * A) ^ m := by
  have hH := isHermitian_jacobiMatrix a b (N + 1)
  set U : Fin (N + 1) → Fin (N + 1) → ℝ := fun i k => hH.eigenvectorBasis k i with hU
  set t : Fin (N + 1) → ℝ := hH.eigenvalues with ht
  let w : Fin (N + 1) → ℕ → ℝ := fun k i => if h : i < N + 1 then U ⟨i, h⟩ k else 0
  have hwU : ∀ k (i : Fin (N + 1)), w k i = U i k := fun k i => by
    change (if h : (i : ℕ) < N + 1 then U ⟨i, h⟩ k else 0) = _
    rw [dite_eq_left i.2]
  have heig : ∀ k, (jacobiMatrix a b (N + 1)).mulVec (fun i : Fin (N + 1) => w k i) =
      t k • fun i : Fin (N + 1) => w k i := by
    intro k
    have h1 : (fun i : Fin (N + 1) => w k i) = ⇑(hH.eigenvectorBasis k) := funext fun i => hwU k i
    rw [h1]
    exact hH.mulVec_eigenvectorBasis k
  have horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0 := by
    intro i j
    have h1 := congrFun (congrFun (Unitary.coe_mul_star_self hH.eigenvectorUnitary) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have hval : ∀ k, ∀ j (hj : j ≤ N), U ⟨j, by lia⟩ k = (P j).eval (t k) * w k 0 := by
    intro k j hj
    rw [← eigenvector_eq ha h0 hP (heig k) j hj, ← hwU]
  have hsum1 : ∑ k, w k 0 ^ 2 = 1 := by
    have h1 := horth 0 0
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hwU k 0, sq]
    rfl
  let ν : Measure ℝ := ∑ k, ENNReal.ofReal (w k 0 ^ 2) • Measure.dirac (t k)
  have hint : ∀ f : ℝ → ℝ, Integrable f ν := fun f =>
    integrable_finsetSum_measure.2 fun k _ =>
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have hν : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = ∑ k, w k 0 ^ 2 * f (t k) := by
    intro f
    rw [integral_finsetSum_measure fun k _ =>
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [_root_.sum_apply]
    simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _, hsum1, ENNReal.ofReal_one]⟩
  refine ⟨⟨ν, hprob⟩, fun f => hint _, fun i hi j hj => ?_, fun A B hA hB m => ?_⟩
  · change ∫ x, (P i).eval x * (P j).eval x ∂ν = _
    rw [hν]
    have h1 := horth ⟨i, by lia⟩ ⟨j, by lia⟩
    simp only [Fin.mk.injEq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hval k i hi, hval k j hj]
    ring
  · change ∫ x, x ^ m ∂ν ≤ _
    rw [hν]
    have h1 : ∀ k, w k 0 ^ 2 * t k ^ m ≤ w k 0 ^ 2 * (B + 2 * A) ^ m := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h2 : ∃ i : Fin (N + 1), w k i ≠ 0 := by
        by_contra hc
        push Not at hc
        have h3 : hH.eigenvectorBasis k = 0 := by
          ext i
          have h5 := hc i
          rw [hwU] at h5
          exact h5
        have h4 := hH.eigenvectorBasis.orthonormal.1 k
        rw [h3, norm_zero] at h4
        exact zero_ne_one h4
      have h5 := abs_eigenvalue_le ha hA hB (heig k) h2
      calc t k ^ m ≤ |t k ^ m| := le_abs_self _
        _ = |t k| ^ m := abs_pow _ _
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h5 m
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    rw [← Finset.sum_mul, hsum1, one_mul]

end recurrence

/-! ## Favard's theorem -/

/-- A measure whose even moments grow at most like `L^{2k}` has no mass outside `[-L, L]`. -/
private theorem measure_compl_Icc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν] {L : ℝ} (hL : 0 < L)
    (hi : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) ν) (h : ∀ m : ℕ, ∫ x, x ^ m ∂ν ≤ L ^ m) :
    ν (Icc (-L) L)ᶜ = 0 := by
  have h1 : ∀ r : ℝ, L < r → ν {x : ℝ | r ≤ |x|} = 0 := by
    intro r hr
    have hr0 : 0 < r := hL.trans hr
    have h2 : ∀ k : ℕ, ν.real {x : ℝ | r ≤ |x|} ≤ ((L / r) ^ 2) ^ k := by
      intro k
      have h3 := mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := fun x : ℝ => x ^ (2 * k))
        (ae_of_all _ fun x : ℝ => by
          change 0 ≤ x ^ (2 * k)
          rw [pow_mul]
          positivity) (hi (2 * k)) (r ^ (2 * k))
      have h4 : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ^ (2 * k) ≤ x ^ (2 * k)} := by
        intro x hx
        change r ^ (2 * k) ≤ x ^ (2 * k)
        rw [pow_mul x, ← sq_abs x, ← pow_mul]
        exact pow_le_pow_left₀ hr0.le hx _
      rw [← pow_mul, div_pow, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono h4) (by positivity)).trans
        (h3.trans (h (2 * k)))
    have h5 : (L / r) ^ 2 < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one hr0).2 hr) two_ne_zero
    have h6 : ν.real {x : ℝ | r ≤ |x|} ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h5) h2
    exact (measureReal_eq_zero_iff).1 (le_antisymm h6 measureReal_nonneg)
  have h7 : (Icc (-L) L)ᶜ ⊆ ⋃ n : ℕ, {x : ℝ | L + 1 / ((n : ℝ) + 1) ≤ |x|} := by
    intro x hx
    have h8 : L < |x| := by
      by_contra hc
      exact hx (abs_le.1 (not_lt.1 hc))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h8)
    refine mem_iUnion.2 ⟨n, ?_⟩
    change L + 1 / ((n : ℝ) + 1) ≤ |x|
    linarith
  refine measure_mono_null h7 (measure_iUnion_null fun n => h1 _ ?_)
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **Favard.** Let `b_0, b_1, …` be real and let `a_1, a_2, …` be positive. Let `p_{-1} = 0`,
`p_0 = 1`, and `a_{n+1} p_{n+1}(x) = (x - b_n) p_n(x) - a_n p_{n-1}(x)` for `n ≥ 0`.

1. There is a measure `μ` with finite moments, an infinite support and `μ(ℝ) = 1` such that
   `p_0, p_1, …` are its orthonormal polynomials.
2. If `a_n ≤ A` and `|b_n| ≤ B` for all `n`, then there is only one such measure. Its support is
   contained in `[-L, L]` with `L = B + 2A`. -/
@[book "thm:opol-favard"]
theorem opol_favard {a b : ℕ → ℝ} (ha : ∀ n, 0 < a (n + 1)) {P : ℕ → ℝ[X]} (h0 : P 0 = 1)
    (hP : ∀ n, C (a (n + 1)) * P (n + 1) = (X - C (b n)) * P n - C (a n) * prevPoly P n) :
    (∃ μ : Measure ℝ, IsMomentMeasure μ ∧ μ univ = 1 ∧ IsOrthonormalPolynomials μ P) ∧
    ∀ A B : ℝ, (∀ n, a (n + 1) ≤ A) → (∀ n, |b n| ≤ B) →
      (∃! μ : Measure ℝ, IsMomentMeasure μ ∧ μ univ = 1 ∧ IsOrthonormalPolynomials μ P) ∧
      ∀ μ : Measure ℝ, IsMomentMeasure μ → μ univ = 1 → IsOrthonormalPolynomials μ P →
        μ.support ⊆ Icc (-(B + 2 * A)) (B + 2 * A) := by
  have hdeg := favard_degree ha h0 hP
  have hsum : ∀ f : ℝ[X], ∃ (n : ℕ) (c : ℕ → ℝ), f = ∑ j ∈ Finset.range (n + 1), C (c j) * P j :=
    fun f => ⟨f.natDegree, exists_sum_of_degree_lt
      (fun j _ => ⟨(hdeg j).1, leadingCoeff_ne_zero.1 (hdeg j).2.ne'⟩)
      (degree_lt_of_natDegree f.natDegree.lt_succ_self)⟩
  choose n c hnc using hsum
  choose ν hνi hνo hνb using exists_finite_measure ha h0 hP
  have hνe : ∀ f : ℝ[X], ∀ N, n f ≤ N → ∫ x, f.eval x ∂(ν N : Measure ℝ) = c f 0 := by
    intro f N hN
    conv_lhs => rw [hnc f]
    exact integral_sum_eq h0 (hνi N) (fun j hj => hνo N j hj 0 N.zero_le) (c f) hN
  have hex : ∃ μ : Measure ℝ, IsMomentMeasure μ ∧ μ univ = 1 ∧ IsOrthonormalPolynomials μ P := by
    obtain ⟨μ, hμ⟩ := exists_probabilityMeasure_of_eventually_eq hνi
      (s := fun f => c f 0) fun f => (eventually_ge_atTop (n f)).mono fun N hN => hνe f N hN
    have ho : IsOrthonormalPolynomials (μ : Measure ℝ) P := by
      refine ⟨fun k => (hdeg k).1, fun k => (hdeg k).2, fun i j => ?_⟩
      have h1 := (hμ (P i * P j)).2
      rw [← hνe (P i * P j) (max (n (P i * P j)) (max i j)) (le_max_left _ _)] at h1
      simp only [eval_mul] at h1
      rw [h1]
      exact hνo _ i ((le_max_left i j).trans (le_max_right _ _)) j
        ((le_max_right i j).trans (le_max_right _ _))
    refine ⟨μ, ⟨fun k => ?_, fun hfin => ?_⟩, measure_univ, ho⟩
    · simpa only [eval_pow, eval_X] using (hμ (X ^ k)).1
    · let L : ℝ[X] →ₗ[ℝ] ℝ :=
        { toFun := fun f => ∫ x, f.eval x ∂(μ : Measure ℝ)
          map_add' := fun f g => by
            simp only [eval_add]
            exact integral_add (hμ f).1 (hμ g).1
          map_smul' := fun r f => by
            simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
            exact integral_const_mul r _ }
      have hL : OrthoSeq L P := ⟨ho.1, ho.2, fun i j => by
        rw [← ho.3 i j]
        change ∫ x, (P i * P j).eval x ∂(μ : Measure ℝ) = _
        simp only [eval_mul]⟩
      set q : ℝ[X] := ∏ y ∈ hfin.toFinset, (X - C y) with hq
      have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => X_sub_C_ne_zero y
      have hq1 : ∀ x ∈ (μ : Measure ℝ).support, q.eval x = 0 := by
        intro x hx
        rw [hq, eval_prod]
        refine Finset.prod_eq_zero (hfin.mem_toFinset.2 hx) ?_
        rw [eval_sub, eval_X, eval_C, sub_self]
      have hq2 : ∀ j, L (P j * q) = 0 := by
        intro j
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Measure.support_mem_ae (μ := (μ : Measure ℝ))] with x hx
        rw [eval_mul, hq1 x hx, mul_zero]
        rfl
      refine hq0 ?_
      rw [hL.expansion (degree_lt_of_natDegree q.natDegree.lt_succ_self)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hq2, C_0, zero_mul]
  refine ⟨hex, fun A B hA hB => ?_⟩
  have hL : 0 < B + 2 * A := by
    have h1 := (ha 0).trans_le (hA 0)
    have h2 := (abs_nonneg _).trans (hB 0)
    linarith
  have hmom : ∀ μ : Measure ℝ, IsMomentMeasure μ → IsOrthonormalPolynomials μ P →
      ∀ f : ℝ[X], ∫ x, f.eval x ∂μ = c f 0 := by
    intro μ hμ ho f
    conv_lhs => rw [hnc f]
    exact integral_sum_eq h0 hμ.integrable_eval (fun j _ => ho.3 j 0) (c f) le_rfl
  have hcompl : ∀ μ : Measure ℝ, IsMomentMeasure μ → μ univ = 1 → IsOrthonormalPolynomials μ P →
      μ (Icc (-(B + 2 * A)) (B + 2 * A))ᶜ = 0 := by
    intro μ hμ hμ1 ho
    have : IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
    refine measure_compl_Icc_eq_zero hL hμ.integrable_pow fun m => ?_
    have h1 := hmom μ hμ ho (X ^ m)
    rw [← hνe (X ^ m) _ le_rfl] at h1
    simp only [eval_pow, eval_X] at h1
    rw [h1]
    exact hνb _ A B hA hB m
  refine ⟨?_, fun μ hμ hμ1 ho => Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.2 (hcompl μ hμ hμ1 ho))⟩
  obtain ⟨μ, hμ, hμ1, ho⟩ := hex
  refine ⟨μ, ⟨hμ, hμ1, ho⟩, ?_⟩
  rintro μ' ⟨hμ', hμ1', ho'⟩
  have hf : IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
  have hf' : IsFiniteMeasure μ' := ⟨by rw [hμ1']; exact ENNReal.one_lt_top⟩
  have hexp : ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ (Icc (-(B + 2 * A)) (B + 2 * A))ᶜ = 0 →
      Integrable (fun x : ℝ => Real.exp (1 * |x|)) μ := by
    intro μ _ h
    refine Integrable.of_bound (by fun_prop) (Real.exp (B + 2 * A)) ?_
    have h1 : ∀ᵐ x ∂μ, x ∈ Icc (-(B + 2 * A)) (B + 2 * A) := mem_ae_iff.2 h
    filter_upwards [h1] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact Real.exp_le_exp.2 (abs_le.2 hx)
  refine ext_of_integral_pow_eq one_pos (hexp μ' hf' (hcompl μ' hμ' hμ1' ho'))
    (hexp μ hf (hcompl μ hμ hμ1 ho)) fun m => ?_
  have h1 := (hmom μ' hμ' ho' (X ^ m)).trans (hmom μ hμ ho (X ^ m)).symm
  simpa only [eval_pow, eval_X] using h1

end Math3.N23
