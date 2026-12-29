/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Math3.N23.Ch03Summability

/-!
# N23 Chapter 3: more summability methods

Steinhaus's theorem, the Borel sum of the geometric series, the Euler transform of an alternating
series, and the means with a cutoff function.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory
open scoped Nat

/-! ## Steinhaus's theorem -/

/-- *Steinhaus's theorem.* For each regular matrix `A` there is a sequence of zeros and ones that
the method of `A` does not sum. The proof uses Baire's theorem on the compact space of the
sequences. -/
@[book "thm:smby-steinhaus"]
theorem smby_steinhaus {A : ℕ → ℕ → ℂ} (hA : (matrixMethod A).IsRegular) :
    ∃ s : ℕ → ℂ, (∀ n, s n = 0 ∨ s n = 1) ∧ ∀ l : ℂ, ¬ (matrixMethod A).Sums s l := by
  by_contra hno
  obtain ⟨⟨C, hC⟩, -, -⟩ := (smby_silverman_toeplitz A).1 hA
  set v : (ℕ → Bool) → ℕ → ℂ := fun x k => if x k then 1 else 0 with hv
  have hv01 (x : ℕ → Bool) (k : ℕ) : v x k = 0 ∨ v x k = 1 := by
    simp only [hv]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hvn (x : ℕ → Bool) (k : ℕ) : ‖v x k‖ ≤ 1 := by
    rcases hv01 x k with h | h <;> rw [h] <;> simp
  have hall (x : ℕ → Bool) : ∃ l, (matrixMethod A).Sums (v x) l := by
    by_contra h
    exact hno ⟨v x, hv01 x, fun l hl => h ⟨l, hl⟩⟩
  set T : ℕ → (ℕ → Bool) → ℂ := fun n x => ∑' k, A n k * v x k with hT
  have hle (n : ℕ) (x : ℕ → Bool) (k : ℕ) : ‖A n k * v x k‖ ≤ ‖A n k‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hvn x k)
  have hlim {x : ℕ → Bool} {l : ℂ} (h : (matrixMethod A).Sums (v x) l) :
      Tendsto (fun n => T n x) atTop (𝓝 l) := by
    obtain ⟨t, ht, hl⟩ := h
    refine hl.congr fun n => tendsto_nhds_unique (ht n) ?_
    exact (Summable.of_norm_bounded (hC n).1 (hle n x)).hasSum.tendsto_sum_nat
  have hTc (n : ℕ) : Continuous (T n) := by
    refine continuous_tsum (fun k => ?_) (hC n).1 (fun k x => hle n x k)
    exact continuous_const.mul
      ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else 0)).comp
        (continuous_apply k))
  set F : ℕ → Set (ℕ → Bool) := fun N =>
    {x | ∀ n m, N ≤ n → N ≤ m → ‖T n x - T m x‖ ≤ 1 / 4} with hF
  have hFc (N : ℕ) : IsClosed (F N) := by
    simp only [hF, ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le ((hTc n).sub (hTc m)).norm continuous_const
  have hFu : ⋃ N, F N = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨l, hl⟩ := hall x
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hlim hl).cauchySeq (1 / 4) (by norm_num)
    refine ⟨N, fun n m hn hm => ?_⟩
    rw [← dist_eq_norm]
    exact (hN n hn m hm).le
  obtain ⟨N, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hFc hFu
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 isOpen_interior x₀ hx₀
  have hmem (y : ℕ → Bool) (hy : ∀ k ∈ I, y k = x₀ k) : y ∈ F N := by
    refine interior_subset (hI fun k hk => ?_)
    rw [hy k hk]
    exact (hu k hk).2
  have hev : ∀ᶠ k in atTop, k ∉ I := by
    filter_upwards [eventually_gt_atTop (I.sup id)] with k hk h
    exact absurd (Finset.le_sup (f := id) h) (not_le.2 hk)
  classical
  set y : ℕ → Bool := fun k => if k ∈ I then x₀ k else false with hy
  set z : ℕ → ℕ → Bool := fun K k => if k ∈ I then x₀ k else decide (K ≤ k) with hz
  have hyF : y ∈ F N := hmem y fun k hk => ite_eq_left hk
  have hzF (K : ℕ) : z K ∈ F N := hmem (z K) fun k hk => ite_eq_left hk
  have hy0 : Tendsto (v y) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    simp [hv, hy, hk]
  have hz1 (K : ℕ) : Tendsto (v (z K)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev, eventually_ge_atTop K] with k hk hK
    simp [hv, hz, hk, hK]
  have h1 : ‖T N y - 0‖ ≤ 1 / 4 := by
    refine le_of_tendsto (tendsto_const_nhds.sub (hlim (hA _ _ hy0))).norm ?_
    filter_upwards [eventually_ge_atTop N] with n hn using hyF N n le_rfl hn
  have h2 (K : ℕ) : ‖T N (z K) - 1‖ ≤ 1 / 4 := by
    refine le_of_tendsto (tendsto_const_nhds.sub (hlim (hA _ _ (hz1 K)))).norm ?_
    filter_upwards [eventually_ge_atTop N] with n hn using hzF K N n le_rfl hn
  have h3 : Tendsto z atTop (𝓝 y) := by
    refine tendsto_pi_nhds.2 fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with K hK
    simp [hy, hz, not_le.2 hK]
  have h4 : ‖T N y - 1‖ ≤ 1 / 4 :=
    le_of_tendsto (((hTc N).tendsto y).comp h3 |>.sub_const 1).norm (Eventually.of_forall h2)
  have h5 : ‖(1 : ℂ)‖ ≤ ‖T N y - 0‖ + ‖T N y - 1‖ := by
    have := norm_sub_le (T N y - 0) (T N y - 1)
    rwa [show T N y - 0 - (T N y - 1) = 1 by ring] at this
  rw [norm_one] at h5
  linarith

/-! ## The Borel sum of the geometric series -/

theorem hasSum_pow_mul_div_factorial (z : ℂ) (t : ℝ) :
    HasSum (fun n : ℕ => z ^ n * ((t : ℂ) ^ n / n !)) (Complex.exp (z * t)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (z * t)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun n => ?_
  rw [mul_pow, mul_div_assoc]

/-- If `e ^ (c T)` has a limit as `T → ∞` and `c ≠ 0`, then `Re c < 0`. -/
theorem re_neg_of_tendsto_exp {c l : ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun T : ℝ => Complex.exp (c * T)) atTop (𝓝 l)) : c.re < 0 := by
  by_contra hre
  have hre' : 0 ≤ c.re := not_lt.1 hre
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  set w : ℂ := c * ((‖c‖⁻¹ : ℝ) : ℂ) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hc'.le), mul_inv_cancel₀ hc'.ne']
  have h1 : Tendsto (fun n : ℕ => Complex.exp w ^ n) atTop (𝓝 l) := by
    have h2 : Tendsto (fun n : ℕ => ‖c‖⁻¹ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (inv_pos.2 hc')
    refine (h.comp h2).congr fun n => ?_
    rw [Function.comp_apply, ← Complex.exp_nat_mul, hw]
    congr 1
    push_cast
    ring
  have h2 : 1 ≤ ‖Complex.exp w‖ := by
    rw [Complex.norm_exp, hw, Complex.re_mul_ofReal]
    exact Real.one_le_exp (mul_nonneg hre' (inv_nonneg.2 hc'.le))
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (eq_one_of_tendsto_pow h2 h1)
  have h3 : |(n : ℝ)| * (2 * Real.pi) = 1 := by
    rw [← hwn, hn, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]
  have h4 : n ≠ 0 := by
    rintro rfl
    simp at h3
  have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h4
  nlinarith [Real.two_le_pi]

theorem tendsto_exp_mul_of_re_neg {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun T : ℝ => Complex.exp (c * T)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun T : ℝ => c.re * T) atTop atBot := tendsto_id.const_mul_atTop_of_neg hc
  refine (Real.tendsto_exp_atBot.comp h1).congr fun T => ?_
  rw [Function.comp_apply, Complex.norm_exp, Complex.re_mul_ofReal]

theorem not_tendsto_ofReal_atTop (b s : ℂ) :
    ¬ Tendsto (fun T : ℝ => (T : ℂ) + b) atTop (𝓝 s) := fun h => by
  have h1 := (Complex.continuous_re.tendsto s).comp h
  refine not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_add_const_right atTop b.re tendsto_id) s.re (h1.congr fun T => ?_)
  simp

theorem re_sub_one_neg {z : ℂ} : (z - 1).re < 0 ↔ z.re < 1 := by
  rw [Complex.sub_re, Complex.one_re, sub_neg]

/-- The integral of Borel for the geometric series. -/
theorem integral_borel_geometric {z : ℂ} (hz : z ≠ 1) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (Real.exp (-t) : ℂ) * borelFun (fun n => z ^ n) t =
      (Complex.exp ((z - 1) * T) - 1) / (z - 1) := by
  have h := integral_exp_mul_complex (a := 0) (b := T) (sub_ne_zero.2 hz)
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change (Real.exp (-t) : ℂ) * borelFun (fun n => z ^ n) t = Complex.exp ((z - 1) * t)
  rw [borelFun, (hasSum_pow_mul_div_factorial z t).tsum_eq, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The series `S(t)` of the partial sums of the geometric series, for `z ≠ 1`. -/
theorem hasSum_partialSum_geometric {z : ℂ} (hz : z ≠ 1) (t : ℝ) :
    HasSum (fun n : ℕ => partialSum (fun k => z ^ k) n * ((t : ℂ) ^ n / n !))
      ((Complex.exp t - z * Complex.exp (z * t)) / (1 - z)) := by
  have h1 := hasSum_pow_mul_div_factorial 1 t
  have h2 := (hasSum_pow_mul_div_factorial z t).mul_left z
  rw [one_mul] at h1
  refine ((h1.sub h2).div_const (1 - z)).congr_fun fun n => ?_
  rw [partialSum_geometric hz, one_pow]
  ring

theorem hasSum_partialSum_one (t : ℝ) :
    HasSum (fun n : ℕ => partialSum (fun k => (1 : ℂ) ^ k) n * ((t : ℂ) ^ n / n !))
      ((t + 1) * Complex.exp t) := by
  have h1 := hasSum_pow_mul_div_factorial 1 t
  rw [one_mul] at h1
  have h2 : HasSum (fun n : ℕ => (n : ℂ) * ((t : ℂ) ^ n / n !)) (t * Complex.exp t) := by
    have h3 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * ((t : ℂ) ^ (n + 1) / (n + 1)!))
        (t * Complex.exp t) := by
      refine (h1.mul_left (t : ℂ)).congr_fun fun n => ?_
      have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have h4 := (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℂ) * ((t : ℂ) ^ n / n !)) 1).1 h3
    simpa using h4
  rw [add_mul]
  refine (h2.add (h1.mul_left 1)).congr_fun fun n => ?_
  simp [partialSum]
  ring

/-- *The Borel sum of the geometric series.* Let `z ∈ ℂ`. The series `∑ z ^ n` is Borel summable
exactly if `Re z < 1`, and then its Borel sum is `1 / (1 - z)`. The exponential form sums it for the
same `z`: the series `S(t) = ∑ s_n t ^ n / n!` of the partial sums `s_n` converges for all `t`, and
`e ^ (-T) S(T)` has a limit as `T → ∞` exactly if `Re z < 1`. The limit is `1 / (1 - z)`. -/
@[book "prop:smby-borel-geometric"]
theorem smby_borel_geometric (z s : ℂ) :
    (HasBorelSum (fun n => z ^ n) s ↔ z.re < 1 ∧ s = 1 / (1 - z)) ∧
    (∀ t : ℝ, Summable fun n : ℕ => partialSum (fun k => z ^ k) n * ((t : ℂ) ^ n / n !)) ∧
    (Tendsto (fun T : ℝ => (Real.exp (-T) : ℂ) * borelFun (partialSum fun n => z ^ n) T) atTop
      (𝓝 s) ↔ z.re < 1 ∧ s = 1 / (1 - z)) := by
  have hsum (t : ℝ) (_ : 0 ≤ t) : Summable fun n : ℕ => z ^ n * ((t : ℂ) ^ n / n !) :=
    (hasSum_pow_mul_div_factorial z t).summable
  rcases eq_or_ne z 1 with rfl | hz
  · have hre : ¬ ((1 : ℂ).re < 1 ∧ s = 1 / (1 - 1)) := fun h => by simp at h
    refine ⟨iff_of_false (fun h => ?_) hre, fun t => (hasSum_partialSum_one t).summable,
      iff_of_false (fun h => ?_) hre⟩
    · refine not_tendsto_ofReal_atTop 0 s (h.2.congr fun T => ?_)
      have e : ∀ t ∈ uIcc (0 : ℝ) T,
          (Real.exp (-t) : ℂ) * borelFun (fun n => (1 : ℂ) ^ n) t = 1 := fun t _ => by
        rw [borelFun, (hasSum_pow_mul_div_factorial 1 t).tsum_eq, Complex.ofReal_exp,
          ← Complex.exp_add]
        push_cast
        rw [one_mul, neg_add_cancel, Complex.exp_zero]
      rw [intervalIntegral.integral_congr e]
      simp
    · refine not_tendsto_ofReal_atTop 1 s (h.congr fun T => ?_)
      rw [borelFun, (hasSum_partialSum_one T).tsum_eq, Complex.ofReal_exp, mul_left_comm,
        ← Complex.exp_add]
      push_cast
      rw [neg_add_cancel, Complex.exp_zero, mul_one]
  · have hc : z - 1 ≠ 0 := sub_ne_zero.2 hz
    have hc' : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
    have hE (T : ℝ) : (Real.exp (-T) : ℂ) * borelFun (partialSum fun n => z ^ n) T =
        (1 - z * Complex.exp ((z - 1) * T)) / (1 - z) := by
      rw [borelFun, (hasSum_partialSum_geometric hz T).tsum_eq, Complex.ofReal_exp, mul_div_assoc',
        mul_sub, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
      push_cast
      rw [neg_add_cancel, Complex.exp_zero, show -(T : ℂ) + z * T = (z - 1) * T by ring]
    refine ⟨⟨fun h => ?_, fun h => ⟨hsum, ?_⟩⟩,
      fun t => (hasSum_partialSum_geometric hz t).summable, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := h.2
      simp only [integral_borel_geometric hz] at h1
      have h2 : Tendsto (fun T : ℝ => Complex.exp ((z - 1) * T)) atTop (𝓝 (s * (z - 1) + 1)) := by
        refine ((h1.mul_const (z - 1)).add_const 1).congr fun T => ?_
        rw [div_mul_cancel₀ _ hc, sub_add_cancel]
      have h3 := re_neg_of_tendsto_exp hc h2
      refine ⟨re_sub_one_neg.1 h3, ?_⟩
      have h4 := tendsto_nhds_unique h2 (tendsto_exp_mul_of_re_neg h3)
      rw [eq_div_iff hc']
      linear_combination -h4
    · simp only [integral_borel_geometric hz]
      have h1 := ((tendsto_exp_mul_of_re_neg (re_sub_one_neg.2 h.1)).sub_const 1).div_const (z - 1)
      have e : s = (0 - 1) / (z - 1) := by
        rw [h.2, div_eq_div_iff hc' hc]
        ring
      rwa [e]
    · simp only [hE] at h
      have h3 : (z - 1).re < 0 := by
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · refine re_neg_of_tendsto_exp (l := (1 - s * (1 - z)) / z) hc ?_
          refine (((h.mul_const (1 - z)).const_sub 1).div_const z).congr fun T => ?_
          rw [div_mul_cancel₀ _ hc']
          field_simp
          ring
      refine ⟨re_sub_one_neg.1 h3, tendsto_nhds_unique h ?_⟩
      have h1 := (((tendsto_exp_mul_of_re_neg h3).const_mul z).const_sub 1).div_const (1 - z)
      rwa [mul_zero, sub_zero] at h1
    · simp only [hE]
      have h1 := (((tendsto_exp_mul_of_re_neg (re_sub_one_neg.2 h.1)).const_mul z).const_sub
        1).div_const (1 - z)
      rwa [mul_zero, sub_zero, ← h.2] at h1

/-! ## The Euler transform of an alternating series -/

/-- `1 / (1 + x) - ∑_{m < n} (1 - x) ^ m / 2 ^ (m + 1) = ((1 - x) / 2) ^ n / (1 + x)`. -/
theorem one_div_one_add_sub_sum {x : ℝ} (hx : 1 + x ≠ 0) (n : ℕ) :
    1 / (1 + x) - ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) * (1 - x) ^ m =
      ((1 - x) / 2) ^ n / (1 + x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, div_pow, div_pow, div_pow, one_pow]
    field_simp
    ring

/-- A continuous function times an integrable function is integrable on `(0, 1)`. -/
theorem integrableOn_mul_of_continuousOn {w : ℝ → ℝ} (hi : IntegrableOn w (Ioo 0 1)) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 1)) : IntegrableOn (fun x => g x * w x) (Ioo 0 1) := by
  have hi' : IntegrableOn w (Icc 0 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).2 hi
  exact (hi'.continuousOn_mul hg isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem continuousOn_pow_div_one_add (g : ℝ → ℝ) (hg : Continuous g) :
    ContinuousOn (fun x : ℝ => g x / (1 + x)) (Icc 0 1) := by
  have h : ContinuousOn (g / fun x : ℝ => 1 + x) (Icc 0 1) :=
    hg.continuousOn.div (by fun_prop) fun x hx => (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
  exact h

/-- The sums of `(-1) ^ k a_k` tend to `∫_0^1 w(x) / (1 + x) dx`. -/
theorem tendsto_sum_alternating_moments {w : ℝ → ℝ} (hw : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ w x)
    (hi : IntegrableOn w (Ioo 0 1)) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (-1) ^ k * ∫ x in Ioo (0 : ℝ) 1, x ^ k * w x) atTop
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, 1 / (1 + x) * w x)) := by
  have h1 (n : ℕ) : ∑ k ∈ Finset.range n, (-1) ^ k * ∫ x in Ioo (0 : ℝ) 1, x ^ k * w x =
      ∫ x in Ioo (0 : ℝ) 1, (∑ k ∈ Finset.range n, (-x) ^ k) * w x := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ => integrableOn_mul_of_continuousOn hi (fun x => (-x) ^ k)
      (by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (-1) ^ k * (x ^ k * w x) = (-x) ^ k * w x
    rw [neg_pow x k, mul_assoc]
  simp only [h1]
  refine tendsto_integral_of_dominated_convergence
    (F := fun n x => (∑ k ∈ Finset.range n, (-x) ^ k) * w x) (f := fun x => 1 / (1 + x) * w x)
    (fun x => 2 * w x) (fun n => (integrableOn_mul_of_continuousOn hi _
      (continuousOn_finsetSum _ fun k _ => by fun_prop)).aestronglyMeasurable)
    (hi.const_mul 2) (fun n => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hw x hx)]
    refine mul_le_mul_of_nonneg_right ?_ (hw x hx)
    have h2 : (∑ k ∈ Finset.range n, (-x) ^ k) = (1 - (-x) ^ n) / (1 + x) := by
      have h3 : (1 + x) ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne'
      rw [eq_div_iff h3, mul_comm]
      have := mul_neg_geom_sum (-x) n
      rwa [sub_neg_eq_add] at this
    have h4 : |(-x) ^ n| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_pos hx.1]
      exact pow_le_one₀ hx.1.le hx.2.le
    have h5 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    rw [h2, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h5.le, div_le_iff₀ h5]
    have h6 := abs_le.1 h4
    rw [abs_le]
    constructor <;> linarith [hx.1]
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
    have h2 : ‖-x‖ < 1 := by
      rw [norm_neg, Real.norm_of_nonneg hx.1.le]
      exact hx.2
    have h3 := (hasSum_geometric_of_norm_lt_one h2).tendsto_sum_nat.mul_const (w x)
    rwa [sub_neg_eq_add, ← one_div] at h3

/-- The difference of the integral and the sum `E_n` of its first moments. -/
theorem integral_sub_sum_moments {w : ℝ → ℝ} (hi : IntegrableOn w (Ioo 0 1)) (n : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, 1 / (1 + x) * w x) - ∑ m ∈ Finset.range n,
      (1 / 2 : ℝ) ^ (m + 1) * ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ m * w x =
      ∫ x in Ioo (0 : ℝ) 1, ((1 - x) / 2) ^ n / (1 + x) * w x := by
  have hI := integrableOn_mul_of_continuousOn hi
  have hc1 := continuousOn_pow_div_one_add (fun _ => 1) continuous_const
  have h3 : ∑ m ∈ Finset.range n,
      (1 / 2 : ℝ) ^ (m + 1) * ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ m * w x =
      ∫ x in Ioo (0 : ℝ) 1,
        (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) * (1 - x) ^ m) * w x := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun m _ =>
      hI (fun x => (1 / 2 : ℝ) ^ (m + 1) * (1 - x) ^ m) (by fun_prop)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => (mul_assoc _ _ _).symm)
  rw [h3, ← integral_sub (hI (fun x => 1 / (1 + x)) hc1)
    (hI (fun x => ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) * (1 - x) ^ m)
      (continuousOn_finsetSum _ fun k _ => by fun_prop))]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h4 : (0 : ℝ) < 1 + x := by linarith [hx.1]
  change 1 / (1 + x) * w x -
    (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) * (1 - x) ^ m) * w x = _
  rw [← sub_mul, one_div_one_add_sub_sum h4.ne']

/-- *The Euler transform of an alternating series.* Let `w ≥ 0` be integrable on `(0, 1)`, and let
`a_k = ∫_0^1 x ^ k w(x) dx`. Then `∑ (-1) ^ k a_k` converges. With its sum `s`, the differences
`δ_m = ∑_{k = 0}^m (-1) ^ k binom(m, k) a_k` and `E_n = ∑_{m < n} 2 ^ (-m - 1) δ_m`, we have
`0 ≤ s - E_n ≤ a_0 / 2 ^ n` for all `n ≥ 0`. The number `E_n` uses only `a_0, …, a_{n - 1}`, as one
sees from its formula. -/
@[book "thm:smby-euler-acceleration"]
theorem smby_euler_acceleration {w : ℝ → ℝ} (hw : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ w x)
    (hi : IntegrableOn w (Ioo 0 1)) :
    ∃ s : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n,
        (-1) ^ k * ∫ x in Ioo (0 : ℝ) 1, x ^ k * w x) atTop (𝓝 s) ∧
      ∀ n : ℕ,
        0 ≤ s - ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (m + 1),
          (-1) ^ k * (m.choose k : ℝ) * ∫ x in Ioo (0 : ℝ) 1, x ^ k * w x ∧
        s - ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (m + 1),
          (-1) ^ k * (m.choose k : ℝ) * (∫ x in Ioo (0 : ℝ) 1, x ^ k * w x) ≤
            (∫ x in Ioo (0 : ℝ) 1, x ^ 0 * w x) / 2 ^ n := by
  have hI := integrableOn_mul_of_continuousOn hi
  have hpow (k : ℕ) : IntegrableOn (fun x => x ^ k * w x) (Ioo 0 1) :=
    hI (fun x => x ^ k) (by fun_prop)
  refine ⟨∫ x in Ioo (0 : ℝ) 1, 1 / (1 + x) * w x, tendsto_sum_alternating_moments hw hi,
    fun n => ?_⟩
  have h1 (m : ℕ) : ∑ k ∈ Finset.range (m + 1),
      (-1) ^ k * (m.choose k : ℝ) * ∫ x in Ioo (0 : ℝ) 1, x ^ k * w x =
      ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ m * w x := by
    have h2 (x : ℝ) : (1 - x) ^ m * w x =
        ∑ k ∈ Finset.range (m + 1), (-1) ^ k * (m.choose k : ℝ) * (x ^ k * w x) := by
      rw [show 1 - x = -x + 1 by ring, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, neg_pow x k]
      ring
    simp only [h2]
    rw [integral_finsetSum _ fun k _ => (hpow k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  have hc2 := continuousOn_pow_div_one_add (fun x => ((1 - x) / 2) ^ n) (by fun_prop)
  simp only [h1]
  rw [integral_sub_sum_moments hi n]
  constructor
  · refine setIntegral_nonneg measurableSet_Ioo fun x hx => mul_nonneg ?_ (hw x hx)
    have h4 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h5 : (0 : ℝ) < 1 - x := by linarith [hx.2]
    positivity
  · rw [← integral_div]
    refine setIntegral_mono_on (hI _ hc2) ((hpow 0).div_const _) measurableSet_Ioo fun x hx => ?_
    have h4 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h5 : (0 : ℝ) < 1 - x := by linarith [hx.2]
    have h6 : ((1 - x) / 2) ^ n / (1 + x) ≤ (1 / 2) ^ n :=
      (div_le_self (by positivity) (by linarith [hx.1])).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [hx.1]) n)
    calc ((1 - x) / 2) ^ n / (1 + x) * w x ≤ (1 / 2) ^ n * w x :=
          mul_le_mul_of_nonneg_right h6 (hw x hx)
      _ = x ^ 0 * w x / 2 ^ n := by
          rw [one_div, inv_pow, pow_zero, one_mul, div_eq_inv_mul]

/-! ## Means with a cutoff function -/

/-- Summation by parts for a series with the factors `p n`. -/
theorem sum_mul_eq_sum_partial (a p : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, a n * p n = (∑ n ∈ Finset.range N, a n) * p N +
      ∑ n ∈ Finset.range N, (p n - p (n + 1)) * ∑ k ∈ Finset.range (n + 1), a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => (p n - p (n + 1)) * _),
      Finset.sum_range_succ a N]
    ring

/-- *Means with a cutoff function.* Let `η : [0, ∞) → ℝ` have bounded variation, let it be
continuous at `0` with `η(0) = 1`, and let `η(t) → 0` as `t → ∞`. If `∑ a_n` converges with the sum
`s`, then `∑_{n ≥ 0} a_n η(n ε)` converges for each `ε > 0`, and its sum `t(ε)` tends to `s` as
`ε → 0+`. The convergence of both series is that of the partial sums. -/
@[book "thm:smby-cutoff-regular"]
theorem smby_cutoff_regular {η : ℝ → ℝ} (hV : BoundedVariationOn η (Ici 0))
    (hc : ContinuousWithinAt η (Ici 0) 0) (h0 : η 0 = 1) (hlim : Tendsto η atTop (𝓝 0))
    {a : ℕ → ℂ} {s : ℂ} (ha : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 s)) :
    ∃ t : ℝ → ℂ, (∀ ε : ℝ, 0 < ε → Tendsto (fun N => ∑ n ∈ Finset.range N,
      a n * (η (n * ε) : ℂ)) atTop (𝓝 (t ε))) ∧ Tendsto t (𝓝[>] 0) (𝓝 s) := by
  set d : ℝ → ℕ → ℝ := fun ε n => η (n * |ε|) - η ((n + 1 : ℕ) * |ε|) with hd
  set w : ℝ → ℕ → ℂ := fun ε n => (d ε n : ℂ) with hw
  have hb (ε : ℝ) (N : ℕ) : ∑ n ∈ Finset.range N, ‖w ε n‖ ≤ (eVariationOn η (Ici 0)).toReal := by
    have h1 := eVariationOn.sum_le (f := η) (s := Ici 0) (n := N) (u := fun n : ℕ => n * |ε|)
      (fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) (abs_nonneg ε))
      fun i => mul_nonneg (Nat.cast_nonneg i) (abs_nonneg ε)
    simp only [edist_dist] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => dist_nonneg,
      ENNReal.ofReal_le_iff_le_toReal hV] at h1
    refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) h1
    rw [hw, hd, Complex.norm_real, dist_comm, Real.dist_eq, Real.norm_eq_abs]
  have hs (ε : ℝ) : Summable fun n => ‖w ε n‖ :=
    summable_of_sum_range_le (fun n => norm_nonneg _) (hb ε)
  have hle (ε : ℝ) : ∑' n, ‖w ε n‖ ≤ (eVariationOn η (Ici 0)).toReal :=
    Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) (hb ε)
  have hη {ε : ℝ} (hε : 0 < ε) : Tendsto (fun N : ℕ => (η (N * |ε|) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) * |ε|) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hε.ne')
    exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp (hlim.comp h1)
  have hrow {ε : ℝ} (hε : 0 < ε) : ∑' n, w ε n = 1 := by
    have h1 := (hs ε).of_norm.hasSum.tendsto_sum_nat
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun N : ℕ => (η ((0 : ℕ) * |ε|) : ℂ) - (η (N * |ε|) : ℂ)) atTop
        (𝓝 1) := by
      have h3 := (hη hε).const_sub (η ((0 : ℕ) * |ε|) : ℂ)
      have h4 : (η ((0 : ℕ) * |ε|) : ℂ) - 0 = 1 := by
        rw [sub_zero, Nat.cast_zero, zero_mul, h0, Complex.ofReal_one]
      rwa [h4] at h3
    refine h2.congr fun N => ?_
    rw [← Finset.sum_range_sub' (fun n : ℕ => (η (n * |ε|) : ℂ)) N]
    exact Finset.sum_congr rfl fun n _ => (Complex.ofReal_sub _ _).symm
  have hcol (k : ℕ) : Tendsto (fun ε : ℝ => η (k * |ε|)) (𝓝[>] 0) (𝓝 1) := by
    rw [← h0]
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun ε =>
      mul_nonneg (Nat.cast_nonneg k) (abs_nonneg ε)⟩)
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have ha1 : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 s) :=
    (tendsto_add_atTop_iff_nat 1).2 ha
  obtain ⟨B, hB⟩ := ha1.norm.bddAbove_range
  have hsum (ε : ℝ) : Summable fun n => w ε n * ∑ k ∈ Finset.range (n + 1), a k := by
    refine Summable.of_norm_bounded ((hs ε).mul_right B) fun n => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (norm_nonneg _)
  refine ⟨fun ε => ∑' n, w ε n * ∑ k ∈ Finset.range (n + 1), a k, fun ε hε => ?_, ?_⟩
  · have h1 := (ha.mul (hη hε)).add (hsum ε).hasSum.tendsto_sum_nat
    rw [mul_zero, zero_add] at h1
    refine h1.congr fun N => ?_
    have h2 := sum_mul_eq_sum_partial a (fun n : ℕ => (η (n * |ε|) : ℂ)) N
    simp only [← Complex.ofReal_sub] at h2
    rw [abs_of_pos hε] at h2 ⊢
    rw [h2]
    simp only [hw, hd, abs_of_pos hε]
  · refine tendsto_tsum_mul_of_rows hs hle (fun k => ?_) ?_ ha1
    · have h1 := (hcol k).sub (hcol (k + 1))
      rw [sub_self] at h1
      exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε using (hrow hε).symm

end Math3.N23
