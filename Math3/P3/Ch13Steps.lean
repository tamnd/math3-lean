/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch07Arrays
import Math3.P3.Ch13Paths
import Math3.P3.Ch13Walk

/-!
# P3 Chapter 13: walks with general steps

The steps are independent and identically distributed with the mean `0` and the variance `1`. This
module proves the two facts about their walk that Donsker's invariance principle needs.

* The finite-dimensional laws of the rescaled walk tend to those of Brownian motion.
* The walk does not oscillate much on a short time: an inequality of Ottaviani with the central
  limit theorem.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- A partial sum is measurable for the steps that it uses. -/
theorem brown_partial_measurable {Ω : Type*} (ξ : ℕ → Ω → ℝ) {s : Set ℕ} {t : Finset ℕ}
    (h : ∀ i ∈ t, i ∈ s) :
    Measurable[⨆ i ∈ s, MeasurableSpace.comap (ξ i) inferInstance] fun ω => ∑ i ∈ t, ξ i ω := by
  let _ : MeasurableSpace Ω := ⨆ i ∈ s, MeasurableSpace.comap (ξ i) inferInstance
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  exact (comap_measurable (ξ i)).mono
    (le_biSup (fun i => MeasurableSpace.comap (ξ i) inferInstance) (h i hi)) le_rfl

theorem brown_abs_le_measurable {Ω : Type*} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    (h : Measurable X) (c : ℝ) : MeasurableSet {ω | |X ω| ≤ c} :=
  measurableSet_le (continuous_abs.measurable.comp h) measurable_const

theorem brown_lt_abs_measurable {Ω : Type*} {m : MeasurableSpace Ω} {X : Ω → ℝ}
    (h : Measurable X) (c : ℝ) : MeasurableSet {ω | c < |X ω|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp h)

/-- The event that `r` is the first index with `|S_r| > c`. -/
theorem brown_first_measurable {Ω : Type*} {m : MeasurableSpace Ω} {S : ℕ → Ω → ℝ} {r : ℕ}
    (h : ∀ q ≤ r, Measurable (S q)) (c : ℝ) :
    MeasurableSet {ω | c < |S r ω| ∧ ∀ q < r, |S q ω| ≤ c} := by
  have h2 : MeasurableSet {ω | ∀ q < r, |S q ω| ≤ c} := by
    have e : {ω | ∀ q < r, |S q ω| ≤ c} = ⋂ q ∈ Finset.range r, {ω | |S q ω| ≤ c} := by
      ext ω
      simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun q hq =>
      brown_abs_le_measurable (h q (Finset.mem_range.1 hq).le) c
  exact (brown_lt_abs_measurable (h r le_rfl) c).inter h2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The steps of a general walk: independent and identically distributed with the mean `0` and the
variance `1`. -/
structure BrownSteps (ξ : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Each step is a random variable. -/
  measurable : ∀ k, Measurable (ξ k)
  /-- The steps are independent. -/
  indep : iIndepFun ξ P
  /-- The steps have one law. -/
  law : ∀ k, P.map (ξ k) = P.map (ξ 0)
  /-- The second moment is finite. -/
  memLp : MemLp (ξ 0) 2 P
  /-- The mean is `0`. -/
  mean : ∫ ω, ξ 0 ω ∂P = 0
  /-- The variance is `1`. -/
  var : Var[ξ 0; P] = 1

namespace BrownSteps

variable {ξ : ℕ → Ω → ℝ}

theorem isProbabilityMeasure (h : BrownSteps ξ P) : IsProbabilityMeasure P :=
  h.indep.isProbabilityMeasure

theorem ident (h : BrownSteps ξ P) (k : ℕ) : IdentDistrib (ξ k) (ξ 0) P P :=
  ⟨(h.measurable k).aemeasurable, (h.measurable 0).aemeasurable, h.law k⟩

theorem shift (h : BrownSteps ξ P) (k : ℕ) : BrownSteps (fun i => ξ (k + i)) P where
  measurable _ := h.measurable _
  indep := h.indep.precomp (add_right_injective k)
  law i := (h.law (k + i)).trans (h.law (k + 0)).symm
  memLp := (h.ident (k + 0)).memLp_iff.2 h.memLp
  mean := (h.ident (k + 0)).integral_eq.trans h.mean
  var := (h.ident (k + 0)).variance_eq.trans h.var

theorem chf_step (h : BrownSteps ξ P) (k : ℕ) : chf P (ξ k) = chf P (ξ 0) := by
  rw [chf_eq_charFun (h.measurable k), chf_eq_charFun (h.measurable 0), h.law k]

/-- The characteristic function of a weighted sum of the steps. -/
theorem chf_weighted (h : BrownSteps ξ P) (N : ℕ) (c : ℕ → ℝ) :
    chf P (fun ω => ∑ k ∈ Finset.range N, c k * ξ k ω) 1 =
      ∏ k ∈ Finset.range N, chf P (ξ 0) (c k) := by
  have := h.isProbabilityMeasure
  have hind : iIndepFun (fun (k : Fin N) ω => c k * ξ k ω) P :=
    (h.indep.precomp Fin.val_injective).comp (fun (k : Fin N) (x : ℝ) => c k * x)
      fun k => measurable_const_mul (c k)
  have h1 := chf_sum.2 N (fun (k : Fin N) ω => c k * ξ k ω)
    (fun k => (h.measurable k).const_mul (c k)) hind 1
  have e : (fun ω => ∑ k ∈ Finset.range N, c k * ξ k ω) = fun ω => ∑ k : Fin N, c k * ξ k ω :=
    funext fun ω => Finset.sum_range fun k => c k * ξ k ω
  rw [e, h1, Finset.prod_range fun k => chf P (ξ 0) (c k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← congrFun (h.chf_step k) (c k)]
  unfold chf
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((c k * ξ k ω : ℝ) : ℂ)) =
    Complex.exp (Complex.I * (c k : ℂ) * (ξ k ω : ℂ))
  rw [Complex.ofReal_one, Complex.ofReal_mul, mul_one, mul_assoc]

theorem chf_walk (h : BrownSteps ξ P) (N : ℕ) (t : ℝ) :
    chf P (brownSum ξ N) t = chf P (ξ 0) t ^ N := by
  have := h.isProbabilityMeasure
  have h1 := chf_sum.2 N (fun k : Fin N => ξ k) (fun k => h.measurable k)
    (h.indep.precomp Fin.val_injective) t
  have e : brownSum ξ N = fun ω => ∑ k : Fin N, ξ k ω :=
    funext fun ω => Finset.sum_range fun k => ξ k ω
  rw [e, h1, Finset.prod_congr rfl fun (k : Fin N) _ => congrFun (h.chf_step k) t,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sum of `N` steps in a row has the law of `S_N`. -/
theorem law_block (h : BrownSteps ξ P) (k N : ℕ) :
    P.map (brownSum (fun i => ξ (k + i)) N) = P.map (brownSum ξ N) := by
  have := h.isProbabilityMeasure
  refine chf_uniqueness.2 Ω Ω P P _ _ inferInstance inferInstance
    (brown_sum_measurable (h.shift k).measurable N) (brown_sum_measurable h.measurable N)
    (funext fun t => ?_)
  rw [(h.shift k).chf_walk, h.chf_walk]
  exact congrArg (· ^ N) (congrFun (h.chf_step (k + 0)) t)

theorem real_block (h : BrownSteps ξ P) (k N : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real (brownSum (fun i => ξ (k + i)) N ⁻¹' B) = P.real (brownSum ξ N ⁻¹' B) := by
  rw [← map_measureReal_apply (brown_sum_measurable (h.shift k).measurable N) hB, h.law_block,
    map_measureReal_apply (brown_sum_measurable h.measurable N) hB]

/-- The second moment of `S_N` is `N`. -/
theorem second (h : BrownSteps ξ P) (N : ℕ) :
    Integrable (fun ω => brownSum ξ N ω ^ 2) P ∧ ∫ ω, brownSum ξ N ω ^ 2 ∂P = N := by
  have := h.isProbabilityMeasure
  have h2 : ∀ k, MemLp (ξ k) 2 P := fun k => (h.ident k).memLp_iff.2 h.memLp
  have hS : MemLp (brownSum ξ N) 2 P := memLp_finsetSum _ fun k _ => h2 k
  have h0 : ∫ ω, brownSum ξ N ω ∂P = 0 := by
    have h3 : ∫ ω, brownSum ξ N ω ∂P = ∑ k ∈ Finset.range N, ∫ ω, ξ k ω ∂P :=
      integral_finsetSum _ fun k _ => (h2 k).integrable one_le_two
    rw [h3]
    exact Finset.sum_eq_zero fun k _ => (h.ident k).integral_eq.trans h.mean
  refine ⟨hS.integrable_sq, ?_⟩
  rw [← variance_of_integral_eq_zero hS.aestronglyMeasurable.aemeasurable h0]
  have h4 := lind_variance_sum (P := P) (Y := fun k : Fin N => ξ k) (fun k => h2 k)
    (h.indep.precomp Fin.val_injective)
  have e : brownSum ξ N = fun ω => ∑ k : Fin N, ξ k ω :=
    funext fun ω => Finset.sum_range fun k => ξ k ω
  rw [e, h4, Finset.sum_congr rfl fun (k : Fin N) _ => (h.ident k).variance_eq.trans h.var,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- By Chebyshev's inequality, `P(|S_N| ≤ l) ≥ 1/2` when `N ≤ l² / 2`. -/
theorem half (h : BrownSteps ξ P) {N : ℕ} {l : ℝ} (hl : 0 < l) (hN : (N : ℝ) ≤ l ^ 2 / 2) :
    1 / 2 ≤ P.real {ω | |brownSum ξ N ω| ≤ l} := by
  have := h.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := h.second N
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => brownSum ξ N ω ^ 2)
    (ae_of_all _ fun ω => sq_nonneg _) h1 (l ^ 2)
  rw [h2] at h3
  have h4 := probReal_compl_eq_one_sub (μ := P)
    (brown_abs_le_measurable (brown_sum_measurable h.measurable N) l)
  have h5 : P.real {ω | |brownSum ξ N ω| ≤ l}ᶜ ≤ P.real {ω | l ^ 2 ≤ brownSum ξ N ω ^ 2} := by
    refine measureReal_mono fun ω hω => ?_
    have h6 : l < |brownSum ξ N ω| := not_le.1 hω
    change l ^ 2 ≤ brownSum ξ N ω ^ 2
    rw [← sq_abs (brownSum ξ N ω)]
    exact pow_le_pow_left₀ hl.le h6.le 2
  have h7 : l ^ 2 * P.real {ω | l ^ 2 ≤ brownSum ξ N ω ^ 2} ≤ l ^ 2 * (1 / 2) := by linarith
  have h8 := le_of_mul_le_mul_left h7 (by positivity)
  linarith

/-- The steps before `r` and the steps from `r` on are independent. -/
theorem indep_past (h : BrownSteps ξ P) (r : ℕ) :
    Indep (⨆ i ∈ Iio r, MeasurableSpace.comap (ξ i) inferInstance)
      (⨆ i ∈ Ici r, MeasurableSpace.comap (ξ i) inferInstance) P :=
  indep_iSup_of_disjoint (fun i => (h.measurable i).comap_le) h.indep.iIndep
    (Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 (Set.mem_Ici.1 h2) (Set.mem_Iio.1 h1))

/-- **Ottaviani's inequality.** If `N ≤ l² / 2`, then
`P(max_{r ≤ N} |S_r| > 2l) ≤ 2 P(|S_N| > l)`. -/
theorem ottaviani (h : BrownSteps ξ P) {N : ℕ} {l : ℝ} (hl : 0 < l)
    (hN : (N : ℝ) ≤ l ^ 2 / 2) :
    P.real {ω | ∃ r ≤ N, 2 * l < |brownSum ξ r ω|} ≤
      2 * P.real {ω | l < |brownSum ξ N ω|} := by
  have := h.isProbabilityMeasure
  let A : ℕ → Set Ω := fun r =>
    {ω | 2 * l < |brownSum ξ r ω| ∧ ∀ q < r, |brownSum ξ q ω| ≤ 2 * l}
  have hS := brown_sum_measurable h.measurable
  have hAm : ∀ r, MeasurableSet (A r) := fun r => brown_first_measurable (fun q _ => hS q) _
  have hT : MeasurableSet {ω | l < |brownSum ξ N ω|} := brown_lt_abs_measurable (hS N) l
  have hstep : ∀ r ∈ Finset.range (N + 1),
      P.real (A r) ≤ 2 * P.real (A r ∩ {ω | l < |brownSum ξ N ω|}) := by
    intro r hr
    have hrN : r ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have hA : MeasurableSet[⨆ i ∈ Iio r, MeasurableSpace.comap (ξ i) inferInstance] (A r) :=
      brown_first_measurable (fun q hq => brown_partial_measurable ξ fun i hi =>
        (Finset.mem_range.1 hi).trans_le hq) _
    have hG : MeasurableSet[⨆ i ∈ Ici r, MeasurableSpace.comap (ξ i) inferInstance]
        {ω | |∑ i ∈ Finset.Ico r N, ξ i ω| ≤ l} :=
      brown_abs_le_measurable (brown_partial_measurable ξ fun i hi => (Finset.mem_Ico.1 hi).1) l
    have h1 := (Indep_iff _ _ P).1 (h.indep_past r) _ _ hA hG
    have h2 : P.real (A r ∩ {ω | |∑ i ∈ Finset.Ico r N, ξ i ω| ≤ l}) =
        P.real (A r) * P.real {ω | |∑ i ∈ Finset.Ico r N, ξ i ω| ≤ l} := by
      rw [measureReal_def, h1, ENNReal.toReal_mul]
      rfl
    have h3 : 1 / 2 ≤ P.real {ω | |∑ i ∈ Finset.Ico r N, ξ i ω| ≤ l} := by
      have e : ∀ ω, ∑ i ∈ Finset.Ico r N, ξ i ω = brownSum (fun i => ξ (r + i)) (N - r) ω :=
        fun ω => Finset.sum_Ico_eq_sum_range _ _ _
      simp only [e]
      refine (h.shift r).half hl (le_trans ?_ hN)
      exact Nat.cast_le.2 (Nat.sub_le N r)
    have h4 : P.real (A r ∩ {ω | |∑ i ∈ Finset.Ico r N, ξ i ω| ≤ l}) ≤
        P.real (A r ∩ {ω | l < |brownSum ξ N ω|}) := by
      refine measureReal_mono ?_
      rintro ω ⟨h5, h6⟩
      refine ⟨h5, ?_⟩
      have h7 : |∑ i ∈ Finset.Ico r N, ξ i ω| ≤ l := h6
      rw [Finset.sum_Ico_eq_sub (fun i => ξ i ω) hrN] at h7
      have h8 : |brownSum ξ N ω - brownSum ξ r ω| ≤ l := h7
      have h9 := abs_sub_abs_le_abs_sub (brownSum ξ r ω) (brownSum ξ N ω)
      rw [abs_sub_comm] at h9
      change l < |brownSum ξ N ω|
      linarith [h5.1]
    have h5 : P.real (A r) * (1 / 2) ≤
        P.real (A r) * P.real {ω | |∑ i ∈ Finset.Ico r N, ξ i ω| ≤ l} :=
      mul_le_mul_of_nonneg_left h3 measureReal_nonneg
    linarith
  have hcov : {ω | ∃ r ≤ N, 2 * l < |brownSum ξ r ω|} ⊆ ⋃ r ∈ Finset.range (N + 1), A r := by
    classical
    rintro ω ⟨r, hr, h1⟩
    have hex : ∃ r, 2 * l < |brownSum ξ r ω| := ⟨r, h1⟩
    exact Set.mem_iUnion₂.2 ⟨Nat.find hex,
      Finset.mem_range.2 ((Nat.find_min' hex h1).trans_lt (Nat.lt_succ_of_le hr)),
      Nat.find_spec hex, fun q hq => not_lt.1 (Nat.find_min hex hq)⟩
  have hdis : PairwiseDisjoint (↑(Finset.range (N + 1)))
      fun r => A r ∩ {ω | l < |brownSum ξ N ω|} := by
    intro r _ q _ hrq
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hrq with h3 | h3
    · exact absurd h1.1.1 (not_lt.2 (h2.1.2 r h3))
    · exact absurd h2.1.1 (not_lt.2 (h1.1.2 q h3))
  calc P.real {ω | ∃ r ≤ N, 2 * l < |brownSum ξ r ω|}
      ≤ P.real (⋃ r ∈ Finset.range (N + 1), A r) :=
        measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ r ∈ Finset.range (N + 1), P.real (A r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.range (N + 1), 2 * P.real (A r ∩ {ω | l < |brownSum ξ N ω|}) :=
        Finset.sum_le_sum hstep
    _ = 2 * P.real (⋃ r ∈ Finset.range (N + 1), A r ∩ {ω | l < |brownSum ξ N ω|}) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hdis fun r _ => (hAm r).inter hT]
    _ ≤ 2 * P.real {ω | l < |brownSum ξ N ω|} :=
        mul_le_mul_of_nonneg_left
          (measureReal_mono (Set.iUnion₂_subset fun r _ => Set.inter_subset_right)) zero_le_two

end BrownSteps

/-- `P(|Z| ≥ a) ≤ 3 / a⁴` for a standard normal `Z`. -/
theorem brown_normal_tail {a : ℝ} (ha : 0 < a) :
    cdf (gaussianReal 0 1) (-a) + (1 - cdf (gaussianReal 0 1) a) ≤ 3 / a ^ 4 := by
  rw [cdf_eq_real, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic]
  have hd : Disjoint (Iic (-a)) (Iic a)ᶜ := Set.disjoint_left.2 fun x h1 h2 =>
    h2 ((mem_Iic.1 h1).trans (by linarith))
  rw [← measureReal_union hd measurableSet_Iic.compl]
  have h1 : (gaussianReal 0 1).real (Iic (-a) ∪ (Iic a)ᶜ) ≤
      (gaussianReal 0 1).real {x | a ^ 4 ≤ x ^ 4} := by
    refine measureReal_mono fun x hx => ?_
    change a ^ 4 ≤ x ^ 4
    rw [← (show Even 4 by decide).pow_abs x]
    refine pow_le_pow_left₀ ha.le ?_ 4
    rcases hx with hx | hx
    · exact (le_neg.1 (mem_Iic.1 hx)).trans (neg_le_abs x)
    · exact (not_le.1 hx).le.trans (le_abs_self x)
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1) (f := fun x : ℝ => x ^ 4)
    (ae_of_all _ fun x => by positivity) (brown_gaussian_pow_integrable 1 4) (a ^ 4)
  rw [brown_gaussian_fourth, NNReal.coe_one, one_pow, mul_one] at h2
  refine h1.trans ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h2

namespace BrownSteps

variable {ξ : ℕ → Ω → ℝ}

/-- For large `N`, `P(|S_N| > a √N) ≤ 4 / a⁴`, by the central limit theorem. -/
theorem tail (h : BrownSteps ξ P) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, P.real {ω | a * √N < |brownSum ξ N ω|} ≤ 4 / a ^ 4 := by
  have := h.isProbabilityMeasure
  have h1 := (chf_central_limit (Q := P) h.measurable h.indep h.law (m := 0) (σ := 1) one_pos
    h.memLp h.mean (by rw [h.var, one_pow]) (P' := gaussianReal 0 1) (Z := id) measurable_id
    Measure.map_id).2
  have h2 := (h1.tendsto_at (-a)).add ((h1.tendsto_at a).const_sub 1)
  have h3 : cdf (gaussianReal 0 1) (-a) + (1 - cdf (gaussianReal 0 1) a) < 4 / a ^ 4 :=
    (brown_normal_tail ha).trans_lt
      (div_lt_div_of_pos_right (by norm_num) (by positivity))
  filter_upwards [h2.eventually_lt_const h3, eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
  have hS := brown_sum_measurable h.measurable n
  have e : ∀ ω, (∑ k ∈ Finset.range n, ξ k ω - n * 0) / (1 * √n) = brownSum ξ n ω / √n :=
    fun ω => by rw [mul_zero, sub_zero, one_mul]; rfl
  simp only [e] at hn
  have hm : MeasurableSet {ω | brownSum ξ n ω / √n ≤ a} :=
    measurableSet_le (hS.div_const _) measurable_const
  rw [← probReal_compl_eq_one_sub hm] at hn
  refine le_trans ?_ hn.le
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  have h4 : a * √n < |brownSum ξ n ω| := hω
  rcases lt_abs.1 h4 with h5 | h5
  · refine Or.inr fun h6 => ?_
    have h7 : brownSum ξ n ω / √n ≤ a := h6
    rw [div_le_iff₀ hs] at h7
    linarith
  · refine Or.inl ?_
    change brownSum ξ n ω / √n ≤ -a
    rw [div_le_iff₀ hs]
    linarith

omit [MeasurableSpace Ω] in
theorem block_eq (ξ : ℕ → Ω → ℝ) (k r : ℕ) (ω : Ω) :
    brownSum ξ (k + r) ω - brownSum ξ k ω = brownSum (fun i => ξ (k + i)) r ω := by
  unfold brownSum
  rw [Finset.sum_range_add, add_sub_cancel_left]

/-- **The walk does not oscillate much on a short time.** For large `n`, the walk leaves
`S_k ± δ √n` within `n / m + 2` steps with a probability of the order `1 / m²`. -/
theorem osc (h : BrownSteps ξ P) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 24 / δ ^ 2 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ k, P.real {ω | ∃ r ≤ ⌊(n : ℝ) / m⌋₊ + 2,
      δ * √n < |brownSum ξ (k + r) ω - brownSum ξ k ω|} ≤ 1152 / (δ ^ 4 * (m : ℝ) ^ 2) := by
  have := h.isProbabilityMeasure
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have ha2 : √(δ ^ 2 * m / 12) ^ 2 = δ ^ 2 * m / 12 := Real.sq_sqrt (by positivity)
  have ha : 0 < √(δ ^ 2 * m / 12) := Real.sqrt_pos.2 (by positivity)
  set a : ℝ := √(δ ^ 2 * m / 12)
  have hR : Tendsto (fun n : ℕ => ⌊(n : ℝ) / m⌋₊ + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ 2)
      (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hm0))
  filter_upwards [hR.eventually (h.tail ha), eventually_ge_atTop m, eventually_gt_atTop 0]
    with n hn hnm hn0 k
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0'.le
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0'
  have h1m : 1 ≤ (n : ℝ) / m := (one_le_div hm0).2 (Nat.cast_le.2 hnm)
  have hRle : ((⌊(n : ℝ) / m⌋₊ + 2 : ℕ) : ℝ) ≤ 3 * (n / m) := by
    have h2 := Nat.floor_le (show 0 ≤ (n : ℝ) / m by positivity)
    push_cast
    linarith
  set R : ℕ := ⌊(n : ℝ) / m⌋₊ + 2
  have hl : 0 < δ * √n / 2 := by positivity
  have hl2 : (δ * √n / 2) ^ 2 = δ ^ 2 * n / 4 := by
    rw [div_pow, mul_pow, hsq]
    norm_num
  have h24 : 24 ≤ (m : ℝ) * δ ^ 2 := (div_le_iff₀ (by positivity)).1 hm
  have hRl : (R : ℝ) ≤ (δ * √n / 2) ^ 2 / 2 := by
    refine hRle.trans ?_
    have h2 : (n : ℝ) / m * 24 ≤ n / m * (m * δ ^ 2) :=
      mul_le_mul_of_nonneg_left h24 (by positivity)
    have h3 : (n : ℝ) / m * (m * δ ^ 2) = n * δ ^ 2 := by
      field_simp
    rw [hl2]
    linarith
  have h1 := (h.shift k).ottaviani hl hRl
  have e2 : 2 * (δ * √n / 2) = δ * √n := by ring
  rw [e2] at h1
  simp only [block_eq]
  refine h1.trans ?_
  have h2 : P.real {ω | δ * √n / 2 < |brownSum (fun i => ξ (k + i)) R ω|} =
      P.real {ω | δ * √n / 2 < |brownSum ξ R ω|} :=
    h.real_block k R (B := {x | δ * √n / 2 < |x|})
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have h3 : a * √R ≤ δ * √n / 2 := by
    refine (sq_le_sq₀ (by positivity) hl.le).1 ?_
    rw [mul_pow, ha2, Real.sq_sqrt (Nat.cast_nonneg R), hl2]
    have h4 : δ ^ 2 * m / 12 * (R : ℝ) ≤ δ ^ 2 * m / 12 * (3 * (n / m)) :=
      mul_le_mul_of_nonneg_left hRle (by positivity)
    refine h4.trans (le_of_eq ?_)
    field_simp
    norm_num
  have h4 : P.real {ω | δ * √n / 2 < |brownSum ξ R ω|} ≤ 4 / a ^ 4 :=
    (measureReal_mono fun ω hω => lt_of_le_of_lt h3 hω).trans hn
  have h5 : 2 * (4 / a ^ 4) = 1152 / (δ ^ 4 * (m : ℝ) ^ 2) := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
    field_simp
    norm_num
  rw [h2]
  linarith

/-- The characteristic function of a step is near to `e^{-t²/2}` at small `t`. -/
theorem step_gap (h : BrownSteps ξ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ →
      ‖chf P (ξ 0) t - ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ ε * t ^ 2 := by
  have := h.isProbabilityMeasure
  have hsq : ∫ ω, ξ 0 ω ^ 2 ∂P = 1 ^ 2 := by
    rw [← variance_of_integral_eq_zero (h.measurable 0).aemeasurable h.mean, h.var, one_pow]
  have h1 := (chf_second_order (h.measurable 0) (σ := 1) h.memLp.integrable_sq h.mean hsq).1.def
    (half_pos hε)
  obtain ⟨d, hd, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (d / 2) (min 1 ε), by positivity, fun t ht => ?_⟩
  have t1 : |t| ≤ d / 2 := ht.trans (min_le_left _ _)
  have t2 : |t| ≤ 1 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t3 : |t| ≤ ε := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have t4 : t ^ 2 ≤ |t| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg t) t2
  have h3 := h2 (y := t) (by rw [Real.dist_eq, sub_zero]; linarith)
  have h4 : |Real.exp (-(t ^ 2 / 2)) - (1 - t ^ 2 / 2)| ≤ ε / 2 * t ^ 2 := by
    have h5 : |-(t ^ 2 / 2)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have h6 := Real.abs_exp_sub_one_sub_id_le h5
    have e : Real.exp (-(t ^ 2 / 2)) - 1 - -(t ^ 2 / 2) =
        Real.exp (-(t ^ 2 / 2)) - (1 - t ^ 2 / 2) := by ring
    rw [e] at h6
    refine h6.trans ?_
    have h7 : t ^ 2 * t ^ 2 ≤ ε * t ^ 2 :=
      mul_le_mul_of_nonneg_right (t4.trans t3) (sq_nonneg t)
    nlinarith [sq_nonneg (t ^ 2)]
  have e1 : ‖t ^ 2‖ = t ^ 2 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  rw [e1] at h3
  have e2 : chf P (ξ 0) t - ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) =
      (chf P (ξ 0) t - (1 - ((1 : ℝ) : ℂ) ^ 2 * t ^ 2 / 2)) -
        ((Real.exp (-(t ^ 2 / 2)) - (1 - t ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- **The finite-dimensional limits of the walk with general steps.** -/
theorem fdd (h : BrownSteps ξ P) {m : ℕ} (t : Fin m → ℝ≥0) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : LindGaussianVector P' Z 0 (brownMinMatrix t)) :
    wconvInLaw (fun _ : ℕ => P) (fun n ω => WithLp.toLp 2 fun i => brownWalk ξ n (t i) ω)
      P' Z := by
  have := h.isProbabilityMeasure
  have hW : ∀ n, Measurable fun ω =>
      (WithLp.toLp 2 fun i => brownWalk ξ n (t i) ω : EuclideanSpace ℝ (Fin m)) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i => brown_walk_measurable h.measurable n (t i))
  refine ((chf_cramer_wold hW hZ.measurable).out 1 3).2 fun u => ?_
  have e1 : ∀ n, chfVec P (fun ω => WithLp.toLp 2 fun i => brownWalk ξ n (t i) ω) u =
      ∏ k ∈ Finset.range (brownHorizon t n), chf P (ξ 0) (brownWeight t u.ofLp n k) := by
    intro n
    have h1 := chf_linear_form P (fun ω => WithLp.toLp 2 fun i => brownWalk ξ n (t i) ω) u 1
    rw [one_smul] at h1
    rw [← h1, ← h.chf_weighted]
    exact congrArg (fun f => chf P f 1) (funext fun ω => brown_walk_form ξ t u.ofLp n ω)
  have e2 : chfVec P' Z u =
      ((Real.exp (-((u.ofLp ⬝ᵥ Matrix.mulVec (brownMinMatrix t) u.ofLp) / 2)) : ℝ) : ℂ) := by
    rw [hZ.chf_eq, Complex.ofReal_exp]
    congr 1
    have h1 : u.ofLp ⬝ᵥ (0 : EuclideanSpace ℝ (Fin m)).ofLp = 0 := dotProduct_zero _
    rw [h1]
    push_cast
    ring
  rw [e2]
  have hV := brown_weight_sq_tendsto t u.ofLp
  set L : ℝ := u.ofLp ⬝ᵥ Matrix.mulVec (brownMinMatrix t) u.ofLp
  have h1 : Tendsto (fun n => ((Real.exp (-((∑ k ∈ Finset.range (brownHorizon t n),
      brownWeight t u.ofLp n k ^ 2) / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-(L / 2)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      (hV.div_const 2).neg)
  refine tendsto_of_tendsto_of_dist h1 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hL : 0 < |L| + 1 := by positivity
  obtain ⟨δ, hδ, hg⟩ := h.step_gap (ε := ε / (2 * (|L| + 1))) (by positivity)
  have hc : Tendsto (fun n : ℕ => (∑ i, |u.ofLp i|) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hL1 : L < |L| + 1 := (le_abs_self L).trans_lt (lt_add_one _)
  filter_upwards [hc.eventually_le_const hδ, hV.eventually_lt_const hL1] with n h5 h6
  have e3 : ((Real.exp (-((∑ k ∈ Finset.range (brownHorizon t n),
      brownWeight t u.ofLp n k ^ 2) / 2)) : ℝ) : ℂ) =
      ∏ k ∈ Finset.range (brownHorizon t n),
        ((Real.exp (-(brownWeight t u.ofLp n k ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_div]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, e1, dist_comm, dist_eq_norm, e3]
  have h7 := chf_prod_gap (Finset.range (brownHorizon t n))
    (a := fun k => chf P (ξ 0) (brownWeight t u.ofLp n k))
    (b := fun k => ((Real.exp (-(brownWeight t u.ofLp n k ^ 2 / 2)) : ℝ) : ℂ))
    (fun k _ => (chf_basic (P := P) (h.measurable 0)).1.2 _) fun k _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h8 : ∑ k ∈ Finset.range (brownHorizon t n),
      ‖chf P (ξ 0) (brownWeight t u.ofLp n k) -
        ((Real.exp (-(brownWeight t u.ofLp n k ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      ε / (2 * (|L| + 1)) * ∑ k ∈ Finset.range (brownHorizon t n),
        brownWeight t u.ofLp n k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hg _ ((brown_weight_abs_le t u.ofLp n k).trans h5)
  have h9 : ε / (2 * (|L| + 1)) * ∑ k ∈ Finset.range (brownHorizon t n),
      brownWeight t u.ofLp n k ^ 2 ≤ ε / (2 * (|L| + 1)) * (|L| + 1) :=
    mul_le_mul_of_nonneg_left h6.le (by positivity)
  have h10 : ε / (2 * (|L| + 1)) * (|L| + 1) = ε / 2 := by
    field_simp
  linarith

end BrownSteps

/-- The values of a Brownian motion at given times are a Gaussian vector with the matrix
`min(t_i, t_j)`. -/
theorem brown_gaussian_grid [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : BrownLaws B P)
    {d : ℕ} (t : Fin d → ℝ≥0) :
    LindGaussianVector P (fun ω => WithLp.toLp 2 fun i => B (t i) ω) 0 (brownMinMatrix t) := by
  obtain ⟨m, S, h⟩ := hB.gaussian d t
  obtain ⟨h1, h2⟩ := lind_gaussian_moments h
  have em : m = 0 := by
    ext i
    exact (h1 i).symm.trans (hB.mean (t i))
  have eS : S = brownMinMatrix t := by
    ext i j
    exact (h2 i j).symm.trans (hB.cov (t i) (t j))
  subst em
  subst eS
  exact h

end Math3.P3
