/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Math3.P3.Ch08RateFunctions

/-!
# P3 Chapter 8: Lundberg's inequality

This module states and proves Lundberg's inequality for the ruin probability in the
Cramér-Lundberg model of Chapter 8 of the volume P3.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

section Ruin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The capital `U(t) = u + ct - ∑_{j ≤ N(t)} Y_j` of the Cramér-Lundberg model. The claims are
`Y 0, Y 1, …`, the times between the claims are `T 0, T 1, …`, and the claim `Y j` counts at the
time `t` when `T 0 + ⋯ + T j ≤ t`. -/
noncomputable def ldevCapital (T Y : ℕ → Ω → ℝ) (u c t : ℝ) (ω : Ω) : ℝ :=
  u + c * t - ∑' j, if ∑ i ∈ Finset.range (j + 1), T i ω ≤ t then Y j ω else 0

/-- The event of ruin: the capital is negative at some time `t ≥ 0`. -/
def ldevRuin (T Y : ℕ → Ω → ℝ) (u c : ℝ) : Set Ω :=
  {ω | ∃ t, 0 ≤ t ∧ ldevCapital T Y u c t ω < 0}

/-- The walk with the steps `Z_j = Y_j - cT_j`. -/
def ldevWalk (T Y : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, (Y j ω - c * T j ω)

omit [MeasurableSpace Ω] in
/-- Ruin can occur only at a claim, so the walk goes above `u`. -/
theorem ldev_ruin_walk {T Y : ℕ → Ω → ℝ} {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) {ω : Ω}
    (hT : ∀ j, 0 ≤ T j ω) (h : ω ∈ ldevRuin T Y u c) : ∃ n, u < ldevWalk T Y c n ω := by
  classical
  obtain ⟨t, ht, hU⟩ := h
  have hct : 0 ≤ u + c * t := add_nonneg hu (mul_nonneg hc ht)
  set y : ℕ → ℝ := fun j => if ∑ i ∈ Finset.range (j + 1), T i ω ≤ t then Y j ω else 0 with hy
  have hU' : u + c * t < ∑' j, y j := by
    have h1 : u + c * t - ∑' j, y j < 0 := hU
    linarith
  have hs : Summable y := by
    by_contra hcon
    rw [tsum_eq_zero_of_not_summable hcon] at hU'
    exact absurd hU' (not_lt.2 hct)
  have hex : ∃ n, u + c * t < ∑ j ∈ Finset.range n, y j :=
    (hs.hasSum.tendsto_sum_nat.eventually_const_lt hU').exists
  have hn := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ u + c * t < ∑ j ∈ Finset.range m, y j := fun m hm =>
    Nat.find_min hex hm
  set n := Nat.find hex
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Finset.range_zero, Finset.sum_empty] at hn
    exact absurd hn (not_lt.2 hct)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hm] at hn hmin
    have h1 := hmin m (Nat.lt_succ_self m)
    have h2 : ∑ i ∈ Finset.range (m + 1), T i ω ≤ t := by
      by_contra hcon
      have h3 : y m = 0 := ite_eq_right hcon
      rw [Finset.sum_range_succ, h3, add_zero] at hn
      exact h1 hn
    have h4 : ∀ j ∈ Finset.range (m + 1), y j = Y j ω := fun j hj => by
      have h5 : ∑ i ∈ Finset.range (j + 1), T i ω ≤ t :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))
          fun i _ _ => hT i).trans h2
      exact ite_eq_left h5
    refine ⟨m + 1, ?_⟩
    have h6 : ldevWalk T Y c (m + 1) ω =
        ∑ j ∈ Finset.range (m + 1), Y j ω - c * ∑ i ∈ Finset.range (m + 1), T i ω := by
      rw [ldevWalk, Finset.sum_sub_distrib, Finset.mul_sum]
    have h7 : u + c * t < ∑ j ∈ Finset.range (m + 1), Y j ω := by
      rw [← Finset.sum_congr rfl h4]
      exact hn
    rw [h6]
    linarith [mul_le_mul_of_nonneg_left h2 hc]

/-- The σ-algebra of the first `n` claims and the first `n` times. -/
@[instance_reducible]
def ldevPast (T Y : ℕ → Ω → ℝ) (s : Set (ℕ ⊕ ℕ)) : MeasurableSpace Ω :=
  ⨆ i ∈ s, MeasurableSpace.comap (Sum.elim T Y i) inferInstance

/-- The indices of the first `n` claims and times. -/
def ldevIdx (n : ℕ) : Set (ℕ ⊕ ℕ) :=
  {i | Sum.elim id id i < n}

omit [MeasurableSpace Ω] in
theorem ldevPast_measurable (T Y : ℕ → Ω → ℝ) {s : Set (ℕ ⊕ ℕ)} {i : ℕ ⊕ ℕ} (hi : i ∈ s) :
    Measurable[ldevPast T Y s] (Sum.elim T Y i) :=
  (comap_measurable (Sum.elim T Y i)).mono
    (le_iSup₂ (f := fun (i : ℕ ⊕ ℕ) (_ : i ∈ s) =>
      MeasurableSpace.comap (Sum.elim T Y i) inferInstance) i hi) le_rfl

omit [MeasurableSpace Ω] in
theorem ldevWalk_measurable (T Y : ℕ → Ω → ℝ) (c : ℝ) {k n : ℕ} (hk : k ≤ n) :
    Measurable[ldevPast T Y (ldevIdx n)] (ldevWalk T Y c k) := by
  refine Finset.measurable_sum _ fun j hj => ?_
  have h1 : j < n := (Finset.mem_range.1 hj).trans_le hk
  have h2 : Measurable[ldevPast T Y (ldevIdx n)] (Y j) :=
    ldevPast_measurable T Y (i := Sum.inr j) h1
  have h3 : Measurable[ldevPast T Y (ldevIdx n)] (T j) :=
    ldevPast_measurable T Y (i := Sum.inl j) h1
  exact h2.sub (h3.const_mul c)

/-- One step of the walk is independent of the past, and `E[e^{RZ}] = 1`. -/
theorem ldev_ruin_step {T Y : ℕ → Ω → ℝ} (hT : ∀ j, Measurable (T j))
    (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun (Sum.elim T Y) P) {R c : ℝ} {n : ℕ}
    (h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) ∂P = 1) {G : Ω → ℝ≥0∞}
    (hG : Measurable[ldevPast T Y (ldevIdx n)] G) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) ∂P = ∫⁻ ω, G ω ∂P := by
  have hle : ∀ i, MeasurableSpace.comap (Sum.elim T Y i) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := fun i => by
    rcases i with j | j
    · exact (hT j).comap_le
    · exact (hY j).comap_le
  have hd : Disjoint (ldevIdx n) {Sum.inl n, Sum.inr n} := by
    refine Set.disjoint_left.2 fun i hi h2 => ?_
    rcases h2 with rfl | h2
    · exact lt_irrefl n hi
    · rw [mem_singleton_iff] at h2
      rw [h2] at hi
      exact lt_irrefl n hi
  have h2 : Indep (ldevPast T Y (ldevIdx n)) (ldevPast T Y {Sum.inl n, Sum.inr n}) P :=
    indep_iSup_of_disjoint hle hind.iIndep hd
  have h3 : Measurable[ldevPast T Y {Sum.inl n, Sum.inr n}] (Y n) :=
    ldevPast_measurable T Y (i := Sum.inr n) (Or.inr rfl)
  have h4 : Measurable[ldevPast T Y {Sum.inl n, Sum.inr n}] (T n) :=
    ldevPast_measurable T Y (i := Sum.inl n) (Or.inl rfl)
  have h5 : Measurable[ldevPast T Y {Sum.inl n, Sum.inr n}]
      fun ω => ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((h3.sub (h4.const_mul c)).const_mul R))
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (iSup₂_le fun i _ => hle i) (iSup₂_le fun i _ => hle i) h2 hG h5, h1, mul_one]

/-- The walk goes above `u` within `n` steps with a probability of at most `e^{-Ru}`. -/
theorem ldev_walk_max_le [IsProbabilityMeasure P] {T Y : ℕ → Ω → ℝ} (hT : ∀ j, Measurable (T j))
    (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun (Sum.elim T Y) P) {R c u : ℝ} (hR : 0 < R)
    (hu : 0 ≤ u)
    (h1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) ∂P = 1) (n : ℕ) :
    P {ω | ∃ k ≤ n, u < ldevWalk T Y c k ω} ≤ ENNReal.ofReal (Real.exp (-(R * u))) := by
  set B : ℕ → Set Ω := fun n => {ω | ∃ k ≤ n, u < ldevWalk T Y c k ω} with hB
  set M : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp (R * ldevWalk T Y c n ω)) with hM
  have hle : ∀ s, ldevPast T Y s ≤ (inferInstance : MeasurableSpace Ω) := fun s =>
    iSup₂_le fun i _ => by
      rcases i with j | j
      · exact (hT j).comap_le
      · exact (hY j).comap_le
  have hBm : ∀ n, MeasurableSet[ldevPast T Y (ldevIdx n)] (B n) := fun n => by
    have h2 : B n = ⋃ k ∈ Iic n, ldevWalk T Y c k ⁻¹' Ioi u := by
      ext ω
      simp [hB]
    rw [h2]
    exact MeasurableSet.biUnion (to_countable _) fun k hk =>
      ldevWalk_measurable T Y c hk measurableSet_Ioi
  have hMm : ∀ n, Measurable[ldevPast T Y (ldevIdx n)] (M n) := fun n =>
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((ldevWalk_measurable T Y c le_rfl).const_mul R))
  have hMs : ∀ n ω, M (n + 1) ω =
      M n ω * ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) := fun n ω => by
    simp only [hM]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add, ldevWalk, ldevWalk,
      Finset.sum_range_succ]
  have hM1 : ∀ n, ∫⁻ ω, M n ω ∂P = 1 := fun n => by
    induction n with
    | zero => simp [hM, ldevWalk]
    | succ n ih =>
      simp_rw [hMs]
      rw [ldev_ruin_step hT hY hind (h1 n) (hMm n), ih]
  have hmain : ∀ n, ENNReal.ofReal (Real.exp (R * u)) * P (B n) ≤ ∫⁻ ω in B n, M n ω ∂P :=
    fun n => by
    induction n with
    | zero =>
      have h2 : B 0 = ∅ := by
        refine eq_empty_of_forall_notMem fun ω h3 => ?_
        obtain ⟨k, hk, h4⟩ := h3
        rw [Nat.le_zero.1 hk, ldevWalk, Finset.range_zero, Finset.sum_empty] at h4
        exact absurd h4 (not_lt.2 hu)
      rw [h2, measure_empty, mul_zero]
      exact zero_le
    | succ n ih =>
      have hBn : MeasurableSet (B n) := hle _ _ (hBm n)
      have hBn1 : MeasurableSet (B (n + 1)) := hle _ _ (hBm (n + 1))
      have hsub : B n ⊆ B (n + 1) := fun ω h2 => by
        obtain ⟨k, hk, h3⟩ := h2
        exact ⟨k, hk.trans (Nat.le_succ n), h3⟩
      have hD : MeasurableSet (B (n + 1) \ B n) := hBn1.diff hBn
      have h2 : B (n + 1) = B n ∪ (B (n + 1) \ B n) := (union_sdiff_cancel hsub).symm
      have h3 : ∫⁻ ω in B n, M (n + 1) ω ∂P = ∫⁻ ω in B n, M n ω ∂P := by
        rw [← lintegral_indicator hBn, ← lintegral_indicator hBn]
        have h4 : ∀ ω, (B n).indicator (M (n + 1)) ω = (B n).indicator (M n) ω *
            ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) := fun ω => by
          by_cases h5 : ω ∈ B n
          · rw [indicator_of_mem h5, indicator_of_mem h5, hMs]
          · rw [indicator_of_notMem h5, indicator_of_notMem h5, zero_mul]
        rw [lintegral_congr h4]
        exact ldev_ruin_step hT hY hind (h1 n) ((hMm n).indicator (hBm n))
      have h6 : ENNReal.ofReal (Real.exp (R * u)) * P (B (n + 1) \ B n) ≤
          ∫⁻ ω in B (n + 1) \ B n, M (n + 1) ω ∂P := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hD fun ω h7 => ?_
        obtain ⟨⟨k, hk, h8⟩, h9⟩ := h7
        have h10 : k = n + 1 := by
          by_contra hne
          exact h9 ⟨k, Nat.lt_succ_iff.1 (lt_of_le_of_ne hk hne), h8⟩
        rw [h10] at h8
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h8.le hR.le))
      calc ENNReal.ofReal (Real.exp (R * u)) * P (B (n + 1)) =
            ENNReal.ofReal (Real.exp (R * u)) * P (B n) +
              ENNReal.ofReal (Real.exp (R * u)) * P (B (n + 1) \ B n) := by
            rw [← mul_add, measure_add_sdiff hBn.nullMeasurableSet, union_eq_right.2 hsub]
        _ ≤ ∫⁻ ω in B n, M (n + 1) ω ∂P + ∫⁻ ω in B (n + 1) \ B n, M (n + 1) ω ∂P :=
            add_le_add (ih.trans_eq h3.symm) h6
        _ = ∫⁻ ω in B (n + 1), M (n + 1) ω ∂P := by
            rw [← lintegral_union hD disjoint_sdiff_right, ← h2]
  have h2 := (hmain n).trans ((setLIntegral_le_lintegral _ _).trans_eq (hM1 n))
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← one_div]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])

/-- **Proposition (Lundberg's inequality).** In the Cramér-Lundberg model, let `R > 0` satisfy
`λ(E[e^{RY_1}] - 1) = cR`. Then `ψ(u) ≤ e^{-Ru}` for each `u ≥ 0`. In Lean: `T 0, T 1, …` are the
times between the claims, with the exponential law with the rate `λ`, the claims are
`Y 0, Y 1, …`, and all these variables are independent. The proof does not need that the claims are
positive. -/
@[book "prop:ldev-lundberg"]
theorem ldev_lundberg [IsProbabilityMeasure P] {T Y : ℕ → Ω → ℝ} {l c R : ℝ} (hl : 0 < l)
    (hc : 0 < c) (hT : ∀ j, Measurable (T j)) (hY : ∀ j, Measurable (Y j))
    (hind : iIndepFun (Sum.elim T Y) P) (hTlaw : ∀ j, HasLaw (T j) (expMeasure l) P)
    (hYlaw : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hR : 0 < R)
    (heq : l * (∫ ω, Real.exp (R * Y 0 ω) ∂P - 1) = c * R) {u : ℝ} (hu : 0 ≤ u) :
    P (ldevRuin T Y u c) ≤ ENNReal.ofReal (Real.exp (-(R * u))) := by
  have hcR : 0 < c * R := mul_pos hc hR
  have hE : ∫ ω, Real.exp (R * Y 0 ω) ∂P = (l + c * R) / l := by
    rw [eq_div_iff hl.ne']
    linarith
  have hint : Integrable (fun ω => Real.exp (R * Y 0 ω)) P := by
    by_contra hcon
    rw [integral_undef hcon] at hE
    exact (div_pos (add_pos hl hcR) hl).ne hE
  have h1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) ∂P = 1 := fun n => by
    have hφ : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (R * y)) := by fun_prop
    have hχ : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-(R * c) * y)) := by fun_prop
    have h2 : IndepFun (Y n) (T n) P :=
      hind.indepFun (i := Sum.inr n) (j := Sum.inl n) Sum.inr_ne_inl
    have h3 : ∀ ω, ENNReal.ofReal (Real.exp (R * (Y n ω - c * T n ω))) =
        ENNReal.ofReal (Real.exp (R * Y n ω)) *
          ENNReal.ofReal (Real.exp (-(R * c) * T n ω)) := fun ω => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    have h4 : ∫⁻ ω, ENNReal.ofReal (Real.exp (R * Y n ω)) ∂P =
        ENNReal.ofReal ((l + c * R) / l) := by
      have h5 : ∫⁻ ω, ENNReal.ofReal (Real.exp (R * Y n ω)) ∂P =
          ∫⁻ ω, ENNReal.ofReal (Real.exp (R * Y 0 ω)) ∂P := ((hYlaw n).comp hφ).lintegral_eq
      rw [h5, ← hE, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    have h6 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(R * c) * T n ω)) ∂P =
        ENNReal.ofReal (l / (l + c * R)) := by
      have h7 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(R * c) * T n ω)) ∂P =
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(R * c) * y)) ∂(P.map (T n)) :=
        (lintegral_map hχ (hT n)).symm
      have h8 : -(R * c) < l := by linarith [mul_comm R c]
      rw [h7, (hTlaw n).map_eq, ldev_lintegral_exp hl, ite_eq_left h8]
      congr 2
      ring
    have h9 : ∫⁻ ω, ENNReal.ofReal (Real.exp (R * Y n ω)) *
        ENNReal.ofReal (Real.exp (-(R * c) * T n ω)) ∂P =
        (∫⁻ ω, ENNReal.ofReal (Real.exp (R * Y n ω)) ∂P) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-(R * c) * T n ω)) ∂P :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hφ.comp (hY n)) (hχ.comp (hT n))
        (h2.comp hφ hχ)
    rw [lintegral_congr h3, h9, h4, h6, ← ENNReal.ofReal_mul (by positivity)]
    have h10 : (l + c * R) / l * (l / (l + c * R)) = 1 := by
      have h11 : l + c * R ≠ 0 := (add_pos hl hcR).ne'
      field_simp
    rw [h10, ENNReal.ofReal_one]
  have hT0 : ∀ᵐ ω ∂P, ∀ j, 0 ≤ T j ω := by
    refine ae_all_iff.2 fun j => ?_
    have h2 : ∀ᵐ y ∂(P.map (T j)), 0 ≤ y := by
      rw [(hTlaw j).map_eq, ae_iff]
      have h3 : {y : ℝ | ¬ 0 ≤ y} = Iio 0 := by
        ext y
        exact not_le
      rw [h3, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
      refine setLIntegral_eq_zero measurableSet_Iio fun y hy => ?_
      exact gammaPDF_of_neg hy
    exact ae_of_ae_map (hT j).aemeasurable h2
  have h2 : P (ldevRuin T Y u c) ≤ P (⋃ n, {ω | ∃ k ≤ n, u < ldevWalk T Y c k ω}) := by
    refine measure_mono_ae ?_
    filter_upwards [hT0] with ω h3 h4
    obtain ⟨n, hn⟩ := ldev_ruin_walk hu hc.le h3 h4
    exact mem_iUnion.2 ⟨n, n, le_rfl, hn⟩
  have h3 : Monotone fun n : ℕ => {ω | ∃ k ≤ n, u < ldevWalk T Y c k ω} := fun m n hmn ω h4 => by
    obtain ⟨k, hk, h5⟩ := h4
    exact ⟨k, hk.trans hmn, h5⟩
  refine h2.trans ?_
  rw [h3.measure_iUnion]
  exact iSup_le fun n => ldev_walk_max_le hT hY hind hR hu h1 n

end Ruin

end Math3.P3
