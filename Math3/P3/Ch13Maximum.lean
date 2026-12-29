/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch13Paths

/-!
# P3 Chapter 13: the maximum of Brownian motion

This module states and proves results of Chapter 13 of the volume P3.

* The law of the maximum of Brownian motion on `[0, t]`.

The proof stops the path at the first time of a dyadic grid at which it is at least `a`. The
increment after this time is independent of the past and symmetric. The oscillation between two
times of the grid tends to `0`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

section Maximum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The tail of a normal law is Lipschitz. -/
theorem brown_tail_lipschitz [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) {t : ℝ≥0}
    (ht : 0 < t) {x y : ℝ} (hxy : x ≤ y) :
    P.real {ω | x ≤ B t ω} ≤ P.real {ω | y ≤ B t ω} + (y - x) / √t := by
  have h1 : {ω | x ≤ B t ω} ⊆ {ω | y ≤ B t ω} ∪ B t ⁻¹' Icc x y := fun ω hω => by
    rcases le_total y (B t ω) with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨hω, h2⟩
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add le_rfl ?_
  have h2 : P (B t ⁻¹' Icc x y) = gaussianReal 0 t (Icc x y) := by
    rw [← (h.hasLaw_eval t).map_eq,
      Measure.map_apply_of_aemeasurable (h.hasLaw_eval t).aemeasurable measurableSet_Icc]
  rw [measureReal_def, h2]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (sub_nonneg.2 hxy) (Real.sqrt_nonneg _)) (brown_gaussian_Icc ht.ne' hxy)

/-- After an event of the past, an increment is as likely above `ε` as below `-ε`. -/
theorem brown_reflect [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[brownPast B s] A) (ε : ℝ) :
    P.real (A ∩ {ω | ε < B t ω - B s ω}) = P.real (A ∩ {ω | B t ω - B s ω < -ε}) := by
  have hl := brown_law_sub h hst
  have hind := (Indep_iff _ _ _).1 (brown_increment_indep h hst)
  have h1 : P (A ∩ {ω | ε < B t ω - B s ω}) = P A * P {ω | ε < B t ω - B s ω} :=
    hind A _ hA ⟨Ioi ε, measurableSet_Ioi, rfl⟩
  have h2 : P (A ∩ {ω | B t ω - B s ω < -ε}) = P A * P {ω | B t ω - B s ω < -ε} :=
    hind A _ hA ⟨Iio (-ε), measurableSet_Iio, rfl⟩
  have h3 : P {ω | ε < B t ω - B s ω} = gaussianReal 0 (t - s) (Ioi ε) := by
    rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ioi]
    rfl
  have h4 : P {ω | B t ω - B s ω < -ε} = gaussianReal 0 (t - s) (Iio (-ε)) := by
    rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Iio]
    rfl
  have h5 : gaussianReal 0 (t - s) (Ioi ε) = gaussianReal 0 (t - s) (Iio (-ε)) := by
    have h6 := gaussianReal_map_neg (μ := 0) (v := t - s)
    rw [neg_zero] at h6
    conv_lhs => rw [← h6]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    change ε < -x ↔ x < -ε
    exact lt_neg
  rw [measureReal_def, measureReal_def, h1, h2, h3, h4, h5]

/-- The first time of the grid with the mesh `d` at which the path is at least `a` is `k d`. -/
def brownHit (B : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (a : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ i < k, B (i * d) ω < a) ∧ a ≤ B (k * d) ω}

theorem brown_hit_past (B : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (a : ℝ) (k : ℕ) :
    MeasurableSet[brownPast B (k * d)] (brownHit B d a k) := by
  have h1 : ∀ i ≤ k, Measurable[brownPast B (k * d)] (B (i * d)) := fun i hi =>
    brown_past_measurable B (mul_le_mul_left (Nat.cast_le.2 hi) _)
  have h2 : brownHit B d a k =
      (⋂ i ∈ Finset.range k, B (i * d) ⁻¹' Iio a) ∩ B (k * d) ⁻¹' Ici a := by
    ext ω
    simp only [brownHit, mem_inter_iff, mem_iInter, Finset.mem_range]
    exact Iff.rfl
  rw [h2]
  refine MeasurableSet.inter ?_ (h1 k le_rfl measurableSet_Ici)
  exact Finset.measurableSet_biInter _ fun i hi =>
    h1 i (Finset.mem_range.1 hi).le measurableSet_Iio

theorem brown_hit_disjoint (B : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (a : ℝ) {i k : ℕ} (hik : i ≠ k) :
    Disjoint (brownHit B d a i) (brownHit B d a k) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hik with h3 | h3
  · exact absurd (h2.1 i h3) (not_lt.2 h1.2)
  · exact absurd (h1.1 k h3) (not_lt.2 h2.2)

theorem brown_hit_exists {d : ℝ≥0} {a : ℝ} {K : ℕ} {ω : Ω} (h : ∃ k ≤ K, a ≤ B (k * d) ω) :
    ∃ k ≤ K, ω ∈ brownHit B d a k := by
  classical
  obtain ⟨k, hk, h1⟩ := h
  have h2 : ∃ k : ℕ, a ≤ B (k * d) ω := ⟨k, h1⟩
  exact ⟨Nat.find h2, (Nat.find_min' h2 h1).trans hk,
    fun i hi => not_le.1 (Nat.find_min h2 hi), Nat.find_spec h2⟩

/-- The event that the increment after the first hit is above `ε`. -/
def brownUp (B : ℝ≥0 → Ω → ℝ) (d t : ℝ≥0) (a ε : ℝ) (K : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (K + 1), brownHit B d a k ∩ {ω | ε < B t ω - B (k * d) ω}

/-- The event that the increment after the first hit is below `-ε`. -/
def brownDown (B : ℝ≥0 → Ω → ℝ) (d t : ℝ≥0) (a ε : ℝ) (K : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (K + 1), brownHit B d a k ∩ {ω | B t ω - B (k * d) ω < -ε}

theorem brown_up_down [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) {d t : ℝ≥0} {K : ℕ} (hK : (K : ℝ≥0) * d = t) (a ε : ℝ) :
    P.real (brownUp B d t a ε K) = P.real (brownDown B d t a ε K) := by
  have hH : ∀ k, MeasurableSet (brownHit B d a k) := fun k =>
    brown_past_le hm _ _ (brown_hit_past B d a k)
  have hD : ∀ k : ℕ, Measurable fun ω => B t ω - B (k * d) ω := fun k => (hm t).sub (hm _)
  unfold brownUp brownDown
  rw [measureReal_biUnion_finset, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun k hk => ?_
    refine brown_reflect h ?_ (brown_hit_past B d a k) ε
    rw [← hK]
    exact mul_le_mul_left (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) _
  · exact fun i _ k _ hik =>
      (brown_hit_disjoint B d a hik).mono inter_subset_left inter_subset_left
  · exact fun k _ => (hH k).inter (measurableSet_lt (hD k) measurable_const)
  · exact fun i _ k _ hik =>
      (brown_hit_disjoint B d a hik).mono inter_subset_left inter_subset_left
  · exact fun k _ => (hH k).inter (measurableSet_lt measurable_const (hD k))

/-- The event that the path is at least `a` at a time of the grid. -/
def brownReach (B : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (a : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∃ k ≤ K, a ≤ B (k * d) ω}

theorem brown_reach_le [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) {d t : ℝ≥0} {K : ℕ} (hK : (K : ℝ≥0) * d = t) (a : ℝ) :
    P.real (brownReach B d a K) ≤ 2 * P.real {ω | a ≤ B t ω} := by
  have h1 : brownReach B d a K ⊆ {ω | a ≤ B t ω} ∪ brownDown B d t a 0 K := by
    intro ω hω
    obtain ⟨k, hk, h2⟩ := brown_hit_exists hω
    by_cases h3 : a ≤ B t ω
    · exact Or.inl h3
    · refine Or.inr (mem_biUnion (Finset.mem_coe.2
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) ⟨h2, ?_⟩)
      change B t ω - B (k * d) ω < -0
      have h4 := h2.2
      rw [not_le] at h3
      linarith
  have h2 : brownUp B d t a 0 K ⊆ {ω | a ≤ B t ω} := by
    intro ω hω
    obtain ⟨k, -, h3, h4⟩ := mem_iUnion₂.1 hω
    have h5 := h3.2
    have h6 : 0 < B t ω - B (k * d) ω := h4
    change a ≤ B t ω
    linarith
  have h3 := measureReal_mono (μ := P) h1
  have h4 := measureReal_union_le (μ := P) {ω | a ≤ B t ω} (brownDown B d t a 0 K)
  have h5 := measureReal_mono (μ := P) h2
  rw [brown_up_down hm h hK] at h5
  linarith

/-- The event that the path moves by at least `ε` in one step of the grid. -/
def brownJump (B : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (ε : ℝ) (K : ℕ) : Set Ω :=
  {ω | B 0 ω ≠ 0} ∪
    ⋃ k ∈ Finset.range K, {ω | ε ≤ |B ((k + 1 : ℕ) * d) ω - B (k * d) ω|}

theorem brown_jump_le [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) (d : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) (K : ℕ) : P.real (brownJump B d ε K) ≤ K * (3 * (d : ℝ) ^ 2 / ε ^ 4) := by
  have h0 : P.real {ω | B 0 ω ≠ 0} = 0 := by
    rw [measureReal_def, ae_iff.1 h.eval_zero_ae_eq_zero, ENNReal.toReal_zero]
  have hk : ∀ k : ℕ, P.real {ω | ε ≤ |B ((k + 1 : ℕ) * d) ω - B (k * d) ω|} ≤
      3 * (d : ℝ) ^ 2 / ε ^ 4 := by
    intro k
    have hst : (k : ℝ≥0) * d ≤ (k + 1 : ℕ) * d :=
      mul_le_mul_left (Nat.cast_le.2 (Nat.le_succ k)) _
    have hv : ((k + 1 : ℕ) : ℝ≥0) * d - k * d = d := by
      rw [Nat.cast_succ, add_mul, one_mul, add_tsub_cancel_left]
    have hl := brown_law_sub h hst
    rw [hv] at hl
    have hset : P.real {ω | ε ≤ |B ((k + 1 : ℕ) * d) ω - B (k * d) ω|} =
        (gaussianReal 0 d).real {x | ε ≤ |x|} := by
      have hms : MeasurableSet {x : ℝ | ε ≤ |x|} :=
        measurableSet_le measurable_const measurable_norm
      rw [measureReal_def, measureReal_def, ← hl.map_eq,
        Measure.map_apply_of_aemeasurable hl.aemeasurable hms]
      rfl
    rw [hset, le_div_iff₀ (by positivity), ← brown_gaussian_fourth d, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (by positivity))
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x : ℝ => (by positivity : 0 ≤ x ^ 4))
        (brown_gaussian_pow_integrable d 4) (ε ^ 4))
    change ε ^ 4 ≤ x ^ 4
    have h1 : ε ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ hε.le hx 4
    rwa [(by decide : Even 4).pow_abs] at h1
  refine (measureReal_union_le _ _).trans ?_
  rw [h0, zero_add]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Outside `brownJump` the path is less than `a + ε` at the first hit of `a`. -/
theorem brown_hit_overshoot {d : ℝ≥0} {a ε : ℝ} (ha : 0 < a) {K k : ℕ} (hk : k ≤ K) {ω : Ω}
    (h : ω ∈ brownHit B d a k) (hJ : ω ∉ brownJump B d ε K) : B (k * d) ω < a + ε := by
  cases k with
  | zero =>
    exfalso
    have h1 := h.2
    rw [Nat.cast_zero, zero_mul] at h1
    have h2 : B 0 ω = 0 := by
      by_contra h3
      exact hJ (Or.inl h3)
    rw [h2] at h1
    exact absurd ha (not_lt.2 h1)
  | succ k =>
    have h1 := h.1 k (Nat.lt_succ_self k)
    have h2 : |B ((k + 1 : ℕ) * d) ω - B (k * d) ω| < ε := by
      by_contra h3
      exact hJ (Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) (not_lt.1 h3)))
    have h3 := (abs_lt.1 h2).2
    linarith

theorem brown_le_reach [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) {d t : ℝ≥0} {K : ℕ} (hK : (K : ℝ≥0) * d = t) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    P.real {ω | a ≤ B t ω} + P.real {ω | a + 2 * ε ≤ B t ω} ≤
      P.real (brownReach B d a K) + 2 * P.real (brownJump B d ε K) := by
  have hT : MeasurableSet {ω | a ≤ B t ω} := measurableSet_le measurable_const (hm t)
  have h1 : {ω | a + 2 * ε ≤ B t ω} ⊆ brownUp B d t a ε K ∪ brownJump B d ε K := by
    intro ω hω
    by_cases hJ : ω ∈ brownJump B d ε K
    · exact Or.inr hJ
    · have h2 : a + 2 * ε ≤ B t ω := hω
      obtain ⟨k, hk, h3⟩ := brown_hit_exists (B := B) (d := d) (a := a) (K := K) (ω := ω)
        ⟨K, le_rfl, by rw [hK]; linarith⟩
      have h4 := brown_hit_overshoot ha hk h3 hJ
      refine Or.inl (mem_biUnion (Finset.mem_coe.2
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) ⟨h3, ?_⟩)
      change ε < B t ω - B (k * d) ω
      linarith
  have h2 : brownDown B d t a ε K ⊆
      (brownReach B d a K ∩ {ω | a ≤ B t ω}ᶜ) ∪ brownJump B d ε K := by
    intro ω hω
    by_cases hJ : ω ∈ brownJump B d ε K
    · exact Or.inr hJ
    · obtain ⟨k, hk, h3, h4⟩ := mem_iUnion₂.1 hω
      have hk1 : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h5 := brown_hit_overshoot ha hk1 h3 hJ
      have h6 : B t ω - B (k * d) ω < -ε := h4
      refine Or.inl ⟨⟨k, hk1, h3.2⟩, fun h7 => ?_⟩
      have h8 : a ≤ B t ω := h7
      linarith
  have h3 : {ω | a ≤ B t ω} ⊆ brownReach B d a K ∩ {ω | a ≤ B t ω} := fun ω hω =>
    ⟨⟨K, le_rfl, by rw [hK]; exact hω⟩, hω⟩
  have h4 := measureReal_inter_add_sdiff (μ := P) (s := brownReach B d a K) hT
  rw [Set.sdiff_eq] at h4
  have h5 := (measureReal_mono (μ := P) h1).trans (measureReal_union_le _ _)
  have h6 := (measureReal_mono (μ := P) h2).trans (measureReal_union_le _ _)
  have h7 := measureReal_mono (μ := P) h3
  rw [brown_up_down hm h hK] at h5
  linarith

/-- The mesh of the dyadic grid of `[0, t]`. -/
noncomputable def brownMesh (t : ℝ≥0) (j : ℕ) : ℝ≥0 := t / ((2 ^ j : ℕ) : ℝ≥0)

theorem brown_mesh_mul (t : ℝ≥0) (j : ℕ) : ((2 ^ j : ℕ) : ℝ≥0) * brownMesh t j = t :=
  mul_div_cancel₀ t (Nat.cast_ne_zero.2 (by positivity))

theorem brown_mesh_tendsto (t : ℝ≥0) : Tendsto (brownMesh t) atTop (𝓝 0) :=
  NNReal.tendsto_atTop_zero_of_summable (brown_uniform_summable t)

/-- A value of a continuous path is close to a value on each fine grid. -/
theorem brown_grid_near {w : ℝ≥0 → ℝ} (hw : Continuous w) {s t : ℝ≥0} (ht : 0 < t) (hst : s ≤ t)
    {b : ℝ} (hb : b < w s) :
    ∀ᶠ j in atTop, ∃ k : ℕ, k ≤ 2 ^ j ∧ b ≤ w (k * brownMesh t j) := by
  have hd : ∀ j, 0 < brownMesh t j := fun j =>
    div_pos ht (Nat.cast_pos.2 (by positivity))
  let k : ℕ → ℕ := fun j => ⌊s / brownMesh t j⌋₊
  have h1 : ∀ j, (k j : ℝ≥0) * brownMesh t j ≤ s := fun j =>
    (le_div_iff₀ (hd j)).1 (Nat.floor_le zero_le)
  have h2 : ∀ j, s - brownMesh t j ≤ (k j : ℝ≥0) * brownMesh t j := fun j => by
    rw [tsub_le_iff_right]
    have h3 := (div_lt_iff₀ (hd j)).1 (Nat.lt_floor_add_one (s / brownMesh t j))
    rw [add_mul, one_mul] at h3
    exact h3.le
  have h3 : Tendsto (fun j => s - brownMesh t j) atTop (𝓝 s) := by
    have h4 := (tendsto_const_nhds (x := s)).sub (brown_mesh_tendsto t)
    rwa [tsub_zero] at h4
  have h4 : Tendsto (fun j => (k j : ℝ≥0) * brownMesh t j) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds h2 h1
  have h5 := ((hw.tendsto s).comp h4).eventually (lt_mem_nhds hb)
  refine h5.mono fun j hj => ⟨k j, ?_, le_of_lt hj⟩
  have h6 : (k j : ℝ≥0) * brownMesh t j ≤ ((2 ^ j : ℕ) : ℝ≥0) * brownMesh t j := by
    rw [brown_mesh_mul]
    exact (h1 j).trans hst
  exact Nat.cast_le.1 (le_of_mul_le_mul_right h6 (hd j))

/-- The supremum of a continuous path on `[0, t]` is a maximum. -/
theorem brown_max_iff {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) (a : ℝ) :
    a ≤ ⨆ s : Set.Iic t, w s ↔ ∃ s ≤ t, a ≤ w s := by
  obtain ⟨u, hu, h1⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
    ⟨0, left_mem_Icc.2 zero_le⟩ hw.continuousOn
  have h2 : ∀ s : Set.Iic t, w s ≤ w u := fun s => h1 (⟨zero_le, s.2⟩ : (s : ℝ≥0) ∈ Icc 0 t)
  have hne : Nonempty (Set.Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
  constructor
  · exact fun h3 => ⟨u, hu.2, h3.trans (ciSup_le h2)⟩
  · rintro ⟨s, hs, h3⟩
    refine h3.trans (le_ciSup (f := fun s : Set.Iic t => w s) ⟨w u, ?_⟩ ⟨s, hs⟩)
    rintro _ ⟨s, rfl⟩
    exact h2 s

/-- **Proposition (maximum of Brownian motion).** For `a > 0` and `t > 0`,
`P(max_{s ≤ t} B_s ≥ a) = 2 P(B_t ≥ a) = P(|B_t| ≥ a)`.

In Lean: the maximum is the supremum of the real numbers `B_s` with `s ≤ t`. Almost surely the path
is continuous, and then the supremum is a maximum by `brown_max_iff`. -/
@[book "prop:brown-maximum"]
theorem brown_maximum [IsProbabilityMeasure P] (hB : BrownMotion B P) {a : ℝ} (ha : 0 < a)
    {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | a ≤ ⨆ s : Set.Iic t, B s ω} = 2 * P.real {ω | a ≤ B t ω} ∧
    2 * P.real {ω | a ≤ B t ω} = P.real {ω | a ≤ |B t ω|} := by
  have hm := hB.laws.gaussian.measurable
  have h := (brown_laws_iff.1 hB.laws).2
  have hst : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht
  have hE : P.real {ω | a ≤ ⨆ s : Set.Iic t, B s ω} = P.real {ω | ∃ s ≤ t, a ≤ B s ω} :=
    measureReal_congr (hB.continuous.mono fun ω hω =>
      brown_max_iff (w := fun s => B s ω) hω t a)
  constructor
  · rw [hE]
    refine le_antisymm ?_ ?_
    · -- the upper bound
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ : ℝ := ε * √t / 2
      have hδ : 0 < δ := by positivity
      let S : ℕ → Set Ω := fun m => ⋂ j ∈ Ici m, brownReach B (brownMesh t j) (a - δ) (2 ^ j)
      have hS : Monotone S := fun m n hmn => biInter_subset_biInter_left (Ici_subset_Ici.2 hmn)
      have h1 : ∀ m, P (S m) ≤ ENNReal.ofReal (2 * P.real {ω | a - δ ≤ B t ω}) := fun m => by
        have h2 : S m ⊆ brownReach B (brownMesh t m) (a - δ) (2 ^ m) :=
          biInter_subset_of_mem self_mem_Ici
        refine (measure_mono h2).trans ?_
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (brown_reach_le hm h (brown_mesh_mul t m) (a - δ))
      have h2 : P {ω | ∃ s ≤ t, a ≤ B s ω} ≤ P (⋃ m, S m) := by
        refine measure_mono_ae ?_
        filter_upwards [hB.continuous] with ω hω h3
        obtain ⟨s, hs, h4⟩ := h3
        have h5 : a - δ < B s ω := by linarith
        obtain ⟨m, hm⟩ := eventually_atTop.1 (brown_grid_near hω ht hs h5)
        exact mem_iUnion.2 ⟨m, mem_iInter₂.2 fun j hj => hm j hj⟩
      rw [hS.measure_iUnion] at h2
      have h3 : P.real {ω | ∃ s ≤ t, a ≤ B s ω} ≤ 2 * P.real {ω | a - δ ≤ B t ω} :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans (iSup_le h1))
      have h4 := brown_tail_lipschitz h ht (by linarith : a - δ ≤ a)
      have h5 : (a - (a - δ)) / √t = ε / 2 := by
        change (a - (a - ε * √t / 2)) / √t = ε / 2
        field_simp
        ring
      rw [h5] at h4
      linarith
    · -- the lower bound
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ : ℝ := ε * √t / 2
      have hδ : 0 < δ := by positivity
      have h1 : ∀ j : ℕ, P.real {ω | a ≤ B t ω} + P.real {ω | a + 2 * δ ≤ B t ω} ≤
          P.real {ω | ∃ s ≤ t, a ≤ B s ω} + 6 * t / δ ^ 4 * brownMesh t j := by
        intro j
        have h2 := brown_le_reach hm h (brown_mesh_mul t j) ha hδ
        have h3 := brown_jump_le h (brownMesh t j) hδ (2 ^ j)
        have h4 : (((2 ^ j : ℕ) : ℝ)) * (brownMesh t j : ℝ) = t := by
          have h5 := congrArg ((↑) : ℝ≥0 → ℝ) (brown_mesh_mul t j)
          rwa [NNReal.coe_mul, NNReal.coe_natCast] at h5
        have h5 : ((2 ^ j : ℕ) : ℝ) * (3 * (brownMesh t j : ℝ) ^ 2 / δ ^ 4) =
            3 * t / δ ^ 4 * brownMesh t j := by
          rw [← h4]
          ring
        rw [h5] at h3
        have h6 : P.real (brownReach B (brownMesh t j) a (2 ^ j)) ≤
            P.real {ω | ∃ s ≤ t, a ≤ B s ω} := by
          refine measureReal_mono fun ω hω => ?_
          obtain ⟨k, hk, h7⟩ := hω
          refine ⟨k * brownMesh t j, ?_, h7⟩
          refine (mul_le_mul_left (Nat.cast_le.2 hk) _).trans (brown_mesh_mul t j).le
        have h7 : 6 * (t : ℝ) / δ ^ 4 * brownMesh t j = 2 * (3 * t / δ ^ 4 * brownMesh t j) := by
          ring
        rw [h7]
        linarith
      have h2 : Tendsto (fun j => P.real {ω | ∃ s ≤ t, a ≤ B s ω} +
          6 * t / δ ^ 4 * (brownMesh t j : ℝ)) atTop
          (𝓝 (P.real {ω | ∃ s ≤ t, a ≤ B s ω} + 6 * t / δ ^ 4 * ((0 : ℝ≥0) : ℝ))) :=
        ((NNReal.tendsto_coe.2 (brown_mesh_tendsto t)).const_mul _).const_add _
      rw [NNReal.coe_zero, mul_zero, add_zero] at h2
      have h3 := ge_of_tendsto' h2 h1
      have h4 := brown_tail_lipschitz h ht (by linarith : a ≤ a + 2 * δ)
      have h5 : (a + 2 * δ - a) / √t = ε := by
        change (a + 2 * (ε * √t / 2) - a) / √t = ε
        field_simp
        ring
      rw [h5] at h4
      linarith
  · have h1 : {ω | a ≤ |B t ω|} = {ω | a ≤ B t ω} ∪ {ω | a ≤ -B t ω} := by
      ext ω
      change a ≤ |B t ω| ↔ a ≤ B t ω ∨ a ≤ -B t ω
      exact le_abs
    have h2 : Disjoint {ω | a ≤ B t ω} {ω | a ≤ -B t ω} := by
      rw [Set.disjoint_left]
      intro ω h3 h4
      have h5 : a ≤ B t ω := h3
      have h6 : a ≤ -B t ω := h4
      linarith
    have hl := (h.hasLaw_eval t)
    have h3 : P.real {ω | a ≤ -B t ω} = P.real {ω | a ≤ B t ω} := by
      have h4 : P {ω | a ≤ B t ω} = gaussianReal 0 t (Ici a) := by
        rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ici]
        rfl
      have h5 : P {ω | a ≤ -B t ω} = (gaussianReal 0 t).map (fun x => -x) (Ici a) := by
        rw [Measure.map_apply measurable_neg measurableSet_Ici, ← hl.map_eq,
          Measure.map_apply_of_aemeasurable hl.aemeasurable (measurable_neg measurableSet_Ici)]
        rfl
      rw [gaussianReal_map_neg, neg_zero] at h5
      rw [measureReal_def, measureReal_def, h4, h5]
    rw [h1, measureReal_union h2 (measurableSet_le measurable_const (hm t).neg), h3, two_mul]

end Maximum

end Math3.P3
