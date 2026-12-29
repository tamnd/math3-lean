/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch13Steps
import Mathlib.Topology.UnitInterval

/-!
# P3 Chapter 13: Donsker's invariance principle

This module states and proves a result of Chapter 13 of the volume P3: the polygon of the rescaled
walk tends in law on `C[0, 1]` to the Wiener measure, for any independent and identically
distributed steps with the mean `0` and the variance `1`.

The proof compares a path with the polygon through its values at the times `k / m`. For the walk
the distance is small with a large probability by `BrownSteps.osc`, for Brownian motion it tends to
`0` because the paths are continuous, and the polygons converge by the limits of the
finite-dimensional laws.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Polygons -/

/-- The ramp from `0` to `1` between the times `k / N` and `(k + 1) / N`. -/
noncomputable def brownRamp (N k : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => max 0 (min 1 ((N : ℝ) * t - k)), by fun_prop⟩

/-- The polygon on `[0, 1]` with the value `a k` at the time `k / N`. -/
noncomputable def brownLine (N : ℕ) (a : ℕ → ℝ) : C(unitInterval, ℝ) :=
  ContinuousMap.const _ (a 0) + ∑ k ∈ Finset.range N, (a (k + 1) - a k) • brownRamp N k

theorem brown_line_apply (N : ℕ) (a : ℕ → ℝ) (t : unitInterval) :
    brownLine N a t = a 0 +
      ∑ k ∈ Finset.range N, max 0 (min 1 ((N : ℝ) * t - k)) * (a (k + 1) - a k) := by
  unfold brownLine
  rw [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.sum_apply]
  refine congrArg (a 0 + ·) (Finset.sum_congr rfl fun k _ => ?_)
  change (a (k + 1) - a k) * max 0 (min 1 ((N : ℝ) * t - k)) = _
  exact mul_comm _ _

theorem brown_ramp_sum {N j : ℕ} {x : ℝ} (hj : (j : ℝ) ≤ x) (hj' : x < j + 1) (hjN : j ≤ N)
    (hxN : x ≤ N) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, max 0 (min 1 (x - k)) * f k =
      ∑ k ∈ Finset.range j, f k + (x - j) * f j := by
  have c1 : ∀ k ∈ Finset.range j, max 0 (min 1 (x - k)) * f k = f k := fun k hk => by
    have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hk
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]
  have c2 : max 0 (min 1 (x - j)) = x - j := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have s1 : ∑ k ∈ Finset.range (j + 1), max 0 (min 1 (x - k)) * f k =
      ∑ k ∈ Finset.range j, f k + (x - j) * f j := by
    rw [Finset.sum_range_succ, c2, Finset.sum_congr rfl c1]
  rw [← s1]
  rcases hjN.eq_or_lt with e | hlt
  · have h1 : x - j = 0 := by
      rw [← e] at hxN
      linarith
    rw [Finset.sum_range_succ, c2, h1, zero_mul, add_zero, e]
  · symm
    refine Finset.sum_subset (Finset.range_subset_range.2 hlt) fun k _ hk => ?_
    have h1 : (j : ℝ) + 1 ≤ k := by
      exact_mod_cast not_lt.1 fun h => hk (Finset.mem_range.2 h)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]

theorem brown_line_floor (N : ℕ) (t : unitInterval) :
    ((⌊(N : ℝ) * t⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * t ∧ (N : ℝ) * t < (⌊(N : ℝ) * t⌋₊ : ℕ) + 1 ∧
      ⌊(N : ℝ) * t⌋₊ ≤ N ∧ (N : ℝ) * t ≤ N := by
  have h1 : (N : ℝ) * t ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg N) t.2.2
  have h0 : 0 ≤ (N : ℝ) * t := mul_nonneg (Nat.cast_nonneg N) t.2.1
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _, Nat.floor_le_of_le h1, h1⟩

/-- Between two corners the polygon is linear. -/
theorem brown_line_eq (N : ℕ) (a : ℕ → ℝ) (t : unitInterval) :
    brownLine N a t = a ⌊(N : ℝ) * t⌋₊ +
      ((N : ℝ) * t - ⌊(N : ℝ) * t⌋₊) * (a (⌊(N : ℝ) * t⌋₊ + 1) - a ⌊(N : ℝ) * t⌋₊) := by
  obtain ⟨h1, h2, h3, h4⟩ := brown_line_floor N t
  rw [brown_line_apply, brown_ramp_sum h1 h2 h3 h4, Finset.sum_range_sub a]
  ring

/-- The polygon is near to `c` at `t` when the two corners around `t` are near to `c`. -/
theorem brown_line_near {N : ℕ} {a : ℕ → ℝ} {t : unitInterval} {c δ : ℝ}
    (h1 : |a ⌊(N : ℝ) * t⌋₊ - c| ≤ δ)
    (h2 : ⌊(N : ℝ) * t⌋₊ < N → |a (⌊(N : ℝ) * t⌋₊ + 1) - c| ≤ δ) :
    |brownLine N a t - c| ≤ δ := by
  obtain ⟨h3, h4, h5, h6⟩ := brown_line_floor N t
  rw [brown_line_eq]
  set j : ℕ := ⌊(N : ℝ) * t⌋₊
  have t0 : 0 ≤ (N : ℝ) * t - j := by linarith
  have t1 : 0 ≤ 1 - ((N : ℝ) * t - j) := by linarith
  rcases h5.eq_or_lt with e | hlt
  · have h7 : (N : ℝ) * t - j = 0 := by
      rw [e] at t0 ⊢
      linarith
    rw [h7, zero_mul, add_zero]
    exact h1
  · have h7 := h2 hlt
    have e : a j + ((N : ℝ) * t - j) * (a (j + 1) - a j) - c =
        (1 - ((N : ℝ) * t - j)) * (a j - c) + ((N : ℝ) * t - j) * (a (j + 1) - c) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg t1]
    have h8 := mul_le_mul_of_nonneg_left h1 t1
    have h9 := mul_le_mul_of_nonneg_left h7 t0
    linarith

theorem brown_line_continuous (N : ℕ) : Continuous (brownLine N) := by
  change Continuous fun a : ℕ → ℝ =>
    ContinuousMap.const unitInterval (a 0) +
      ∑ k ∈ Finset.range N, (a (k + 1) - a k) • brownRamp N k
  exact (ContinuousMap.continuous_const'.comp (continuous_apply 0)).add
    (continuous_finsetSum _ fun k _ =>
      ((continuous_apply (k + 1)).sub (continuous_apply k)).smul continuous_const)

theorem brown_line_congr {N : ℕ} {a b : ℕ → ℝ} (h : ∀ k ≤ N, a k = b k) :
    brownLine N a = brownLine N b := by
  unfold brownLine
  rw [h 0 (Nat.zero_le N)]
  refine congrArg (ContinuousMap.const _ (b 0) + ·) (Finset.sum_congr rfl fun k hk => ?_)
  have h1 : k < N := Finset.mem_range.1 hk
  rw [h k h1.le, h (k + 1) h1]

/-! ### The polygon through the values at the times `k / m` -/

/-- The times `0, 1/m, …, 1`. -/
noncomputable def brownTime (m : ℕ) (i : Fin (m + 1)) : ℝ≥0 := ((i : ℕ) : ℝ≥0) / m

/-- The polygon through `m + 1` given values. -/
noncomputable def brownRead (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) : C(unitInterval, ℝ) :=
  brownLine m fun k => v.ofLp ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩

theorem brown_read_continuous (m : ℕ) : Continuous (brownRead m) := by
  refine (brown_line_continuous m).comp (continuous_pi fun k => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ)
    (⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩ : Fin (m + 1))).continuous

theorem brown_read_eq (m : ℕ) (g : ℝ≥0 → ℝ) :
    brownRead m (WithLp.toLp 2 fun i => g (brownTime m i)) = brownLine m fun k => g (k / m) := by
  refine brown_line_congr fun k hk => ?_
  change g (((min k m : ℕ) : ℝ≥0) / m) = g (k / m)
  rw [min_eq_left hk]

/-- The restriction of a path to `[0, 1]`. -/
noncomputable def brownRestrict (w : C(ℝ≥0, ℝ)) : C(unitInterval, ℝ) :=
  w.comp ⟨fun t => (⟨t, t.2.1⟩ : ℝ≥0), continuous_subtype_val.subtype_mk _⟩

theorem brown_restrict_measurable : Measurable brownRestrict :=
  (ContinuousMap.continuous_precomp _).measurable

/-- The polygons through the values of a continuous path tend to the path. -/
theorem brown_line_tendsto (w : C(ℝ≥0, ℝ)) :
    Tendsto (fun m : ℕ => brownLine m fun k => w (k / m)) atTop (𝓝 (brownRestrict w)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := 2)).uniformContinuousOn_of_continuous
      w.continuous.continuousOn) (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hd,
    eventually_gt_atTop 0] with m h1 hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun t => ?_)
    (half_lt_self hε)
  rw [Real.dist_eq]
  obtain ⟨h3, h4, h5, -⟩ := brown_line_floor m t
  have ht : (⟨t, t.2.1⟩ : ℝ≥0) ∈ Icc (0 : ℝ≥0) 2 :=
    ⟨zero_le, NNReal.coe_le_coe.1 (show (t : ℝ) ≤ 2 from t.2.2.trans one_le_two)⟩
  have key : ∀ k : ℕ, k ≤ m → |(k : ℝ) - m * t| ≤ 1 →
      |w ((k : ℝ≥0) / m) - w ⟨t, t.2.1⟩| ≤ ε / 2 := by
    intro k hk h6
    rw [← Real.dist_eq]
    refine hu _ ⟨zero_le, NNReal.coe_le_coe.1 ?_⟩ _ ht ?_
    · rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      exact ((div_le_one hm0).2 (Nat.cast_le.2 hk)).trans one_le_two
    · change |(((k : ℝ≥0) / m : ℝ≥0) : ℝ) - (t : ℝ)| ≤ d
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      have e : (k : ℝ) / m - t = (k - m * t) / m := by field_simp
      rw [e, abs_div, abs_of_pos hm0]
      exact (div_le_div_of_nonneg_right h6 hm0.le).trans h1
  change |brownLine m (fun k => w (k / m)) t - w ⟨t, t.2.1⟩| ≤ ε / 2
  refine brown_line_near (key _ h5 (abs_le.2 ⟨by linarith, by linarith⟩)) fun h6 => ?_
  refine key _ h6 (abs_le.2 ⟨?_, ?_⟩)
  · push_cast
    linarith
  · push_cast
    linarith

/-! ### The polygon of the walk -/

section Walk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- The random polygon `W̃_n`: the walk `S_k / √n` at the times `k / n`, joined by straight
lines. -/
noncomputable def brownPolygon (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) :=
  brownLine n fun k => brownSum ξ k ω / √n

omit [MeasurableSpace Ω] in
/-- `W̃_n(t) = (S_j + (nt - j) ξ_{j+1}) / √n` with `j = ⌊nt⌋`. -/
theorem brown_polygon_eq (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : unitInterval) :
    brownPolygon ξ n ω t = (brownSum ξ ⌊(n : ℝ) * t⌋₊ ω +
      ((n : ℝ) * t - ⌊(n : ℝ) * t⌋₊) * ξ ⌊(n : ℝ) * t⌋₊ ω) / √n := by
  unfold brownPolygon
  rw [brown_line_eq]
  have e : brownSum ξ (⌊(n : ℝ) * t⌋₊ + 1) ω =
      brownSum ξ ⌊(n : ℝ) * t⌋₊ ω + ξ ⌊(n : ℝ) * t⌋₊ ω := Finset.sum_range_succ _ _
  rw [e]
  ring

theorem brown_polygon_measurable (h : ∀ k, Measurable (ξ k)) (n : ℕ) :
    Measurable (brownPolygon ξ n) :=
  (brown_line_continuous n).measurable.comp
    (Measurable.of_eval fun k => (brown_sum_measurable h k).div_const _)

theorem brown_read_walk_measurable (h : ∀ k, Measurable (ξ k)) (n m : ℕ) :
    Measurable fun ω => brownLine m fun k => brownWalk ξ n (k / m) ω :=
  (brown_line_continuous m).measurable.comp
    (Measurable.of_eval fun _ => brown_walk_measurable h n _)

theorem brown_floor_gap {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h : y ≤ x + z) :
    ⌊x⌋₊ ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ + 1 ≤ ⌊x⌋₊ + (⌊z⌋₊ + 2) := by
  refine ⟨Nat.floor_le_floor hxy, ?_⟩
  have h1 := Nat.floor_le (hx.trans hxy)
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.lt_floor_add_one z
  have h4 : (⌊y⌋₊ : ℝ) < ⌊x⌋₊ + (⌊z⌋₊ + 2) := by linarith
  have h5 : ⌊y⌋₊ < ⌊x⌋₊ + (⌊z⌋₊ + 2) := by exact_mod_cast h4
  exact h5

omit [MeasurableSpace Ω] in
/-- When the walk does not oscillate, `W̃_n` is near to the polygon through the values of `W_n` at
the times `k / m`. -/
theorem brown_polygon_near {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : 0 ≤ δ) {ω : Ω}
    (h : ∀ i ≤ m, ∀ r ≤ ⌊(n : ℝ) / m⌋₊ + 2,
      |brownSum ξ (⌊(n : ℝ) * ((i : ℝ) / m)⌋₊ + r) ω - brownSum ξ ⌊(n : ℝ) * ((i : ℝ) / m)⌋₊ ω| ≤
        δ * √n) :
    dist (brownPolygon ξ n ω) (brownLine m fun k => brownWalk ξ n (k / m) ω) ≤ 2 * δ := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hz : 0 ≤ (n : ℝ) / m := by positivity
  refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
  obtain ⟨h3, h4, h5, -⟩ := brown_line_floor m t
  have hA := brown_line_floor n t
  -- the polygon of the values at the times `k / m`
  have hW : ∀ k : ℕ, brownWalk ξ n ((k : ℝ≥0) / m) ω =
      brownSum ξ ⌊(n : ℝ) * ((k : ℝ) / m)⌋₊ ω / √n := fun k => by
    unfold brownWalk
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  simp only [hW]
  have hB : |brownLine m (fun k => brownSum ξ ⌊(n : ℝ) * ((k : ℝ) / m)⌋₊ ω / √n) t -
      brownSum ξ ⌊(n : ℝ) * ((⌊(m : ℝ) * t⌋₊ : ℝ) / m)⌋₊ ω / √n| ≤ δ ∧
      |brownPolygon ξ n ω t -
        brownSum ξ ⌊(n : ℝ) * ((⌊(m : ℝ) * t⌋₊ : ℝ) / m)⌋₊ ω / √n| ≤ δ := by
    have h6 := h _ h5
    set i : ℕ := ⌊(m : ℝ) * t⌋₊ with hi
    have hx : 0 ≤ (n : ℝ) * ((i : ℝ) / m) := by positivity
    have hstep : (n : ℝ) * (((i + 1 : ℕ) : ℝ) / m) = n * ((i : ℝ) / m) + n / m := by
      push_cast
      ring
    have ht1 : (n : ℝ) * ((i : ℝ) / m) ≤ n * t :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hm0).2 (by linarith)) hn0.le
    have ht2 : (n : ℝ) * t ≤ n * ((i : ℝ) / m) + n / m := by
      rw [← hstep]
      refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hm0).2 ?_) hn0.le
      push_cast
      linarith
    have g1 := brown_floor_gap hx ht1 ht2
    have g2 := brown_floor_gap hx (hstep ▸ le_add_of_nonneg_right hz) hstep.le
    set q : ℕ := ⌊(n : ℝ) * ((i : ℝ) / m)⌋₊
    have key : ∀ p, q ≤ p → p ≤ q + (⌊(n : ℝ) / m⌋₊ + 2) →
        |brownSum ξ p ω / √n - brownSum ξ q ω / √n| ≤ δ := by
      intro p hp1 hp2
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp1
      rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
      exact h6 r (by omega)
    constructor
    · refine brown_line_near (a := fun k : ℕ => brownSum ξ ⌊(n : ℝ) * ((k : ℝ) / m)⌋₊ ω / √n)
        (key _ le_rfl (Nat.le_add_right _ _)) fun _ => key _ g2.1 ?_
      exact (Nat.le_succ _).trans g2.2
    · exact brown_line_near (a := fun k : ℕ => brownSum ξ k ω / √n)
        (key _ g1.1 ((Nat.le_succ _).trans g1.2))
        fun _ => key _ (g1.1.trans (Nat.le_succ _)) g1.2
  rw [Real.dist_eq]
  have h7 := abs_le.1 hB.1
  have h8 := abs_le.1 hB.2
  exact abs_le.2 ⟨by linarith [h7.2, h8.1], by linarith [h7.1, h8.2]⟩

/-- `W̃_n` is near to the polygon through the values at the times `k / m`, with a large
probability. -/
theorem brown_polygon_prob (h : BrownSteps ξ P) {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : 24 / δ ^ 2 ≤ m) :
    ∀ᶠ n : ℕ in atTop, P.real {ω | 2 * δ <
      dist (brownPolygon ξ n ω) (brownLine m fun k => brownWalk ξ n (k / m) ω)} ≤
        2304 / (δ ^ 4 * m) := by
  have := h.isProbabilityMeasure
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : 0 < m := Nat.cast_pos.1 hm0
  filter_upwards [h.osc hδ hm, eventually_gt_atTop 0] with n hn hn0
  have hsub : {ω | 2 * δ <
      dist (brownPolygon ξ n ω) (brownLine m fun k => brownWalk ξ n (k / m) ω)} ⊆
      ⋃ i ∈ Finset.range (m + 1), {ω | ∃ r ≤ ⌊(n : ℝ) / m⌋₊ + 2, δ * √n <
        |brownSum ξ (⌊(n : ℝ) * ((i : ℝ) / m)⌋₊ + r) ω -
          brownSum ξ ⌊(n : ℝ) * ((i : ℝ) / m)⌋₊ ω|} := by
    intro ω hω
    by_contra hc
    refine absurd hω (not_lt.2 (brown_polygon_near hn0 hm1 hδ.le fun i hi r hr => ?_))
    refine not_lt.1 fun h1 => hc ?_
    exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), r, hr, h1⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hn _).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have h1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * m := by
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  field_simp
  norm_num

/-- For fixed `m`, the polygons through the values at the times `k / m` converge in law. -/
theorem brown_grid_limit (h : BrownSteps ξ P) {W : Measure C(ℝ≥0, ℝ)} (hW : BrownWiener W)
    (m : ℕ) {f : C(unitInterval, ℝ) → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ ω, f (brownLine m fun k => brownWalk ξ n (k / m) ω) ∂P) atTop
      (𝓝 (∫ w : C(ℝ≥0, ℝ), f (brownLine m fun k => w (k / m)) ∂W)) := by
  have := h.isProbabilityMeasure
  have := hW.isProbabilityMeasure
  have hG := brown_gaussian_grid hW.motion.laws (brownTime m)
  have hm : ∀ n, Measurable fun ω => (WithLp.toLp 2 fun i => brownWalk ξ n (brownTime m i) ω :
      EuclideanSpace ℝ (Fin (m + 1))) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i => brown_walk_measurable h.measurable n _)
  have h1 := (wconvInLaw_iff hm hG.measurable).1 (h.fdd (brownTime m) hG)
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun v => f (brownRead m v))
      (hf.comp (brown_read_continuous m)) C fun v => hC _)
  have e1 : ∀ n, ∫ ω, f (brownLine m fun k => brownWalk ξ n (k / m) ω) ∂P =
      ∫ ω, f (brownRead m (WithLp.toLp 2 fun i => brownWalk ξ n (brownTime m i) ω)) ∂P :=
    fun n => integral_congr_ae (ae_of_all _ fun ω =>
      congrArg f (brown_read_eq m fun s => brownWalk ξ n s ω).symm)
  have e2 : ∫ w : C(ℝ≥0, ℝ), f (brownLine m fun k => w (k / m)) ∂W =
      ∫ w : C(ℝ≥0, ℝ), f (brownRead m (WithLp.toLp 2 fun i => w (brownTime m i))) ∂W :=
    integral_congr_ae (ae_of_all _ fun w => congrArg f (brown_read_eq m fun s => w s).symm)
  rw [e2]
  exact h1.congr fun n => (e1 n).symm

/-- The means of a bounded Lipschitz function at two random points that are near to each other with
a large probability. -/
theorem brown_lipschitz_gap {S : Type*} [MetricSpace S] [IsProbabilityMeasure P] {f : S → ℝ}
    {C : ℝ} {K : ℝ≥0} (hC : ∀ x, |f x| ≤ C) (hK : LipschitzWith K f) {Y Z : Ω → S}
    (hY : Measurable fun ω => f (Y ω)) (hZ : Measurable fun ω => f (Z ω)) {η : ℝ} (hη : 0 ≤ η) :
    |∫ ω, f (Y ω) ∂P - ∫ ω, f (Z ω) ∂P| ≤
      K * η + 2 * C * P.real {ω | η < dist (Y ω) (Z ω)} := by
  set E : Set Ω := toMeasurable P {ω | η < dist (Y ω) (Z ω)} with hE
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hEP : P.real E = P.real {ω | η < dist (Y ω) (Z ω)} := by
    rw [measureReal_def, measureReal_def, hE, measure_toMeasurable]
  have iY : Integrable (fun ω => f (Y ω)) P :=
    Integrable.of_bound hY.aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  have iZ : Integrable (fun ω => f (Z ω)) P :=
    Integrable.of_bound hZ.aestronglyMeasurable C (ae_of_all _ fun ω => hC _)
  have i1 : Integrable (E.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hEm
  have i2 : Integrable (fun ω => 2 * C * E.indicator (1 : Ω → ℝ) ω) P := i1.const_mul _
  have i3 : Integrable (fun _ : Ω => (K : ℝ) * η) P := integrable_const _
  have h1 : ∀ ω, |f (Y ω) - f (Z ω)| ≤ K * η + 2 * C * E.indicator (1 : Ω → ℝ) ω := by
    intro ω
    have hKη : 0 ≤ (K : ℝ) * η := mul_nonneg K.2 hη
    by_cases h2 : ω ∈ E
    · rw [Set.indicator_of_mem h2 (1 : Ω → ℝ), Pi.one_apply, mul_one]
      have h3 := abs_le.1 (hC (Y ω))
      have h4 := abs_le.1 (hC (Z ω))
      exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
    · rw [Set.indicator_of_notMem h2 (1 : Ω → ℝ), mul_zero, add_zero]
      have h3 : dist (Y ω) (Z ω) ≤ η :=
        not_lt.1 fun h4 => h2 (subset_toMeasurable _ _ h4)
      have h4 := hK.dist_le_mul (Y ω) (Z ω)
      rw [Real.dist_eq] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left h3 K.2)
  rw [← integral_sub iY iZ]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (iY.sub iZ).abs (i3.add i2) h1).trans (le_of_eq ?_)
  have h2 : ∫ ω, ((K : ℝ) * η + 2 * C * E.indicator (1 : Ω → ℝ) ω) ∂P =
      ∫ _, (K : ℝ) * η ∂P + ∫ ω, 2 * C * E.indicator (1 : Ω → ℝ) ω ∂P := integral_add i3 i2
  change ∫ ω, ((K : ℝ) * η + 2 * C * E.indicator (1 : Ω → ℝ) ω) ∂P = _
  rw [h2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_one hEm, hEP]

/-- **Proposition (Donsker's invariance principle).** Let `ξ₁, ξ₂, …` be independent and
identically distributed with the mean `0` and the variance `1`. Then the laws of `W̃_n` on
`C[0, 1]` converge weakly to the Wiener measure on `C[0, 1]`.

In Lean: `BrownSteps ξ P` says that the steps are independent and identically distributed with the
mean `0` and the variance `1`. The polygon `W̃_n` is `brownPolygon ξ n`, and `brown_polygon_eq`
gives its value at a time `t`. The Wiener measure on `C[0, 1]` is the law of the restriction
`brownRestrict` of a path to `[0, 1]` under the Wiener measure `W` on `C[0, ∞)`. -/
@[book "prop:brown-donsker"]
theorem brown_donsker (h : BrownSteps ξ P) {W : Measure C(ℝ≥0, ℝ)} (hW : BrownWiener W) :
    wconvWeak (fun n => P.map (brownPolygon ξ n)) (W.map brownRestrict) := by
  have := h.isProbabilityMeasure
  have := hW.isProbabilityMeasure
  have hY := brown_polygon_measurable h.measurable
  have : ∀ n, IsProbabilityMeasure (P.map (brownPolygon ξ n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hY n).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (W.map brownRestrict) :=
    (Measure.isProbabilityMeasure_map_iff brown_restrict_measurable.aemeasurable).2 inferInstance
  refine ((wconv_portmanteau _ _).out 1 2).2 fun f hb hl => ?_
  obtain ⟨C, hC⟩ := hb
  obtain ⟨K, hK⟩ := hl
  have hfm : Measurable f := hK.continuous.measurable
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have e1 : ∀ n, ∫ x, f x ∂P.map (brownPolygon ξ n) = ∫ ω, f (brownPolygon ξ n ω) ∂P := fun n =>
    integral_map (hY n).aemeasurable hK.continuous.aestronglyMeasurable
  have e2 : ∫ x, f x ∂W.map brownRestrict = ∫ w, f (brownRestrict w) ∂W :=
    integral_map brown_restrict_measurable.aemeasurable hK.continuous.aestronglyMeasurable
  rw [e2]
  refine Tendsto.congr (fun n => (e1 n).symm) ?_
  -- the polygons of Brownian motion tend to the path
  have hB : Tendsto (fun m : ℕ => ∫ w : C(ℝ≥0, ℝ), f (brownLine m fun k => w (k / m)) ∂W) atTop
      (𝓝 (∫ w, f (brownRestrict w) ∂W)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun m => ?_)
      (integrable_const C) (fun m => ae_of_all _ fun w => hC _)
      (ae_of_all _ fun w => (hK.continuous.tendsto _).comp (brown_line_tendsto w))
    exact (hfm.comp ((brown_line_continuous m).measurable.comp
      (Measurable.of_eval fun k => ContinuousMap.measurable_eval _))).aestronglyMeasurable
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK1 : (0 : ℝ) < K + 1 := add_pos_of_nonneg_of_pos K.2 one_pos
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (K : ℝ) * (2 * δ) ≤ ε / 8 := by
    refine ⟨ε / (16 * (K + 1)), by positivity, ?_⟩
    have h1 : (K + 1 : ℝ) * (2 * (ε / (16 * (K + 1)))) = ε / 8 := by
      field_simp
      norm_num
    have h2 : 0 ≤ 2 * (ε / (16 * ((K : ℝ) + 1))) := by positivity
    linarith
  have hM : Tendsto (fun m : ℕ => 2 * C * (2304 / (δ ^ 4 * m))) atTop (𝓝 (2 * C * 0)) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).const_mul _
  rw [mul_zero] at hM
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ :=
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (24 / δ ^ 2)).and
      (hM.eventually_lt_const (show 0 < ε / 4 by positivity))).and
      (Metric.tendsto_nhds.1 hB (ε / 4) (by positivity)) |>.exists
  filter_upwards [brown_polygon_prob h hδ hm1,
    Metric.tendsto_nhds.1 (brown_grid_limit h hW m hK.continuous hC) (ε / 4) (by positivity)]
    with n hn1 hn2
  have hD := brown_lipschitz_gap (P := P) hC hK (hfm.comp (hY n))
    (hfm.comp (brown_read_walk_measurable h.measurable n m)) (by positivity : 0 ≤ 2 * δ)
  have hD2 := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 2 * C)
  rw [Real.dist_eq] at hm3 hn2 ⊢
  have a1 := abs_le.1 hD
  have a2 := abs_lt.1 hm3
  have a3 := abs_lt.1 hn2
  exact abs_lt.2 ⟨by linarith [a1.1, a2.1, a3.1], by linarith [a1.2, a2.2, a3.2]⟩

end Walk

end Math3.P3
