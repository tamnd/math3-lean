/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch13Martingales
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Group.Convolution

/-!
# P3 Chapter 13: quadratic variation and rough paths

This module states and proves results of Chapter 13 of the volume P3.

* The quadratic variation along partitions, and the quadratic variation of Brownian motion.
* The paths have unbounded variation on each interval.
* The paths have a derivative at no point.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### The fourth moment of a normal law -/

section Moments

theorem brown_gaussian_pow_integrable (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) n

theorem brown_gaussian_second (v : ℝ≥0) : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = v := by
  have h1 := variance_id_gaussianReal (μ := 0) (v := v)
  rwa [variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal] at h1

/-- The fourth moment of `N(0, v)` is `3 v²`: compare `X + Y` with `√2 X`. -/
theorem brown_gaussian_fourth (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hi := brown_gaussian_pow_integrable v
  have h1 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 (v + v) = 4 * ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v := by
    have h2 := gaussianReal_map_const_mul (μ := 0) (v := v) (√2)
    have h3 : (NNReal.mk (√2 ^ 2) (sq_nonneg _) * v : ℝ≥0) = v + v := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_mk, Real.sq_sqrt zero_le_two, two_mul]
    rw [mul_zero, h3] at h2
    rw [← h2, integral_map (measurable_const_mul (√2)).aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x ^ 4).aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (√2 * x) ^ 4 = 4 * x ^ 4
    have h4 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (√2 * x) ^ 4 = (√2 ^ 2) ^ 2 * x ^ 4 := by ring
      _ = 4 * x ^ 4 := by
          rw [h4]
          norm_num
  have h5 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 (v + v) =
      2 * (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v) + 6 * (v : ℝ) ^ 2 := by
    have h6 : gaussianReal 0 v ∗ gaussianReal 0 v = gaussianReal 0 (v + v) := by
      rw [gaussianReal_conv_gaussianReal, add_zero]
    have h7 := integral_conv (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)
      (f := fun x : ℝ => x ^ 4) (by rw [h6]; exact brown_gaussian_pow_integrable _ 4)
    rw [h6] at h7
    rw [h7]
    set m3 : ℝ := ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 v
    set m4 : ℝ := ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 v
    have e1 : ∫ y : ℝ, y ^ 1 ∂gaussianReal 0 v = 0 := by
      simp only [pow_one]
      exact integral_id_gaussianReal
    have e2 := brown_gaussian_second v
    have h8 : ∀ x : ℝ, ∫ y : ℝ, (x + y) ^ 4 ∂gaussianReal 0 v =
        x ^ 4 + 6 * v * x ^ 2 + 4 * m3 * x ^ 1 + m4 := by
      intro x
      have h9 : ∀ y : ℝ, (x + y) ^ 4 =
          x ^ 4 + 4 * x ^ 3 * y ^ 1 + 6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 + y ^ 4 := fun y => by ring
      have i0 : Integrable (fun _ : ℝ => x ^ 4) (gaussianReal 0 v) := integrable_const _
      have i1 := (hi 1).const_mul (4 * x ^ 3)
      have i2 := (hi 2).const_mul (6 * x ^ 2)
      have i3 := (hi 3).const_mul (4 * x)
      simp only [h9]
      have j1 : Integrable (fun y : ℝ => x ^ 4 + 4 * x ^ 3 * y ^ 1) (gaussianReal 0 v) := i0.add i1
      have j2 : Integrable (fun y : ℝ => x ^ 4 + 4 * x ^ 3 * y ^ 1 + 6 * x ^ 2 * y ^ 2)
        (gaussianReal 0 v) := j1.add i2
      have j3 : Integrable (fun y : ℝ => x ^ 4 + 4 * x ^ 3 * y ^ 1 + 6 * x ^ 2 * y ^ 2 +
        4 * x * y ^ 3) (gaussianReal 0 v) := j2.add i3
      rw [integral_add j3 (hi 4), integral_add j2 i3, integral_add j1 i2, integral_add i0 i1,
        integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, integral_const,
        probReal_univ, one_smul]
      ring
    simp only [h8]
    have i2 := (hi 2).const_mul (6 * (v : ℝ))
    have i1 := (hi 1).const_mul (4 * m3)
    have i0 : Integrable (fun _ : ℝ => m4) (gaussianReal 0 v) := integrable_const _
    have j1 : Integrable (fun x : ℝ => x ^ 4 + 6 * v * x ^ 2) (gaussianReal 0 v) := (hi 4).add i2
    have j2 : Integrable (fun x : ℝ => x ^ 4 + 6 * v * x ^ 2 + 4 * m3 * x ^ 1)
      (gaussianReal 0 v) := j1.add i1
    rw [integral_add j2 i0, integral_add j1 i1,
      integral_add (hi 4) i2, integral_const_mul, integral_const_mul, e1, e2, integral_const,
      probReal_univ, one_smul]
    ring
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The variable `(B_t - B_s)² - (t - s)` has the mean `0` and the second moment `2 (t - s)²`. -/
theorem brown_sq_moments [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    MemLp (fun ω => (B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) 2 P ∧
    ∫ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ∂P = 0 ∧
    ∫ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ^ 2 ∂P = 2 * ((t : ℝ) - s) ^ 2 := by
  have hl := brown_law_sub h hst
  have hint : ∀ n : ℕ, Integrable (fun ω => (B t ω - B s ω) ^ n) P := fun n => by
    have h1 := brown_gaussian_pow_integrable (t - s) n
    rw [← hl.map_eq] at h1
    exact h1.comp_aemeasurable hl.aemeasurable
  have h4 : ∫ ω, (B t ω - B s ω) ^ 4 ∂P = 3 * ((t : ℝ) - s) ^ 2 := by
    have h1 := brown_gaussian_fourth (t - s)
    rw [← hl.map_eq, integral_map hl.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x ^ 4).aestronglyMeasurable, NNReal.coe_sub hst] at h1
    exact h1
  have h2 := (brown_increment_moments h hst).2
  have hsq : ∀ ω, ((B t ω - B s ω) ^ 2 - ((t : ℝ) - s)) ^ 2 =
      (B t ω - B s ω) ^ 4 - 2 * ((t : ℝ) - s) * (B t ω - B s ω) ^ 2 + ((t : ℝ) - s) ^ 2 :=
    fun ω => by ring
  have i2 := (hint 2).const_mul (2 * ((t : ℝ) - s))
  have i0 : Integrable (fun _ : Ω => ((t : ℝ) - s) ^ 2) P := integrable_const _
  refine ⟨?_, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq ((hint 2).1.sub aestronglyMeasurable_const)).2 ?_
    refine (((hint 4).sub i2).add i0).congr (ae_of_all _ fun ω => ?_)
    exact (hsq ω).symm
  · rw [integral_sub (hint 2) (integrable_const _), h2, integral_const, probReal_univ, one_smul,
      sub_self]
  · simp only [hsq]
    have j1 : Integrable (fun ω => (B t ω - B s ω) ^ 4 -
      2 * ((t : ℝ) - s) * (B t ω - B s ω) ^ 2) P := (hint 4).sub i2
    rw [integral_add j1 i0, integral_sub (hint 4) i2, integral_const_mul, h2, h4,
      integral_const, probReal_univ, one_smul]
    ring

end Moments

/-! ### Quadratic variation -/

section Quadratic

/-- A partition `0 = t_0 < t_1 < ⋯ < t_m = t`. Only the values `t_0, …, t_m` have a meaning. -/
structure BrownPartition (t : ℝ≥0) where
  /-- The number `m` of the pieces. -/
  size : ℕ
  /-- The points `t_k`. -/
  time : ℕ → ℝ≥0
  time_zero : time 0 = 0
  time_size : time size = t
  time_lt : ∀ k < size, time k < time (k + 1)

variable {t : ℝ≥0}

/-- The mesh `|π| = max_k (t_k - t_{k-1})`. -/
def BrownPartition.mesh (p : BrownPartition t) : ℝ≥0 :=
  (Finset.range p.size).sup fun k => p.time (k + 1) - p.time k

/-- The sum of squares `Q(f, π) = ∑_k (f(t_k) - f(t_{k-1}))²`. -/
def brownQuad (f : ℝ≥0 → ℝ) (p : BrownPartition t) : ℝ :=
  ∑ k ∈ Finset.range p.size, (f (p.time (k + 1)) - f (p.time k)) ^ 2

/-- **Definition (quadratic variation).** Let `f : [0, t] → ℝ`, and let `π` be a partition
`0 = t_0 < t_1 < ⋯ < t_m = t` with the mesh `|π| = max_k (t_k - t_{k-1})`. Put
`Q(f, π) = ∑_k (f(t_k) - f(t_{k-1}))²`. If `Q(f, π_n) → q` along a sequence of partitions with
`|π_n| → 0`, then `f` has the quadratic variation `q` on `[0, t]` along `(π_n)`.

In Lean: `f` is a function on `[0, ∞)`, and only its values on `[0, t]` occur. The mesh is
`BrownPartition.mesh`, and `Q(f, π)` is `brownQuad`. -/
@[book "def:brown-quadratic-variation"]
def BrownQuadraticVariation (f : ℝ≥0 → ℝ) (p : ℕ → BrownPartition t) (q : ℝ) : Prop :=
  Tendsto (fun n => (p n).mesh) atTop (𝓝 0) ∧ Tendsto (fun n => brownQuad f (p n)) atTop (𝓝 q)

theorem BrownPartition.sum_step (p : BrownPartition t) :
    ∑ k ∈ Finset.range p.size, ((p.time (k + 1) : ℝ) - p.time k) = t := by
  rw [Finset.sum_range_sub (fun k => (p.time k : ℝ)), p.time_zero, p.time_size, NNReal.coe_zero,
    sub_zero]

theorem BrownPartition.step_le (p : BrownPartition t) {k : ℕ} (hk : k < p.size) :
    (p.time (k + 1) : ℝ) - p.time k ≤ p.mesh := by
  have h1 : p.time (k + 1) - p.time k ≤ p.mesh :=
    Finset.le_sup (f := fun k => p.time (k + 1) - p.time k) (Finset.mem_range.2 hk)
  rw [← NNReal.coe_sub (p.time_lt k hk).le]
  exact NNReal.coe_le_coe.2 h1

theorem BrownPartition.sum_sq_le (p : BrownPartition t) :
    ∑ k ∈ Finset.range p.size, ((p.time (k + 1) : ℝ) - p.time k) ^ 2 ≤ p.mesh * t := by
  rw [← p.sum_step, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 := p.step_le (Finset.mem_range.1 hk)
  have h2 : (0 : ℝ) ≤ (p.time (k + 1) : ℝ) - p.time k :=
    sub_nonneg.2 (NNReal.coe_le_coe.2 (p.time_lt k (Finset.mem_range.1 hk)).le)
  rw [sq]
  exact mul_le_mul_of_nonneg_right h1 h2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The second moment of a sum of the centred squares of the increments. -/
theorem brown_quad_sum [IsProbabilityMeasure P] (h : IsPreBrownianReal B P)
    {u : ℕ → ℝ≥0} {m : ℕ} (hu : ∀ k < m, u k ≤ u (k + 1)) :
    ∀ n ≤ m,
      MemLp (fun ω => ∑ k ∈ Finset.range n,
        ((B (u (k + 1)) ω - B (u k) ω) ^ 2 - ((u (k + 1) : ℝ) - u k))) 2 P ∧
      ∫ ω, (∑ k ∈ Finset.range n,
        ((B (u (k + 1)) ω - B (u k) ω) ^ 2 - ((u (k + 1) : ℝ) - u k))) ^ 2 ∂P =
        2 * ∑ k ∈ Finset.range n, ((u (k + 1) : ℝ) - u k) ^ 2 := by
  have hmono : ∀ n ≤ m, ∀ k ≤ n, u k ≤ u n := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      rw [Nat.le_zero.1 hk]
    | succ n ih =>
      intro hn k hk
      rcases Nat.le_succ_iff.1 hk with h1 | h1
      · exact (ih (Nat.le_of_succ_le hn) k h1).trans (hu n hn)
      · rw [h1]
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨memLp_const 0, ?_⟩
    simp
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨h3, h4, h5⟩ := brown_sq_moments h (hu n hn)
    let S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n,
      ((B (u (k + 1)) ω - B (u k) ω) ^ 2 - ((u (k + 1) : ℝ) - u k))
    let Y : Ω → ℝ := fun ω => (B (u (n + 1)) ω - B (u n) ω) ^ 2 - ((u (n + 1) : ℝ) - u n)
    have hSm : Measurable[brownPast B (u n)] S := by
      refine Finset.measurable_fun_sum _ fun k hk => ?_
      have hk1 := Finset.mem_range.1 hk
      have hn1 := Nat.le_of_succ_le hn
      exact (((brown_past_measurable B (hmono n hn1 (k + 1) hk1)).sub
        (brown_past_measurable B (hmono n hn1 k hk1.le))).pow_const 2).sub_const _
    have hind : IndepFun S Y P := by
      have h6 := brown_increment_indep h (hu n hn)
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h6 ?_) hSm.comap_le
      have h7 : Measurable fun x : ℝ => x ^ 2 - ((u (n + 1) : ℝ) - u n) := by fun_prop
      have h8 : Y = (fun x : ℝ => x ^ 2 - ((u (n + 1) : ℝ) - u n)) ∘
          fun ω => B (u (n + 1)) ω - B (u n) ω := rfl
      rw [h8, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono h7.comap_le
    have hsum : ∀ ω, ∑ k ∈ Finset.range (n + 1),
        ((B (u (k + 1)) ω - B (u k) ω) ^ 2 - ((u (k + 1) : ℝ) - u k)) = S ω + Y ω := fun ω =>
      Finset.sum_range_succ _ _
    have h6 : ∫ ω, S ω * Y ω ∂P = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable
        h3.aestronglyMeasurable]
      have h7 : ∫ ω, Y ω ∂P = 0 := h4
      rw [h7, mul_zero]
    have hSY : Integrable (fun ω => S ω * Y ω) P := h1.integrable_mul h3
    simp only [hsum]
    refine ⟨h1.add h3, ?_⟩
    have h7 : ∀ ω, (S ω + Y ω) ^ 2 = S ω ^ 2 + 2 * (S ω * Y ω) + Y ω ^ 2 := fun ω => by ring
    have i1 : Integrable (fun ω => S ω ^ 2) P := h1.integrable_sq
    have i2 : Integrable (fun ω => Y ω ^ 2) P := h3.integrable_sq
    simp only [h7]
    have j1 : Integrable (fun ω => S ω ^ 2 + 2 * (S ω * Y ω)) P := i1.add (hSY.const_mul 2)
    rw [integral_add j1 i2, integral_add i1 (hSY.const_mul 2),
      integral_const_mul, h6, Finset.sum_range_succ, mul_add]
    have h8 : ∫ ω, S ω ^ 2 ∂P = 2 * ∑ k ∈ Finset.range n, ((u (k + 1) : ℝ) - u k) ^ 2 := h2
    have h9 : ∫ ω, Y ω ^ 2 ∂P = 2 * ((u (n + 1) : ℝ) - u n) ^ 2 := h5
    rw [h8, h9]
    ring

/-- **Theorem (quadratic variation of Brownian motion).** Let `B` be a Brownian motion, `t > 0`, and
`(π_n)` partitions of `[0, t]` with `|π_n| → 0`. Then
`E[(Q(B, π_n) - t)²] = 2 ∑_k (t_k - t_{k-1})² ≤ 2 |π_n| t → 0`. If `∑_n |π_n| < ∞`, for instance for
the dyadic partitions, then `Q(B, π_n) → t` almost surely. -/
@[book "thm:brown-quadratic-variation"]
theorem brown_quadratic_variation [IsProbabilityMeasure P] (hB : BrownMotion B P) (t : ℝ≥0) :
    (∀ p : BrownPartition t,
      Integrable (fun ω => (brownQuad (fun s => B s ω) p - t) ^ 2) P ∧
      ∫ ω, (brownQuad (fun s => B s ω) p - t) ^ 2 ∂P =
        2 * ∑ k ∈ Finset.range p.size, ((p.time (k + 1) : ℝ) - p.time k) ^ 2 ∧
      2 * ∑ k ∈ Finset.range p.size, ((p.time (k + 1) : ℝ) - p.time k) ^ 2 ≤ 2 * p.mesh * t) ∧
    ∀ p : ℕ → BrownPartition t, Tendsto (fun n => (p n).mesh) atTop (𝓝 0) →
      Tendsto (fun n => ∫ ω, (brownQuad (fun s => B s ω) (p n) - t) ^ 2 ∂P) atTop (𝓝 0) ∧
      ((Summable fun n => (p n).mesh) →
        ∀ᵐ ω ∂P, BrownQuadraticVariation (fun s => B s ω) p t) := by
  have h := (brown_laws_iff.1 hB.laws).2
  have h1 : ∀ p : BrownPartition t,
      Integrable (fun ω => (brownQuad (fun s => B s ω) p - t) ^ 2) P ∧
      ∫ ω, (brownQuad (fun s => B s ω) p - t) ^ 2 ∂P =
        2 * ∑ k ∈ Finset.range p.size, ((p.time (k + 1) : ℝ) - p.time k) ^ 2 ∧
      2 * ∑ k ∈ Finset.range p.size, ((p.time (k + 1) : ℝ) - p.time k) ^ 2 ≤
        2 * p.mesh * t := by
    intro p
    obtain ⟨h2, h3⟩ := brown_quad_sum h (u := p.time) (m := p.size)
      (fun k hk => (p.time_lt k hk).le) p.size le_rfl
    have h4 : ∀ ω, ∑ k ∈ Finset.range p.size, ((B (p.time (k + 1)) ω - B (p.time k) ω) ^ 2 -
        ((p.time (k + 1) : ℝ) - p.time k)) = brownQuad (fun s => B s ω) p - t := fun ω => by
      rw [Finset.sum_sub_distrib, p.sum_step]
      rfl
    simp only [h4] at h2 h3
    refine ⟨h2.integrable_sq, h3, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left p.sum_sq_le zero_le_two
  refine ⟨h1, fun p hp => ⟨?_, fun hs => ?_⟩⟩
  · have h2 : Tendsto (fun n => 2 * ((p n).mesh : ℝ) * t) atTop (𝓝 (2 * ((0 : ℝ≥0) : ℝ) * t)) :=
      ((NNReal.tendsto_coe.2 hp).const_mul 2).mul_const _
    rw [NNReal.coe_zero, mul_zero, zero_mul] at h2
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) h2
    rw [(h1 (p n)).2.1]
    exact (h1 (p n)).2.2
  · have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal ((brownQuad (fun s => B s ω) (p n) - t) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * (p n).mesh * t) := fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (h1 (p n)).1 (ae_of_all _ fun ω => sq_nonneg _),
        (h1 (p n)).2.1]
      exact ENNReal.ofReal_le_ofReal (h1 (p n)).2.2
    have h3 : Summable fun n => 2 * ((p n).mesh : ℝ) * t :=
      ((NNReal.summable_coe.2 hs).mul_left 2).mul_right _
    have h4 : ∑' n, ∫⁻ ω, ENNReal.ofReal ((brownQuad (fun s => B s ω) (p n) - t) ^ 2) ∂P ≠ ∞ :=
      ne_top_of_le_ne_top h3.tsum_ofReal_ne_top (tsum_le_tsum (Pi.le_def.2 h2))
    have h5 := brown_tendsto_of_tsum
      (fun n => (h1 (p n)).1.1.aemeasurable.ennreal_ofReal) h4
    filter_upwards [h5] with ω hω
    refine ⟨hp, ?_⟩
    have h6 : Tendsto (fun n => (brownQuad (fun s => B s ω) (p n) - t) ^ 2) atTop (𝓝 0) := by
      have h7 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
      rw [ENNReal.toReal_zero] at h7
      exact h7.congr fun n => ENNReal.toReal_ofReal (sq_nonneg _)
    have h8 : Tendsto (fun n => |brownQuad (fun s => B s ω) (p n) - t|) atTop (𝓝 0) := by
      have h9 := (Real.continuous_sqrt.tendsto 0).comp h6
      rw [Real.sqrt_zero] at h9
      exact h9.congr fun n => Real.sqrt_sq_eq_abs _
    exact tendsto_iff_dist_tendsto_zero.2 h8

end Quadratic

/-! ### Unbounded variation -/

section Variation

/-- The dyadic partition of `[0, r]` with `2^n` pieces. -/
noncomputable def brownUniform {r : ℝ≥0} (hr : 0 < r) (n : ℕ) : BrownPartition r where
  size := 2 ^ n
  time k := k * (r / (2 ^ n : ℕ))
  time_zero := by rw [Nat.cast_zero, zero_mul]
  time_size := mul_div_cancel₀ r (Nat.cast_ne_zero.2 (by positivity))
  time_lt k _ := by
    rw [Nat.cast_succ, add_mul, one_mul]
    exact lt_add_of_pos_right _ (div_pos hr (Nat.cast_pos.2 (by positivity)))

theorem brown_uniform_mesh {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    (brownUniform hr n).mesh ≤ r / (2 ^ n : ℕ) := by
  refine Finset.sup_le fun k _ => ?_
  change ((k + 1 : ℕ) : ℝ≥0) * (r / (2 ^ n : ℕ)) - k * (r / (2 ^ n : ℕ)) ≤ _
  rw [Nat.cast_succ, add_mul, one_mul, add_tsub_cancel_left]

theorem brown_uniform_summable (r : ℝ≥0) : Summable fun n : ℕ => r / ((2 ^ n : ℕ) : ℝ≥0) := by
  have h1 : Summable fun n : ℕ => r * (1 / 2 : ℝ≥0) ^ n :=
    (NNReal.summable_geometric (by
      rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_two]
      norm_num)).mul_left r
  refine h1.congr fun n => ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, div_eq_mul_inv]

/-- A continuous path with a positive quadratic variation has an infinite total variation. -/
theorem brown_variation_top {w : ℝ≥0 → ℝ} (hw : Continuous w) (s : ℝ≥0) {r : ℝ≥0} (hr : 0 < r)
    (hQ : Tendsto (fun n => brownQuad (fun u => w (s + u) - w s) (brownUniform hr n)) atTop
      (𝓝 (r : ℝ))) : eVariationOn w (Icc s (s + r)) = ∞ := by
  by_contra hV
  set V : ℝ := (eVariationOn w (Icc s (s + r))).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have key : ∀ ε : ℝ, 0 < ε → (r : ℝ) ≤ ε * V := by
    intro ε hε
    have huc : UniformContinuousOn w (Icc s (s + r)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hw.continuousOn
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff_le.1 huc ε hε
    have hmesh : ∀ᶠ n : ℕ in atTop, ((r / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ δ := by
      have h1 := NNReal.tendsto_coe.2
        (NNReal.tendsto_atTop_zero_of_summable (brown_uniform_summable r))
      exact (h1.eventually (gt_mem_nhds hδ)).mono fun n hn => hn.le
    refine le_of_tendsto hQ (hmesh.mono fun n hn => ?_)
    set d : ℝ≥0 := r / ((2 ^ n : ℕ) : ℝ≥0) with hddef
    let u : ℕ → ℝ≥0 := fun k => s + k * d
    have hstep : ∀ k, u (k + 1) = u k + d := fun k => by
      change s + ((k + 1 : ℕ) : ℝ≥0) * d = s + k * d + d
      rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
    have hu : Monotone u := monotone_nat_of_le_succ fun k => by
      rw [hstep]
      exact le_self_add
    have hend : u (2 ^ n) = s + r := by
      change s + ((2 ^ n : ℕ) : ℝ≥0) * d = s + r
      rw [hddef, mul_div_cancel₀ r (Nat.cast_ne_zero.2 (by positivity))]
    have hus : ∀ k ≤ 2 ^ n, u k ∈ Icc s (s + r) := fun k hk =>
      ⟨le_self_add, (hu hk).trans hend.le⟩
    have hsum : ∑ k ∈ Finset.range (2 ^ n), |w (u (k + 1)) - w (u k)| ≤ V := by
      have h1 := ENNReal.toReal_mono hV
        (eVariationOn.sum_le_of_monotoneOn_Iic (f := w) (hu.monotoneOn _) hus)
      rw [ENNReal.toReal_sum fun _ _ => edist_ne_top _ _] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h1
      rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
    calc brownQuad (fun u => w (s + u) - w s) (brownUniform hr n)
        = ∑ k ∈ Finset.range (2 ^ n), (w (u (k + 1)) - w (u k)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          change ((w (u (k + 1)) - w s) - (w (u k) - w s)) ^ 2 = _
          rw [sub_sub_sub_cancel_right]
      _ ≤ ∑ k ∈ Finset.range (2 ^ n), ε * |w (u (k + 1)) - w (u k)| := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := Finset.mem_range.1 hk
          have h1 : dist (u (k + 1)) (u k) ≤ δ := by
            rw [NNReal.dist_eq, hstep, NNReal.coe_add, add_sub_cancel_left,
              NNReal.abs_eq]
            exact hn
          have h2 := hd _ (hus (k + 1) hk1) _ (hus k hk1.le) h1
          rw [Real.dist_eq] at h2
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = ε * ∑ k ∈ Finset.range (2 ^ n), |w (u (k + 1)) - w (u k)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ε * V := mul_le_mul_of_nonneg_left hsum hε.le
  have hr0 : (0 : ℝ) < r := hr
  have h1 := key (r / (V + 1)) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Proposition (unbounded variation).** Almost surely, `B` has infinite total variation on every
interval `[s, t]` with `s < t`. -/
@[book "prop:brown-unbounded-variation"]
theorem brown_unbounded_variation [IsProbabilityMeasure P] (hB : BrownMotion B P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → eVariationOn (fun u => B u ω) (Icc s t) = ∞ := by
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hq : Dense (range q) := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have h1 : ∀ᵐ ω ∂P, ∀ i j, q i < q j →
      eVariationOn (fun u => B u ω) (Icc (q i) (q j)) = ∞ := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : q i < q j
    · have hr : 0 < q j - q i := tsub_pos_of_lt hij
      have hS : BrownMotion (fun t ω => B (q i + t) ω - B (q i) ω) P :=
        ((brown_invariance hB).2.2.1 (q i)).1
      have hs := brown_uniform_summable (q j - q i)
      have hsum : Summable fun n => (brownUniform hr n).mesh :=
        NNReal.summable_of_le (fun n => brown_uniform_mesh hr n) hs
      have h2 := ((brown_quadratic_variation hS (q j - q i)).2 (brownUniform hr)
        (NNReal.tendsto_atTop_zero_of_summable hsum)).2 hsum
      filter_upwards [h2, hB.continuous] with ω h3 hω _
      have h4 := brown_variation_top hω (q i) hr h3.2
      rwa [add_tsub_cancel_of_le hij.le] at h4
    · exact ae_of_all _ fun ω h => absurd h hij
  filter_upwards [h1] with ω hω s t hst
  obtain ⟨_, ⟨i, rfl⟩, hi1, hi2⟩ := hq.exists_between hst
  obtain ⟨_, ⟨j, rfl⟩, hj1, hj2⟩ := hq.exists_between hi2
  refine top_le_iff.1 ?_
  rw [← hω i j hj1]
  exact eVariationOn.mono _ (Icc_subset_Icc hi1.le hj2.le)

end Variation

/-! ### No derivative anywhere -/

section Nowhere

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The density of `N(0, v)` is at most `1 / √v`. -/
theorem brown_gaussian_Icc {v : ℝ≥0} (hv : v ≠ 0) {x y : ℝ} (hxy : x ≤ y) :
    gaussianReal 0 v (Icc x y) ≤ ENNReal.ofReal ((y - x) / √v) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hpdf : ∀ u : ℝ, ‖gaussianPDFReal 0 v u‖ ≤ (√(v : ℝ))⁻¹ := by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 v u), gaussianPDFReal]
    have h1 : Real.exp (-(u - 0) ^ 2 / (2 * v)) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    have h2 : √(v : ℝ) ≤ √(2 * Real.pi * v) := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith [Real.two_le_pi]
    calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-(u - 0) ^ 2 / (2 * v))
        ≤ (√(2 * Real.pi * v))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (√(v : ℝ))⁻¹ := by
          rw [mul_one]
          exact inv_anti₀ (Real.sqrt_pos.2 hv0) h2
  rw [gaussianReal_apply_eq_integral 0 hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc x y)
    (f := gaussianPDFReal 0 v) (C := (√(v : ℝ))⁻¹) measure_Icc_lt_top fun u _ => hpdf u
  refine (le_abs_self _).trans (h3.trans (le_of_eq ?_))
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hxy), mul_comm,
    div_eq_mul_inv]

theorem brown_gaussian_small {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    gaussianReal 0 v {x | |x| ≤ c} ≤ ENNReal.ofReal (2 * c / √v) := by
  have hset : {x : ℝ | |x| ≤ c} = Icc (-c) c := by
    ext x
    change |x| ≤ c ↔ -c ≤ x ∧ x ≤ c
    exact abs_le
  have h1 : c - -c = 2 * c := by ring
  rw [hset, ← h1]
  exact brown_gaussian_Icc hv (by linarith)

/-- The event that the increment over the piece `[j/n, (j+1)/n]` is at most `c`. -/
def brownFlat (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (n j : ℕ) : Set Ω :=
  {ω | |B (((j + 1 : ℕ) : ℝ≥0) / n) ω - B ((j : ℝ≥0) / n) ω| ≤ c}

theorem brown_flat_grid (n j : ℕ) : (j : ℝ≥0) / n ≤ ((j + 1 : ℕ) : ℝ≥0) / n :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ j)) zero_le

theorem brown_flat_past (B : ℝ≥0 → Ω → ℝ) (c : ℝ) (n j : ℕ) {t : ℝ≥0}
    (ht : ((j + 1 : ℕ) : ℝ≥0) / n ≤ t) : MeasurableSet[brownPast B t] (brownFlat B c n j) := by
  have h1 : Measurable[brownPast B t] fun ω =>
      B (((j + 1 : ℕ) : ℝ≥0) / n) ω - B ((j : ℝ≥0) / n) ω :=
    (brown_past_measurable B ht).sub (brown_past_measurable B ((brown_flat_grid n j).trans ht))
  have h2 : MeasurableSet {x : ℝ | |x| ≤ c} := measurableSet_le measurable_norm measurable_const
  exact h1 h2

theorem brown_flat_measure (h : IsPreBrownianReal B P) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n)
    (j : ℕ) : P (brownFlat B c n j) ≤ ENNReal.ofReal (2 * c * √n) := by
  have hl := brown_law_sub h (brown_flat_grid n j)
  have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hv : ((j + 1 : ℕ) : ℝ≥0) / n - (j : ℝ≥0) / n = 1 / n := by
    rw [Nat.cast_succ, add_div, add_tsub_cancel_left]
  rw [hv] at hl
  have h2 : MeasurableSet {x : ℝ | |x| ≤ c} := measurableSet_le measurable_norm measurable_const
  have h3 : P (brownFlat B c n j) = gaussianReal 0 (1 / n) {x | |x| ≤ c} := by
    rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable h2]
    rfl
  rw [h3]
  refine (brown_gaussian_small (one_div_ne_zero hn0) hc).trans (le_of_eq ?_)
  congr 1
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, one_div, Real.sqrt_inv, div_inv_eq_mul]

/-- Three increments in a row are independent. -/
theorem brown_flat_three (h : IsPreBrownianReal B P) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n)
    (j : ℕ) : P (brownFlat B c n j ∩ brownFlat B c n (j + 1) ∩ brownFlat B c n (j + 2)) ≤
      ENNReal.ofReal (2 * c * √n) ^ 3 := by
  have hstep : ∀ (i : ℕ) (A : Set Ω), MeasurableSet[brownPast B ((i : ℝ≥0) / n)] A →
      P (A ∩ brownFlat B c n i) = P A * P (brownFlat B c n i) := by
    intro i A hA
    refine (Indep_iff _ _ _).1 (brown_increment_indep h (brown_flat_grid n i)) _ _ hA ?_
    exact ⟨{x : ℝ | |x| ≤ c}, measurableSet_le measurable_norm measurable_const, rfl⟩
  have h1 := brown_flat_past B c n j (le_refl _)
  have h2 := brown_flat_past B c n (j + 1) (le_refl _)
  have h3 : MeasurableSet[brownPast B (((j + 2 : ℕ) : ℝ≥0) / n)]
      (brownFlat B c n j ∩ brownFlat B c n (j + 1)) :=
    (brown_flat_past B c n j (brown_flat_grid n (j + 1))).inter h2
  rw [hstep (j + 2) _ h3, hstep (j + 1) _ h1, pow_succ, pow_two]
  exact mul_le_mul' (mul_le_mul' (brown_flat_measure h hc hn j) (brown_flat_measure h hc hn _))
    (brown_flat_measure h hc hn _)

/-- The event `Ω_{M,n}` of the proof, for the points of `[0, T)`. -/
noncomputable def brownRough (B : ℝ≥0 → Ω → ℝ) (T M n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (T * n), (brownFlat B (8 * M / n) n (k + 1) ∩
    brownFlat B (8 * M / n) n (k + 1 + 1) ∩ brownFlat B (8 * M / n) n (k + 1 + 2))

theorem brown_rough_measure (h : IsPreBrownianReal B P) (T M : ℕ) {n : ℕ} (hn : 0 < n) :
    P (brownRough B T M n) ≤ ENNReal.ofReal (T * (16 * M) ^ 3 / √n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hc : (0 : ℝ) ≤ 8 * M / n := by positivity
  refine (measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun k _ => brown_flat_three h hc hn (k + 1)).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have h1 : 2 * (8 * (M : ℝ) / n) * √n = 16 * M / √n := by
    have h0 : ∀ m s x : ℝ, s ≠ 0 → x = s * s → 2 * (8 * m / x) * s = 16 * m / s := by
      intro m s x hs hx
      have e : 2 * (8 * m / (s * s)) * s * s = 16 * (m / (s * s) * (s * s)) := by ring
      rw [hx, eq_div_iff hs, e, div_mul_cancel₀ m (mul_ne_zero hs hs)]
    exact h0 M (√n) n hs.ne' hss.symm
  rw [h1, Nat.cast_mul]
  have h2 : ∀ x y s : ℝ, s ≠ 0 → y * (s * s) * (x / s) ^ 3 = y * x ^ 3 / s := by
    intro x y s hs
    field_simp
  rw [← h2 (16 * M) T _ hs.ne', hss]

/-- A path that moves at most linearly on the right of a point lies in all the events `Ω_{M,n}` with
large `n`. -/
theorem brown_rough_mem {ω : Ω} {t : ℝ≥0} {T M : ℕ} (hT : t < T) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : ℝ≥0, t ≤ s → (s : ℝ) - t < δ → |B s ω - B t ω| ≤ M * ((s : ℝ) - t)) :
    ∃ m : ℕ, ∀ n, m ≤ n → 0 < n → ω ∈ brownRough B T M n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
  refine ⟨m, fun n hmn hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnn : (0 : ℝ≥0) < n := Nat.cast_pos.2 hn
  have h4 : 4 / (n : ℝ) < δ := by
    have h1 : 4 / δ < n := hm.trans_le (Nat.cast_le.2 hmn)
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hn0]
    linarith
  set k : ℕ := ⌊t * n⌋₊ with hk
  have hk1 : (k : ℝ) ≤ t * n := by
    have h1 : (k : ℝ≥0) ≤ t * n := Nat.floor_le zero_le
    exact_mod_cast h1
  have hk2 : (t : ℝ) * n < k + 1 := by
    have h1 : t * n < (k : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast h1
  have hkT : k < T * n := by
    have h1 : (k : ℝ) < T * n := by
      refine hk1.trans_lt (mul_lt_mul_of_pos_right ?_ hn0)
      exact_mod_cast hT
    exact_mod_cast h1
  have hpt : ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      |B (((k + i : ℕ) : ℝ≥0) / n) ω - B t ω| ≤ 4 * M / n := by
    intro i hi1 hi4
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have h2 : (i : ℝ) ≤ 4 := by exact_mod_cast hi4
    have h3 : (((((k + i : ℕ) : ℝ≥0) / n : ℝ≥0)) : ℝ) = ((k : ℝ) + i) / n := by
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_add]
    have h5 : (t : ℝ) ≤ ((k : ℝ) + i) / n := by
      rw [le_div_iff₀ hn0]
      linarith
    have h6 : ((k : ℝ) + i) / n - t ≤ 4 / n := by
      rw [sub_le_iff_le_add, div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
      linarith
    have h7 := h (((k + i : ℕ) : ℝ≥0) / n) (by rw [← NNReal.coe_le_coe, h3]; exact h5)
      (by rw [h3]; linarith)
    rw [h3] at h7
    refine h7.trans ((mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg M)).trans (le_of_eq ?_))
    ring
  have hfl : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ω ∈ brownFlat B (8 * M / n) n (k + i) := by
    intro i hi1 hi3
    have h1 := hpt i hi1 (by lia)
    have h2 := hpt (i + 1) (by lia) (by lia)
    change |B (((k + (i + 1) : ℕ) : ℝ≥0) / n) ω - B (((k + i : ℕ) : ℝ≥0) / n) ω| ≤ 8 * M / n
    have h3 : (8 : ℝ) * M / n = 4 * M / n + 4 * M / n := by ring
    rw [h3]
    refine (abs_sub_le _ (B t ω) _).trans (add_le_add h2 ?_)
    rw [abs_sub_comm]
    exact h1
  refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hkT)) ?_
  exact ⟨⟨hfl 1 le_rfl (by lia), hfl 2 (by lia) (by lia)⟩, hfl 3 (by lia) le_rfl⟩

/-- Almost surely, at no point does the path move at most linearly on the right. -/
theorem brown_not_lipschitz [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ (T M m : ℕ), ¬ ∀ n, m ≤ n → 0 < n → ω ∈ brownRough B T M n := by
  refine ae_all_iff.2 fun T => ae_all_iff.2 fun M => ae_all_iff.2 fun m => ?_
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((T : ℝ) * (16 * M) ^ 3 / √n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (T : ℝ) * (16 * M) ^ 3 / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rwa [ENNReal.ofReal_zero] at h3
  have h2 : P {ω | ∀ n, m ≤ n → 0 < n → ω ∈ brownRough B T M n} ≤ 0 := by
    refine ge_of_tendsto h1 (eventually_atTop.2 ⟨max m 1, fun n hn => ?_⟩)
    have hn1 : 0 < n := (le_max_right m 1).trans hn
    refine le_trans (measure_mono fun ω hω => ?_) (brown_rough_measure h T M hn1)
    exact hω n ((le_max_left m 1).trans hn) hn1
  rw [ae_iff]
  simp only [not_not]
  exact le_antisymm h2 zero_le

/-- **Theorem (nowhere differentiability).** Almost surely, the path `t ↦ B_t` has a finite
derivative at no point of `[0, ∞)`.

In Lean: the path is the function `x ↦ B_x` on the set `[0, ∞)` of real numbers, and the derivative
is taken within this set. At `t = 0` it is the derivative from the right. -/
@[book "thm:brown-nowhere-differentiable"]
theorem brown_nowhere_differentiable [IsProbabilityMeasure P] (hB : BrownMotion B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      ¬ DifferentiableWithinAt ℝ (fun x : ℝ => B x.toNNReal ω) (Ici 0) t := by
  have h := (brown_laws_iff.1 hB.laws).2
  filter_upwards [brown_not_lipschitz h] with ω hω t ht hd
  obtain ⟨c, hc⟩ := hd.hasFDerivWithinAt.isBigO_sub.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hc
  obtain ⟨M, hM⟩ := exists_nat_ge c
  obtain ⟨T, hT⟩ := exists_nat_gt t.toNNReal
  obtain ⟨m, hm⟩ := brown_rough_mem (B := B) (ω := ω) (M := M) hT hδ fun s hs hsδ => by
    have hs1 : t ≤ s := (Real.toNNReal_le_iff_le_coe).1 hs
    rw [Real.coe_toNNReal t ht] at hsδ ⊢
    have h1 : (s : ℝ) ∈ Metric.ball t δ ∩ Ici 0 := by
      refine ⟨?_, s.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs1)]
      exact hsδ
    have h2 : ‖B (s : ℝ).toNNReal ω - B t.toNNReal ω‖ ≤ c * ‖(s : ℝ) - t‖ := hball h1
    rw [Real.toNNReal_coe, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hs1)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hM (sub_nonneg.2 hs1))
  exact hω T M m hm

end Nowhere

end Math3.P3
