/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch13Invariance
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-!
# P3 Chapter 13: martingales of Brownian motion and the exit from an interval

This module states and proves results of Chapter 13 of the volume P3.

* The three martingales of Brownian motion.
* The exit from an interval.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Martingales -/

section Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The filtration `ℱ_t = σ(B_s : s ≤ t)`. -/
def brownFiltration (hB : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ where
  seq := brownPast B
  mono' := brown_past_mono B
  le' := brown_past_le hB

/-- The conditional expectation of `g + h₁ k₁ + h₂ k₂` when `g`, `h₁`, `h₂` are known and `k₁`, `k₂`
are independent of the past. -/
theorem brown_condExp_split [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hle : m ≤ mΩ)
    {f g h₁ h₂ k₁ k₂ : Ω → ℝ} {c₁ c₂ : ℝ} (hg : StronglyMeasurable[m] g) (hgi : Integrable g P)
    (hh₁ : StronglyMeasurable[m] h₁) (hh₂ : StronglyMeasurable[m] h₂) (hk₁ : Integrable k₁ P)
    (hk₂ : Integrable k₂ P) (hi₁ : Integrable (fun ω => h₁ ω * k₁ ω) P)
    (hi₂ : Integrable (fun ω => h₂ ω * k₂ ω) P)
    (hc₁ : P[k₁ | m] =ᵐ[P] fun _ => c₁) (hc₂ : P[k₂ | m] =ᵐ[P] fun _ => c₂)
    (hf : ∀ ω, f ω = g ω + h₁ ω * k₁ ω + h₂ ω * k₂ ω) :
    P[f | m] =ᵐ[P] fun ω => g ω + h₁ ω * c₁ + h₂ ω * c₂ := by
  have hf' : f = g + h₁ * k₁ + h₂ * k₂ := funext hf
  have hi₁ : Integrable (h₁ * k₁) P := hi₁
  have hi₂ : Integrable (h₂ * k₂) P := hi₂
  rw [hf']
  have h1 := condExp_add (hgi.add hi₁) hi₂ m
  have h2 := condExp_add hgi hi₁ m
  have h3 : P[g | m] = g := condExp_of_stronglyMeasurable hle hg hgi
  have h4 := condExp_mul_of_stronglyMeasurable_left hh₁ hi₁ hk₁
  have h5 := condExp_mul_of_stronglyMeasurable_left hh₂ hi₂ hk₂
  filter_upwards [h1, h2, h4, h5, hc₁, hc₂] with ω h1 h2 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, Pi.mul_apply, Pi.mul_apply, h6, h7]

/-- A function of an increment after the time `s` has a constant conditional expectation. -/
theorem brown_condExp_increment [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    P[fun ω => φ (B t ω - B s ω) | brownPast B s] =ᵐ[P]
      fun _ => ∫ ω, φ (B t ω - B s ω) ∂P := by
  have hD : Measurable fun ω => B t ω - B s ω := (hm t).sub (hm s)
  refine condExp_indep_eq hD.comap_le (brown_past_le hm s) ?_
    (brown_increment_indep h hst).symm
  exact (hφ.comp (comap_measurable _)).stronglyMeasurable

theorem brown_increment_moments [IsProbabilityMeasure P] (h : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hst : s ≤ t) : ∫ ω, (B t ω - B s ω) ∂P = 0 ∧
      ∫ ω, (B t ω - B s ω) ^ 2 ∂P = (t : ℝ) - s := by
  have h1 := h.shift s
  have h2 := h1.integral_eval (t - s)
  have h3 := brown_second_moment h1 (t - s)
  rw [add_tsub_cancel_of_le hst] at h2 h3
  rw [NNReal.coe_sub hst] at h3
  exact ⟨h2, h3⟩

theorem brown_exp_integrable {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * X ω)) P := by
  have h1 : Integrable (fun x : ℝ => Real.exp (θ * x)) (P.map X) := by
    rw [h.map_eq]
    exact integrable_exp_mul_gaussianReal θ
  exact h1.comp_aemeasurable h.aemeasurable

theorem brown_condExp_increment_zero [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω => B t ω - B s ω | brownPast B s] =ᵐ[P] fun _ => (0 : ℝ) := by
  have h3 := brown_condExp_increment hm h hst measurable_id
  simp only [id] at h3
  rwa [(brown_increment_moments h hst).1] at h3

theorem brown_martingale_self [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) : Martingale B (brownFiltration hm) P := by
  have hP : ∀ t, StronglyMeasurable[brownPast B t] (B t) := fun t =>
    (brown_past_measurable B le_rfl).stronglyMeasurable
  have hi := h.integrable_eval
  refine ⟨hP, fun s t hst => ?_⟩
  have hD : Integrable (fun ω => B t ω - B s ω) P := (hi t).sub (hi s)
  have i1 : Integrable (fun ω => (1 : ℝ) * (B t ω - B s ω)) P := hD.const_mul 1
  have i2 : Integrable (fun ω => (0 : ℝ) * (B t ω - B s ω)) P := hD.const_mul 0
  have h0 := brown_condExp_increment_zero hm h hst
  have h3 : P[B t | brownPast B s] =ᵐ[P] fun ω => B s ω + 1 * 0 + 0 * 0 :=
    brown_condExp_split (h₁ := fun _ => 1) (h₂ := fun _ => 0) (brown_past_le hm s) (hP s) (hi s)
      stronglyMeasurable_const stronglyMeasurable_const hD hD i1 i2 h0 h0 fun ω => by ring
  exact h3.trans (ae_of_all _ fun ω => by ring)

theorem brown_martingale_sq [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) :
    Martingale (fun t ω => B t ω ^ 2 - (t : ℝ)) (brownFiltration hm) P := by
  have hP : ∀ t, StronglyMeasurable[brownPast B t] (B t) := fun t =>
    (brown_past_measurable B le_rfl).stronglyMeasurable
  have h2 := brown_memLp h
  refine ⟨fun t => ((hP t).pow 2).sub stronglyMeasurable_const, fun s t hst => ?_⟩
  have hD2 : MemLp (fun ω => B t ω - B s ω) 2 P := (h2 t).sub (h2 s)
  have hD : Integrable (fun ω => B t ω - B s ω) P := hD2.integrable one_le_two
  have hQ : Integrable (fun ω => (B t ω - B s ω) ^ 2) P := hD2.integrable_sq
  have hB2 : MemLp (fun ω => 2 * B s ω) 2 P := (h2 s).const_mul 2
  have i1 : Integrable (fun ω => 2 * B s ω * (B t ω - B s ω)) P := hB2.integrable_mul hD2
  have i2 : Integrable (fun ω => (1 : ℝ) * (B t ω - B s ω) ^ 2) P := hQ.const_mul 1
  have hg : StronglyMeasurable[brownPast B s] fun ω => B s ω ^ 2 - (t : ℝ) :=
    ((hP s).pow 2).sub stronglyMeasurable_const
  have hgi : Integrable (fun ω => B s ω ^ 2 - (t : ℝ)) P :=
    (h2 s).integrable_sq.sub (integrable_const _)
  have hh : StronglyMeasurable[brownPast B s] fun ω => 2 * B s ω := (hP s).const_mul 2
  have h4 : P[fun ω => (B t ω - B s ω) ^ 2 | brownPast B s] =ᵐ[P] fun _ => (t : ℝ) - s := by
    have h5 := brown_condExp_increment hm h hst (φ := fun x => x ^ 2) (measurable_id.pow_const 2)
    rwa [(brown_increment_moments h hst).2] at h5
  have h3 : P[fun ω => B t ω ^ 2 - (t : ℝ) | brownPast B s] =ᵐ[P]
      fun ω => B s ω ^ 2 - (t : ℝ) + 2 * B s ω * 0 + 1 * ((t : ℝ) - s) :=
    brown_condExp_split (h₂ := fun _ => 1) (brown_past_le hm s) hg hgi hh stronglyMeasurable_const
      hD hQ i1 i2 (brown_condExp_increment_zero hm h hst) h4 fun ω => by ring
  exact h3.trans (ae_of_all _ fun ω => by ring)

theorem brown_martingale_exp [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t))
    (h : IsPreBrownianReal B P) (θ : ℝ) :
    Martingale (fun t ω => Real.exp (θ * B t ω - θ ^ 2 * t / 2)) (brownFiltration hm) P := by
  have hP : ∀ t, StronglyMeasurable[brownPast B t] (B t) := fun t =>
    (brown_past_measurable B le_rfl).stronglyMeasurable
  have hc : ∀ t : ℝ≥0, Continuous fun x : ℝ => Real.exp (θ * x - θ ^ 2 * t / 2) := fun t => by
    fun_prop
  refine ⟨fun t => (hc t).comp_stronglyMeasurable (hP t), fun s t hst => ?_⟩
  have hl := brown_law_sub h hst
  have h4 : P[fun ω => Real.exp (θ * (B t ω - B s ω)) | brownPast B s] =ᵐ[P]
      fun _ => Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) := by
    have h5 := brown_condExp_increment hm h hst (φ := fun x => Real.exp (θ * x))
      (Real.measurable_exp.comp (measurable_const_mul θ))
    have h6 : ∫ ω, Real.exp (θ * (B t ω - B s ω)) ∂P =
        Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) := by
      have h7 : mgf (fun ω => B t ω - B s ω) P θ =
          Real.exp (0 * θ + ((t - s : ℝ≥0) : ℝ) * θ ^ 2 / 2) := mgf_gaussianReal hl θ
      rw [NNReal.coe_sub hst] at h7
      refine h7.trans (congrArg Real.exp ?_)
      ring
    rwa [h6] at h5
  have hprod : ∀ ω, Real.exp (θ * B s ω - θ ^ 2 * t / 2) * Real.exp (θ * (B t ω - B s ω)) =
      Real.exp (θ * B t ω - θ ^ 2 * t / 2) := fun ω => by
    rw [← Real.exp_add]
    congr 1
    ring
  have hit : Integrable (fun ω => Real.exp (θ * B t ω - θ ^ 2 * t / 2)) P := by
    have h5 : Integrable (fun ω => Real.exp (θ * B t ω) * Real.exp (-(θ ^ 2 * t / 2))) P :=
      (brown_exp_integrable (h.hasLaw_eval t) θ).mul_const _
    refine h5.congr (ae_of_all _ fun ω => ?_)
    change Real.exp (θ * B t ω) * Real.exp (-(θ ^ 2 * t / 2)) = _
    rw [← Real.exp_add, ← sub_eq_add_neg]
  have hD : Integrable (fun ω => Real.exp (θ * (B t ω - B s ω))) P := brown_exp_integrable hl θ
  have i1 : Integrable (fun ω => Real.exp (θ * B s ω - θ ^ 2 * t / 2) *
      Real.exp (θ * (B t ω - B s ω))) P := hit.congr (ae_of_all _ fun ω => (hprod ω).symm)
  have i2 : Integrable (fun ω => (0 : ℝ) * Real.exp (θ * (B t ω - B s ω))) P := hD.const_mul 0
  have h3 : P[fun ω => Real.exp (θ * B t ω - θ ^ 2 * t / 2) | brownPast B s] =ᵐ[P]
      fun ω => 0 + Real.exp (θ * B s ω - θ ^ 2 * t / 2) * Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) +
        0 * Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) :=
    brown_condExp_split (g := fun _ => 0) (h₂ := fun _ => 0) (brown_past_le hm s)
      stronglyMeasurable_const (integrable_const _) ((hc t).comp_stronglyMeasurable (hP s))
      stronglyMeasurable_const hD hD i1 i2 h4 h4 fun ω => by
        rw [hprod ω, zero_mul, add_zero, zero_add]
  refine h3.trans (ae_of_all _ fun ω => ?_)
  change 0 + Real.exp (θ * B s ω - θ ^ 2 * t / 2) * Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) +
    0 * Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) = Real.exp (θ * B s ω - θ ^ 2 * s / 2)
  rw [zero_mul, add_zero, zero_add, ← Real.exp_add]
  congr 1
  ring

/-- **Proposition (martingales of Brownian motion).** The processes `B_t`, `B_t² - t` and, for each
`θ ∈ ℝ`, `exp(θ B_t - θ² t / 2)` are martingales for `(ℱ_t)`. -/
@[book "prop:brown-martingales"]
theorem brown_martingales [IsProbabilityMeasure P] (hB : BrownMotion B P) :
    Martingale B (brownFiltration hB.laws.gaussian.measurable) P ∧
    Martingale (fun t ω => B t ω ^ 2 - t) (brownFiltration hB.laws.gaussian.measurable) P ∧
    ∀ θ : ℝ, Martingale (fun t ω => Real.exp (θ * B t ω - θ ^ 2 * t / 2))
      (brownFiltration hB.laws.gaussian.measurable) P :=
  have h := (brown_laws_iff.1 hB.laws).2
  ⟨brown_martingale_self _ h, brown_martingale_sq _ h, brown_martingale_exp _ h⟩

end Martingales

/-! ### The exit time of a continuous path -/

section Path

variable {w : ℝ≥0 → ℝ} {a b : ℝ}

/-- The exit time `inf {t ≥ 0 : w(t) ∉ (-a, b)}` of a path. -/
noncomputable def brownExitTime (w : ℝ≥0 → ℝ) (a b : ℝ) : ℝ≥0 := sInf {t | w t ∉ Ioo (-a) b}

/-- The path has left the interval by the time `t`. -/
def BrownExited (w : ℝ≥0 → ℝ) (a b : ℝ) (t : ℝ≥0) : Prop := ∃ s ≤ t, w s ∉ Ioo (-a) b

theorem brown_exit_mem (hw : Continuous w) (h : ∃ t, w t ∉ Ioo (-a) b) :
    w (brownExitTime w a b) ∉ Ioo (-a) b :=
  (isOpen_Ioo.isClosed_compl.preimage hw).csInf_mem h (OrderBot.bddBelow _)

theorem brown_exit_le {t : ℝ≥0} (h : w t ∉ Ioo (-a) b) : brownExitTime w a b ≤ t :=
  csInf_le (OrderBot.bddBelow _) h

theorem brown_exited_iff (hw : Continuous w) (h : ∃ t, w t ∉ Ioo (-a) b) (t : ℝ≥0) :
    BrownExited w a b t ↔ brownExitTime w a b ≤ t :=
  ⟨fun ⟨_, hs, h1⟩ => (brown_exit_le h1).trans hs, fun h1 => ⟨_, h1, brown_exit_mem hw h⟩⟩

/-- A path that starts in the interval is at one of the two ends at the exit time. -/
theorem brown_exit_value (hw : Continuous w) (h0 : w 0 ∈ Ioo (-a) b)
    (h : ∃ t, w t ∉ Ioo (-a) b) :
    w (brownExitTime w a b) = -a ∨ w (brownExitTime w a b) = b := by
  have h1 := brown_exit_mem hw h
  have hpos : 0 < brownExitTime w a b := by
    refine pos_iff_ne_zero.2 fun h2 => h1 ?_
    rw [h2]
    exact h0
  have h2 : Iio (brownExitTime w a b) ⊆ w ⁻¹' Icc (-a) b := fun s hs => by
    by_contra h3
    exact absurd (brown_exit_le fun h4 => h3 (Ioo_subset_Icc_self h4)) (not_le.2 hs)
  have h3 : brownExitTime w a b ∈ w ⁻¹' Icc (-a) b := by
    refine closure_minimal h2 (isClosed_Icc.preimage hw) ?_
    have h5 : (Iio (brownExitTime w a b)).Nonempty := ⟨0, hpos⟩
    rw [closure_Iio' h5]
    exact self_mem_Iic
  rcases eq_or_lt_of_le h3.1 with h4 | h4
  · exact Or.inl h4.symm
  · rcases eq_or_lt_of_le h3.2 with h5 | h5
    · exact Or.inr h5
    · exact absurd ⟨h4, h5⟩ h1

open Classical in
/-- The exit time, stopped at the time `N`. -/
noncomputable def brownStop (w : ℝ≥0 → ℝ) (a b : ℝ) (N : ℝ≥0) : ℝ≥0 :=
  if BrownExited w a b N then brownExitTime w a b else N

theorem brown_stop_of_exited {N : ℝ≥0} (h : BrownExited w a b N) :
    brownStop w a b N = brownExitTime w a b := ite_eq_left h

theorem brown_stop_of_not {N : ℝ≥0} (h : ¬ BrownExited w a b N) : brownStop w a b N = N :=
  ite_eq_right h

theorem BrownExited.exists {N : ℝ≥0} (h : BrownExited w a b N) : ∃ t, w t ∉ Ioo (-a) b :=
  let ⟨s, _, hs⟩ := h
  ⟨s, hs⟩

theorem brown_stop_le (hw : Continuous w) (N : ℝ≥0) : brownStop w a b N ≤ N := by
  by_cases h : BrownExited w a b N
  · rw [brown_stop_of_exited h]
    exact (brown_exited_iff hw h.exists N).1 h
  · exact (brown_stop_of_not h).le

theorem brown_stop_mono (hw : Continuous w) : Monotone (brownStop w a b) := by
  intro N M hNM
  by_cases h : BrownExited w a b N
  · have h1 : BrownExited w a b M := let ⟨s, hs, h2⟩ := h; ⟨s, hs.trans hNM, h2⟩
    rw [brown_stop_of_exited h, brown_stop_of_exited h1]
  · rw [brown_stop_of_not h]
    by_cases h1 : BrownExited w a b M
    · rw [brown_stop_of_exited h1]
      exact (not_le.1 fun h2 => h ((brown_exited_iff hw h1.exists N).2 h2)).le
    · rwa [brown_stop_of_not h1]

/-- The path stays in the closed interval up to the stopped time. -/
theorem brown_stop_value (hw : Continuous w) (h0 : w 0 ∈ Ioo (-a) b) (N : ℝ≥0) :
    w (brownStop w a b N) ∈ Icc (-a) b := by
  by_cases h : BrownExited w a b N
  · rw [brown_stop_of_exited h]
    have hab : -a ≤ b := (h0.1.trans h0.2).le
    rcases brown_exit_value hw h0 h.exists with h1 | h1
    · rw [h1]
      exact left_mem_Icc.2 hab
    · rw [h1]
      exact right_mem_Icc.2 hab
  · rw [brown_stop_of_not h]
    by_contra h1
    exact h ⟨N, le_rfl, fun h2 => h1 (Ioo_subset_Icc_self h2)⟩

/-- The first grid time after the stopped time. -/
theorem brown_stop_grid (hw : Continuous w) {N : ℝ≥0} (hN : 0 < N) {K : ℕ} (hK : K ≠ 0) :
    ∃ m ≤ K, (∀ k < K, (k < m ↔ ¬ BrownExited w a b (k * (N / K)))) ∧
      brownStop w a b N ≤ m * (N / K) ∧ (m : ℝ≥0) * (N / K) ≤ brownStop w a b N + N / K := by
  have hK0 : (0 : ℝ≥0) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
  have hh : 0 < N / K := div_pos hN hK0
  have hKN : (K : ℝ≥0) * (N / K) = N := mul_div_cancel₀ N hK0.ne'
  by_cases h : BrownExited w a b N
  · rw [brown_stop_of_exited h]
    have h1 : brownExitTime w a b ≤ N := (brown_exited_iff hw h.exists N).1 h
    refine ⟨⌈brownExitTime w a b / (N / K)⌉₊, Nat.ceil_le.2 ?_, fun k _ => ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hh, hKN]
      exact h1
    · rw [Nat.lt_ceil, lt_div_iff₀ hh, brown_exited_iff hw h.exists, not_le]
    · exact (div_le_iff₀ hh).1 (Nat.le_ceil _)
    · calc (⌈brownExitTime w a b / (N / K)⌉₊ : ℝ≥0) * (N / K)
          ≤ (brownExitTime w a b / (N / K) + 1) * (N / K) :=
            mul_le_mul_left (Nat.ceil_lt_add_one zero_le).le _
        _ = brownExitTime w a b + N / K := by
            rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
  · rw [brown_stop_of_not h]
    refine ⟨K, le_rfl, fun k hk => ⟨fun _ h1 => h ?_, fun _ => hk⟩, hKN.ge, ?_⟩
    · obtain ⟨s, hs, h2⟩ := h1
      refine ⟨s, hs.trans ?_, h2⟩
      calc (k : ℝ≥0) * (N / K) ≤ K * (N / K) := mul_le_mul_left (Nat.cast_le.2 hk.le) _
        _ = N := hKN
    · rw [hKN]
      exact le_self_add

/-- A telescoping sum that stops at `m`. -/
theorem brown_sum_stop (x : ℕ → ℝ) {m K : ℕ} (hm : m ≤ K) {f : ℕ → ℝ}
    (h1 : ∀ k < m, f k = x (k + 1) - x k) (h2 : ∀ k < K, m ≤ k → f k = 0) :
    ∑ k ∈ Finset.range K, f k = x m - x 0 := by
  rw [← Finset.sum_range_sub x m]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hm) (fun k hk => ?_) fun k hk => ?_
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hk
    exact h2 k hk.1 hk.2
  · exact (h1 k (Finset.mem_range.1 hk)).symm

/-- A number is in `(-a, b)` when the larger of its distances to the ends is less than `a + b`. -/
noncomputable def brownGap (a b x : ℝ) : ℝ := max (x + a) (b - x)

theorem brown_gap_lt {x : ℝ} : brownGap a b x < a + b ↔ x ∈ Ioo (-a) b := by
  rw [brownGap, max_lt_iff, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem brown_gap_continuous : Continuous (brownGap a b) := by
  unfold brownGap
  fun_prop

theorem brown_not_exited_iff (hw : Continuous w) (hab : 0 < a + b) (t : ℝ≥0) :
    ⨆ s : Set.Iic t, ENNReal.ofReal (brownGap a b (w s)) < ENNReal.ofReal (a + b) ↔
      ¬ BrownExited w a b t := by
  constructor
  · rintro h ⟨s, hs, h1⟩
    have h2 := (le_iSup (fun s : Set.Iic t => ENNReal.ofReal (brownGap a b (w s)))
      ⟨s, hs⟩).trans_lt h
    exact h1 (brown_gap_lt.1 ((ENNReal.ofReal_lt_ofReal_iff hab).1 h2))
  · intro h
    obtain ⟨s, hs, h1⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
      ⟨0, left_mem_Icc.2 zero_le⟩ (brown_gap_continuous (a := a) (b := b).comp hw).continuousOn
    have h2 : brownGap a b (w s) < a + b := by
      refine brown_gap_lt.2 ?_
      by_contra h3
      exact h ⟨s, hs.2, h3⟩
    refine lt_of_le_of_lt (iSup_le fun u => ?_) ((ENNReal.ofReal_lt_ofReal_iff hab).2 h2)
    exact ENNReal.ofReal_le_ofReal (h1 (⟨zero_le, u.2⟩ : (u : ℝ≥0) ∈ Icc 0 t))

end Path

/-! ### The exit from an interval -/

section Exit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {a b : ℝ}

/-- The event that the path stays in `(-a, b)` up to the time `t`, by the values on the dyadic
grids. -/
def brownStay (B : ℝ≥0 → Ω → ℝ) (a b : ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
    ENNReal.ofReal (brownGap a b (B ((k : ℕ) * (t / (2 ^ j : ℕ))) ω)) < ENNReal.ofReal (a + b)}

theorem brown_stay_measurable (B : ℝ≥0 → Ω → ℝ) (a b : ℝ) (t : ℝ≥0) :
    MeasurableSet[brownPast B t] (brownStay B a b t) := by
  have h1 : ∀ (j : ℕ) (k : Fin (2 ^ j + 1)), ((k : ℕ) : ℝ≥0) * (t / (2 ^ j : ℕ)) ≤ t := by
    intro j k
    have hp : ((2 ^ j : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    calc ((k : ℕ) : ℝ≥0) * (t / (2 ^ j : ℕ)) ≤ (2 ^ j : ℕ) * (t / (2 ^ j : ℕ)) :=
          mul_le_mul_left (Nat.cast_le.2 (Nat.lt_succ_iff.1 k.2)) _
      _ = t := mul_div_cancel₀ t hp
  have h2 : Measurable[brownPast B t] fun ω => ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
      ENNReal.ofReal (brownGap a b (B ((k : ℕ) * (t / (2 ^ j : ℕ))) ω)) :=
    Measurable.iSup fun j => Measurable.iSup fun k => ENNReal.measurable_ofReal.comp
      (brown_gap_continuous.measurable.comp (brown_past_measurable B (h1 j k)))
  exact h2 measurableSet_Iio

theorem brown_stay_iff {ω : Ω} (hω : Continuous fun t => B t ω) (hab : 0 < a + b) (t : ℝ≥0) :
    ω ∈ brownStay B a b t ↔ ¬ BrownExited (fun t => B t ω) a b t := by
  rw [← brown_not_exited_iff hω hab]
  have hf : Continuous fun s => ENNReal.ofReal (brownGap a b (B s ω)) :=
    ENNReal.continuous_ofReal.comp (brown_gap_continuous.comp hω)
  have h1 : ⨆ s : Set.Iic t, ENNReal.ofReal (brownGap a b (B s ω)) =
      ⨆ j : ℕ, ⨆ k : Fin (2 ^ j + 1),
        ENNReal.ofReal (brownGap a b (B ((k : ℕ) * (t / (2 ^ j : ℕ))) ω)) := by
    rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
    · simp only [zero_div, mul_zero]
      refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun j => iSup_le fun k => ?_)
      · have h2 : (s : ℝ≥0) = 0 := le_antisymm s.2 zero_le
        rw [h2]
        exact le_iSup_of_le 0 (le_iSup_of_le 0 le_rfl)
      · exact le_iSup (fun s : Set.Iic (0 : ℝ≥0) =>
          ENNReal.ofReal (brownGap a b (B s ω))) ⟨0, Set.mem_Iic.2 le_rfl⟩
    · exact brown_sup_dyadic hf ht
  rw [h1]
  exact Iff.rfl

/-- The stopped sums on a grid with `K` steps in `[0, N]`. -/
noncomputable def brownStopSum (B : ℝ≥0 → Ω → ℝ) (a b : ℝ) (N : ℝ≥0) (K : ℕ)
    (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, (brownStay B a b (k * (N / K))).indicator
    (fun ω => Y ((k + 1 : ℕ) * (N / K)) ω - Y (k * (N / K)) ω) ω

/-- The stopped sums are the values at the first grid time after the stopped exit time. -/
theorem brown_stopSum_eq (hab : 0 < a + b) {N : ℝ≥0} (hN : 0 < N) {K : ℕ} (hK : K ≠ 0) {ω : Ω}
    (hω : Continuous fun t => B t ω) :
    ∃ σ ≤ N, brownStop (fun t => B t ω) a b N ≤ σ ∧
      σ ≤ brownStop (fun t => B t ω) a b N + N / K ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, brownStopSum B a b N K Y ω = Y σ ω - Y 0 ω := by
  obtain ⟨m, hm, h1, h2, h3⟩ := brown_stop_grid (a := a) (b := b) hω hN hK
  have hK0 : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hK
  refine ⟨m * (N / K), ?_, h2, h3, fun Y => ?_⟩
  · calc (m : ℝ≥0) * (N / K) ≤ K * (N / K) := mul_le_mul_left (Nat.cast_le.2 hm) _
      _ = N := mul_div_cancel₀ N hK0
  · have h4 := brown_sum_stop (fun k : ℕ => Y (k * (N / K)) ω) hm
      (f := fun k => (brownStay B a b (k * (N / K))).indicator
        (fun ω => Y ((k + 1 : ℕ) * (N / K)) ω - Y (k * (N / K)) ω) ω)
      (fun k hk => Set.indicator_of_mem
        ((brown_stay_iff hω hab _).2 ((h1 k (hk.trans_le hm)).1 hk)) _)
      (fun k hk hmk => Set.indicator_of_notMem
        (fun h5 => absurd ((h1 k hk).2 ((brown_stay_iff hω hab _).1 h5)) (not_lt.2 hmk)) _)
    refine h4.trans ?_
    rw [Nat.cast_zero, zero_mul]

theorem brown_stopSum_integrable (hm : ∀ t, Measurable (B t)) (N : ℝ≥0) (K : ℕ)
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Integrable (Y t) P) :
    Integrable (brownStopSum B a b N K Y) P :=
  integrable_finsetSum _ fun _ _ => ((hY _).sub (hY _)).indicator
    (brown_past_le hm _ _ (brown_stay_measurable B a b _))

/-- Optional stopping on a grid: the stopped sum of a martingale has the mean `0`. -/
theorem brown_stopSum_integral [IsProbabilityMeasure P] (hm : ∀ t, Measurable (B t)) (N : ℝ≥0)
    (K : ℕ) {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y (brownFiltration hm) P) :
    ∫ ω, brownStopSum B a b N K Y ω ∂P = 0 := by
  have hs : ∀ t, MeasurableSet (brownStay B a b t) := fun t =>
    brown_past_le hm _ _ (brown_stay_measurable B a b _)
  unfold brownStopSum
  have hi : ∀ k : ℕ, Integrable ((brownStay B a b (k * (N / K))).indicator
      fun ω => Y ((k + 1 : ℕ) * (N / K)) ω - Y (k * (N / K)) ω) P := fun _ =>
    ((hY.integrable _).sub (hY.integrable _)).indicator (hs _)
  rw [integral_finsetSum _ fun k _ => hi k]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (k : ℝ≥0) * (N / K) ≤ (k + 1 : ℕ) * (N / K) :=
    mul_le_mul_left (Nat.cast_le.2 (Nat.le_succ k)) _
  rw [integral_indicator (hs _), integral_sub (hY.integrable _).integrableOn
    (hY.integrable _).integrableOn, sub_eq_zero]
  exact (hY.setIntegral_eq hk (brown_stay_measurable B a b _)).symm

/-- Optional stopping at the exit time, stopped at `N`. -/
theorem brown_exit_level [IsProbabilityMeasure P] (hB : BrownMotion B P) (ha : 0 < a) (hb : 0 < b)
    {N : ℝ≥0} (hN : 0 < N) :
    AEStronglyMeasurable (fun ω => (brownStop (fun t => B t ω) a b N : ℝ)) P ∧
    AEStronglyMeasurable (fun ω => B (brownStop (fun t => B t ω) a b N) ω) P ∧
    ∫ ω, B (brownStop (fun t => B t ω) a b N) ω ∂P = 0 ∧
    ∫ ω, B (brownStop (fun t => B t ω) a b N) ω ^ 2 ∂P =
      ∫ ω, (brownStop (fun t => B t ω) a b N : ℝ) ∂P := by
  have hm := hB.laws.gaussian.measurable
  have h := (brown_laws_iff.1 hB.laws).2
  have hab : 0 < a + b := by linarith
  obtain ⟨hM1, hM2, -⟩ := brown_martingales hB
  let T : Ω → ℝ≥0 := fun ω => brownStop (fun t => B t ω) a b N
  let S1 : ℕ → Ω → ℝ := fun n => brownStopSum B a b N (n + 1) B
  let S2 : ℕ → Ω → ℝ := fun n => brownStopSum B a b N (n + 1) fun t ω => B t ω ^ 2 - t
  let S3 : ℕ → Ω → ℝ := fun n => brownStopSum B a b N (n + 1) fun t _ => (t : ℝ)
  let G : Ω → ℝ≥0∞ := fun ω => ⨆ s : Set.Iic N, ENNReal.ofReal (B s ω ^ 2)
  have hGm : AEMeasurable G P := brown_sup_aemeasurable hB hN
  have hGt : ∫⁻ ω, G ω ∂P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (brown_sup_sq hB hN)
  have hGi : Integrable (fun ω => (G ω).toReal) P := integrable_toReal_of_lintegral_ne_top hGm hGt
  have hdom : ∀ᵐ ω ∂P, ∀ s ≤ N, B s ω ^ 2 ≤ (G ω).toReal := by
    filter_upwards [ae_lt_top' hGm hGt] with ω hω s hs
    have h1 := le_iSup (fun s : Set.Iic N => ENNReal.ofReal (B s ω ^ 2)) ⟨s, hs⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 h1
  have hσ : ∀ᵐ ω ∂P, ∀ n, ∃ σ ≤ N, T ω ≤ σ ∧ σ ≤ T ω + N / (n + 1 : ℕ) ∧ S1 n ω = B σ ω ∧
      S2 n ω = B σ ω ^ 2 - σ ∧ S3 n ω = σ := by
    filter_upwards [hB.continuous, h.eval_zero_ae_eq_zero] with ω hω h0 n
    obtain ⟨σ, h1, h2, h3, h4⟩ := brown_stopSum_eq (a := a) (b := b) hab hN n.succ_ne_zero hω
    refine ⟨σ, h1, h2, h3, ?_, ?_, ?_⟩
    · refine (h4 B).trans ?_
      rw [h0, sub_zero]
    · refine (h4 fun t ω => B t ω ^ 2 - t).trans ?_
      rw [h0, NNReal.coe_zero]
      ring
    · refine (h4 fun t _ => (t : ℝ)).trans ?_
      rw [NNReal.coe_zero, sub_zero]
  have hstep : Tendsto (fun n : ℕ => N / (n + 1 : ℕ)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul N
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [mul_one_div, Nat.cast_add, Nat.cast_one]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => S1 n ω) atTop (𝓝 (B (T ω) ω)) ∧
      Tendsto (fun n => S2 n ω) atTop (𝓝 (B (T ω) ω ^ 2 - T ω)) ∧
      Tendsto (fun n => S3 n ω) atTop (𝓝 (T ω : ℝ)) := by
    filter_upwards [hσ, hB.continuous] with ω h1 hω
    choose σ h2 h3 h4 h5 h6 h7 using h1
    have h8 : Tendsto σ atTop (𝓝 (T ω)) := by
      have h9 := hstep.const_add (T ω)
      rw [add_zero] at h9
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h9 h3 h4
    have h9 : Tendsto (fun n => B (σ n) ω) atTop (𝓝 (B (T ω) ω)) := (hω.tendsto _).comp h8
    have h10 : Tendsto (fun n => (σ n : ℝ)) atTop (𝓝 (T ω : ℝ)) := NNReal.tendsto_coe.2 h8
    exact ⟨h9.congr fun n => (h5 n).symm, ((h9.pow 2).sub h10).congr fun n => (h6 n).symm,
      h10.congr fun n => (h7 n).symm⟩
  have hi1 : ∀ n, Integrable (S1 n) P := fun n => brown_stopSum_integrable hm N _ hM1.integrable
  have hi2 : ∀ n, Integrable (S2 n) P := fun n => brown_stopSum_integrable hm N _ hM2.integrable
  have hi3 : ∀ n, Integrable (S3 n) P := fun n =>
    brown_stopSum_integrable hm N _ fun t => integrable_const (t : ℝ)
  have hT : AEStronglyMeasurable (fun ω => (T ω : ℝ)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi3 n).1) (hlim.mono fun ω h1 => h1.2.2)
  have hBT : AEStronglyMeasurable (fun ω => B (T ω) ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi1 n).1) (hlim.mono fun ω h1 => h1.1)
  have hI1 : Tendsto (fun n => ∫ ω, S1 n ω ∂P) atTop (𝓝 (∫ ω, B (T ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (G ω).toReal + 1)
      (fun n => (hi1 n).1) (hGi.add (integrable_const 1)) (fun n => ?_)
      (hlim.mono fun ω h1 => h1.1)
    filter_upwards [hσ, hdom] with ω h1 h2
    obtain ⟨σ, h3, -, -, h4, -, -⟩ := h1 n
    rw [h4, Real.norm_eq_abs]
    have h5 := h2 σ h3
    rw [← sq_abs] at h5
    nlinarith [sq_nonneg (|B σ ω| - 1), abs_nonneg (B σ ω)]
  have hI2 : Tendsto (fun n => ∫ ω, S2 n ω ∂P) atTop (𝓝 (∫ ω, (B (T ω) ω ^ 2 - T ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (G ω).toReal + N)
      (fun n => (hi2 n).1) (hGi.add (integrable_const _)) (fun n => ?_)
      (hlim.mono fun ω h1 => h1.2.1)
    filter_upwards [hσ, hdom] with ω h1 h2
    obtain ⟨σ, h3, -, -, -, h4, -⟩ := h1 n
    have h5 := h2 σ h3
    have h6 : (σ : ℝ) ≤ N := NNReal.coe_le_coe.2 h3
    have h7 : (0 : ℝ) ≤ σ := σ.2
    rw [h4, Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [sq_nonneg (B σ ω)]
    · nlinarith [sq_nonneg (B σ ω)]
  have h1 : ∫ ω, B (T ω) ω ∂P = 0 := by
    refine tendsto_nhds_unique hI1 (tendsto_const_nhds.congr fun n => ?_)
    exact (brown_stopSum_integral hm N _ hM1).symm
  have h2 : ∫ ω, (B (T ω) ω ^ 2 - T ω) ∂P = 0 := by
    refine tendsto_nhds_unique hI2 (tendsto_const_nhds.congr fun n => ?_)
    exact (brown_stopSum_integral hm N _ hM2).symm
  have hTN : ∀ᵐ ω ∂P, T ω ≤ N := hB.continuous.mono fun ω hω => brown_stop_le hω N
  have hTi : Integrable (fun ω => (T ω : ℝ)) P := by
    refine Integrable.of_bound hT N (hTN.mono fun ω hω => ?_)
    rw [Real.norm_eq_abs, NNReal.abs_eq]
    exact NNReal.coe_le_coe.2 hω
  have hBi : Integrable (fun ω => B (T ω) ω ^ 2) P := by
    refine hGi.mono' (hBT.pow 2) ?_
    filter_upwards [hdom, hTN] with ω h3 h4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h3 _ h4
  rw [integral_sub hBi hTi, sub_eq_zero] at h2
  exact ⟨hT, hBT, h1, h2⟩

/-- **Proposition (exit from an interval).** Let `a, b > 0` and `τ = inf {t ≥ 0 : B_t ∉ (-a, b)}`.
Then `τ < ∞` almost surely, and `P(B_τ = -a) = b / (a + b)`, `E[τ] = a b`.

In Lean: `τ` is `brownExitTime (fun t => B t ω) a b`, a number of `[0, ∞)`. The first part says that
almost surely the path leaves the interval, so that the infimum is over a set that is not empty. -/
@[book "prop:brown-exit"]
theorem brown_exit [IsProbabilityMeasure P] (hB : BrownMotion B P) (ha : 0 < a) (hb : 0 < b) :
    (∀ᵐ ω ∂P, ∃ t, B t ω ∉ Ioo (-a) b) ∧
    P.real {ω | B (brownExitTime (fun t => B t ω) a b) ω = -a} = b / (a + b) ∧
    Integrable (fun ω => (brownExitTime (fun t => B t ω) a b : ℝ)) P ∧
    ∫ ω, (brownExitTime (fun t => B t ω) a b : ℝ) ∂P = a * b := by
  have hm := hB.laws.gaussian.measurable
  have h := (brown_laws_iff.1 hB.laws).2
  have hab : 0 < a + b := by linarith
  let N : ℕ → ℝ≥0 := fun n => n + 1
  have hN : ∀ n, 0 < N n := fun n => by positivity
  let T : ℕ → Ω → ℝ≥0 := fun n ω => brownStop (fun t => B t ω) a b (N n)
  let τ : Ω → ℝ≥0 := fun ω => brownExitTime (fun t => B t ω) a b
  have hlev := fun n => brown_exit_level hB ha hb (hN n)
  have h0 : ∀ᵐ ω ∂P, B 0 ω ∈ Ioo (-a) b := h.eval_zero_ae_eq_zero.mono fun ω hω => by
    rw [hω]
    exact ⟨by linarith, hb⟩
  -- the bound of the values
  have hval : ∀ᵐ ω ∂P, ∀ n, |B (T n ω) ω| ≤ a + b := by
    filter_upwards [hB.continuous, h0] with ω hω h1 n
    have h2 : B (T n ω) ω ∈ Icc (-a) b := brown_stop_value (w := fun t => B t ω) hω h1 (N n)
    exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hsq : ∀ᵐ ω ∂P, ∀ n, B (T n ω) ω ^ 2 ≤ (a + b) ^ 2 := by
    filter_upwards [hval] with ω hω n
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω n) 2
  have hTi : ∀ n, Integrable (fun ω => (T n ω : ℝ)) P := fun n => by
    refine Integrable.of_bound (hlev n).1 (N n) (hB.continuous.mono fun ω hω => ?_)
    rw [Real.norm_eq_abs, NNReal.abs_eq]
    exact NNReal.coe_le_coe.2 (brown_stop_le hω (N n))
  have hTb : ∀ n, ∫ ω, (T n ω : ℝ) ∂P ≤ (a + b) ^ 2 := by
    intro n
    rw [← (hlev n).2.2.2]
    have h1 : Integrable (fun ω => B (T n ω) ω ^ 2) P := by
      refine Integrable.of_bound ((hlev n).2.1.pow 2) ((a + b) ^ 2) (hsq.mono fun ω hω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hω n
    refine (integral_mono_ae h1 (integrable_const ((a + b) ^ 2)) (hsq.mono fun ω hω => hω n)).trans
      (le_of_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  -- the path leaves the interval
  have hstay : ∀ n, P.real (brownStay B a b (N n)) ≤ (a + b) ^ 2 / (n + 1) := by
    intro n
    have hs : MeasurableSet (brownStay B a b (N n)) :=
      brown_past_le hm _ _ (brown_stay_measurable B a b _)
    have h1 : ∫ ω, (brownStay B a b (N n)).indicator (fun _ => (n : ℝ) + 1) ω ∂P ≤
        ∫ ω, (T n ω : ℝ) ∂P := by
      refine integral_mono_ae ((integrable_const _).indicator hs) (hTi n) ?_
      filter_upwards [hB.continuous] with ω hω
      by_cases h2 : ω ∈ brownStay B a b (N n)
      · have h3 : T n ω = N n := brown_stop_of_not ((brown_stay_iff hω hab _).1 h2)
        rw [Set.indicator_of_mem h2, h3]
        exact le_of_eq rfl
      · rw [Set.indicator_of_notMem h2]
        exact (T n ω).2
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul] at h1
    rw [le_div_iff₀ (by positivity)]
    exact h1.trans (hTb n)
  have hex : ∀ᵐ ω ∂P, ∃ t, B t ω ∉ Ioo (-a) b := by
    have h1 : P.real {ω | ¬ ∃ t, B t ω ∉ Ioo (-a) b} ≤ 0 := by
      have h2 : Tendsto (fun n : ℕ => (a + b) ^ 2 * (1 / ((n : ℝ) + 1))) atTop
          (𝓝 ((a + b) ^ 2 * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      rw [mul_zero] at h2
      refine ge_of_tendsto' h2 fun n => ?_
      rw [mul_one_div]
      refine le_trans ?_ (hstay n)
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hB.continuous] with ω hω h3
      refine (brown_stay_iff hω hab _).2 fun h4 => h3 ?_
      exact h4.exists
    have h2 := le_antisymm h1 measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h2
  -- the limit of the levels
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, T n ω = τ ω := by
    filter_upwards [hB.continuous, hex] with ω hω h1
    obtain ⟨t, ht⟩ := h1
    obtain ⟨M, hM⟩ := exists_nat_ge t
    refine eventually_atTop.2 ⟨M, fun n hn => brown_stop_of_exited ⟨t, hM.trans ?_, ht⟩⟩
    exact (Nat.cast_le.2 hn).trans le_self_add
  have hTlim : ∀ᵐ ω ∂P, Tendsto (fun n => (T n ω : ℝ)) atTop (𝓝 (τ ω : ℝ)) :=
    hev.mono fun ω hω => tendsto_const_nhds.congr' (hω.mono fun n hn =>
      congrArg (fun t : ℝ≥0 => (t : ℝ)) hn.symm)
  have hBlim : ∀ᵐ ω ∂P, Tendsto (fun n => B (T n ω) ω) atTop (𝓝 (B (τ ω) ω)) :=
    hev.mono fun ω hω => tendsto_const_nhds.congr' (hω.mono fun n hn =>
      congrArg (fun t : ℝ≥0 => B t ω) hn.symm)
  have hτm : AEStronglyMeasurable (fun ω => (τ ω : ℝ)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hlev n).1) hTlim
  have hBm : AEStronglyMeasurable (fun ω => B (τ ω) ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hlev n).2.1) hBlim
  have hmean : ∫ ω, B (τ ω) ω ∂P = 0 := by
    have h1 : Tendsto (fun n => ∫ ω, B (T n ω) ω ∂P) atTop (𝓝 (∫ ω, B (τ ω) ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => a + b) (fun n => (hlev n).2.1)
        (integrable_const _) (fun n => hval.mono fun ω hω => hω n) hBlim
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (hlev n).2.2.1.symm)
  have hsqlim : Tendsto (fun n => ∫ ω, B (T n ω) ω ^ 2 ∂P) atTop
      (𝓝 (∫ ω, B (τ ω) ω ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (a + b) ^ 2)
      (fun n => (hlev n).2.1.pow 2) (integrable_const _) (fun n => hsq.mono fun ω hω => ?_)
      (hBlim.mono fun ω hω => hω.pow 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω n
  -- the exit time is integrable
  have hτi : Integrable (fun ω => (τ ω : ℝ)) P := by
    have h1 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (T n ω : ℝ) ∂P) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (τ ω : ℝ) ∂P)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hlev n).1.aemeasurable.ennreal_ofReal) ?_
        (hTlim.mono fun ω hω => (ENNReal.continuous_ofReal.tendsto _).comp hω)
      filter_upwards [hB.continuous] with ω hω n k hnk
      refine ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 (brown_stop_mono hω ?_))
      exact add_le_add_left (Nat.cast_le.2 hnk) 1
    have h2 : ∫⁻ ω, ENNReal.ofReal (τ ω : ℝ) ∂P ≤ ENNReal.ofReal ((a + b) ^ 2) := by
      refine le_of_tendsto' h1 fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hTi n)
        (ae_of_all _ fun ω => NNReal.coe_nonneg (T n ω))]
      exact ENNReal.ofReal_le_ofReal (hTb n)
    refine ⟨hτm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => NNReal.coe_nonneg (τ ω))]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  have hτlim : Tendsto (fun n => ∫ ω, (T n ω : ℝ) ∂P) atTop (𝓝 (∫ ω, (τ ω : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (τ ω : ℝ)) (fun n => (hlev n).1)
      hτi (fun n => ?_) hTlim
    filter_upwards [hB.continuous, hev] with ω hω h1
    rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    obtain ⟨M, hM⟩ := eventually_atTop.1 h1
    rw [← hM (max n M) (le_max_right _ _)]
    refine brown_stop_mono hω ?_
    exact add_le_add_left (Nat.cast_le.2 (le_max_left n M)) 1
  have hvar : ∫ ω, B (τ ω) ω ^ 2 ∂P = ∫ ω, (τ ω : ℝ) ∂P :=
    tendsto_nhds_unique hsqlim (hτlim.congr fun n => (hlev n).2.2.2.symm)
  -- the law of the end point
  let E : Set Ω := {ω | B (τ ω) ω = -a}
  have hE : NullMeasurableSet E P := hBm.aemeasurable.nullMeasurableSet_preimage
    (measurableSet_singleton (-a))
  have hend : ∀ᵐ ω ∂P, B (τ ω) ω = -a ∨ B (τ ω) ω = b := by
    filter_upwards [hB.continuous, h0, hex] with ω hω h1 h2
    exact brown_exit_value (w := fun t => B t ω) hω h1 h2
  have hind : ∀ c d : ℝ, ∫ ω, (d + E.indicator (fun _ => c) ω) ∂P = d + c * P.real E := by
    intro c d
    have h1 : Integrable (E.indicator fun _ => c) P := (integrable_const c).indicator₀ hE
    rw [integral_add (integrable_const d) h1, integral_const, probReal_univ, one_smul,
      integral_indicator₀ hE, setIntegral_const, smul_eq_mul, mul_comm c]
  have h1 : ∫ ω, B (τ ω) ω ∂P = b + -(a + b) * P.real E := by
    rw [← hind]
    refine integral_congr_ae ?_
    filter_upwards [hend] with ω hω
    by_cases h2 : ω ∈ E
    · rw [Set.indicator_of_mem h2]
      have h3 : B (τ ω) ω = -a := h2
      rw [h3]
      ring
    · rw [Set.indicator_of_notMem h2, add_zero]
      exact hω.resolve_left h2
  have h2 : ∫ ω, B (τ ω) ω ^ 2 ∂P = b ^ 2 + (a ^ 2 - b ^ 2) * P.real E := by
    rw [← hind]
    refine integral_congr_ae ?_
    filter_upwards [hend] with ω hω
    by_cases h3 : ω ∈ E
    · rw [Set.indicator_of_mem h3]
      have h4 : B (τ ω) ω = -a := h3
      rw [h4]
      ring
    · rw [Set.indicator_of_notMem h3, add_zero, hω.resolve_left h3]
  have hq : P.real E = b / (a + b) := by
    rw [eq_div_iff hab.ne']
    rw [hmean] at h1
    linarith
  refine ⟨hex, hq, hτi, ?_⟩
  change ∫ ω, (τ ω : ℝ) ∂P = a * b
  rw [← hvar, h2, hq]
  field_simp
  ring

end Exit

end Math3.P3
