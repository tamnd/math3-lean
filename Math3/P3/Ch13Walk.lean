/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch07Gaussian

/-!
# P3 Chapter 13: the simple walk

This module states and proves results of Chapter 13 of the volume P3.

* The rescaled walk and the limits of its finite-dimensional laws.
* The reflection principle for the walk, with the law of the maximum.

The steps are `ξ 0, ξ 1, …` instead of `ξ₁, ξ₂, …` of the book, so `S_n` is the sum of the `ξ k`
with `k < n`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The steps, the sums and the maximum -/

/-- The steps of a simple walk: independent with `P(ξ_k = 1) = P(ξ_k = -1) = 1/2`. -/
structure BrownSigns (ξ : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Each step is a random variable. -/
  measurable : ∀ k, Measurable (ξ k)
  /-- The steps are independent. -/
  indep : iIndepFun ξ P
  /-- The step is up with the probability `1/2`. -/
  up : ∀ k, P {ω | ξ k ω = 1} = 1 / 2
  /-- The step is down with the probability `1/2`. -/
  down : ∀ k, P {ω | ξ k ω = -1} = 1 / 2

/-- The sum `S_n` of the first `n` steps. -/
noncomputable def brownSum (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range n, ξ k ω

/-- The maximum `M_n = max_{k ≤ n} S_k`. -/
noncomputable def brownMax (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => brownSum ξ k ω

/-- The rescaled walk `W_n(t) = S_{⌊nt⌋} / √n`. -/
noncomputable def brownWalk (ξ : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  brownSum ξ ⌊(n : ℝ) * t⌋₊ ω / √n

theorem brown_sum_measurable {ξ : ℕ → Ω → ℝ} (h : ∀ k, Measurable (ξ k)) (n : ℕ) :
    Measurable (brownSum ξ n) :=
  Finset.measurable_fun_sum _ fun k _ => h k

theorem brown_max_measurable {ξ : ℕ → Ω → ℝ} (h : ∀ k, Measurable (ξ k)) (n : ℕ) :
    Measurable (brownMax ξ n) :=
  Finset.measurable_range_sup'' fun k _ => brown_sum_measurable h k

omit [MeasurableSpace Ω] in
theorem brown_le_max_iff (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (a : ℝ) :
    a ≤ brownMax ξ n ω ↔ ∃ k ≤ n, a ≤ brownSum ξ k ω := by
  unfold brownMax
  rw [Finset.le_sup'_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), h⟩

omit [MeasurableSpace Ω] in
theorem brown_sum_succ (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    brownSum ξ (n + 1) ω = ξ 0 ω + brownSum (fun k => ξ (k + 1)) n ω := by
  unfold brownSum
  rw [Finset.sum_range_succ', add_comm]

omit [MeasurableSpace Ω] in
theorem brown_le_max_succ (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {a : ℝ} (ha : 0 < a) :
    a ≤ brownMax ξ (n + 1) ω ↔ a - ξ 0 ω ≤ brownMax (fun k => ξ (k + 1)) n ω := by
  rw [brown_le_max_iff, brown_le_max_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    cases k with
    | zero =>
      have h0 : brownSum ξ 0 ω = 0 := Finset.sum_range_zero _
      rw [h0] at h
      exact absurd h (not_le.2 ha)
    | succ k =>
      refine ⟨k, by omega, ?_⟩
      rw [brown_sum_succ] at h
      linarith
  · rintro ⟨k, hk, h⟩
    refine ⟨k + 1, by omega, ?_⟩
    rw [brown_sum_succ]
    linarith

/-! ### The first step -/

namespace BrownSigns

variable {ξ : ℕ → Ω → ℝ}

theorem shift (h : BrownSigns ξ P) : BrownSigns (fun k => ξ (k + 1)) P where
  measurable _ := h.measurable _
  indep := h.indep.precomp (add_left_injective 1)
  up _ := h.up _
  down _ := h.down _

theorem isProbabilityMeasure (h : BrownSigns ξ P) : IsProbabilityMeasure P :=
  h.indep.isProbabilityMeasure

theorem ae_sign (h : BrownSigns ξ P) (k : ℕ) : ∀ᵐ ω ∂P, ξ k ω = 1 ∨ ξ k ω = -1 := by
  have := h.isProbabilityMeasure
  have hm1 : MeasurableSet {ω | ξ k ω = 1} := h.measurable k (measurableSet_singleton 1)
  have hm2 : MeasurableSet {ω | ξ k ω = -1} := h.measurable k (measurableSet_singleton (-1))
  have hd : Disjoint {ω | ξ k ω = 1} {ω | ξ k ω = -1} := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    have h3 : (1 : ℝ) = -1 := h1.symm.trans h2
    norm_num at h3
  have h1 : P ({ω | ξ k ω = 1} ∪ {ω | ξ k ω = -1}) = 1 := by
    rw [measure_union hd hm2, h.up, h.down, ENNReal.add_halves]
  exact (prob_compl_eq_zero_iff (hm1.union hm2)).2 h1

theorem ae_signs (h : BrownSigns ξ P) : ∀ᵐ ω ∂P, ∀ k, ξ k ω = 1 ∨ ξ k ω = -1 :=
  ae_all_iff.2 h.ae_sign

/-- The first step does not depend on the others. -/
theorem indep_shift (h : BrownSigns ξ P) :
    IndepFun (ξ 0) (fun ω (k : ℕ) => ξ (k + 1) ω) P := by
  have h1 := h.indep.indepFun_set {0} (Ioi 0) (by simp) h.measurable
  have m1 : Measurable fun f : ({0} : Set ℕ) → ℝ => f ⟨0, rfl⟩ :=
    measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ))
  have m2 : Measurable fun (f : (Ioi 0 : Set ℕ) → ℝ) (k : ℕ) => f ⟨k + 1, Nat.succ_pos k⟩ :=
    Measurable.of_eval fun k => measurable_pi_apply (⟨k + 1, Nat.succ_pos k⟩ : (Ioi 0 : Set ℕ))
  have h2 := h1.comp m1 m2
  exact h2

/-- **Conditioning on the first step.** Let an event `A` be described by the later steps when the
first step is `1`, and also when it is `-1`. Its probability is the mean of the two
probabilities. -/
theorem first_step (h : BrownSigns ξ P) {A : Set Ω} {E F : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (hF : MeasurableSet F)
    (h1 : ∀ ω, ξ 0 ω = 1 → (ω ∈ A ↔ (fun k => ξ (k + 1) ω) ∈ E))
    (h2 : ∀ ω, ξ 0 ω = -1 → (ω ∈ A ↔ (fun k => ξ (k + 1) ω) ∈ F)) :
    P A = 1 / 2 * P {ω | (fun k => ξ (k + 1) ω) ∈ E} +
      1 / 2 * P {ω | (fun k => ξ (k + 1) ω) ∈ F} := by
  have hs : Measurable fun ω (k : ℕ) => ξ (k + 1) ω :=
    Measurable.of_eval fun k => h.measurable _
  have e : A =ᵐ[P] (({ω | ξ 0 ω = 1} ∩ {ω | (fun k => ξ (k + 1) ω) ∈ E} ∪
      {ω | ξ 0 ω = -1} ∩ {ω | (fun k => ξ (k + 1) ω) ∈ F} : Set Ω)) := by
    filter_upwards [h.ae_sign 0] with ω hω
    change ω ∈ A ↔ (ξ 0 ω = 1 ∧ (fun k => ξ (k + 1) ω) ∈ E) ∨
      (ξ 0 ω = -1 ∧ (fun k => ξ (k + 1) ω) ∈ F)
    rcases hω with hω | hω
    · rw [h1 ω hω]
      refine ⟨fun h3 => Or.inl ⟨hω, h3⟩, ?_⟩
      rintro (h3 | h3)
      · exact h3.2
      · have h4 : (1 : ℝ) = -1 := hω.symm.trans h3.1
        norm_num at h4
    · rw [h2 ω hω]
      refine ⟨fun h3 => Or.inr ⟨hω, h3⟩, ?_⟩
      rintro (h3 | h3)
      · have h4 : (-1 : ℝ) = 1 := hω.symm.trans h3.1
        norm_num at h4
      · exact h3.2
  have hd : Disjoint ({ω | ξ 0 ω = 1} ∩ {ω | (fun k => ξ (k + 1) ω) ∈ E})
      ({ω | ξ 0 ω = -1} ∩ {ω | (fun k => ξ (k + 1) ω) ∈ F}) := by
    refine Set.disjoint_left.2 fun ω h3 h4 => ?_
    have h5 : (1 : ℝ) = -1 := h3.1.symm.trans h4.1
    norm_num at h5
  have hm : MeasurableSet ({ω | ξ 0 ω = -1} ∩ {ω | (fun k => ξ (k + 1) ω) ∈ F}) :=
    (h.measurable 0 (measurableSet_singleton (-1))).inter (hs hF)
  have i1 : P ({ω | ξ 0 ω = 1} ∩ {ω | (fun k => ξ (k + 1) ω) ∈ E}) =
      P {ω | ξ 0 ω = 1} * P {ω | (fun k => ξ (k + 1) ω) ∈ E} :=
    h.indep_shift.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1) hE
  have i2 : P ({ω | ξ 0 ω = -1} ∩ {ω | (fun k => ξ (k + 1) ω) ∈ F}) =
      P {ω | ξ 0 ω = -1} * P {ω | (fun k => ξ (k + 1) ω) ∈ F} :=
    h.indep_shift.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (-1)) hF
  rw [measure_congr e, measure_union hd hm, i1, i2, h.up, h.down]

end BrownSigns

/-- The sums on the space of the sequences. -/
theorem brown_coordSum_measurable (n : ℕ) :
    Measurable (brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n) :=
  brown_sum_measurable (fun k => measurable_pi_apply k) n

/-- The maxima on the space of the sequences. -/
theorem brown_coordMax_measurable (n : ℕ) :
    Measurable (brownMax (fun (k : ℕ) (x : ℕ → ℝ) => x k) n) :=
  brown_max_measurable (fun k => measurable_pi_apply k) n

/-- The law of `S_n` is symmetric. -/
theorem brown_sum_symm (n : ℕ) : ∀ {ξ : ℕ → Ω → ℝ}, BrownSigns ξ P → ∀ {E : Set ℝ},
    MeasurableSet E → P {ω | brownSum ξ n ω ∈ E} = P {ω | -brownSum ξ n ω ∈ E} := by
  induction n with
  | zero =>
    intro ξ _ E _
    have h0 : ∀ ω, brownSum ξ 0 ω = 0 := fun ω => Finset.sum_range_zero _
    simp only [h0, neg_zero]
  | succ n ih =>
    intro ξ h E hE
    have hu : MeasurableSet {x : ℝ | 1 + x ∈ E} := (measurable_const_add 1) hE
    have hd : MeasurableSet {x : ℝ | -1 + x ∈ E} := (measurable_const_add (-1)) hE
    have hm := brown_coordSum_measurable n
    have e1 := h.first_step (A := {ω | brownSum ξ (n + 1) ω ∈ E})
      (E := {x | brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x ∈ {x : ℝ | 1 + x ∈ E}})
      (F := {x | brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x ∈ {x : ℝ | -1 + x ∈ E}})
      (hm hu) (hm hd)
      (fun ω hω => by
        change brownSum ξ (n + 1) ω ∈ E ↔ 1 + brownSum (fun k => ξ (k + 1)) n ω ∈ E
        rw [brown_sum_succ, hω])
      (fun ω hω => by
        change brownSum ξ (n + 1) ω ∈ E ↔ -1 + brownSum (fun k => ξ (k + 1)) n ω ∈ E
        rw [brown_sum_succ, hω])
    have e2 := h.first_step (A := {ω | -brownSum ξ (n + 1) ω ∈ E})
      (E := {x | -brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x ∈ {x : ℝ | -1 + x ∈ E}})
      (F := {x | -brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x ∈ {x : ℝ | 1 + x ∈ E}})
      (hm.neg hd) (hm.neg hu)
      (fun ω hω => by
        change -brownSum ξ (n + 1) ω ∈ E ↔ -1 + -brownSum (fun k => ξ (k + 1)) n ω ∈ E
        rw [brown_sum_succ, hω, neg_add])
      (fun ω hω => by
        change -brownSum ξ (n + 1) ω ∈ E ↔ 1 + -brownSum (fun k => ξ (k + 1)) n ω ∈ E
        rw [brown_sum_succ, hω, neg_add, neg_neg])
    have i1 := ih h.shift hu
    have i2 := ih h.shift hd
    rw [e1, e2]
    change 1 / 2 * P {ω | brownSum (fun k => ξ (k + 1)) n ω ∈ {x : ℝ | 1 + x ∈ E}} +
        1 / 2 * P {ω | brownSum (fun k => ξ (k + 1)) n ω ∈ {x : ℝ | -1 + x ∈ E}} =
      1 / 2 * P {ω | -brownSum (fun k => ξ (k + 1)) n ω ∈ {x : ℝ | -1 + x ∈ E}} +
        1 / 2 * P {ω | -brownSum (fun k => ξ (k + 1)) n ω ∈ {x : ℝ | 1 + x ∈ E}}
    rw [i1, i2, add_comm]

/-! ### The reflection principle -/

/-- The first formula of the reflection principle. -/
theorem brown_reflection_joint (n : ℕ) : ∀ {ξ : ℕ → Ω → ℝ}, BrownSigns ξ P → ∀ {a b : ℤ},
    0 ≤ a → b ≤ a → P {ω | (a : ℝ) ≤ brownMax ξ n ω ∧ brownSum ξ n ω = b} =
      P {ω | brownSum ξ n ω = 2 * a - b} := by
  induction n with
  | zero =>
    intro ξ h a b ha hb
    have h0 : ∀ ω, brownSum ξ 0 ω = 0 := fun ω => Finset.sum_range_zero _
    refine congrArg P (Set.ext fun ω => ?_)
    change (a : ℝ) ≤ brownMax ξ 0 ω ∧ brownSum ξ 0 ω = b ↔ brownSum ξ 0 ω = 2 * a - b
    rw [brown_le_max_iff, h0]
    constructor
    · rintro ⟨⟨k, hk, h1⟩, h2⟩
      rw [Nat.le_zero.1 hk, h0] at h1
      have h3 : (0 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    · intro h1
      have h2 : (0 : ℤ) = 2 * a - b := by exact_mod_cast h1
      have h3 : a = 0 := by omega
      have h4 : b = 0 := by omega
      refine ⟨⟨0, le_rfl, ?_⟩, ?_⟩
      · rw [h0, h3, Int.cast_zero]
      · rw [h4, Int.cast_zero]
  | succ n ih =>
    intro ξ h a b ha hb
    rcases ha.eq_or_lt with ha | ha
    · subst ha
      have h1 := brown_sum_symm (n + 1) h (measurableSet_singleton (b : ℝ))
      have h2 : {ω | ((0 : ℤ) : ℝ) ≤ brownMax ξ (n + 1) ω ∧ brownSum ξ (n + 1) ω = b} =
          {ω | brownSum ξ (n + 1) ω ∈ ({(b : ℝ)} : Set ℝ)} := by
        refine Set.ext fun ω => ⟨fun h3 => h3.2, fun h3 => ⟨?_, h3⟩⟩
        refine (brown_le_max_iff ξ (n + 1) ω _).2 ⟨0, Nat.zero_le _, ?_⟩
        rw [Int.cast_zero]
        exact (Finset.sum_range_zero fun k => ξ k ω).ge
      rw [h2, h1]
      refine congrArg P (Set.ext fun ω => ?_)
      change -brownSum ξ (n + 1) ω = b ↔ brownSum ξ (n + 1) ω = 2 * ((0 : ℤ) : ℝ) - b
      rw [Int.cast_zero, mul_zero, zero_sub, neg_eq_iff_eq_neg]
    · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hS := brown_coordSum_measurable n
      have hM := brown_coordMax_measurable n
      have hSb : ∀ c : ℝ, MeasurableSet
          {x : ℕ → ℝ | brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x = c} := fun c =>
        hS (measurableSet_singleton c)
      have hMa : ∀ c : ℝ, MeasurableSet
          {x : ℕ → ℝ | c ≤ brownMax (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x} := fun c =>
        hM measurableSet_Ici
      have e1 := h.first_step
        (A := {ω | (a : ℝ) ≤ brownMax ξ (n + 1) ω ∧ brownSum ξ (n + 1) ω = b})
        (E := {x | ((a - 1 : ℤ) : ℝ) ≤ brownMax (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x ∧
          brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x = ((b - 1 : ℤ) : ℝ)})
        (F := {x | ((a + 1 : ℤ) : ℝ) ≤ brownMax (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x ∧
          brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x = ((b + 1 : ℤ) : ℝ)})
        ((hMa _).inter (hSb _)) ((hMa _).inter (hSb _))
        (fun ω hω => by
          change (a : ℝ) ≤ brownMax ξ (n + 1) ω ∧ brownSum ξ (n + 1) ω = b ↔
            ((a - 1 : ℤ) : ℝ) ≤ brownMax (fun k => ξ (k + 1)) n ω ∧
              brownSum (fun k => ξ (k + 1)) n ω = ((b - 1 : ℤ) : ℝ)
          rw [brown_le_max_succ ξ n ω ha', brown_sum_succ, hω]
          push_cast
          exact and_congr_right fun _ => ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
        (fun ω hω => by
          change (a : ℝ) ≤ brownMax ξ (n + 1) ω ∧ brownSum ξ (n + 1) ω = b ↔
            ((a + 1 : ℤ) : ℝ) ≤ brownMax (fun k => ξ (k + 1)) n ω ∧
              brownSum (fun k => ξ (k + 1)) n ω = ((b + 1 : ℤ) : ℝ)
          rw [brown_le_max_succ ξ n ω ha', brown_sum_succ, hω, sub_neg_eq_add]
          push_cast
          exact and_congr_right fun _ => ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
      have e2 := h.first_step (A := {ω | brownSum ξ (n + 1) ω = 2 * a - b})
        (E := {x | brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x =
          2 * ((a - 1 : ℤ) : ℝ) - ((b - 1 : ℤ) : ℝ)})
        (F := {x | brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x =
          2 * ((a + 1 : ℤ) : ℝ) - ((b + 1 : ℤ) : ℝ)}) (hSb _) (hSb _)
        (fun ω hω => by
          change brownSum ξ (n + 1) ω = 2 * a - b ↔ brownSum (fun k => ξ (k + 1)) n ω =
            2 * ((a - 1 : ℤ) : ℝ) - ((b - 1 : ℤ) : ℝ)
          rw [brown_sum_succ, hω]
          push_cast
          exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
        (fun ω hω => by
          change brownSum ξ (n + 1) ω = 2 * a - b ↔ brownSum (fun k => ξ (k + 1)) n ω =
            2 * ((a + 1 : ℤ) : ℝ) - ((b + 1 : ℤ) : ℝ)
          rw [brown_sum_succ, hω]
          push_cast
          exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
      have i1 := ih h.shift (a := a - 1) (b := b - 1) (by omega) (by omega)
      have i2 := ih h.shift (a := a + 1) (b := b + 1) (by omega) (by omega)
      rw [e1, e2]
      exact congrArg₂ (· + ·) (congrArg (1 / 2 * ·) i1) (congrArg (1 / 2 * ·) i2)

/-- The second formula of the reflection principle. -/
theorem brown_reflection_tail (n : ℕ) : ∀ {ξ : ℕ → Ω → ℝ}, BrownSigns ξ P → ∀ {a : ℤ},
    0 ≤ a → P {ω | (a : ℝ) ≤ brownMax ξ n ω} =
      P {ω | (a : ℝ) ≤ brownSum ξ n ω} + P {ω | (a : ℝ) < brownSum ξ n ω} := by
  -- the level `0`
  have hz : ∀ (n : ℕ) {ξ : ℕ → Ω → ℝ}, BrownSigns ξ P →
      P {ω | ((0 : ℤ) : ℝ) ≤ brownMax ξ n ω} =
        P {ω | ((0 : ℤ) : ℝ) ≤ brownSum ξ n ω} + P {ω | ((0 : ℤ) : ℝ) < brownSum ξ n ω} := by
    intro n ξ h
    have := h.isProbabilityMeasure
    have hm := brown_sum_measurable h.measurable n
    have h1 : {ω | ((0 : ℤ) : ℝ) ≤ brownMax ξ n ω} = univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      refine (brown_le_max_iff ξ n ω _).2 ⟨0, Nat.zero_le _, ?_⟩
      rw [Int.cast_zero]
      exact (Finset.sum_range_zero fun k => ξ k ω).ge
    have h2 : P {ω | ((0 : ℤ) : ℝ) ≤ brownSum ξ n ω} = P {ω | brownSum ξ n ω ≤ ((0 : ℤ) : ℝ)} := by
      refine (brown_sum_symm n h (measurableSet_Ici (a := ((0 : ℤ) : ℝ)))).trans ?_
      refine congrArg P (Set.ext fun ω => ?_)
      change ((0 : ℤ) : ℝ) ≤ -brownSum ξ n ω ↔ brownSum ξ n ω ≤ ((0 : ℤ) : ℝ)
      rw [Int.cast_zero]
      exact neg_nonneg
    have h3 : {ω | ((0 : ℤ) : ℝ) < brownSum ξ n ω} = {ω | brownSum ξ n ω ≤ ((0 : ℤ) : ℝ)}ᶜ :=
      Set.ext fun ω => by
        change ((0 : ℤ) : ℝ) < brownSum ξ n ω ↔ ¬ brownSum ξ n ω ≤ ((0 : ℤ) : ℝ)
        exact not_le.symm
    have h4 : MeasurableSet {ω | brownSum ξ n ω ≤ ((0 : ℤ) : ℝ)} := hm measurableSet_Iic
    rw [h1, h2, h3, measure_add_measure_compl h4]
  induction n with
  | zero =>
    intro ξ h a ha
    rcases ha.eq_or_lt with ha | ha
    · subst ha
      exact hz 0 h
    · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have h0 : ∀ ω, brownSum ξ 0 ω = 0 := fun ω => Finset.sum_range_zero _
      have h1 : {ω | (a : ℝ) ≤ brownMax ξ 0 ω} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω h2 => ?_
        obtain ⟨k, hk, h3⟩ := (brown_le_max_iff ξ 0 ω _).1 h2
        rw [Nat.le_zero.1 hk, h0] at h3
        exact absurd h3 (not_le.2 ha')
      have h2 : {ω | (a : ℝ) ≤ brownSum ξ 0 ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h3 => absurd ((h0 ω) ▸ h3) (not_le.2 ha')
      have h3 : {ω | (a : ℝ) < brownSum ξ 0 ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h3 => absurd ((h0 ω) ▸ h3) (not_lt.2 ha'.le)
      rw [h1, h2, h3, measure_empty, add_zero]
  | succ n ih =>
    intro ξ h a ha
    rcases ha.eq_or_lt with ha | ha
    · subst ha
      exact hz (n + 1) h
    · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hS := brown_coordSum_measurable n
      have hM := brown_coordMax_measurable n
      have e1 := h.first_step (A := {ω | (a : ℝ) ≤ brownMax ξ (n + 1) ω})
        (E := {x | ((a - 1 : ℤ) : ℝ) ≤ brownMax (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x})
        (F := {x | ((a + 1 : ℤ) : ℝ) ≤ brownMax (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x})
        (hM measurableSet_Ici) (hM measurableSet_Ici)
        (fun ω hω => by
          change (a : ℝ) ≤ brownMax ξ (n + 1) ω ↔
            ((a - 1 : ℤ) : ℝ) ≤ brownMax (fun k => ξ (k + 1)) n ω
          rw [brown_le_max_succ ξ n ω ha', hω]
          push_cast
          exact Iff.rfl)
        (fun ω hω => by
          change (a : ℝ) ≤ brownMax ξ (n + 1) ω ↔
            ((a + 1 : ℤ) : ℝ) ≤ brownMax (fun k => ξ (k + 1)) n ω
          rw [brown_le_max_succ ξ n ω ha', hω, sub_neg_eq_add]
          push_cast
          exact Iff.rfl)
      have e2 := h.first_step (A := {ω | (a : ℝ) ≤ brownSum ξ (n + 1) ω})
        (E := {x | ((a - 1 : ℤ) : ℝ) ≤ brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x})
        (F := {x | ((a + 1 : ℤ) : ℝ) ≤ brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x})
        (hS measurableSet_Ici) (hS measurableSet_Ici)
        (fun ω hω => by
          change (a : ℝ) ≤ brownSum ξ (n + 1) ω ↔
            ((a - 1 : ℤ) : ℝ) ≤ brownSum (fun k => ξ (k + 1)) n ω
          rw [brown_sum_succ, hω]
          push_cast
          exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
        (fun ω hω => by
          change (a : ℝ) ≤ brownSum ξ (n + 1) ω ↔
            ((a + 1 : ℤ) : ℝ) ≤ brownSum (fun k => ξ (k + 1)) n ω
          rw [brown_sum_succ, hω]
          push_cast
          exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
      have e3 := h.first_step (A := {ω | (a : ℝ) < brownSum ξ (n + 1) ω})
        (E := {x | ((a - 1 : ℤ) : ℝ) < brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x})
        (F := {x | ((a + 1 : ℤ) : ℝ) < brownSum (fun (k : ℕ) (x : ℕ → ℝ) => x k) n x})
        (measurableSet_lt measurable_const hS) (measurableSet_lt measurable_const hS)
        (fun ω hω => by
          change (a : ℝ) < brownSum ξ (n + 1) ω ↔
            ((a - 1 : ℤ) : ℝ) < brownSum (fun k => ξ (k + 1)) n ω
          rw [brown_sum_succ, hω]
          push_cast
          exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
        (fun ω hω => by
          change (a : ℝ) < brownSum ξ (n + 1) ω ↔
            ((a + 1 : ℤ) : ℝ) < brownSum (fun k => ξ (k + 1)) n ω
          rw [brown_sum_succ, hω]
          push_cast
          exact ⟨fun h3 => by linarith, fun h3 => by linarith⟩)
      have i1 := ih h.shift (a := a - 1) (by omega)
      have i2 := ih h.shift (a := a + 1) (by omega)
      have key : ∀ c m m' s s' t t' : ℝ≥0∞, m = s + t → m' = s' + t' →
          c * m + c * m' = c * s + c * s' + (c * t + c * t') := by
        rintro c _ _ s s' t t' rfl rfl
        ring
      rw [e1, e2, e3]
      exact key _ _ _ _ _ _ _ i1 i2

omit [MeasurableSpace Ω] in
/-- The sums are integers. -/
theorem brown_sum_int {ξ : ℕ → Ω → ℝ} {ω : Ω} (h : ∀ k, ξ k ω = 1 ∨ ξ k ω = -1) (n : ℕ) :
    ∃ z : ℤ, brownSum ξ n ω = z := by
  induction n with
  | zero => exact ⟨0, by rw [Int.cast_zero]; exact Finset.sum_range_zero _⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    have h1 : brownSum ξ (n + 1) ω = brownSum ξ n ω + ξ n ω := Finset.sum_range_succ _ _
    rcases h n with h2 | h2
    · exact ⟨z + 1, by rw [h1, hz, h2]; push_cast; ring⟩
    · exact ⟨z - 1, by rw [h1, hz, h2]; push_cast; ring⟩

omit [MeasurableSpace Ω] in
/-- The maximum is an integer. -/
theorem brown_max_int {ξ : ℕ → Ω → ℝ} {ω : Ω} (h : ∀ k, ξ k ω = 1 ∨ ξ k ω = -1) (n : ℕ) :
    ∃ z : ℤ, brownMax ξ n ω = z := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n))
    fun k => brownSum ξ k ω
  obtain ⟨z, hz⟩ := brown_sum_int h k
  exact ⟨z, hk.trans hz⟩

/-- An integer variable is at least `a` when it is `a` or at least `a + 1`. -/
theorem brown_int_split {X : Ω → ℝ} (hX : Measurable X) (h : ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = z) (a : ℤ) :
    P {ω | (a : ℝ) ≤ X ω} = P {ω | X ω = a} + P {ω | ((a + 1 : ℤ) : ℝ) ≤ X ω} := by
  have hd : Disjoint {ω | X ω = a} {ω | ((a + 1 : ℤ) : ℝ) ≤ X ω} := by
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    have h3 : ((a + 1 : ℤ) : ℝ) ≤ a := le_of_le_of_eq h2 h1
    have h4 : a + 1 ≤ a := by exact_mod_cast h3
    omega
  have hm : MeasurableSet {ω | ((a + 1 : ℤ) : ℝ) ≤ X ω} := hX measurableSet_Ici
  rw [← measure_union hd hm]
  refine measure_congr ?_
  filter_upwards [h] with ω hω
  obtain ⟨z, hz⟩ := hω
  change (a : ℝ) ≤ X ω ↔ X ω = a ∨ ((a + 1 : ℤ) : ℝ) ≤ X ω
  rw [hz, Int.cast_le, Int.cast_inj, Int.cast_le]
  omega

/-- **Theorem (Reflection principle for the walk).** Let `a ≥ 0` and `b ≤ a` be integers. Then
`P(M_n ≥ a, S_n = b) = P(S_n = 2a - b)`. Hence `P(M_n ≥ a) = P(S_n ≥ a) + P(S_n > a)` and
`P(M_n = a) = P(S_n = a) + P(S_n = a + 1)`.

In Lean: the walk is `brownSum ξ`, and its maximum is `brownMax ξ`. -/
@[book "thm:brown-walk-reflection"]
theorem brown_walk_reflection {ξ : ℕ → Ω → ℝ} (h : BrownSigns ξ P) (n : ℕ) {a : ℤ} (ha : 0 ≤ a) :
    (∀ b : ℤ, b ≤ a → P {ω | (a : ℝ) ≤ brownMax ξ n ω ∧ brownSum ξ n ω = b} =
      P {ω | brownSum ξ n ω = 2 * a - b}) ∧
    P {ω | (a : ℝ) ≤ brownMax ξ n ω} =
      P {ω | (a : ℝ) ≤ brownSum ξ n ω} + P {ω | (a : ℝ) < brownSum ξ n ω} ∧
    P {ω | brownMax ξ n ω = a} =
      P {ω | brownSum ξ n ω = a} + P {ω | brownSum ξ n ω = a + 1} := by
  have := h.isProbabilityMeasure
  refine ⟨fun b hb => brown_reflection_joint n h ha hb, brown_reflection_tail n h ha, ?_⟩
  have hS := brown_sum_measurable h.measurable n
  have hM := brown_max_measurable h.measurable n
  have hSi : ∀ᵐ ω ∂P, ∃ z : ℤ, brownSum ξ n ω = z :=
    h.ae_signs.mono fun ω hω => brown_sum_int hω n
  have hMi : ∀ᵐ ω ∂P, ∃ z : ℤ, brownMax ξ n ω = z :=
    h.ae_signs.mono fun ω hω => brown_max_int hω n
  -- `S_n > c` and `S_n ≥ c + 1` are the same event
  have hlt : ∀ c : ℤ, P {ω | (c : ℝ) < brownSum ξ n ω} =
      P {ω | ((c + 1 : ℤ) : ℝ) ≤ brownSum ξ n ω} := by
    intro c
    refine measure_congr ?_
    filter_upwards [hSi] with ω hω
    obtain ⟨z, hz⟩ := hω
    rw [hz, Int.cast_lt, Int.cast_le]
    omega
  have h1 := brown_reflection_tail n h ha
  have h2 := brown_reflection_tail n h (a := a + 1) (by omega)
  have h3 := brown_int_split hM hMi a
  have h4 := brown_int_split hS hSi a
  have h5 := brown_int_split hS hSi (a + 1)
  have h6 := hlt a
  have h7 := hlt (a + 1)
  have h8 : P {ω | brownSum ξ n ω = ((a + 1 : ℤ) : ℝ)} = P {ω | brownSum ξ n ω = a + 1} := by
    rw [Int.cast_add, Int.cast_one]
  refine (ENNReal.add_left_inj (measure_ne_top P {ω | ((a + 1 : ℤ) : ℝ) ≤ brownMax ξ n ω})).1 ?_
  rw [← h3, h1, h2, h4, h6, h7, ← h8]
  have key : ∀ p q r s : ℝ≥0∞, r = q + s → p + r + r = p + q + (r + s) := by
    rintro p q _ s rfl
    ring
  exact key _ _ _ _ h5

/-! ### The finite-dimensional limits -/

/-- The mean of a step is `0`. -/
theorem BrownSigns.integral_step {ξ : ℕ → Ω → ℝ} (h : BrownSigns ξ P) (k : ℕ) :
    ∫ ω, ξ k ω ∂P = 0 := by
  have := h.isProbabilityMeasure
  have hm1 : MeasurableSet {ω | ξ k ω = 1} := h.measurable k (measurableSet_singleton 1)
  have hm2 : MeasurableSet {ω | ξ k ω = -1} := h.measurable k (measurableSet_singleton (-1))
  have e : ξ k =ᵐ[P] fun ω => {ω | ξ k ω = 1}.indicator (fun _ => (1 : ℝ)) ω -
      {ω | ξ k ω = -1}.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [h.ae_sign k] with ω hω
    rcases hω with hω | hω
    · have h1 : ω ∉ {ω | ξ k ω = -1} := fun h2 => by
        have h3 : (1 : ℝ) = -1 := hω.symm.trans h2
        norm_num at h3
      rw [Set.indicator_of_mem (show ω ∈ {ω | ξ k ω = 1} from hω),
        Set.indicator_of_notMem h1, hω, sub_zero]
    · have h1 : ω ∉ {ω | ξ k ω = 1} := fun h2 => by
        have h3 : (-1 : ℝ) = 1 := hω.symm.trans h2
        norm_num at h3
      rw [Set.indicator_of_mem (show ω ∈ {ω | ξ k ω = -1} from hω),
        Set.indicator_of_notMem h1, hω, zero_sub]
  have i1 : Integrable (fun ω => {ω | ξ k ω = 1}.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const (1 : ℝ)).indicator hm1
  have i2 : Integrable (fun ω => {ω | ξ k ω = -1}.indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const (1 : ℝ)).indicator hm2
  have j1 : ∫ ω, {ω | ξ k ω = 1}.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real {ω | ξ k ω = 1} :=
    integral_indicator_one hm1
  have j2 : ∫ ω, {ω | ξ k ω = -1}.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real {ω | ξ k ω = -1} :=
    integral_indicator_one hm2
  rw [integral_congr_ae e, integral_sub i1 i2, j1, j2, measureReal_def, measureReal_def, h.up,
    h.down, sub_self]

/-- The characteristic function of a step is `cos t`. -/
theorem BrownSigns.chf_step {ξ : ℕ → Ω → ℝ} (h : BrownSigns ξ P) (k : ℕ) (t : ℝ) :
    chf P (ξ k) t = (Real.cos t : ℂ) := by
  have := h.isProbabilityMeasure
  have h1 : ∫ ω, Real.cos (t * ξ k ω) ∂P = Real.cos t := by
    have e : (fun ω => Real.cos (t * ξ k ω)) =ᵐ[P] fun _ => Real.cos t := by
      filter_upwards [h.ae_sign k] with ω hω
      rcases hω with hω | hω
      · rw [hω, mul_one]
      · rw [hω, mul_neg_one, Real.cos_neg]
    rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
  have h2 : ∫ ω, Real.sin (t * ξ k ω) ∂P = 0 := by
    have e : (fun ω => Real.sin (t * ξ k ω)) =ᵐ[P] fun ω => Real.sin t * ξ k ω := by
      filter_upwards [h.ae_sign k] with ω hω
      rcases hω with hω | hω
      · rw [hω, mul_one, mul_one]
      · rw [hω, mul_neg_one, mul_neg_one, Real.sin_neg]
    rw [integral_congr_ae e, integral_const_mul, h.integral_step, mul_zero]
  rw [chf_eq_cos_add_sin (h.measurable k), h1, h2, Complex.ofReal_zero, mul_zero, add_zero]

/-- The characteristic function of a weighted sum of the steps. -/
theorem BrownSigns.chf_weighted {ξ : ℕ → Ω → ℝ} (h : BrownSigns ξ P) (N : ℕ) (c : ℕ → ℝ) :
    chf P (fun ω => ∑ k ∈ Finset.range N, c k * ξ k ω) 1 =
      ∏ k ∈ Finset.range N, (Real.cos (c k) : ℂ) := by
  have := h.isProbabilityMeasure
  have hind : iIndepFun (fun (k : Fin N) ω => c k * ξ k ω) P :=
    (h.indep.precomp Fin.val_injective).comp (fun (k : Fin N) (x : ℝ) => c k * x)
      fun k => measurable_const_mul (c k)
  have h1 := chf_sum.2 N (fun (k : Fin N) ω => c k * ξ k ω)
    (fun k => (h.measurable k).const_mul (c k)) hind 1
  have e : (fun ω => ∑ k ∈ Finset.range N, c k * ξ k ω) = fun ω => ∑ k : Fin N, c k * ξ k ω :=
    funext fun ω => Finset.sum_range fun k => c k * ξ k ω
  rw [e, h1, Finset.prod_range fun k => (Real.cos (c k) : ℂ)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← h.chf_step k (c k)]
  unfold chf
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((c k * ξ k ω : ℝ) : ℂ)) =
    Complex.exp (Complex.I * (c k : ℂ) * (ξ k ω : ℂ))
  rw [Complex.ofReal_one, Complex.ofReal_mul, mul_one, mul_assoc]

/-- The cosine is near to `e^{-x²/2}`. -/
theorem brown_cos_gap (x : ℝ) : |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ 2 * x ^ 4 := by
  have e : |x| ^ 4 = x ^ 4 := (show Even 4 by decide).pow_abs x
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 := Real.cos_bound hx
    have h2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
    have h3 : |-(x ^ 2 / 2)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have h4 := Real.abs_exp_sub_one_sub_id_le h3
    rw [e] at h1
    have h5 := abs_le.1 h1
    have h6 := abs_le.1 h4
    have h7 : 0 ≤ x ^ 4 := by positivity
    have h8 : (-(x ^ 2 / 2)) ^ 2 = x ^ 4 / 4 := by ring
    rw [h8] at h6
    exact abs_le.2 ⟨by linarith [h5.1, h6.2], by linarith [h5.2, h6.1]⟩
  · have h1 : 1 ≤ x ^ 4 := e ▸ one_le_pow₀ hx.le
    have h2 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    have h3 := Real.exp_pos (-(x ^ 2 / 2))
    have h4 := Real.cos_le_one x
    have h5 := Real.neg_one_le_cos x
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem brown_sum_ite {M N : ℕ} (h : M ≤ N) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range M, f k = ∑ k ∈ Finset.range N, (if k < M then 1 else 0) * f k := by
  have e : ∀ k, (if k < M then (1 : ℝ) else 0) * f k = if k < M then f k else 0 := fun k => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  omega

theorem brown_sum_ite_mul {M M' N : ℕ} (h : M ≤ N) :
    ∑ k ∈ Finset.range N, (if k < M then (1 : ℝ) else 0) * (if k < M' then 1 else 0) =
      min (M : ℝ) M' := by
  have e : ∀ k, (if k < M then (1 : ℝ) else 0) * (if k < M' then 1 else 0) =
      (if k < min M M' then 1 else 0) * 1 := fun k => by
    by_cases h1 : k < M <;> by_cases h2 : k < M' <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun k _ => e k,
    ← brown_sum_ite ((min_le_left M M').trans h) fun _ => (1 : ℝ), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_min]

section Fdd

variable {m : ℕ}

/-- The matrix `Σ_{ij} = min(t_i, t_j)`. -/
noncomputable def brownMinMatrix (t : Fin m → ℝ≥0) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => min (t i : ℝ) (t j)

/-- The weight of the step `k` in `∑ u_i W_n(t_i)`. -/
noncomputable def brownWeight (t : Fin m → ℝ≥0) (u : Fin m → ℝ) (n k : ℕ) : ℝ :=
  ∑ i, u i * (if k < ⌊(n : ℝ) * t i⌋₊ then 1 else 0) / √n

/-- A number of steps that contains all the steps of `W_n(t_1), …, W_n(t_m)`. -/
noncomputable def brownHorizon (t : Fin m → ℝ≥0) (n : ℕ) : ℕ := ∑ i, ⌊(n : ℝ) * t i⌋₊

theorem brown_floor_le_horizon (t : Fin m → ℝ≥0) (n : ℕ) (i : Fin m) :
    ⌊(n : ℝ) * t i⌋₊ ≤ brownHorizon t n :=
  Finset.single_le_sum (f := fun i => ⌊(n : ℝ) * t i⌋₊) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

omit [MeasurableSpace Ω] in
theorem brown_walk_form (ξ : ℕ → Ω → ℝ) (t : Fin m → ℝ≥0) (u : Fin m → ℝ) (n : ℕ) (ω : Ω) :
    ∑ i, u i * brownWalk ξ n (t i) ω =
      ∑ k ∈ Finset.range (brownHorizon t n), brownWeight t u n k * ξ k ω := by
  unfold brownWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold brownWalk brownSum
  rw [brown_sum_ite (brown_floor_le_horizon t n i), Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem brown_weight_sq (t : Fin m → ℝ≥0) (u : Fin m → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (brownHorizon t n), brownWeight t u n k ^ 2 =
      ∑ i, ∑ j, u i * u j * min ((⌊(n : ℝ) * t i⌋₊ : ℝ) / n) ((⌊(n : ℝ) * t j⌋₊ : ℝ) / n) := by
  have hs : (√(n : ℝ)) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have e : ∀ k, brownWeight t u n k ^ 2 = ∑ i, ∑ j, u i * u j / n *
      ((if k < ⌊(n : ℝ) * t i⌋₊ then (1 : ℝ) else 0) *
        (if k < ⌊(n : ℝ) * t j⌋₊ then 1 else 0)) := fun k => by
    unfold brownWeight
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [div_mul_div_comm, hs]
    ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, brown_sum_ite_mul (brown_floor_le_horizon t n i),
    min_div_div_right (Nat.cast_nonneg n)]
  ring

theorem brown_floor_tendsto (s : ℝ≥0) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * s⌋₊ : ℝ) / n) atTop (𝓝 (s : ℝ)) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (s : ℝ)) s.2).comp
    tendsto_natCast_atTop_atTop
  refine h1.congr fun n => ?_
  change (⌊(s : ℝ) * (n : ℝ)⌋₊ : ℝ) / n = _
  rw [mul_comm]

theorem brown_weight_sq_tendsto (t : Fin m → ℝ≥0) (u : Fin m → ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (brownHorizon t n), brownWeight t u n k ^ 2) atTop
      (𝓝 (u ⬝ᵥ Matrix.mulVec (brownMinMatrix t) u)) := by
  have e : u ⬝ᵥ Matrix.mulVec (brownMinMatrix t) u =
      ∑ i, ∑ j, u i * u j * min (t i : ℝ) (t j) := by
    unfold dotProduct Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change u i * (min (t i : ℝ) (t j) * u j) = _
    ring
  rw [e]
  refine Tendsto.congr (fun n => (brown_weight_sq t u n).symm) ?_
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((brown_floor_tendsto (t i)).min (brown_floor_tendsto (t j))).const_mul _

/-- The matrix `min(t_i, t_j)` is positive semidefinite. -/
theorem brown_minMatrix_posSemidef (t : Fin m → ℝ≥0) : (brownMinMatrix t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    change star (min (t j : ℝ) (t i)) = min (t i : ℝ) (t j)
    rw [star_trivial, min_comm]
  · rw [star_trivial]
    exact ge_of_tendsto' (brown_weight_sq_tendsto t x) fun n =>
      Finset.sum_nonneg fun k _ => sq_nonneg _

theorem brown_weight_abs_le (t : Fin m → ℝ≥0) (u : Fin m → ℝ) (n k : ℕ) :
    |brownWeight t u n k| ≤ (∑ i, |u i|) / √n := by
  unfold brownWeight
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  split_ifs <;> simp

theorem brown_weight_pow_tendsto (t : Fin m → ℝ≥0) (u : Fin m → ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (brownHorizon t n), 2 * brownWeight t u n k ^ 4) atTop
      (𝓝 0) := by
  have hb : ∀ n : ℕ, ∑ k ∈ Finset.range (brownHorizon t n), 2 * brownWeight t u n k ^ 4 ≤
      2 * (∑ i, |u i|) ^ 4 * ((brownHorizon t n : ℝ) / n) * (1 / n) := fun n => by
    have hs : (√(n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
    have h1 : ∀ k ∈ Finset.range (brownHorizon t n), 2 * brownWeight t u n k ^ 4 ≤
        2 * ((∑ i, |u i|) ^ 4 / (n : ℝ) ^ 2) := fun k _ => by
      rw [← hs, ← div_pow, ← (show Even 4 by decide).pow_abs (brownWeight t u n k)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (brown_weight_abs_le t u n k) 4) zero_le_two
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
    ring
  have h2 : Tendsto (fun n : ℕ => (brownHorizon t n : ℝ) / n) atTop (𝓝 (∑ i, (t i : ℝ))) := by
    have e : ∀ n : ℕ, ∑ i, (⌊(n : ℝ) * t i⌋₊ : ℝ) / n = (brownHorizon t n : ℝ) / n := fun n => by
      unfold brownHorizon
      rw [Nat.cast_sum, Finset.sum_div]
    exact (tendsto_finsetSum _ fun i _ => brown_floor_tendsto (t i)).congr e
  have h3 := (h2.const_mul (2 * (∑ i, |u i|) ^ 4)).mul
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at h3
  exact squeeze_zero (fun n => Finset.sum_nonneg fun k _ => by positivity) hb h3

theorem brown_walk_measurable {ξ : ℕ → Ω → ℝ} (h : ∀ k, Measurable (ξ k)) (n : ℕ) (t : ℝ≥0) :
    Measurable (brownWalk ξ n t) :=
  (brown_sum_measurable h _).div_const _

/-- **Proposition (Finite-dimensional limits of the walk).** Let `0 ≤ t₁ < t₂ < ⋯ < t_m`. Then
`(W_n(t₁), …, W_n(t_m)) ⇒ N(0, Σ)` with `Σ_{ij} = min(t_i, t_j)`.

In Lean: `Σ` is `brownMinMatrix t`, and it is shown to be positive semidefinite. The limit is any
random vector with the law `N(0, Σ)`. The order of the times is not needed. -/
@[book "prop:brown-walk-fdd"]
theorem brown_walk_fdd {ξ : ℕ → Ω → ℝ} (h : BrownSigns ξ P) (t : Fin m → ℝ≥0) :
    (brownMinMatrix t).PosSemidef ∧
    ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Z : Ω' → EuclideanSpace ℝ (Fin m)}, LindGaussianVector P' Z 0 (brownMinMatrix t) →
      wconvInLaw (fun _ : ℕ => P) (fun n ω => WithLp.toLp 2 fun i => brownWalk ξ n (t i) ω)
        P' Z := by
  have := h.isProbabilityMeasure
  refine ⟨brown_minMatrix_posSemidef t, ?_⟩
  intro Ω' _ P' _ Z hZ
  have hW : ∀ n, Measurable fun ω =>
      (WithLp.toLp 2 fun i => brownWalk ξ n (t i) ω : EuclideanSpace ℝ (Fin m)) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i => brown_walk_measurable h.measurable n (t i))
  refine ((chf_cramer_wold hW hZ.measurable).out 1 3).2 fun u => ?_
  have e1 : ∀ n, chfVec P (fun ω => WithLp.toLp 2 fun i => brownWalk ξ n (t i) ω) u =
      ∏ k ∈ Finset.range (brownHorizon t n), (Real.cos (brownWeight t u.ofLp n k) : ℂ) := by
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
  have h1 : Tendsto (fun n => ((Real.exp (-((∑ k ∈ Finset.range (brownHorizon t n),
      brownWeight t u.ofLp n k ^ 2) / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-((u.ofLp ⬝ᵥ Matrix.mulVec (brownMinMatrix t) u.ofLp) / 2)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      ((brown_weight_sq_tendsto t u.ofLp).div_const 2).neg)
  refine tendsto_of_tendsto_of_dist h1 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (brown_weight_pow_tendsto t u.ofLp)
  rw [e1, dist_comm, dist_eq_norm]
  have e3 : ((Real.exp (-((∑ k ∈ Finset.range (brownHorizon t n),
      brownWeight t u.ofLp n k ^ 2) / 2)) : ℝ) : ℂ) =
      ∏ k ∈ Finset.range (brownHorizon t n),
        ((Real.exp (-(brownWeight t u.ofLp n k ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_div]
  rw [e3]
  refine (chf_prod_gap _ (fun k _ => ?_) fun k _ => ?_).trans (Finset.sum_le_sum fun k _ => ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact brown_cos_gap _

end Fdd

end Math3.P3
