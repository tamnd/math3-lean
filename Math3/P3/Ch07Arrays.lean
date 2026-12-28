/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
import Math3.D1.Ch08PartitionsStirling
import Math3.P1.Ch05DiscreteDistributions
import Math3.P3.Ch06LevyContinuity

/-!
# P3 Chapter 7: triangular arrays and the Lindeberg-Feller theorem

This module states and proves results of Chapter 7 of the volume P3.

* The number of cycles of a random permutation as a sum of independent indicators.
* Triangular arrays, Lindeberg's condition, Lyapunov's condition and Feller's condition.
* The Lindeberg-Feller theorem.

Not stated here: `alg:lind-cycles`, `alg:lind-lindeberg` and `alg:lind-berry-esseen`, which are
programs. The Go tests of the handbook check them.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

section Bernoulli

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A Bernoulli variable has only the values `0` and `1`, almost surely. -/
theorem lind_bernoulli_ae {I : Ω → ℕ} (hI : Measurable I) {p : ℝ} (h : P1.DlBernoulli P I p) :
    ∀ᵐ ω ∂P, I ω = 0 ∨ I ω = 1 := by
  have h1 : MeasurableSet {ω | I ω = 1} := hI (measurableSet_singleton 1)
  have h0 : MeasurableSet {ω | I ω = 0} := hI (measurableSet_singleton 0)
  have hd : Disjoint {ω | I ω = 0} {ω | I ω = 1} :=
    Set.disjoint_left.2 fun ω (a : I ω = 0) (b : I ω = 1) => by omega
  have hu : P.real ({ω | I ω = 0} ∪ {ω | I ω = 1}) = 1 := by
    rw [measureReal_union hd h1, h.1, h.2]
    ring
  have hu' : P ({ω | I ω = 0} ∪ {ω | I ω = 1}) = 1 := by
    rw [← ofReal_measureReal (measure_ne_top _ _), hu, ENNReal.ofReal_one]
  rw [ae_iff]
  have hs : {ω | ¬(I ω = 0 ∨ I ω = 1)} ⊆ ({ω | I ω = 0} ∪ {ω | I ω = 1})ᶜ := fun ω hω h => hω h
  exact measure_mono_null hs ((prob_compl_eq_zero_iff (h0.union h1)).2 hu')

/-- The mean and the variance of a Bernoulli variable. -/
theorem lind_bernoulli_moments {I : Ω → ℕ} (hI : Measurable I) {p : ℝ}
    (h : P1.DlBernoulli P I p) :
    MemLp (fun ω => (I ω : ℝ)) 2 P ∧ ∫ ω, (I ω : ℝ) ∂P = p ∧
      Var[fun ω => (I ω : ℝ); P] = p * (1 - p) := by
  have hae := lind_bernoulli_ae hI h
  have hm : Measurable fun ω => (I ω : ℝ) := measurable_from_top.comp hI
  have hL : MemLp (fun ω => (I ω : ℝ)) 2 P :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (hae.mono fun ω hω => by
      rcases hω with hω | hω <;> simp [hω])
  have hE : ∫ ω, (I ω : ℝ) ∂P = p := by
    have h2 : (fun ω => (I ω : ℝ)) =ᵐ[P] {ω | I ω = 1}.indicator 1 := hae.mono fun ω hω => by
      rcases hω with hω | hω <;> simp [Set.indicator, hω]
    have hs : MeasurableSet {ω | I ω = 1} := hI (measurableSet_singleton 1)
    rw [integral_congr_ae h2, integral_indicator_one hs]
    exact h.1
  refine ⟨hL, hE, ?_⟩
  have h2 : ∫ ω, ((fun ω => (I ω : ℝ)) ^ 2) ω ∂P = p := by
    rw [← hE]
    refine integral_congr_ae (hae.mono fun ω hω => ?_)
    rcases hω with hω | hω <;> simp [hω]
  rw [variance_eq_sub hL, hE, h2]
  ring

omit [IsProbabilityMeasure P] in
/-- The last member of an independent family is independent of the tuple of the others. -/
theorem lind_indep_last {β : Type*} [MeasurableSpace β] {n : ℕ} {I : Fin (n + 1) → Ω → β}
    (hI : ∀ k, Measurable (I k)) (h : iIndepFun I P) :
    IndepFun (fun ω (k : Fin n) => I k.castSucc ω) (I (Fin.last n)) P := by
  have h1 := h.indepFun_finset {Fin.last n}ᶜ {Fin.last n} disjoint_compl_left hI
  have hl : Fin.last n ∈ ({Fin.last n} : Finset (Fin (n + 1))) := Finset.mem_singleton_self _
  have hψ : Measurable fun v : ({Fin.last n} : Finset (Fin (n + 1))) → β => v ⟨_, hl⟩ :=
    measurable_pi_apply _
  exact h1.comp
    (φ := fun v (k : Fin n) => v ⟨k.castSucc, by simp [Fin.castSucc_ne_last]⟩)
    (Measurable.of_eval fun k => measurable_pi_apply _) hψ

omit [IsProbabilityMeasure P] in
/-- The variance of a finite sum of independent variables is the sum of the variances. -/
theorem lind_variance_sum {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ} (h2 : ∀ i, MemLp (Y i) 2 P)
    (h : iIndepFun Y P) : Var[fun ω => ∑ i, Y i ω; P] = ∑ i, Var[Y i; P] := by
  have h1 := IndepFun.variance_sum (s := Finset.univ) (X := Y) (μ := P) (fun i _ => h2 i)
    fun i _ j _ hij => h.indepFun hij
  rw [← h1]
  congr 1
  funext ω
  rw [Finset.sum_apply]

end Bernoulli

/-! ### The cycles of a random permutation -/

section Cycles

/-- The number `K_n` of cycles of a permutation of `n` things. -/
noncomputable def lindCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (D1.ptnCycleDecomposition σ).card

theorem lind_stirling_zero (n : ℕ) : (Nat.stirlingFirst n 0 : ℝ) * n = 0 := by
  cases n with
  | zero => simp
  | succ m => simp [Nat.stirlingFirst_succ_zero]

/-- The masses of the sum of independent indicators with the parameters `1/k`: they are
`c(n, j) / n!`. -/
theorem lind_sum_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (n : ℕ) : ∀ {I : Fin n → Ω → ℕ}, (∀ k, Measurable (I k)) → iIndepFun I P →
      (∀ k : Fin n, P1.DlBernoulli P (I k) (1 / ((k : ℝ) + 1))) →
      ∀ j, P.real {ω | ∑ k, I k ω = j} = (Nat.stirlingFirst n j : ℝ) / n.factorial := by
  induction n with
  | zero =>
    intro I _ _ _ j
    cases j with
    | zero => simp [Nat.stirlingFirst_zero]
    | succ j => simp [Nat.stirlingFirst_zero_succ]
  | succ n ih =>
    intro I hI hind hB j
    set S : Ω → ℕ := fun ω => ∑ k : Fin n, I k.castSucc ω with hSdef
    set J : Ω → ℕ := I (Fin.last n) with hJ
    have hS : Measurable S := Finset.measurable_fun_sum _ fun k _ => hI _
    have hφ : Measurable fun v : Fin n → ℕ => ∑ k, v k :=
      Finset.measurable_fun_sum _ fun k _ => measurable_pi_apply k
    have hSJ : IndepFun S J P := (lind_indep_last hI hind).comp hφ measurable_id
    have hlaw : ∀ a, P.real {ω | S ω = a} = (Nat.stirlingFirst n a : ℝ) / n.factorial :=
      ih (fun k => hI k.castSucc) (hind.precomp (Fin.castSucc_injective n))
        fun k => by simpa using hB k.castSucc
    have hb : P1.DlBernoulli P J (1 / ((n : ℝ) + 1)) := by
      simpa using hB (Fin.last n)
    have hprod : ∀ a b : ℕ, P.real {ω | S ω = a ∧ J ω = b} =
        P.real {ω | S ω = a} * P.real {ω | J ω = b} := fun a b => by
      have h1 := hSJ.measure_inter_preimage_eq_mul {a} {b} (measurableSet_singleton a)
        (measurableSet_singleton b)
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_mul] at h2
    have hsum : ∀ ω, ∑ k, I k ω = S ω + J ω := fun ω => Fin.sum_univ_castSucc _
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [hsum]
    cases j with
    | zero =>
      have h1 : {ω | S ω + J ω = 0} = {ω | S ω = 0 ∧ J ω = 0} := by
        ext ω
        exact Nat.add_eq_zero_iff
      have h2 : 1 - 1 / ((n : ℝ) + 1) = n / (n + 1) := by
        field_simp
        ring
      rw [h1, hprod, hlaw, hb.2, h2, div_mul_div_comm, lind_stirling_zero, zero_div,
        Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_div]
    | succ j =>
      have hae := lind_bernoulli_ae (hI (Fin.last n)) hb
      have hd : Disjoint {ω | S ω = j + 1 ∧ J ω = 0} {ω | S ω = j ∧ J ω = 1} :=
        Set.disjoint_left.2 fun ω a b => by
          have a' : J ω = 0 := a.2
          have b' : J ω = 1 := b.2
          omega
      have hm : MeasurableSet {ω | S ω = j ∧ J ω = 1} :=
        (hS (measurableSet_singleton j)).inter (hI (Fin.last n) (measurableSet_singleton 1))
      have h1 : P.real {ω | S ω + J ω = j + 1} =
          P.real {ω | S ω = j + 1 ∧ J ω = 0} + P.real {ω | S ω = j ∧ J ω = 1} := by
        rw [← measureReal_union hd hm]
        refine measureReal_congr (hae.mono fun ω hω => ?_)
        change S ω + J ω = j + 1 ↔ (S ω = j + 1 ∧ J ω = 0) ∨ (S ω = j ∧ J ω = 1)
        have hω' : J ω = 0 ∨ J ω = 1 := hω
        omega
      rw [h1, hprod, hprod, hlaw, hlaw, hb.1, hb.2, Nat.stirlingFirst_succ_succ,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- The Bernoulli law with the parameter `p`, as a measure on `ℕ`. -/
noncomputable def lindBernLaw (p : ℝ) : Measure ℕ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

theorem lindBernLaw_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (lindBernLaw p) := by
  constructor
  rw [lindBernLaw, add_apply, smul_apply, smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem lindBernLaw_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : Ω → ℕ}
    (hI : Measurable I) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : P.map I = lindBernLaw p) :
    P1.DlBernoulli P I p := by
  have h2 : ∀ a : ℕ, P {ω | I ω = a} = lindBernLaw p {a} := fun a => by
    rw [← h, Measure.map_apply hI (measurableSet_singleton a)]
    rfl
  constructor
  · rw [measureReal_def, h2]
    simp [lindBernLaw, h0]
  · rw [measureReal_def, h2]
    simp [lindBernLaw, h1]

/-- The number of cycles of a uniform random permutation has the law of the sum of the
indicators. -/
theorem lind_cycles_law {n : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {π : Ω' → Equiv.Perm (Fin n)}
    (hπm : ∀ σ, MeasurableSet {ω | π ω = σ})
    (hπ : ∀ σ, P'.real {ω | π ω = σ} = 1 / n.factorial) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Fin n → Ω → ℕ} (hI : ∀ k, Measurable (I k))
    (hind : iIndepFun I P) (hB : ∀ k : Fin n, P1.DlBernoulli P (I k) (1 / ((k : ℝ) + 1))) :
    Measurable (fun ω => lindCycles (π ω)) ∧
      P'.map (fun ω => lindCycles (π ω)) = P.map fun ω => ∑ k, I k ω := by
  classical
  have hset : ∀ j : ℕ, {ω | lindCycles (π ω) = j} =
      ⋃ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin n) => lindCycles σ = j,
        {ω | π ω = σ} := fun j => by
    ext ω
    simp
  have hKm : Measurable fun ω => lindCycles (π ω) := measurable_to_countable' fun j => by
    change MeasurableSet {ω | lindCycles (π ω) = j}
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun σ _ => hπm σ
  have hK : ∀ j : ℕ, P'.real {ω | lindCycles (π ω) = j} =
      (Nat.stirlingFirst n j : ℝ) / n.factorial := fun j => by
    have h1 : P' {ω | lindCycles (π ω) = j} =
        ∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin n) => lindCycles σ = j,
          P' {ω | π ω = σ} := by
      rw [hset]
      refine measure_biUnion_finset (fun σ _ τ _ hστ => ?_) fun σ _ => hπm σ
      exact Set.disjoint_left.2 fun ω (a : π ω = σ) (b : π ω = τ) => hστ (a.symm.trans b)
    rw [measureReal_def, h1, ENNReal.toReal_sum fun σ _ => measure_ne_top _ _,
      Finset.sum_congr rfl fun σ _ => (show (P' {ω | π ω = σ}).toReal = _ from hπ σ),
      Finset.sum_const, nsmul_eq_mul,
      ← D1.ptnStirlingFirst_eq, mul_one_div]
    rfl
  have hSm : Measurable fun ω => ∑ k, I k ω := Finset.measurable_fun_sum _ fun k _ => hI k
  refine ⟨hKm, Measure.ext_of_singleton fun j => ?_⟩
  rw [Measure.map_apply hKm (measurableSet_singleton j),
    Measure.map_apply hSm (measurableSet_singleton j)]
  have h1 := (hK j).trans (lind_sum_law n hI hind hB j).symm
  rw [measureReal_def, measureReal_def] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

/-- The mean and the variance of a variable with values in `ℕ` depend only on its law. -/
theorem lind_nat_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : Ω → ℕ}
    (hK : Measurable K) :
    ∫ ω, (K ω : ℝ) ∂P = ∫ j, (j : ℝ) ∂(P.map K) ∧
      Var[fun ω => (K ω : ℝ); P] = Var[fun j : ℕ => (j : ℝ); P.map K] := by
  have hcast : Measurable fun j : ℕ => (j : ℝ) := measurable_from_top
  exact ⟨(integral_map hK.aemeasurable (f := fun j : ℕ => (j : ℝ))
    hcast.aestronglyMeasurable).symm,
    (variance_map (X := fun j : ℕ => (j : ℝ)) hcast.aemeasurable hK.aemeasurable).symm⟩

/-- The mean and the variance of the sum of the independent indicators. -/
theorem lind_sum_moments {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Fin n → Ω → ℕ} (hI : ∀ k, Measurable (I k))
    (hind : iIndepFun I P) (hB : ∀ k : Fin n, P1.DlBernoulli P (I k) (1 / ((k : ℝ) + 1))) :
    ∫ ω, ((∑ k, I k ω : ℕ) : ℝ) ∂P = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ∧
      Var[fun ω => ((∑ k, I k ω : ℕ) : ℝ); P] =
        ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) * (1 - 1 / ((k : ℝ) + 1)) := by
  have hcast : Measurable fun j : ℕ => (j : ℝ) := measurable_from_top
  have hind' : iIndepFun (fun k ω => (I k ω : ℝ)) P :=
    hind.comp (fun _ j => (j : ℝ)) fun _ => hcast
  have hmom := fun k => lind_bernoulli_moments (hI k) (hB k)
  have hsum : (fun ω => ((∑ k, I k ω : ℕ) : ℝ)) = fun ω => ∑ k, (I k ω : ℝ) :=
    funext fun ω => Nat.cast_sum _ _
  constructor
  · rw [hsum, integral_finsetSum _ fun k _ => (hmom k).1.integrable one_le_two,
      Finset.sum_congr rfl fun k _ => (hmom k).2.1]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / ((k : ℝ) + 1)) n
  · rw [hsum, lind_variance_sum (Y := fun k ω => (I k ω : ℝ)) (fun k => (hmom k).1) hind',
      Finset.sum_congr rfl fun k _ => (hmom k).2.2]
    exact Fin.sum_univ_eq_sum_range
      (fun k : ℕ => 1 / ((k : ℝ) + 1) * (1 - 1 / ((k : ℝ) + 1))) n

/-- **Proposition (the cycles as a sum of indicators).** Let `I₁, …, I_n` be independent, with
`P(I_k = 1) = 1/k = 1 - P(I_k = 0)`. Then the number `K_n` of cycles of a uniform random
permutation of `[n]` has the law of `I₁ + ⋯ + I_n`. In particular `E K_n = H_n = ∑_{k ≤ n} 1/k` and
`Var K_n = ∑_{k ≤ n} (1/k)(1 - 1/k) = H_n - ∑_{k ≤ n} 1/k²`.

In Lean: `[n]` is `Fin n`, `π` is a random permutation with `P(π = σ) = 1/n!` for each `σ`, and
`I k` for `k = 0, …, n - 1` is the indicator `I_{k+1}` of the book. -/
@[book "prop:lind-cycles"]
theorem lind_cycles {n : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {π : Ω' → Equiv.Perm (Fin n)}
    (hπm : ∀ σ, MeasurableSet {ω | π ω = σ})
    (hπ : ∀ σ, P'.real {ω | π ω = σ} = 1 / n.factorial) :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (I : Fin n → Ω → ℕ), (∀ k, Measurable (I k)) → iIndepFun I P →
      (∀ k : Fin n, P1.DlBernoulli P (I k) (1 / ((k : ℝ) + 1))) →
      P'.map (fun ω => lindCycles (π ω)) = P.map fun ω => ∑ k, I k ω) ∧
    ∫ ω, (lindCycles (π ω) : ℝ) ∂P' = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ∧
    Var[fun ω => (lindCycles (π ω) : ℝ); P'] =
      ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) * (1 - 1 / ((k : ℝ) + 1)) ∧
    Var[fun ω => (lindCycles (π ω) : ℝ); P'] =
      ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) - ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ 2 := by
  refine ⟨fun Ω _ P _ I hI hind hB => (lind_cycles_law hπm hπ hI hind hB).2, ?_⟩
  have hp0 : ∀ k : Fin n, (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hp1 : ∀ k : Fin n, 1 / ((k : ℝ) + 1) ≤ (1 : ℝ) := fun k => by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
  have hprob : ∀ k : Fin n, IsProbabilityMeasure (lindBernLaw (1 / ((k : ℝ) + 1))) := fun k =>
    lindBernLaw_prob (hp0 k) (hp1 k)
  obtain ⟨Ω, _, P, I, hI, hIlaw, hind, _⟩ := exists_hasLaw_indepFun (fun _ : Fin n => ℕ)
    fun k => lindBernLaw (1 / ((k : ℝ) + 1))
  have hB : ∀ k : Fin n, P1.DlBernoulli P (I k) (1 / ((k : ℝ) + 1)) := fun k =>
    lindBernLaw_spec (hI k) (hp0 k) (hp1 k) (hIlaw k).map_eq
  obtain ⟨hKm, hmap⟩ := lind_cycles_law hπm hπ hI hind hB
  have hSm : Measurable fun ω => ∑ k, I k ω := Finset.measurable_fun_sum _ fun k _ => hI k
  have hK := lind_nat_moments (P := P') hKm
  have hS := lind_nat_moments (P := P) hSm
  have hM := lind_sum_moments hI hind hB
  rw [hmap] at hK
  have hvar := (hK.2.trans hS.2.symm).trans hM.2
  refine ⟨(hK.1.trans hS.1.symm).trans hM.1, hvar, hvar.trans ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_sub, mul_one, one_div_mul_one_div, ← sq]

end Cycles

/-! ### Triangular arrays and the conditions -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- The part `E[Y² 1{|Y| > ε}]` of the second moment of `Y` that comes from the values above
`ε`. -/
noncomputable def lindTail (P : Measure Ω) (Y : Ω → ℝ) (ε : ℝ) : ℝ :=
  ∫ ω in {ω | ε < |Y ω|}, Y ω ^ 2 ∂P

theorem lind_tail_set (hY : Measurable Y) (ε : ℝ) : MeasurableSet {ω | ε < |Y ω|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp hY)

theorem lindTail_eq (hY : Measurable Y) (ε : ℝ) :
    lindTail P Y ε = ∫ ω, {ω | ε < |Y ω|}.indicator (fun ω => Y ω ^ 2) ω ∂P :=
  (integral_indicator (lind_tail_set hY ε)).symm

theorem lind_tail_integrable (hY : Measurable Y) (h2 : MemLp Y 2 P) (ε : ℝ) :
    Integrable (fun ω => {ω | ε < |Y ω|}.indicator (fun ω => Y ω ^ 2) ω) P :=
  h2.integrable_sq.indicator (lind_tail_set hY ε)

omit [MeasurableSpace Ω] in
theorem lind_tail_cases (Y : Ω → ℝ) (ε : ℝ) (ω : Ω) :
    (ε < |Y ω| ∧ {ω | ε < |Y ω|}.indicator (fun ω => Y ω ^ 2) ω = Y ω ^ 2) ∨
      (|Y ω| ≤ ε ∧ {ω | ε < |Y ω|}.indicator (fun ω => Y ω ^ 2) ω = 0) := by
  rcases lt_or_ge ε |Y ω| with h | h
  · exact Or.inl ⟨h, Set.indicator_of_mem (s := {ω | ε < |Y ω|}) h _⟩
  · exact Or.inr ⟨h, Set.indicator_of_notMem (s := {ω | ε < |Y ω|}) (not_lt.2 h) _⟩

theorem lindTail_nonneg (P : Measure Ω) (Y : Ω → ℝ) (ε : ℝ) : 0 ≤ lindTail P Y ε :=
  integral_nonneg fun _ => sq_nonneg _

/-- The second moment is at most `ε²` plus the part above `ε`. -/
theorem lind_second_le [IsProbabilityMeasure P] (hY : Measurable Y) (h2 : MemLp Y 2 P) {ε : ℝ} :
    ∫ ω, Y ω ^ 2 ∂P ≤ ε ^ 2 + lindTail P Y ε := by
  have h3 := lind_tail_integrable hY h2 ε
  have h4 : ∫ _ω : Ω, ε ^ 2 ∂P = ε ^ 2 := by simp
  rw [lindTail_eq hY]
  nth_rewrite 1 [← h4]
  rw [← integral_add (integrable_const _) h3]
  refine integral_mono h2.integrable_sq ((integrable_const _).add h3) fun ω => ?_
  change Y ω ^ 2 ≤ ε ^ 2 + _
  rcases lind_tail_cases Y ε ω with ⟨_, h⟩ | ⟨h1, h⟩
  · rw [h]
    linarith [sq_nonneg ε]
  · rw [h, add_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The mean of `min(|t| |Y|³/6, Y²)` is at most `|t| ε / 6` times the second moment plus the part
of the second moment above `ε`. -/
theorem lind_min_le (hY : Measurable Y) (h2 : MemLp Y 2 P) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    ∫ ω, min (|t| * |Y ω| ^ 3 / 6) (Y ω ^ 2) ∂P ≤
      |t| * ε / 6 * ∫ ω, Y ω ^ 2 ∂P + lindTail P Y ε := by
  have h3 := lind_tail_integrable hY h2 ε
  rw [lindTail_eq hY, ← integral_const_mul, ← integral_add (h2.integrable_sq.const_mul _) h3]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
    ((h2.integrable_sq.const_mul _).add h3) (ae_of_all _ fun ω => ?_)
  change min (|t| * |Y ω| ^ 3 / 6) (Y ω ^ 2) ≤ |t| * ε / 6 * Y ω ^ 2 + _
  rcases lind_tail_cases Y ε ω with ⟨_, h⟩ | ⟨h1, h⟩
  · rw [h]
    have h5 : 0 ≤ |t| * ε / 6 * Y ω ^ 2 := by positivity
    linarith [min_le_right (|t| * |Y ω| ^ 3 / 6) (Y ω ^ 2)]
  · rw [h, add_zero]
    refine (min_le_left _ _).trans ?_
    have h5 : |Y ω| ^ 3 ≤ ε * Y ω ^ 2 := by
      rw [← sq_abs, pow_succ' |Y ω| 2]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    calc |t| * |Y ω| ^ 3 / 6 ≤ |t| * (ε * Y ω ^ 2) / 6 := by gcongr
      _ = |t| * ε / 6 * Y ω ^ 2 := by ring

end Tail

section Arrays

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {k : ℕ → ℕ}
  {X : ∀ n, Fin (k n) → Ω n → ℝ}

/-- **Definition (triangular array).** A triangular array is a family of random variables
`X_{n,k}`, for `n ≥ 1` and `1 ≤ k ≤ k_n`, such that for each `n` the row `X_{n,1}, …, X_{n,k_n}` is
independent, `E X_{n,k} = 0`, `σ²_{n,k} = E X²_{n,k} < ∞`, and `∑_k σ²_{n,k} = 1`.

In Lean: the rows are numbered from `0`, so the row `n` here is the row `n + 1` of the book, and
the row `n` may live on its own probability space `(Ω n, P n)`. -/
@[book "def:lind-array"]
structure LindArray (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) : Prop where
  /-- each term is a random variable -/
  measurable : ∀ n j, Measurable (X n j)
  /-- each row is independent -/
  indep : ∀ n, iIndepFun (X n) (P n)
  /-- each second moment is finite -/
  memLp : ∀ n j, MemLp (X n j) 2 (P n)
  /-- each mean is `0` -/
  mean : ∀ n j, ∫ ω, X n j ω ∂(P n) = 0
  /-- the variances of each row add up to `1` -/
  var_sum : ∀ n, ∑ j, ∫ ω, X n j ω ^ 2 ∂(P n) = 1

/-- The row sum `S_n = X_{n,1} + ⋯ + X_{n,k_n}` of a triangular array. -/
@[book "def:lind-array"]
def lindRow (X : ∀ n, Fin (k n) → Ω n → ℝ) (n : ℕ) (ω : Ω n) : ℝ := ∑ j, X n j ω

theorem lindRow_measurable (h : LindArray P X) (n : ℕ) : Measurable (lindRow X n) :=
  Finset.measurable_fun_sum _ fun j _ => h.measurable n j

/-- The row sum has the mean `0` and the variance `1`. -/
@[book "def:lind-array"]
theorem lindArray_row [∀ n, IsProbabilityMeasure (P n)] (h : LindArray P X) (n : ℕ) :
    ∫ ω, lindRow X n ω ∂(P n) = 0 ∧ Var[lindRow X n; P n] = 1 := by
  constructor
  · change ∫ ω, ∑ j, X n j ω ∂(P n) = 0
    rw [integral_finsetSum _ fun j _ => (h.memLp n j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ => h.mean n j
  · change Var[fun ω => ∑ j, X n j ω; P n] = 1
    rw [lind_variance_sum (h.memLp n) (h.indep n), ← h.var_sum n]
    exact Finset.sum_congr rfl fun j _ =>
      variance_of_integral_eq_zero (h.measurable n j).aemeasurable (h.mean n j)

/-- **Definition (Lindeberg's condition).** For `ε > 0`, Lindeberg's sum of a triangular array is
`L_n(ε) = ∑_k E[X²_{n,k} 1{|X_{n,k}| > ε}]`. -/
@[book "def:lind-lindeberg"]
noncomputable def lindSum (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) (ε : ℝ)
    (n : ℕ) : ℝ :=
  ∑ j, lindTail (P n) (X n j) ε

/-- **Definition (Lindeberg's condition).** The array satisfies Lindeberg's condition when
`L_n(ε) → 0` as `n → ∞`, for each `ε > 0`. -/
@[book "def:lind-lindeberg"]
def LindCondition (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (lindSum P X ε) atTop (𝓝 0)

/-- **Definition (Lyapunov's condition).** A triangular array satisfies Lyapunov's condition when
for some `δ > 0`, `∑_k E|X_{n,k}|^{2+δ} → 0`.

In Lean: the means are integrals with values in `[0, ∞]`, so an infinite moment counts as `∞`. -/
@[book "def:lind-lyapunov"]
def LindLyapunov (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    Tendsto (fun n => ∑ j, ∫⁻ ω, ENNReal.ofReal (|X n j ω| ^ (2 + δ)) ∂(P n)) atTop (𝓝 0)

/-- The largest variance `max_k σ²_{n,k}` of the row `n`. -/
noncomputable def lindMaxVar (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) (n : ℕ) :
    ℝ :=
  ⨆ j, ∫ ω, X n j ω ^ 2 ∂(P n)

theorem lind_le_maxVar (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) (n : ℕ)
    (j : Fin (k n)) : ∫ ω, X n j ω ^ 2 ∂(P n) ≤ lindMaxVar P X n :=
  le_ciSup (f := fun j => ∫ ω, X n j ω ^ 2 ∂(P n)) (Set.finite_range _).bddAbove j

theorem lindMaxVar_nonneg (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) (n : ℕ) :
    0 ≤ lindMaxVar P X n :=
  Real.iSup_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem lindSum_nonneg (P : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (k n) → Ω n → ℝ) (ε : ℝ) (n : ℕ) :
    0 ≤ lindSum P X ε n :=
  Finset.sum_nonneg fun _ _ => lindTail_nonneg _ _ _

/-- The array `X_{n,k} = (Y_k - μ_k) / s_n` of a sequence `Y₁, Y₂, …`, with `μ_k = E Y_k`,
`s_n² = ∑_{k ≤ n} Var Y_k` and `k_n = n`. The row `n` here is the row `n + 1` of the book. -/
noncomputable def lindSequence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (j : Fin (n + 1)) (ω : Ω) : ℝ :=
  (Y j ω - ∫ ω, Y j ω ∂P) / √(∑ i : Fin (n + 1), Var[Y i; P])

/-- The array of a sequence of independent variables with finite variances is a triangular
array, when each `s_n` is positive. -/
theorem lindSequence_array {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (h2 : ∀ n, MemLp (Y n) 2 P) (hs : ∀ n : ℕ, 0 < ∑ i : Fin (n + 1), Var[Y i; P]) :
    LindArray (k := fun n => n + 1) (fun _ => P) (lindSequence P Y) where
  measurable n j := ((hY j).sub_const _).div_const _
  indep n :=
    (hind.precomp (g := fun i : Fin (n + 1) => (i : ℕ)) Fin.val_injective).comp
      (fun j x => (x - ∫ ω, Y j ω ∂P) / √(∑ i : Fin (n + 1), Var[Y i; P]))
      fun j => (measurable_id.sub_const _).div_const _
  memLp n j :=
    (((h2 j).sub (memLp_const (∫ ω, Y j ω ∂P))).const_mul
      (√(∑ i : Fin (n + 1), Var[Y i; P]))⁻¹).ae_eq
      (ae_of_all _ fun _ => (div_eq_inv_mul _ _).symm)
  mean n j := by
    change ∫ ω, (Y j ω - ∫ ω, Y j ω ∂P) / _ ∂P = 0
    rw [integral_div, integral_sub ((h2 j).integrable one_le_two) (integrable_const _)]
    simp
  var_sum n := by
    have h1 : ∀ j : Fin (n + 1), ∫ ω, lindSequence P Y n j ω ^ 2 ∂P =
        Var[Y j; P] / ∑ i : Fin (n + 1), Var[Y i; P] := fun j => by
      simp only [lindSequence, div_pow]
      rw [integral_div, Real.sq_sqrt (hs n).le, ← variance_eq_integral (hY j).aemeasurable]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div, div_self (hs n).ne']

/-- Part 3 of the proposition: a sequence with one common law satisfies Lindeberg's
condition. -/
theorem lind_sequence_condition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n)) (hind : iIndepFun Y P)
    (hlaw : ∀ n, P.map (Y n) = P.map (Y 0)) (h2 : MemLp (Y 0) 2 P) (hv : 0 < Var[Y 0; P]) :
    LindArray (k := fun n => n + 1) (fun _ => P) (lindSequence P Y) ∧
      LindCondition (k := fun n => n + 1) (fun _ => P) (lindSequence P Y) := by
  have hid : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n =>
    ⟨(hY n).aemeasurable, (hY 0).aemeasurable, hlaw n⟩
  set v := Var[Y 0; P] with hvdef
  set m := ∫ ω, Y 0 ω ∂P with hm
  have hvar : ∀ n, Var[Y n; P] = v := fun n => (hid n).variance_eq
  have hmean : ∀ n, ∫ ω, Y n ω ∂P = m := fun n => (hid n).integral_eq
  have hsum : ∀ n : ℕ, ∑ i : Fin (n + 1), Var[Y i; P] = (n + 1) * v := fun n => by
    simp [hvar]
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  refine ⟨lindSequence_array hY hind (fun n => (hid n).memLp_iff.2 h2) fun n => by
    rw [hsum]
    exact mul_pos (hn n) hv, fun ε hε => ?_⟩
  -- the terms of Lindeberg's sum are equal
  let W : ℕ → Ω → ℝ := fun n ω => (Y 0 ω - m) / √((n + 1) * v)
  have hW : ∀ n, Measurable (W n) := fun n => ((hY 0).sub_const _).div_const _
  let G : ℕ → Ω → ℝ := fun n =>
    {ω | ε < |W n ω|}.indicator fun ω => (Y 0 ω - m) ^ 2 / v
  have hterm : ∀ (n : ℕ) (j : Fin (n + 1)),
      lindTail P (lindSequence P Y n j) ε = lindTail P (W n) ε := fun n j => by
    have h1 : lindSequence P Y n j = (fun x => (x - m) / √((n + 1) * v)) ∘ Y j := by
      funext ω
      simp only [lindSequence, hmean, hsum, Function.comp_apply]
    have h3 : IdentDistrib (lindSequence P Y n j) (W n) P P := by
      rw [h1]
      exact (hid j).comp (u := fun x => (x - m) / √((n + 1) * v))
        ((measurable_id.sub_const _).div_const _)
    have h4 : Measurable ({x : ℝ | ε < |x|}.indicator fun x => x ^ 2) :=
      (measurable_id.pow_const 2).indicator (lind_tail_set measurable_id ε)
    have h0 : Measurable (lindSequence P Y n j) := ((hY j).sub_const _).div_const _
    rw [lindTail_eq h0, lindTail_eq (hW n)]
    exact (h3.comp h4).integral_eq
  have hL : ∀ n : ℕ, lindSum (k := fun n => n + 1) (fun _ => P) (lindSequence P Y) ε n =
      ∫ ω, G n ω ∂P := fun n => by
    rw [lindSum, Finset.sum_congr rfl fun j _ => hterm n j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, lindTail_eq (hW n), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ((n + 1 : ℕ) : ℝ) * {ω | ε < |W n ω|}.indicator (fun ω => W n ω ^ 2) ω = G n ω
    by_cases h1 : ω ∈ {ω | ε < |W n ω|}
    · simp only [G, Set.indicator_of_mem h1]
      change ((n + 1 : ℕ) : ℝ) * ((Y 0 ω - m) / √((n + 1) * v)) ^ 2 = _
      rw [div_pow, Real.sq_sqrt (mul_pos (hn n) hv).le]
      push_cast
      have := (hn n).ne'
      field_simp
    · simp only [G, Set.indicator_of_notMem h1, mul_zero]
  have hint : Integrable (fun ω => (Y 0 ω - m) ^ 2 / v) P :=
    (h2.sub (memLp_const m)).integrable_sq.div_const v
  have hlim : Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 (∫ _ω : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (Y 0 ω - m) ^ 2 / v)
      (fun n => ?_) hint (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · exact (((((hY 0).sub_const m).pow_const 2).div_const v).indicator
        (lind_tail_set (hW n) ε)).aestronglyMeasurable
    · have h1 : 0 ≤ (Y 0 ω - m) ^ 2 / v := div_nonneg (sq_nonneg _) hv.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun ω _ =>
        div_nonneg (sq_nonneg _) hv.le) ω)]
      exact Set.indicator_le_self' (fun _ _ => h1) ω
    · have h1 : Tendsto (fun n : ℕ => √(((n : ℝ) + 1) * v)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hv)
      have h3 : Tendsto (fun n => |W n ω|) atTop (𝓝 0) := by
        have h4 := (h1.const_div_atTop (Y 0 ω - m)).abs
        rwa [abs_zero] at h4
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h3.eventually_lt_const hε] with n h5
      exact (Set.indicator_of_notMem (s := {ω | ε < |W n ω|}) (not_lt.2 h5.le) _).symm
  rw [integral_zero] at hlim
  exact hlim.congr fun n => (hL n).symm

variable [∀ n, IsProbabilityMeasure (P n)]

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- Part 1 of the proposition: Lyapunov's condition implies Lindeberg's condition. -/
theorem lind_condition_of_lyapunov (h : LindArray P X) (hL : LindLyapunov P X) :
    LindCondition P X := by
  obtain ⟨δ, hδ, hlim⟩ := hL
  intro ε hε
  have hεδ : 0 < ε ^ δ := Real.rpow_pos_of_pos hε δ
  have hterm : ∀ n j, ENNReal.ofReal (lindTail (P n) (X n j) ε) ≤
      ENNReal.ofReal (ε ^ δ)⁻¹ * ∫⁻ ω, ENNReal.ofReal (|X n j ω| ^ (2 + δ)) ∂(P n) := by
    intro n j
    rw [lindTail_eq (h.measurable n j), ofReal_integral_eq_lintegral_ofReal
      (lind_tail_integrable (h.measurable n j) (h.memLp n j) ε)
      (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hεδ.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases lind_tail_cases (X n j) ε ω with ⟨h1, h2⟩ | ⟨_, h2⟩
    · have hpos : 0 < |X n j ω| := hε.trans h1
      rw [h2, Real.rpow_add hpos, Real.rpow_two, sq_abs, inv_mul_eq_div, le_div_iff₀ hεδ]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le h1.le hδ.le) (sq_nonneg _)
    · rw [h2]
      positivity
  have hsum : ∀ n, ENNReal.ofReal (lindSum P X ε n) ≤ ENNReal.ofReal (ε ^ δ)⁻¹ *
      ∑ j, ∫⁻ ω, ENNReal.ofReal (|X n j ω| ^ (2 + δ)) ∂(P n) := fun n => by
    rw [lindSum, ENNReal.ofReal_sum_of_nonneg fun j _ => lindTail_nonneg _ _ _, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm n j
  have h1 : Tendsto (fun n => ENNReal.ofReal (ε ^ δ)⁻¹ *
      ∑ j, ∫⁻ ω, ENNReal.ofReal (|X n j ω| ^ (2 + δ)) ∂(P n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  have h2 : Tendsto (fun n => ENNReal.ofReal (lindSum P X ε n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) hsum
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rw [ENNReal.toReal_zero] at h3
  exact h3.congr fun n => ENNReal.toReal_ofReal (lindSum_nonneg _ _ _ _)

theorem lindMaxVar_le (h : LindArray P X) {ε : ℝ} (n : ℕ) :
    lindMaxVar P X n ≤ ε ^ 2 + lindSum P X ε n := by
  refine Real.iSup_le (fun j => ?_) (add_nonneg (sq_nonneg _) (lindSum_nonneg _ _ _ _))
  refine (lind_second_le (ε := ε) (h.measurable n j) (h.memLp n j)).trans ?_
  have h1 := Finset.single_le_sum (f := fun j => lindTail (P n) (X n j) ε)
    (fun j _ => lindTail_nonneg _ _ _) (Finset.mem_univ j)
  exact add_le_add le_rfl h1

/-- Part 2 of the proposition: Lindeberg's condition implies Feller's condition. -/
theorem lind_feller_of_condition (h : LindArray P X) (hL : LindCondition P X) :
    Tendsto (lindMaxVar P X) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (lindMaxVar_nonneg _ _ _), fun a ha => ?_⟩
  have hs : 0 < √(a / 2) := Real.sqrt_pos.2 (by linarith)
  filter_upwards [(hL _ hs).eventually_lt_const (show 0 < a / 2 by linarith)] with n hn
  have h1 := lindMaxVar_le h (ε := √(a / 2)) n
  rw [Real.sq_sqrt (by linarith)] at h1
  linarith

/-- **Proposition (consequences of the conditions).** Let `(X_{n,k})` be a triangular array.
1. Lyapunov's condition implies Lindeberg's condition. 2. Lindeberg's condition implies Feller's
condition `max_k σ²_{n,k} → 0`. 3. If `Y₁, Y₂, …` have the same law with a finite positive
variance, the array `X_{n,k} = (Y_k - μ_k)/s_n` satisfies Lindeberg's condition. 4. If
`|X_{n,k}| ≤ c_n` for all `k`, and `c_n → 0`, the array satisfies Lindeberg's condition.

In Lean: `lindSequence P Y` is the array of part 3, for independent `Y₁, Y₂, …`, and part 3 also
says that it is a triangular array. In part 4 the bound holds almost surely. -/
@[book "prop:lind-lyapunov-implies"]
theorem lind_lyapunov_implies (h : LindArray P X) :
    (LindLyapunov P X → LindCondition P X) ∧
    (LindCondition P X → Tendsto (lindMaxVar P X) atTop (𝓝 0)) ∧
    (∀ (Ω' : Type*) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
      (Y : ℕ → Ω' → ℝ), (∀ n, Measurable (Y n)) → iIndepFun Y Q →
      (∀ n, Q.map (Y n) = Q.map (Y 0)) → MemLp (Y 0) 2 Q → 0 < Var[Y 0; Q] →
      LindArray (k := fun n => n + 1) (fun _ => Q) (lindSequence Q Y) ∧
        LindCondition (k := fun n => n + 1) (fun _ => Q) (lindSequence Q Y)) ∧
    ∀ c : ℕ → ℝ, (∀ n j, ∀ᵐ ω ∂(P n), |X n j ω| ≤ c n) → Tendsto c atTop (𝓝 0) →
      LindCondition P X := by
  refine ⟨lind_condition_of_lyapunov h, lind_feller_of_condition h,
    fun Ω' _ Q _ Y hY hind hlaw h2 hv => lind_sequence_condition hY hind hlaw h2 hv,
    fun c hc hlim ε hε => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  refine (Finset.sum_eq_zero fun j _ => ?_).symm
  refine setIntegral_measure_zero _ ?_
  have h1 : ∀ᵐ ω ∂(P n), ¬ ε < |X n j ω| := (hc n j).mono fun ω hω =>
    not_lt.2 (hω.trans hn.le)
  rw [ae_iff] at h1
  exact measure_mono_null (fun ω hω => not_not.2 hω) h1

end Arrays

/-! ### The Lindeberg-Feller theorem -/

section Feller

/-- The characteristic function of a centered variable is close to `1 - t² E Y² / 2`. -/
theorem lind_chf_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h2 : MemLp Y 2 P) (h1 : ∫ ω, Y ω ∂P = 0) {ε : ℝ}
    (hε : 0 ≤ ε) (t : ℝ) :
    ‖chf P Y t - ((1 - t ^ 2 * (∫ ω, Y ω ^ 2 ∂P) / 2 : ℝ) : ℂ)‖ ≤
      |t| ^ 3 * ε / 6 * (∫ ω, Y ω ^ 2 ∂P) + t ^ 2 * lindTail P Y ε := by
  set v := ∫ ω, Y ω ^ 2 ∂P with hvdef
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have h := (chf_second_order hY h2.integrable_sq h1 (σ := √v) (Real.sq_sqrt hv).symm).2 t
  have e : chf P Y t - ((1 - t ^ 2 * v / 2 : ℝ) : ℂ) =
      chf P Y t - 1 + ((√v : ℝ) : ℂ) ^ 2 * t ^ 2 / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hv]
    push_cast
    ring
  rw [e]
  refine h.trans ((mul_le_mul_of_nonneg_left (lind_min_le hY h2 hε t) (sq_nonneg t)).trans ?_)
  rw [mul_add, ← hvdef, ← sq_abs t]
  exact le_of_eq (by ring)

/-- The characteristic function of a centered variable is close to `1`. -/
theorem lind_chf_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (h2 : MemLp Y 2 P)
    (h1 : ∫ ω, Y ω ∂P = 0) (t : ℝ) :
    ‖chf P Y t - 1‖ ≤ 2 * t ^ 2 * ∫ ω, Y ω ^ 2 ∂P := by
  have h := lind_chf_gap hY h2 h1 le_rfl t
  set v := ∫ ω, Y ω ^ 2 ∂P with hvdef
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have h3 : lindTail P Y 0 ≤ v :=
    setIntegral_le_integral h2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
  have h4 : ‖((1 - t ^ 2 * v / 2 : ℝ) : ℂ) - 1‖ = t ^ 2 * v / 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  have h5 := norm_sub_le_norm_sub_add_norm_sub (chf P Y t) ((1 - t ^ 2 * v / 2 : ℝ) : ℂ) 1
  have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
  have h7 : 0 ≤ t ^ 2 * v := by positivity
  rw [mul_zero, zero_div, zero_mul, zero_add] at h
  rw [h4] at h5
  linarith

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} {X : ∀ n, Fin (k n) → Ω n → ℝ}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ}

/-- The row sums of an array converge in law to a standard normal variable if and only if the
products of the characteristic functions of the terms tend to `e^{-t²/2}`. -/
theorem lind_law_iff (h : LindArray P X) (hZ : P'.map Z = gaussianReal 0 1) :
    wconvInLaw P (lindRow X) P' Z ↔ ∀ t : ℝ, Tendsto (fun n => ∏ j, chf (P n) (X n j) t) atTop
      (𝓝 ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) := by
  have hp : ∀ n, IsProbabilityMeasure ((P n).map (lindRow X n)) := fun n =>
    inferInstance
  have h1 : ∀ (t : ℝ) n, charFun ((P n).map (lindRow X n)) t = ∏ j, chf (P n) (X n j) t :=
    fun t n => by
      rw [← chf_eq_charFun (lindRow_measurable h n)]
      exact chf_sum.2 (k n) (X n) (h.measurable n) (h.indep n) t
  have h2 : ∀ t : ℝ, charFun (gaussianReal 0 1) t = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
    intro t
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have h3 := chf_weak_iff (fun n => (P n).map (lindRow X n)) (gaussianReal 0 1)
  simp only [h1, h2] at h3
  rw [wconvInLaw, hZ]
  exact h3

/-- Part 1 of the Lindeberg-Feller theorem. -/
theorem lind_lindeberg_clt (h : LindArray P X) (hL : LindCondition P X)
    (hZ : P'.map Z = gaussianReal 0 1) : wconvInLaw P (lindRow X) P' Z := by
  rw [lind_law_iff h hZ]
  intro t
  have hF := lind_feller_of_condition h hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (norm_nonneg _), fun a ha => ?_⟩
  -- the choice of `ε`
  have ht : 0 ≤ |t| ^ 3 := by positivity
  set ε := a / (|t| ^ 3 + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεa : |t| ^ 3 * ε / 6 < a / 2 := by
    have h1 : |t| ^ 3 * ε ≤ a := by
      rw [hεdef, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlim : Tendsto (fun n => t ^ 2 * lindSum P X ε n + t ^ 4 * lindMaxVar P X n / 8) atTop
      (𝓝 0) := by
    have h1 := ((hL ε hε).const_mul (t ^ 2)).add ((hF.const_mul (t ^ 4)).div_const 8)
    simpa using h1
  have hsmall : Tendsto (fun n => t ^ 2 * lindMaxVar P X n) atTop (𝓝 0) := by
    simpa using hF.const_mul (t ^ 2)
  filter_upwards [hlim.eventually_lt_const (half_pos ha),
    hsmall.eventually_lt_const one_pos] with n hn1 hn2
  -- the variances of the row
  let v : Fin (k n) → ℝ := fun j => ∫ ω, X n j ω ^ 2 ∂(P n)
  let x : Fin (k n) → ℝ := fun j => t ^ 2 * v j / 2
  have hv0 : ∀ j, 0 ≤ v j := fun j => integral_nonneg fun _ => sq_nonneg _
  have hvm : ∀ j, v j ≤ lindMaxVar P X n := fun j => lind_le_maxVar P X n j
  have hx0 : ∀ j, 0 ≤ x j := fun j => by
    have := hv0 j
    positivity
  have hxm : ∀ j, x j ≤ t ^ 2 * lindMaxVar P X n / 2 := fun j =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hvm j) (sq_nonneg t)) zero_le_two
  have hx1 : ∀ j, x j ≤ 1 := fun j => (hxm j).trans (by linarith)
  have hsumv : ∑ j, v j = 1 := h.var_sum n
  have hsumx : ∑ j, x j = t ^ 2 / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsumv, mul_one]
  have hb : ∀ j, ‖((1 - x j : ℝ) : ℂ)‖ ≤ 1 := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx0 j, hx1 j]
  have he : ∀ j, ‖((Real.exp (-x j) : ℝ) : ℂ)‖ ≤ 1 := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hx0 j))
  have hc : ∀ j, ‖chf (P n) (X n j) t‖ ≤ 1 := fun j => (chf_basic (h.measurable n j)).1.2 t
  have h1 : ‖∏ j, chf (P n) (X n j) t - ∏ j, ((1 - x j : ℝ) : ℂ)‖ ≤
      |t| ^ 3 * ε / 6 + t ^ 2 * lindSum P X ε n := by
    refine (chf_prod_gap Finset.univ (fun j _ => hc j) fun j _ => hb j).trans ?_
    calc ∑ j, ‖chf (P n) (X n j) t - ((1 - x j : ℝ) : ℂ)‖
        ≤ ∑ j, (|t| ^ 3 * ε / 6 * v j + t ^ 2 * lindTail (P n) (X n j) ε) :=
          Finset.sum_le_sum fun j _ => lind_chf_gap (h.measurable n j) (h.memLp n j)
            (h.mean n j) hε.le t
      _ = |t| ^ 3 * ε / 6 + t ^ 2 * lindSum P X ε n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumv, mul_one, ← Finset.mul_sum]
          rfl
  have hgap : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |1 - y - Real.exp (-y)| ≤ y ^ 2 / 2 := fun y hy hy1 => by
    have h3 := Real.add_one_le_exp (-y)
    have h4 : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
      have h5 : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy
      have h6 : 0 < 1 - y + y ^ 2 / 2 := by nlinarith
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) h6]
      refine (inv_le_of_inv_le₀ (by positivity) ?_).trans h5
      rw [inv_le_comm₀ (by positivity) h6, inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [sq_nonneg (y ^ 2)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg y]
  have h2 : ‖∏ j, ((1 - x j : ℝ) : ℂ) - ∏ j, ((Real.exp (-x j) : ℝ) : ℂ)‖ ≤
      t ^ 4 * lindMaxVar P X n / 8 := by
    refine (chf_prod_gap Finset.univ (fun j _ => hb j) fun j _ => he j).trans ?_
    calc ∑ j, ‖((1 - x j : ℝ) : ℂ) - ((Real.exp (-x j) : ℝ) : ℂ)‖
        ≤ ∑ j, t ^ 2 * lindMaxVar P X n / 4 * x j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          refine (hgap _ (hx0 j) (hx1 j)).trans ?_
          nlinarith [mul_le_mul_of_nonneg_right (hxm j) (hx0 j)]
      _ = t ^ 4 * lindMaxVar P X n / 8 := by
          rw [← Finset.mul_sum, hsumx]
          ring
  have h3 : ∏ j, ((Real.exp (-x j) : ℝ) : ℂ) = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, hsumx, neg_div]
  have h4 := norm_sub_le_norm_sub_add_norm_sub (∏ j, chf (P n) (X n j) t)
    (∏ j, ((1 - x j : ℝ) : ℂ)) (∏ j, ((Real.exp (-x j) : ℝ) : ℂ))
  rw [h3] at h2 h4
  linarith

/-- Part 2 of the Lindeberg-Feller theorem. -/
theorem lind_feller_converse (h : LindArray P X) (hF : Tendsto (lindMaxVar P X) atTop (𝓝 0))
    (hZ : P'.map Z = gaussianReal 0 1) (hS : wconvInLaw P (lindRow X) P' Z) :
    LindCondition P X := by
  rw [lind_law_iff h hZ] at hS
  -- the sums of the real parts converge
  have hre : ∀ t : ℝ, Tendsto (fun n => ∑ j, (1 - (chf (P n) (X n j) t).re)) atTop
      (𝓝 (t ^ 2 / 2)) := by
    intro t
    let z : ∀ n, Fin (k n) → ℂ := fun n j => chf (P n) (X n j) t - 1
    have hz : ∀ n j, ‖z n j‖ ≤ 2 * t ^ 2 * ∫ ω, X n j ω ^ 2 ∂(P n) := fun n j =>
      lind_chf_sub_one (h.measurable n j) (h.memLp n j) (h.mean n j) t
    have hc : ∀ n j, ‖chf (P n) (X n j) t‖ ≤ 1 := fun n j =>
      (chf_basic (h.measurable n j)).1.2 t
    have hzr : ∀ n j, (z n j).re ≤ 0 := fun n j => by
      have := (Complex.re_le_norm _).trans (hc n j)
      simp only [z, Complex.sub_re, Complex.one_re]
      linarith
    have hsum : ∀ n, ∑ j, ‖z n j‖ ≤ 2 * t ^ 2 := fun n =>
      (Finset.sum_le_sum fun j _ => hz n j).trans (by
        rw [← Finset.mul_sum, h.var_sum n, mul_one])
    have hsmall : Tendsto (fun n => 2 * t ^ 2 * lindMaxVar P X n) atTop (𝓝 0) := by
      simpa using hF.const_mul (2 * t ^ 2)
    have hbound : ∀ᶠ n in atTop, ‖∏ j, chf (P n) (X n j) t - Complex.exp (∑ j, z n j)‖ ≤
        2 * t ^ 2 * lindMaxVar P X n * (2 * t ^ 2) := by
      filter_upwards [hsmall.eventually_lt_const one_pos] with n hn
      have hzm : ∀ j, ‖z n j‖ ≤ 2 * t ^ 2 * lindMaxVar P X n := fun j =>
        (hz n j).trans (mul_le_mul_of_nonneg_left (lind_le_maxVar P X n j) (by positivity))
      rw [Complex.exp_sum]
      refine (chf_prod_gap Finset.univ (fun j _ => hc n j) fun j _ => ?_).trans ?_
      · rw [Complex.norm_exp]
        exact Real.exp_le_one_iff.2 (hzr n j)
      · calc ∑ j, ‖chf (P n) (X n j) t - Complex.exp (z n j)‖
            ≤ ∑ j, 2 * t ^ 2 * lindMaxVar P X n * ‖z n j‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 := Complex.norm_exp_sub_one_sub_id_le ((hzm j).trans hn.le)
              have h2 : chf (P n) (X n j) t - Complex.exp (z n j) =
                  -(Complex.exp (z n j) - 1 - z n j) := by
                simp only [z]
                ring
              rw [h2, norm_neg]
              refine h1.trans ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hzm j) (norm_nonneg _)
          _ ≤ 2 * t ^ 2 * lindMaxVar P X n * (2 * t ^ 2) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hsum n)
                (mul_nonneg (by positivity) (lindMaxVar_nonneg _ _ _))
    have h1 : Tendsto (fun n => ∏ j, chf (P n) (X n j) t - Complex.exp (∑ j, z n j)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' hbound ?_
      simpa using hsmall.mul_const (2 * t ^ 2)
    have h2 : Tendsto (fun n => Complex.exp (∑ j, z n j)) atTop
        (𝓝 ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) := by
      have h3 := (hS t).sub h1
      rw [sub_zero] at h3
      exact h3.congr fun n => sub_sub_cancel _ _
    have h3 : Tendsto (fun n => Real.exp (∑ j, z n j).re) atTop (𝓝 (Real.exp (-t ^ 2 / 2))) := by
      have h4 := h2.norm
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h4
      exact h4.congr fun n => Complex.norm_exp _
    have h4 := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp h3).neg
    rw [Real.log_exp, neg_div, neg_neg] at h4
    refine h4.congr fun n => ?_
    simp only [Function.comp_apply, Real.log_exp, Complex.re_sum, z, Complex.sub_re,
      Complex.one_re, ← Finset.sum_neg_distrib, neg_sub]
  intro ε hε
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (lindSum_nonneg _ _ _ _), fun a ha => ?_⟩
  -- the choice of `t`
  set t := √(8 / (a * ε ^ 2)) with htdef
  have hq : 0 < 8 / (a * ε ^ 2) := by positivity
  have ht2 : t ^ 2 = 8 / (a * ε ^ 2) := Real.sq_sqrt hq.le
  have ht : 0 < t ^ 2 := by rw [ht2]; exact hq
  -- the bound for one term
  have hone : ∀ n j, 1 - (chf (P n) (X n j) t).re ≤
      t ^ 2 / 2 * (∫ ω, X n j ω ^ 2 ∂(P n) - lindTail (P n) (X n j) ε) +
        2 / ε ^ 2 * ∫ ω, X n j ω ^ 2 ∂(P n) := by
    intro n j
    have hm := h.measurable n j
    have hsq := (h.memLp n j).integrable_sq
    have htl := lind_tail_integrable hm (h.memLp n j) ε
    have hcos : Integrable (fun ω => Real.cos (t * X n j ω)) (P n) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun ω => Real.abs_cos_le_one _)
    have h1 : (chf (P n) (X n j) t).re = ∫ ω, Real.cos (t * X n j ω) ∂(P n) := by
      rw [chf_eq_cos_add_sin hm]
      simp
    have h2 : 1 - (chf (P n) (X n j) t).re = ∫ ω, (1 - Real.cos (t * X n j ω)) ∂(P n) := by
      rw [integral_sub (integrable_const _) hcos, h1]
      simp
    have hd : ∫ ω, X n j ω ^ 2 ∂(P n) - lindTail (P n) (X n j) ε = ∫ ω, (X n j ω ^ 2 -
        {ω | ε < |X n j ω|}.indicator (fun ω => X n j ω ^ 2) ω) ∂(P n) := by
      rw [lindTail_eq hm, integral_sub hsq htl]
    have hi1 : Integrable (fun ω => t ^ 2 / 2 * (X n j ω ^ 2 -
        {ω | ε < |X n j ω|}.indicator (fun ω => X n j ω ^ 2) ω)) (P n) :=
      (hsq.sub htl).const_mul _
    have hi2 : Integrable (fun ω => 2 / ε ^ 2 * X n j ω ^ 2) (P n) := hsq.const_mul _
    rw [h2, hd, ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_mono ((integrable_const _).sub hcos) (hi1.add hi2) fun ω => ?_
    change 1 - Real.cos (t * X n j ω) ≤ t ^ 2 / 2 * (X n j ω ^ 2 - _) + 2 / ε ^ 2 * X n j ω ^ 2
    rcases lind_tail_cases (X n j) ε ω with ⟨h3, h4⟩ | ⟨_, h4⟩
    · rw [h4, sub_self, mul_zero, zero_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h5 : ε ^ 2 ≤ X n j ω ^ 2 := by
        rw [← sq_abs (X n j ω)]
        exact pow_le_pow_left₀ hε.le h3.le 2
      have h6 := Real.neg_one_le_cos (t * X n j ω)
      nlinarith [sq_nonneg ε]
    · rw [h4, sub_zero]
      have h5 := Real.one_sub_sq_div_two_le_cos (x := t * X n j ω)
      have h6 : 0 ≤ 2 / ε ^ 2 * X n j ω ^ 2 := by positivity
      rw [mul_pow] at h5
      linarith
  have hsum : ∀ n, ∑ j, (1 - (chf (P n) (X n j) t).re) ≤
      t ^ 2 / 2 * (1 - lindSum P X ε n) + 2 / ε ^ 2 := fun n => by
    refine (Finset.sum_le_sum fun j _ => hone n j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      h.var_sum n, mul_one]
    rfl
  have h1 : t ^ 2 / 2 - t ^ 2 * a / 4 < t ^ 2 / 2 := by
    have := mul_pos ht ha
    linarith
  filter_upwards [(hre t).eventually_const_lt h1] with n hn
  have h2 := hsum n
  have h3 : 2 / ε ^ 2 = t ^ 2 * a / 4 := by
    rw [ht2]
    field_simp
    norm_num
  rw [h3] at h2
  have h4 : t ^ 2 * lindSum P X ε n < t ^ 2 * a := by nlinarith
  exact lt_of_mul_lt_mul_left h4 ht.le

/-- **Theorem (the Lindeberg-Feller theorem).** Let `(X_{n,k})` be a triangular array with the row
sums `S_n`, and let `Z` be standard normal. 1. If the array satisfies Lindeberg's condition, then
`S_n ⇒ Z`. 2. If `max_k σ²_{n,k} → 0` and `S_n ⇒ Z`, then the array satisfies Lindeberg's
condition. -/
@[book "thm:lind-lindeberg-feller"]
theorem lind_lindeberg_feller (h : LindArray P X) (hZ : P'.map Z = gaussianReal 0 1) :
    (LindCondition P X → wconvInLaw P (lindRow X) P' Z) ∧
    (Tendsto (lindMaxVar P X) atTop (𝓝 0) → wconvInLaw P (lindRow X) P' Z →
      LindCondition P X) :=
  ⟨fun hL => lind_lindeberg_clt h hL hZ, fun hF hS => lind_feller_converse h hF hZ hS⟩

end Feller

end Math3.P3
