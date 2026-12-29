/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Poisson.Basic
import Math3.P1.Ch11CentralLimitTheorem
import Math3.P3.Ch05Prokhorov
import Math3.P3.Ch06CharacteristicFunctions

/-!
# P3 Chapter 6: Lévy's continuity theorem and its uses

This module states and proves results of Chapter 6 of the volume P3.

* Lévy's continuity theorem, for laws on the line.
* The continuity theorem for moment generating functions.
* The central limit theorem, and the Poisson limit of binomial laws.
* The characteristic function of a random vector, uniqueness and independence.
* The Cramér-Wold device.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace

section Levy

/-- Weak convergence of laws on a Euclidean space is the convergence of the characteristic
functions at each point. -/
theorem chf_weak_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μs : ℕ → Measure E)
    [∀ n, IsProbabilityMeasure (μs n)] (μ : Measure E) [IsProbabilityMeasure μ] :
    wconvWeak μs μ ↔ ∀ t, Tendsto (fun n => charFun (μs n) t) atTop (𝓝 (charFun μ t)) := by
  rw [wconvWeak_iff_tendsto, ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  rfl

/-- **Theorem (Lévy's continuity theorem).** Let `μ_n` be laws on `ℝ` with the characteristic
functions `φ_n`. 1. If `μ_n ⇒ μ`, then `φ_n(t) → φ_μ(t)` for every real `t`. 2. If `φ_n(t)`
converges to a limit `g(t)` for every real `t`, and `g` is continuous at `0`, then `g` is the
characteristic function of a law `μ`, and `μ_n ⇒ μ`. -/
@[book "thm:chf-levy-continuity"]
theorem chf_levy_continuity (μs : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μs n)] :
    (∀ μ : Measure ℝ, IsProbabilityMeasure μ → wconvWeak μs μ →
      ∀ t, Tendsto (fun n => chfLaw (μs n) t) atTop (𝓝 (chfLaw μ t))) ∧
    ∀ g : ℝ → ℂ, (∀ t, Tendsto (fun n => chfLaw (μs n) t) atTop (𝓝 (g t))) → ContinuousAt g 0 →
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ chfLaw μ = g ∧ wconvWeak μs μ := by
  simp only [chfLaw_eq_charFun]
  refine ⟨fun μ _ h => (chf_weak_iff μs μ).1 h, fun g h hg => ?_⟩
  have hT : IsTightMeasureSet (range μs) := isTightMeasureSet_of_tendsto_charFun hg h
  have hM : ∀ μ ∈ range μs, IsProbabilityMeasure μ := by
    rintro - ⟨n, rfl⟩
    infer_instance
  obtain ⟨φ, hφ, μ, hμ, hw⟩ :=
    wconvRelCompact_of_tight hM ((wconvTight_iff hM).2 hT) μs fun n => mem_range_self n
  have hφp : ∀ n, IsProbabilityMeasure ((μs ∘ φ) n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure (μs (φ n)))
  have h1 : charFun μ = g := by
    funext t
    exact tendsto_nhds_unique ((chf_weak_iff (μs ∘ φ) μ).1 hw t) ((h t).comp hφ.tendsto_atTop)
  exact ⟨μ, hμ, h1, (chf_weak_iff μs μ).2 fun t => by rw [h1]; exact h t⟩

end Levy

section Limits

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Proposition (the continuity theorem for mgfs).** Let `t₀ > 0`, and let `Z, Z_1, Z_2, …` have
mgfs that are finite on `(-t₀, t₀)`, with `M_{Z_n}(t) → M_Z(t)` for each `t` in `(-t₀, t₀)`. Then
`Z_n ⇒ Z`. -/
@[book "prop:chf-mgf-continuity"]
theorem chf_mgf_continuity {Zs : ∀ n, Ω n → ℝ} (hZs : ∀ n, Measurable (Zs n)) {Z : Ω' → ℝ}
    (hZ : Measurable Z) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hf : ∀ n, ∀ t : ℝ, |t| < t₀ → P1.GfMgfFinite (P n) (Zs n) t)
    (hf' : ∀ t : ℝ, |t| < t₀ → P1.GfMgfFinite P' Z t)
    (hlim : ∀ t : ℝ, |t| < t₀ →
      Tendsto (fun n => P1.gfMgf (P n) (Zs n) t) atTop (𝓝 (P1.gfMgf P' Z t))) :
    wconvInLaw P Zs P' Z := by
  have hm : ∀ (t : ℝ) (ν : Measure ℝ), AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) ν :=
    fun t ν => Measurable.aestronglyMeasurable (by fun_prop)
  refine wconvWeak_iff_tendsto.2 (P1.clt_tendsto_of_tendsto_mgf ht₀ (fun n t ht => ?_)
    (fun t ht => ?_) fun t ht => ?_)
  · exact (integrable_map_measure (hm t _) (hZs n).aemeasurable).2 (hf n t (abs_lt.2 ht))
  · exact (integrable_map_measure (hm t _) hZ.aemeasurable).2 (hf' t (abs_lt.2 ht))
  · have h1 : ∀ n, mgf id ((P n).map (Zs n)) t = P1.gfMgf (P n) (Zs n) t := fun n =>
      congrFun (mgf_id_map (hZs n).aemeasurable) t
    have h2 : mgf id (P'.map Z) t = P1.gfMgf P' Z t := congrFun (mgf_id_map hZ.aemeasurable) t
    have h3 := hlim t (abs_lt.2 ht)
    simp only [← h1, ← h2] at h3
    exact h3

/-- **Theorem (the central limit theorem).** Let `X_1, X_2, …` be independent with the same law,
with the mean `m` and the variance `σ²`, where `0 < σ² < ∞`. Let `S_n = X_1 + ⋯ + X_n`. Then
`(S_n - nm) / (σ √n) ⇒ Z` with `Z` standard normal, and the distribution functions converge
uniformly on `ℝ`.

In Lean: the variables are indexed from `0`, a finite variance is `MemLp (X 0) 2 Q`, and the
standard normal distribution function is `cdf (gaussianReal 0 1)`. -/
@[book "thm:chf-clt"]
theorem chf_central_limit {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X Q)
    (hlaw : ∀ n, Q.map (X n) = Q.map (X 0)) {m σ : ℝ} (hσ : 0 < σ) (h2 : MemLp (X 0) 2 Q)
    (hm : ∫ ω, X 0 ω ∂Q = m) (hvar : Var[X 0; Q] = σ ^ 2) {Z : Ω' → ℝ} (hZ : Measurable Z)
    (hZ' : P'.map Z = gaussianReal 0 1) :
    wconvInLaw (fun _ => Q)
        (fun n ω => (∑ k ∈ Finset.range n, X k ω - n * m) / (σ * √n)) P' Z ∧
      TendstoUniformly
        (fun n x => Q.real {ω | (∑ k ∈ Finset.range n, X k ω - n * m) / (σ * √n) ≤ x})
        (cdf (gaussianReal 0 1)) atTop := by
  have hid : ∀ i, IdentDistrib (X i) (X 0) Q Q := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, hlaw i⟩
  obtain ⟨h3, h4⟩ := P1.clt_central_limit (P' := P') h2 hindep hid hm hσ hvar
    ⟨hZ.aemeasurable, hZ'⟩
  have e : P1.clPhi = cdf (gaussianReal 0 1) := funext P1.clPhi_eq_cdf
  rw [e] at h4
  exact ⟨fun f => (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3.tendsto) f, h4⟩

/-- The characteristic function of a binomial variable. -/
theorem chf_binomial {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {N : Ω → ℕ} (hN : Measurable N) {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h : P1.DlBinomial Q N n p) (t : ℝ) :
    chf Q (fun ω => (N ω : ℝ)) t = (1 - p + p * Complex.exp (Complex.I * t)) ^ n := by
  have hL : HasLaw N (ProbabilityTheory.binomial n (⟨p, hp⟩ : unitInterval)) Q :=
    (P1.dlBinomial_iff_hasLaw hN n ⟨p, hp⟩).1 h
  have hc : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have h1 : Q.map (fun ω => (N ω : ℝ)) =
      (ProbabilityTheory.binomial n (⟨p, hp⟩ : unitInterval)).map (Nat.cast : ℕ → ℝ) := by
    rw [← hL.map_eq, Measure.map_map hc hN]
    rfl
  have hN' : Measurable fun ω => (N ω : ℝ) := hc.comp hN
  rw [chf_eq_law hN', h1, chfLaw, integral_map_cast_binomial, add_comm, add_pow]
  refine Finset.sum_congr (by ext k; simp) fun k _ => ?_
  rw [Complex.real_smul, mul_pow, ← Complex.exp_nat_mul,
    show (k : ℂ) * (Complex.I * t) = Complex.I * t * ((k : ℝ) : ℂ) by push_cast; ring]
  push_cast
  ring

/-- The characteristic function of a Poisson variable. -/
theorem chf_poisson {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {N : Ω → ℕ} (hN : Measurable N) {r : ℝ} (hr : 0 ≤ r) (h : P1.DlPoisson Q N r) (t : ℝ) :
    chf Q (fun ω => (N ω : ℝ)) t = Complex.exp (r * (Complex.exp (Complex.I * t) - 1)) := by
  lift r to ℝ≥0 using hr
  have hL : HasLaw N (poissonMeasure r) Q := (P1.dlPoisson_iff_hasLaw hN r).1 h
  have hc : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have h1 : Q.map (fun ω => (N ω : ℝ)) = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) := by
    rw [← hL.map_eq, Measure.map_map hc hN]
    rfl
  have hN' : Measurable fun ω => (N ω : ℝ) := hc.comp hN
  rw [chf_eq_charFun hN', h1, charFun_map_cast_poissonMeasure, mul_comm Complex.I]

/-- **Proposition (the Poisson limit).** Let `X_n` be binomial(`n`, `p_n`) with `n p_n → λ > 0`.
Then `X_n ⇒ X`, where `X` is Poisson with the mean `λ`.

In Lean: the parameter `λ` is `r`, and the limit `X` is `Z`. -/
@[book "prop:chf-poisson-limit"]
theorem chf_poisson_limit {X : ∀ n, Ω n → ℕ} (hX : ∀ n, Measurable (X n)) {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Icc (0 : ℝ) 1) (hXp : ∀ n, P1.DlBinomial (P n) (X n) n (p n)) {r : ℝ}
    (hr : 0 < r) (hlim : Tendsto (fun n : ℕ => n * p n) atTop (𝓝 r)) {Z : Ω' → ℕ}
    (hZ : Measurable Z) (hZr : P1.DlPoisson P' Z r) :
    wconvInLaw P (fun n ω => (X n ω : ℝ)) P' fun ω => (Z ω : ℝ) := by
  have hc : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  refine (chf_weak_iff _ _).2 fun t => ?_
  have h1 : ∀ n, charFun ((P n).map fun ω => (X n ω : ℝ)) t =
      (1 + p n * (Complex.exp (Complex.I * t) - 1)) ^ n := fun n => by
    have hXn : Measurable fun ω => (X n ω : ℝ) := hc.comp (hX n)
    rw [← chf_eq_charFun hXn, chf_binomial (hX n) (hp n) (hXp n)]
    congr 1
    ring
  have h2 : charFun (P'.map fun ω => (Z ω : ℝ)) t =
      Complex.exp (r * (Complex.exp (Complex.I * t) - 1)) := by
    have hZ' : Measurable fun ω => (Z ω : ℝ) := hc.comp hZ
    rw [← chf_eq_charFun hZ', chf_poisson hZ hr.le hZr]
  simp only [h1, h2]
  refine Complex.tendsto_one_add_pow_exp_of_tendsto ?_
  have h3 : Tendsto (fun n : ℕ => ((n * p n : ℝ) : ℂ)) atTop (𝓝 (r : ℂ)) :=
    (Complex.continuous_ofReal.tendsto r).comp hlim
  refine (h3.mul_const (Complex.exp (Complex.I * t) - 1)).congr fun n => ?_
  push_cast
  ring

end Limits

section Vectors

variable {d : ℕ}

/-- **Definition (characteristic function of a random vector).** Let `X = (X_1, …, X_d)` be a
random vector. Its characteristic function is the function `φ_X(t) = E[e^{i⟨t, X⟩}]` on `ℝ^d`,
where `⟨t, X⟩ = t_1 X_1 + ⋯ + t_d X_d`. -/
@[book "def:chf-vector"]
noncomputable def chfVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((∑ i, t i * X ω i : ℝ) : ℂ)) ∂P

/-- The characteristic function of a vector is Mathlib's characteristic function of its law. -/
theorem chfVec_eq_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (t : EuclideanSpace ℝ (Fin d)) :
    chfVec P X t = charFun (P.map X) t := by
  rw [charFun_apply, integral_map hX.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun ω => congrArg Complex.exp ?_)
  have h : ⟪X ω, t⟫ = ∑ i, t i * X ω i := by simp [PiLp.inner_apply]
  rw [h, mul_comm]

/-- The characteristic function of the linear form `⟨t, X⟩` at `s` is `φ_X(st)`. -/
theorem chf_linear_form {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    chf P (fun ω => ∑ i, t i * X ω i) s = chfVec P X (s • t) := by
  refine integral_congr_ae (ae_of_all _ fun ω => congrArg Complex.exp ?_)
  have h : ∑ i, (s • t) i * X ω i = s * ∑ i, t i * X ω i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [h]
  push_cast
  ring

/-- **Proposition (uniqueness for vectors).** 1. If two random vectors in `ℝ^d` have the same
characteristic function, they have the same law. 2. The coordinates `X_1, …, X_d` are independent
if and only if `φ_X(t) = φ_{X_1}(t_1) ⋯ φ_{X_d}(t_d)` for all `t` in `ℝ^d`. -/
@[book "prop:chf-vector-uniqueness"]
theorem chf_vector_uniqueness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    (∀ (Ω' : Type*) [MeasurableSpace Ω'] (P' : Measure Ω') (Y : Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' → Measurable Y → chfVec P X = chfVec P' Y → P.map X = P'.map Y) ∧
    (iIndepFun (fun i ω => X ω i) P ↔
      ∀ t : EuclideanSpace ℝ (Fin d), chfVec P X t = ∏ i, chf P (fun ω => X ω i) (t i)) := by
  constructor
  · intro Ω' _ P' Y _ hY h
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [← chfVec_eq_charFun hX, ← chfVec_eq_charFun hY, h]
  · have hXi : ∀ i, Measurable fun ω => X ω i := fun i => by fun_prop
    rw [iIndepFun_iff_charFun_pi fun i => (hXi i).aemeasurable]
    refine forall_congr' fun t => ?_
    rw [chfVec_eq_charFun hX, Finset.prod_congr rfl fun i _ =>
      congrFun (chf_eq_charFun (P := P) (hXi i)) (t i)]

/-- **Theorem (the Cramér-Wold device).** Let `X, X_1, X_2, …` be random vectors in `ℝ^d`. The
following are equivalent: 1. `X_n ⇒ X`; 2. `⟨t, X_n⟩ ⇒ ⟨t, X⟩` for each `t` in `ℝ^d`;
3. `φ_{X_n}(t) → φ_X(t)` for each `t` in `ℝ^d`.

In Lean: `X_n` lives on its own probability space `(Ω_n, P_n)`, and the limit is `Z` on
`(Ω', P')`. -/
@[book "thm:chf-cramer-wold"]
theorem chf_cramer_wold {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ n, Ω n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, Measurable (X n)) {Z : Ω' → EuclideanSpace ℝ (Fin d)} (hZ : Measurable Z) :
    [wconvInLaw P X P' Z,
      ∀ t : EuclideanSpace ℝ (Fin d), wconvInLaw P (fun n ω => ∑ i, t i * X n ω i) P'
        fun ω => ∑ i, t i * Z ω i,
      ∀ t : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n => chfVec (P n) (X n) t) atTop (𝓝 (chfVec P' Z t))].TFAE := by
  have hXt : ∀ (t : EuclideanSpace ℝ (Fin d)) (n : ℕ),
      Measurable fun ω => ∑ i, t i * X n ω i := fun t n => by
    have := hX n
    fun_prop
  have hZt : ∀ t : EuclideanSpace ℝ (Fin d), Measurable fun ω => ∑ i, t i * Z ω i := fun t => by
    fun_prop
  have key : ∀ t : EuclideanSpace ℝ (Fin d),
      (wconvInLaw P (fun n ω => ∑ i, t i * X n ω i) P' fun ω => ∑ i, t i * Z ω i) ↔
        ∀ s : ℝ, Tendsto (fun n => chfVec (P n) (X n) (s • t)) atTop
          (𝓝 (chfVec P' Z (s • t))) := fun t => by
    refine (chf_weak_iff _ _).trans (forall_congr' fun s => ?_)
    have h1 : ∀ n, charFun ((P n).map fun ω => ∑ i, t i * X n ω i) s =
        chfVec (P n) (X n) (s • t) := fun n => by
      rw [← chf_eq_charFun (hXt t n), chf_linear_form]
    have h2 : charFun (P'.map fun ω => ∑ i, t i * Z ω i) s = chfVec P' Z (s • t) := by
      rw [← chf_eq_charFun (hZt t), chf_linear_form]
    simp only [h1, h2]
  tfae_have 1 ↔ 3 := by
    refine (chf_weak_iff _ _).trans (forall_congr' fun t => ?_)
    have h1 : ∀ n, charFun ((P n).map (X n)) t = chfVec (P n) (X n) t := fun n =>
      (chfVec_eq_charFun (hX n) t).symm
    simp only [h1, ← chfVec_eq_charFun hZ]
  tfae_have 3 → 2 := fun h t => (key t).2 fun s => h (s • t)
  tfae_have 2 → 3 := fun h t => by
    have h1 := (key t).1 (h t) 1
    simpa only [one_smul] using h1
  tfae_finish

end Vectors

end Math3.P3
