/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Process.Indistinguishable
import Mathlib.Topology.Order.Cadlag
import Math3.Core

/-!
# P4 Chapter 10: The construction of Brownian motion

This module states the results of Chapter 10 of the handbook volume P4 that Lean and Mathlib
can state and prove now:

* The covariance of the random walk of the program `WalkPath`.
* Modifications and indistinguishable processes, and right-continuous modifications.
* The covariances of the midpoint step of the program `LevyPath`.
* The sine series of the covariance `min(s, t)`.
* The reduction of the frequencies of the program `WienerPath`.
* Brownian motion in `ℝ^d`.

Not stated here: the theorem of Kolmogorov and Chentsov, the existence of a continuous Brownian
motion, the Hölder orders below `1/2`, the failure of the orders `1/2` and above, the theorem on
the series of Wiener, the completeness of the sines, the invariance under rotations, the Borel
sets of the path space, the theorem of Kolmogorov and Chentsov on the cube and its examples of
continuous Gaussian processes.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal NNReal

section Walk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The program `WalkPath`: the value at `k / n` is `∑_{i < k} z_i / √n`, where `z_i` are the
normal numbers of the generator. -/
noncomputable def walkPathBook (z : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ range k, z i / √n

/-- **Algorithm (a Brownian path on a grid).** The value at `k/n` is the sum of `k` independent
steps with the law `N(0, 1/n)`. The result has exactly the joint law of
`(B_0, B_{1/n}, …, B_1)`.

In Lean: the steps are `z_i / √n` with `z_i` uncorrelated of variance `1`. The covariance of
the values at `j/n` and `k/n` is `min(j, k)/n`, and this is the covariance of a pre-Brownian
motion `B` at the times `j/n` and `k/n`. This is partial: only the covariances are proved, and
the equality of the joint laws is not stated. -/
@[book "alg:bmc-random-walk"]
theorem bmc_random_walk_book [IsProbabilityMeasure P] {z : ℕ → Ω → ℝ}
    (hz : ∀ i, MemLp (z i) 2 P) (hc : ∀ i l, cov[z i, z l; P] = if i = l then 1 else 0)
    (n j k : ℕ) :
    cov[fun ω ↦ walkPathBook (fun i ↦ z i ω) n j, fun ω ↦ walkPathBook (fun i ↦ z i ω) n k; P] =
      ((min j k : ℕ) : ℝ) / n ∧
    ∀ {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {B : ℝ≥0 → Ω' → ℝ},
      IsPreBrownianReal B Q → cov[B (j / n), B (k / n); Q] = ((min j k : ℕ) : ℝ) / n := by
  refine ⟨?_, fun hB ↦ ?_⟩
  · have hm : ∀ i, MemLp (fun ω ↦ (√n)⁻¹ * z i ω) 2 P := fun i ↦ (hz i).const_mul _
    simp only [walkPathBook, div_eq_inv_mul]
    rw [covariance_fun_sum_fun_sum' (fun i _ ↦ hm i) (fun i _ ↦ hm i)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hc, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    have hcard : ((range j).filter fun x ↦ x < k).card = min j k := by
      rw [← Finset.card_range (min j k)]
      congr 1
      ext x
      simp [lt_min_iff]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul,
      mul_one, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  · rw [hB.covariance_eval, NNReal.coe_min, NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_natCast, NNReal.coe_natCast, min_div_div_right (Nat.cast_nonneg _),
      Nat.cast_min]

end Walk

section Modification

variable {ι Ω E : Type*} [MeasurableSpace Ω]

/-- **Definition (modification).** Let `X = (X_t)_{t ∈ T}` and `Y = (Y_t)_{t ∈ T}` be processes
on one probability space with values in the same space. If `P(X_t = Y_t) = 1` for each `t ∈ T`,
then `Y` is a modification of a process `X`, also called a version of it.

In Lean: `P(X_t = Y_t) = 1` is written `X_t = Y_t` almost surely. -/
@[book "def:bmc-modification"]
def IsModificationBook (P : Measure Ω) (X Y : ι → Ω → E) : Prop :=
  ∀ t, X t =ᵐ[P] Y t

/-- **Definition (indistinguishable processes).** The processes `X` and `Y` are
indistinguishable if there is an event `Ω_0` with `P(Ω_0) = 1` such that `X_t(ω) = Y_t(ω)` for
all `ω ∈ Ω_0` and all `t ∈ T`.

In Lean: `isIndistinguishableBook_iff` shows that for a probability measure this is
`Indistinguishable P X Y` of Mathlib. -/
@[book "def:bmc-indistinguishable"]
def IsIndistinguishableBook (P : Measure Ω) (X Y : ι → Ω → E) : Prop :=
  ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧ ∀ ω ∈ Ω₀, ∀ t, X t ω = Y t ω

theorem isIndistinguishableBook_iff {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ι → Ω → E} :
    IsIndistinguishableBook P X Y ↔ Indistinguishable P X Y := by
  constructor
  · rintro ⟨Ω₀, hm, h1, h⟩
    have h0 : P Ω₀ᶜ = 0 := (prob_compl_eq_zero_iff hm).2 h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    exact h ω (by simpa using hω)
  · intro h
    have h0 : P {ω | ¬ ∀ t, X t ω = Y t ω} = 0 := ae_iff.1 h
    refine ⟨(toMeasurable P {ω | ¬ ∀ t, X t ω = Y t ω})ᶜ,
      (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω ↦ ?_⟩
    · rw [prob_compl_eq_one_iff (measurableSet_toMeasurable _ _), measure_toMeasurable, h0]
    · by_contra hc
      exact hω (subset_toMeasurable _ _ hc)

/-- **Proposition (regular modifications are indistinguishable).** Let `X` and `Y` be real
processes on `[0, ∞)`, and let `Y` be a modification of `X`. If almost every path of `X` and
almost every path of `Y` is right-continuous, then `X` and `Y` are indistinguishable.

In Lean: the index set is `ℝ≥0`. The paths agree on a countable dense set, and right limits
give the other times. -/
@[book "prop:bmc-indistinguishable"]
theorem bmc_indistinguishable_book {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hXY : IsModificationBook P X Y)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hY : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω) : IsIndistinguishableBook P X Y := by
  rw [isIndistinguishableBook_iff]
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  have hq : ∀ᵐ ω ∂P, ∀ q : D, X q ω = Y q ω := ae_all_iff.2 fun q ↦ hXY q
  filter_upwards [hq, hX, hY] with ω hq hx hy t
  have hcl : t ∈ closure (Set.Ioi t ∩ D) :=
    closure_minimal (hD.open_subset_closure_inter isOpen_Ioi) isClosed_closure
      (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (fun s ↦ X s ω) (𝓝[Set.Ioi t ∩ D] t) (𝓝 (X t ω)) :=
    ((hx t).mono Set.inter_subset_left).tendsto
  have h2 : Tendsto (fun s ↦ X s ω) (𝓝[Set.Ioi t ∩ D] t) (𝓝 (Y t ω)) :=
    ((hy t).mono Set.inter_subset_left).tendsto.congr' (eventually_nhdsWithin_of_forall
      fun s hs ↦ (hq ⟨s, hs.2⟩).symm)
  exact tendsto_nhds_unique h1 h2

end Modification

section Levy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The midpoint value minus the mean of the two ends, `B_{(s+t)/2} - (B_s + B_t)/2`. -/
noncomputable def levyGapBook (B : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) : Ω → ℝ :=
  B ((s + t) / 2) - (fun ω ↦ 2⁻¹ * B s ω) - fun ω ↦ 2⁻¹ * B t ω

/-- **Algorithm (Lévy's midpoints).** Given the values at the two ends of an interval of length
`h`, the midpoint value is their mean plus an independent `N(0, h/4)` variable. After `n` levels
the path is known at the times `k 2^{-n}`, with the exact joint law.

In Lean: for a pre-Brownian motion `B` and `s ≤ t`, the gap `B_{(s+t)/2} - (B_s + B_t)/2` has
the variance `(t - s)/4` and the covariance `0` with `B_s` and with `B_t`. This is partial:
only these covariances are proved, and not the independence or the joint law after `n`
levels. -/
@[book "alg:bmc-levy"]
theorem bmc_levy_book {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hst : s ≤ t) :
    cov[levyGapBook B s t, levyGapBook B s t; P] = ((t : ℝ) - s) / 4 ∧
      cov[levyGapBook B s t, B s; P] = 0 ∧ cov[levyGapBook B s t, B t; P] = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm : ∀ u, MemLp (B u) 2 P := fun u ↦ (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hm' : ∀ (c : ℝ) u, MemLp (fun ω ↦ c * B u ω) 2 P := fun c u ↦ (hm u).const_mul c
  have hB' : ∀ a b : ℝ≥0, cov[B a, B b; P] = min (a : ℝ) b := fun a b ↦ by
    rw [hB.covariance_eval, NNReal.coe_min]
  have hZ : MemLp (levyGapBook B s t) 2 P := ((hm _).sub (hm' _ _)).sub (hm' _ _)
  have h1 : ∀ u, cov[levyGapBook B s t, B u; P] =
      min (((s + t) / 2 : ℝ≥0) : ℝ) u - 2⁻¹ * min (s : ℝ) u - 2⁻¹ * min (t : ℝ) u := fun u ↦ by
    rw [levyGapBook, covariance_sub_left ((hm _).sub (hm' _ _)) (hm' _ _) (hm u),
      covariance_sub_left (hm _) (hm' _ _) (hm u), covariance_const_mul_left,
      covariance_const_mul_left, hB', hB', hB']
  have hmv : (((s + t) / 2 : ℝ≥0) : ℝ) = ((s : ℝ) + t) / 2 := by push_cast; ring
  have hst' : (s : ℝ) ≤ t := hst
  have hsm : (s : ℝ) ≤ (((s + t) / 2 : ℝ≥0) : ℝ) := by rw [hmv]; linarith
  have hmt : (((s + t) / 2 : ℝ≥0) : ℝ) ≤ t := by rw [hmv]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : levyGapBook B s t =
        (B ((s + t) / 2) - fun ω ↦ 2⁻¹ * B s ω) - fun ω ↦ 2⁻¹ * B t ω := rfl
    nth_rw 2 [e]
    rw [covariance_sub_right hZ ((hm _).sub (hm' _ _)) (hm' _ _),
      covariance_sub_right hZ (hm _) (hm' _ _), covariance_const_mul_right,
      covariance_const_mul_right, h1, h1, h1]
    simp only [min_self, min_eq_left hsm, min_eq_right hsm, min_eq_left hmt, min_eq_right hmt,
      min_eq_left hst', min_eq_right hst']
    rw [hmv]
    ring
  · rw [h1]
    simp only [min_self, min_eq_right hsm, min_eq_right hst']
    ring
  · rw [h1]
    simp only [min_self, min_eq_left hmt, min_eq_left hst']
    rw [hmv]
    ring

end Levy

section Sine

theorem hasSum_cos_div_sq_book {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 * cos (2 * π * n * x)) (π ^ 2 * (x ^ 2 - x + 6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero hx
  have e : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
      x ^ 2 - x + 6⁻¹ := bernoulliFun_two x
  rw [e, show 2 * 1 = 2 from rfl] at h
  convert h using 1
  rw [Nat.factorial_two]
  push_cast
  ring

theorem bmc_sine_covariance_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    HasSum (fun k : ℕ ↦ 2 * (sin (k * π * s) * sin (k * π * t)) / ((k : ℝ) ^ 2 * π ^ 2))
      (min s t - s * t) := by
  have h1 := hasSum_cos_div_sq_book (x := (t - s) / 2) ⟨by linarith, by linarith⟩
  have h2 := hasSum_cos_div_sq_book (x := (s + t) / 2) ⟨by linarith, by linarith⟩
  have h := (h1.sub h2).div_const (π ^ 2)
  have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 pi_ne_zero
  convert h using 1
  · funext k
    rw [show 2 * π * k * ((t - s) / 2) = k * π * t - k * π * s by ring,
      show 2 * π * k * ((s + t) / 2) = k * π * s + k * π * t by ring, cos_sub, cos_add]
    ring
  · rw [min_eq_left hst]
    field_simp
    ring

/-- **Lemma (the covariance as a sine series).** For `s, t ∈ [0, 1]`,
`st + 2 ∑_{k=1}^∞ sin(kπs) sin(kπt) / (k^2 π^2) = min(s, t)`.

In Lean: the sum runs over all `k : ℕ`; the term at `k = 0` is `0`. The first part gives the
convergence of the series. -/
@[book "lem:bmc-sine-covariance"]
theorem bmc_sine_covariance_book {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ 2 * (sin (k * π * s) * sin (k * π * t)) / ((k : ℝ) ^ 2 * π ^ 2))
      (min s t - s * t) ∧
    s * t + ∑' k : ℕ, 2 * (sin (k * π * s) * sin (k * π * t)) / ((k : ℝ) ^ 2 * π ^ 2) =
      min s t := by
  have h : HasSum (fun k : ℕ ↦ 2 * (sin (k * π * s) * sin (k * π * t)) / ((k : ℝ) ^ 2 * π ^ 2))
      (min s t - s * t) := by
    rcases le_total s t with hst | hts
    · exact bmc_sine_covariance_le hs.1 hst ht.2
    · have h' := bmc_sine_covariance_le ht.1 hts hs.2
      rw [min_comm, mul_comm t s] at h'
      exact h'.congr_fun fun k ↦ by ring
  refine ⟨h, ?_⟩
  rw [h.tsum_eq]
  ring

/-- The `j`-th value of the partial sum of the series of Wiener with the terms `k ≤ n`, at the
time `j/m`: `ξ_0 j/m + ∑_{1 ≤ k ≤ n} √2 ξ_k sin(kπj/m) / (kπ)`. -/
noncomputable def wienerSumBook (ξ : ℕ → ℝ) (n m j : ℕ) : ℝ :=
  ξ 0 * j / m + ∑ k ∈ Ico 1 (n + 1), √2 * ξ k / (k * π) * sin (k * π * j / m)

/-- The same sum after the program `WienerPath` puts the term `k` at the frequency `k mod 2m`. -/
noncomputable def wienerFoldBook (ξ : ℕ → ℝ) (n m j : ℕ) : ℝ :=
  ξ 0 * j / m + ∑ k ∈ Ico 1 (n + 1), √2 * ξ k / (k * π) * sin ((k % (2 * m) : ℕ) * π * j / m)

theorem sin_mod_book {m : ℕ} (hm : m ≠ 0) (k j : ℕ) :
    sin ((k % (2 * m) : ℕ) * π * j / m) = sin (k * π * j / m) := by
  have hk : (k : ℝ) = (k % (2 * m) : ℕ) + 2 * m * (k / (2 * m) : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k (2 * m)).symm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have e : (k : ℝ) * π * j / m =
      (k % (2 * m) : ℕ) * π * j / m + ((k / (2 * m) * j : ℕ) : ℝ) * (2 * π) := by
    rw [hk]
    push_cast
    field_simp
  rw [e, sin_add_nat_mul_two_pi]

/-- **Algorithm (partial sums by a fast sine transform).** The sums at the times `j/m` are the
imaginary parts of one discrete Fourier transform of length `2m`, since
`sin(kπj/m) = Im e^{2πijk/(2m)}`. For a term with `k ≥ 2m` use `k - 2m`, since the two sines
agree at all these times. So `n` terms at `m` times take of the order of `n + m log m`
operations and not `nm`.

In Lean: the sum `wienerFoldBook`, with the term `k` at the frequency `k mod 2m`, is the partial
sum `wienerSumBook` at each time `j/m`. This is partial: the discrete Fourier transform and the
count of the operations are not proved. -/
@[book "alg:bmc-wiener"]
theorem bmc_wiener_book (ξ : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) (n j : ℕ) :
    wienerFoldBook ξ n m j = wienerSumBook ξ n m j := by
  simp only [wienerFoldBook, wienerSumBook, sin_mod_book hm]

end Sine

section BrownianRd

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition (Brownian motion in `ℝ^d`).** A process `B = (B^1, …, B^d)` with values in
`ℝ^d` is a d-dimensional Brownian motion if its coordinates `B^1, …, B^d` are independent
Brownian motions. For `x ∈ ℝ^d` the process `x + B` is this motion started at `x`.

In Lean: `ℝ^d` is `Fin d → ℝ`, a Brownian motion is `IsBrownianReal` of Mathlib, and the
coordinates are independent as random paths. The motion started at `x` is `startedAtBook x B`. -/
@[book "def:bmc-brownian-rd"]
def IsBrownianRdBook (d : ℕ) (B : ℝ≥0 → Ω → Fin d → ℝ) (P : Measure Ω) : Prop :=
  (∀ i, IsBrownianReal (fun t ω ↦ B t ω i) P) ∧ iIndepFun (fun i ω t ↦ B t ω i) P

/-- The motion `x + B` started at `x`. -/
def startedAtBook {d : ℕ} (x : Fin d → ℝ) (B : ℝ≥0 → Ω → Fin d → ℝ) : ℝ≥0 → Ω → Fin d → ℝ :=
  fun t ω ↦ x + B t ω

end BrownianRd

end Math3.P4
