/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import Math3.P3.Ch07Gaussian

/-!
# P3 Chapter 13: Gaussian processes, Brownian motion and the Wiener measure

This module states and proves results of Chapter 13 of the volume P3.

* Gaussian processes, and their agreement with `ProbabilityTheory.IsGaussianProcess`.
* Brownian motion, and its agreement with `ProbabilityTheory.IsBrownianReal`.
* Brownian motion by its increments.
* The Wiener measure and its uniqueness.

The time runs through `ℝ≥0`, the type of the numbers `t ≥ 0`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

section Process

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition (Gaussian process).** Let `T` be a set. A family `(X_t)_{t ∈ T}` of random
variables on one probability space is a **Gaussian process** if for all `t₁, …, t_m ∈ T` the vector
`(X_{t₁}, …, X_{t_m})` is a Gaussian vector. Its mean function is `μ(t) = E X_t`, and its
covariance function is `c(s, t) = Cov(X_s, X_t)`.

In Lean: the mean function is `brownMean X P`, and the covariance function is `brownCov X P`. -/
@[book "def:brown-gaussian-process"]
def BrownGaussianProcess (X : T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (t : Fin n → T), ∃ (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ),
    LindGaussianVector P (fun ω => WithLp.toLp 2 fun i => X (t i) ω) m S

/-- The mean function `μ(t) = E X_t` of a process. -/
@[book "def:brown-gaussian-process"]
noncomputable def brownMean (X : T → Ω → ℝ) (P : Measure Ω) (t : T) : ℝ :=
  ∫ ω, X t ω ∂P

/-- The covariance function `c(s, t) = Cov(X_s, X_t)` of a process. -/
@[book "def:brown-gaussian-process"]
noncomputable def brownCov (X : T → Ω → ℝ) (P : Measure Ω) (s t : T) : ℝ :=
  cov[X s, X t; P]

theorem BrownGaussianProcess.measurable {X : T → Ω → ℝ} (h : BrownGaussianProcess X P) (t : T) :
    Measurable (X t) := by
  obtain ⟨m, S, h1⟩ := h 1 fun _ => t
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp h1.measurable)

theorem brown_cov_congr {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- The definition of the book agrees with the definition of Mathlib. -/
theorem brown_gaussian_process_iff [IsProbabilityMeasure P] {X : T → Ω → ℝ} :
    BrownGaussianProcess X P ↔ (∀ t, Measurable (X t)) ∧ IsGaussianProcess X P := by
  constructor
  · refine fun h => ⟨h.measurable, ⟨fun I => ?_⟩⟩
    obtain ⟨m, S, h1⟩ := h (Fintype.card I) fun i => ((Fintype.equivFin I).symm i : T)
    have h2 : HasGaussianLaw (fun ω => (WithLp.toLp 2 fun i =>
        X ((Fintype.equivFin I).symm i : T) ω : EuclideanSpace ℝ (Fin (Fintype.card I)))) P :=
      ⟨h1.measurable.aemeasurable, by rw [lind_gaussian_law h1]; infer_instance⟩
    let L : EuclideanSpace ℝ (Fin (Fintype.card I)) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) (Fintype.equivFin I i)
    have h3 := h2.map L
    refine h3.congr (ae_of_all _ fun ω => ?_)
    funext i
    change X ((Fintype.equivFin I).symm (Fintype.equivFin I i) : T) ω = X i ω
    rw [Equiv.symm_apply_apply]
  · rintro ⟨hm, h⟩ n t
    have hV : Measurable fun ω =>
        (WithLp.toLp 2 fun i => X (t i) ω : EuclideanSpace ℝ (Fin n)) :=
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => hm (t i))
    refine lind_gaussian_of_forms hV fun a => ?_
    classical
    let I : Finset T := Finset.univ.image t
    have hI : ∀ i, t i ∈ I := fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)
    let L : (I → ℝ) →L[ℝ] ℝ :=
      ∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨t i, hI i⟩
    have h1 : HasGaussianLaw (fun ω => ∑ i, a i * X (t i) ω) P := by
      refine ((h.hasGaussianLaw I).map L).congr (ae_of_all _ fun ω => ?_)
      simp [L]
    exact ⟨_, _, h1.map_eq_gaussianReal⟩

end Process

section Motion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Part 1 of the definition of a Brownian motion: a Gaussian process with the mean `0` and the
covariance `Cov(B_s, B_t) = min(s, t)`. -/
structure BrownLaws (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  gaussian : BrownGaussianProcess B P
  mean : ∀ t, brownMean B P t = 0
  cov : ∀ s t, brownCov B P s t = min (s : ℝ) t

/-- **Definition (Brownian motion).** A family `(B_t)_{t ≥ 0}` of random variables is a
**Brownian motion** if

1. it is a Gaussian process with the mean `0` and the covariance `Cov(B_s, B_t) = min(s, t)`, and
2. for almost every `ω`, the path `t ↦ B_t(ω)` is continuous on `[0, ∞)`. -/
@[book "def:brown-brownian"]
structure BrownMotion (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  laws : BrownLaws B P
  continuous : ∀ᵐ ω ∂P, Continuous fun t => B t ω

/-- Part 1 of the definition agrees with `ProbabilityTheory.IsPreBrownianReal`. -/
theorem brown_laws_iff [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} :
    BrownLaws B P ↔ (∀ t, Measurable (B t)) ∧ IsPreBrownianReal B P := by
  constructor
  · intro h
    refine ⟨h.gaussian.measurable, ?_⟩
    refine (brown_gaussian_process_iff.1 h.gaussian).2.isPreBrownianReal_of_covariance h.mean ?_
    intro s t hst
    exact (h.cov s t).trans (min_eq_left (NNReal.coe_le_coe.2 hst))
  · rintro ⟨hm, h⟩
    refine ⟨brown_gaussian_process_iff.2 ⟨hm, h.isGaussianProcess⟩, h.integral_eval, ?_⟩
    intro s t
    rw [brownCov, h.covariance_eval, NNReal.coe_min]

/-- The definition of the book agrees with `ProbabilityTheory.IsBrownianReal`. -/
theorem brown_motion_iff [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} :
    BrownMotion B P ↔ (∀ t, Measurable (B t)) ∧ IsBrownianReal B P := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := brown_laws_iff.1 h.laws
    exact ⟨h1, { toIsPreBrownianReal := h2, cont := h.continuous }⟩
  · rintro ⟨h1, h2⟩
    exact ⟨brown_laws_iff.2 ⟨h1, h2.toIsPreBrownianReal⟩, h2.cont⟩

/-- The increments of a process with the laws of a Brownian motion. -/
theorem brown_law_sub {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  have h1 := h.hasLaw_sub t s
  have e : nndist t.1 s.1 = t - s := by
    refine NNReal.eq ?_
    rw [coe_nndist, NNReal.coe_sub hst, Real.dist_eq]
    exact abs_of_nonneg (sub_nonneg.2 hst)
  rw [e] at h1
  exact h1

/-- The increments of the book, over strictly increasing times that start at `0`, make a Gaussian
process. -/
theorem brown_gaussian_of_increments [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (h : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      iIndepFun (fun (i : Fin m) ω => B (t i.succ) ω - B (t i.castSucc) ω) P ∧
      ∀ i : Fin m, HasGaussianLaw (fun ω => B (t i.succ) ω - B (t i.castSucc) ω) P) :
    IsGaussianProcess B P := by
  refine ⟨fun I => ?_⟩
  classical
  let J : Finset ℝ≥0 := I.erase 0
  have hJ0 : (0 : ℝ≥0) ∉ J := Finset.notMem_erase 0 I
  let t : Fin (J.card + 1) → ℝ≥0 := Fin.cons 0 (J.orderEmbOfFin rfl)
  have ht : StrictMono t := by
    intro a b hab
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero a)
    | succ b =>
      induction a using Fin.cases with
      | zero =>
        change 0 < J.orderEmbOfFin rfl b
        have h1 : J.orderEmbOfFin rfl b ∈ J := Finset.orderEmbOfFin_mem J rfl b
        exact pos_iff_ne_zero.2 fun h2 => hJ0 (h2 ▸ h1)
      | succ a => exact (J.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.1 hab)
  obtain ⟨h1, h2⟩ := h _ t rfl ht
  -- the value at a time of `J` is the sum of the increments up to this time
  let S : I → Finset (Fin J.card) := fun i =>
    if hi : (i : ℝ≥0) ∈ J then Finset.Iic ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩) else ∅
  let L : (Fin J.card → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
    ∑ j ∈ S i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J.card => ℝ) j
  have hL : ∀ v i, L v i = ∑ j ∈ S i, v j := by
    intro v i
    simp [L]
  refine ((h1.hasGaussianLaw h2).map L).congr ?_
  filter_upwards [hB0] with ω hω
  funext i
  change L (fun j => B (t j.succ) ω - B (t j.castSucc) ω) i = B i ω
  rw [hL]
  by_cases hi : (i : ℝ≥0) ∈ J
  · have hS : S i = Finset.Iic ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩) := dite_eq_left hi
    have h5 : t ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩).succ = i := by
      change J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [hS]
    refine (Fin.sum_Iic_sub _ fun j => B (t j) ω).trans ?_
    change B (t ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩).succ) ω - B 0 ω = B i ω
    rw [h5, hω, sub_zero]
  · have hS : S i = ∅ := dite_eq_right hi
    have h0 : (i : ℝ≥0) = 0 := by
      by_contra h4
      exact hi (Finset.mem_erase.2 ⟨h4, i.2⟩)
    rw [hS, Finset.sum_empty, h0, hω]

/-- **Proposition (Brownian motion by its increments).** Let `(B_t)_{t ≥ 0}` be a family of random
variables. Then part 1 of the definition of a Brownian motion holds if and only if `B₀ = 0` almost
surely and, for all `0 = t₀ < t₁ < ⋯ < t_m`, the increments `B_{t_i} - B_{t_{i-1}}` are independent
with the laws `N(0, t_i - t_{i-1})`. -/
@[book "prop:brown-increments"]
theorem brown_increments [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t, Measurable (B t)) :
    BrownLaws B P ↔ (∀ᵐ ω ∂P, B 0 ω = 0) ∧
      ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
        iIndepFun (fun (i : Fin m) ω => B (t i.succ) ω - B (t i.castSucc) ω) P ∧
        ∀ i : Fin m, P.map (fun ω => B (t i.succ) ω - B (t i.castSucc) ω) =
          gaussianReal 0 (t i.succ - t i.castSucc) := by
  constructor
  · intro h
    have h1 := (brown_laws_iff.1 h).2
    refine ⟨h1.eval_zero_ae_eq_zero, fun m t _ ht => ⟨h1.hasIndepIncrements m t ht.monotone,
      fun i => ?_⟩⟩
    exact (brown_law_sub h1 (ht.monotone (Fin.castSucc_le_succ i))).map_eq
  · rintro ⟨h0, h⟩
    have hd : ∀ s t, Measurable fun ω => B t ω - B s ω := fun s t => (hB t).sub (hB s)
    have hG : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
        ∀ i : Fin m, HasGaussianLaw (fun ω => B (t i.succ) ω - B (t i.castSucc) ω) P :=
      fun m t ht0 ht i =>
        ⟨(hd _ _).aemeasurable, by rw [(h m t ht0 ht).2 i]; infer_instance⟩
    have h1 : IsGaussianProcess B P :=
      brown_gaussian_of_increments h0 fun m t ht0 ht => ⟨(h m t ht0 ht).1, hG m t ht0 ht⟩
    have h2 : ∀ t, MemLp (B t) 2 P := fun t => (h1.hasGaussianLaw_eval t).memLp_two
    -- the law of `B_t` for `t > 0`
    have h3 : ∀ t : ℝ≥0, 0 < t → P.map (B t) = gaussianReal 0 t := by
      intro t ht
      have h4 := (h 1 ![0, t] rfl (by
        refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        exact ht)).2 0
      have h5 : P.map (fun ω => B t ω - B 0 ω) = gaussianReal 0 (t - 0) := h4
      rw [tsub_zero] at h5
      rw [← h5]
      refine Measure.map_congr ?_
      filter_upwards [h0] with ω hω
      rw [hω, sub_zero]
    have h4 : ∀ t, ∫ ω, B t ω ∂P = 0 ∧ cov[B t, B t; P] = t := by
      intro t
      rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
      · have e : B 0 =ᵐ[P] fun _ => (0 : ℝ) := h0
        refine ⟨by rw [integral_congr_ae e, integral_zero], ?_⟩
        rw [brown_cov_congr e e, covariance_const_left, NNReal.coe_zero]
      · obtain ⟨-, h5, h6⟩ := lind_normal_moments (hB t) (h3 t ht)
        exact ⟨h5, by rw [covariance_self (hB t).aemeasurable, h6]⟩
    refine brown_laws_iff.2 ⟨hB, h1.isPreBrownianReal_of_covariance (fun t => (h4 t).1) ?_⟩
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hst'
    · exact (h4 s).2
    rcases eq_or_lt_of_le (zero_le (a := s)) with rfl | hs
    · have e : B 0 =ᵐ[P] fun _ => (0 : ℝ) := h0
      rw [brown_cov_congr e (ae_eq_refl _), covariance_const_left, NNReal.coe_zero]
    -- three times `0 < s < t`
    have h5 := (h 2 ![0, s, t] rfl (by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      · exact hs
      · exact hst')).1
    have h6 : IndepFun (fun ω => B s ω - B 0 ω) (fun ω => B t ω - B s ω) P :=
      h5.indepFun (i := (0 : Fin 2)) (j := 1) (by decide)
    have h7 : cov[B s, fun ω => B t ω - B s ω; P] = 0 := by
      have e : (fun ω => B s ω - B 0 ω) =ᵐ[P] B s := by
        filter_upwards [h0] with ω hω
        rw [hω, sub_zero]
      exact (h6.congr e (ae_eq_refl _)).covariance_eq_zero (h2 s) ((h2 t).sub (h2 s))
    rw [covariance_fun_sub_right (h2 s) (h2 t) (h2 s), (h4 s).2] at h7
    linarith

end Motion

section Wiener

/-- **Definition (Wiener measure).** Let `C = C[0, ∞)` be the set of continuous functions
`w : [0, ∞) → ℝ`, and let `𝒞` be the σ-algebra generated by the coordinates `w ↦ w(t)`. The
**Wiener measure** is the probability `W` on `(C, 𝒞)` under which the coordinate process
`X_t(w) = w(t)` is a Brownian motion.

In Lean: `C(ℝ≥0, ℝ)` has the Borel σ-algebra of the uniform convergence on compact sets, and this
is `𝒞` by `brown_borel_eq_coordinates`. The measure is unique by `brown_wiener_unique`, and it
exists by `brown_wiener_exists` in the module of Lévy's construction. -/
@[book "def:brown-wiener-measure"]
structure BrownWiener (W : Measure C(ℝ≥0, ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure W
  motion : BrownMotion (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) W

/-- The σ-algebra on `C(ℝ≥0, ℝ)` is generated by the coordinates. -/
theorem brown_borel_eq_coordinates :
    (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w t) inferInstance := by
  have h := ContinuousMap.borel_eq_iSup_comap_eval (X := ℝ≥0) (Y := ℝ)
  rw [← BorelSpace.measurable_eq (α := ℝ)] at h
  exact h

/-- There is at most one Wiener measure. -/
theorem brown_wiener_unique {W W' : Measure C(ℝ≥0, ℝ)} (h : BrownWiener W)
    (h' : BrownWiener W') : W = W' := by
  have h1 := h.isProbabilityMeasure
  have h1' := h'.isProbabilityMeasure
  have hm : Measurable fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) => w t :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have h2 : ∀ V : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure V → BrownWiener V →
      IsProjectiveLimit (V.map fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) => w t)
        BrownianReal.projectiveFamily := by
    intro V hV hW I
    rw [Measure.map_map (Finset.measurable_restrict I) hm]
    exact ((brown_laws_iff.1 hW.motion.laws).2.hasLaw I).map_eq
  have h3 : (W.map fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) => w t) =
      W'.map fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) => w t :=
    (h2 W h1 h).unique (h2 W' h1' h')
  refine Measure.ext fun A hA => ?_
  have h4 : MeasurableSet[MeasurableSpace.comap
      (fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) => w t) inferInstance] A := by
    rw [MeasurableSpace.comap_process_pi, ← brown_borel_eq_coordinates]
    exact hA
  obtain ⟨D, hD, rfl⟩ := h4
  rw [← Measure.map_apply hm hD, ← Measure.map_apply hm hD, h3]

end Wiener

end Math3.P3
