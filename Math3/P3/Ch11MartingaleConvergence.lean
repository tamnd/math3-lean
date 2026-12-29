/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.StrongLaw
import Math3.P3.Ch03IndependenceZeroOne
import Math3.P3.Ch10Martingales

/-!
# P3 Chapter 11: Martingale convergence

This module states and proves results of Chapter 11 of the volume P3.

* Upcrossings and Doob's upcrossing inequality, Doob's convergence theorem, and the convergence
  of nonnegative supermartingales.
* Closed and uniformly integrable martingales, and optional stopping for uniformly integrable
  martingales.
* Lévy's upward theorem, Lévy's 0-1 law and Kolmogorov's 0-1 law.
* Backward martingales and the strong law of large numbers.

Not stated here: `alg:mconv-polya` and `alg:mconv-upcrossings`, which are programs and not
statements; `prop:mconv-not-l1`, because the proof that the fair walk hits `1` almost surely is
not written in Lean yet; `prop:mconv-polya`, because the model of Pólya's urn is not written in
Lean yet; `prop:mconv-branching`, because the model of the branching process is not written in
Lean yet; `prop:mconv-lp`, because its bound is Doob's `L^p` inequality, which is not in Mathlib
and not written in Lean yet; `prop:mconv-dyadic`, because the dyadic filtration of `[0, 1)`,
with the averages as conditional expectations, is not written in Lean yet; `thm:mconv-backward`,
because Mathlib has no convergence theorem for backward martingales, and the proof by
upcrossings is not written in Lean yet; `prop:mconv-de-finetti`, because the conditional law of
an exchangeable sequence given its limit frequency is not in Mathlib or in this library yet;
`thm:mconv-kakutani`, because the proof with the products of the means of `√ξ_k` is not written
in Lean yet; `prop:mconv-kakutani-measures`, because its proof uses `thm:mconv-kakutani`; and
`prop:mconv-radon-nikodym`, because the filtrations of finite partitions are not written in Lean
yet.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Upcrossings

/-- **Definition (upcrossings).** Let `a < b` and let `x_0, x_1, …` be real numbers. Put
`τ_0 = -1` and, for `j ≥ 1`, `σ_j = min {k > τ_{j-1} : x_k ≤ a}` and
`τ_j = min {k > σ_j : x_k ≥ b}`, with `min ∅ = ∞`. Each pair `σ_j < τ_j < ∞` is an upcrossing of
`[a, b]`. The number of upcrossings by time `n` is `U_n[a, b] = max {j : τ_j ≤ n}`, with
`max ∅ = 0`.

In Lean: `mconvUpcrossings a b x n` is `U_n[a, b]`. It is Mathlib's `upcrossingsBefore` for the
path stopped at time `n`, counted before the time `n + 1`. Mathlib's `lowerCrossingTime` and
`upperCrossingTime` are the times `σ_j` and `τ_j`, cut at the time `n + 1`, and
`upcrossingsBefore` counts the `j` with `τ_j < n + 1`. -/
@[book "def:mconv-upcrossing"]
noncomputable def mconvUpcrossings (a b : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  upcrossingsBefore a b (fun k (_ : Unit) => x (min k n)) (n + 1) ()

theorem mconv_upperCrossingTime_path {a b : ℝ} (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) (j : ℕ) :
    upperCrossingTime a b f N j ω =
      upperCrossingTime a b (fun k (_ : Unit) => f k ω) N j () := by
  induction j with
  | zero => simp only [upperCrossingTime_zero, Pi.bot_apply]
  | succ j ih =>
    rw [upperCrossingTime_succ, upperCrossingTime_succ, ← ih]
    rfl

theorem mconv_upcrossingsBefore_path {a b : ℝ} (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    upcrossingsBefore a b f N ω = upcrossingsBefore a b (fun k (_ : Unit) => f k ω) N () := by
  simp only [upcrossingsBefore, mconv_upperCrossingTime_path f N ω]

/-- A submartingale stopped at a constant time `n` is a submartingale. -/
theorem mconv_submartingale_stop [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ P) (n : ℕ) : Submartingale (fun k => X (min k n)) ℱ P := by
  refine submartingale_nat
    (fun k => (hX.stronglyAdapted (min k n)).mono (ℱ.mono (min_le_left k n)))
    (fun k => hX.integrable _) (fun k => ?_)
  rcases lt_or_ge k n with h | h
  · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
    exact hX.ae_le_condExp k.le_succ
  · rw [min_eq_right h, min_eq_right (h.trans k.le_succ),
      condExp_of_stronglyMeasurable (ℱ.le k) ((hX.stronglyAdapted n).mono (ℱ.mono h))
        (hX.integrable n)]

/-- **Theorem (Doob's upcrossing inequality).** Let `(X_n)` be a submartingale and `a < b`.
Then for each `n`, `(b - a) E[U_n[a, b]] ≤ E[(X_n - a)^+] - E[(X_0 - a)^+]`.

In Lean: `U_n[a, b]` is `mconvUpcrossings a b (X · ω) n` for each `ω`. The proof follows
Mathlib's proof of `Submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part`, for the
process stopped at time `n`, and keeps the term `E[(X_0 - a)^+]`. -/
@[book "thm:mconv-upcrossing"]
theorem mconv_upcrossing [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : IsSubmart ℱ P X) {a b : ℝ} (hab : a < b) (n : ℕ) :
    (b - a) * ∫ ω, (mconvUpcrossings a b (fun k => X k ω) n : ℝ) ∂P ≤
      ∫ ω, (X n ω - a)⁺ ∂P - ∫ ω, (X 0 ω - a)⁺ ∂P := by
  have hY := mconv_submartingale_stop (isSubmart_iff_submartingale.1 hX) n
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Ω → ℝ, g = fun k ω => (X (min k n) ω - a)⁺ := ⟨_, rfl⟩
  have hgs : Submartingale g ℱ P := by
    rw [hg]
    exact (hY.sub_martingale (martingale_const ℱ P a)).pos
  have hab' : (0 : ℝ) < b - a := sub_pos.2 hab
  have hU : ∀ ω, mconvUpcrossings a b (fun k => X k ω) n =
      upcrossingsBefore 0 (b - a) g (n + 1) ω := by
    intro ω
    rw [hg]
    exact ((upcrossingsBefore_pos_eq (f := fun k => X (min k n)) (N := n + 1) (ω := ω)
      hab).trans (mconv_upcrossingsBefore_path _ _ _)).symm
  have hgN : ∀ ω, 0 ≤ g (n + 1) ω := fun ω => by
    rw [hg]
    exact posPart_nonneg _
  calc (b - a) * ∫ ω, (mconvUpcrossings a b (fun k => X k ω) n : ℝ) ∂P
      = ∫ ω, (b - a) * (upcrossingsBefore 0 (b - a) g (n + 1) ω : ℝ) ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ω =>
          congrArg (fun u : ℕ => (b - a) * (u : ℝ)) (hU ω))
    _ ≤ ∫ ω, (∑ k ∈ Finset.range (n + 1),
          upcrossingStrat 0 (b - a) g (n + 1) k * (g (k + 1) - g k)) ω ∂P := by
        refine integral_mono_of_nonneg ?_
          ((hgs.sum_upcrossingStrat_mul 0 (b - a) (n + 1)).integrable (n + 1)) ?_
        · exact Eventually.of_forall fun ω => mul_nonneg hab'.le (Nat.cast_nonneg _)
        · filter_upwards with ω
          simpa using mul_upcrossingsBefore_le (f := g) (N := n + 1) (ω := ω) (hgN ω) hab'
    _ ≤ ∫ ω, g (n + 1) ω ∂P - ∫ ω, g 0 ω ∂P := hgs.sum_mul_upcrossingStrat_le
    _ = ∫ ω, (X n ω - a)⁺ ∂P - ∫ ω, (X 0 ω - a)⁺ ∂P := by
        rw [hg]
        simp only [min_eq_right (Nat.le_succ n), Nat.zero_min]

end Upcrossings

section Convergence

/-- A submartingale with `sup_n E[X_n^+] < ∞` is bounded in `L¹`. -/
theorem mconv_eLpNorm_bdd [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hS : Submartingale X ℱ P) {C : ℝ} (hC : ∀ n, ∫ ω, (X n ω)⁺ ∂P ≤ C) :
    ⨆ n, eLpNorm (X n) 1 P < ∞ := by
  refine lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.ofReal_lt_top (r := 2 * C - ∫ ω, X 0 ω ∂P))
  rw [eLpNorm_one_eq_lintegral_eNorm (hS.integrable n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hS.integrable n)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : Integrable (fun ω => (X n ω)⁺) P := (hS.integrable n).pos_part
  have h1 : ∫ ω, ‖X n ω‖ ∂P = ∫ ω, (2 * (X n ω)⁺ - X n ω) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e1 := posPart_sub_negPart (X n ω)
    have e2 := posPart_add_negPart (X n ω)
    change ‖X n ω‖ = 2 * (X n ω)⁺ - X n ω
    rw [Real.norm_eq_abs]
    linarith
  have h2 : ∫ ω, (2 * (X n ω)⁺ - X n ω) ∂P = 2 * ∫ ω, (X n ω)⁺ ∂P - ∫ ω, X n ω ∂P := by
    rw [integral_sub (hpos.const_mul 2) (hS.integrable n), integral_const_mul]
  have h3 : ∫ ω, X 0 ω ∂P ≤ ∫ ω, X n ω ∂P :=
    (isSubmart_iff_submartingale.2 hS).integral_mono n
  rw [h1, h2]
  linarith [hC n]

/-- **Theorem (Doob's convergence theorem).** Let `(X_n)` be a submartingale with
`sup_n E[X_n^+] < ∞`. Then `X_n` converges almost surely to a limit `X_∞`, and
`E|X_∞| < ∞`.

In Lean: the bound is a constant `C` with `E[X_n^+] ≤ C` for each `n`. The limit is Mathlib's
`Filtration.limitProcess`, by `Submartingale.ae_tendsto_limitProcess`. -/
@[book "thm:mconv-doob"]
theorem mconv_doob [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : IsSubmart ℱ P X) (hbdd : ∃ C, ∀ n, ∫ ω, (X n ω)⁺ ∂P ≤ C) :
    ∃ Xinf : Ω → ℝ, Integrable Xinf P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω)) := by
  have hS := isSubmart_iff_submartingale.1 hX
  obtain ⟨C, hC⟩ := hbdd
  have hL1 := mconv_eLpNorm_bdd hS hC
  exact ⟨ℱ.limitProcess X P, memLp_one_iff_integrable.1 (hS.memLp_limitProcess hL1),
    hS.ae_tendsto_limitProcess hL1⟩

/-- **Proposition (nonnegative supermartingales converge).** Let `(X_n)` be a supermartingale
with `X_n ≥ 0` for each `n`. Then `X_n → X_∞` almost surely, and `E[X_∞] ≤ E[X_0]`.

In Lean: `X_n ≥ 0` almost surely is enough, and the limit is integrable. -/
@[book "prop:mconv-supermartingale"]
theorem mconv_supermartingale [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : IsSupermart ℱ P X) (hpos : ∀ n, 0 ≤ᵐ[P] X n) :
    ∃ Xinf : Ω → ℝ, Integrable Xinf P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω))) ∧
      ∫ ω, Xinf ω ∂P ≤ ∫ ω, X 0 ω ∂P := by
  have hS : Submartingale (-X) ℱ P := (isSupermart_iff_supermartingale.1 hX).neg
  have hC : ∀ n, ∫ ω, ((-X) n ω)⁺ ∂P ≤ 0 := fun n => by
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [hpos n] with ω hω
    rw [Pi.neg_apply, Pi.neg_apply, Pi.zero_apply, posPart_eq_zero, neg_nonpos]
    exact hω
  obtain ⟨Y, hYi, hYt⟩ := mconv_doob (isSubmart_iff_submartingale.2 hS) ⟨0, hC⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (-Y ω)) := by
    filter_upwards [hYt] with ω h
    simpa only [Pi.neg_apply, neg_neg] using h.neg
  have hint : ∀ n, Integrable (X n) P := hX.2.1
  have hnn : 0 ≤ᵐ[P] fun ω => -Y ω := by
    filter_upwards [hlim, ae_all_iff.2 hpos] with ω h hp
    exact ge_of_tendsto' h hp
  refine ⟨fun ω => -Y ω, hYi.neg, hlim, ?_⟩
  have h0 : 0 ≤ ∫ ω, X 0 ω ∂P := integral_nonneg_of_ae (hpos 0)
  refine (ENNReal.ofReal_le_ofReal_iff h0).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun ω => -Y ω) hYi.neg hnn]
  calc ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P
      = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (X n ω)) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω h
        exact (((ENNReal.continuous_ofReal.tendsto _).comp h).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P) atTop :=
        lintegral_liminf_le' fun n => (hint n).aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂P) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (hpos n)]
        exact ENNReal.ofReal_le_ofReal (hX.integral_anti n)

end Convergence

section UniformIntegrability

/-- **Definition (closed martingale).** A martingale `(X_n)` for the filtration `(F_n)` is a
closed martingale if there is an integrable `X` with `X_n = E[X | F_n]` for each `n`. We say that
`X` closes `(X_n)`. A martingale that is a uniformly integrable family is a uniformly integrable
martingale.

In Lean: `MconvCloses ℱ P Y X` says that `Y` closes `X`, `IsMconvClosed` is a closed martingale,
and `IsMconvUI` is a uniformly integrable martingale, with Mathlib's `UniformIntegrable X 1 P`.
On a finite measure this is the uniform integrability of the book, by Mathlib's
`uniformIntegrable_iff`. -/
@[book "def:mconv-closed"]
def MconvCloses (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (Y : Ω → ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  Integrable Y P ∧ ∀ n, X n =ᵐ[P] P[Y | ℱ n]

@[book "def:mconv-closed"]
def IsMconvClosed (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  IsMart ℱ P X ∧ ∃ Y, MconvCloses ℱ P Y X

@[book "def:mconv-closed"]
def IsMconvUI (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  IsMart ℱ P X ∧ UniformIntegrable X 1 P

/-- **Proposition (conditional expectations are uniformly integrable).** Let `X` be integrable.
Then the family of all `E[X | G]`, where `G` runs over the sub-σ-algebras of `F`, is uniformly
integrable.

In Lean: by Mathlib's `Integrable.uniformIntegrable_condExp`. -/
@[book "prop:mconv-cexp-ui"]
theorem mconv_cexp_ui [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) :
    UniformIntegrable (fun 𝒢 : {𝒢 : MeasurableSpace Ω // 𝒢 ≤ mΩ} => P[Y | 𝒢.1]) 1 P :=
  hY.uniformIntegrable_condExp fun 𝒢 => 𝒢.2

/-- **Theorem (uniformly integrable martingales).** For a martingale `(X_n)`, these statements
are equivalent:

1. `(X_n)` is uniformly integrable;
2. `X_n` converges almost surely and in `L¹`;
3. `(X_n)` is a closed martingale.

If they hold, the limit `X_∞` closes `(X_n)`.

In Lean: the three statements are a `List.TFAE`. In the last clause the limit is any almost sure
limit of `X_n`. -/
@[book "thm:mconv-ui"]
theorem mconv_ui [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX : IsMart ℱ P X) :
    List.TFAE [UniformIntegrable X 1 P,
      ∃ Y : Ω → ℝ, Integrable Y P ∧ (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) ∧
        Tendsto (fun n => eLpNorm (X n - Y) 1 P) atTop (𝓝 0),
      IsMconvClosed ℱ P X] ∧
    (UniformIntegrable X 1 P → ∀ Y : Ω → ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) → MconvCloses ℱ P Y X) := by
  have hM := isMart_iff_martingale.1 hX
  refine ⟨?_, fun hui Y hY => ?_⟩
  · tfae_have 1 → 2 := by
      intro hui
      exact ⟨ℱ.limitProcess X P,
        memLp_one_iff_integrable.1 (hM.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt),
        hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui,
        hM.submartingale.tendsto_eLpNorm_one_limitProcess hui⟩
    tfae_have 2 → 3 := by
      rintro ⟨Y, hYi, -, hL⟩
      exact ⟨hX, Y, hYi, hM.eq_condExp_of_tendsto_eLpNorm hYi hL⟩
    tfae_have 3 → 1 := by
      rintro ⟨-, Y, hYi, hY⟩
      exact (hYi.uniformIntegrable_condExp_filtration (f := ℱ)).ae_eq fun n => (hY n).symm
    tfae_finish
  · have hlp : Integrable (ℱ.limitProcess X P) P :=
      memLp_one_iff_integrable.1 (hM.submartingale.memLp_limitProcess hui.iSup_eLpNorm_lt)
    have heq : Y =ᵐ[P] ℱ.limitProcess X P := by
      filter_upwards [hY, hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui]
        with ω h1 h2
      exact tendsto_nhds_unique h1 h2
    exact ⟨hlp.congr heq.symm, fun n =>
      (hM.ae_eq_condExp_limitProcess hui n).trans (condExp_congr_ae heq.symm)⟩

/-- Part 1 of `prop:mconv-ui-stopping`. -/
theorem mconv_ui_stopping_one [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : IsMart ℱ P X) {τ : Ω → WithTop ℕ} (hτ : IsMartStoppingTime ℱ τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hui : UniformIntegrable (stoppedProcess X τ) 1 P) :
    Integrable (stoppedValue X τ) P ∧ ∫ ω, stoppedValue X τ ω ∂P = ∫ ω, X 0 ω ∂P := by
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => stoppedProcess X τ n ω) atTop
      (𝓝 (stoppedValue X τ ω)) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hω
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn => ?_
    rw [stoppedProcess_eq_of_ge (by rw [← hk]; exact_mod_cast hn), martStoppedValue_of_eq X hk.symm,
      ← hk]
    rfl
  have hint : Integrable (stoppedValue X τ) P := hui.integrable_of_ae_tendsto hlim
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable (memLp_one_iff_integrable.2 hint) hui.unifIntegrable hlim
  have hT := tendsto_integral_of_L1' (stoppedValue X τ)
    (Eventually.of_forall fun n => memLp_one_iff_integrable.1 (hui.memLp n)) hL1
  have hc : ∀ n, ∫ ω, stoppedProcess X τ n ω ∂P = ∫ ω, X 0 ω ∂P :=
    ((mart_stopped (P := P) (X := X) hτ).2.2.1 hX).2
  refine ⟨hint, tendsto_nhds_unique hT ?_⟩
  simp only [hc]
  exact tendsto_const_nhds

/-- The set `{τ = ∞}` is measurable. -/
theorem mconv_measurableSet_top {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}
    (hτ : IsMartStoppingTime ℱ τ) : MeasurableSet {ω | τ ω = ⊤} := by
  have e : {ω | τ ω = ⊤} = (⋃ n : ℕ, {ω | τ ω = WithTop.some n})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h n hn
      rw [h] at hn
      exact WithTop.top_ne_coe hn
    · intro h
      by_contra hne
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hne
      exact h k hk.symm
  rw [e]
  exact (MeasurableSet.iUnion fun n => ℱ.le n _ (hτ n)).compl

theorem mconv_measurableSet_eq {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}
    (hτ : IsMartStoppingTime ℱ τ) (k : WithTop ℕ) : MeasurableSet {ω | τ ω = k} := by
  induction k using WithTop.recTopCoe with
  | top => exact mconv_measurableSet_top hτ
  | coe n => exact ℱ.le n _ (hτ n)

/-- Part 2 of `prop:mconv-ui-stopping`. -/
theorem mconv_ui_stopping_two [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : IsMart ℱ P X) (hui : UniformIntegrable X 1 P) {Xinf : Ω → ℝ}
    (hXm : Measurable Xinf) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω)))
    {τ : Ω → WithTop ℕ} (hτ : IsMartStoppingTime ℱ τ) :
    (fun ω => if τ ω = ⊤ then Xinf ω else stoppedValue X τ ω) =ᵐ[P]
      P[Xinf | martPast ℱ τ hτ] := by
  obtain ⟨hXi, hcl⟩ := (mconv_ui hX).2 hui Xinf hlim
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, Z = fun ω => if τ ω = ⊤ then Xinf ω else stoppedValue X τ ω :=
    ⟨_, rfl⟩
  rw [← hZ]
  have hZn : ∀ n : ℕ, EqOn Z (X n) {ω | τ ω = WithTop.some n} := fun n ω hω => by
    have h' : τ ω = WithTop.some n := hω
    rw [hZ]
    simp only [h', WithTop.coe_ne_top, ite_false]
    exact martStoppedValue_of_eq X h'
  have hZt : EqOn Z Xinf {ω | τ ω = ⊤} := fun ω hω => by
    have h' : τ ω = ⊤ := hω
    rw [hZ]
    simp only [h', ite_true]
  have hsm := mconv_measurableSet_eq hτ
  have hdisj : Pairwise (Disjoint on fun k : WithTop ℕ => {ω | τ ω = k}) :=
    fun i j hij => Set.disjoint_left.2 fun ω h1 h2 => hij ((h1 : τ ω = i).symm.trans h2)
  have hcov : ∀ A : Set Ω, A = ⋃ k : WithTop ℕ, A ∩ {ω | τ ω = k} := fun A => by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_and_left,
      exists_eq', and_true]
  have hdisjA : ∀ A : Set Ω, Pairwise (Disjoint on fun k : WithTop ℕ => A ∩ {ω | τ ω = k}) :=
    fun A i j hij => (hdisj hij).mono inf_le_right inf_le_right
  -- the pieces of `Z` are dominated by the pieces of `Xinf`
  have hnorm : ∀ k : WithTop ℕ,
      ∫ ω in {ω | τ ω = k}, ‖Z ω‖ ∂P ≤ ∫ ω in {ω | τ ω = k}, ‖Xinf ω‖ ∂P := by
    intro k
    induction k using WithTop.recTopCoe with
    | top => exact le_of_eq (setIntegral_congr_fun (hsm ⊤) fun ω hω => by rw [hZt hω])
    | coe n =>
      have hs : MeasurableSet[ℱ n] {ω | τ ω = WithTop.some n} := hτ n
      calc ∫ ω in {ω | τ ω = (n : WithTop ℕ)}, ‖Z ω‖ ∂P
          = ∫ ω in {ω | τ ω = WithTop.some n}, ‖(P[Xinf | ℱ n]) ω‖ ∂P := by
            rw [setIntegral_congr_fun (hsm n) fun ω hω => by rw [hZn n hω]]
            exact setIntegral_congr_ae (hsm n) ((hcl n).mono fun ω hω _ => by rw [hω])
        _ ≤ ∫ ω in {ω | τ ω = WithTop.some n}, ‖Xinf ω‖ ∂P := setIntegral_norm_condExp_le hs _
  have hpiece : ∀ k : WithTop ℕ, IntegrableOn Z {ω | τ ω = k} P := by
    intro k
    induction k using WithTop.recTopCoe with
    | top => exact hXi.integrableOn.congr_fun (fun ω hω => (hZt hω).symm) (hsm ⊤)
    | coe n => exact (hX.2.1 n).integrableOn.congr_fun (fun ω hω => (hZn n hω).symm) (hsm n)
  have hsumX : Summable fun k : WithTop ℕ => ∫ ω in {ω | τ ω = k}, ‖Xinf ω‖ ∂P :=
    (hasSum_integral_iUnion hsm hdisj hXi.norm.integrableOn).summable
  have hZi : Integrable Z P := by
    have h := integrableOn_iUnion_of_summable_integral_norm hpiece
      (hsumX.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _) hnorm)
    have hU : (⋃ k : WithTop ℕ, {ω | τ ω = k}) = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨τ ω, rfl⟩
    rwa [hU, integrableOn_univ] at h
  -- `Z` is measurable for `F_τ`
  have hZm : Measurable[martPast ℱ τ hτ] Z := by
    intro B hB
    have hpre : ∀ n : ℕ, Z ⁻¹' B ∩ {ω | τ ω = WithTop.some n} =
        X n ⁻¹' B ∩ {ω | τ ω = WithTop.some n} := fun n => by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hZn n h2 ▸ h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hZn n h2).symm ▸ h1, h2⟩
    have hpret : Z ⁻¹' B ∩ {ω | τ ω = ⊤} = Xinf ⁻¹' B ∩ {ω | τ ω = ⊤} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hZt h2 ▸ h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hZt h2).symm ▸ h1, h2⟩
    refine ⟨?_, fun n => ?_⟩
    · rw [hcov (Z ⁻¹' B)]
      refine MeasurableSet.iUnion fun k => ?_
      induction k using WithTop.recTopCoe with
      | top => rw [hpret]; exact (hXm hB).inter (hsm ⊤)
      | coe n =>
        rw [hpre n]
        exact ((hX.1 n).mono (ℱ.le n) le_rfl hB).inter (hsm n)
    · rw [hpre n]
      exact (hX.1 n hB).inter (hτ n)
  refine ae_eq_condExp_of_forall_setIntegral_eq (martPast_le hτ) hXi
    (fun s _ _ => hZi.integrableOn) (fun A hA _ => ?_) hZm.stronglyMeasurable.aestronglyMeasurable
  have hA' := (measurableSet_martPast_iff hτ A).1 hA
  have hAm : ∀ k : WithTop ℕ, MeasurableSet (A ∩ {ω | τ ω = k}) := fun k => hA'.1.inter (hsm k)
  rw [hcov A, integral_iUnion hAm (hdisjA A) hZi.integrableOn,
    integral_iUnion hAm (hdisjA A) hXi.integrableOn]
  refine tsum_congr fun k => ?_
  induction k using WithTop.recTopCoe with
  | top => exact setIntegral_congr_fun (hAm ⊤) fun ω hω => hZt hω.2
  | coe n =>
    change ∫ ω in A ∩ {ω | τ ω = WithTop.some n}, Z ω ∂P =
      ∫ ω in A ∩ {ω | τ ω = WithTop.some n}, Xinf ω ∂P
    rw [setIntegral_congr_fun (hAm (WithTop.some n)) fun ω hω => hZn n hω.2,
      setIntegral_congr_ae (hAm (WithTop.some n)) ((hcl n).mono fun ω hω _ => hω),
      setIntegral_condExp (ℱ.le n) hXi (hA'.2 n)]

/-- **Proposition (optional stopping for uniformly integrable martingales).** Let `(X_n)` be a
martingale and `τ` a stopping time.

1. If `τ < ∞` almost surely and `(X_{τ ∧ n})` is uniformly integrable, then `X_τ` is integrable
   and `E[X_τ] = E[X_0]`.
2. If `(X_n)` is uniformly integrable with the limit `X_∞`, and `X_τ = X_∞` on `{τ = ∞}`, then
   `X_τ = E[X_∞ | F_τ]`.

In Lean: `X_τ` is Mathlib's `stoppedValue X τ` in part 1. In part 2 it is the variable equal to
`X_∞` on `{τ = ∞}` and to `stoppedValue X τ` elsewhere, the limit `X_∞` is a measurable almost
sure limit of `X_n`, and `F_τ` is `martPast ℱ τ hτ`. -/
@[book "prop:mconv-ui-stopping"]
theorem mconv_ui_stopping [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} (hX : IsMart ℱ P X) {τ : Ω → WithTop ℕ} (hτ : IsMartStoppingTime ℱ τ) :
    ((∀ᵐ ω ∂P, τ ω ≠ ⊤) → UniformIntegrable (stoppedProcess X τ) 1 P →
      Integrable (stoppedValue X τ) P ∧ ∫ ω, stoppedValue X τ ω ∂P = ∫ ω, X 0 ω ∂P) ∧
    (UniformIntegrable X 1 P → ∀ Xinf : Ω → ℝ, Measurable Xinf →
      (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω))) →
      (fun ω => if τ ω = ⊤ then Xinf ω else stoppedValue X τ ω) =ᵐ[P]
        P[Xinf | martPast ℱ τ hτ]) :=
  ⟨fun hfin hui => mconv_ui_stopping_one hX hτ hfin hui,
    fun hui _ hXm hlim => mconv_ui_stopping_two hX hui hXm hlim hτ⟩

end UniformIntegrability

section Levy

/-- **Theorem (Lévy's upward theorem).** Let `X` be integrable, let `(F_n)` be a filtration, and
let `F_∞ = σ(⋃_n F_n)`. Then `E[X | F_n] → E[X | F_∞]` almost surely and in `L¹`.

In Lean: `F_∞` is `martFInfty ℱ`. By Mathlib's `tendsto_ae_condExp` and
`tendsto_eLpNorm_condExp`, which need no integrability: when `X` is not integrable each
conditional expectation is `0`. -/
@[book "thm:mconv-levy-upward"]
theorem mconv_levy_upward [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) (Y : Ω → ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => (P[Y | ℱ n]) ω) atTop (𝓝 ((P[Y | martFInfty ℱ]) ω))) ∧
      Tendsto (fun n => eLpNorm (P[Y | ℱ n] - P[Y | martFInfty ℱ]) 1 P) atTop (𝓝 0) :=
  ⟨tendsto_ae_condExp Y, tendsto_eLpNorm_condExp Y⟩

/-- **Proposition (Lévy's 0-1 law).** Let `(F_n)` be a filtration and `A ∈ F_∞`. Then
`P(A | F_n) → 1_A` almost surely and in `L¹`.

In Lean: `P(A | F_n)` is `P⟦A | ℱ n⟧`, the conditional expectation of the indicator of `A`. -/
@[book "prop:mconv-levy-01"]
theorem mconv_levy_01 [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {A : Set Ω}
    (hA : MeasurableSet[martFInfty ℱ] A) :
    (∀ᵐ ω ∂P, Tendsto (fun n => (P⟦A | ℱ n⟧) ω) atTop
        (𝓝 (A.indicator (fun _ => (1 : ℝ)) ω))) ∧
      Tendsto (fun n => eLpNorm (P⟦A | ℱ n⟧ - A.indicator (fun _ => (1 : ℝ))) 1 P) atTop
        (𝓝 0) := by
  have hle : martFInfty ℱ ≤ mΩ := iSup_le ℱ.le
  have hInt : Integrable (A.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hle A hA)
  have hsm : StronglyMeasurable[⨆ n, ℱ n] (A.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hA
  exact ⟨hInt.tendsto_ae_condExp hsm, hInt.tendsto_eLpNorm_condExp hsm⟩

/-- **Proposition (Kolmogorov's 0-1 law by martingales).** Let `X_1, X_2, …` be independent and
let `A` be a tail event. Then `P(A)` is `0` or `1`.

In Lean: the sequence is indexed from `0`, and the tail σ-algebra is `indepTail X` of Chapter 3.
The proof is Mathlib's `measure_zero_or_one_of_measurableSet_limsup_atTop`. -/
@[book "prop:mconv-kolmogorov-01"]
theorem mconv_kolmogorov_01 [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {X : ℕ → Ω → β} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P) {A : Set Ω}
    (hA : MeasurableSet[indepTail X] A) : P A = 0 ∨ P A = 1 := by
  unfold indepTail at hA
  rw [indepTailOf_eq_limsup] at hA
  exact measure_zero_or_one_of_measurableSet_limsup_atTop (fun n => (hX n).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) hA

end Levy

section Backward

/-- **Definition (backward martingale).** Let `G_0 ⊇ G_1 ⊇ G_2 ⊇ ⋯` be σ-algebras, and let
`G_∞ = ⋂_n G_n`. A sequence `(X_n)_{n ≥ 0}` of integrable variables is a backward martingale if
each `X_n` is `G_n`-measurable and `E[X_n | G_{n+1}] = X_{n+1}` for each `n ≥ 0`.

In Lean: `IsMconvBackward 𝒢 P X`, for sub-σ-algebras `𝒢 n` of the σ-algebra of `Ω`, and
`G_∞` is `mconvGInfty 𝒢`. -/
@[book "def:mconv-backward"]
def IsMconvBackward (𝒢 : ℕ → MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  Antitone 𝒢 ∧ (∀ n, 𝒢 n ≤ mΩ) ∧ (∀ n, Measurable[𝒢 n] (X n)) ∧ (∀ n, Integrable (X n) P) ∧
    ∀ n, P[X n | 𝒢 (n + 1)] =ᵐ[P] X (n + 1)

@[book "def:mconv-backward", instance_reducible]
def mconvGInfty (𝒢 : ℕ → MeasurableSpace Ω) : MeasurableSpace Ω := ⨅ n, 𝒢 n

/-- **Proposition (the strong law by backward martingales).** Let `X_1, X_2, …` be i.i.d. and
integrable, with the mean `μ`, and `S_n = X_1 + ⋯ + X_n`. Then `S_n / n → μ` almost surely and
in `L¹`.

In Lean: the sequence is indexed from `0`, so `S_n` is `∑_{i < n} X i`, and `μ` is `E[X_0]`.
The proof is Mathlib's strong law, `strong_law_ae` and `strong_law_Lp`, and not the proof by
backward martingales. -/
@[book "prop:mconv-slln"]
theorem mconv_slln [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) P)
    (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 P[X 0])) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => (∑ i ∈ Finset.range n, X i ω) / n - P[X 0]) 1 P)
        atTop (𝓝 0) := by
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun i j hij => hind.indepFun hij
  refine ⟨?_, ?_⟩
  · filter_upwards [strong_law_ae X hint hpair hid] with ω hω
    simpa only [smul_eq_mul, inv_mul_eq_div] using hω
  · simpa only [smul_eq_mul, inv_mul_eq_div] using
      strong_law_Lp le_rfl ENNReal.one_ne_top X (memLp_one_iff_integrable.2 hint) hpair hid

end Backward

end Math3.P3
