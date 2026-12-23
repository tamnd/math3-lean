/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.CondVar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Math3.P2.Ch02SamplingLaws
import Math3.P2.Ch04MaximumLikelihood
import Math3.P2.Ch05IntervalEstimation

/-!
# P2 Chapter 6: hypothesis tests

This module states and proves results of Chapter 6 of the volume P2.

* Hypotheses, tests with a rejection region, the size, the level and the power function.
* P-values and randomized tests.
* The lemma of Neyman and Pearson: a likelihood ratio test is most powerful.
* Uniformly most powerful tests and families with a monotone likelihood ratio.
* The likelihood ratio statistic.
* The duality between tests and confidence sets.
* The family-wise error rate, and Holm's procedure.
* The one-sample and two-sample `t` tests, and the `t` test as a likelihood ratio test.
* The power of the one-sided `z` test, and the law of p-values under the null.
* The theorem of Karlin and Rubin, and the lack of a uniformly most powerful test against a
  two-sided alternative.

Not stated here: the theorem of Wilks, Pearson's statistic and its degrees of freedom, and the test
of independence.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Hypotheses and tests -/

/-- A **statistical hypothesis** is a statement that the true parameter lies in a given subset
of `Θ`. A test compares two hypotheses on disjoint sets `Θ_0` and `Θ_1` with
`Θ_0 ∪ Θ_1 = Θ`: `H_0 : θ ∈ Θ_0` and `H_1 : θ ∈ Θ_1`. The **null hypothesis** `H_0` is the
hypothesis that the test may reject. The **alternative hypothesis** `H_1` is the hypothesis that
the test accepts when it rejects `H_0`. A hypothesis is simple when its set has one point, and
composite otherwise.

In Lean: the pair of sets `Θ_0` and `Θ_1`. -/
@[book "def:hyt-hypotheses"]
structure HytHypotheses (Θ : Type*) where
  /-- The set `Θ_0` of the null hypothesis. -/
  null : Set Θ
  /-- The set `Θ_1` of the alternative hypothesis. -/
  alt : Set Θ
  disjoint : Disjoint null alt
  cover : null ∪ alt = Set.univ

/-- A hypothesis on the set `s` is **simple** when `s` has one point. -/
@[book "def:hyt-hypotheses"]
def HytSimple {Θ : Type*} (s : Set Θ) : Prop := ∃ θ, s = {θ}

/-- A **test statistic** is a statistic `T = T(X)` chosen to measure how far the data lie from
`H_0`. A test rejects `H_0` when `T` falls in a set `R`, the **rejection region**, fixed before
the data are seen. When large values of `T` speak against `H_0`, the region has the form
`R = {t : t > c}`, and `c` is the critical value. The test is the function `φ(x) = 1` if
`T(x) ∈ R` and `φ(x) = 0` otherwise. -/
@[book "def:hyt-test"]
def hytTest {𝒳 : Type*} (T : 𝒳 → ℝ) (R : Set ℝ) : 𝒳 → ℝ :=
  (T ⁻¹' R).indicator 1

section Power

variable {Θ 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The **power function** of a test with the rejection region `R` is
`β(θ) = P_θ(T ∈ R)`, `θ ∈ Θ`. -/
@[book "def:hyt-power-function"]
def hytPower (P : PestModel Θ 𝒳) (T : 𝒳 → ℝ) (R : Set ℝ) (θ : Θ) : ℝ :=
  (P θ).real (T ⁻¹' R)

/-- The **size** of a test with the rejection region `R` is the largest chance of a type I
error, `α* = sup_{θ ∈ Θ_0} P_θ(T ∈ R)`. A test has the **significance level** `α` when its size
is at most `α`. -/
@[book "def:hyt-size"]
def hytSize (P : PestModel Θ 𝒳) (Θ₀ : Set Θ) (T : 𝒳 → ℝ) (R : Set ℝ) : ℝ :=
  ⨆ θ : Θ₀, hytPower P T R θ

/-- The test has the level `α` when its size is at most `α`. -/
@[book "def:hyt-size"]
def HytLevel (P : PestModel Θ 𝒳) (Θ₀ : Set Θ) (T : 𝒳 → ℝ) (R : Set ℝ) (α : ℝ) : Prop :=
  hytSize P Θ₀ T R ≤ α

/-- A test with a nonempty null set has the level `α` exactly when `P_θ(T ∈ R) ≤ α` for
every `θ ∈ Θ_0`. -/
theorem hyt_level_iff (P : PestModel Θ 𝒳) {Θ₀ : Set Θ}
    [Nonempty Θ₀] (T : 𝒳 → ℝ) (R : Set ℝ) (α : ℝ) (hb : ∀ θ ∈ Θ₀, hytPower P T R θ ≤ 1) :
    HytLevel P Θ₀ T R α ↔ ∀ θ ∈ Θ₀, hytPower P T R θ ≤ α := by
  have hbdd : BddAbove (Set.range fun θ : Θ₀ => hytPower P T R θ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact hb θ θ.2
  rw [HytLevel, hytSize, ciSup_le_iff hbdd]
  exact ⟨fun h θ hθ => h ⟨θ, hθ⟩, fun h θ => h θ θ.2⟩

/-- Let `t` be the observed value of `T`. The **p-value** of the data is
`p(t) = sup_{θ ∈ Θ_0} P_θ(T ≥ t)`. For a simple null `Θ_0 = {θ_0}`, it is the chance under
`H_0` of a value of `T` at least as extreme as the one observed. -/
@[book "def:hyt-p-value"]
def hytPValue (P : PestModel Θ 𝒳) (Θ₀ : Set Θ) (T : 𝒳 → ℝ) (t : ℝ) : ℝ :=
  ⨆ θ : Θ₀, (P θ).real {x | t ≤ T x}

/-- A **randomized test** is a function `φ` from the sample space to `[0, 1]`. On the data
`x`, it rejects `H_0` with probability `φ(x)`, by an independent draw. Its power function is
`β(θ) = E_θ φ(X)`, and its size is the supremum of `β` over `Θ_0`. -/
@[book "def:hyt-randomized"]
def HytRandomized (φ : 𝒳 → ℝ) : Prop := ∀ x, φ x ∈ Set.Icc 0 1

/-- The power function `β(θ) = E_θ φ(X)` of a randomized test. -/
@[book "def:hyt-randomized"]
def hytRPower (P : PestModel Θ 𝒳) (φ : 𝒳 → ℝ) (θ : Θ) : ℝ := ∫ x, φ x ∂P θ

/-- Let `φ` be a test of the level `α` for `H_0 : θ ∈ Θ_0`. The test `φ` is a **uniformly most
powerful test** of the level `α` when `E_θ φ(X) ≥ E_θ ψ(X)` for every `θ ∈ Θ_1` and every test
`ψ` of the level `α`.

In Lean: the tests are measurable randomized tests, and the level `α` means `E_θ φ(X) ≤ α` for
every `θ ∈ Θ_0`. -/
@[book "def:hyt-ump"]
def HytUmp (P : PestModel Θ 𝒳) (H : HytHypotheses Θ) (α : ℝ) (φ : 𝒳 → ℝ) : Prop :=
  (Measurable φ ∧ HytRandomized φ) ∧ (∀ θ ∈ H.null, hytRPower P φ θ ≤ α) ∧
    ∀ ψ : 𝒳 → ℝ, Measurable ψ → HytRandomized ψ → (∀ θ ∈ H.null, hytRPower P ψ θ ≤ α) →
      ∀ θ ∈ H.alt, hytRPower P ψ θ ≤ hytRPower P φ θ

end Power

/-! ### The lemma of Neyman and Pearson -/

/-- Let `0 < α < 1`, and let `L(x) = f_1(x)/f_0(x)`, with `L(x) = ∞` where
`f_0(x) = 0 < f_1(x)`.

1. There are `k ≥ 0` and `γ ∈ [0, 1]` such that the test `φ*` with `φ*(x) = 1` if `L(x) > k`,
`φ*(x) = γ` if `L(x) = k` and `φ*(x) = 0` if `L(x) < k` has the size `E_0 φ*(X) = α`.
2. Let `φ*` be any test with the size `α` such that, for some `k ≥ 0`, `φ* = 1` where
`f_1 > k f_0` and `φ* = 0` where `f_1 < k f_0`. Then `E_1 φ*(X) ≥ E_1 φ(X)` for every test `φ`
with `E_0 φ(X) ≤ α`.

In Lean: part 2, with the densities `f_0` and `f_1` for a measure `ν`, so that
`E_i φ(X) = ∫ φ f_i dν`.

Partial: Part 1, that there is a test of this form with the size `α`, is left out. -/
@[book "thm:hyt-neyman-pearson"]
theorem hyt_neyman_pearson {𝒳 : Type*} [MeasurableSpace 𝒳] {ν : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {k α : ℝ} (hk : 0 ≤ k) {φs φ : 𝒳 → ℝ} (hφ : HytRandomized φ)
    (hhigh : ∀ x, k * f₀ x < f₁ x → φs x = 1) (hlow : ∀ x, f₁ x < k * f₀ x → φs x = 0)
    (hs1 : Integrable (fun x => φs x * f₁ x) ν) (hs0 : Integrable (fun x => φs x * f₀ x) ν)
    (h1 : Integrable (fun x => φ x * f₁ x) ν) (h0 : Integrable (fun x => φ x * f₀ x) ν)
    (hsize : ∫ x, φs x * f₀ x ∂ν = α) (hlevel : ∫ x, φ x * f₀ x ∂ν ≤ α) :
    ∫ x, φ x * f₁ x ∂ν ≤ ∫ x, φs x * f₁ x ∂ν := by
  have hpt : ∀ x, 0 ≤ (φs x - φ x) * (f₁ x - k * f₀ x) := by
    intro x
    rcases lt_trichotomy (f₁ x) (k * f₀ x) with h | h | h
    · rw [hlow x h]
      nlinarith [(hφ x).1]
    · rw [h, sub_self, mul_zero]
    · rw [hhigh x h]
      nlinarith [(hφ x).2]
  have hint : 0 ≤ ∫ x, (φs x - φ x) * (f₁ x - k * f₀ x) ∂ν := integral_nonneg hpt
  have e : (fun x => (φs x - φ x) * (f₁ x - k * f₀ x)) =
      fun x => (φs x * f₁ x - φ x * f₁ x) - k * (φs x * f₀ x - φ x * f₀ x) := by
    funext x
    ring
  have i1 : Integrable (fun x => φs x * f₁ x - φ x * f₁ x) ν := hs1.sub h1
  have i0 : Integrable (fun x => k * (φs x * f₀ x - φ x * f₀ x)) ν := (hs0.sub h0).const_mul k
  rw [e, integral_sub i1 i0, integral_const_mul,
    integral_sub hs1 h1, integral_sub hs0 h0, hsize] at hint
  nlinarith [mul_nonneg hk (sub_nonneg.2 hlevel)]

/-! ### Monotone likelihood ratios and the likelihood ratio statistic -/

/-- Let `Θ ⊆ ℝ`. The family `{f_θ : θ ∈ Θ}` has a **monotone likelihood ratio** in the
statistic `T` when, for all `θ < θ'`, there is a nondecreasing function `g` with values in
`[0, ∞]` such that `f_{θ'}(x)/f_θ(x) = g(T(x))` for every `x` at which `f_θ(x)` and `f_{θ'}(x)`
are not both `0`.

In Lean: the ratio is taken in `[0, ∞]`, where `a/0 = ∞` for `a > 0`. -/
@[book "def:hyt-mlr"]
def HytMlr {𝒳 : Type*} (f : ℝ → 𝒳 → ℝ≥0∞) (T : 𝒳 → ℝ) : Prop :=
  ∀ θ θ', θ < θ' → ∃ g : ℝ → ℝ≥0∞, Monotone g ∧
    ∀ x, (f θ x ≠ 0 ∨ f θ' x ≠ 0) → f θ' x / f θ x = g (T x)

/-- Let `L_n` be the likelihood of the data. The likelihood ratio statistic for
`H_0 : θ ∈ Θ_0` is `Λ_n = sup_{θ ∈ Θ_0} L_n(θ) / sup_{θ ∈ Θ} L_n(θ)`. The **likelihood ratio
test** rejects `H_0` when `Λ_n` is small, that is, when `-2 ln Λ_n` is larger than a critical
value.

In Lean: the statistic `Λ_n` for the likelihood `L`. -/
@[book "def:hyt-lrt"]
def hytLrStat {Θ : Type*} (L : Θ → ℝ) (Θ₀ : Set Θ) : ℝ :=
  (⨆ θ : Θ₀, L θ) / ⨆ θ, L θ

/-! ### Tests and confidence sets -/

section Duality

variable {Θ 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- 1. For each `θ_0 ∈ Θ`, let `A(θ_0)` be the acceptance region of a test of the level `α` of
`H_0 : θ = θ_0`. Then `C(x) = {θ_0 ∈ Θ : x ∈ A(θ_0)}` is a confidence set with the level
`1 - α`.
2. Let `C(X)` be a confidence set with the level `1 - α`. For each `θ_0`, the test that rejects
`H_0 : θ = θ_0` when `θ_0 ∉ C(X)` has the level `α`.

In Lean: part 1. The test of `H_0 : θ = θ_0` has the level `α` when
`P_{θ_0}(X ∉ A(θ_0)) ≤ α`. -/
@[book "thm:hyt-duality"]
theorem hyt_duality_confidence (P : PestModel Θ 𝒳) [∀ θ, IsProbabilityMeasure (P θ)]
    {A : Θ → Set 𝒳} (hA : ∀ θ, MeasurableSet (A θ)) {α : ℝ}
    (hlev : ∀ θ, (P θ).real (A θ)ᶜ ≤ α) :
    CintConfidenceSet P (fun x => {θ | x ∈ A θ}) α := by
  intro θ
  have h := hlev θ
  rw [probReal_compl_eq_one_sub (hA θ)] at h
  change 1 - α ≤ (P θ).real (A θ)
  linarith

/-- 1. For each `θ_0 ∈ Θ`, let `A(θ_0)` be the acceptance region of a test of the level `α` of
`H_0 : θ = θ_0`. Then `C(x) = {θ_0 ∈ Θ : x ∈ A(θ_0)}` is a confidence set with the level
`1 - α`.
2. Let `C(X)` be a confidence set with the level `1 - α`. For each `θ_0`, the test that rejects
`H_0 : θ = θ_0` when `θ_0 ∉ C(X)` has the level `α`.

In Lean: part 2, for confidence sets with measurable events `θ_0 ∈ C(X)`. -/
@[book "thm:hyt-duality"]
theorem hyt_duality_test (P : PestModel Θ 𝒳) [∀ θ, IsProbabilityMeasure (P θ)]
    {C : 𝒳 → Set Θ} (hC : ∀ θ, MeasurableSet {x | θ ∈ C x}) {α : ℝ}
    (h : CintConfidenceSet P C α) (θ₀ : Θ) :
    (P θ₀).real {x | θ₀ ∉ C x} ≤ α := by
  have e : {x | θ₀ ∉ C x} = {x | θ₀ ∈ C x}ᶜ := rfl
  rw [e, probReal_compl_eq_one_sub (hC θ₀)]
  linarith [h θ₀]

end Duality

/-! ### Multiple tests -/

/-- For tests of `m` null hypotheses `H_1, ..., H_m`, the **family-wise error rate** is the
chance that at least one true null is rejected. A procedure controls it at the level `α` when
this chance is at most `α`, whatever the set of true nulls.

In Lean: `rej i` is the event that `H_i` is rejected, and `S` is the set of true nulls. -/
@[book "def:hyt-fwer"]
def hytFwer {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) (rej : Fin m → Set Ω)
    (S : Finset (Fin m)) : ℝ :=
  μ.real (⋃ i ∈ S, rej i)

/-- A procedure controls the family-wise error rate at the level `α`: for every set `S` of true
nulls, under every law `P S` that makes the nulls in `S` true, the rate is at most `α`. -/
@[book "def:hyt-fwer"]
def HytControlsFwer {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Finset (Fin m) → Set (Measure Ω))
    (rej : Fin m → Set Ω) (α : ℝ) : Prop :=
  ∀ S, ∀ μ ∈ P S, hytFwer μ rej S ≤ α

section

open scoped NNReal

/-! ### The `t` tests -/

section TTests

open Finset Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A symmetric law `G` with `G((q, ∞)) = α/2` gives the measure `α` to `|x| > q`. -/
theorem hyt_symm_tail {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG : G.map (fun x => -x) = G) {q α : ℝ} (hα : α < 1) (hq : G.real (Set.Ioi q) = α / 2) :
    G.real {x | q < |x|} = α := by
  have h1 := (sdist_symm_Icc hG hα hq).2
  have h2 : {x | q < |x|} = (Set.Icc (-q) q)ᶜ := by
    ext x
    rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
    rfl
  rw [h2, probReal_compl_eq_one_sub measurableSet_Icc, h1, sub_sub_cancel]

/-- The normal model for a sample of `n` values, with the parameters `μ` and `σ > 0`. -/
def hytNormalModel (n : ℕ) : PestModel (ℝ × {σ : ℝ≥0 // σ ≠ 0}) (Fin n → ℝ) :=
  fun θ => Measure.pi fun _ => gaussianReal θ.1 ((θ.2 : ℝ≥0) ^ 2)

/-- The statistic `T = √n (X̄_n - μ_0) / S_n` of the one-sample `t` test. -/
def hytTStat {n : ℕ} (μ₀ : ℝ) (x : Fin n → ℝ) : ℝ := √n * (descMean x - μ₀) / descSampleSd x

theorem measurable_hytTStat {n : ℕ} (μ₀ : ℝ) :
    Measurable (hytTStat μ₀ : (Fin n → ℝ) → ℝ) := by
  unfold hytTStat descSampleSd descSampleVar descMean
  fun_prop

theorem hyt_t_stat_law {n : ℕ} (hn : 2 ≤ n) (θ : ℝ × {σ : ℝ≥0 // σ ≠ 0}) :
    (hytNormalModel n θ).map (hytTStat θ.1) = sdistT (n - 1) :=
  sdist_t_normal_sample hn θ.2.2 (sdist_pi_sample n _)

/-- A test whose power is at most `α` on the null set, with the value `α` at one point, has the
size `α`. -/
theorem hyt_size_eq {Θ 𝒳 : Type*} [MeasurableSpace 𝒳] {M : PestModel Θ 𝒳} {Θ₀ : Set Θ}
    {T : 𝒳 → ℝ} {R : Set ℝ} {α : ℝ} (h : ∀ θ ∈ Θ₀, hytPower M T R θ ≤ α) {θ₀ : Θ}
    (h0 : θ₀ ∈ Θ₀) (h1 : hytPower M T R θ₀ = α) : hytSize M Θ₀ T R = α := by
  have : Nonempty Θ₀ := ⟨⟨θ₀, h0⟩⟩
  refine le_antisymm (ciSup_le fun θ => h θ θ.2) ?_
  rw [← h1]
  refine le_ciSup (f := fun θ : Θ₀ => hytPower M T R θ) ⟨α, ?_⟩ ⟨θ₀, h0⟩
  rintro _ ⟨θ, rfl⟩
  exact h θ θ.2

/-- Let `X_1, ..., X_n` be an i.i.d. sample from `N(μ, σ²)` with `n ≥ 2`, and let
`T = √n (X̄_n - μ_0) / S_n`. The test that rejects `H_0 : μ = μ_0` when `|T| > t_{n-1, α/2}` has
the size `α`, for every `σ`. So does the test of `H_0 : μ ≤ μ_0` that rejects when
`T > t_{n-1, α}`.

In Lean: `t` and `t'` are numbers with `P(U > t) = α/2` and `P(U > t') = α` for
`U ∼ t(n - 1)`. The first part says that the chance of a rejection is `α` for every `σ`. -/
@[book "prop:hyt-t-test"]
theorem hyt_t_test {n : ℕ} (hn : 2 ≤ n) (μ₀ : ℝ) {t t' α : ℝ} (hα : α < 1)
    (ht : (sdistT (n - 1)).real (Set.Ioi t) = α / 2)
    (ht' : (sdistT (n - 1)).real (Set.Ioi t') = α) :
    (∀ θ : ℝ × {σ : ℝ≥0 // σ ≠ 0}, θ.1 = μ₀ →
      hytPower (hytNormalModel n) (fun x => |hytTStat μ₀ x|) (Set.Ioi t) θ = α) ∧
    hytSize (hytNormalModel n) {θ | θ.1 = μ₀} (fun x => |hytTStat μ₀ x|) (Set.Ioi t) = α ∧
    hytSize (hytNormalModel n) {θ | θ.1 ≤ μ₀} (hytTStat μ₀) (Set.Ioi t') = α := by
  have h1 : ∀ θ : ℝ × {σ : ℝ≥0 // σ ≠ 0}, θ.1 = μ₀ →
      hytPower (hytNormalModel n) (fun x => |hytTStat μ₀ x|) (Set.Ioi t) θ = α := by
    rintro ⟨μ, σ⟩ rfl
    have hs : MeasurableSet {x : ℝ | t < |x|} := measurableSet_lt measurable_const (by fun_prop)
    have h2 := hyt_symm_tail (sdistT_map_neg (n - 1)) hα ht
    rw [← hyt_t_stat_law hn (μ, σ), map_measureReal_apply (measurable_hytTStat _) hs] at h2
    exact h2
  have h3 : ∀ θ : ℝ × {σ : ℝ≥0 // σ ≠ 0},
      (hytNormalModel n θ).real (hytTStat θ.1 ⁻¹' Set.Ioi t') = α := fun θ => by
    rw [← map_measureReal_apply (measurable_hytTStat _) measurableSet_Ioi, hyt_t_stat_law hn, ht']
  refine ⟨h1, hyt_size_eq (fun θ hθ => (h1 θ hθ).le) (θ₀ := (μ₀, ⟨1, one_ne_zero⟩)) rfl
    (h1 _ rfl), hyt_size_eq (fun θ hθ => ?_) (θ₀ := (μ₀, ⟨1, one_ne_zero⟩)) (le_refl μ₀)
    (h3 (μ₀, ⟨1, one_ne_zero⟩))⟩
  have : IsProbabilityMeasure (hytNormalModel n θ) := by
    unfold hytNormalModel
    infer_instance
  rw [← h3 θ]
  refine measureReal_mono fun x hx => ?_
  have hx' : t' < hytTStat μ₀ x := hx
  refine lt_of_lt_of_le hx' ?_
  have h4 : θ.1 ≤ μ₀ := hθ
  have h5 : descMean x - μ₀ ≤ descMean x - θ.1 := sub_le_sub_left h4 _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- Let `X_1, ..., X_m` and `Y_1, ..., Y_n` be independent samples from `N(μ_1, σ²)` and
`N(μ_2, σ²)`, with `m, n ≥ 2`, and let `S_p²` be the pooled variance. Under `H_0 : μ_1 = μ_2`,
the statistic `T = (X̄ - Ȳ) / (S_p √(1/m + 1/n))` has the law `t(m + n - 2)`. The test that
rejects when `|T| > t_{m+n-2, α/2}` has the size `α`.

In Lean: `S_p² = ((m - 1) S_X² + (n - 1) S_Y²) / (m + n - 2)`, and `t` is a number with
`P(U > t) = α/2` for `U ∼ t(m + n - 2)`. The chance of a rejection is `α` for every value `μ`
of the two equal means and every `σ > 0`. -/
@[book "prop:hyt-two-sample"]
theorem hyt_two_sample {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {X : Fin m → Ω → ℝ}
    {Y : Fin n → Ω → ℝ} {μ : ℝ} {σ : ℝ≥0} (hσ : σ ≠ 0) (hi : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (lX : ∀ i, P.map (X i) = gaussianReal μ (σ ^ 2))
    (lY : ∀ j, P.map (Y j) = gaussianReal μ (σ ^ 2)) {t α : ℝ} (hα : α < 1)
    (ht : (sdistT (m + n - 2)).real (Set.Ioi t) = α / 2) {T : Ω → ℝ}
    (hT : ∀ ω, T ω = ((descMean fun i => X i ω) - descMean fun j => Y j ω) /
      (√(((m - 1 : ℕ) * (descSampleVar fun i => X i ω) +
        (n - 1 : ℕ) * (descSampleVar fun j => Y j ω)) / (m + n - 2 : ℕ)) *
        √(1 / m + 1 / n))) :
    P.map T = sdistT (m + n - 2) ∧ P.real {ω | t < |T ω|} = α := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hr : m - 1 + (n - 1) = m + n - 2 := by omega
  obtain ⟨Z, A, c, h, h1, h2, h3, h4, h5, h6, h7⟩ :=
    sdist_two_sample (by omega) (by omega) hσ hi hX hY lX lY
  rw [hr] at h3
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hs : 0 < √(1 / m + 1 / n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hl : P.map T = sdistT (m + n - 2) := by
    refine Eq.trans ?_ (h.t_law h1 h2 h3 h4 hs h5)
    congr 1
    funext ω
    rw [hT, h6, h7, sub_self, zero_add, mul_div_assoc ((σ : ℝ) ^ 2),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ'.le, mul_assoc (σ : ℝ),
      mul_div_mul_left _ _ hσ'.ne', div_div, mul_comm (√(1 / m + 1 / n : ℝ))]
  refine ⟨hl, ?_⟩
  have hTm : Measurable T := by
    have e : T = fun ω => _ := funext hT
    rw [e]
    unfold descSampleVar descMean
    fun_prop
  have hs' : MeasurableSet {x : ℝ | t < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have h8 := hyt_symm_tail (sdistT_map_neg (m + n - 2)) hα ht
  rw [← hl, map_measureReal_apply hTm hs'] at h8
  exact h8

/-- The chance that a standard normal variable is less than `x` is strictly increasing. -/
theorem hyt_gaussian_strictMono : StrictMono fun x => (gaussianReal 0 1).real (Set.Iio x) := by
  intro a b hab
  have h1 : (gaussianReal 0 1).real (Set.Iio b) = (gaussianReal 0 1).real (Set.Iio a) +
      (gaussianReal 0 1).real (Set.Ico a b) := by
    rw [← measureReal_union ?_ measurableSet_Ico, Set.Iio_union_Ico_eq_Iio hab.le]
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx (not_lt.2 hx'.1)
  have h2 : 0 < (gaussianReal 0 1).real (Set.Ico a b) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, measure_lt_top _ _⟩
    have h3 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at h3
    linarith
  change (gaussianReal 0 1).real (Set.Iio a) < (gaussianReal 0 1).real (Set.Iio b)
  linarith

/-- Let `X_1, ..., X_n` be an i.i.d. sample from `N(μ, σ²)` with `σ` known. The test of
`H_0 : μ ≤ μ_0` against `H_1 : μ > μ_0` that rejects when `Z = √n (X̄_n - μ_0) / σ > z_α` has
the power function `β(μ) = Φ(√n d - z_α)`, where `d = (μ - μ_0) / σ`. The function `β` is
increasing, and the test has the size `α`.

In Lean: `z` is a number with `P(U > z) = α` for a standard normal `U`, and
`Φ(x) = P(U < x)`. -/
@[book "prop:hyt-power-normal"]
theorem hyt_power_normal {n : ℕ} (hn : 0 < n) {σ : ℝ≥0} (hσ : σ ≠ 0) (μ₀ : ℝ) {z α : ℝ}
    (hz : (gaussianReal 0 1).real (Set.Ioi z) = α) {M : PestModel ℝ (Fin n → ℝ)}
    (hM : ∀ μ, M μ = Measure.pi fun _ => gaussianReal μ (σ ^ 2)) :
    (∀ μ, hytPower M (fun x => √n * (descMean x - μ₀) / σ) (Set.Ioi z) μ =
      (gaussianReal 0 1).real (Set.Iio (√n * ((μ - μ₀) / σ) - z))) ∧
    StrictMono (hytPower M (fun x => √n * (descMean x - μ₀) / σ) (Set.Ioi z)) ∧
    hytSize M (Set.Iic μ₀) (fun x => √n * (descMean x - μ₀) / σ) (Set.Ioi z) = α := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hneg : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hflip : ∀ a, (gaussianReal 0 1).real (Set.Iio a) =
      (gaussianReal 0 1).real (Set.Ioi (-a)) := by
    intro a
    conv_lhs => rw [← hneg, map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have h1 : ∀ μ, hytPower M (fun x => √n * (descMean x - μ₀) / σ) (Set.Ioi z) μ =
      (gaussianReal 0 1).real (Set.Iio (√n * ((μ - μ₀) / σ) - z)) := by
    intro μ
    have h := sdist_sample_std hσ (sdist_pi_sample n (gaussianReal μ (σ ^ 2)))
    have h2 := h.dot_law fun _ => (√n)⁻¹
    have h3 : (fun _ : Fin n => (√(n : ℝ))⁻¹) ⬝ᵥ (fun _ => (√(n : ℝ))⁻¹) = 1 := by
      have h4 : (√(n : ℝ)) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      rw [dotProduct, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_inv, h4,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')]
    have hm := (h.dot_gauss fun _ => (√n)⁻¹).aemeasurable
    rw [h3, Real.toNNReal_one] at h2
    rw [hflip, ← h2, hytPower, hM, measureReal_def (Measure.map _ _),
      Measure.map_apply_of_aemeasurable hm measurableSet_Ioi, ← measureReal_def]
    congr 1
    ext x
    have h5 : √n * (descMean x - μ₀) / σ =
        √n * ((μ - μ₀) / σ) + (fun _ => (√(n : ℝ))⁻¹) ⬝ᵥ fun i => (x i - μ) / σ := by
      have h6 : (fun _ => (√(n : ℝ))⁻¹) ⬝ᵥ (fun i => (x i - μ) / (σ : ℝ)) =
          √n * descMean fun i => (x i - μ) / (σ : ℝ) := by
        rw [dotProduct, ← mul_sum, ← descMean_mul, ← mul_assoc]
        congr 1
        rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [h6, descMean_affine hn hσ'.ne' μ x]
      field_simp
      ring
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [h5]
    constructor <;> intro h7 <;> linarith
  have h2 : StrictMono (hytPower M (fun x => √n * (descMean x - μ₀) / σ) (Set.Ioi z)) := by
    intro a b hab
    rw [h1, h1]
    refine hyt_gaussian_strictMono (sub_lt_sub_right (mul_lt_mul_of_pos_left ?_ hs) z)
    exact div_lt_div_of_pos_right (by linarith) hσ'
  refine ⟨h1, h2, ?_⟩
  have h3 : hytPower M (fun x => √n * (descMean x - μ₀) / σ) (Set.Ioi z) μ₀ = α := by
    rw [h1, hflip, sub_self, zero_div, mul_zero, zero_sub, neg_neg, hz]
  exact hyt_size_eq (fun μ hμ => (h2.monotone hμ).trans h3.le) (Set.mem_Iic.2 (le_refl μ₀)) h3

end TTests

/-! ### P-values under the null -/

section PValues

open Filter
open scoped Topology

/-- A measurable set `B` of reals such that `ν((-∞, m]) ≤ c` for all `m ∈ B` has `ν(B) ≤ c`. -/
theorem hyt_lower_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {B : Set ℝ}
    (hB : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c) (h : ∀ m ∈ B, ν.real (Set.Iic m) ≤ c) :
    ν.real B ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hKB, hK, hlt⟩ := hB.exists_isCompact_lt_add (measure_ne_top ν B)
    (ENNReal.ofReal_pos.2 hε).ne'
  have h1 : ν.real K ≤ c := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · rwa [measureReal_empty]
    · obtain ⟨m, hm⟩ := hK.exists_isGreatest hne
      exact (measureReal_mono fun x hx => hm.2 hx).trans (h m (hKB hm.1))
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top ν K, ENNReal.ofReal_ne_top⟩) hlt.le
  rw [ENNReal.toReal_add (measure_ne_top ν K) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h2
  change ν.real B ≤ ν.real K + ε at h2
  linarith

/-- A measurable set `B` of reals such that `ν([m, ∞)) ≤ c` for all `m ∈ B` has `ν(B) ≤ c`. -/
theorem hyt_upper_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {B : Set ℝ}
    (hB : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c) (h : ∀ m ∈ B, ν.real (Set.Ici m) ≤ c) :
    ν.real B ≤ c := by
  have e : ∀ m : ℝ, (fun x : ℝ => -x) ⁻¹' Set.Iic m = Set.Ici (-m) := fun m => by
    ext x
    simp
  have hB' : MeasurableSet ((fun x : ℝ => -x) ⁻¹' B) := measurable_neg hB
  have h1 := hyt_lower_le (ν.map fun x => -x) hB' hc fun m hm => by
    rw [map_measureReal_apply measurable_neg measurableSet_Iic, e]
    exact h (-m) hm
  have e2 : (fun x : ℝ => -x) ⁻¹' ((fun x : ℝ => -x) ⁻¹' B) = B := by
    ext x
    change - -x ∈ B ↔ x ∈ B
    rw [neg_neg]
  rwa [map_measureReal_apply measurable_neg hB', e2] at h1

theorem measurableSet_hyt_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) :
    MeasurableSet {t | ν.real (Set.Ici t) ≤ u} := by
  have h : Antitone fun t => ν.real (Set.Ici t) := fun a b hab =>
    measureReal_mono (Set.Ici_subset_Ici.2 hab)
  exact measurableSet_le h.measurable measurable_const

/-- For each `θ ∈ Θ_0` and each `u ∈ [0, 1]`, `P_θ(p(T) ≤ u) ≤ u`. If `Θ_0 = {θ_0}` and `T` has
a continuous distribution function under `θ_0`, then `p(T)` has the uniform law on `[0, 1]`
under `θ_0`.

In Lean: `T` is measurable and each `P_θ` is a probability measure. The distribution function
of `T` is continuous when no value of `T` has a positive chance. The uniform law is given by its
distribution function, `P(p(T) ≤ u) = u` for `u ∈ [0, 1]`. -/
@[book "thm:hyt-p-uniform"]
theorem hyt_p_uniform {Θ 𝒳 : Type*} [MeasurableSpace 𝒳] (P : PestModel Θ 𝒳)
    [∀ θ, IsProbabilityMeasure (P θ)] {T : 𝒳 → ℝ} (hT : Measurable T) :
    (∀ (Θ₀ : Set Θ), ∀ θ ∈ Θ₀, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (P θ).real {x | hytPValue P Θ₀ T (T x) ≤ u} ≤ u) ∧
    ∀ θ₀, (∀ t, P θ₀ {x | T x = t} = 0) → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (P θ₀).real {x | hytPValue P {θ₀} T (T x) ≤ u} = u := by
  have hν : ∀ θ, IsProbabilityMeasure ((P θ).map T) := fun θ => inferInstance
  have hG : ∀ θ t, (P θ).real {x | t ≤ T x} = ((P θ).map T).real (Set.Ici t) := fun θ t =>
    (map_measureReal_apply hT measurableSet_Ici).symm
  have h1 : ∀ (Θ₀ : Set Θ), ∀ θ ∈ Θ₀, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (P θ).real {x | hytPValue P Θ₀ T (T x) ≤ u} ≤ u := by
    intro Θ₀ θ hθ u hu
    refine le_trans ?_ (hyt_upper_le ((P θ).map T) (measurableSet_hyt_tail _ u) hu.1
      fun m hm => hm)
    rw [map_measureReal_apply hT (measurableSet_hyt_tail _ u)]
    refine measureReal_mono fun x hx => ?_
    have h2 : (P θ).real {y | T x ≤ T y} ≤ hytPValue P Θ₀ T (T x) :=
      le_ciSup (f := fun θ : Θ₀ => (P θ).real {y | T x ≤ T y})
        ⟨1, by rintro _ ⟨η, rfl⟩; exact measureReal_le_one⟩ ⟨θ, hθ⟩
    rw [hG] at h2
    exact h2.trans hx
  refine ⟨h1, fun θ₀ h0 u hu => le_antisymm (h1 {θ₀} θ₀ rfl u hu) ?_⟩
  have hB := measurableSet_hyt_tail ((P θ₀).map T) u
  have h2 := hyt_lower_le ((P θ₀).map T) hB.compl (sub_nonneg.2 hu.2) fun m hm => by
    have h3 : u < ((P θ₀).map T).real (Set.Ici m) := not_le.1 hm
    have h4 : ((P θ₀).map T).real {m} = 0 := by
      rw [map_measureReal_apply hT (measurableSet_singleton m), measureReal_def]
      have h5 : P θ₀ (T ⁻¹' {m}) = 0 := h0 m
      rw [h5, ENNReal.toReal_zero]
    have h6 := probReal_compl_eq_one_sub (μ := (P θ₀).map T) (measurableSet_Ici (a := m))
    rw [Set.compl_Ici] at h6
    have h7 : ((P θ₀).map T).real (Set.Iic m) ≤
        ((P θ₀).map T).real (Set.Iio m) + ((P θ₀).map T).real {m} := by
      rw [← Set.Iio_union_right]
      exact measureReal_union_le _ _
    linarith
  rw [probReal_compl_eq_one_sub hB, map_measureReal_apply hT hB] at h2
  have h8 : (P θ₀).real (T ⁻¹' {t | ((P θ₀).map T).real (Set.Ici t) ≤ u}) =
      (P θ₀).real {x | hytPValue P {θ₀} T (T x) ≤ u} := by
    congr 1
    ext x
    have h9 : hytPValue P {θ₀} T (T x) = ((P θ₀).map T).real (Set.Ici (T x)) := by
      rw [← hG]
      exact ciSup_unique (ι := ({θ₀} : Set Θ))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h9]
  linarith

end PValues

/-! ### Holm's procedure -/

section Holm

open Finset

/-- **Holm's procedure** at the level `α`. Sort the p-values,
`p_(1) ≤ p_(2) ≤ ... ≤ p_(m)`. Go through the list from the first one, reject the hypothesis of
`p_(j)` while `p_(j) ≤ α / (m - j + 1)`, and stop at the first failure.

In Lean: `Tuple.sort p` puts the values in order and `j` counts from `0`, so `H_i` is rejected
when each value up to the place of `p_i` passes its threshold `α / (m - j)`. -/
def hytHolm {m : ℕ} (α : ℝ) (p : Fin m → ℝ) : Set (Fin m) :=
  {i | ∀ j ≤ (Tuple.sort p).symm i, p (Tuple.sort p j) ≤ α / (m - (j : ℕ) : ℝ)}

/-- If Holm's procedure rejects a hypothesis of the nonempty set `S`, then some p-value of `S`
is at most `α / #S`. -/
theorem hyt_holm_exists {m : ℕ} {α : ℝ} (hα : 0 ≤ α) {p : Fin m → ℝ} {S : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S) (hr : i ∈ hytHolm α p) : ∃ k ∈ S, p k ≤ α / #S := by
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image (fun k => (Tuple.sort p).symm k) ⟨i, hi⟩
  refine ⟨k, hk, ?_⟩
  have h1 := hr _ (hmin i hi)
  rw [Equiv.apply_symm_apply] at h1
  refine h1.trans ?_
  have h2 : #S + ((Tuple.sort p).symm k : ℕ) ≤ m := by
    have h3 : S.map (Tuple.sort p).symm.toEmbedding ⊆ Finset.Ici ((Tuple.sort p).symm k) := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_map.1 hx
      exact mem_Ici.2 (hmin s hs)
    have h4 := card_le_card h3
    rw [card_map, Fin.card_Ici] at h4
    have h5 := ((Tuple.sort p).symm k).isLt
    omega
  have h3 : (0 : ℝ) < #S := Nat.cast_pos.2 (card_pos.2 ⟨i, hi⟩)
  refine div_le_div_of_nonneg_left hα h3 ?_
  have h4 : ((#S + ((Tuple.sort p).symm k : ℕ) : ℕ) : ℝ) ≤ m := Nat.cast_le.2 h2
  push_cast at h4
  linarith

/-- Let each `p_i` satisfy `P(p_i ≤ u) ≤ u` for all `u ∈ [0, 1]` when `H_i` is true. Then
Holm's procedure controls the family-wise error rate at the level `α`, for any dependence
between the p-values. It rejects every hypothesis that the Bonferroni correction rejects.

In Lean: `0 ≤ α ≤ 1`, and the Bonferroni correction rejects `H_i` when `p_i ≤ α/m`. -/
@[book "prop:hyt-holm"]
theorem hyt_holm {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (p : Fin m → Ω → ℝ) :
    HytControlsFwer (fun S => {μ : Measure Ω | IsProbabilityMeasure μ ∧
      ∀ i ∈ S, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | p i ω ≤ u} ≤ u})
      (fun i => {ω | i ∈ hytHolm α fun i => p i ω}) α ∧
    ∀ ω i, p i ω ≤ α / m → i ∈ hytHolm α fun i => p i ω := by
  constructor
  · rintro S μ ⟨hμ, hp⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa [hytFwer] using hα.1
    have h0 : (0 : ℝ) < #S := Nat.cast_pos.2 (card_pos.2 hS)
    have h1 : (1 : ℝ) ≤ #S := Nat.one_le_cast.2 (card_pos.2 hS)
    have h2 : α / #S ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hα.1 h0.le, (div_le_one h0).2 (hα.2.trans h1)⟩
    have h3 : (⋃ i ∈ S, {ω | i ∈ hytHolm α fun i => p i ω}) ⊆ ⋃ i ∈ S, {ω | p i ω ≤ α / #S} := by
      intro ω hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hω ⊢
      obtain ⟨i, hi, hr⟩ := hω
      exact hyt_holm_exists hα.1 hi hr
    calc hytFwer μ (fun i => {ω | i ∈ hytHolm α fun i => p i ω}) S
        ≤ μ.real (⋃ i ∈ S, {ω | p i ω ≤ α / #S}) :=
          measureReal_mono h3 (measure_ne_top _ _)
      _ ≤ ∑ i ∈ S, μ.real {ω | p i ω ≤ α / #S} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ S, α / #S := sum_le_sum fun i hi => hp i hi _ h2
      _ = α := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ h0.ne']
  · intro ω i hi j hj
    have h1 := Tuple.monotone_sort (fun i => p i ω) hj
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
    refine (h1.trans hi).trans ?_
    have h2 : ((j : ℕ) : ℝ) < m := Nat.cast_lt.2 j.isLt
    exact div_le_div_of_nonneg_left hα.1 (by linarith)
      (by linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)])

end Holm

/-! ### Uniformly most powerful tests -/

section KarlinRubin

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The hypotheses `H_0 : θ ≤ θ_0` and `H_1 : θ > θ_0`. -/
def hytOneSided {Θ : Type*} [LinearOrder Θ] (θ₀ : Θ) : HytHypotheses Θ where
  null := {θ | θ ≤ θ₀}
  alt := {θ | θ₀ < θ}
  disjoint := Set.disjoint_left.2 fun _ h1 h2 => not_lt.2 h1 h2
  cover := Set.eq_univ_of_forall fun θ => le_or_gt θ θ₀

/-- The test `φ*` with `φ*(x) = 1` if `T(x) > c`, `φ*(x) = γ` if `T(x) = c` and `φ*(x) = 0` if
`T(x) < c`. -/
def hytCutTest (T : 𝒳 → ℝ) (c γ : ℝ) (x : 𝒳) : ℝ :=
  if c < T x then 1 else if T x = c then γ else 0

omit [MeasurableSpace 𝒳] in
theorem hyt_cut_randomized (T : 𝒳 → ℝ) (c : ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    HytRandomized (hytCutTest T c γ) := fun x => by
  unfold hytCutTest
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hγ
  · exact ⟨le_rfl, zero_le_one⟩

theorem measurable_hytCutTest {T : 𝒳 → ℝ} (hT : Measurable T) (c γ : ℝ) :
    Measurable (hytCutTest T c γ) :=
  Measurable.ite (measurableSet_lt measurable_const hT) measurable_const
    (Measurable.ite (measurableSet_eq_fun hT measurable_const) measurable_const measurable_const)

theorem hyt_randomized_integrable {ψ : 𝒳 → ℝ} (hm : Measurable ψ) (hψ : HytRandomized ψ)
    (μ : Measure 𝒳) [IsFiniteMeasure μ] : Integrable ψ μ :=
  Integrable.mono' (integrable_const 1) hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hψ x).1]; exact (hψ x).2)

/-- One step of the theorem of Karlin and Rubin, for two laws with the densities `f₀` and `f₁`
and the ratio `f₁/f₀ = g(T)`. -/
theorem hyt_mlr_step {ν P₀ P₁ : Measure 𝒳} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {f₀ f₁ : 𝒳 → ℝ≥0∞} (hm0 : Measurable f₀) (hm1 : Measurable f₁) (hf0 : ∀ x, f₀ x ≠ ∞)
    (hf1 : ∀ x, f₁ x ≠ ∞) (hP0 : P₀ = ν.withDensity f₀) (hP1 : P₁ = ν.withDensity f₁)
    {T : 𝒳 → ℝ} (hT : Measurable T) {c γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ≥0∞}
    (hg : Monotone g) (hgc : g c ≠ ∞)
    (hfg : ∀ x, (f₀ x ≠ 0 ∨ f₁ x ≠ 0) → f₁ x / f₀ x = g (T x))
    {ψ : 𝒳 → ℝ} (hψm : Measurable ψ) (hψ : HytRandomized ψ)
    (h : ∫ x, ψ x ∂P₀ ≤ ∫ x, hytCutTest T c γ x ∂P₀) :
    ∫ x, ψ x ∂P₁ ≤ ∫ x, hytCutTest T c γ x ∂P₁ := by
  have hle : ∀ x, T x ≤ c → f₁ x ≤ g c * f₀ x := fun x hx => by
    by_cases h0 : f₀ x ≠ 0 ∨ f₁ x ≠ 0
    · refine (ENNReal.div_le_iff_le_mul (Or.inr hgc) (Or.inl (hf0 x))).1 ?_
      rw [hfg x h0]
      exact hg hx
    · rw [not_or, not_ne_iff, not_ne_iff] at h0
      rw [h0.2]
      exact zero_le
  have hge : ∀ x, c ≤ T x → g c * f₀ x ≤ f₁ x := fun x hx => by
    by_cases h0 : f₀ x ≠ 0 ∨ f₁ x ≠ 0
    · refine ENNReal.mul_le_of_le_div ?_
      rw [hfg x h0]
      exact hg hx
    · rw [not_or, not_ne_iff, not_ne_iff] at h0
      rw [h0.1, mul_zero]
      exact zero_le
  have hr : ∀ x, (g c * f₀ x).toReal = (g c).toReal * (f₀ x).toReal := fun x =>
    ENNReal.toReal_mul
  have hi : ∀ {f : 𝒳 → ℝ≥0∞} {Q : Measure 𝒳} [IsProbabilityMeasure Q], Measurable f →
      (∀ x, f x ≠ ∞) → Q = ν.withDensity f → ∀ φ : 𝒳 → ℝ, Measurable φ → HytRandomized φ →
      Integrable (fun x => φ x * (f x).toReal) ν ∧
        ∫ x, φ x ∂Q = ∫ x, φ x * (f x).toReal ∂ν := by
    intro f Q _ hm hf hQ φ hφm hφ
    have h1 := hyt_randomized_integrable hφm hφ Q
    have h2 : ∀ᵐ x ∂ν, f x < ∞ := ae_of_all _ fun x => (hf x).lt_top
    rw [hQ] at h1 ⊢
    rw [integrable_withDensity_iff_integrable_smul' hm h2] at h1
    rw [integral_withDensity_eq_integral_toReal_smul hm h2]
    simp only [smul_eq_mul, mul_comm (f _).toReal] at h1 ⊢
    exact ⟨h1, trivial⟩
  have hc := hyt_cut_randomized T c hγ
  have hcm := measurable_hytCutTest hT c γ
  rw [(hi hm0 hf0 hP0 ψ hψm hψ).2, (hi hm0 hf0 hP0 _ hcm hc).2] at h
  rw [(hi hm1 hf1 hP1 ψ hψm hψ).2, (hi hm1 hf1 hP1 _ hcm hc).2]
  refine hyt_neyman_pearson (k := (g c).toReal) ENNReal.toReal_nonneg hψ (fun x hx => ?_)
    (fun x hx => ?_) (hi hm1 hf1 hP1 _ hcm hc).1 (hi hm0 hf0 hP0 _ hcm hc).1
    (hi hm1 hf1 hP1 ψ hψm hψ).1 (hi hm0 hf0 hP0 ψ hψm hψ).1 rfl h
  · have h1 : c < T x := by
      by_contra h2
      refine not_le.2 hx ?_
      rw [← hr]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hgc (hf0 x)) (hle x (not_lt.1 h2))
    rw [hytCutTest, ite_eq_left h1]
  · have h1 : T x < c := by
      by_contra h2
      refine not_le.2 hx ?_
      rw [← hr]
      exact ENNReal.toReal_mono (hf1 x) (hge x (not_lt.1 h2))
    rw [hytCutTest, ite_eq_right (not_lt.2 h1.le), ite_eq_right h1.ne]

/-- Let the family have a monotone likelihood ratio in `T`, and test `H_0 : θ ≤ θ_0` against
`H_1 : θ > θ_0` at the level `α ∈ (0, 1)`. Let `φ*(x) = 1` if `T(x) > c`, `φ*(x) = γ` if
`T(x) = c` and `φ*(x) = 0` if `T(x) < c`, with `c` and `γ` chosen so that `E_{θ_0} φ*(X) = α`.
Assume that the functions `g` of the monotone likelihood ratio are finite at `c`. Then the power
function of `φ*` is nondecreasing, and `φ*` is a UMP test of the level `α`.

In Lean: the parameter set is a set `Θ` of real numbers, and `f θ` is a finite density of `P_θ`
for a measure `ν`. The theorem holds for every real `α`. -/
@[book "thm:hyt-karlin-rubin"]
theorem hyt_karlin_rubin {Θ : Set ℝ} (P : PestModel Θ 𝒳) [∀ θ, IsProbabilityMeasure (P θ)]
    {ν : Measure 𝒳} {f : Θ → 𝒳 → ℝ≥0∞} (hm : ∀ θ, Measurable (f θ)) (hf : ∀ θ x, f θ x ≠ ∞)
    (hP : ∀ θ, P θ = ν.withDensity (f θ)) {T : 𝒳 → ℝ} (hT : Measurable T) {c γ α : ℝ}
    (hmlr : ∀ θ θ', θ < θ' → ∃ g : ℝ → ℝ≥0∞, Monotone g ∧ g c ≠ ∞ ∧
      ∀ x, (f θ x ≠ 0 ∨ f θ' x ≠ 0) → f θ' x / f θ x = g (T x))
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (θ₀ : Θ) (hα : hytRPower P (hytCutTest T c γ) θ₀ = α) :
    Monotone (hytRPower P (hytCutTest T c γ)) ∧
      HytUmp P (hytOneSided θ₀) α (hytCutTest T c γ) := by
  have hc := hyt_cut_randomized T c hγ
  have hcm := measurable_hytCutTest hT c γ
  have key : ∀ θ θ', θ < θ' → ∀ ψ : 𝒳 → ℝ, Measurable ψ → HytRandomized ψ →
      hytRPower P ψ θ ≤ hytRPower P (hytCutTest T c γ) θ →
      hytRPower P ψ θ' ≤ hytRPower P (hytCutTest T c γ) θ' := by
    intro θ θ' hlt ψ hψm hψ h
    obtain ⟨g, hg, hgc, hfg⟩ := hmlr θ θ' hlt
    exact hyt_mlr_step (hm θ) (hm θ') (hf θ) (hf θ') (hP θ) (hP θ') hT hγ hg hgc hfg hψm hψ h
  have hmono : Monotone (hytRPower P (hytCutTest T c γ)) := by
    intro θ θ' hle
    rcases hle.eq_or_lt with h | h
    · rw [h]
    · have hb : HytRandomized fun _ : 𝒳 => hytRPower P (hytCutTest T c γ) θ := fun _ => by
        refine ⟨integral_nonneg fun x => (hc x).1, ?_⟩
        have h1 := integral_mono (hyt_randomized_integrable hcm hc (P θ)) (integrable_const 1)
          fun x => (hc x).2
        change ∫ x, hytCutTest T c γ x ∂P θ ≤ 1
        simpa using h1
      have h2 := key θ θ' h _ measurable_const hb (by simp [hytRPower])
      simpa [hytRPower] using h2
  refine ⟨hmono, ⟨hcm, hc⟩, fun θ hθ => (hmono hθ).trans hα.le, fun ψ hψm hψ hl θ hθ => ?_⟩
  exact key θ₀ θ hθ ψ hψm hψ ((hl θ₀ (le_refl θ₀)).trans hα.ge)

end KarlinRubin

section TwoSided

open Finset

variable {n : ℕ}

/-- The density `exp(μ y - μ²/2)` of `N(μ, 1)` for the law `N(0, 1)`. -/
def hytShift (μ y : ℝ) : ℝ := Real.exp (μ * y - μ ^ 2 / 2)

theorem hyt_shift_density (μ : ℝ) : MleDensity (gaussianReal 0 1) (hytShift μ) where
  meas := by
    unfold hytShift
    fun_prop
  nonneg _ := (Real.exp_pos _).le
  integral_eq_one := by
    have h1 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) μ
    have h2 : ∫ y, Real.exp (μ * y) ∂gaussianReal 0 1 = Real.exp (μ ^ 2 / 2) := by
      simpa [mgf] using h1
    simp only [hytShift, Real.exp_sub]
    rw [integral_div, h2, div_self (Real.exp_ne_zero _)]

theorem hyt_shift_law (μ : ℝ) : mleLaw (gaussianReal 0 1) (hytShift μ) = gaussianReal μ 1 := by
  have hm : Measurable fun y => ENNReal.ofReal (hytShift μ y) :=
    (hyt_shift_density μ).meas.ennreal_ofReal
  rw [mleLaw, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero μ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) hm]
  congr 1
  funext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal, gaussianPDFReal, hytShift, mul_assoc, ← Real.exp_add]
  congr 3
  simp only [NNReal.coe_one]
  ring

/-- The model of `n` independent variables with the law `N(μ, 1)`. -/
def hytUnitNormal (n : ℕ) : PestModel ℝ (Fin n → ℝ) :=
  fun μ => Measure.pi fun _ => gaussianReal μ 1

instance (μ : ℝ) : IsProbabilityMeasure (hytUnitNormal n μ) := by
  unfold hytUnitNormal
  infer_instance

/-- The means of the model `N(μ, 1)` as means under `μ = 0`. -/
theorem hyt_unit_integral (μ : ℝ) (φ : (Fin n → ℝ) → ℝ) :
    ∫ x, φ x ∂hytUnitNormal n μ = Real.exp (-(n * (μ ^ 2 / 2))) *
      ∫ x, Real.exp (μ * ∑ i, x i) * φ x ∂hytUnitNormal n 0 := by
  have h1 := mle_pi_law (hyt_shift_density μ) n
  have h2 := (hyt_shift_density μ).pi n
  rw [hyt_shift_law] at h1
  have e : ∀ x : Fin n → ℝ, ∏ i, hytShift μ (x i) =
      Real.exp (-(n * (μ ^ 2 / 2))) * Real.exp (μ * ∑ i, x i) := fun x => by
    simp only [hytShift]
    rw [← Real.exp_sum, ← Real.exp_add, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    ring
  rw [hytUnitNormal, h1, mle_integral h2.meas h2.nonneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [e, mul_assoc]

theorem hyt_unit_exp (μ : ℝ) :
    ∫ x, Real.exp (μ * ∑ i, x i) ∂hytUnitNormal n 0 = Real.exp (n * (μ ^ 2 / 2)) ∧
      Integrable (fun x : Fin n → ℝ => Real.exp (μ * ∑ i, x i)) (hytUnitNormal n 0) := by
  have h1 := hyt_unit_integral (n := n) μ fun _ => 1
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
  have h2 : ∫ x, Real.exp (μ * ∑ i, x i) ∂hytUnitNormal n 0 = Real.exp (n * (μ ^ 2 / 2)) := by
    have h3 : ∀ I : ℝ, I = Real.exp (n * (μ ^ 2 / 2)) * (Real.exp (-(n * (μ ^ 2 / 2))) * I) :=
      fun I => by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact (h3 _).trans (by rw [← h1, mul_one])
  refine ⟨h2, ?_⟩
  by_contra h3
  rw [integral_undef h3] at h2
  exact (Real.exp_pos _).ne h2

/-- The hypotheses `H_0 : θ = θ_0` and `H_1 : θ ≠ θ_0`. -/
def hytTwoSided {Θ : Type*} (θ₀ : Θ) : HytHypotheses Θ where
  null := {θ₀}
  alt := {θ₀}ᶜ
  disjoint := disjoint_compl_right
  cover := Set.union_compl_self _

/-- The sign `s/|s|` of `s`, with the value `0` at `0`. -/
def hytSign (s : ℝ) : ℝ := s / |s|

theorem hytSign_abs_le (s : ℝ) : |hytSign s| ≤ 1 := by
  rw [hytSign, abs_div, abs_abs]
  exact div_self_le_one _

theorem hytSign_exp {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    2 * μ * |s| ≤ hytSign s * (Real.exp (μ * s) - Real.exp (-(μ * s))) := by
  have key : ∀ a : ℝ, 0 ≤ a → 2 * a ≤ Real.exp a - Real.exp (-a) := fun a ha => by
    have h := Real.self_le_sinh_iff.2 ha
    rw [Real.sinh_eq] at h
    linarith
  rcases lt_trichotomy s 0 with h | h | h
  · have h1 := key (-(μ * s)) (by nlinarith)
    rw [neg_neg] at h1
    rw [hytSign, abs_of_neg h, div_neg, div_self h.ne]
    linarith
  · simp [hytSign, h]
  · have h1 := key (μ * s) (by positivity)
    rw [hytSign, abs_of_pos h, div_self h.ne']
    linarith

theorem hyt_sign_mean :
    ∫ x : Fin n → ℝ, hytSign (∑ i, x i) ∂hytUnitNormal n 0 = 0 := by
  have h0 : (gaussianReal 0 1).IsNegInvariant := ⟨by
    rw [Measure.neg]
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    exact h⟩
  have h1 : (hytUnitNormal n 0).IsNegInvariant := by
    unfold hytUnitNormal
    infer_instance
  have h2 := integral_neg_eq_self (fun x : Fin n → ℝ => hytSign (∑ i, x i)) (hytUnitNormal n 0)
  have h3 : ∀ x : Fin n → ℝ, hytSign (∑ i, (-x) i) = -hytSign (∑ i, x i) := fun x => by
    simp only [Pi.neg_apply, sum_neg_distrib, hytSign, abs_neg, neg_div]
  simp only [h3, integral_neg] at h2
  linarith

/-- Let `X_1, ..., X_n` be independent with the law `N(μ, 1)`, and let `0 < α < 1`. There is no
UMP test of the level `α` of `H_0 : μ = 0` against `H_1 : μ ≠ 0`.

In Lean: `n ≥ 1`. -/
@[book "prop:hyt-no-two-sided-ump"]
theorem hyt_no_two_sided_ump (hn : 0 < n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬∃ φ, HytUmp (hytUnitNormal n) (hytTwoSided 0) α φ := by
  rintro ⟨φ, ⟨hφm, hφ⟩, hlev, hump⟩
  set Q := hytUnitNormal n 0 with hQ
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ ≤ α ∧ δ ≤ 1 - α :=
    ⟨min α (1 - α), lt_min hα.1 (sub_pos.2 hα.2), min_le_left _ _, min_le_right _ _⟩
  have hSm : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  have hsm : Measurable fun x : Fin n → ℝ => hytSign (∑ i, x i) := by
    unfold hytSign
    fun_prop
  have hsi : Integrable (fun x : Fin n → ℝ => hytSign (∑ i, x i)) Q :=
    Integrable.mono' (integrable_const 1) hsm.aestronglyMeasurable
      (ae_of_all _ fun x => hytSign_abs_le _)
  -- the two tests `α ± δ sign(S)` have the size `α`
  have htest : ∀ ε : ℝ, |ε| = 1 → ∀ μ : ℝ, μ ≠ 0 →
      ∫ x, Real.exp (μ * ∑ i, x i) * (α + ε * δ * hytSign (∑ i, x i)) ∂Q ≤
        ∫ x, Real.exp (μ * ∑ i, x i) * φ x ∂Q := by
    intro ε hε μ hμ
    have hb : ∀ x : Fin n → ℝ, |ε * δ * hytSign (∑ i, x i)| ≤ δ := fun x => by
      rw [abs_mul, abs_mul, hε, one_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (hytSign_abs_le _)
    have h1 := hump (fun x => α + ε * δ * hytSign (∑ i, x i)) (by fun_prop)
      (fun x => ⟨by linarith [(abs_le.1 (hb x)).1], by linarith [(abs_le.1 (hb x)).2]⟩)
      (fun θ hθ => by
        rw [Set.mem_singleton_iff.1 hθ, hytRPower, integral_add (integrable_const _)
          (hsi.const_mul _), integral_const_mul, hyt_sign_mean]
        simp) μ hμ
    rw [hytRPower, hytRPower, hyt_unit_integral, hyt_unit_integral μ φ] at h1
    exact le_of_mul_le_mul_left h1 (Real.exp_pos _)
  have hexp := fun μ : ℝ => (hyt_unit_exp (n := n) μ).2
  have hbd : ∀ (μ : ℝ) (ψ : (Fin n → ℝ) → ℝ) (C : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ C) →
      Integrable (fun x => Real.exp (μ * ∑ i, x i) * ψ x) Q := fun μ ψ C hm hC =>
    Integrable.mono' ((hexp μ).mul_const C) (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le)
  have hφi : Integrable φ Q := hyt_randomized_integrable hφm hφ Q
  have habs : Integrable (fun x : Fin n → ℝ => |∑ i, x i|) Q := by
    refine Integrable.mono' ((hexp 1).add (hexp (-1))) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs, Pi.add_apply, one_mul, neg_one_mul, abs_le]
    have h1 := Real.add_one_le_exp (∑ i, x i)
    have h2 := Real.add_one_le_exp (-∑ i, x i)
    have h3 := Real.exp_pos (∑ i, x i)
    have h4 := Real.exp_pos (-∑ i, x i)
    constructor <;> linarith
  -- the comparison for a small `μ`
  have key : ∀ μ : ℝ, 0 < μ →
      δ * μ * ∫ x : Fin n → ℝ, |∑ i, x i| ∂Q ≤ Real.exp (n * (μ ^ 2 / 2)) - 1 := by
    intro μ hμ
    have h1 := htest 1 abs_one μ hμ.ne'
    have h2 := htest (-1) (by simp) (-μ) (neg_ne_zero.2 hμ.ne')
    have hψ : ∀ ε : ℝ, |ε| = 1 → ∀ x : Fin n → ℝ,
        |α + ε * δ * hytSign (∑ i, x i)| ≤ α + δ := fun ε hε x => by
      refine (abs_add_le _ _).trans (add_le_add (abs_of_pos hα.1).le ?_)
      rw [abs_mul, abs_mul, hε, one_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (hytSign_abs_le _)
    have i1 := hbd μ (fun x => α + 1 * δ * hytSign (∑ i, x i)) (α + δ) (by fun_prop)
      (hψ 1 abs_one)
    have i2 := hbd (-μ) (fun x => α + -1 * δ * hytSign (∑ i, x i)) (α + δ) (by fun_prop)
      (hψ (-1) (by simp))
    have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hφ x).1], (hφ x).2⟩
    have i3 := hbd μ φ 1 hφm hφ1
    have i4 := hbd (-μ) φ 1 hφm hφ1
    have h3 := add_le_add h1 h2
    rw [← integral_add i1 i2, ← integral_add i3 i4] at h3
    have h4 : ∫ x : Fin n → ℝ, (2 * α + 2 * δ * μ * |∑ i, x i|) ∂Q ≤
        ∫ x : Fin n → ℝ, (Real.exp (μ * ∑ i, x i) * (α + 1 * δ * hytSign (∑ i, x i)) +
          Real.exp (-μ * ∑ i, x i) * (α + -1 * δ * hytSign (∑ i, x i))) ∂Q := by
      refine integral_mono ((integrable_const _).add (habs.const_mul _)) (i1.add i2) fun x => ?_
      have h5 := mul_le_mul_of_nonneg_left (hytSign_exp hμ (∑ i, x i)) hδ.le
      have h6 : 2 ≤ Real.exp (μ * ∑ i, x i) + Real.exp (-(μ * ∑ i, x i)) := by
        linarith [Real.add_one_le_exp (μ * ∑ i, x i), Real.add_one_le_exp (-(μ * ∑ i, x i))]
      have h7 := mul_le_mul_of_nonneg_left h6 hα.1.le
      beta_reduce
      rw [neg_mul]
      linarith
    have h5 : ∫ x : Fin n → ℝ, (Real.exp (μ * ∑ i, x i) * φ x +
          Real.exp (-μ * ∑ i, x i) * φ x) ∂Q ≤
        ∫ x : Fin n → ℝ, (2 * φ x +
          (Real.exp (μ * ∑ i, x i) + Real.exp (-μ * ∑ i, x i) - 2)) ∂Q := by
      refine integral_mono (i3.add i4) ((hφi.const_mul 2).add
        (((hexp μ).add (hexp (-μ))).sub (integrable_const 2))) fun x => ?_
      have h6 : 2 ≤ Real.exp (μ * ∑ i, x i) + Real.exp (-μ * ∑ i, x i) := by
        rw [neg_mul]
        linarith [Real.add_one_le_exp (μ * ∑ i, x i), Real.add_one_le_exp (-(μ * ∑ i, x i))]
      have h7 := mul_nonneg (sub_nonneg.2 (hφ x).2) (sub_nonneg.2 h6)
      beta_reduce
      linarith
    have h6 : ∫ x : Fin n → ℝ, (2 * α + 2 * δ * μ * |∑ i, x i|) ∂Q =
        2 * α + 2 * δ * μ * ∫ x : Fin n → ℝ, |∑ i, x i| ∂Q := by
      rw [integral_add (integrable_const _) (habs.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]
    have h7 : ∫ x : Fin n → ℝ, (2 * φ x +
          (Real.exp (μ * ∑ i, x i) + Real.exp (-μ * ∑ i, x i) - 2)) ∂Q =
        2 * ∫ x, φ x ∂Q + (2 * Real.exp (n * (μ ^ 2 / 2)) - 2) := by
      have j1 : Integrable (fun x : Fin n → ℝ => Real.exp (μ * ∑ i, x i)) Q := hexp μ
      have j2 : Integrable (fun x : Fin n → ℝ => Real.exp (-μ * ∑ i, x i)) Q := hexp (-μ)
      have j3 : Integrable (fun x : Fin n → ℝ =>
          Real.exp (μ * ∑ i, x i) + Real.exp (-μ * ∑ i, x i)) Q := j1.add j2
      have j4 : Integrable (fun x : Fin n → ℝ =>
          Real.exp (μ * ∑ i, x i) + Real.exp (-μ * ∑ i, x i) - 2) Q :=
        j3.sub (integrable_const 2)
      rw [integral_add (hφi.const_mul 2) j4, integral_const_mul,
        integral_sub j3 (integrable_const 2), integral_add j1 j2, hQ, (hyt_unit_exp μ).1,
        (hyt_unit_exp (-μ)).1, neg_sq, integral_const, probReal_univ, one_smul]
      ring
    have h8 : ∫ x, φ x ∂Q ≤ α := hlev 0 rfl
    rw [h6] at h4
    rw [h7] at h5
    linarith
  -- the mean of `|S|` is positive
  set M := ∫ x : Fin n → ℝ, |∑ i, x i| ∂Q with hM
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMpos : 0 < M := by
    refine lt_of_le_of_ne (integral_nonneg fun x => abs_nonneg _) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) habs).1 h0.symm
    have h2 : ∫ x : Fin n → ℝ, Real.exp (1 * ∑ i, x i) ∂Q = ∫ _ : Fin n → ℝ, (1 : ℝ) ∂Q := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx
      rw [abs_eq_zero.1 hx, mul_zero, Real.exp_zero]
    rw [hQ, (hyt_unit_exp 1).1] at h2
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
    have h3 := (Real.exp_eq_one_iff _).1 h2
    linarith
  obtain ⟨μ, hμ, hμ1, hμ2⟩ : ∃ μ : ℝ, 0 < μ ∧ n * μ ≤ 1 ∧ n * μ < δ * M := by
    refine ⟨min 1 (δ * M / 2) / n, by positivity, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ (by linarith : (n : ℝ) ≠ 0)]
      exact min_le_left _ _
    · rw [mul_div_cancel₀ _ (by linarith : (n : ℝ) ≠ 0)]
      have : 0 < δ * M := by positivity
      exact (min_le_right _ _).trans_lt (by linarith)
  have h1 := key μ hμ
  have h2 : (0 : ℝ) ≤ n * (μ ^ 2 / 2) := by positivity
  have h3 : (n : ℝ) * (μ ^ 2 / 2) ≤ 1 := by nlinarith
  have h4 := (le_abs_self _).trans (Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, h3⟩))
  rw [abs_of_nonneg h2] at h4
  have h5 : δ * M * μ ≤ n * μ * μ := by linarith
  exact absurd (le_of_mul_le_mul_right h5 hμ) (not_le.2 hμ2)

end TwoSided

/-! ### The `t` test as a likelihood ratio test -/

section TLrt

open Finset

variable {n : ℕ}

/-- The likelihood of the parameters `(μ, σ)` of the normal model for the data `x`. -/
def hytNormalLik (x : Fin n → ℝ) (θ : ℝ × {σ : ℝ≥0 // σ ≠ 0}) : ℝ :=
  mleNormLik x (fun _ => θ.1) ((θ.2 : ℝ≥0) ^ 2)

theorem hyt_t_sigma {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∃ σ : {σ : ℝ≥0 // σ ≠ 0}, ((σ : ℝ≥0) ^ 2) = (r / n).toNNReal := by
  have h1 : 0 < (r / n).toNNReal := Real.toNNReal_pos.2 (by positivity)
  exact ⟨⟨NNReal.sqrt (r / n).toNNReal, (NNReal.sqrt_pos.2 h1).ne'⟩, NNReal.sq_sqrt _⟩

theorem hyt_t_sup (hn : 0 < n) {x : Fin n → ℝ} (hs : 0 < ∑ i, (x i - descMean x) ^ 2) :
    ⨆ θ, hytNormalLik x θ = mleNormMax n (∑ i, (x i - descMean x) ^ 2) := by
  obtain ⟨σ, h1⟩ := hyt_t_sigma hn hs
  have h : ⨆ θ : ℝ × {σ : ℝ≥0 // σ ≠ 0}, mleNormLik x (fun _ => θ.1) ((θ.2 : ℝ≥0) ^ 2) =
      mleNormMax n (∑ i, (x i - descMean x) ^ 2) :=
    mle_norm_sup hn hs (fun θ : ℝ × {σ : ℝ≥0 // σ ≠ 0} => fun _ => θ.1)
      (fun θ => (θ.2 : ℝ≥0) ^ 2) (fun θ => pow_ne_zero 2 θ.2.2)
      (fun θ => (le_add_of_nonneg_right (by positivity)).trans_eq (desc_sq_identity x θ.1).symm)
      (θ₀ := (descMean x, σ)) rfl h1
  exact h

theorem hyt_t_sup_null (hn : 0 < n) {μ₀ : ℝ} {x : Fin n → ℝ} (hs : 0 < ∑ i, (x i - μ₀) ^ 2) :
    ⨆ θ : {θ : ℝ × {σ : ℝ≥0 // σ ≠ 0} | θ.1 = μ₀}, hytNormalLik x θ =
      mleNormMax n (∑ i, (x i - μ₀) ^ 2) := by
  obtain ⟨σ, h1⟩ := hyt_t_sigma hn hs
  have h2 : ∀ θ : {θ : ℝ × {σ : ℝ≥0 // σ ≠ 0} | θ.1 = μ₀},
      hytNormalLik x θ = mleNormLik x (fun _ => μ₀) ((θ.1.2 : ℝ≥0) ^ 2) := fun θ => by
    rw [hytNormalLik, show θ.1.1 = μ₀ from θ.2]
  simp only [h2]
  exact mle_norm_sup hn hs (fun (_ : {θ : ℝ × {σ : ℝ≥0 // σ ≠ 0} | θ.1 = μ₀}) _ => μ₀)
    (fun θ => (θ.1.2 : ℝ≥0) ^ 2) (fun θ => pow_ne_zero 2 θ.1.2.2) (fun _ => le_rfl)
    (θ₀ := ⟨(μ₀, σ), rfl⟩) rfl h1

theorem hyt_t_lrt_aux (hn : 2 ≤ n) (μ₀ : ℝ) {x : Fin n → ℝ} (hx : 0 < descSampleVar x) :
    hytLrStat (hytNormalLik x) {θ | θ.1 = μ₀} =
      ((1 + hytTStat μ₀ x ^ 2 / (n - 1))⁻¹) ^ ((n : ℝ) / 2) := by
  have hn0 : 0 < n := by omega
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < n - 1 := by linarith
  set s := ∑ i, (x i - descMean x) ^ 2 with hs
  have hv : descSampleVar x = s / (n - 1) := rfl
  have hs0 : 0 < s := by
    have h := mul_pos hx hn2
    rwa [hv, div_mul_cancel₀ _ hn2.ne'] at h
  have hsum := fun c => desc_sq_identity x c
  set s₀ := ∑ i, (x i - μ₀) ^ 2 with hs0'
  have hs1 : s₀ = s + n * (descMean x - μ₀) ^ 2 := hsum μ₀
  have hs2 : 0 < s₀ := by
    rw [hs1]
    positivity
  have e1 : ⨆ θ, hytNormalLik x θ = mleNormMax n s := hyt_t_sup hn0 hs0
  have e0 : ⨆ θ : {θ : ℝ × {σ : ℝ≥0 // σ ≠ 0} | θ.1 = μ₀}, hytNormalLik x θ = mleNormMax n s₀ :=
    hyt_t_sup_null hn0 hs2
  rw [hytLrStat, e0, e1, mle_norm_ratio hn0 hs0 hs2]
  congr 1
  have h3 : hytTStat μ₀ x ^ 2 = n * (descMean x - μ₀) ^ 2 / (s / (n - 1)) := by
    rw [hytTStat, div_pow, mul_pow, Real.sq_sqrt (by positivity), descSampleSd,
      Real.sq_sqrt hx.le, hv]
  rw [h3, hs1]
  field_simp

/-- Let `X_1, ..., X_n` be independent with the law `N(μ, σ²)`, both parameters unknown, and let
`H_0 : μ = μ_0`. Then `Λ_n^{2/n} = (1 + T²/(n - 1))⁻¹`, where `T` is the statistic of the `t`
test. So the likelihood ratio test is the two-sided `t` test.

In Lean: `n ≥ 2`, and the data have a positive sample variance. The second part says that `Λ_n`
is smaller for the data `x` than for the data `x'` exactly when `|T|` is larger, so the tests
that reject for small `Λ_n` and for large `|T|` reject for the same data. -/
@[book "prop:hyt-t-test-lrt"]
theorem hyt_t_test_lrt (hn : 2 ≤ n) (μ₀ : ℝ) {x : Fin n → ℝ} (hx : 0 < descSampleVar x) :
    hytLrStat (hytNormalLik x) {θ | θ.1 = μ₀} ^ (2 / (n : ℝ)) =
        (1 + hytTStat μ₀ x ^ 2 / (n - 1))⁻¹ ∧
      ∀ x' : Fin n → ℝ, 0 < descSampleVar x' →
        (hytLrStat (hytNormalLik x) {θ | θ.1 = μ₀} < hytLrStat (hytNormalLik x') {θ | θ.1 = μ₀} ↔
          |hytTStat μ₀ x'| < |hytTStat μ₀ x|) := by
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < n - 1 := by linarith
  have hpos : ∀ x : Fin n → ℝ, 0 < 1 + hytTStat μ₀ x ^ 2 / (n - 1) := fun x => by positivity
  constructor
  · rw [hyt_t_lrt_aux hn μ₀ hx, ← Real.rpow_mul (inv_pos.2 (hpos x)).le]
    have h : (n : ℝ) / 2 * (2 / n) = 1 := by field_simp
    rw [h, Real.rpow_one]
  · intro x' hx'
    rw [hyt_t_lrt_aux hn μ₀ hx, hyt_t_lrt_aux hn μ₀ hx',
      Real.rpow_lt_rpow_iff (inv_pos.2 (hpos x)).le (inv_pos.2 (hpos x')).le (by linarith),
      inv_lt_inv₀ (hpos x) (hpos x'), add_lt_add_iff_left, div_lt_div_iff_of_pos_right hn2,
      sq_lt_sq]

end TLrt

end

end

end Math3.P2
