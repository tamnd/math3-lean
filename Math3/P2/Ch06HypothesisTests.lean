/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.Linarith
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
* The family-wise error rate.

Not stated here: the power of the one-sided `z` test, the law of p-values under the null, the
theorem of Karlin and Rubin, the lack of a uniformly most powerful test against a two-sided
alternative, the one-sample and two-sample `t` tests, the `t` test as a likelihood ratio test,
the theorem of Wilks, Pearson's statistic and its degrees of freedom, the test of independence,
and Holm's procedure.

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

In Lean: the tests are randomized tests, and the level `α` means `E_θ φ(X) ≤ α` for every
`θ ∈ Θ_0`. -/
@[book "def:hyt-ump"]
def HytUmp (P : PestModel Θ 𝒳) (H : HytHypotheses Θ) (α : ℝ) (φ : 𝒳 → ℝ) : Prop :=
  HytRandomized φ ∧ (∀ θ ∈ H.null, hytRPower P φ θ ≤ α) ∧
    ∀ ψ : 𝒳 → ℝ, HytRandomized ψ → (∀ θ ∈ H.null, hytRPower P ψ θ ≤ α) →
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
`E_i φ(X) = ∫ φ f_i dν`. Part 1 is not stated. -/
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

end

end Math3.P2
