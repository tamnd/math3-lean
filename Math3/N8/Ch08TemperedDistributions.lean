/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.PoissonSummation
import Math3.Core

/-!
# N8 Chapter 8: Tempered distributions

The statements of Chapter 8 of N8 Fourier Analysis. The space `ℝⁿ` is a finite-dimensional real
inner product space `V`, the Schwartz space is Mathlib's `𝓢(V, ℂ)`, and Mathlib's space of
tempered distributions is `𝓢'(V, ℂ)`, the continuous linear functionals on `𝓢(V, ℂ)` with the
topology of pointwise convergence, which is the weak-star topology of the book.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Tempered distributions -/

/-- The seminorm `q_N(φ)`, the largest of the Schwartz seminorms
`sup_x ‖x‖^k ‖D^n φ(x)‖` with `k, n ≤ N`. -/
noncomputable def tdisQ (N : ℕ) (φ : 𝓢(V, ℂ)) : ℝ :=
  ((Finset.Iic (N, N)).sup (schwartzSeminormFamily ℂ V ℂ)) φ

/-- A tempered distribution: a linear functional `T` on `𝓢(V, ℂ)` with `|T(φ)| ≤ C q_N(φ)` for
some `C` and `N`. The seminorm `q_N` is `tdisQ N`, which bounds the derivatives of each order
`n ≤ N` at once by the norm of the Fréchet derivative `D^n φ`. -/
@[book "def:tdis-tempered"]
def TdisTempered (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ φ : 𝓢(V, ℂ), ‖T φ‖ ≤ C * tdisQ N φ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Each element of Mathlib's `𝓢'(V, ℂ)` has the bound of a tempered distribution. -/
theorem tdis_tempered_bound (T : 𝓢'(V, ℂ)) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ φ : 𝓢(V, ℂ), ‖T φ‖ ≤ C * tdisQ N φ := by
  let l : 𝓢(V, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := T, map_add' := map_add T, map_smul' := map_smul T }
  let q : Seminorm ℂ 𝓢(V, ℂ) := (normSeminorm ℂ ℂ).comp l
  have hq : Continuous q := continuous_norm.comp (map_continuous T)
  obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ) q hq
  let N := s.sup fun p => max p.1 p.2
  have hsub : s ⊆ Finset.Iic (N, N) := by
    intro p hp
    have h := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
    exact Finset.mem_Iic.mpr
      (Prod.le_def.mpr ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩)
  refine ⟨C, N, fun φ => ?_⟩
  have h1 : ‖T φ‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ V ℂ)) φ :=
    Seminorm.le_def.mp hle φ
  have h2 := Seminorm.le_def.mp
    (Finset.sup_mono (f := schwartzSeminormFamily ℂ V ℂ) hsub) φ
  exact h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)

/-- Deltas and the functions of `L^p` as tempered distributions: `δ_a(φ) = φ(a)`, a function
`g ∈ L^p` with `1 ≤ p ≤ ∞` gives `T_g(φ) = ∫ φ g`, and `T_{g₁} = T_{g₂}` gives `g₁ = g₂` in `L^p`.

Partial: The functions with `(1 + |x|^2)^{-m} g` integrable that are not in some `L^p`, the measures
of part 2 other than the delta, and the principal value `pv 1/x` are left out. -/
theorem tdis_examples (a : V) :
    (∀ φ : 𝓢(V, ℂ), TemperedDistribution.delta a φ = φ a) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℂ p (volume : Measure V)) (φ : 𝓢(V, ℂ)),
      (g : 𝓢'(V, ℂ)) φ = ∫ x, φ x • g x) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
      Function.Injective fun g : Lp ℂ p (volume : Measure V) => (g : 𝓢'(V, ℂ))) := by
  refine ⟨fun φ => rfl, fun p _ g φ => Lp.toTemperedDistribution_apply g φ, fun p _ => ?_⟩
  have h := Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure V)) (p := p)
  intro f g hfg
  exact LinearMap.ker_eq_bot.mp h hfg

/-- A function of temperate growth: `g` has derivatives of all orders, and for each `n` there are
`C` and `m` with `‖D^n g(x)‖ ≤ C (1 + |x|^2)^m`. The bound of the book for each multi-index `β`
of order `n` is the bound on the norm of the Fréchet derivative `D^n g`. -/
@[book "def:tdis-temperate-growth"]
def TdisTemperateGrowth (g : V → ℂ) : Prop :=
  ContDiff ℝ ⊤ g ∧ ∀ n : ℕ, ∃ C : ℝ, ∃ m : ℕ, ∀ x : V,
    ‖iteratedFDeriv ℝ n g x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ m

/-! ### The Fourier transform -/

/-- The Fourier transform `T̂(φ) = T(φ̂)` of a tempered distribution, Mathlib's `𝓕 T`. -/
@[book "def:tdis-fourier"]
noncomputable def tdisFourier (T : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ) :=
  𝓕 T

theorem tdis_fourier_apply (T : 𝓢'(V, ℂ)) (φ : 𝓢(V, ℂ)) : tdisFourier T φ = T (𝓕 φ) :=
  rfl

/-- On `L²` the transform of the tempered distribution `f` is the function `𝓕 f` of Chapter 6.

Partial: Part 1, the same for a function of `L¹`, is left out. -/
theorem tdis_agreement (f : Lp (α := V) ℂ 2) :
    𝓕 (f : 𝓢'(V, ℂ)) = (𝓕 f : Lp (α := V) ℂ 2) :=
  Lp.fourier_toTemperedDistribution_eq f

open LineDeriv in
/-- The rules of part 1 for first derivatives: `(∂_m T)^ = 2πi ⟨ξ, m⟩ T̂` and
`∂_m T̂ = (-2πi ⟨x, m⟩ T)^` for a direction `m`.

Partial: The derivatives `∂^β` and the monomials `x^β` of higher order, the translations and
modulations of part 2 and the convolutions of part 3 are left out. -/
theorem tdis_rules (T : 𝓢'(V, ℂ)) (m : V) :
    𝓕 (∂_{m} T) = (2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (inner ℝ · m) (𝓕 T) ∧
      ∂_{m} (𝓕 T) = 𝓕 (-(2 * Real.pi * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (inner ℝ · m) T) :=
  ⟨TemperedDistribution.fourier_lineDerivOp_eq T m,
    TemperedDistribution.lineDerivOp_fourier_eq T m⟩

/-- The transform of the delta at `0` is the function `1`: `δ̂(φ) = ∫ φ`.

Partial: The deltas at other points, the derivatives of the delta, the waves `e^{2πi a · x}` and the
polynomials are left out. -/
theorem tdis_delta_transform (φ : 𝓢(V, ℂ)) :
    𝓕 (TemperedDistribution.delta (0 : V)) φ = ∫ x, φ x := by
  rw [TemperedDistribution.fourier_delta_zero]
  rfl

/-- The Fourier transform is a linear homeomorphism of `𝓢'(V, ℂ)`, for the topology of pointwise
convergence, with the inverse `T ↦ Ť`.

Partial: Part 3, the formula for `T̂` when `T` is a function in `L¹`, is left out. -/
@[book "thm:tdis-isomorphism"]
theorem tdis_isomorphism :
    ∃ e : 𝓢'(V, ℂ) ≃L[ℂ] 𝓢'(V, ℂ), (∀ T, e T = 𝓕 T) ∧ ∀ T, e.symm T = 𝓕⁻ T :=
  ⟨FourierTransform.fourierCLE ℂ 𝓢'(V, ℂ), fun _ => rfl, fun _ => rfl⟩

/-- On `L²`, the transform of tempered distributions is the unitary `𝓕` of Chapter 6, with
`⟨T̂, Ŝ⟩ = ⟨T, S⟩`.

Partial: The converse, that `T̂ ∈ L²` gives `T ∈ L²`, is left out. -/
@[book "thm:tdis-l2-restriction"]
theorem tdis_l2_restriction (f g : Lp (α := V) ℂ 2) :
    𝓕 (f : 𝓢'(V, ℂ)) = (𝓕 f : Lp (α := V) ℂ 2) ∧
      inner ℂ (𝓕 f) (𝓕 g) = inner ℂ f g :=
  ⟨Lp.fourier_toTemperedDistribution_eq f, Lp.inner_fourier_eq f g⟩

/-! ### The Dirac comb -/

/-- The Dirac comb `δ_L(φ) = ∑_{v ∈ L} φ(v)` of a set `L`, as a map on the Schwartz functions.

Partial: That it is a tempered distribution when `L` is a lattice is left out. -/
@[book "def:tdis-comb"]
noncomputable def tdisComb (L : Set V) (φ : 𝓢(V, ℂ)) : ℂ :=
  ∑' v : L, φ v

/-- The comb of `ℤ` is its own transform: `δ_ℤ(φ̂) = δ_ℤ(φ)` for every Schwartz function `φ` on `ℝ`.

Partial: The comb of a lattice `L` in `ℝⁿ` with its dual lattice, and the series `∑_k e^{2πikx}`,
are left out. -/
theorem tdis_comb (φ : 𝓢(ℝ, ℂ)) :
    tdisComb (Set.range ((↑) : ℤ → ℝ)) (𝓕 φ) = tdisComb (Set.range ((↑) : ℤ → ℝ)) φ := by
  rw [tdisComb, tdisComb, tsum_range (fun x => 𝓕 φ x) Int.cast_injective,
    tsum_range (fun x => φ x) Int.cast_injective]
  have h := SchwartzMap.tsum_eq_tsum_fourier φ 0
  simpa using h.symm

/-! ### Sobolev spaces -/

/-- The Sobolev space `H^s`: the `T ∈ 𝓢'` whose transform is a function `g`, in the sense
`T̂(φ) = ∫ φ g`, with `∫ (1 + |ξ|^2)^s |g(ξ)|^2 dξ < ∞`. -/
@[book "def:tdis-sobolev"]
def TdisSobolev (s : ℝ) (T : 𝓢'(V, ℂ)) : Prop :=
  ∃ g : V → ℂ, AEStronglyMeasurable g ∧ (∀ φ : 𝓢(V, ℂ), 𝓕 T φ = ∫ ξ, φ ξ * g ξ) ∧
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖g ξ‖ ^ 2) < ∞

end Math3.N8
