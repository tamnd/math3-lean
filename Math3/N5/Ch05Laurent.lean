/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.Bernoulli
import Math3.N5.Ch04IntegralFormula

/-!
# N5 Chapter 5: Laurent Series and Singularities

The statements of Chapter 5 of N5 Complex Analysis. The coefficients of a Laurent series are
the circle integrals `laurentCoeffBook`. Poles and their orders use Mathlib's `MeromorphicAt` and
`meromorphicOrderAt`, with values in `WithTop ℤ`: a pole of order `m` is the order `-m`.

These statements are not stated here: Laurent's theorem `thm:laur-laurent`, the uniqueness of the
Laurent series `prop:laur-uniqueness`, Picard's theorem `thm:laur-picard`, the entire functions
at infinity `thm:laur-entire-polynomial`, the meromorphic functions on the sphere
`thm:laur-rational`, and the partial fractions `cor:laur-partial-fractions`.
-/

namespace Math3.N5

open Set Filter Topology Metric
open scoped ENNReal

/-! ### Annuli and Laurent series -/

/-- The annulus `A(a; r, R) = {z : r < |z - a| < R}`, with `0 ≤ r < R ≤ ∞`.

In Lean: the outer radius `R` is in `ℝ≥0∞`, so it can be `∞`. -/
@[book "def:laur-annulus"]
def annulusBook (a : ℂ) (r : ℝ) (R : ℝ≥0∞) : Set ℂ :=
  {z | r < dist z a ∧ edist z a < R}

/-- A Laurent series `∑_{n ∈ ℤ} cₙ (z - a)^n` converges at `z` to `s` when the two series
`∑_{n ≥ 0} cₙ (z - a)^n` and `∑_{n ≥ 1} c₋ₙ (z - a)^{-n}` converge, and `s` is the sum of their
sums. -/
@[book "def:laur-laurent-series"]
def HasLaurentSumBook (c : ℤ → ℂ) (a z s : ℂ) : Prop :=
  ∃ s₁ s₂ : ℂ, HasSum (fun n : ℕ => c n * (z - a) ^ n) s₁ ∧
    HasSum (fun n : ℕ => c (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1))) s₂ ∧ s = s₁ + s₂

/-- The Laurent coefficient `cₙ = (2πi)⁻¹ ∮_{C(a, ρ)} f(ζ) / (ζ - a)^{n + 1} dζ` of `f` on the
circle `C(a, ρ)`. -/
noncomputable def laurentCoeffBook (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (n : ℤ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(a, ρ), f ζ / (ζ - a) ^ (n + 1)

/-- **Proposition (estimates for the coefficients).** Let `|f| ≤ M` on the circle `C(a, ρ)` with
`ρ > 0`. Then `|cₙ| ≤ M / ρ^n` for all `n ∈ ℤ`.

In Lean: Mathlib's `circleIntegral.norm_integral_le_of_norm_le_const`. The bound needs no
condition on `f` off the circle. -/
@[book "prop:laur-coefficients"]
theorem laurent_coeff_estimate {f : ℂ → ℂ} {a : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ z ∈ sphere a ρ, ‖f z‖ ≤ M) (n : ℤ) : ‖laurentCoeffBook f a ρ n‖ ≤ M / ρ ^ n := by
  have hb : ∀ z ∈ sphere a ρ, ‖f z / (z - a) ^ (n + 1)‖ ≤ M / ρ ^ (n + 1) := by
    intro z hz
    rw [norm_div, norm_zpow, ← dist_eq_norm, mem_sphere.1 hz]
    exact div_le_div_of_nonneg_right (hM z hz) (zpow_nonneg hρ.le _)
  have h2 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hρn : ρ ^ n ≠ 0 := zpow_ne_zero n hρ0
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  calc ‖laurentCoeffBook f a ρ n‖
      = (2 * Real.pi)⁻¹ * ‖∮ ζ in C(a, ρ), f ζ / (ζ - a) ^ (n + 1)‖ := by
        rw [laurentCoeffBook, norm_mul, norm_inv, h2]
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (M / ρ ^ (n + 1))) := by
        gcongr
        exact circleIntegral.norm_integral_le_of_norm_le_const hρ.le hb
    _ = M / ρ ^ n := by
        rw [zpow_add_one₀ hρ0]
        field_simp

/-- **Proposition (the Bernoulli numbers).** `B₀ = 1`, `∑_{k = 0}^{n} C(n + 1, k) Bₖ = 0` for
each `n ≥ 1`, `B₁ = -1/2`, and `Bₙ = 0` for each odd `n ≥ 3`.

In Lean: Mathlib's `bernoulli`, with `bernoulli_zero`, `sum_bernoulli`, `bernoulli_one` and
`bernoulli_eq_zero_of_odd`.

Partial: Parts 1 and 4, the radius of convergence `2π` and the series of `cot z`, are left out. -/
@[book "prop:laur-bernoulli"]
theorem bernoulli_numbers :
    bernoulli 0 = 1 ∧
      (∀ n ≥ 1, ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℚ) * bernoulli k = 0) ∧
      bernoulli 1 = -1 / 2 ∧ ∀ n, Odd n → 3 ≤ n → bernoulli n = 0 :=
  ⟨bernoulli_zero, fun n hn => by
      rw [sum_bernoulli]
      split_ifs with h
      · omega
      · rfl, bernoulli_one,
    fun _ ho h3 => bernoulli_eq_zero_of_odd ho (by omega)⟩

/-! ### Isolated singularities -/

/-- The point `a` is an isolated singularity of `f` when `f` is holomorphic on a punctured disc
`D'(a, r)` with `r > 0`. -/
@[book "def:laur-isolated"]
def IsIsolatedSingularityBook (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ r > 0, DifferentiableOn ℂ f (ball a r \ {a})

/-- The principal part `∑_{n ≥ 1} c₋ₙ (z - a)^{-n}` of `f` at `a`, with the coefficients on the
circle `C(a, ρ)`. For `0 < ρ < r` these coefficients do not depend on `ρ`. -/
@[book "def:laur-principal-part"]
noncomputable def principalPartBook (f : ℂ → ℂ) (a : ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, laurentCoeffBook f a ρ (-((n : ℤ) + 1)) * (z - a) ^ (-((n : ℤ) + 1))

/-- The isolated singularity `a` of `f` is removable when a function `g`, holomorphic on a disc
`D(a, r)`, is equal to `f` on `D'(a, r)`. -/
@[book "def:laur-removable"]
def IsRemovableBook (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧ EqOn g f (ball a r \ {a})

/-- The isolated singularity `a` of `f` is a pole when its principal part has at least one and
only finitely many nonzero terms.

In Lean: Mathlib's `MeromorphicAt f a` says that the principal part has only finitely many
nonzero terms, and the negative order `meromorphicOrderAt f a < 0` says that one of them is not
`0`. -/
@[book "def:laur-pole"]
def IsPoleBook (f : ℂ → ℂ) (a : ℂ) : Prop :=
  IsIsolatedSingularityBook f a ∧ MeromorphicAt f a ∧ meromorphicOrderAt f a < 0

/-- The isolated singularity `a` of `f` is essential when its principal part has infinitely many
nonzero terms.

In Lean: `f` is not meromorphic at `a` in the sense of Mathlib's `MeromorphicAt`. -/
@[book "def:laur-essential"]
def IsEssentialBook (f : ℂ → ℂ) (a : ℂ) : Prop :=
  IsIsolatedSingularityBook f a ∧ ¬MeromorphicAt f a

/-- **Theorem (Riemann's theorem on removable singularities).** Let `f` be holomorphic on
`D'(a, s)` and bounded there. Then `a` is a removable singularity of `f`.

In Lean: Mathlib's `Complex.differentiableOn_update_limUnder_of_bddAbove`. The extension takes the
limit of `f` at `a` as its value at `a`.

Partial: The more general form, with the condition `(z - a) f(z) → 0` in place of the bound, is left
out. -/
@[book "thm:laur-riemann-removable"]
theorem riemann_removable {f : ℂ → ℂ} {a : ℂ} {s M : ℝ} (hs : 0 < s)
    (hd : DifferentiableOn ℂ f (ball a s \ {a})) (hM : ∀ z ∈ ball a s \ {a}, ‖f z‖ ≤ M) :
    IsRemovableBook f a :=
  ⟨s, hs, Function.update f a (limUnder (𝓝[≠] a) f),
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds a hs) hd
      ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩,
    fun _ hz => Function.update_of_ne hz.2 _ _⟩

/-- The order of a pole of `f` at `a` is the largest `m ≥ 1` with `c₋ₘ ≠ 0`.

In Lean: the negative of Mathlib's `meromorphicOrderAt f a`, see `pole_order`. -/
@[book "def:laur-order"]
noncomputable def poleOrderBook (f : ℂ → ℂ) (a : ℂ) : ℤ :=
  -(meromorphicOrderAt f a).untop₀

/-- **Theorem (poles and their orders).** Let `f` be meromorphic at `a`, and let `m ∈ ℕ`.
1. `f` has a pole of order `m` at `a` exactly when `f(z) = g(z) / (z - a)^m` near `a`, with `g`
   analytic at `a` and `g(a) ≠ 0`.
2. `a` is a pole exactly when `|f(z)| → ∞` as `z → a`.

In Lean: Mathlib's `meromorphicOrderAt_eq_int_iff` and
`tendsto_cobounded_iff_meromorphicOrderAt_neg`.

Partial: The hypothesis here is that `f` is meromorphic at `a`, which is more than an isolated
singularity. So the claim that `|f(z)| → ∞` makes `a` a pole when `a` can also be an essential
singularity is left out. In part 1, `g` is given only near `a`, not on all of `D(a, r)`. -/
@[book "thm:laur-pole-order"]
theorem pole_order {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a) (m : ℕ) :
    (meromorphicOrderAt f a = ((-m : ℤ) : WithTop ℤ) ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      g a ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] a, f z = g z / (z - a) ^ m) ∧
    (meromorphicOrderAt f a < 0 ↔ Tendsto (fun z => ‖f z‖) (𝓝[≠] a) atTop) := by
  refine ⟨?_, (tendsto_cobounded_iff_meromorphicOrderAt_neg hf).symm.trans
    tendsto_norm_atTop_iff_cobounded.symm⟩
  rw [meromorphicOrderAt_eq_int_iff hf]
  simp only [zpow_neg, zpow_natCast, smul_eq_mul, inv_mul_eq_div]

/-- **Proposition (poles and zeros of the reciprocal).** The order of `1/f` at `a` is the
negative of the order of `f`. So a pole of order `m` of `f` is a zero of order `m` of `1/f`,
and a zero of order `m` is a pole of order `m` of the reciprocal.

In Lean: Mathlib's `meromorphicOrderAt_inv`. For an analytic `h` the order is
`analyticOrderAt h a`, by Mathlib's `AnalyticAt.meromorphicOrderAt_eq`. -/
@[book "prop:laur-reciprocal"]
theorem reciprocal_order (f : ℂ → ℂ) (a : ℂ) :
    meromorphicOrderAt f⁻¹ a = -meromorphicOrderAt f a :=
  meromorphicOrderAt_inv

/-- **Theorem (Casorati-Weierstrass theorem).** Let `f` have an essential singularity at `a`, and
let `f` be holomorphic on `D'(a, r)`. Then for each `s` with `0 < s ≤ r`, the set of values
`f(D'(a, s))` is dense in `ℂ`. -/
@[book "thm:laur-casorati-weierstrass"]
theorem casorati_weierstrass {f : ℂ → ℂ} {a : ℂ} {r s : ℝ} (he : IsEssentialBook f a)
    (hd : DifferentiableOn ℂ f (ball a r \ {a})) (hs : 0 < s) (hsr : s ≤ r) :
    Dense (f '' (ball a s \ {a})) := by
  rw [Metric.dense_iff]
  by_contra hD
  push Not at hD
  obtain ⟨w, ε, hε, hw⟩ := hD
  have hfar : ∀ z ∈ ball a s \ {a}, ε ≤ ‖f z - w‖ := by
    intro z hz
    by_contra h
    push Not at h
    have hm : f z ∈ ball w ε ∩ f '' (ball a s \ {a}) :=
      ⟨by rwa [mem_ball, dist_eq_norm], z, hz, rfl⟩
    rw [hw] at hm
    exact hm
  have hne : ∀ z ∈ ball a s \ {a}, f z - w ≠ 0 := fun z hz h => by
    have := hfar z hz
    rw [h, norm_zero] at this
    linarith
  set h : ℂ → ℂ := fun z => (f z - w)⁻¹ with hh
  have hdh : DifferentiableOn ℂ h (ball a s \ {a}) :=
    ((hd.mono (sdiff_subset_sdiff_left (ball_subset_ball hsr))).sub_const w).inv hne
  have hbd : BddAbove (norm ∘ h '' (ball a s \ {a})) := by
    refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp, hh, norm_inv]
    exact inv_anti₀ hε (hfar z hz)
  have hg := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds a hs) hdh hbd
  have hga := hg.analyticAt (ball_mem_nhds a hs)
  apply he.2
  refine ((MeromorphicAt.const w a).add hga.meromorphicAt.inv).congr ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds a hs) {a}] with z hz
  simp [Function.update_of_ne hz.2, hh]

/-- A function `f` is meromorphic on an open set `U` when there is a set `P ⊆ U` without limit
points in `U` such that `f` is holomorphic on `U \ P` and has a pole at each point of `P`.

In Lean: Mathlib's `MeromorphicOn` is a wider notion. It allows removable singularities, and it
puts no condition on the values of `f` at single points. -/
@[book "def:laur-meromorphic"]
def IsMeromorphicBook (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ P ⊆ U, (∀ a ∈ U, ∀ᶠ z in 𝓝[≠] a, z ∉ P) ∧ DifferentiableOn ℂ f (U \ P) ∧
    ∀ a ∈ P, IsPoleBook f a

/-- The singularity of `f` at `∞` is the singularity at `0` of `g(w) = f(1/w)`. -/
@[book "def:laur-infinity"]
noncomputable def atInftyBook (f : ℂ → ℂ) : ℂ → ℂ :=
  fun w => f w⁻¹

end Math3.N5
