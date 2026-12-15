/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import Math3.N1.Ch04Series

/-!
# N1 Chapter 12: Techniques and improper integrals

This module states and proves the results of Chapter 12 of the volume N1.

* Derivatives are Mathlib's `HasDerivAt`, and integrals over `[a, b]` are Mathlib's interval
  integrals `∫ x in a..b, f x`. A function `G` is an antiderivative of `f` on an open interval
  when `HasDerivAt G (f x) x` holds at each point `x` of the interval.
* The table of antiderivatives, row by row.
* Partial fractions for a real polynomial `Q` that is a product of powers of distinct linear
  factors and of distinct irreducible quadratics, and the form of the antiderivatives of
  rational functions.
* Improper integrals at `∞`, at `-∞` and at an end point where the function is unbounded, their
  convergence, the comparison test and absolute convergence.
* The integral test, and Euler's constant as the limit of `H_n - ln n`.
* Differentiation under the integral sign, and the Gaussian integral `√π`.
* The gamma function, which equals Mathlib's `Real.Gamma` and extends the factorial, Wallis's
  product and Stirling's formula.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology MeasureTheory Real intervalIntegral

/-! ### The table of antiderivatives -/

/-- The table of antiderivatives: in each row of the table, the function `G` is an antiderivative
of `f` on each interval of the row. The rows are `xⁿ` with `xⁿ⁺¹ / (n + 1)` on `ℝ` for an
integer `n ≥ 0`, and away from 0 for an integer `n ≤ -2`; `xʳ` with `xʳ⁺¹ / (r + 1)` on
`(0, ∞)` for a real `r ≠ -1`; `1 / x` with `ln |x|` away from 0; `e^(ax)` with `e^(ax) / a`
for `a ≠ 0`; `sin` with `-cos`; `cos` with `sin`; `1 / cos² x` with `tan` on `(-π/2, π/2)`;
`1 / (1 + x²)` with `arctan`; `1 / √(1 - x²)` with `arcsin` on `(-1, 1)`; and `ln x` with
`x ln x - x` on `(0, ∞)`.

In Lean: "`G` is an antiderivative of `f` on an open interval" is `HasDerivAt G (f x) x` at each
point `x` of the interval. -/
@[book "prop:tech-table"]
theorem tech_table :
    (∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1)) (x ^ n) x) ∧
    (∀ n : ℤ, n ≤ -2 → ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1)) (x ^ n) x) ∧
    (∀ r : ℝ, r ≠ -1 → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun x : ℝ => x ^ (r + 1) / (r + 1)) (x ^ r) x) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => Real.log |x|) (1 / x) x) ∧
    (∀ a : ℝ, a ≠ 0 → ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (a * x) / a) (exp (a * x)) x) ∧
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => -cos x) (sin x) x) ∧
    (∀ x : ℝ, HasDerivAt sin (cos x) x) ∧
    (∀ x ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt tan (1 / cos x ^ 2) x) ∧
    (∀ x : ℝ, HasDerivAt arctan (1 / (1 + x ^ 2)) x) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt arcsin (1 / √(1 - x ^ 2)) x) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log x) x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x
    have h := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel_left₀ _ (by positivity)]
  · intro n hn x hx
    have hn1 : (n : ℝ) + 1 ≠ 0 := by
      have : (n : ℝ) ≤ -2 := by exact_mod_cast hn
      linarith
    have h := (hasDerivAt_zpow (n + 1) x (Or.inl hx)).div_const ((n : ℝ) + 1)
    convert h using 1
    simp only [add_sub_cancel_right, Int.cast_add, Int.cast_one]
    rw [mul_div_cancel_left₀ _ hn1]
  · intro r hr x hx
    have hr1 : r + 1 ≠ 0 := fun h => hr (by linarith)
    have h := (hasDerivAt_rpow_const (p := r + 1) (Or.inl hx.ne')).div_const (r + 1)
    convert h using 1
    field_simp
    simp
  · intro x hx
    have h := (hasDerivAt_log hx)
    simp only [Real.log_abs]
    simpa [one_div] using h
  · intro a ha x
    have h := (((hasDerivAt_id' x).const_mul a).exp).div_const a
    convert h using 1
    rw [mul_one, mul_div_cancel_right₀ _ ha]
  · intro x
    have h := (hasDerivAt_cos x).neg
    rwa [neg_neg] at h
  · exact hasDerivAt_sin
  · intro x hx
    exact hasDerivAt_tan (cos_pos_of_mem_Ioo hx).ne'
  · exact hasDerivAt_arctan
  · intro x hx
    exact hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  · intro x hx
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')).sub (hasDerivAt_id' x)
    have e : 1 * Real.log x + x * x⁻¹ - 1 = Real.log x := by
      rw [mul_inv_cancel₀ hx.ne']
      ring
    rwa [e] at h

/-! ### Improper integrals -/

/-- Improper integral, part 1: let `f` be a function on `[a, ∞)` that is integrable on `[a, b]`
for each `b > a`. The improper integral of `f` from `a` to `∞` is
`∫_a^∞ f = lim_{b → ∞} ∫_a^b f`, when the limit exists in `ℝ`.

In Lean: `TechImproperIoi f a L` says that `f` is integrable on each `[a, b]` and that the limit
is `L`. -/
@[book "def:improper-integral"]
def TechImproperIoi (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  (∀ b > a, IntervalIntegrable f volume a b) ∧
    Tendsto (fun b => ∫ x in a..b, f x) atTop (𝓝 L)

/-- Improper integral, part 2: let `f` be a function on `(a, b]` that is integrable on `[c, b]`
for each `c ∈ (a, b)`. The improper integral of `f` from `a` to `b` is
`∫_a^b f = lim_{c → a⁺} ∫_c^b f`, when the limit exists in `ℝ`.

In Lean: `TechImproperIoc f a b L` says that `f` is integrable on each `[c, b]` and that the
limit is `L`. -/
@[book "def:improper-integral"]
def TechImproperIoc (f : ℝ → ℝ) (a b L : ℝ) : Prop :=
  (∀ c ∈ Ioo a b, IntervalIntegrable f volume c b) ∧
    Tendsto (fun c => ∫ x in c..b, f x) (𝓝[>] a) (𝓝 L)

/-- The integral `∫_{-∞}^b f` is defined in the same way, with `a → -∞`. -/
@[book "def:improper-integral"]
def TechImproperIic (f : ℝ → ℝ) (b L : ℝ) : Prop :=
  (∀ a < b, IntervalIntegrable f volume a b) ∧
    Tendsto (fun a => ∫ x in a..b, f x) atBot (𝓝 L)

/-- The integral `∫_a^b f` for a function on `[a, b)` is defined in the same way, with
`c → b⁻`. -/
@[book "def:improper-integral"]
def TechImproperIco (f : ℝ → ℝ) (a b L : ℝ) : Prop :=
  (∀ c ∈ Ioo a b, IntervalIntegrable f volume a c) ∧
    Tendsto (fun c => ∫ x in a..c, f x) (𝓝[<] b) (𝓝 L)

/-- If `f` is integrable on `(a, ∞)` in the sense of Lebesgue, then its improper integral from
`a` to `∞` is Mathlib's integral over `Ioi a`. -/
theorem techImproperIoi_of_integrableOn {f : ℝ → ℝ} {a : ℝ} (hf : IntegrableOn f (Ioi a)) :
    TechImproperIoi f a (∫ x in Ioi a, f x) := by
  refine ⟨fun b hb => ?_, intervalIntegral_tendsto_integral_Ioi a hf tendsto_id⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2
    (hf.mono_set Ioc_subset_Ioi_self)

/-- An improper integral from `a` to `∞` converges when the limit of the definition exists in
`ℝ`, and it diverges otherwise. -/
@[book "def:improper-converges"]
def TechImproperIoiConverges (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ L, TechImproperIoi f a L

/-- An improper integral from `a` to `b`, improper at `a`, converges when the limit of the
definition exists in `ℝ`, and it diverges otherwise. -/
@[book "def:improper-converges"]
def TechImproperIocConverges (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ L, TechImproperIoc f a b L

/-- If the integral of `|f|` from `a` to `∞` converges, then the integral of `f` converges
absolutely. -/
@[book "def:improper-converges"]
def TechImproperIoiConvergesAbsolutely (f : ℝ → ℝ) (a : ℝ) : Prop :=
  TechImproperIoiConverges (fun x => |f x|) a

/-- If `f` is improper at both ends of an interval `(a, b)`, where `a` may be `-∞` and `b` may be
`∞`, choose a point `m ∈ (a, b)`. Then `∫_a^b f` converges when `∫_a^m f` and `∫_m^b f` both
converge, and its value is their sum.

In Lean: the left end is a filter `la`, which is `atBot` for `a = -∞` and `𝓝[>] a` for a real
`a`, and the right end is a filter `lb`, which is `atTop` for `b = ∞` and `𝓝[<] b` for a real
`b`. `TechImproperBoth f la lb m L` says that `f` is integrable on `[c, m]` for `c` near the left
end and on `[m, d]` for `d` near the right end, that the two limits `L₁` and `L₂` exist, and that
`L = L₁ + L₂`. -/
@[book "def:improper-converges"]
def TechImproperBoth (f : ℝ → ℝ) (la lb : Filter ℝ) (m L : ℝ) : Prop :=
  ∃ L₁ L₂, (∀ᶠ c in la, IntervalIntegrable f volume c m) ∧
    Tendsto (fun c => ∫ x in c..m, f x) la (𝓝 L₁) ∧
    (∀ᶠ d in lb, IntervalIntegrable f volume m d) ∧
    Tendsto (fun d => ∫ x in m..d, f x) lb (𝓝 L₂) ∧ L = L₁ + L₂

/-! ### Comparison -/

section Comparison

variable {f g : ℝ → ℝ} {a : ℝ}

theorem tech_intervalIntegrable_of_ge (hf : ∀ b > a, IntervalIntegrable f volume a b) {b : ℝ}
    (hb : a ≤ b) : IntervalIntegrable f volume a b := by
  rcases hb.eq_or_lt with h | h
  · rw [h]
  · exact hf b h

/-- For `f ≥ 0` on `[a, ∞)`, the integral `∫_a^b f` grows with `b`. -/
theorem tech_monotone_integral_max (hf : ∀ b > a, IntervalIntegrable f volume a b)
    (h0 : ∀ x ≥ a, 0 ≤ f x) : Monotone (fun b => ∫ x in a..max a b, f x) := by
  intro b b' hbb'
  refine integral_mono_interval le_rfl (le_max_left a b) (max_le_max le_rfl hbb') ?_
    (tech_intervalIntegrable_of_ge hf (le_max_left a b'))
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => h0 x hx.1.le

theorem tech_tendsto_integral_max {L : ℝ} (h : TechImproperIoi f a L) :
    Tendsto (fun b => ∫ x in a..max a b, f x) atTop (𝓝 L) := by
  refine h.2.congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [max_eq_right hb]

/-- For `f ≥ 0`, each integral `∫_a^b f` is at most the improper integral. -/
theorem tech_integral_le_of_improperIoi (h0 : ∀ x ≥ a, 0 ≤ f x) {L : ℝ}
    (h : TechImproperIoi f a L) {b : ℝ} (hb : a ≤ b) : ∫ x in a..b, f x ≤ L := by
  have := (tech_monotone_integral_max h.1 h0).ge_of_tendsto (tech_tendsto_integral_max h) b
  rwa [max_eq_right hb] at this

/-- For `f ≥ 0`, the improper integral converges when the integrals `∫_a^b f` are bounded. -/
theorem tech_improperIoi_of_bdd (hf : ∀ b > a, IntervalIntegrable f volume a b)
    (h0 : ∀ x ≥ a, 0 ≤ f x) {M : ℝ} (hM : ∀ b ≥ a, ∫ x in a..b, f x ≤ M) :
    ∃ L, TechImproperIoi f a L ∧ L ≤ M := by
  have hmono := tech_monotone_integral_max hf h0
  have hbdd : BddAbove (range fun b => ∫ x in a..max a b, f x) :=
    ⟨M, by rintro _ ⟨b, rfl⟩; exact hM _ (le_max_left a b)⟩
  refine ⟨⨆ b, ∫ x in a..max a b, f x, ⟨hf, ?_⟩, ciSup_le fun b => hM _ (le_max_left a b)⟩
  refine (tendsto_atTop_ciSup hmono hbdd).congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [max_eq_right hb]

/-- Comparison test for improper integrals: let `f` and `g` be functions on `[a, ∞)` that are
integrable on `[a, b]` for each `b > a`, with `0 ≤ f(x) ≤ g(x)` for all `x ≥ a`.

1. If `∫_a^∞ g` converges, then `∫_a^∞ f` converges, and `∫_a^∞ f ≤ ∫_a^∞ g`.
2. If `∫_a^∞ f` diverges, then `∫_a^∞ g` diverges.

The same holds for functions on `(a, b]`: see `tech_improper_comparison_Ioc`. -/
@[book "prop:improper-comparison"]
theorem tech_improper_comparison (hf : ∀ b > a, IntervalIntegrable f volume a b)
    (hg : ∀ b > a, IntervalIntegrable g volume a b) (h0 : ∀ x ≥ a, 0 ≤ f x)
    (hfg : ∀ x ≥ a, f x ≤ g x) :
    (∀ M, TechImproperIoi g a M → ∃ L, TechImproperIoi f a L ∧ L ≤ M) ∧
      (¬ TechImproperIoiConverges f a → ¬ TechImproperIoiConverges g a) := by
  have part1 : ∀ M, TechImproperIoi g a M → ∃ L, TechImproperIoi f a L ∧ L ≤ M := by
    intro M hM
    refine tech_improperIoi_of_bdd hf h0 fun b hb => ?_
    calc ∫ x in a..b, f x ≤ ∫ x in a..b, g x :=
          integral_mono_on hb (tech_intervalIntegrable_of_ge hf hb)
            (tech_intervalIntegrable_of_ge hg hb) fun x hx => hfg x hx.1
      _ ≤ M := tech_integral_le_of_improperIoi (fun x hx => (h0 x hx).trans (hfg x hx)) hM hb
  refine ⟨part1, fun hnf hcg => hnf ?_⟩
  obtain ⟨M, hM⟩ := hcg
  obtain ⟨L, hL, -⟩ := part1 M hM
  exact ⟨L, hL⟩

variable {b : ℝ}

/-- For `f ≥ 0` on `(a, b]`, the integral `∫_c^b f` decreases in `c ∈ (a, b)`. -/
theorem tech_antitoneOn_integral_Ioc (hf : ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b)
    (h0 : ∀ x ∈ Ioc a b, 0 ≤ f x) : AntitoneOn (fun c => ∫ x in c..b, f x) (Ioo a b) := by
  intro c hc c' hc' hcc'
  refine integral_mono_interval hcc' hc'.2.le le_rfl ?_ (hf c hc)
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => h0 x ⟨hc.1.trans hx.1, hx.2⟩

theorem tech_integral_le_of_improperIoc (hf : ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b)
    (h0 : ∀ x ∈ Ioc a b, 0 ≤ f x) {L : ℝ} (h : TechImproperIoc f a b L) {c : ℝ}
    (hc : c ∈ Ioo a b) : ∫ x in c..b, f x ≤ L := by
  refine ge_of_tendsto h.2 ?_
  filter_upwards [Ioo_mem_nhdsGT hc.1] with c' hc'
  exact tech_antitoneOn_integral_Ioc hf h0 ⟨hc'.1, hc'.2.trans hc.2⟩ hc hc'.2.le

/-- The comparison test for functions on `(a, b]` and the improper integral at `a`: if
`0 ≤ f(x) ≤ g(x)` on `(a, b]` and `∫_a^b g` converges, then `∫_a^b f` converges and
`∫_a^b f ≤ ∫_a^b g`; if `∫_a^b f` diverges, then `∫_a^b g` diverges.

In Lean: the interval is not empty, `a < b`. -/
@[book "prop:improper-comparison"]
theorem tech_improper_comparison_Ioc (hab : a < b)
    (hf : ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b)
    (hg : ∀ c ∈ Ioo a b, IntervalIntegrable g volume c b) (h0 : ∀ x ∈ Ioc a b, 0 ≤ f x)
    (hfg : ∀ x ∈ Ioc a b, f x ≤ g x) :
    (∀ M, TechImproperIoc g a b M → ∃ L, TechImproperIoc f a b L ∧ L ≤ M) ∧
      (¬ TechImproperIocConverges f a b → ¬ TechImproperIocConverges g a b) := by
  have part1 : ∀ M, TechImproperIoc g a b M → ∃ L, TechImproperIoc f a b L ∧ L ≤ M := by
    intro M hM
    have hle : ∀ c ∈ Ioo a b, ∫ x in c..b, f x ≤ M := fun c hc =>
      calc ∫ x in c..b, f x ≤ ∫ x in c..b, g x :=
            integral_mono_on hc.2.le (hf c hc) (hg c hc) fun x hx =>
              hfg x ⟨hc.1.trans_le hx.1, hx.2⟩
        _ ≤ M := tech_integral_le_of_improperIoc hg
            (fun x hx => (h0 x hx).trans (hfg x hx)) hM hc
    have hbdd : BddAbove ((fun c => ∫ x in c..b, f x) '' Ioo a b) :=
      ⟨M, by rintro _ ⟨c, hc, rfl⟩; exact hle c hc⟩
    refine ⟨_, ⟨hf, (tech_antitoneOn_integral_Ioc hf h0).tendsto_nhdsWithin_Ioo_right
      (nonempty_Ioo.2 hab) hbdd⟩, csSup_le ((nonempty_Ioo.2 hab).image _) ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hle c hc
  refine ⟨part1, fun hnf hcg => hnf ?_⟩
  obtain ⟨M, hM⟩ := hcg
  obtain ⟨L, hL, -⟩ := part1 M hM
  exact ⟨L, hL⟩

end Comparison

/-- Absolute convergence implies convergence: let `f` be integrable on `[a, b]` for each `b > a`.
If `∫_a^∞ |f|` converges, then `∫_a^∞ f` converges, and `|∫_a^∞ f| ≤ ∫_a^∞ |f|`. -/
@[book "prop:tech-absolute-convergence"]
theorem tech_absolute_convergence {f : ℝ → ℝ} {a M : ℝ}
    (hf : ∀ b > a, IntervalIntegrable f volume a b)
    (h : TechImproperIoi (fun x => |f x|) a M) : ∃ L, TechImproperIoi f a L ∧ |L| ≤ M := by
  have hint : IntegrableOn f (Ioi a) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto M a (b := id) (fun i => ?_)
      tendsto_id (by simpa [Real.norm_eq_abs] using h.2)
    rcases le_or_gt i a with hi | hi
    · simp [Ioc_eq_empty_of_le hi]
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hi.le).1 (hf i hi))
  have hM : M = ∫ x in Ioi a, |f x| :=
    tendsto_nhds_unique h.2 (techImproperIoi_of_integrableOn hint.abs).2
  refine ⟨_, techImproperIoi_of_integrableOn hint, ?_⟩
  rw [hM]
  exact abs_integral_le_integral_abs

/-! ### The integral test and Euler's constant -/

section IntegralTest

theorem tech_sum_Icc_eq_sum_range (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, u k = ∑ k ∈ Finset.range n, u (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem tech_prod_Icc_eq_prod_range (u : ℕ → ℝ) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, u k = ∏ k ∈ Finset.range n, u (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

variable {f : ℝ → ℝ}

/-- The numbers `d_n = ∑_{k=1}^{n} f(k) - ∫_1^n f` of the integral test. -/
noncomputable def techIntegralTestGap (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, f k - ∫ x in (1 : ℝ)..n, f x

theorem tech_intervalIntegrable_of_antitoneOn (hf : AntitoneOn f (Ici 1)) {b c : ℝ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) : IntervalIntegrable f volume b c := by
  refine (hf.mono fun x hx => ?_).intervalIntegrable
  exact mem_Ici.2 (le_trans (le_min hb hc) hx.1)

/-- The strip `[k, k + 1]`: `f(k + 1) ≤ ∫_k^{k+1} f ≤ f(k)`, written for `k + 1` with `k ≥ 0`. -/
theorem tech_strip (hf : AntitoneOn f (Ici 1)) (k : ℕ) :
    f (k + 1 + 1) ≤ ∫ x in (k + 1 : ℝ)..(k + 1 + 1), f x ∧
      ∫ x in (k + 1 : ℝ)..(k + 1 + 1), f x ≤ f (k + 1) := by
  have h1 : (1 : ℝ) ≤ k + 1 := by have := k.cast_nonneg (α := ℝ); linarith
  have hk : (k + 1 : ℝ) ≤ k + 1 + 1 := by linarith
  have hint := tech_intervalIntegrable_of_antitoneOn hf h1 (h1.trans hk)
  have hlen : ((k : ℝ) + 1 + 1 - (k + 1)) = 1 := by ring
  constructor
  · have := integral_mono_on hk intervalIntegrable_const hint fun x hx =>
      hf (mem_Ici.2 (h1.trans hx.1)) (mem_Ici.2 (h1.trans hk)) hx.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at this
  · have := integral_mono_on hk hint intervalIntegrable_const fun x hx =>
      hf (mem_Ici.2 h1) (mem_Ici.2 (h1.trans hx.1)) hx.1
    rwa [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at this

theorem tech_integral_eq_sum_strips (hf : AntitoneOn f (Ici 1)) (n : ℕ) :
    ∫ x in (1 : ℝ)..(n + 1 : ℕ), f x =
      ∑ k ∈ Finset.range n, ∫ x in (k + 1 : ℝ)..(k + 1 + 1), f x := by
  have := sum_integral_adjacent_intervals (a := fun k : ℕ => ((k : ℝ) + 1)) (f := f)
    (μ := volume) (n := n) fun k _ => by
      have := k.cast_nonneg (α := ℝ)
      exact tech_intervalIntegrable_of_antitoneOn hf (by linarith) (by push_cast; linarith)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
  push_cast
  rw [← this]

/-- Integral test: let `f : [1, ∞) → ℝ` be decreasing, with `f(x) ≥ 0` for all `x`. Then for
each `n ≥ 1`, `∫_1^{n+1} f ≤ ∑_{k=1}^{n} f(k) ≤ f(1) + ∫_1^n f`. The series `∑_{k=1}^∞ f(k)`
converges if and only if the improper integral `∫_1^∞ f` converges. Moreover, the numbers
`d_n = ∑_{k=1}^{n} f(k) - ∫_1^n f` decrease, and they converge to a limit in `[0, f(1)]`.

In Lean: `f` is a function on `ℝ` that decreases on `[1, ∞)`. The series has the terms
`f (k + 1)` numbered from 0, as in Chapter 4, and `d_n` is `techIntegralTestGap f n`. -/
@[book "thm:integral-test"]
theorem tech_integral_test (hf : AntitoneOn f (Ici 1)) (h0 : ∀ x ≥ 1, 0 ≤ f x) :
    (∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..(n + 1), f x ≤ ∑ k ∈ Finset.Icc 1 n, f k ∧
      ∑ k ∈ Finset.Icc 1 n, f k ≤ f 1 + ∫ x in (1 : ℝ)..n, f x) ∧
    (SeriesConverges (fun k => f (k + 1)) ↔ TechImproperIoiConverges f 1) ∧
    (∀ n : ℕ, 1 ≤ n → techIntegralTestGap f (n + 1) ≤ techIntegralTestGap f n) ∧
    ∃ γ ∈ Icc 0 (f 1), Tendsto (techIntegralTestGap f) atTop (𝓝 γ) := by
  set s : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, f (k + 1) with hs_def
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k = s n := fun n => by
    rw [tech_sum_Icc_eq_sum_range (fun k : ℕ => f k)]
    push_cast
    rfl
  have hint : ∀ b > (1 : ℝ), IntervalIntegrable f volume 1 b := fun b hb =>
    tech_intervalIntegrable_of_antitoneOn hf le_rfl hb.le
  have hnn : ∀ k : ℕ, 0 ≤ f (k + 1) := fun k => h0 _ (by have := k.cast_nonneg (α := ℝ); linarith)
  -- `∫_1^{n+1} f ≤ s n`
  have ineq1 : ∀ n : ℕ, ∫ x in (1 : ℝ)..(n + 1 : ℕ), f x ≤ s n := fun n => by
    rw [tech_integral_eq_sum_strips hf]
    exact Finset.sum_le_sum fun k _ => (tech_strip hf k).2
  -- `s (m + 1) ≤ f 1 + ∫_1^{m+1} f`
  have ineq2 : ∀ m : ℕ, s (m + 1) ≤ f 1 + ∫ x in (1 : ℝ)..(m + 1 : ℕ), f x := fun m => by
    rw [tech_integral_eq_sum_strips hf]
    simp only [hs_def, Finset.sum_range_succ']
    push_cast
    rw [zero_add, add_comm]
    exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => (tech_strip hf k).1)
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n => by
    simp only [hs_def, Finset.sum_range_succ]
    linarith [hnn n]
  have hgap : ∀ n : ℕ, techIntegralTestGap f n = s n - ∫ x in (1 : ℝ)..n, f x := fun n => by
    rw [techIntegralTestGap, hsum]
  have hd : ∀ m : ℕ, techIntegralTestGap f (m + 1 + 1) ≤ techIntegralTestGap f (m + 1) := by
    intro m
    have hm : (1 : ℝ) ≤ m + 1 := by have := m.cast_nonneg (α := ℝ); linarith
    have e1 : s (m + 1 + 1) = s (m + 1) + f ((m : ℝ) + 1 + 1) := by
      simp only [hs_def, Finset.sum_range_succ _ (m + 1)]
      push_cast
      ring
    have e2 : ∫ x in (1 : ℝ)..((m + 1 + 1 : ℕ) : ℝ), f x =
        (∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), f x) +
          ∫ x in ((m : ℝ) + 1)..((m : ℝ) + 1 + 1), f x := by
      push_cast
      rw [integral_add_adjacent_intervals (tech_intervalIntegrable_of_antitoneOn hf le_rfl hm)
        (tech_intervalIntegrable_of_antitoneOn hf hm (by linarith))]
    rw [hgap, hgap, e1, e2]
    linarith [(tech_strip hf m).1]
  have hpos : ∀ m : ℕ, 0 ≤ techIntegralTestGap f (m + 1) := fun m => by
    rw [hgap]
    linarith [ineq1 m, hs_mono (Nat.le_succ m)]
  have hone : techIntegralTestGap f 1 = f 1 := by
    rw [hgap]
    simp [hs_def]
  refine ⟨fun n hn => ?_, ⟨fun ⟨S, hS⟩ => ?_, fun ⟨L, hL⟩ => ?_⟩, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hsum]
    have h1 := ineq1 (m + 1)
    have h2 := ineq2 m
    push_cast at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · have hS' : Tendsto s atTop (𝓝 S) := hS
    have hle : ∀ n, s n ≤ S := fun n => hs_mono.ge_of_tendsto hS' n
    obtain ⟨L, hL, -⟩ := tech_improperIoi_of_bdd hint (fun x hx => h0 x hx) (M := S)
      fun b hb => by
        have hb' : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [Nat.le_ceil b]
        calc ∫ x in (1 : ℝ)..b, f x ≤ ∫ x in (1 : ℝ)..((⌈b⌉₊ + 1 : ℕ) : ℝ), f x :=
              integral_mono_interval le_rfl hb hb'
                (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => h0 x hx.1.le)
                (tech_intervalIntegrable_of_antitoneOn hf le_rfl (hb.trans hb'))
          _ ≤ s ⌈b⌉₊ := ineq1 _
          _ ≤ S := hle _
    exact ⟨L, hL⟩
  · have hIle : ∀ b ≥ (1 : ℝ), ∫ x in (1 : ℝ)..b, f x ≤ L :=
      fun b hb => tech_integral_le_of_improperIoi (fun x hx => h0 x hx) hL hb
    have hL0 : 0 ≤ L := by simpa using hIle 1 le_rfl
    have hbound : ∀ n, s n ≤ f 1 + L := by
      intro n
      rcases n with _ | m
      · simp only [hs_def, Finset.range_zero, Finset.sum_empty]
        linarith [h0 1 le_rfl]
      · have := hIle ((m + 1 : ℕ) : ℝ) (by push_cast; linarith [m.cast_nonneg (α := ℝ)])
        linarith [ineq2 m]
    exact ⟨_, tendsto_atTop_ciSup hs_mono ⟨f 1 + L, by rintro _ ⟨n, rfl⟩; exact hbound n⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hd m
  · have he : Antitone fun m => techIntegralTestGap f (m + 1) :=
      antitone_nat_of_succ_le fun m => hd m
    have hbdd : BddBelow (range fun m => techIntegralTestGap f (m + 1)) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact hpos m⟩
    refine ⟨⨅ m, techIntegralTestGap f (m + 1), ⟨le_ciInf hpos, ?_⟩,
      (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf he hbdd)⟩
    have := ciInf_le hbdd 0
    simpa [hone] using this

end IntegralTest
/-- Euler's constant: for each `n ≥ 1`, `ln(n + 1) ≤ H_n ≤ 1 + ln n`. The numbers `H_n - ln n`
decrease, and they converge to a limit `γ ∈ [0, 1]`.

In Lean: `H_n` is the sum `∑_{k=1}^{n} 1 / k`. -/
@[book "cor:euler-constant"]
theorem tech_euler_constant :
    (∀ n : ℕ, 1 ≤ n → Real.log (n + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ∧
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log n) ∧
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / k - Real.log (n + 1) ≤
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - Real.log n) ∧
    ∃ γ ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - Real.log n) atTop (𝓝 γ) := by
  have hanti : AntitoneOn (fun x : ℝ => 1 / x) (Ici 1) := fun x hx _ _ hxy =>
    one_div_le_one_div_of_le (by linarith [mem_Ici.1 hx]) hxy
  have hnn : ∀ x : ℝ, x ≥ 1 → 0 ≤ 1 / x := fun x hx => one_div_nonneg.2 (by linarith)
  obtain ⟨h1, -, h3, γ, hγ, hT⟩ := tech_integral_test hanti hnn
  have hlog : ∀ b : ℝ, 0 < b → ∫ x in (1 : ℝ)..b, 1 / x = Real.log b := fun b hb => by
    rw [integral_one_div_of_pos one_pos hb, div_one]
  have hgap : ∀ n : ℕ, 1 ≤ n → techIntegralTestGap (fun x => 1 / x) n =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k - Real.log n := fun n hn => by
    rw [techIntegralTestGap, hlog _ (Nat.cast_pos.2 (by omega))]
  refine ⟨fun n hn => ?_, fun n hn => ?_, γ, by simpa using hγ, ?_⟩
  · obtain ⟨ha, hb⟩ := h1 n hn
    rw [hlog _ (by positivity)] at ha
    rw [hlog _ (Nat.cast_pos.2 (by omega))] at hb
    exact ⟨ha, by simpa using hb⟩
  · have := h3 n hn
    rw [hgap n hn, hgap (n + 1) (by omega)] at this
    push_cast at this
    exact this
  · refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hgap n hn

/-! ### Differentiation under the integral sign and the Gaussian integral -/

/-- Differentiation under the integral sign: let `J` be an open interval, and let
`h : J × [a, b] → ℝ`. Suppose that

1. for each `x ∈ [a, b]`, the function `t ↦ h(t, x)` is twice differentiable on `J`;
2. for each `t ∈ J`, the functions `x ↦ h(t, x)` and `x ↦ ḣ(t, x)` are continuous on `[a, b]`;
3. there is a constant `M` with `|ḧ(t, x)| ≤ M` for all `t ∈ J` and `x ∈ [a, b]`.

Then `H(t) = ∫_a^b h(t, x) dx` is differentiable on `J`, with `H'(t) = ∫_a^b ḣ(t, x) dx`.

In Lean: `J` may be any open set, and `a ≤ b`. The first and the second derivative in `t` are
given as functions `h'` and `h''` with `HasDerivAt`. -/
@[book "lem:tech-differentiate-under"]
theorem tech_differentiate_under {J : Set ℝ} (hJ : IsOpen J) {a b : ℝ} (hab : a ≤ b)
    {h h' h'' : ℝ → ℝ → ℝ}
    (h1 : ∀ x ∈ Icc a b, ∀ t ∈ J,
      HasDerivAt (fun s => h s x) (h' t x) t ∧ HasDerivAt (fun s => h' s x) (h'' t x) t)
    (h2 : ∀ t ∈ J, ContinuousOn (h t) (Icc a b) ∧ ContinuousOn (h' t) (Icc a b))
    (h3 : ∃ M, ∀ t ∈ J, ∀ x ∈ Icc a b, |h'' t x| ≤ M) :
    ∀ t ∈ J, HasDerivAt (fun s => ∫ x in a..b, h s x) (∫ x in a..b, h' t x) t := by
  intro t ht
  obtain ⟨M, hM⟩ := h3
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ t ht
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ht a ⟨le_rfl, hab⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h2 t ht).2
  have hsub : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have hlip : ∀ x ∈ Icc a b, ∀ s ∈ Metric.ball t ε, ‖h' s x - h' t x‖ ≤ M * ε := by
    intro x hx s hs
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => h' s x)
      (fun y hy => (h1 x hx y (hball hy)).2.hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hM y (hball hy) x hx) (convex_ball t ε)
      (Metric.mem_ball_self hε) hs
    have hst : ‖s - t‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hs).le
    exact this.trans (mul_le_mul_of_nonneg_left hst hM0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C + M * ε)
    (Metric.ball_mem_nhds t hε) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hJ.mem_nhds ht] with s hs
    exact ((h2 s hs).1.aestronglyMeasurable measurableSet_Icc).mono_set hsub
  · exact (h2 t ht).1.intervalIntegrable_of_Icc hab
  · exact ((h2 t ht).2.aestronglyMeasurable measurableSet_Icc).mono_set hsub
  · refine Eventually.of_forall fun x hx s hs => ?_
    have hx' := hsub hx
    have := norm_sub_norm_le (h' s x) (h' t x)
    linarith [hC x hx', hlip x hx' s hs]
  · exact Eventually.of_forall fun x hx s hs => (h1 x (hsub hx) s (hball hs)).1

/-- The Gaussian integral: `∫_{-∞}^{∞} e^(-x²) dx = √π`.

In Lean: the integral is improper at both ends, and we split it at `m = 0` as in
`TechImproperBoth`. -/
@[book "thm:gaussian-integral"]
theorem tech_gaussian_integral :
    TechImproperBoth (fun x => exp (-x ^ 2)) atBot atTop 0 (√π) := by
  have hI : Integrable (fun x : ℝ => exp (-x ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  refine ⟨∫ x in Iic 0, exp (-x ^ 2), ∫ x in Ioi 0, exp (-x ^ 2),
    Eventually.of_forall fun _ => hI.intervalIntegrable,
    intervalIntegral_tendsto_integral_Iic 0 hI.integrableOn tendsto_id,
    Eventually.of_forall fun _ => hI.intervalIntegrable,
    intervalIntegral_tendsto_integral_Ioi 0 hI.integrableOn tendsto_id, ?_⟩
  rw [integral_Iic_add_Ioi hI.integrableOn hI.integrableOn]
  simpa using (integral_gaussian 1).symm

/-! ### The gamma function, Wallis's product and Stirling's formula -/

/-- The gamma function: for a real `x > 0`, `Γ(x) = ∫_0^∞ t^(x-1) e^(-t) dt`.

In Lean: the integral is Mathlib's integral over `(0, ∞)`. The improper integral of the book
converges to it (`techGamma_improper`), and it equals Mathlib's `Real.Gamma`
(`techGamma_eq_Gamma`). -/
@[book "def:gamma-function"]
noncomputable def techGamma (x : ℝ) : ℝ :=
  ∫ t in Ioi 0, t ^ (x - 1) * exp (-t)

theorem techGamma_integrableOn {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ (x - 1) * exp (-t)) (Ioi 0) := by
  simpa only [mul_comm] using Real.GammaIntegral_convergent hx

/-- For `x > 0`, the gamma function of the book is Mathlib's `Real.Gamma`. -/
theorem techGamma_eq_Gamma {x : ℝ} (hx : 0 < x) : techGamma x = Real.Gamma x := by
  rw [Real.Gamma_eq_integral hx, techGamma]
  simp only [mul_comm]

/-- For `x > 0`, the integral of the gamma function converges as an improper integral at both
ends, split at 1, and its value is `techGamma x`. -/
theorem techGamma_improper {x : ℝ} (hx : 0 < x) :
    TechImproperBoth (fun t => t ^ (x - 1) * exp (-t)) (𝓝[>] 0) atTop 1 (techGamma x) := by
  have hI := techGamma_integrableOn hx
  have h01 : IntervalIntegrable (fun t : ℝ => t ^ (x - 1) * exp (-t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (hI.mono_set Ioc_subset_Ioi_self)
  refine ⟨∫ t in (0 : ℝ)..1, t ^ (x - 1) * exp (-t), ∫ t in Ioi 1, t ^ (x - 1) * exp (-t),
    ?_, ?_, ?_, intervalIntegral_tendsto_integral_Ioi 1 (hI.mono_set (Ioi_subset_Ioi zero_le_one))
      tendsto_id, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with c hc
    exact h01.mono_set (by
      rw [uIcc_of_le hc.2.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hc.1.le le_rfl)
  · have hcont := (continuousOn_primitive_interval_left
      (((integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2
        (hI.mono_set Ioc_subset_Ioi_self)).mono_set
        (by rw [uIcc_of_le zero_le_one])))
    have h0 : (0 : ℝ) ∈ uIcc 0 1 := by simp
    refine ((hcont 0 h0).tendsto).mono_left (nhdsWithin_le_of_mem ?_)
    rw [uIcc_of_le zero_le_one]
    exact Icc_mem_nhdsGT one_pos
  · filter_upwards [eventually_gt_atTop 1] with d hd
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).2
      (hI.mono_set fun t ht => lt_trans one_pos ht.1)
  · rw [techGamma, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi zero_le_one)),
      intervalIntegral.integral_of_le zero_le_one]

/-- The gamma function extends the factorial: `Γ(1) = 1`, and `Γ(n + 1) = n Γ(n)` for each
integer `n ≥ 1`. So `Γ(n + 1) = n!` for each integer `n ≥ 0`. -/
@[book "prop:gamma-factorial"]
theorem tech_gamma_factorial :
    techGamma 1 = 1 ∧ (∀ n : ℕ, 1 ≤ n → techGamma (n + 1) = n * techGamma n) ∧
      ∀ n : ℕ, techGamma (n + 1) = n.factorial := by
  refine ⟨by rw [techGamma_eq_Gamma one_pos, Real.Gamma_one], fun n hn => ?_, fun n => ?_⟩
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    rw [techGamma_eq_Gamma (by positivity), techGamma_eq_Gamma hn', Real.Gamma_add_one hn'.ne']
  · rw [techGamma_eq_Gamma (by positivity), Real.Gamma_nat_eq_factorial]

/-- Wallis's product: `lim_{n → ∞} ∏_{k=1}^{n} (2k / (2k - 1)) (2k / (2k + 1)) = π / 2`, that
is `(2/1)(2/3)(4/3)(4/5)(6/5)(6/7)⋯ = π/2`. -/
@[book "thm:wallis-product"]
theorem tech_wallis_product :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.Icc 1 n,
      ((2 * k : ℝ) / (2 * k - 1) * ((2 * k) / (2 * k + 1)))) atTop (𝓝 (π / 2)) := by
  refine Real.tendsto_prod_pi_div_two.congr fun n => ?_
  rw [tech_prod_Icc_eq_prod_range
    (fun k : ℕ => (2 * k : ℝ) / (2 * k - 1) * ((2 * k) / (2 * k + 1)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  push_cast
  ring

/-- Stirling's formula: `lim_{n → ∞} n! / (√(2πn) (n/e)ⁿ) = 1`. Moreover, the ratio decreases
in `n`, so `n! ≥ √(2πn) (n/e)ⁿ` for each `n ≥ 1`. -/
@[book "thm:stirling"]
theorem tech_stirling :
    Tendsto (fun n : ℕ => (n.factorial : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n)) atTop (𝓝 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((n + 1).factorial : ℝ) / (√(2 * π * (n + 1 : ℕ)) * ((n + 1 : ℕ) / exp 1) ^ (n + 1)) ≤
        (n.factorial : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n)) ∧
    ∀ n : ℕ, 1 ≤ n → √(2 * π * n) * (n / exp 1) ^ n ≤ n.factorial := by
  have hpi : 0 < √π := Real.sqrt_pos.2 pi_pos
  have key : ∀ n : ℕ, (n.factorial : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n) =
      Stirling.stirlingSeq n / √π := fun n => by
    rw [Stirling.stirlingSeq, show (2 : ℝ) * π * n = π * (2 * n) by ring,
      Real.sqrt_mul pi_pos.le, div_div, mul_assoc, mul_comm (√π)]
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · simp only [key]
    simpa [hpi.ne'] using Stirling.tendsto_stirlingSeq_sqrt_pi.div_const √π
  · rw [key, key]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact div_le_div_of_nonneg_right (Stirling.stirlingSeq'_antitone (Nat.le_succ m)) hpi.le
  · have hpos : 0 < √(2 * π * n) * (n / exp 1) ^ n := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      positivity
    have h := Stirling.sqrt_pi_le_stirlingSeq (n := n) (by omega)
    have h1 : 1 ≤ (n.factorial : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n) := by
      rw [key, le_div_iff₀ hpi, one_mul]
      exact h
    exact (one_le_div hpos).1 h1

/-! ### Partial fractions -/

section PartialFractions

open Polynomial

theorem tech_eq_zero_of_degree_lt_zero {P : ℝ[X]} (h : P.degree < 0) : P = 0 :=
  degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 h)

/-- Splitting along a coprime factorization `G R` with a remainder of small degree. -/
theorem tech_split_coprime {P G R : ℝ[X]} (hG : G.Monic) (hR : R.Monic) (hcop : IsCoprime G R)
    (hP : P.degree < (G * R).degree) :
    ∃ P₁ P₂ : ℝ[X], P₁.degree < G.degree ∧ P₂.degree < R.degree ∧ P = P₁ * R + P₂ * G := by
  obtain ⟨u, v, huv⟩ := hcop
  have hdiv : (P * v) %ₘ G + G * ((P * v) /ₘ G) = P * v := modByMonic_add_div _ G
  have h1 : ((P * v) %ₘ G).degree < G.degree := degree_modByMonic_lt _ hG
  have heq : (P * u + (P * v) /ₘ G * R) * G = P - (P * v) %ₘ G * R := by
    linear_combination P * huv + R * hdiv
  refine ⟨(P * v) %ₘ G, P * u + (P * v) /ₘ G * R, h1, ?_, by linear_combination -heq⟩
  have hRbot : R.degree ≠ ⊥ := by simpa using hR.ne_zero
  have hGbot : G.degree ≠ ⊥ := by simpa using hG.ne_zero
  have h2 : ((P * v) %ₘ G * R).degree < (G * R).degree := by
    rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_right hRbot h1
  have h3 : ((P * u + (P * v) /ₘ G * R) * G).degree < (G * R).degree := by
    rw [heq]
    exact (degree_sub_le _ _).trans_lt (max_lt hP h2)
  rw [degree_mul, degree_mul, add_comm G.degree] at h3
  exact (WithBot.add_lt_add_iff_right hGbot).1 h3

/-- A fraction `P / gᵏ` with `deg P < deg gᵏ` is a sum of fractions `r_l / gˡ` with
`deg r_l < deg g`. -/
theorem tech_expand_pow {g : ℝ[X]} (hg : g.Monic) : ∀ (k : ℕ) (P : ℝ[X]),
    P.degree < (g ^ k).degree → ∃ r : ℕ → ℝ[X], (∀ l, (r l).degree < g.degree) ∧
      ∀ x, g.eval x ^ k ≠ 0 →
        P.eval x / g.eval x ^ k = ∑ l ∈ Finset.Icc 1 k, (r l).eval x / g.eval x ^ l := by
  have hgbot : g.degree ≠ ⊥ := by simpa using hg.ne_zero
  have hg0 : ⊥ < g.degree := bot_lt_iff_ne_bot.2 hgbot
  intro k
  induction k with
  | zero =>
    intro P hP
    rw [pow_zero, degree_one] at hP
    refine ⟨fun _ => 0, fun _ => by simpa using hg0, fun x _ => ?_⟩
    simp [tech_eq_zero_of_degree_lt_zero hP]
  | succ k ih =>
    intro P hP
    have hdiv : P %ₘ g + g * (P /ₘ g) = P := modByMonic_add_div P g
    have hrem : (P %ₘ g).degree < g.degree := degree_modByMonic_lt _ hg
    have hpow : g.degree ≤ (g ^ (k + 1)).degree :=
      degree_le_of_dvd (dvd_pow_self g (by omega : k + 1 ≠ 0)) (hg.pow (k + 1)).ne_zero
    have hq : (P /ₘ g).degree < (g ^ k).degree := by
      have h3 : (g * (P /ₘ g)).degree < (g ^ (k + 1)).degree := by
        have : g * (P /ₘ g) = P - P %ₘ g := by linear_combination hdiv
        rw [this]
        exact (degree_sub_le _ _).trans_lt (max_lt hP (hrem.trans_le hpow))
      rw [degree_mul, pow_succ', degree_mul] at h3
      exact (WithBot.add_lt_add_iff_left hgbot).1 h3
    obtain ⟨r, hr, hrx⟩ := ih _ hq
    refine ⟨Function.update r (k + 1) (P %ₘ g), fun l => ?_, fun x hx => ?_⟩
    · rcases eq_or_ne l (k + 1) with rfl | hl
      · simpa using hrem
      · simpa [hl] using hr l
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hsum : ∑ l ∈ Finset.Icc 1 k, (Function.update r (k + 1) (P %ₘ g) l).eval x /
          g.eval x ^ l = ∑ l ∈ Finset.Icc 1 k, (r l).eval x / g.eval x ^ l :=
        Finset.sum_congr rfl fun l hl => by
          rw [Function.update_of_ne (by simp at hl; omega)]
      have hx0 : g.eval x ≠ 0 := fun h => hx (by simp [h])
      rw [hsum, ← hrx x (pow_ne_zero _ hx0), Function.update_self]
      conv_lhs => rw [← hdiv]
      rw [eval_add, eval_mul]
      field_simp
      ring

/-- The polynomial `x² + p x + q`. -/
noncomputable def techQuad (p q : ℝ) : ℝ[X] :=
  X ^ 2 + C p * X + C q

theorem techQuad_eval (p q x : ℝ) : (techQuad p q).eval x = x ^ 2 + p * x + q := by
  simp [techQuad]

theorem techQuad_eq (p q : ℝ) : techQuad p q = C 1 * X ^ 2 + C p * X + C q := by
  simp [techQuad]

theorem techQuad_monic (p q : ℝ) : (techQuad p q).Monic := by
  rw [Monic, techQuad_eq, leadingCoeff_quadratic one_ne_zero]

theorem techQuad_natDegree (p q : ℝ) : (techQuad p q).natDegree = 2 := by
  rw [techQuad_eq, natDegree_quadratic one_ne_zero]

theorem techQuad_pos {p q : ℝ} (h : p ^ 2 < 4 * q) (x : ℝ) : 0 < x ^ 2 + p * x + q := by
  nlinarith [sq_nonneg (2 * x + p)]

theorem techQuad_irreducible {p q : ℝ} (h : p ^ 2 < 4 * q) : Irreducible (techQuad p q) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · rw [techQuad_natDegree]
    simp
  · rw [IsRoot, techQuad_eval] at hx
    exact (techQuad_pos h x).ne' hx

theorem tech_coprime_linear_quad (a : ℝ) {p q : ℝ} (h : p ^ 2 < 4 * q) :
    IsCoprime (X - C a) (techQuad p q) := by
  refine (irreducible_X_sub_C a).coprime_iff_not_dvd.2 fun hd => ?_
  rw [dvd_iff_isRoot, IsRoot, techQuad_eval] at hd
  exact (techQuad_pos h a).ne' hd

theorem tech_coprime_quad_quad {p q p' q' : ℝ} (h : p ^ 2 < 4 * q) (hne : (p, q) ≠ (p', q')) :
    IsCoprime (techQuad p q) (techQuad p' q') := by
  refine (techQuad_irreducible h).coprime_iff_not_dvd.2 fun hd => hne ?_
  have he := eq_of_monic_of_dvd_of_natDegree_le (techQuad_monic p q) (techQuad_monic p' q') hd
    (by rw [techQuad_natDegree, techQuad_natDegree])
  have h1 : p' = p := by
    simpa [techQuad, coeff_X, coeff_C] using congrArg (fun P => P.coeff 1) he
  have h0 : q' = q := by
    simpa [techQuad, coeff_X, coeff_C] using congrArg (fun P => P.coeff 0) he
  rw [h1, h0]

/-- Partial fractions for a product of powers of pairwise coprime monic polynomials. -/
theorem tech_partial_fractions_finset {ι : Type*} (g : ι → ℝ[X]) (k : ι → ℕ)
    (t : Finset ι) (hg : ∀ i ∈ t, (g i).Monic)
    (hcop : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → IsCoprime (g i) (g j)) (P : ℝ[X])
    (hP : P.degree < (∏ i ∈ t, g i ^ k i).degree) :
    ∃ r : ι → ℕ → ℝ[X], (∀ i ∈ t, ∀ l, (r i l).degree < (g i).degree) ∧
      ∀ x, (∏ i ∈ t, g i ^ k i).eval x ≠ 0 →
        P.eval x / (∏ i ∈ t, g i ^ k i).eval x =
          ∑ i ∈ t, ∑ l ∈ Finset.Icc 1 (k i), (r i l).eval x / (g i).eval x ^ l := by
  classical
  induction t using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.prod_empty, degree_one] at hP
    refine ⟨fun _ _ => 0, by simp, fun x _ => ?_⟩
    simp [tech_eq_zero_of_degree_lt_zero hP]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hP ⊢
    have hga : (g a).Monic := hg a (Finset.mem_insert_self a t)
    have hmon : (∏ i ∈ t, g i ^ k i).Monic :=
      monic_prod_of_monic _ _ fun i hi => (hg i (Finset.mem_insert_of_mem hi)).pow _
    have hc : IsCoprime (g a ^ k a) (∏ i ∈ t, g i ^ k i) :=
      IsCoprime.prod_right fun i hi => (hcop a (Finset.mem_insert_self a t) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))).pow
    obtain ⟨P₁, P₂, h1, h2, hPeq⟩ := tech_split_coprime (hga.pow _) hmon hc hP
    obtain ⟨r₁, hr₁, hx₁⟩ := tech_expand_pow hga (k a) P₁ h1
    obtain ⟨r₂, hr₂, hx₂⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      P₂ h2
    refine ⟨fun i => if i = a then r₁ else r₂ i, fun i hi l => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · simpa using hr₁ l
      · have : i ≠ a := fun h => ha (h ▸ hi')
        simpa [this] using hr₂ i hi' l
    · rw [eval_mul, eval_pow] at hx ⊢
      have hA : (g a).eval x ^ k a ≠ 0 := left_ne_zero_of_mul hx
      have hB : (∏ i ∈ t, g i ^ k i).eval x ≠ 0 := right_ne_zero_of_mul hx
      simp only [Finset.sum_insert ha, ↓reduceIte]
      have hsum : ∑ i ∈ t, ∑ l ∈ Finset.Icc 1 (k i),
          ((if i = a then r₁ else r₂ i) l).eval x / (g i).eval x ^ l =
            ∑ i ∈ t, ∑ l ∈ Finset.Icc 1 (k i), (r₂ i l).eval x / (g i).eval x ^ l :=
        Finset.sum_congr rfl fun i hi => by
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [hia]
      rw [hsum, ← hx₁ x hA, ← hx₂ x hB, hPeq, eval_add, eval_mul, eval_mul, eval_pow]
      field_simp

/-- Partial fractions: let `P` and `Q` be real polynomials, with `deg P < deg Q` and the leading
coefficient of `Q` equal to 1. Suppose that
`Q(x) = (x - a₁)^m₁ ⋯ (x - a_r)^m_r (x² + p₁ x + q₁)^n₁ ⋯ (x² + p_s x + q_s)^n_s`,
with distinct real numbers `aᵢ` and distinct irreducible quadratics `x² + p_j x + q_j`. Then
there are real numbers `A_ik`, `B_jk` and `C_jk` with
`P(x) / Q(x) = ∑_{i=1}^{r} ∑_{k=1}^{mᵢ} A_ik / (x - aᵢ)^k
  + ∑_{j=1}^{s} ∑_{k=1}^{n_j} (B_jk x + C_jk) / (x² + p_j x + q_j)^k`
for all `x` with `Q(x) ≠ 0`.

In Lean: `Q` is given as the product, which has the leading coefficient 1. The quadratic
`x² + p x + q` is irreducible when `p² < 4 q`. The indices run over `Fin r` and `Fin s`. -/
@[book "thm:partial-fractions"]
theorem tech_partial_fractions {r s : ℕ} (a : Fin r → ℝ) (m : Fin r → ℕ) (p q : Fin s → ℝ)
    (n : Fin s → ℕ) (ha : Function.Injective a) (hpq : Function.Injective fun j => (p j, q j))
    (hirr : ∀ j, p j ^ 2 < 4 * q j) (P Q : ℝ[X])
    (hQ : Q = (∏ i, (X - C (a i)) ^ m i) * ∏ j, (X ^ 2 + C (p j) * X + C (q j)) ^ n j)
    (hPQ : P.degree < Q.degree) :
    ∃ (A : Fin r → ℕ → ℝ) (B C : Fin s → ℕ → ℝ), ∀ x, Q.eval x ≠ 0 →
      P.eval x / Q.eval x = ∑ i, ∑ k ∈ Finset.Icc 1 (m i), A i k / (x - a i) ^ k +
        ∑ j, ∑ k ∈ Finset.Icc 1 (n j), (B j k * x + C j k) / (x ^ 2 + p j * x + q j) ^ k := by
  classical
  let g : Fin r ⊕ Fin s → ℝ[X] := Sum.elim (fun i => X - Polynomial.C (a i))
    (fun j => techQuad (p j) (q j))
  let k : Fin r ⊕ Fin s → ℕ := Sum.elim m n
  have hprod : Q = ∏ i, g i ^ k i := by
    rw [hQ, Fintype.prod_sum_type]
    rfl
  have hmon : ∀ i ∈ Finset.univ, (g i).Monic := by
    rintro (i | j) -
    exacts [monic_X_sub_C _, techQuad_monic _ _]
  have hcop : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → IsCoprime (g i) (g j) := by
    rintro (i | j) - (i' | j') - hne
    · exact pairwise_coprime_X_sub_C ha fun h => hne (congrArg Sum.inl h)
    · exact tech_coprime_linear_quad _ (hirr j')
    · exact (tech_coprime_linear_quad _ (hirr j)).symm
    · exact tech_coprime_quad_quad (hirr j) fun h => hne (congrArg Sum.inr (hpq h))
  rw [hprod] at hPQ
  obtain ⟨rr, hrr, hx⟩ := tech_partial_fractions_finset g k Finset.univ hmon hcop P hPQ
  refine ⟨fun i l => (rr (Sum.inl i) l).coeff 0, fun j l => (rr (Sum.inr j) l).coeff 1,
    fun j l => (rr (Sum.inr j) l).coeff 0, fun x hxQ => ?_⟩
  rw [hprod] at hxQ ⊢
  rw [hx x hxQ, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have hdeg := hrr (Sum.inl i) (Finset.mem_univ _) l
    simp only [g, Sum.elim_inl] at hdeg
    have h0 : (rr (Sum.inl i) l).natDegree = 0 := by
      by_cases h : rr (Sum.inl i) l = 0
      · simp [h]
      · have := natDegree_lt_natDegree h hdeg
        rw [natDegree_X_sub_C] at this
        omega
    rw [eq_C_of_natDegree_eq_zero h0]
    simp [g]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have hdeg := hrr (Sum.inr j) (Finset.mem_univ _) l
    simp only [g, Sum.elim_inr] at hdeg
    have h1 : (rr (Sum.inr j) l).natDegree ≤ 1 := by
      by_cases h : rr (Sum.inr j) l = 0
      · simp [h]
      · have := natDegree_lt_natDegree h hdeg
        rw [techQuad_natDegree] at this
        omega
    rw [eq_X_add_C_of_natDegree_le_one h1]
    simp [g, techQuad_eval]

end PartialFractions

/-! ### Antiderivatives of rational functions -/

section RationalAntiderivative

open Polynomial

/-- The functions of the corollary on rational functions:
`N(x)/D(x) + ∑ c ln|x - a| + ∑ c ln(x² + p x + q) + ∑ c arctan(α x + β)`. -/
noncomputable def techRatLogArctan (N D : ℝ[X]) (L₁ : List (ℝ × ℝ)) (L₂ L₃ : List (ℝ × ℝ × ℝ))
    (x : ℝ) : ℝ :=
  N.eval x / D.eval x + (L₁.map fun c => c.1 * Real.log |x - c.2|).sum +
    (L₂.map fun c => c.1 * Real.log (x ^ 2 + c.2.1 * x + c.2.2)).sum +
    (L₃.map fun c => c.1 * arctan (c.2.1 * x + c.2.2)).sum

/-- On the set `U`, the function `f` has an antiderivative of the form `techRatLogArctan`, with
irreducible quadratics inside the logarithms. -/
def TechRatAntideriv (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (N D : ℝ[X]) (L₁ : List (ℝ × ℝ)) (L₂ L₃ : List (ℝ × ℝ × ℝ)),
    (∀ c ∈ L₂, c.2.1 ^ 2 < 4 * c.2.2) ∧
      ∀ x ∈ U, D.eval x ≠ 0 ∧ HasDerivAt (techRatLogArctan N D L₁ L₂ L₃) (f x) x

theorem techRatAntideriv_congr {U : Set ℝ} {f g : ℝ → ℝ} (h : ∀ x ∈ U, f x = g x)
    (hf : TechRatAntideriv U f) : TechRatAntideriv U g := by
  obtain ⟨N, D, L₁, L₂, L₃, hL, hd⟩ := hf
  exact ⟨N, D, L₁, L₂, L₃, hL, fun x hx => ⟨(hd x hx).1, h x hx ▸ (hd x hx).2⟩⟩

theorem techRatAntideriv_rat {U : Set ℝ} {f : ℝ → ℝ} (N D : ℝ[X])
    (hD : ∀ x ∈ U, D.eval x ≠ 0)
    (h : ∀ x ∈ U, HasDerivAt (fun y => N.eval y / D.eval y) (f x) x) :
    TechRatAntideriv U f := by
  refine ⟨N, D, [], [], [], by simp, fun x hx => ⟨hD x hx, ?_⟩⟩
  have : techRatLogArctan N D [] [] [] = fun y => N.eval y / D.eval y := by
    funext y
    simp [techRatLogArctan]
  rw [this]
  exact h x hx

theorem techRatAntideriv_zero (U : Set ℝ) : TechRatAntideriv U fun _ => 0 :=
  techRatAntideriv_rat 0 1 (fun x _ => by simp) fun x _ => by
    simpa using hasDerivAt_const x (0 : ℝ)

theorem techRatAntideriv_add {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : TechRatAntideriv U f) (hg : TechRatAntideriv U g) :
    TechRatAntideriv U fun x => f x + g x := by
  obtain ⟨N, D, L₁, L₂, L₃, hL, hd⟩ := hf
  obtain ⟨N', D', L₁', L₂', L₃', hL', hd'⟩ := hg
  refine ⟨N * D' + N' * D, D * D', L₁ ++ L₁', L₂ ++ L₂', L₃ ++ L₃', ?_,
    fun x hx => ⟨?_, ?_⟩⟩
  · intro c hc
    rcases List.mem_append.1 hc with h | h
    exacts [hL c h, hL' c h]
  · rw [eval_mul]
    exact mul_ne_zero (hd x hx).1 (hd' x hx).1
  · refine ((hd x hx).2.add (hd' x hx).2).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    have h1 := (hd y hy).1
    have h2 := (hd' y hy).1
    simp only [Pi.add_apply, techRatLogArctan, List.map_append, List.sum_append, eval_add,
      eval_mul]
    field_simp
    ring

theorem techRatAntideriv_sum {U : Set ℝ} (hU : IsOpen U) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, TechRatAntideriv U (f i)) :
    TechRatAntideriv U fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using techRatAntideriv_zero U
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact techRatAntideriv_add hU (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem techRatAntideriv_poly {U : Set ℝ} (hU : IsOpen U) (P : ℝ[X]) :
    TechRatAntideriv U fun x => P.eval x := by
  have hmon : ∀ (c : ℝ) (i : ℕ), TechRatAntideriv U fun x => c * x ^ i := fun c i =>
    techRatAntideriv_rat (C (c / (i + 1)) * X ^ (i + 1)) 1 (fun x _ => by simp) fun x _ => by
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_one, div_one]
      convert (hasDerivAt_pow (i + 1) x).const_mul (c / (i + 1)) using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
  exact techRatAntideriv_congr (fun x _ => (eval_eq_sum_range x).symm)
    (techRatAntideriv_sum hU _ _ fun i _ => hmon (P.coeff i) i)

theorem techRatAntideriv_log {U : Set ℝ} (c a : ℝ) (ha : ∀ x ∈ U, x ≠ a) :
    TechRatAntideriv U fun x => c / (x - a) := by
  refine ⟨0, 1, [(c, a)], [], [], by simp, fun x hx => ⟨by simp, ?_⟩⟩
  have : techRatLogArctan 0 1 [(c, a)] [] [] = fun y => c * Real.log (y - a) := by
    funext y
    simp [techRatLogArctan, Real.log_abs]
  rw [this]
  convert (((hasDerivAt_id' x).sub_const a).log (sub_ne_zero.2 (ha x hx))).const_mul c using 1
  ring

theorem techRatAntideriv_inv_pow {U : Set ℝ} (c a : ℝ) (j : ℕ) (ha : ∀ x ∈ U, x ≠ a) :
    TechRatAntideriv U fun x => c / (x - a) ^ (j + 2) := by
  refine techRatAntideriv_rat (C (-c / (j + 1))) ((X - C a) ^ (j + 1)) (fun x hx => ?_)
    fun x hx => ?_
  · simpa [sub_eq_zero] using ha x hx
  · have hx' : x - a ≠ 0 := sub_ne_zero.2 (ha x hx)
    simp only [eval_C, eval_pow, eval_sub, eval_X]
    convert (hasDerivAt_const x (-c / (j + 1))).div
      (((hasDerivAt_id' x).sub_const a).pow (j + 1)) (pow_ne_zero _ hx') using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
    field_simp
    ring

theorem techRatAntideriv_linear_term {U : Set ℝ} (A a : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (ha : ∀ x ∈ U, x ≠ a) : TechRatAntideriv U fun x => A / (x - a) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases j with _ | j
  · exact techRatAntideriv_congr (fun x _ => by ring) (techRatAntideriv_log A a ha)
  · exact techRatAntideriv_congr (fun x _ => by ring) (techRatAntideriv_inv_pow A a j ha)

theorem tech_hasDerivAt_quad (p q x : ℝ) :
    HasDerivAt (fun y => y ^ 2 + p * y + q) (2 * x + p) x := by
  convert ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul p)).add_const q using 1
  norm_num

theorem techRatAntideriv_quad_log {U : Set ℝ} (c p q : ℝ) (h : p ^ 2 < 4 * q) :
    TechRatAntideriv U fun x => c * (2 * x + p) / (x ^ 2 + p * x + q) := by
  refine ⟨0, 1, [], [(c, p, q)], [], by simpa using h, fun x _ => ⟨by simp, ?_⟩⟩
  have : techRatLogArctan 0 1 [] [(c, p, q)] [] =
      fun y => c * Real.log (y ^ 2 + p * y + q) := by
    funext y
    simp [techRatLogArctan]
  rw [this]
  convert ((tech_hasDerivAt_quad p q x).log (techQuad_pos h x).ne').const_mul c using 1
  ring

theorem techRatAntideriv_quad_pow {U : Set ℝ} (c p q : ℝ) (j : ℕ) (h : p ^ 2 < 4 * q) :
    TechRatAntideriv U fun x => c * (2 * x + p) / (x ^ 2 + p * x + q) ^ (j + 2) := by
  refine techRatAntideriv_rat (C (-c / (j + 1))) (techQuad p q ^ (j + 1)) (fun x _ => ?_)
    fun x _ => ?_
  · rw [eval_pow, techQuad_eval]
    exact pow_ne_zero _ (techQuad_pos h x).ne'
  · simp only [eval_C, eval_pow, techQuad_eval]
    have hS := (techQuad_pos h x).ne'
    convert (hasDerivAt_const x (-c / (j + 1))).div ((tech_hasDerivAt_quad p q x).pow (j + 1))
      (pow_ne_zero _ hS) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
    generalize x ^ 2 + p * x + q = S at hS ⊢
    field_simp
    ring

theorem techRatAntideriv_arctan_pow {U : Set ℝ} (hU : IsOpen U) (α β : ℝ) (hα : α ≠ 0) :
    ∀ (j : ℕ) (c : ℝ), TechRatAntideriv U fun x => c / (1 + (α * x + β) ^ 2) ^ (j + 1) := by
  have hT : ∀ x, 0 < 1 + (α * x + β) ^ 2 := fun x => by positivity
  have hw : ∀ x, HasDerivAt (fun y => α * y + β) α x := fun x => by
    simpa using ((hasDerivAt_id' x).const_mul α).add_const β
  have hTd : ∀ x, HasDerivAt (fun y => 1 + (α * y + β) ^ 2) (2 * (α * x + β) * α) x :=
    fun x => by
      convert ((hw x).pow 2).const_add 1 using 1
      norm_num
  intro j
  induction j with
  | zero =>
    intro c
    refine ⟨0, 1, [], [], [(c / α, α, β)], by simp, fun x _ => ⟨by simp, ?_⟩⟩
    have : techRatLogArctan 0 1 [] [] [(c / α, α, β)] =
        fun y => c / α * arctan (α * y + β) := by
      funext y
      simp [techRatLogArctan]
    rw [this]
    convert ((hw x).arctan).const_mul (c / α) using 1
    have := (hT x).ne'
    field_simp
    ring
  | succ j ih =>
    intro c
    have hrat : TechRatAntideriv U fun x => c / (1 + (α * x + β) ^ 2) ^ (j + 2) -
        c * (2 * j + 1) / (2 * (j + 1)) / (1 + (α * x + β) ^ 2) ^ (j + 1) := by
      refine techRatAntideriv_rat (C (c / (2 * (j + 1) * α)) * (C α * X + C β))
        ((1 + (C α * X + C β) ^ 2) ^ (j + 1)) (fun x _ => ?_) fun x _ => ?_
      · simp only [eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
        exact pow_ne_zero _ (hT x).ne'
      · simp only [eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
        have hTx := (hT x).ne'
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        convert ((hasDerivAt_const x (c / (2 * (j + 1) * α))).mul (hw x)).div
          ((hTd x).pow (j + 1)) (pow_ne_zero _ hTx) using 1
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply,
          Pi.mul_apply]
        field_simp
        ring
    refine techRatAntideriv_congr (fun x _ => ?_)
      (techRatAntideriv_add hU hrat (ih (c * (2 * j + 1) / (2 * (j + 1)))))
    ring

theorem techRatAntideriv_quad_inv {U : Set ℝ} (hU : IsOpen U) (c p q : ℝ) (k : ℕ)
    (h : p ^ 2 < 4 * q) : TechRatAntideriv U fun x => c / (x ^ 2 + p * x + q) ^ (k + 1) := by
  obtain ⟨d, hd2, hd0⟩ : ∃ d : ℝ, d ^ 2 = q - p ^ 2 / 4 ∧ d ≠ 0 :=
    ⟨√(q - p ^ 2 / 4), Real.sq_sqrt (by linarith), (Real.sqrt_pos.2 (by linarith)).ne'⟩
  refine techRatAntideriv_congr (fun x _ => ?_) (techRatAntideriv_arctan_pow hU (1 / d)
    (p / (2 * d)) (one_div_ne_zero hd0) k (c / d ^ (2 * (k + 1))))
  have hS : x ^ 2 + p * x + q = d ^ 2 * (1 + (1 / d * x + p / (2 * d)) ^ 2) := by
    have : d ^ 2 * (1 + (1 / d * x + p / (2 * d)) ^ 2) = d ^ 2 + (x + p / 2) ^ 2 := by
      field_simp
    rw [this, hd2]
    ring
  rw [hS, mul_pow, ← pow_mul, div_div]

theorem techRatAntideriv_quad_term {U : Set ℝ} (hU : IsOpen U) (b c p q : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (h : p ^ 2 < 4 * q) :
    TechRatAntideriv U fun x => (b * x + c) / (x ^ 2 + p * x + q) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : TechRatAntideriv U fun x => b / 2 * (2 * x + p) / (x ^ 2 + p * x + q) ^ (j + 1) := by
    rcases j with _ | j
    · exact techRatAntideriv_congr (fun x _ => by ring) (techRatAntideriv_quad_log (b / 2) p q h)
    · exact techRatAntideriv_congr (fun x _ => by ring) (techRatAntideriv_quad_pow (b / 2) p q j h)
  refine techRatAntideriv_congr (fun x _ => ?_)
    (techRatAntideriv_add hU h1 (techRatAntideriv_quad_inv hU (c - b * p / 2) p q j h))
  ring

/-- Antiderivatives of rational functions: let `P / Q` be a rational function, with `Q` as in
the theorem on partial fractions. On each interval without a zero of `Q`, it has an
antiderivative that is a sum of a rational function, of multiples of `ln |x - a|` and
`ln(x² + p x + q)`, and of multiples of `arctan` of linear functions.

In Lean: the antiderivative is `techRatLogArctan N D L₁ L₂ L₃`, a rational function `N / D`
plus the sums over the lists `L₁` of pairs `(c, a)` (the terms `c ln |x - a|`), `L₂` of triples
`(c, p, q)` with `p² < 4 q` (the terms `c ln(x² + p x + q)`) and `L₃` of triples `(c, α, β)`
(the terms `c arctan(α x + β)`). One such function works on the whole set where `Q(x) ≠ 0`,
so on each interval without a zero of `Q`. The derivative is Mathlib's `HasDerivAt`. -/
@[book "cor:tech-rational-antiderivative"]
theorem tech_rational_antiderivative {r s : ℕ} (a : Fin r → ℝ) (m : Fin r → ℕ)
    (p q : Fin s → ℝ) (n : Fin s → ℕ) (ha : Function.Injective a)
    (hpq : Function.Injective fun j => (p j, q j)) (hirr : ∀ j, p j ^ 2 < 4 * q j) (P Q : ℝ[X])
    (hQ : Q = (∏ i, (X - C (a i)) ^ m i) * ∏ j, (X ^ 2 + C (p j) * X + C (q j)) ^ n j) :
    ∃ (N D : ℝ[X]) (L₁ : List (ℝ × ℝ)) (L₂ L₃ : List (ℝ × ℝ × ℝ)),
      (∀ c ∈ L₂, c.2.1 ^ 2 < 4 * c.2.2) ∧ ∀ x, Q.eval x ≠ 0 →
        D.eval x ≠ 0 ∧ HasDerivAt (techRatLogArctan N D L₁ L₂ L₃) (P.eval x / Q.eval x) x := by
  have hU : IsOpen {x : ℝ | Q.eval x ≠ 0} :=
    isOpen_ne_fun (Polynomial.continuous Q) continuous_const
  have hQm : Q.Monic := by
    rw [hQ]
    exact (monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _).mul
      (monic_prod_of_monic _ _ fun j _ => (techQuad_monic _ _).pow _)
  obtain ⟨A, B, Cc, hABC⟩ := tech_partial_fractions a m p q n ha hpq hirr (P %ₘ Q) Q hQ
    (degree_modByMonic_lt _ hQm)
  have hroot : ∀ i, 1 ≤ m i → ∀ x ∈ {x : ℝ | Q.eval x ≠ 0}, x ≠ a i := by
    intro i hi x hx hxa
    have hx' : Q.eval x ≠ 0 := hx
    apply hx'
    rw [hQ, eval_mul, eval_prod]
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
    rw [eval_pow, eval_sub, eval_X, eval_C, hxa, sub_self, zero_pow (by omega)]
  have h1 : TechRatAntideriv {x : ℝ | Q.eval x ≠ 0}
      fun x => ∑ i, ∑ k ∈ Finset.Icc 1 (m i), A i k / (x - a i) ^ k :=
    techRatAntideriv_sum hU _ _ fun i _ => techRatAntideriv_sum hU _ _ fun k hk =>
      techRatAntideriv_linear_term (A i k) (a i) k (Finset.mem_Icc.1 hk).1
        (hroot i ((Finset.mem_Icc.1 hk).1.trans (Finset.mem_Icc.1 hk).2))
  have h2 : TechRatAntideriv {x : ℝ | Q.eval x ≠ 0}
      fun x => ∑ j, ∑ k ∈ Finset.Icc 1 (n j), (B j k * x + Cc j k) /
        (x ^ 2 + p j * x + q j) ^ k :=
    techRatAntideriv_sum hU _ _ fun j _ => techRatAntideriv_sum hU _ _ fun k hk =>
      techRatAntideriv_quad_term hU (B j k) (Cc j k) (p j) (q j) k (Finset.mem_Icc.1 hk).1
        (hirr j)
  have hgood : TechRatAntideriv {x : ℝ | Q.eval x ≠ 0} fun x => P.eval x / Q.eval x := by
    refine techRatAntideriv_congr (fun x hx => ?_)
      (techRatAntideriv_add hU (techRatAntideriv_poly hU (P /ₘ Q)) (techRatAntideriv_add hU h1 h2))
    have hx' : Q.eval x ≠ 0 := hx
    rw [← hABC x hx']
    conv_rhs => rw [← modByMonic_add_div P Q]
    rw [eval_add, eval_mul]
    field_simp
    ring
  obtain ⟨N, D, L₁, L₂, L₃, hL, hd⟩ := hgood
  exact ⟨N, D, L₁, L₂, L₃, hL, fun x hx => hd x hx⟩

end RationalAntiderivative

end Math3.N1
