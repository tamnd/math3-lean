/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Math3.N5.Ch10RiemannMapping

/-!
# N5 Chapter 11: Entire Functions

The statements of Chapter 11 of N5 Complex Analysis. Orders and exponents of convergence take
values in `ℝ≥0∞`, so that a function or a sequence with no finite bound has the value `∞`.

These statements are not stated here: the orders of the zeros of a product of holomorphic
functions in `thm:ent-product-holomorphic`, the locally uniform convergence in
`prop:ent-cotangent` and `thm:ent-sine-product`, the bound for the elementary factors
`prop:ent-elementary-bound`, the factorization theorems of Weierstrass `thm:ent-weierstrass` and
Hadamard `thm:ent-hadamard`, the Mittag-Leffler theorem `thm:ent-mittag-leffler`,
`thm:ent-quotient`, `prop:ent-order-examples`,
`prop:ent-zero-count`, `cor:ent-noninteger-order`, `cor:ent-finite-blaschke` and the Blaschke
condition `thm:ent-blaschke-condition`.
-/

namespace Math3.N5

open Set Filter Topology Metric MeromorphicOn ComplexConjugate
open scoped ENNReal NNReal

/-! ### Infinite products -/

/-- The product `∏ p n` converges with the value `P` when only finitely many `p n` are `0`, and
for some `n₀` beyond the last zero factor the partial products `∏_{n₀ ≤ n < N} p n` tend to a
limit `Q ≠ 0`. Then `P = p 0 ⋯ p (n₀ - 1) · Q`. Mathlib's `HasProd` is a different notion, with
unordered products and with no condition on the limit. -/
@[book "def:ent-infinite-product"]
def HasInfiniteProdBook (p : ℕ → ℂ) (P : ℂ) : Prop :=
  ∃ n₀ : ℕ, (∀ n, n₀ ≤ n → p n ≠ 0) ∧ ∃ Q : ℂ, Q ≠ 0 ∧
    Tendsto (fun N => ∏ n ∈ Finset.Ico n₀ N, p n) atTop (𝓝 Q) ∧
      P = (∏ n ∈ Finset.range n₀, p n) * Q

/-- **Theorem (absolutely convergent products).** Let `∑ |a n| < ∞`. Then the product
`∏ (1 + a n)` converges. Its value is `0` exactly when `a n = -1` for some `n`.

In Lean: the second part is stated for every value `P` of the product. -/
@[book "thm:ent-product-convergence"]
theorem prod_one_add_converges_of_summable {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    (∃ P, HasInfiniteProdBook (fun n => 1 + a n) P) ∧
      ∀ P, HasInfiniteProdBook (fun n => 1 + a n) P → (P = 0 ↔ ∃ n, a n = -1) := by
  refine ⟨?_, fun P hP => ?_⟩
  · obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ha.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos))
    have hne : ∀ n, n₀ ≤ n → 1 + a n ≠ 0 := by
      intro n hn h
      have h1 : a n = -1 := by linear_combination h
      have h2 := hn₀ n hn
      rw [h1, norm_neg, norm_one] at h2
      exact lt_irrefl _ h2
    set b : ℕ → ℂ := fun k => a (k + n₀) with hb_def
    have hb : Summable fun k => ‖b k‖ := (summable_nat_add_iff n₀).2 ha
    have hQ : ∏' k, (1 + b k) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable (fun k => hne _ (Nat.le_add_left _ _)) hb
    have ht := (multipliable_one_add_of_summable hb).hasProd.tendsto_prod_nat
    refine ⟨_, n₀, hne, _, hQ, (ht.comp (tendsto_sub_atTop_nat n₀)).congr' ?_, rfl⟩
    refine Eventually.of_forall fun N => ?_
    change _ = ∏ n ∈ Finset.Ico n₀ N, (1 + a n)
    rw [Function.comp_apply, Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr rfl fun k _ => by simp only [hb_def, add_comm n₀ k]
  · obtain ⟨n₀, hne, Q, hQ, -, rfl⟩ := hP
    rw [mul_eq_zero, Finset.prod_eq_zero_iff]
    constructor
    · rintro (⟨n, -, h⟩ | h)
      · exact ⟨n, by linear_combination h⟩
      · exact absurd h hQ
    · rintro ⟨n, hn⟩
      have h0 : 1 + a n = 0 := by rw [hn]; ring
      exact Or.inl ⟨n, Finset.mem_range.2 (not_le.1 fun h => hne n h h0), h0⟩

/-- **Theorem (products of holomorphic functions).** Let `U` be open and `f n = 1 + g n`
holomorphic on `U`. Assume that `∑ sup_K |g n| < ∞` for each compact `K ⊆ U`. Then:

1. The partial products `F_N = f 0 ⋯ f (N - 1)` converge locally uniformly on `U` to a
   holomorphic function `F`.
2. A point `a ∈ U` is a zero of `F` exactly when it is a zero of some `f n`.
3. On the set where `F ≠ 0`, `F'/F = ∑ f n'/f n`, and the series converges locally uniformly
   there.

In Lean: the hypothesis on `K` is given as a summable sequence `u` with `|g n| ≤ u n` on `K`, which
is the same, since `sup_K |g n|` is the least such bound. The limit `F` is `z ↦ ∏' n, (1 + g n z)`.
Part 3 is the locally uniform convergence of the partial sums of `logDeriv (f n)` to `logDeriv F` on
the set where `F ≠ 0`.

Partial: The second sentence of part 2, that the order of a zero of `F` is the sum of its orders as
a zero of the `fₙ`, is left out. -/
@[book "thm:ent-product-holomorphic"]
theorem prod_one_add_holomorphic_of_summable {U : Set ℂ} (hU : IsOpen U) {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, DifferentiableOn ℂ (g n) U)
    (hsum : ∀ K ⊆ U, IsCompact K → ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ z ∈ K, ‖g n z‖ ≤ u n) :
    TendstoLocallyUniformlyOn (fun N z => ∏ n ∈ Finset.range N, (1 + g n z))
        (fun z => ∏' n, (1 + g n z)) atTop U ∧
      DifferentiableOn ℂ (fun z => ∏' n, (1 + g n z)) U ∧
      (∀ z ∈ U, (∏' n, (1 + g n z)) = 0 ↔ ∃ n, 1 + g n z = 0) ∧
      TendstoLocallyUniformlyOn
        (fun N z => ∑ n ∈ Finset.range N, logDeriv (fun w => 1 + g n w) z)
        (logDeriv fun z => ∏' n, (1 + g n z)) atTop {z | z ∈ U ∧ ∏' n, (1 + g n z) ≠ 0} := by
  set F : ℂ → ℂ := fun z => ∏' n, (1 + g n z) with hF_def
  have h1 : TendstoLocallyUniformlyOn (fun N z => ∏ n ∈ Finset.range N, (1 + g n z)) F
      atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    obtain ⟨u, hu, hle⟩ := hsum K hKU hK
    exact (Summable.hasProdUniformlyOn_nat_one_add hK hu
      (Eventually.of_forall fun n z hz => hle n z hz)
      fun n => (hg n).continuousOn.mono hKU).tendstoUniformlyOn_finsetRange
  have hFN : ∀ N, DifferentiableOn ℂ (fun z => ∏ n ∈ Finset.range N, (1 + g n z)) U :=
    fun N => DifferentiableOn.fun_finsetProd fun n _ => (hg n).const_add 1
  have h2 : DifferentiableOn ℂ F U := h1.differentiableOn (Eventually.of_forall hFN) hU
  have hzero : ∀ z ∈ U, F z = 0 ↔ ∃ n, 1 + g n z = 0 := by
    intro z hz
    constructor
    · intro h
      by_contra hne
      simp only [not_exists] at hne
      obtain ⟨u, hu, hle⟩ := hsum {z} (singleton_subset_iff.2 hz) isCompact_singleton
      have hs : Summable fun n => ‖g n z‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hle n z rfl) hu
      exact tprod_one_add_ne_zero_of_summable hne hs h
    · rintro ⟨n, hn⟩
      have h0 : Tendsto (fun N => ∏ m ∈ Finset.range N, (1 + g m z)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop n] with N hN
        exact (Finset.prod_eq_zero (Finset.mem_range.2 hN) hn).symm
      exact tendsto_nhds_unique (h1.tendsto_at hz) h0
  set S : Set ℂ := {z | z ∈ U ∧ F z ≠ 0} with hS_def
  have hSU : S ⊆ U := fun z hz => hz.1
  have hS : IsOpen S := h2.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hS0 : ∀ z ∈ S, ∀ n, 1 + g n z ≠ 0 := fun z hz n h => hz.2 ((hzero z hz.1).2 ⟨n, h⟩)
  have hFS := h1.mono hSU
  have hD := hFS.deriv (Eventually.of_forall fun N => (hFN N).mono hSU) hS
  have hFc : ContinuousOn F S := h2.continuousOn.mono hSU
  have hdc : ContinuousOn (deriv F) S := ((h2.mono hSU).analyticOnNhd hS).deriv.continuousOn
  have hq := hD.mul₀ (hFS.inv₀ hFc fun z hz => hz.2) hdc (hFc.inv₀ fun z hz => hz.2)
  refine ⟨h1, h2, hzero, (hq.congr fun N z hz => ?_).congr_right fun z hz => ?_⟩
  · have hl := logDeriv_fun_prod (s := Finset.range N) (f := fun n w => 1 + g n w) (x := z)
      (fun n _ => hS0 z hz n)
      (fun n _ => ((hg n).differentiableAt (hU.mem_nhds hz.1)).const_add 1)
    rw [← hl]
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, logDeriv_apply, div_eq_mul_inv]
  · simp only [Pi.mul_apply, Pi.inv_apply, logDeriv_apply, div_eq_mul_inv]

/-- **Proposition (partial fractions of the cotangent).** For `z ∈ ℂ \ ℤ`,
`π cot πz = 1/z + ∑_{n ≥ 1} (1/(z - n) + 1/(z + n))`, and this is the limit of the symmetric
sums `∑_{n=-N}^{N} 1/(z - n)`.

In Lean: Mathlib's `cot_series_rep` and `tendsto_logDeriv_euler_cot_sub`. The sum of the two
terms for `n` is `2z/(z² - n²)`. The symmetric sum `∑_{n=-N}^{N} 1/(z - n)` is written as
`1/z + ∑_{n=1}^{N} (1/(z - n) + 1/(z + n))`.

Partial: The claim that the series converges locally uniformly on `ℂ \ ℤ` is left out. -/
@[book "prop:ent-cotangent"]
theorem cotangent_partial_fractions {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Real.pi * Complex.cot (Real.pi * z) = 1 / z + ∑' n : ℕ+, (1 / (z - n) + 1 / (z + n)) ∧
      Tendsto (fun N : ℕ => 1 / z + ∑ j ∈ Finset.range N, (1 / (z - (j + 1)) + 1 / (z + (j + 1))))
        atTop (𝓝 (Real.pi * Complex.cot (Real.pi * z))) := by
  refine ⟨cot_series_rep hz, ?_⟩
  have h := (tendsto_logDeriv_euler_cot_sub hz).const_add (1 / z)
  rwa [add_sub_cancel] at h

/-- **Theorem (the sine product).** For all `z ∈ ℂ`, the partial products
`πz ∏_{n=1}^{N} (1 - z²/n²)` tend to `sin πz`.

In Lean: Mathlib's `Complex.tendsto_euler_sin_prod`.

Partial: That the partial products converge locally uniformly on `ℂ` is left out. -/
@[book "thm:ent-sine-product"]
theorem sine_product (z : ℂ) :
    Tendsto (fun N : ℕ => Real.pi * z * ∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.sin (Real.pi * z))) :=
  Complex.tendsto_euler_sin_prod z

/-! ### Weierstrass factorization -/

/-- The elementary factor `E_p(w) = (1 - w) exp(w + w²/2 + ⋯ + w^p/p)`, with `E_0(w) = 1 - w`. -/
@[book "def:ent-elementary-factor"]
noncomputable def elementaryFactorBook (p : ℕ) (w : ℂ) : ℂ :=
  (1 - w) * Complex.exp (∑ k ∈ Finset.Icc 1 p, w ^ k / k)

/-- **Theorem (Jensen's formula).** Let `f` be analytic on a neighbourhood of the closed disc
`D̄(c, |R|)`, with `f(c) ≠ 0`. Then the circle average of `log |f|` over `C(c, R)` is
`log |f(c)| + ∑ ord_u(f) log (R/|c - u|)`, with the sum over the zeros `u` in the disc.

In Lean: Mathlib's `AnalyticOnNhd.circleAverage_log_norm`, with the orders of the zeros given by
`MeromorphicOn.divisor`. Mathlib does not need the condition that `f` has no zeros on the
circle. -/
@[book "thm:ent-jensen"]
theorem jensen_formula {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall c |R|))
    (h₀ : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c R =
      ∑ᶠ u, divisor f (closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹) + Real.log ‖f c‖ :=
  hf.circleAverage_log_norm h₀

/-! ### The order of an entire function -/

/-- The order of an entire function `f`: the lower bound of the `λ ≥ 0` with
`|f(z)| ≤ exp(r^λ)` for `|z| ≤ r` and all large `r`. It is `∞` when there is no such `λ`. -/
@[book "def:ent-order"]
noncomputable def entireOrderBook (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨅ (l : ℝ≥0) (_ : ∀ᶠ r in atTop, ∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ Real.exp (r ^ (l : ℝ))), (l : ℝ≥0∞)

/-- The exponent of convergence of a sequence `a` of nonzero numbers with `|a n| → ∞`: the lower
bound of the `s > 0` with `∑ |a n|^(-s) < ∞`, and `∞` when there is no such `s`. -/
@[book "def:ent-exponent-convergence"]
noncomputable def exponentOfConvergenceBook (a : ℕ → ℂ) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : 0 < s ∧ Summable fun n => ‖a n‖ ^ (-(s : ℝ))), (s : ℝ≥0∞)

/-- The genus of a sequence `a` with a finite exponent of convergence: the least `p ≥ 0` with
`∑ |a n|^(-(p + 1)) < ∞`. -/
@[book "def:ent-genus"]
noncomputable def genusBook (a : ℕ → ℂ) : ℕ :=
  sInf {p : ℕ | Summable fun n => ‖a n‖ ^ (-((p : ℝ) + 1))}

/-! ### Blaschke products -/

/-- The finite Blaschke product `B(z) = e^{iθ} ∏_k (z - a_k)/(1 - ā_k z)` with the zeros
`a_1, …, a_n` in the unit disc. -/
@[book "def:ent-blaschke"]
noncomputable def finiteBlaschkeBook {n : ℕ} (θ : ℝ) (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (θ * Complex.I) * ∏ k, (z - a k) / (1 - conj (a k) * z)

end Math3.N5
