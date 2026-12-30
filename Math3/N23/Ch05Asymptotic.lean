/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Math3.Core

/-!
# N23 Chapter 5: Asymptotic expansions

The statements of Chapter 5 of N23 Special Functions, Asymptotics and Approximation that have a Lean
form: asymptotic scales and expansions, the uniqueness of the coefficients, and the rules for sums,
products and quotients of expansions in powers of `1/z`.

The point `z₀` and the set `D` of the book enter through a filter `l`. For a finite `z₀` the filter
is `𝓝[D \ {z₀}] z₀`, and for `z₀ = ∞` it is `cobounded ℂ ⊓ 𝓟 D`.

Integration term by term and Watson's lemma are in `Math3.N23.Ch05Watson`, differentiation and the
formal solution of a differential equation in `Math3.N23.Ch05Series`, the error of Euler's series
and the roots of equations in `Math3.N23.Ch05Roots`, and the theorem of Borel and Ritt in
`Math3.N23.Ch05BorelRitt`.

Not stated here: Watson's lemma in larger sectors and for loops, the true solutions of the
differential equation at infinity, and the Stokes phenomenon. The handbook gives the reasons.
-/

namespace Math3.N23

open Asymptotics Bornology Filter Finset Topology

variable {α : Type*} {l : Filter α}

/-- An *asymptotic scale* as `z → z₀` in `D` is a sequence `φ₀, φ₁, φ₂, …` of functions on `D` with
two properties: for each `n`, `φ_n(z) ≠ 0` for all `z ∈ D` near `z₀`, `z ≠ z₀`; and
`φ_{n+1} = o(φ_n)` as `z → z₀` in `D`, for each `n ≥ 0`. The filter `l` stands for `z → z₀` in
`D`. -/
@[book "def:asxp-scale"]
structure IsAsymptoticScale (l : Filter α) (φ : ℕ → α → ℂ) : Prop where
  /-- Each function of the scale has no zeros near the point. -/
  eventually_ne_zero : ∀ n, ∀ᶠ z in l, φ n z ≠ 0
  /-- Each function of the scale is small against the one before it. -/
  isLittleO_succ : ∀ n, φ (n + 1) =o[l] φ n

/-- Let `(φ_n)` be an asymptotic scale as `z → z₀` in `D`, let `f` be a function on `D`, and let
`a₀, a₁, …` be complex numbers. The series `∑ a_n φ_n` is an *asymptotic expansion* of `f` as
`z → z₀` in `D`, if for each integer `N ≥ 0`, `f - ∑_{n < N} a_n φ_n = O(φ_N)` as `z → z₀` in
`D`. -/
@[book "def:asxp-expansion"]
structure HasAsymptoticExpansion (l : Filter α) (φ : ℕ → α → ℂ) (f : α → ℂ) (a : ℕ → ℂ) :
    Prop where
  /-- The functions `φ_n` are a scale. -/
  isAsymptoticScale : IsAsymptoticScale l φ
  /-- The error after `N` terms has the size of the term with the index `N`. -/
  isBigO : ∀ N, (fun z => f z - ∑ n ∈ range N, a n * φ n z) =O[l] φ N

/-- Let `(φ_n)` be an asymptotic scale as `z → z₀` in `D`. If `f ∼ ∑ a_n φ_n`, then for each
`N ≥ 0`, `a_N` is the limit of `(f(z) - ∑_{n < N} a_n φ_n(z)) / φ_N(z)` for `z → z₀` in `D`.

Partial: This is the formula for the coefficients. The claim that there is at most one expansion is
left out here, it is `HasAsymptoticExpansion.unique`. -/
@[book "prop:asxp-unique"]
theorem HasAsymptoticExpansion.tendsto_div {φ : ℕ → α → ℂ} {f : α → ℂ} {a : ℕ → ℂ}
    (h : HasAsymptoticExpansion l φ f a) (N : ℕ) :
    Tendsto (fun z => (f z - ∑ n ∈ range N, a n * φ n z) / φ N z) l (𝓝 (a N)) := by
  have h1 := ((h.isBigO (N + 1)).trans_isLittleO
    (h.isAsymptoticScale.isLittleO_succ N)).tendsto_div_nhds_zero
  have h2 := h1.add_const (a N)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [h.isAsymptoticScale.eventually_ne_zero N] with z hz
  rw [sum_range_succ]
  field_simp
  ring

/-- A function has at most one asymptotic expansion in a given scale. The filter must not be
trivial, which says that `z₀` is a limit point of `D`.

Partial: This is the claim that there is at most one expansion. The formula for the coefficients is
left out here, it is `HasAsymptoticExpansion.tendsto_div`. -/
@[book "prop:asxp-unique"]
theorem HasAsymptoticExpansion.unique [l.NeBot] {φ : ℕ → α → ℂ} {f : α → ℂ} {a b : ℕ → ℂ}
    (ha : HasAsymptoticExpansion l φ f a) (hb : HasAsymptoticExpansion l φ f b) : a = b := by
  funext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    refine tendsto_nhds_unique (ha.tendsto_div N) ((hb.tendsto_div N).congr fun z => ?_)
    have h : ∑ n ∈ range N, b n * φ n z = ∑ n ∈ range N, a n * φ n z :=
      sum_congr rfl fun n hn => by rw [ih n (mem_range.1 hn)]
    simp only [h]

/-! ### Powers of a small function -/

variable {w : α → ℂ}

theorem tendsto_of_scale (h : IsAsymptoticScale l fun n z => w z ^ n) :
    Tendsto w l (𝓝 0) := by
  have h1 := h.isLittleO_succ 0
  simp only [zero_add, pow_one, pow_zero] at h1
  exact (isLittleO_one_iff ℂ).1 h1

/-- The polynomial with the coefficients `a_n` for `n < N`. -/
noncomputable def cutPoly (a : ℕ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ range N, Polynomial.C (a n) * Polynomial.X ^ n

theorem eval_cutPoly (a : ℕ → ℂ) (N : ℕ) (x : ℂ) :
    (cutPoly a N).eval x = ∑ n ∈ range N, a n * x ^ n := by
  simp [cutPoly, Polynomial.eval_finsetSum]

theorem coeff_cutPoly (a : ℕ → ℂ) {N d : ℕ} (hd : d < N) :
    (cutPoly a N).coeff d = a d := by
  rw [cutPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [hd]

theorem coeff_cutPoly_mul (a b : ℕ → ℂ) {N d : ℕ} (hd : d < N) :
    (cutPoly a N * cutPoly b N).coeff d = ∑ k ∈ range (d + 1), a k * b (d - k) := by
  rw [Polynomial.coeff_mul, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j)]
  refine sum_congr rfl fun x hx => ?_
  have h1 := mem_antidiagonal.1 hx
  rw [coeff_cutPoly a (by omega), coeff_cutPoly b (by omega)]

/-- A polynomial in `w` is bounded near the point. -/
theorem isBigO_eval_one (hw : Tendsto w l (𝓝 0)) (p : Polynomial ℂ) :
    (fun z => p.eval (w z)) =O[l] fun _ => (1 : ℂ) :=
  ((p.continuous.tendsto 0).comp hw).isBigO_one ℂ

/-- A polynomial in `w` without the powers below `N` is `O(w^N)`. -/
theorem isBigO_eval_pow (hw : Tendsto w l (𝓝 0)) {p : Polynomial ℂ} {N : ℕ}
    (hp : ∀ d < N, p.coeff d = 0) : (fun z => p.eval (w z)) =O[l] fun z => w z ^ N := by
  obtain ⟨q, rfl⟩ := Polynomial.X_pow_dvd_iff.2 hp
  have h1 := (isBigO_refl (fun z => w z ^ N) l).mul (isBigO_eval_one hw q)
  simpa using h1

theorem isBigO_one_of_expansion {f : α → ℂ} {a : ℕ → ℂ}
    (hf : HasAsymptoticExpansion l (fun n z => w z ^ n) f a) : f =O[l] fun _ => (1 : ℂ) := by
  simpa using hf.isBigO 0

theorem tendsto_of_expansion {f : α → ℂ} {a : ℕ → ℂ}
    (hf : HasAsymptoticExpansion l (fun n z => w z ^ n) f a) : Tendsto f l (𝓝 (a 0)) := by
  simpa using hf.tendsto_div 0

/-- Expansions in powers of a function `w` with the limit `0` can be multiplied. -/
theorem HasAsymptoticExpansion.mul {f g : α → ℂ} {a b : ℕ → ℂ}
    (hf : HasAsymptoticExpansion l (fun n z => w z ^ n) f a)
    (hg : HasAsymptoticExpansion l (fun n z => w z ^ n) g b) :
    HasAsymptoticExpansion l (fun n z => w z ^ n) (fun z => f z * g z)
      (fun n => ∑ k ∈ range (n + 1), a k * b (n - k)) := by
  refine ⟨hf.isAsymptoticScale, fun N => ?_⟩
  have hw := tendsto_of_scale hf.isAsymptoticScale
  have h1 := (isBigO_one_of_expansion hf).mul (hg.isBigO N)
  have h2 := (isBigO_eval_one hw (cutPoly b N)).mul (hf.isBigO N)
  have h3 : (fun z => (cutPoly a N * cutPoly b N -
      cutPoly (fun n => ∑ k ∈ range (n + 1), a k * b (n - k)) N).eval (w z)) =O[l]
        fun z => w z ^ N := by
    refine isBigO_eval_pow hw fun d hd => ?_
    rw [Polynomial.coeff_sub, coeff_cutPoly_mul a b hd, coeff_cutPoly _ hd, sub_self]
  simp only [one_mul] at h1 h2
  refine ((h1.add h2).add h3).congr_left fun z => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_cutPoly]
  ring

/-- Expansions in powers of a function `w` with the limit `0` can be divided, if the constant term
of the denominator is not `0`. -/
theorem HasAsymptoticExpansion.div {f g : α → ℂ} {a b d : ℕ → ℂ}
    (hf : HasAsymptoticExpansion l (fun n z => w z ^ n) f a)
    (hg : HasAsymptoticExpansion l (fun n z => w z ^ n) g b) (hb : b 0 ≠ 0)
    (hd : ∀ n, d n = 1 / b 0 * (a n - ∑ k ∈ Icc 1 n, b k * d (n - k))) :
    (∀ᶠ z in l, g z ≠ 0) ∧
      HasAsymptoticExpansion l (fun n z => w z ^ n) (fun z => f z / g z) d := by
  have hw := tendsto_of_scale hf.isAsymptoticScale
  have ht := tendsto_of_expansion hg
  have hne : ∀ᶠ z in l, g z ≠ 0 := ht.eventually_ne hb
  refine ⟨hne, hf.isAsymptoticScale, fun N => ?_⟩
  have hsum (n : ℕ) : ∑ k ∈ range (n + 1), b k * d (n - k) = a n := by
    have h1 : ∑ k ∈ Icc 1 n, b k * d (n - k) = ∑ k ∈ range n, b (k + 1) * d (n - (k + 1)) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine sum_congr rfl fun k _ => ?_
      rw [add_comm 1 k]
    rw [sum_range_succ', ← h1, Nat.sub_zero, hd n]
    field_simp
    ring
  have h1 : (fun z => (cutPoly a N - cutPoly b N * cutPoly d N).eval (w z)) =O[l]
      fun z => w z ^ N := by
    refine isBigO_eval_pow hw fun m hm => ?_
    rw [Polynomial.coeff_sub, coeff_cutPoly_mul b d hm, coeff_cutPoly _ hm, hsum, sub_self]
  have h2 := (isBigO_eval_one hw (cutPoly d N)).mul (hg.isBigO N)
  simp only [one_mul] at h2
  have h3 := ((ht.inv₀ hb).isBigO_one ℂ).mul (((hf.isBigO N).add h1).sub h2)
  simp only [one_mul] at h3
  refine h3.congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with z hz
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_cutPoly]
  field_simp
  ring

/-- The recursion for the coefficients of a quotient has a solution. -/
theorem exists_quotient_coeff (a b : ℕ → ℂ) :
    ∃ d : ℕ → ℂ, ∀ n, d n = 1 / b 0 * (a n - ∑ k ∈ Icc 1 n, b k * d (n - k)) := by
  refine ⟨fun n => Nat.strongRec (motive := fun _ => ℂ) (fun n ih => 1 / b 0 * (a n -
    ∑ k ∈ (Icc 1 n).attach, b k * ih (n - k) (by have := mem_Icc.1 k.2; omega))) n, fun n => ?_⟩
  simp only
  conv_lhs => rw [Nat.strongRec_eq]
  rw [← sum_attach (Icc 1 n)]

/-! ### Powers of `1/z` -/

/-- The powers `z^{-n}` are a scale as `z → ∞` in `D`. -/
theorem isAsymptoticScale_inv_pow (D : Set ℂ) :
    IsAsymptoticScale (cobounded ℂ ⊓ 𝓟 D) fun n z => z⁻¹ ^ n := by
  have h0 : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ ⊓ 𝓟 D) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  refine ⟨fun n => ?_, fun n => ?_⟩
  · filter_upwards [(eventually_ne_cobounded (0 : ℂ)).filter_mono inf_le_left] with z hz
    exact pow_ne_zero n (inv_ne_zero hz)
  · have h1 := ((isLittleO_one_iff ℂ).2 h0).mul_isBigO
      (isBigO_refl (fun z : ℂ => z⁻¹ ^ n) (cobounded ℂ ⊓ 𝓟 D))
    simpa only [one_mul, ← pow_succ'] using h1

/-- Let `f ∼ ∑ a_n z^{-n}` and `g ∼ ∑ b_n z^{-n}` as `z → ∞` in `D`. For `α, β ∈ ℂ`,
`α f + β g ∼ ∑ (α a_n + β b_n) z^{-n}`.

Partial: This is part 1 of the proposition. Part 2 is `asxp_algebra_mul`, and part 3 is
`asxp_algebra_div`. -/
@[book "prop:asxp-algebra"]
theorem asxp_algebra_linear {D : Set ℂ} {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) f a)
    (hg : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) g b) (s t : ℂ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n)
      (fun z => s * f z + t * g z) (fun n => s * a n + t * b n) := by
  refine ⟨hf.isAsymptoticScale, fun N => ?_⟩
  refine (((hf.isBigO N).const_mul_left s).add ((hg.isBigO N).const_mul_left t)).congr_left
    fun z => ?_
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

/-- Let `f ∼ ∑ a_n z^{-n}` and `g ∼ ∑ b_n z^{-n}` as `z → ∞` in `D`. Then `f g ∼ ∑ c_n z^{-n}` with
`c_n = ∑_{k ≤ n} a_k b_{n-k}`.

Partial: This is part 2 of the proposition. Part 1 is `asxp_algebra_linear`, and part 3 is
`asxp_algebra_div`. -/
@[book "prop:asxp-algebra"]
theorem asxp_algebra_mul {D : Set ℂ} {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) f a)
    (hg : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) g b) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) (fun z => f z * g z)
      (fun n => ∑ k ∈ range (n + 1), a k * b (n - k)) :=
  hf.mul hg

/-- Let `f ∼ ∑ a_n z^{-n}` and `g ∼ ∑ b_n z^{-n}` as `z → ∞` in `D`. If `b₀ ≠ 0`, then `g` has no
zeros near `∞` in `D`, and `f / g ∼ ∑ d_n z^{-n}`, where `d₀ = a₀ / b₀` and
`d_n = (a_n - ∑_{1 ≤ k ≤ n} b_k d_{n-k}) / b₀` for `n ≥ 1`. For `n = 0` the sum in the hypothesis
`hd` is empty, and such a `d` exists by `exists_quotient_coeff`.

Partial: This is part 3 of the proposition. Part 1 is `asxp_algebra_linear`, and part 2 is
`asxp_algebra_mul`. -/
@[book "prop:asxp-algebra"]
theorem asxp_algebra_div {D : Set ℂ} {f g : ℂ → ℂ} {a b d : ℕ → ℂ}
    (hf : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) f a)
    (hg : HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) g b) (hb : b 0 ≠ 0)
    (hd : ∀ n, d n = 1 / b 0 * (a n - ∑ k ∈ Icc 1 n, b k * d (n - k))) :
    (∀ᶠ z in cobounded ℂ ⊓ 𝓟 D, g z ≠ 0) ∧
      HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 D) (fun n z => z⁻¹ ^ n) (fun z => f z / g z) d :=
  hf.div hg hb hd

end Math3.N23
