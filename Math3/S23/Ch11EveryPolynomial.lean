/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Polynomial
import Math3.Core

/-!
# S23 Chapter 11: Every polynomial has a root

Polynomials with complex coefficients are `ℂ[X]`. A polynomial with real coefficients is a
`q : ℝ[X]`, and its value at a complex number `z` is `aeval z q`. The roots of `p`, each as often
as its multiplicity, are the multiset `p.roots`.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

open Complex ComplexConjugate Polynomial
open scoped Real

/-- The polynomial `p(z) = aₙ zⁿ + aₙ₋₁ zⁿ⁻¹ + ⋯ + a₁ z + a₀` with the complex coefficients
`a₀, a₁, …, aₙ`. -/
@[book "def:fta-polynomial"]
noncomputable def poly (a : ℕ → ℂ) (n : ℕ) : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C (a k) * X ^ k

/-- The value of `poly a n` at `z` is `∑ aₖ zᵏ`, its coefficients are the `aₖ`, and for `aₙ ≠ 0`
its degree is `n` and its leading coefficient is `aₙ`. A root is a `c` with `p(c) = 0`, which is
Mathlib's `IsRoot`. -/
theorem poly_spec (a : ℕ → ℂ) (n : ℕ) :
    (∀ z : ℂ, (poly a n).eval z = ∑ k ∈ Finset.range (n + 1), a k * z ^ k) ∧
      (∀ k ≤ n, (poly a n).coeff k = a k) ∧
      (a n ≠ 0 → (poly a n).natDegree = n ∧ (poly a n).leadingCoeff = a n) ∧
      ∀ c : ℂ, (poly a n).IsRoot c ↔ (poly a n).eval c = 0 := by
  have hc : ∀ k ≤ n, (poly a n).coeff k = a k := by
    intro k hk
    simp [poly, Nat.lt_succ_of_le hk]
  refine ⟨fun z => by simp [poly, eval_finsetSum], hc, fun ha => ?_, fun c => Iff.rfl⟩
  have hd : (poly a n).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hc n le_rfl]; exact ha)
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (natDegree_C_mul_X_pow_le (a k) k).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  exact ⟨hd, by rw [leadingCoeff, hd, hc n le_rfl]⟩

/-- `p(c) = 0` exactly when `p(z) = (z - c) q(z)` for a polynomial `q`. -/
theorem fta_factor (p : ℂ[X]) (c : ℂ) : p.IsRoot c ↔ ∃ q : ℂ[X], p = (X - C c) * q :=
  dvd_iff_isRoot.symm

/-- Part of `thm:fta-factor`: if `p = (z - c) q`, then `q` has degree one less than `p` and the same
leading coefficient. -/
theorem fta_factor_degree {p q : ℂ[X]} (c : ℂ) (h : p = (X - C c) * q) :
    q.natDegree = p.natDegree - 1 ∧ q.leadingCoeff = p.leadingCoeff := by
  subst h
  refine ⟨?_, by rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul]⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [natDegree_mul (X_sub_C_ne_zero c) hq, natDegree_X_sub_C]
    omega

/-- **Theorem (Factor theorem).** Let `p` be a polynomial of degree `n ≥ 1` with complex
coefficients, and let `c` be a complex number. Then `p(c) = 0` exactly when `p(z) = (z - c) q(z)`
for a polynomial `q` of degree `n - 1`. The leading coefficient of `q` is the leading coefficient
of `p`.

In Lean: the degree is `natDegree`. The statement holds for each polynomial `p`, so the
condition `n ≥ 1` is left out. -/
@[book "thm:fta-factor"]
theorem fta_factor_quotient (p : ℂ[X]) (c : ℂ) :
    p.IsRoot c ↔ ∃ q : ℂ[X], p = (X - C c) * q ∧ q.natDegree = p.natDegree - 1 ∧
      q.leadingCoeff = p.leadingCoeff := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (fta_factor p c).mp h
    exact ⟨q, hq, fta_factor_degree c hq⟩
  · rintro ⟨q, hq, -⟩
    exact (fta_factor p c).mpr ⟨q, hq⟩

/-- A polynomial `p ≠ 0` of degree `n` has at most `n` different roots. -/
@[book "cor:fta-at-most-n"]
theorem fta_at_most_n (p : ℂ[X]) (hp : p ≠ 0) (s : Finset ℂ) (hs : ∀ z ∈ s, p.IsRoot z) :
    s.card ≤ p.natDegree :=
  calc s.card ≤ p.roots.toFinset.card :=
        Finset.card_le_card fun z hz => by
          rw [Multiset.mem_toFinset, mem_roots hp]
          exact hs z hz
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

/-- Every polynomial of degree `n ≥ 1` with complex coefficients has a
complex root. -/
@[book "thm:fta-fundamental"]
theorem fta_fundamental (p : ℂ[X]) (hp : 1 ≤ p.natDegree) : ∃ z : ℂ, p.IsRoot z :=
  Complex.exists_root (natDegree_pos_iff_degree_pos.mp hp)

/-- `p` has `n` roots counted with multiplicity, and
`p(z) = aₙ (z - z₁) ⋯ (z - zₙ)`. -/
@[book "cor:fta-linear-factors"]
theorem fta_linear_factors (p : ℂ[X]) :
    Multiset.card p.roots = p.natDegree ∧
      C p.leadingCoeff * (p.roots.map fun z => X - C z).prod = p := by
  have h : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  exact ⟨h, C_leadingCoeff_mul_prod_multiset_X_sub_C h⟩

/-- If `c` is a root of a polynomial with real coefficients, so is
`c̄`. -/
@[book "thm:fta-conjugate-roots"]
theorem fta_conjugate_roots (q : ℝ[X]) (c : ℂ) (h : aeval c q = 0) : aeval (conj c) q = 0 := by
  rw [Polynomial.aeval_conj, h, map_zero]

/-- A polynomial with real coefficients that has no real root has even degree. -/
theorem even_natDegree_of_no_root (p : ℝ[X]) (hp : p ≠ 0) (hroot : ∀ x : ℝ, ¬p.IsRoot x) :
    Even p.natDegree := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hp
  | unit u hu => rw [natDegree_eq_zero_of_isUnit hu]; exact ⟨0, rfl⟩
  | mul p i hp0 hi ih =>
    have hi0 : i ≠ 0 := hi.ne_zero
    rw [natDegree_mul hi0 hp0]
    have hpos : 0 < i.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
    have hne1 : i.natDegree ≠ 1 := by
      intro h1
      obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
        (by exact_mod_cast (degree_eq_iff_natDegree_eq hi0).mpr h1)
      exact hroot x (by rw [IsRoot, eval_mul, hx.eq_zero, zero_mul])
    have h2 : i.natDegree = 2 := by
      have := hi.natDegree_le_two
      omega
    rw [h2]
    exact even_two.add (ih hp0 fun x hx => hroot x (by rw [IsRoot, eval_mul, hx.eq_zero, mul_zero]))

/-- Every polynomial of odd degree with real coefficients has a real root. -/
@[book "cor:fta-odd-degree"]
theorem fta_odd_degree (q : ℝ[X]) (hq : Odd q.natDegree) : ∃ x : ℝ, q.IsRoot x := by
  by_contra hno
  simp only [not_exists] at hno
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  exact (Nat.not_even_iff_odd.mpr hq) (even_natDegree_of_no_root q hq0 hno)

/-- An irreducible real polynomial is `l (x - r)` or `l (x² + bx + d)` with `b² - 4d < 0`, for a
real `l ≠ 0`. -/
theorem irreducible_real_form {i : ℝ[X]} (hi : Irreducible i) :
    (∃ l r : ℝ, l ≠ 0 ∧ i = C l * (X - C r)) ∨
      ∃ l b d : ℝ, l ≠ 0 ∧ b ^ 2 - 4 * d < 0 ∧ i = C l * (X ^ 2 + C b * X + C d) := by
  have hi0 : i ≠ 0 := hi.ne_zero
  have hpos : 0 < i.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have hle := hi.natDegree_le_two
  have hlc : i.coeff i.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hi0
  rcases (show i.natDegree = 1 ∨ i.natDegree = 2 by omega) with h | h
  · left
    rw [h] at hlc
    refine ⟨i.coeff 1, -(i.coeff 0 / i.coeff 1), hlc, ?_⟩
    have e : i.coeff 1 * (i.coeff 0 / i.coeff 1) = i.coeff 0 := by field_simp
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.le]
    rw [map_neg, sub_neg_eq_add, mul_add, ← C_mul, e]
  · right
    rw [h] at hlc
    set l := i.coeff 2
    set c1 := i.coeff 1
    set c0 := i.coeff 0
    have hform : i = C c0 * X ^ 0 + C c1 * X ^ 1 + C l * X ^ 2 := by
      have := as_sum_range' i 3 (by omega)
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        ← C_mul_X_pow_eq_monomial] using this
    have e1 : C l * C (c1 / l) = C c1 := by rw [← C_mul]; congr 1; field_simp
    have e0 : C l * C (c0 / l) = C c0 := by rw [← C_mul]; congr 1; field_simp
    have hq : i = C l * (X ^ 2 + C (c1 / l) * X + C (c0 / l)) := by
      rw [hform]
      linear_combination (-X) * e1 - e0
    refine ⟨l, c1 / l, c0 / l, hlc, ?_, hq⟩
    by_contra hd
    have hd' : 0 ≤ (c1 / l) ^ 2 - 4 * (c0 / l) := le_of_not_gt hd
    set s := Real.sqrt ((c1 / l) ^ 2 - 4 * (c0 / l))
    have hs : s ^ 2 = (c1 / l) ^ 2 - 4 * (c0 / l) := Real.sq_sqrt hd'
    have hroot : i.IsRoot ((-(c1 / l) + s) / 2) := by
      rw [IsRoot, hq]
      simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
      linear_combination (l / 4) * hs
    have h1 := degree_eq_one_of_irreducible_of_root hi hroot
    have h1' : i.natDegree = 1 := natDegree_eq_of_degree_eq_some h1
    omega

/-- Every polynomial of degree `n ≥ 1` with real coefficients is a real number `c` times real
factors `x - r` and real factors `x² + bx + d` with `b² - 4d < 0`. -/
@[book "cor:fta-real-factors"]
theorem fta_real_factors (q : ℝ[X]) (hq : 0 < q.natDegree) :
    ∃ (c : ℝ) (rs : Multiset ℝ) (bd : Multiset (ℝ × ℝ)), (∀ x ∈ bd, x.1 ^ 2 - 4 * x.2 < 0) ∧
      q = C c * (rs.map fun r => X - C r).prod *
        (bd.map fun x => X ^ 2 + C x.1 * X + C x.2).prod := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  clear hq
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hq0
  | unit u hu =>
    refine ⟨u.coeff 0, 0, 0, by simp, ?_⟩
    simpa using eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
  | mul p i hp0 hi ih =>
    obtain ⟨c, rs, bd, hbd, hp⟩ := ih hp0
    rcases irreducible_real_form hi with ⟨l, r, -, hi'⟩ | ⟨l, b, d, -, hdisc, hi'⟩
    · refine ⟨l * c, r ::ₘ rs, bd, hbd, ?_⟩
      rw [hi', hp, Multiset.map_cons, Multiset.prod_cons, C_mul]
      ring
    · refine ⟨l * c, rs, (b, d) ::ₘ bd, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hdisc
        · exact hbd x hx
      · rw [hi', hp, Multiset.map_cons, Multiset.prod_cons, C_mul]
        ring

/-- The winding number: the curve `γ` on `0 ≤ t ≤ 2π` avoids `0` and has a continuous argument
`θ` whose total change is `2πm`. -/
def Winds (γ : ℝ → ℂ) (m : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 (2 * π)) ∧
    (∀ t ∈ Set.Icc 0 (2 * π), γ t ≠ 0 ∧ γ t = ‖γ t‖ * exp (θ t * I)) ∧
    θ (2 * π) - θ 0 = 2 * π * m

/-- The leash: if the closed curve `u` winds `m` times around `0` and `|γ - u| < |u|` all the way,
then the closed curve `γ` winds `m` times around `0` too. -/
theorem winds_of_leash {γ u : ℝ → ℂ} {m : ℤ} (hu : Winds u m)
    (hγc : ContinuousOn γ (Set.Icc 0 (2 * π))) (huc : ContinuousOn u (Set.Icc 0 (2 * π)))
    (hleash : ∀ t ∈ Set.Icc 0 (2 * π), ‖γ t - u t‖ < ‖u t‖) (hγ : γ (2 * π) = γ 0)
    (hu2 : u (2 * π) = u 0) : Winds γ m := by
  obtain ⟨φ, hφc, hφ, hφe⟩ := hu
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ → ℂ, q = fun t => γ t / u t := ⟨_, rfl⟩
  have hqt : ∀ t, q t = γ t / u t := fun t => by rw [hq_def]
  have hq : ∀ t ∈ Set.Icc 0 (2 * π), q t ∈ slitPlane := by
    intro t ht
    have hu0 := (hφ t ht).1
    apply ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm, hqt,
      show γ t / u t - 1 = (γ t - u t) / u t by field_simp, norm_div,
      div_lt_one (norm_pos_iff.mpr hu0)]
    exact hleash t ht
  have hqc : ContinuousOn q (Set.Icc 0 (2 * π)) := by
    rw [hq_def]
    exact hγc.div huc fun t ht => (hφ t ht).1
  refine ⟨fun t => φ t + arg (q t), ?_, fun t ht => ?_, ?_⟩
  · exact hφc.add fun t ht => (continuousAt_arg (hq t ht)).comp_continuousWithinAt (hqc t ht)
  · have hu0 := (hφ t ht).1
    have huφ := (hφ t ht).2
    have hγq : γ t = u t * q t := by rw [hqt]; field_simp
    have hq0 : q t ≠ 0 := slitPlane_ne_zero (hq t ht)
    refine ⟨by rw [hγq]; exact mul_ne_zero hu0 hq0, ?_⟩
    rw [hγq, norm_mul, ofReal_mul, ofReal_add, add_mul, exp_add]
    conv_lhs => rw [huφ, ← norm_mul_exp_arg_mul_I (q t)]
    ring
  · have hqe : q (2 * π) = q 0 := by rw [hqt, hqt, hγ, hu2]
    beta_reduce
    rw [hqe]
    linarith

/-- Small circles: let `a₀ ≠ 0`, `L = |a₁| + ⋯ + |aₙ|` and `0 < r ≤ 1` with `rL < |a₀|`. On the
circle `|z| = r` the value `p(z)` stays in the disc with centre `a₀` and radius `|a₀|`, so the
image of the circle winds `0` times around `0`. -/
@[book "lem:fta-small"]
theorem fta_small (a : ℕ → ℂ) (n : ℕ) (ha0 : a 0 ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hL : r * ∑ k ∈ Finset.range n, ‖a (k + 1)‖ < ‖a 0‖) :
    (∀ z : ℂ, ‖z‖ = r → ‖(poly a n).eval z - a 0‖ < ‖a 0‖) ∧
      Winds (fun t => (poly a n).eval (r * exp (t * I))) 0 := by
  have hdisc : ∀ z : ℂ, ‖z‖ = r → ‖(poly a n).eval z - a 0‖ < ‖a 0‖ := by
    intro z hz
    rw [(poly_spec a n).1, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    calc ‖∑ k ∈ Finset.range n, a (k + 1) * z ^ (k + 1)‖
        ≤ ∑ k ∈ Finset.range n, ‖a (k + 1) * z ^ (k + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖a (k + 1)‖ * r := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, norm_pow, hz]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hr0.le hr1 (Nat.succ_ne_zero k))
          (norm_nonneg _)
      _ = r * ∑ k ∈ Finset.range n, ‖a (k + 1)‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
      _ < ‖a 0‖ := hL
  refine ⟨hdisc, ?_⟩
  have hz : ∀ t : ℝ, ‖(r : ℂ) * exp (t * I)‖ = r := fun t => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr0.le]
  have hclosed : (r : ℂ) * exp (↑(2 * π) * I) = r * exp (↑(0 : ℝ) * I) := by
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  refine winds_of_leash (u := fun _ => a 0) ⟨fun _ => arg (a 0), continuousOn_const,
    fun _ _ => ⟨ha0, (norm_mul_exp_arg_mul_I _).symm⟩, by simp⟩
    ((poly a n).continuous.comp (by fun_prop)).continuousOn continuousOn_const
    (fun t _ => hdisc _ (hz t)) (by simp only [hclosed]) rfl

/-- Large circles: let `M = |a₀| + ⋯ + |aₙ₋₁|` and `R > 1` with `R > M / |aₙ|`. On the circle
`|z| = R`, `|p(z) - aₙ zⁿ| < |aₙ zⁿ|`, and the image of the circle winds `n` times around `0`. -/
@[book "lem:fta-large"]
theorem fta_large (a : ℕ → ℂ) (n : ℕ) (han : a n ≠ 0) {R : ℝ} (hR : 1 < R)
    (hM : (∑ k ∈ Finset.range n, ‖a k‖) / ‖a n‖ < R) :
    (∀ z : ℂ, ‖z‖ = R → ‖(poly a n).eval z - a n * z ^ n‖ < ‖a n * z ^ n‖) ∧
      Winds (fun t => (poly a n).eval (R * exp (t * I))) n := by
  have hR0 : 0 < R := by linarith
  have hleash : ∀ z : ℂ, ‖z‖ = R → ‖(poly a n).eval z - a n * z ^ n‖ < ‖a n * z ^ n‖ := by
    intro z hz
    rw [(poly_spec a n).1, Finset.sum_range_succ, add_sub_cancel_right, norm_mul, norm_pow, hz]
    have hS : (∑ k ∈ Finset.range n, ‖a k‖ * R ^ k) * R ≤
        (∑ k ∈ Finset.range n, ‖a k‖) * R ^ n := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le (Finset.mem_range.mp hk))
        (norm_nonneg _)
    have hM' : (∑ k ∈ Finset.range n, ‖a k‖) < ‖a n‖ * R := by
      rw [div_lt_iff₀ (norm_pos_iff.mpr han)] at hM
      linarith
    have hlt : (∑ k ∈ Finset.range n, ‖a k‖ * R ^ k) * R < ‖a n‖ * R ^ n * R := by
      calc (∑ k ∈ Finset.range n, ‖a k‖ * R ^ k) * R
          ≤ (∑ k ∈ Finset.range n, ‖a k‖) * R ^ n := hS
        _ < ‖a n‖ * R * R ^ n := mul_lt_mul_of_pos_right hM' (pow_pos hR0 n)
        _ = ‖a n‖ * R ^ n * R := by ring
    calc ‖∑ k ∈ Finset.range n, a k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖a k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖a k‖ * R ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_mul, norm_pow, hz]
      _ < ‖a n‖ * R ^ n := lt_of_mul_lt_mul_right hlt hR0.le
  refine ⟨hleash, ?_⟩
  have hz : ∀ t : ℝ, ‖(R : ℂ) * exp (t * I)‖ = R := fun t => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hR0.le]
  have hclosed : (R : ℂ) * exp (↑(2 * π) * I) = R * exp (↑(0 : ℝ) * I) := by
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  have hpow : ∀ t : ℝ, ((R : ℂ) * exp (t * I)) ^ n = ((R ^ n : ℝ) : ℂ) * exp (↑(n * t) * I) := by
    intro t
    rw [mul_pow, ← exp_nat_mul]
    push_cast
    ring_nf
  have hu : Winds (fun t => a n * ((R : ℂ) * exp (t * I)) ^ n) n := by
    refine ⟨fun t => arg (a n) + n * t, by fun_prop, fun t _ => ⟨?_, ?_⟩, by push_cast; ring⟩
    · exact mul_ne_zero han (pow_ne_zero _ (mul_ne_zero (ofReal_ne_zero.mpr hR0.ne')
        (exp_ne_zero _)))
    · simp only []
      rw [hpow, norm_mul, norm_mul, norm_exp_ofReal_mul_I,
        Complex.norm_of_nonneg (pow_nonneg hR0.le n)]
      push_cast
      rw [add_mul, exp_add]
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (a n)]
      ring
  refine winds_of_leash hu ((poly a n).continuous.comp (by fun_prop)).continuousOn
    (by fun_prop) (fun t _ => hleash _ (hz t)) (by simp only [hclosed]) (by simp only [hclosed])

/-- With `n = deg p`, `aₙ₋ₖ = aₙ (-1)ᵏ eₖ`, where `eₖ` is the sum of the
products of `k` of the roots. -/
@[book "thm:fta-vieta"]
theorem fta_vieta (p : ℂ[X]) {k : ℕ} (hk : k ≤ p.natDegree) :
    p.coeff (p.natDegree - k) = p.leadingCoeff * (-1) ^ k * p.roots.esymm k := by
  have h := coeff_eq_esymm_roots_of_card (fta_linear_factors p).1 (Nat.sub_le p.natDegree k)
  rwa [Nat.sub_sub_self hk] at h

end Math3.S23
