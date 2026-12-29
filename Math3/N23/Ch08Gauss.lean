/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.ContinuousMap.Weierstrass
import Math3.N23.Ch08Measure
import Math3.Core

/-!
# N23 Chapter 8: The Gauss rule

The section on Gauss quadrature of Chapter 8 of N23 Special Functions, Asymptotics and
Approximation: the Gauss rule of a measure, its error, its convergence, and the weights from the
eigenvectors of the Jacobi matrix.

The nodes with `n` points are the elements of the finite set `(P n).roots.toFinset`, and the weight
of the node `x` is the value `christoffelFn P n x` of the Christoffel function.
-/

namespace Math3.N23

open MeasureTheory Polynomial Set Filter Topology

/-! ## The algebra of the rule -/

theorem degree_mul_lt_two_mul {f g : ℝ[X]} {n : ℕ} (hf : f.degree < n) (hg : g.degree < n) :
    (f * g).degree < (2 * n : ℕ) := by
  by_cases hf0 : f = 0
  · rw [hf0, zero_mul, degree_zero]
    exact WithBot.bot_lt_coe _
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  have h1 := (natDegree_lt_iff_degree_lt hf0).2 hf
  have h2 := (natDegree_lt_iff_degree_lt hg0).2 hg
  refine degree_lt_of_natDegree ?_
  rw [natDegree_mul hf0 hg0]
  lia

theorem eq_sum_basis {S : Finset ℝ} {f : ℝ[X]} (hf : f.degree < S.card) :
    f = ∑ x ∈ S, C (f.eval x) * Lagrange.basis S id x :=
  Lagrange.eq_interpolate (s := S) (v := id) Function.injective_id.injOn hf

theorem degree_basis_lt {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) :
    (Lagrange.basis S id x).degree < S.card := by
  refine degree_lt_of_natDegree ?_
  rw [Lagrange.natDegree_basis Function.injective_id.injOn hx]
  exact Nat.sub_lt (Finset.card_pos.2 ⟨x, hx⟩) one_pos

theorem eval_basis_eq {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    (Lagrange.basis S id x).eval y = if x = y then 1 else 0 := by
  split_ifs with h
  · rw [← h]
    exact Lagrange.eval_basis_self (v := id) Function.injective_id.injOn hx
  · exact Lagrange.eval_basis_of_ne (v := id) h hy

namespace OrthoSeq

variable {L : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]} (hP : OrthoSeq L P)

include hP

theorem mem_roots_iff {n : ℕ} {x : ℝ} : x ∈ (P n).roots.toFinset ↔ (P n).eval x = 0 := by
  rw [Multiset.mem_toFinset, mem_roots (hP.ne_zero n), IsRoot.def]

/-- The Gauss rule in the algebraic form. If `p_n` has `n` different zeros, then
`L f = ∑ λ_n(x) f(x)`, with the sum over the zeros `x`, for all polynomials `f` of a degree less
than `2 n`. -/
theorem gauss {n : ℕ} (hn : 0 < n) (hc : (P n).roots.toFinset.card = n) {f : ℝ[X]}
    (hf : f.degree < (2 * n : ℕ)) :
    L f = ∑ x ∈ (P n).roots.toFinset, christoffelFn P n x * f.eval x := by
  set S := (P n).roots.toFinset with hS
  have hlow : ∀ r : ℝ[X], r.degree < n →
      L r = ∑ x ∈ S, L (Lagrange.basis S id x) * r.eval x := by
    intro r hr
    have h1 : r = ∑ x ∈ S, C (r.eval x) * Lagrange.basis S id x :=
      eq_sum_basis (by rw [hc]; exact hr)
    calc L r = L (∑ x ∈ S, C (r.eval x) * Lagrange.basis S id x) := congrArg L h1
      _ = ∑ x ∈ S, L (Lagrange.basis S id x) * r.eval x := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
  have hall : ∀ f : ℝ[X], f.degree < (2 * n : ℕ) →
      L f = ∑ x ∈ S, L (Lagrange.basis S id x) * f.eval x := by
    intro f hf
    have hdm : P n * (f / P n) + f % P n = f := EuclideanDomain.div_add_mod f (P n)
    have hr : (f % P n).degree < n := by
      have h1 := degree_mod_lt f (hP.ne_zero n)
      rwa [degree_eq_natDegree (hP.ne_zero n), hP.natDegree_eq n] at h1
    have hq : (f / P n).degree < n := by
      by_cases hq0 : f / P n = 0
      · rw [hq0, degree_zero]
        exact WithBot.bot_lt_coe _
      have h1 : (P n * (f / P n)).degree < (2 * n : ℕ) := by
        have h2 : P n * (f / P n) = f - f % P n := eq_sub_of_add_eq hdm
        rw [h2]
        refine (degree_sub_le _ _).trans_lt (max_lt hf (hr.trans_le ?_))
        exact_mod_cast (by lia : n ≤ 2 * n)
      have h3 := (natDegree_lt_iff_degree_lt (mul_ne_zero (hP.ne_zero n) hq0)).2 h1
      rw [natDegree_mul (hP.ne_zero n) hq0, hP.natDegree_eq n] at h3
      exact degree_lt_of_natDegree (by lia)
    have h4 : L f = L (f % P n) := by
      conv_lhs => rw [← hdm]
      rw [map_add, hP.apply_eq_zero hq, zero_add]
    rw [h4, hlow _ hr]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h5 : (P n).eval x = 0 := hP.mem_roots_iff.1 hx
    have h6 : f.eval x = (f % P n).eval x := by
      conv_lhs => rw [← hdm]
      rw [eval_add, eval_mul, h5, zero_mul, zero_add]
    rw [h6]
  rw [hall f hf]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hbd : (Lagrange.basis S id x).degree < n := by
    have := degree_basis_lt hx
    rwa [hc] at this
  have h1 := hP.apply_cdKernel hbd x
  rw [hall _ (degree_mul_lt_two_mul (hP.degree_cdKernel_lt n x) hbd),
    Finset.sum_eq_single x (fun y hy hyx => ?_) (fun h => absurd hx h), eval_mul,
    eval_basis_eq hx hx, ite_eq_left rfl, mul_one, eval_cdKernel_self] at h1
  · have h2 : christoffelFn P n x = L (Lagrange.basis S id x) := by
      rw [christoffelFn, div_eq_iff (hP.sum_sq_pos hn x).ne', h1]
    rw [h2]
  · rw [eval_mul, eval_basis_eq hx hy, ite_eq_right (Ne.symm hyx), mul_zero, mul_zero]

theorem christoffelFn_pos {n : ℕ} (hn : 0 < n) (x : ℝ) : 0 < christoffelFn P n x :=
  one_div_pos.2 (hP.sum_sq_pos hn x)

/-- A monic polynomial of degree `n` that is orthogonal to all polynomials of a lower degree is
`p_n` divided by its first coefficient. -/
theorem eq_C_mul_of_monic (hL : ∀ f : ℝ[X], f ≠ 0 → 0 < L (f * f)) {n : ℕ} {q : ℝ[X]}
    (hd : q.natDegree = n) (hm : q.Monic) (ho : ∀ g : ℝ[X], g.degree < n → L (q * g) = 0) :
    P n = C (P n).leadingCoeff * q := by
  have hκ := hP.leadingCoeff_pos n
  have hdeg : (C (P n).leadingCoeff * q).degree = (P n).degree := by
    rw [degree_C_mul hκ.ne', degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (hP.ne_zero n),
      hd, hP.natDegree_eq n]
  have hr : (P n - C (P n).leadingCoeff * q).degree < n := by
    have h1 : (P n - C (P n).leadingCoeff * q).degree < (P n).degree :=
      degree_sub_lt_left hdeg.symm (hP.ne_zero n) (by
        rw [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one])
    rwa [degree_eq_natDegree (hP.ne_zero n), hP.natDegree_eq n] at h1
  by_contra hne
  have h2 := hL _ (sub_ne_zero.2 hne)
  have h3 : L ((P n - C (P n).leadingCoeff * q) * (P n - C (P n).leadingCoeff * q)) = 0 := by
    have h4 : (P n - C (P n).leadingCoeff * q) * (P n - C (P n).leadingCoeff * q) =
        P n * (P n - C (P n).leadingCoeff * q) -
          (P n).leadingCoeff • (q * (P n - C (P n).leadingCoeff * q)) := by
      rw [smul_eq_C_mul]
      ring
    rw [h4, map_sub, map_smul, hP.apply_eq_zero hr, ho _ hr, smul_zero, sub_zero]
  exact h2.ne' h3

end OrthoSeq

/-! ## The theorems on the rule -/

section Measure

variable {μ : Measure ℝ} (hμ : IsMomentMeasure μ)

include hμ

/-- The Gauss rule for a real polynomial. -/
theorem integral_eq_gauss {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ[X]} (hf : f.natDegree ≤ 2 * n - 1) :
    ∫ x, f.eval x ∂μ = ∑ x ∈ (P n).roots.toFinset, christoffelFn P n x * f.eval x := by
  have h := hP.orthoSeq hμ
  exact h.gauss hn (card_roots_orthonormal hμ h n) (f := f) (degree_lt_of_natDegree (by lia))

/-- Let `n ≥ 1`, let `p_n` be the orthonormal polynomial of degree `n` of the measure `μ`, and let
`λ_n` be the Christoffel function. All numbers `λ_n(x)` are positive.

1. For each polynomial `f` of degree at most `2 n - 1`, `∫ f dμ = ∑ λ_n(x) f(x)`, where the sum is
over the zeros `x` of `p_n`. (Here `f` can have complex coefficients.)
2. No rule with `n` real nodes and real weights is exact for all polynomials of degree at most
`2 n`.
3. If a rule with `n` different real nodes `y_k` and weights `v_k` is exact for all polynomials of
degree at most `2 n - 1`, then it is the rule of part 1: the nodes are the zeros of `p_n`, and
`v_k = λ_n(y_k)`.

The polynomials of parts 2 and 3 have real coefficients, and this makes both parts stronger. -/
@[book "thm:opol-gauss"]
theorem opol_gauss {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ} (hn : 1 ≤ n) :
    ((P n).roots.toFinset.card = n ∧ ∀ x ∈ (P n).roots.toFinset, 0 < christoffelFn P n x) ∧
    (∀ f : ℂ[X], f.natDegree ≤ 2 * n - 1 → ∫ x : ℝ, f.eval (x : ℂ) ∂μ =
      ∑ x ∈ (P n).roots.toFinset, (christoffelFn P n x : ℂ) * f.eval (x : ℂ)) ∧
    (∀ y v : Fin n → ℝ, ¬ ∀ f : ℝ[X], f.natDegree ≤ 2 * n →
      ∫ x, f.eval x ∂μ = ∑ k, v k * f.eval (y k)) ∧
    ∀ y v : Fin n → ℝ, Function.Injective y →
      (∀ f : ℝ[X], f.natDegree ≤ 2 * n - 1 → ∫ x, f.eval x ∂μ = ∑ k, v k * f.eval (y k)) →
        Finset.univ.image y = (P n).roots.toFinset ∧ ∀ k, v k = christoffelFn P n (y k) := by
  have h := hP.orthoSeq hμ
  refine ⟨⟨card_roots_orthonormal hμ h n, fun x _ => h.christoffelFn_pos hn x⟩, fun f hf => ?_,
    fun y v hr => ?_, fun y v hy hr => ?_⟩
  · obtain ⟨u, w, huw, hu, hw⟩ := exists_re_im f
    have hdeg : ∀ g : ℝ[X], (∀ i, f.coeff i = 0 → g.coeff i = 0) → g.natDegree ≤ 2 * n - 1 := by
      intro g hg
      refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => hg N ?_
      exact coeff_eq_zero_of_natDegree_lt (hf.trans_lt hN)
    have hu' := hdeg u fun i hi => by rw [hu, hi, Complex.zero_re]
    have hw' := hdeg w fun i hi => by rw [hw, hi, Complex.zero_im]
    have hev : ∀ x : ℝ,
        f.eval (x : ℂ) = ((u.eval x : ℝ) : ℂ) + Complex.I * ((w.eval x : ℝ) : ℂ) := by
      intro x
      rw [huw, eval_add, eval_mul, eval_C, eval_ofReal_map, eval_ofReal_map]
    simp only [hev]
    rw [integral_re_im hμ, IsMomentMeasure.functional_apply, IsMomentMeasure.functional_apply,
      integral_eq_gauss hμ hP hn hu', integral_eq_gauss hμ hP hn hw', Complex.ofReal_sum,
      Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  · have hq : Lagrange.nodal Finset.univ y ≠ 0 := Lagrange.nodal_ne_zero
    have h1 := hμ.functional_sq_pos hq
    have h2 := hr (Lagrange.nodal Finset.univ y * Lagrange.nodal Finset.univ y) (by
      rw [natDegree_mul hq hq, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
      lia)
    rw [IsMomentMeasure.functional_apply, h2] at h1
    refine h1.ne' (Finset.sum_eq_zero fun k _ => ?_)
    rw [eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ k), mul_zero, mul_zero]
  · have hnd : (Lagrange.nodal Finset.univ y).natDegree = n := by
      rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
    have ho : ∀ g : ℝ[X], g.degree < n →
        hμ.functional (Lagrange.nodal Finset.univ y * g) = 0 := by
      intro g hg
      rw [IsMomentMeasure.functional_apply, hr]
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ k), zero_mul, mul_zero]
      · by_cases hg0 : g = 0
        · rw [hg0, mul_zero, natDegree_zero]
          exact Nat.zero_le _
        · have h2 := (natDegree_lt_iff_degree_lt hg0).2 hg
          rw [natDegree_mul Lagrange.nodal_ne_zero hg0, hnd]
          lia
    have hPn := h.eq_C_mul_of_monic (fun f hf => hμ.functional_sq_pos hf) hnd
      Lagrange.nodal_monic ho
    have hS : Finset.univ.image y = (P n).roots.toFinset := by
      ext x
      rw [h.mem_roots_iff, hPn, eval_mul, eval_C, mul_eq_zero, Lagrange.eval_nodal,
        Finset.prod_eq_zero_iff, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact Or.inr ⟨k, hk, sub_self _⟩
      · rintro (h0 | ⟨k, hk, h0⟩)
        · exact absurd h0 (h.leadingCoeff_pos n).ne'
        · exact ⟨k, hk, (sub_eq_zero.1 h0).symm⟩
    refine ⟨hS, fun k => ?_⟩
    have hk : y k ∈ (P n).roots.toFinset := by
      rw [← hS]
      exact Finset.mem_image_of_mem y (Finset.mem_univ k)
    set b := Lagrange.basis (P n).roots.toFinset id (y k) with hb
    have hbd : b.natDegree ≤ 2 * n - 1 := by
      rw [hb, Lagrange.natDegree_basis Function.injective_id.injOn hk,
        card_roots_orthonormal hμ h n]
      lia
    have hbe : ∀ j, b.eval (y j) = if k = j then 1 else 0 := by
      intro j
      have hj : y j ∈ (P n).roots.toFinset := by
        rw [← hS]
        exact Finset.mem_image_of_mem y (Finset.mem_univ j)
      rw [hb, eval_basis_eq hk hj]
      simp only [hy.eq_iff]
    have h3 := hr b hbd
    rw [integral_eq_gauss hμ hP hn hbd, ← hS, Finset.sum_image fun i _ j _ hij => hy hij] at h3
    simp only [hbe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h3
    exact h3.symm

/-- The sum of the weights of the Gauss rule is the mass of the measure. -/
theorem sum_christoffelFn {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ}
    (hn : 1 ≤ n) : ∑ x ∈ (P n).roots.toFinset, christoffelFn P n x = μ.real univ := by
  have h := integral_eq_gauss hμ hP hn (f := 1) (by rw [natDegree_one]; exact Nat.zero_le _)
  simp only [eval_one, mul_one, integral_const, smul_eq_mul] at h
  exact h.symm

/-- The nodes of the Gauss rule lie in each interval that contains the support. -/
theorem mem_Icc_of_root {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {a b : ℝ}
    (hs : μ.support ⊆ Icc a b) {n : ℕ} {x : ℝ} (hx : x ∈ (P n).roots.toFinset) : x ∈ Icc a b := by
  have h := hP.orthoSeq hμ
  obtain ⟨⟨y, hy, hyx⟩, z, hz, hxz⟩ := exists_support_lt_root hμ h
    (IsRoot.def.2 (h.mem_roots_iff.1 hx))
  exact ⟨(hs hy).1.trans hyx.le, hxz.le.trans (hs hz).2⟩

omit hμ in
theorem ae_mem_of_support_subset {a b : ℝ} (hs : μ.support ⊆ Icc a b) : ∀ᵐ x ∂μ, x ∈ Icc a b :=
  mem_of_superset Measure.support_mem_ae hs

theorem integrable_of_continuousOn {a b : ℝ} (hs : μ.support ⊆ Icc a b) {E : Type*}
    [NormedAddCommGroup E] {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) : Integrable f μ := by
  have := hμ.isFiniteMeasure
  have h := hf.integrableOn_Icc (μ := μ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_of_support_subset hs)] at h

theorem tendsto_gauss_real {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {a b : ℝ}
    (hs : μ.support ⊆ Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => ∑ x ∈ (P n).roots.toFinset, christoffelFn P n x * f x) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have := hμ.isFiniteMeasure
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * μ.real univ + 1) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf _ hδ
  set δ := ε / (2 * μ.real univ + 1) with hδdef
  refine ⟨p.natDegree + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by lia
  have hex := integral_eq_gauss hμ hP hn1 (f := p) (by lia)
  have h1 : |∑ x ∈ (P n).roots.toFinset, christoffelFn P n x * f x -
      ∫ x, p.eval x ∂μ| ≤ δ * μ.real univ := by
    rw [hex, ← Finset.sum_sub_distrib, ← sum_christoffelFn hμ hP hn1, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    have hw := (hP.orthoSeq hμ).christoffelFn_pos hn1 x
    rw [← mul_sub, abs_mul, abs_of_pos hw, mul_comm, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hp x (mem_Icc_of_root hμ hP hs hx)).le hw.le
  have h2 : |(∫ x, p.eval x ∂μ) - ∫ x, f x ∂μ| ≤ δ * μ.real univ := by
    rw [← integral_sub (hμ.integrable_eval p) (integrable_of_continuousOn hμ hs hf)]
    refine norm_integral_le_of_norm_le_const (f := fun x => p.eval x - f x) ?_
    filter_upwards [ae_mem_of_support_subset hs] with x hx
    exact (hp x hx).le
  rw [Real.dist_eq]
  calc |∑ x ∈ (P n).roots.toFinset, christoffelFn P n x * f x - ∫ x, f x ∂μ|
      ≤ δ * μ.real univ + δ * μ.real univ := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
    _ < δ * (2 * μ.real univ + 1) := by linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- Let the support of `μ` be contained in a bounded interval `[a, b]`, and let `f : [a, b] → ℂ` be
continuous. Then the values of the Gauss rules with `n` nodes converge to `∫ f dμ` as
`n → ∞`. -/
@[book "cor:opol-gauss-convergence"]
theorem opol_gauss_convergence {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {a b : ℝ}
    (hs : μ.support ⊆ Icc a b) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => ∑ x ∈ (P n).roots.toFinset, (christoffelFn P n x : ℂ) * f x) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have h1 := tendsto_gauss_real hμ hP hs (Complex.continuous_re.comp_continuousOn hf)
  have h2 := tendsto_gauss_real hμ hP hs (Complex.continuous_im.comp_continuousOn hf)
  have h3 := (Complex.continuous_ofReal.tendsto _).comp h1
  have h4 := (Complex.continuous_ofReal.tendsto _).comp h2
  have h5 := h3.add (h4.mul_const Complex.I)
  have h6 : ∫ x, f x ∂μ = ((∫ x, (Complex.re ∘ f) x ∂μ : ℝ) : ℂ) +
      ((∫ x, (Complex.im ∘ f) x ∂μ : ℝ) : ℂ) * Complex.I :=
    (integral_re_add_im (integrable_of_continuousOn hμ hs hf)).symm
  rw [h6]
  refine h5.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Complex.re_add_im (f x)]
  push_cast
  ring

/-- Let `x` be an eigenvalue of the Jacobi matrix `J_n` of `μ`, and let `u` be an eigenvector for
`x` with real entries and the length 1. Then `x` is a node of the Gauss rule with `n` nodes, and
its weight is `μ(ℝ)` times the square of the first entry of `u`. (By `opol_jacobi_matrix` each node
is an eigenvalue.) -/
@[book "prop:opol-golub-welsch"]
theorem opol_golub_welsch {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} {u : Fin n → ℝ}
    (hu : Module.End.HasEigenvector (Matrix.toLin' (jacobiMatrix (recA P) (recB μ P) n)) x u)
    (h1 : ∑ i, u i ^ 2 = 1) :
    x ∈ (P n).roots.toFinset ∧ christoffelFn P n x = μ.real univ * u ⟨0, hn⟩ ^ 2 := by
  have h := hP.orthoSeq hμ
  obtain ⟨-, hev, hsp, -⟩ := opol_jacobi_matrix hμ hP hn
  have hx := (hev x).1 (Module.End.hasEigenvalue_of_hasEigenvector hu)
  refine ⟨h.mem_roots_iff.2 hx, ?_⟩
  obtain ⟨-, hspan, hlen⟩ := hsp x hx
  have hmem := hu.1
  change u ∈ Module.End.eigenspace (Matrix.toLin' (jacobiMatrix (recA P) (recB μ P) n)) x at hmem
  rw [hspan, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hui : ∀ i : Fin n, u i = c * (P i).eval x := fun i => by rw [← hc]; rfl
  have hl := h.christoffelFn_pos hn x
  have hc2 : christoffelFn P n x = c ^ 2 := by
    have h2 : ∑ i : Fin n, u i ^ 2 = c ^ 2 * (1 / christoffelFn P n x) := by
      rw [← hlen, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hui, mul_pow c]
    rw [h1, mul_one_div, eq_div_iff hl.ne', one_mul] at h2
    exact h2
  have hp0 : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hP.natDegree_eq 0)
  have h3 : (P 0).coeff 0 * (P 0).coeff 0 * μ.real univ = 1 := by
    have h4 := hP.orth 0 0
    rw [ite_eq_left rfl, hp0] at h4
    simp only [eval_C, integral_const, smul_eq_mul] at h4
    rw [mul_comm]
    exact h4
  have h5 : (P 0).eval x = (P 0).coeff 0 := by
    conv_lhs => rw [hp0]
    rw [eval_C]
  rw [hui, h5, hc2]
  linear_combination (-c ^ 2) * h3

end Measure

/-! ## The error of the rule -/

/-- Hermite interpolation: a polynomial of a degree less than `2 |S|` with given values and given
derivatives at the points of the finite set `S`. -/
theorem exists_hermite_interpolation (S : Finset ℝ) (u v : ℝ → ℝ) :
    ∃ h : ℝ[X], (h.natDegree ≤ 2 * S.card - 1) ∧
      ∀ x ∈ S, h.eval x = u x ∧ (derivative h).eval x = v x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨h, hd, hh⟩ := ih
    set q := Lagrange.nodal S (id : ℝ → ℝ) with hq
    have hqa : q.eval a ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun i hi h0 => ha (by rw [h0]; exact hi)
    have hqS : ∀ x ∈ S, q.eval x = 0 := fun x hx => Lagrange.eval_nodal_at_node (v := id) hx
    have hqd : q.natDegree = S.card := Lagrange.natDegree_nodal
    set α := (u a - h.eval a) / q.eval a ^ 2 with hα
    set β := (v a - (derivative h).eval a - α * (2 * q.eval a * (derivative q).eval a)) /
      q.eval a ^ 2 with hβ
    refine ⟨h + q ^ 2 * (C α + C β * (X - C a)), ?_, fun x hx => ?_⟩
    · rw [Finset.card_insert_of_notMem ha]
      have h1 : (q ^ 2).natDegree ≤ 2 * S.card := by
        rw [natDegree_pow, hqd]
      have h2 : (C α + C β * (X - C a)).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_C]
          exact Nat.zero_le _
        · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le a)
      have h3 := natDegree_mul_le (p := q ^ 2) (q := C α + C β * (X - C a))
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;> lia
    · have hev : ∀ x, (h + q ^ 2 * (C α + C β * (X - C a))).eval x =
          h.eval x + q.eval x ^ 2 * (α + β * (x - a)) := by
        intro x
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_sub, eval_X]
      have hdev : ∀ x, (derivative (h + q ^ 2 * (C α + C β * (X - C a)))).eval x =
          (derivative h).eval x + (2 * q.eval x * (derivative q).eval x * (α + β * (x - a)) +
            q.eval x ^ 2 * β) := by
        intro x
        simp only [derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_sub,
          derivative_X, eval_add, eval_mul, eval_pow, eval_C, eval_sub, eval_X, eval_zero,
          eval_one]
        norm_num
      rw [hev, hdev]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · constructor
        · rw [hα]
          field_simp
          ring
        · rw [hβ]
          field_simp
          ring
      · rw [hqS x hx, (hh x hx).1, (hh x hx).2]
        constructor <;> ring

/-- The theorem of Rolle for a finite set `T` of zeros of `F` in `[a, b]`: the derivative has at
least `|T| - 1` zeros that are not in `T`. -/
theorem exists_zeros_derivWithin {a b : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (T : Finset ℝ) : (∀ x ∈ T, x ∈ Icc a b ∧ F x = 0) →
      ∃ U : Finset ℝ, T.card ≤ U.card + 1 ∧
        ∀ x ∈ U, x ∈ Icc a b ∧ derivWithin F (Icc a b) x = 0 ∧ x ∉ T ∧ ∃ t ∈ T, x < t := by
  induction T using Finset.induction_on_max with
  | empty => exact fun _ => ⟨∅, by simp, by simp⟩
  | insert m T hm ih =>
    intro hT
    obtain ⟨U, hU, hU'⟩ := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have hmT : m ∉ T := fun h => lt_irrefl _ (hm m h)
    have hkeep : ∀ x ∈ U, x ∈ Icc a b ∧ derivWithin F (Icc a b) x = 0 ∧ x ∉ insert m T ∧
        ∃ t ∈ insert m T, x < t := by
      intro x hx
      obtain ⟨h1, h2, h3, t, ht, hxt⟩ := hU' x hx
      refine ⟨h1, h2, fun h => ?_, t, Finset.mem_insert_of_mem ht, hxt⟩
      rcases Finset.mem_insert.1 h with rfl | h
      · exact lt_asymm hxt (hm t ht)
      · exact h3 h
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp⟩
    have htm := T.max'_mem hne
    set t := T.max' hne with htdef
    have hmax : ∀ x ∈ T, x ≤ t := fun x hx => T.le_max' x hx
    obtain ⟨hmI, hm0⟩ := hT m (Finset.mem_insert_self m T)
    obtain ⟨htI, ht0⟩ := hT t (Finset.mem_insert_of_mem htm)
    obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero (hm t htm)
      (hF.mono (Icc_subset_Icc htI.1 hmI.2)) (ht0.trans hm0.symm)
    have hzU : z ∉ U := by
      intro h
      obtain ⟨-, -, -, s, hs, hzs⟩ := hU' z h
      exact absurd (hzs.trans_le (hmax s hs)) (not_lt.2 hz.1.le)
    refine ⟨insert z U, ?_, fun x hx => ?_⟩
    · rw [Finset.card_insert_of_notMem hmT, Finset.card_insert_of_notMem hzU]
      lia
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · have h1 : a < x := htI.1.trans_lt hz.1
        have h2 : x < b := hz.2.trans_le hmI.2
        refine ⟨⟨h1.le, h2.le⟩, ?_, fun h => ?_, m, Finset.mem_insert_self m T, hz.2⟩
        · rw [derivWithin_of_mem_nhds (Icc_mem_nhds h1 h2), hz0]
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact lt_irrefl _ hz.2
          · exact absurd hz.1 (not_lt.2 (hmax x h))
      · exact hkeep x hx

/-- The theorem of Rolle, used `k` times. -/
theorem exists_zero_iteratedDerivWithin {a b : ℝ} {F : ℝ → ℝ} (k : ℕ) : ∀ j : ℕ,
    (∀ i ≤ j + k, ContinuousOn (iteratedDerivWithin i F (Icc a b)) (Icc a b)) → ∀ T : Finset ℝ,
      (∀ x ∈ T, x ∈ Icc a b ∧ iteratedDerivWithin j F (Icc a b) x = 0) → k + 1 ≤ T.card →
        ∃ η ∈ Icc a b, iteratedDerivWithin (j + k) F (Icc a b) η = 0 := by
  induction k with
  | zero =>
    intro j _ T hT hk
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hk
    exact ⟨x, hT x hx⟩
  | succ k ih =>
    intro j hc T hT hk
    obtain ⟨U, hU, hU'⟩ := exists_zeros_derivWithin (hc j (by lia)) T hT
    obtain ⟨η, h1, h2⟩ := ih (j + 1) (fun i hi => hc i (by lia)) U
      (fun x hx => ⟨(hU' x hx).1, by rw [iteratedDerivWithin_succ]; exact (hU' x hx).2.1⟩) (by lia)
    refine ⟨η, h1, ?_⟩
    rwa [show j + (k + 1) = j + 1 + k by ring]

theorem iteratedDerivWithin_eval {a b : ℝ} (hab : a < b) (p : ℝ[X]) (k : ℕ) :
    ∀ x ∈ Icc a b, iteratedDerivWithin k (fun x => p.eval x) (Icc a b) x =
      (derivative^[k] p).eval x := by
  induction k with
  | zero =>
    intro x _
    rw [iteratedDerivWithin_zero, Function.iterate_zero_apply]
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy => ih y hy) (ih x hx),
      Function.iterate_succ_apply']
    exact (Polynomial.hasDerivAt _ x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)

theorem iterate_derivative_eq_C_natDegree {p : ℝ[X]} {N : ℕ} (hp : p.natDegree ≤ N) :
    derivative^[N] p = C ((N.factorial : ℝ) * p.coeff N) := by
  ext m
  rw [coeff_iterate_derivative, coeff_C]
  split_ifs with h
  · rw [h, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by lia), smul_zero]

section Measure

variable {μ : Measure ℝ} (hμ : IsMomentMeasure μ)

include hμ

/-- The remainder of the interpolation of `f` with double nodes at the zeros of `p_n`. -/
theorem hermite_remainder {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {a b : ℝ}
    (hab : a < b) (hs : μ.support ⊆ Icc a b) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) {h : ℝ[X]} (hd : h.natDegree ≤ 2 * n - 1)
    (hh : ∀ x ∈ (P n).roots.toFinset,
      h.eval x = f x ∧ (derivative h).eval x = derivWithin f (Icc a b) x)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ η ∈ Icc a b, f x - h.eval x = iteratedDerivWithin (2 * n) f (Icc a b) η /
      ((2 * n).factorial * (P n).leadingCoeff ^ 2) * ((P n).eval x * (P n).eval x) := by
  have hO := hP.orthoSeq hμ
  have hκ := hP.leadingCoeff_pos n
  have hud := uniqueDiffOn_Icc hab
  by_cases hxr : x ∈ (P n).roots.toFinset
  · refine ⟨x, hx, ?_⟩
    rw [(hh x hxr).1, hO.mem_roots_iff.1 hxr, sub_self, mul_zero, mul_zero]
  have hx0 : (P n).eval x ≠ 0 := fun h0 => hxr (hO.mem_roots_iff.2 h0)
  set c := (f x - h.eval x) / ((P n).eval x * (P n).eval x) with hc
  set p : ℝ[X] := h + C c * (P n * P n) with hp
  set F : ℝ → ℝ := fun y => f y - p.eval y with hF
  have hpe : ∀ y, p.eval y = h.eval y + c * ((P n).eval y * (P n).eval y) := by
    intro y
    simp only [hp, eval_add, eval_mul, eval_C]
  have hpc : ContDiffOn ℝ (2 * n : ℕ) (fun y => p.eval y) (Icc a b) := by
    have h1 := Polynomial.contDiff_aeval (𝕜 := ℝ) p (2 * n : ℕ)
    simp only [Polynomial.coe_aeval_eq_eval] at h1
    exact h1.contDiffOn
  have hFc : ContDiffOn ℝ (2 * n : ℕ) F (Icc a b) := hf.sub hpc
  have hci : ∀ i ≤ 0 + 1 + (2 * n - 1),
      ContinuousOn (iteratedDerivWithin i F (Icc a b)) (Icc a b) := fun i hi =>
    hFc.continuousOn_iteratedDerivWithin (by exact_mod_cast (by lia : i ≤ 2 * n)) hud
  have hF0 : ∀ y ∈ (P n).roots.toFinset, F y = 0 := by
    intro y hy
    simp only [hF]
    rw [hpe, (hh y hy).1, hO.mem_roots_iff.1 hy]
    ring
  have hFx : F x = 0 := by
    simp only [hF]
    rw [hpe, hc, div_mul_cancel₀ _ (mul_ne_zero hx0 hx0)]
    ring
  have hF1 : ∀ y ∈ (P n).roots.toFinset, derivWithin F (Icc a b) y = 0 := by
    intro y hy
    have hyI := mem_Icc_of_root hμ hP hs hy
    have hfd : HasDerivWithinAt f (derivWithin f (Icc a b) y) (Icc a b) y :=
      ((hf y hyI).differentiableWithinAt
        (by exact_mod_cast (by lia : 2 * n ≠ 0))).hasDerivWithinAt
    have h2 := (hfd.sub (p.hasDerivAt y).hasDerivWithinAt).derivWithin (hud y hyI)
    refine h2.trans ?_
    rw [← (hh y hy).2, hp]
    simp only [derivative_add, derivative_mul, derivative_C, eval_add, eval_mul, eval_C, eval_zero,
      hO.mem_roots_iff.1 hy]
    ring
  obtain ⟨U, hU, hU'⟩ := exists_zeros_derivWithin hFc.continuousOn
    (insert x (P n).roots.toFinset) (by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨hx, hFx⟩
      · exact ⟨mem_Icc_of_root hμ hP hs hy, hF0 y hy⟩)
  rw [Finset.card_insert_of_notMem hxr, card_roots_orthonormal hμ hO n] at hU
  have hdisj : Disjoint U (P n).roots.toFinset := by
    rw [Finset.disjoint_left]
    exact fun y hy hy' => (hU' y hy).2.2.1 (Finset.mem_insert_of_mem hy')
  obtain ⟨η, hη, hη0⟩ := exists_zero_iteratedDerivWithin (F := F) (2 * n - 1) (0 + 1) hci
    (U ∪ (P n).roots.toFinset) (by
      intro y hy
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ⟨(hU' y hy).1, (hU' y hy).2.1⟩
      · exact ⟨mem_Icc_of_root hμ hP hs hy, hF1 y hy⟩) (by
      rw [Finset.card_union_of_disjoint hdisj, card_roots_orthonormal hμ hO n]
      lia)
  refine ⟨η, hη, ?_⟩
  rw [show 0 + 1 + (2 * n - 1) = 2 * n by lia] at hη0
  have hpd : p.natDegree ≤ 2 * n := by
    refine (natDegree_add_le _ _).trans (max_le (by lia) ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_mul (hO.ne_zero n) (hO.ne_zero n), hP.natDegree_eq n]
    lia
  have hpk : p.coeff (2 * n) = c * (P n).leadingCoeff ^ 2 := by
    have h3 : (P n * P n).coeff (2 * n) = (P n).leadingCoeff * (P n).leadingCoeff := by
      have h4 := coeff_mul_degree_add_degree (P n) (P n)
      rwa [hP.natDegree_eq n, ← two_mul] at h4
    rw [hp, coeff_add, coeff_C_mul, h3, coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by lia))]
    ring
  have h5 : iteratedDerivWithin (2 * n) F (Icc a b) η =
      iteratedDerivWithin (2 * n) f (Icc a b) η -
        iteratedDerivWithin (2 * n) (fun y => p.eval y) (Icc a b) η :=
    iteratedDerivWithin_sub hη hud (hf η hη) (hpc η hη)
  rw [h5, iteratedDerivWithin_eval hab p (2 * n) η hη, iterate_derivative_eq_C_natDegree hpd,
    eval_C, hpk,
    sub_eq_zero] at hη0
  have hfac : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
  rw [hη0, hc]
  field_simp

/-- Let the support of `μ` be contained in a bounded interval `[a, b]`, and let `f : [a, b] → ℝ`
have `2 n` continuous derivatives, `n ≥ 1`. Then there is a `ξ ∈ [a, b]` such that
`∫ f dμ - ∑ λ_n(x) f(x) = f^(2n)(ξ) / ((2n)! κ_n²)`, where the sum is over the zeros `x` of `p_n`,
and `κ_n` is the first coefficient of `p_n`. -/
@[book "thm:opol-gauss-error"]
theorem opol_gauss_error {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolynomials μ P) {a b : ℝ}
    (hs : μ.support ⊆ Icc a b) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) :
    ∃ ξ ∈ Icc a b, (∫ x, f x ∂μ) - ∑ x ∈ (P n).roots.toFinset, christoffelFn P n x * f x =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ /
        ((2 * n).factorial * (P n).leadingCoeff ^ 2) := by
  have hO := hP.orthoSeq hμ
  have hκ := hP.leadingCoeff_pos n
  have hab : a < b := by
    by_contra hab
    exact hμ.infinite_support
      ((Set.subsingleton_Icc_of_ge (not_lt.1 hab)).anti hs).finite
  have hne : (Icc a b).Nonempty := nonempty_Icc.2 hab.le
  set g := iteratedDerivWithin (2 * n) f (Icc a b) with hg
  have hgc : ContinuousOn g (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  obtain ⟨s, hsI, hsm⟩ := isCompact_Icc.exists_isMinOn hne hgc
  obtain ⟨t, htI, htM⟩ := isCompact_Icc.exists_isMaxOn hne hgc
  set D : ℝ := (2 * n).factorial * (P n).leadingCoeff ^ 2 with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨h, hd, hh⟩ := exists_hermite_interpolation (P n).roots.toFinset f
    (derivWithin f (Icc a b))
  rw [card_roots_orthonormal hμ hO n] at hd
  have hfi := integrable_of_continuousOn hμ hs hf.continuousOn
  have hhi := hμ.integrable_eval h
  have hsq : ∫ x, (P n).eval x * (P n).eval x ∂μ = 1 := by
    rw [hP.orth, ite_eq_left rfl]
  have hsqi : Integrable (fun x => (P n).eval x * (P n).eval x) μ := by
    simpa only [eval_mul] using hμ.integrable_eval (P n * P n)
  have hE : (∫ x, f x ∂μ) - ∑ x ∈ (P n).roots.toFinset, christoffelFn P n x * f x =
      ∫ x, (f x - h.eval x) ∂μ := by
    rw [integral_sub hfi hhi, integral_eq_gauss hμ hP hn hd]
    refine congrArg (fun s => (∫ x, f x ∂μ) - s) (Finset.sum_congr rfl fun x hx => ?_)
    rw [(hh x hx).1]
  have hconst : ∀ c : ℝ, ∫ x, c / D * ((P n).eval x * (P n).eval x) ∂μ = c / D := by
    intro c
    rw [integral_const_mul, hsq, mul_one]
  have hlow : g s / D ≤ ∫ x, (f x - h.eval x) ∂μ := by
    rw [← hconst (g s)]
    refine integral_mono_ae (hsqi.const_mul _) (hfi.sub hhi) ?_
    filter_upwards [ae_mem_of_support_subset hs] with x hx
    obtain ⟨η, hη, he⟩ := hermite_remainder hμ hP hab hs hn hf hd hh hx
    change g s / D * ((P n).eval x * (P n).eval x) ≤ f x - h.eval x
    rw [he]
    refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
    exact div_le_div_of_nonneg_right (hsm hη) hDpos.le
  have hupp : ∫ x, (f x - h.eval x) ∂μ ≤ g t / D := by
    rw [← hconst (g t)]
    refine integral_mono_ae (hfi.sub hhi) (hsqi.const_mul _) ?_
    filter_upwards [ae_mem_of_support_subset hs] with x hx
    obtain ⟨η, hη, he⟩ := hermite_remainder hμ hP hab hs hn hf hd hh hx
    change f x - h.eval x ≤ g t / D * ((P n).eval x * (P n).eval x)
    rw [he]
    refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
    exact div_le_div_of_nonneg_right (htM hη) hDpos.le
  obtain ⟨ξ, hξ, hξe⟩ := isPreconnected_Icc.intermediate_value hsI htI hgc
    (show D * ∫ x, (f x - h.eval x) ∂μ ∈ Icc (g s) (g t) from
      ⟨(div_le_iff₀' hDpos).1 hlow, (le_div_iff₀' hDpos).1 hupp⟩)
  refine ⟨ξ, hξ, ?_⟩
  rw [hE, hξe, mul_div_cancel_left₀ _ hDpos.ne']

end Measure

end Math3.N23
