/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Math3.Core

/-!
# N23 Chapter 1: Dirichlet's integral

The integral of a product of powers over the simplex, by induction on the dimension. The step
uses the theorem of Fubini and the beta integral. The induction runs over the simplices
`x_1 + ⋯ + x_d < s` of all sizes `s > 0`.
-/

namespace Math3.N23

open Set Filter Topology MeasureTheory

/-- The simplex `x_1 > 0, …, x_d > 0`, `x_1 + ⋯ + x_d < s`. -/
def openSimplex (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < s}

/-- The integrand of Dirichlet's integral on the simplex of size `s`, and 0 elsewhere. -/
noncomputable def dirichletFun {d : ℕ} (a : Fin d → ℂ) (a₀ : ℂ) (s : ℝ) : (Fin d → ℝ) → ℂ :=
  (openSimplex d s).indicator fun x =>
    (∏ i, (x i : ℂ) ^ (a i - 1)) * ((s - ∑ i, x i : ℝ) : ℂ) ^ (a₀ - 1)

/-- The value of the integral for `s = 1`. -/
noncomputable def dirichletValue {d : ℕ} (a : Fin d → ℂ) (a₀ : ℂ) : ℂ :=
  Complex.Gamma a₀ * (∏ i, Complex.Gamma (a i)) / Complex.Gamma (a₀ + ∑ i, a i)

/-- The power of the first coordinate. -/
noncomputable def halfPow (b : ℂ) (x : ℝ) : ℂ :=
  (Ioi 0).indicator (fun x : ℝ => (x : ℂ) ^ (b - 1)) x

theorem measurableSet_openSimplex (d : ℕ) (s : ℝ) : MeasurableSet (openSimplex d s) := by
  have h1 : openSimplex d s = (⋂ i, {x : Fin d → ℝ | 0 < x i}) ∩ {x | ∑ i, x i < s} := by
    ext x
    simp only [openSimplex, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
  rw [h1]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
    |>.inter (measurableSet_lt (by fun_prop) measurable_const)

theorem measurable_dirichletFun {d : ℕ} (a : Fin d → ℂ) (a₀ : ℂ) (s : ℝ) :
    Measurable (dirichletFun a a₀ s) := by
  refine Measurable.indicator ?_ (measurableSet_openSimplex d s)
  refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ => ?_) ?_
  · exact (Complex.measurable_ofReal.comp (measurable_pi_apply i)).pow_const _
  · exact (Complex.measurable_ofReal.comp (by fun_prop)).pow_const _

theorem cons_mem_openSimplex {d : ℕ} {s x₀ : ℝ} {y : Fin d → ℝ} :
    (Fin.cons x₀ y : Fin (d + 1) → ℝ) ∈ openSimplex (d + 1) s ↔
      0 < x₀ ∧ y ∈ openSimplex d (s - x₀) := by
  simp only [openSimplex, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, and_assoc, lt_sub_iff_add_lt']

theorem dirichletFun_cons {d : ℕ} (a : Fin (d + 1) → ℂ) (a₀ : ℂ) (s x₀ : ℝ) (y : Fin d → ℝ) :
    dirichletFun a a₀ s (Fin.cons x₀ y) =
      halfPow (a 0) x₀ * dirichletFun (fun i => a i.succ) a₀ (s - x₀) y := by
  by_cases h0 : 0 < x₀
  · by_cases hy : y ∈ openSimplex d (s - x₀)
    · rw [dirichletFun, indicator_of_mem (cons_mem_openSimplex.2 ⟨h0, hy⟩), halfPow,
        indicator_of_mem (mem_Ioi.2 h0), dirichletFun, indicator_of_mem hy, Fin.prod_univ_succ,
        Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc, sub_sub]
    · rw [dirichletFun, indicator_of_notMem fun h => hy (cons_mem_openSimplex.1 h).2,
        dirichletFun, indicator_of_notMem hy, mul_zero]
  · rw [dirichletFun, indicator_of_notMem fun h => h0 (cons_mem_openSimplex.1 h).1, halfPow,
      indicator_of_notMem h0, zero_mul]

theorem dirichletFun_of_nonpos {d : ℕ} (a : Fin d → ℂ) (a₀ : ℂ) {s : ℝ} (hs : s ≤ 0) :
    dirichletFun a a₀ s = 0 := by
  ext x
  refine indicator_of_notMem (fun h => ?_) _
  have h1 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (h.1 i).le
  linarith [h.2]

/-! ## The absolute value -/

theorem norm_ofReal_cpow_sub_one {x : ℝ} (hx : 0 < x) (b : ℂ) :
    ((‖(x : ℂ) ^ (b - 1)‖ : ℝ) : ℂ) = (x : ℂ) ^ ((b.re : ℂ) - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.ofReal_cpow hx.le, Complex.sub_re,
    Complex.one_re, Complex.ofReal_sub, Complex.ofReal_one]

theorem norm_halfPow (b : ℂ) (x : ℝ) : ((‖halfPow b x‖ : ℝ) : ℂ) = halfPow (b.re : ℂ) x := by
  by_cases hx : 0 < x
  · rw [halfPow, halfPow, indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 hx),
      norm_ofReal_cpow_sub_one hx]
  · rw [halfPow, halfPow, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero,
      Complex.ofReal_zero]

theorem norm_dirichletFun {d : ℕ} (a : Fin d → ℂ) (a₀ : ℂ) (s : ℝ) (x : Fin d → ℝ) :
    ((‖dirichletFun a a₀ s x‖ : ℝ) : ℂ) =
      dirichletFun (fun i => ((a i).re : ℂ)) (a₀.re : ℂ) s x := by
  by_cases hx : x ∈ openSimplex d s
  · rw [dirichletFun, dirichletFun, indicator_of_mem hx, indicator_of_mem hx, norm_mul, norm_prod,
      Complex.ofReal_mul, Complex.ofReal_prod, norm_ofReal_cpow_sub_one (sub_pos.2 hx.2)]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    exact norm_ofReal_cpow_sub_one (hx.1 i) (a i)
  · rw [dirichletFun, dirichletFun, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero,
      Complex.ofReal_zero]

/-! ## The induction -/

/-- The assertion of the induction. -/
def DirichletAt (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℂ) (a₀ : ℂ), (∀ i, 0 < (a i).re) → 0 < a₀.re → ∀ s : ℝ, 0 < s →
    Integrable (dirichletFun a a₀ s) ∧
      ∫ x, dirichletFun a a₀ s x = (s : ℂ) ^ (a₀ + ∑ i, a i - 1) * dirichletValue a a₀

theorem re_add_sum_pos {d : ℕ} {a : Fin d → ℂ} {a₀ : ℂ} (ha : ∀ i, 0 < (a i).re)
    (h₀ : 0 < a₀.re) : 0 < (a₀ + ∑ i, a i).re := by
  rw [Complex.add_re, Complex.re_sum]
  exact add_pos_of_pos_of_nonneg h₀ (Finset.sum_nonneg fun i _ => (ha i).le)

theorem dirichletValue_ne_zero {d : ℕ} {a : Fin d → ℂ} {a₀ : ℂ} (ha : ∀ i, 0 < (a i).re)
    (h₀ : 0 < a₀.re) : dirichletValue a a₀ ≠ 0 :=
  div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h₀)
    (Finset.prod_ne_zero_iff.2 fun i _ => Complex.Gamma_ne_zero_of_re_pos (ha i)))
    (Complex.Gamma_ne_zero_of_re_pos (re_add_sum_pos ha h₀))

theorem dirichletAt_zero : DirichletAt 0 := by
  intro a a₀ _ h₀ s hs
  have h1 : dirichletFun a a₀ s = fun _ => (s : ℂ) ^ (a₀ - 1) := by
    ext x
    rw [dirichletFun, indicator_of_mem
      (show x ∈ openSimplex 0 s from ⟨fun i => i.elim0, by simpa using hs⟩)]
    simp
  have h2 : dirichletValue a a₀ = 1 := by
    rw [dirichletValue]
    simp [Complex.Gamma_ne_zero_of_re_pos h₀]
  rw [h1, h2]
  have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
    rw [volume_pi, Measure.pi_of_empty]
    infer_instance
  refine ⟨integrable_const _, ?_⟩
  rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  simp

/-- The iterated integral of the step. -/
theorem integral_dirichlet_step {d : ℕ} (hd : DirichletAt d) (a : Fin (d + 1) → ℂ) (a₀ : ℂ)
    (ha : ∀ i, 0 < (a i).re) (h₀ : 0 < a₀.re) {s : ℝ} (hs : 0 < s) :
    ∫ x₀, halfPow (a 0) x₀ * ∫ y, dirichletFun (fun i => a i.succ) a₀ (s - x₀) y =
      (s : ℂ) ^ (a₀ + ∑ i, a i - 1) * dirichletValue a a₀ := by
  set A : ℂ := a₀ + ∑ i : Fin d, a i.succ with hA
  set D : ℂ := dirichletValue (fun i => a i.succ) a₀ with hD
  have hApos : 0 < A.re := re_add_sum_pos (fun i => ha i.succ) h₀
  have h1 : (fun x₀ => halfPow (a 0) x₀ * ∫ y, dirichletFun (fun i => a i.succ) a₀ (s - x₀) y) =
      (Ioo 0 s).indicator fun x₀ : ℝ =>
        (x₀ : ℂ) ^ (a 0 - 1) * ((s : ℂ) - x₀) ^ (A - 1) * D := by
    ext x₀
    by_cases hx : x₀ ∈ Ioo 0 s
    · rw [indicator_of_mem hx, halfPow, indicator_of_mem (mem_Ioi.2 hx.1),
        (hd _ a₀ (fun i => ha i.succ) h₀ (s - x₀) (sub_pos.2 hx.2)).2, Complex.ofReal_sub,
        mul_assoc]
    · rw [indicator_of_notMem hx]
      rcases le_or_gt x₀ 0 with h | h
      · rw [halfPow, indicator_of_notMem (notMem_Ioi.2 h), zero_mul]
      · have h2 : s ≤ x₀ := not_lt.1 fun h' => hx ⟨h, h'⟩
        rw [dirichletFun_of_nonpos _ _ (sub_nonpos.2 h2)]
        simp only [Pi.zero_apply, integral_zero, mul_zero]
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (ha 0) hApos
  have h3 : Complex.Gamma A ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hApos
  have hsum : a₀ + ∑ i, a i = a 0 + A := by
    rw [Fin.sum_univ_succ, hA]
    ring
  have h4 : Complex.Gamma (a 0 + A) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    rw [Complex.add_re]
    exact add_pos (ha 0) hApos
  have h5 : dirichletValue a a₀ = Complex.betaIntegral (a 0) A * D := by
    rw [hD, dirichletValue, dirichletValue, hsum, Fin.prod_univ_succ, ← hA]
    field_simp
    linear_combination (Complex.Gamma a₀ * ∏ i : Fin d, Complex.Gamma (a i.succ)) * h2
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_mul_const,
    Complex.betaIntegral_scaled _ _ hs, hsum, h5, mul_assoc]

theorem DirichletAt.integrable {d : ℕ} (hd : DirichletAt d) {a : Fin d → ℂ} {a₀ : ℂ}
    (ha : ∀ i, 0 < (a i).re) (h₀ : 0 < a₀.re) (s : ℝ) : Integrable (dirichletFun a a₀ s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [dirichletFun_of_nonpos a a₀ hs]
    exact integrable_zero _ _ _
  · exact (hd a a₀ ha h₀ s hs).1

theorem dirichletAt_succ {d : ℕ} (hd : DirichletAt d) : DirichletAt (d + 1) := by
  intro a a₀ ha h₀ s hs
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 with he
  have hcons (z : ℝ × (Fin d → ℝ)) : dirichletFun a a₀ s (e.symm z) =
      halfPow (a 0) z.1 * dirichletFun (fun i => a i.succ) a₀ (s - z.1) z.2 := by
    rw [← dirichletFun_cons]
    exact congrArg _ (Fin.insertNth_zero' z.1 z.2)
  have hm : AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => dirichletFun a a₀ s (e.symm z))
      (volume.prod volume) :=
    ((measurable_dirichletFun a a₀ s).comp e.symm.measurable).aestronglyMeasurable
  have hint : Integrable (fun z : ℝ × (Fin d → ℝ) => dirichletFun a a₀ s (e.symm z))
      (volume.prod volume) := by
    refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun x₀ => ?_, ?_⟩
    · simp only [hcons]
      exact (hd.integrable (fun i => ha i.succ) h₀ (s - x₀)).const_mul _
    · have h1 : (fun x₀ => ((∫ y, ‖dirichletFun a a₀ s (e.symm (x₀, y))‖ : ℝ) : ℂ)) =
          fun x₀ => halfPow ((a 0).re : ℂ) x₀ *
            ∫ y, dirichletFun (fun i => ((a i.succ).re : ℂ)) (a₀.re : ℂ) (s - x₀) y := by
        ext x₀
        rw [← integral_complex_ofReal, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        change ((‖dirichletFun a a₀ s (e.symm (x₀, y))‖ : ℝ) : ℂ) = _
        rw [hcons, norm_mul, Complex.ofReal_mul, norm_halfPow, norm_dirichletFun]
      have ha' (i : Fin (d + 1)) : 0 < ((a i).re : ℂ).re := by
        rw [Complex.ofReal_re]
        exact ha i
      have h₀' : 0 < (a₀.re : ℂ).re := by
        rw [Complex.ofReal_re]
        exact h₀
      have h2 := integral_dirichlet_step hd (fun i => ((a i).re : ℂ)) (a₀.re : ℂ) ha' h₀' hs
      have h3 : Integrable fun x₀ =>
          ((∫ y, ‖dirichletFun a a₀ s (e.symm (x₀, y))‖ : ℝ) : ℂ) := by
        refine Integrable.of_integral_ne_zero ?_
        rw [h1, h2]
        refine mul_ne_zero ?_ (dirichletValue_ne_zero ha' h₀')
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')]
        exact Complex.exp_ne_zero _
      exact h3.re
  constructor
  · exact (hp.integrable_comp_emb e.symm.measurableEmbedding).1 hint
  · rw [← hp.integral_comp' (dirichletFun a a₀ s)]
    refine (integral_prod _ hint).trans ?_
    simp only [hcons, integral_const_mul]
    exact integral_dirichlet_step hd a a₀ ha h₀ hs

theorem dirichletAt (d : ℕ) : DirichletAt d := by
  induction d with
  | zero => exact dirichletAt_zero
  | succ d ih => exact dirichletAt_succ ih

/-- *Dirichlet's integral.* Let `a_0, a_1, …, a_d` be complex numbers with `Re a_i > 0`, and let
`S_d` be the simplex `x_1 > 0, …, x_d > 0`, `x_1 + ⋯ + x_d < 1`. Then
`∫_{S_d} x_1^{a_1 - 1} ⋯ x_d^{a_d - 1} (1 - x_1 - ⋯ - x_d)^{a_0 - 1} dx =
Γ(a_0) Γ(a_1) ⋯ Γ(a_d) / Γ(a_0 + a_1 + ⋯ + a_d)`, and the integral converges absolutely. The book
has `d ≥ 1`; here `d = 0` is also allowed. -/
@[book "thm:gmfn-dirichlet"]
theorem gmfn_dirichlet {d : ℕ} (a₀ : ℂ) (a : Fin d → ℂ) (h₀ : 0 < a₀.re)
    (ha : ∀ i, 0 < (a i).re) :
    IntegrableOn (fun x : Fin d → ℝ =>
      (∏ i, (x i : ℂ) ^ (a i - 1)) * (1 - ∑ i, (x i : ℂ)) ^ (a₀ - 1))
      {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} ∧
    ∫ x in {x : Fin d → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i < 1},
      (∏ i, (x i : ℂ) ^ (a i - 1)) * (1 - ∑ i, (x i : ℂ)) ^ (a₀ - 1) =
      Complex.Gamma a₀ * (∏ i, Complex.Gamma (a i)) / Complex.Gamma (a₀ + ∑ i, a i) := by
  have h1 := dirichletAt d a a₀ ha h₀ 1 one_pos
  have h2 : (fun x : Fin d → ℝ =>
      (∏ i, (x i : ℂ) ^ (a i - 1)) * ((1 - ∑ i, x i : ℝ) : ℂ) ^ (a₀ - 1)) =
      fun x : Fin d → ℝ =>
        (∏ i, (x i : ℂ) ^ (a i - 1)) * (1 - ∑ i, (x i : ℂ)) ^ (a₀ - 1) := by
    ext x
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
  rw [Complex.ofReal_one, Complex.one_cpow, one_mul] at h1
  simp only [dirichletFun] at h1
  rw [integrable_indicator_iff (measurableSet_openSimplex d 1),
    integral_indicator (measurableSet_openSimplex d 1), h2] at h1
  exact h1

end Math3.N23
