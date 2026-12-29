/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.N23.Ch09Lommel
import Math3.Core

/-!
# N23 Chapter 9: The zeros of the Bessel functions

For real `ν > -1` the zeros of the entire function `z^(-ν) J_ν(z)` are real and simple, and there
are infinitely many of them. The comparison with `sin (x/2)` shows that there is no last zero.
The positive zeros in their order are `besselZero ν k`, with `k` from 0. The module has also their
interlacing and the orthogonality of the functions `J_ν(j_k r)`.
-/

namespace Math3.N23

open Complex Filter MeasureTheory Set Topology

/-! ## The function on the real line -/

/-- The entire function `F_ν` on the real line, for a real order. -/
noncomputable def besselReal (ν x : ℝ) : ℝ := (besselCore ν x).re

theorem ofReal_besselReal (ν x : ℝ) : (besselReal ν x : ℂ) = besselCore ν x := by
  have h := besselCore_conj ν x
  rw [conj_ofReal] at h
  exact conj_eq_iff_re.1 h.symm

theorem besselReal_eq_zero_iff (ν x : ℝ) : besselReal ν x = 0 ↔ besselCore ν x = 0 := by
  rw [← ofReal_besselReal, ofReal_eq_zero]

theorem hasDerivAt_besselReal (ν x : ℝ) :
    HasDerivAt (besselReal ν) (-(x / 2) * besselReal (ν + 1) x) x := by
  have h := (hasDerivAt_besselCore ν x).real_of_complex
  refine h.congr_deriv ?_
  have h1 : -((x : ℂ) / 2) * besselCore (ν + 1) x =
      ((-(x / 2) * besselReal (ν + 1) x : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_besselReal]
    push_cast
    rfl
  rw [h1, ofReal_re]

theorem continuous_besselReal (ν : ℝ) : Continuous (besselReal ν) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_besselReal ν x).continuousAt

theorem besselReal_rec (ν x : ℝ) :
    (x / 2) ^ 2 * besselReal (ν + 1 + 1) x =
      (ν + 1) * besselReal (ν + 1) x - besselReal ν x := by
  have h := besselCore_rec ν x
  apply ofReal_injective
  push_cast [ofReal_besselReal]
  exact h

/-- The derivative of `x^p F_{ν+1}(x)`. -/
theorem hasDerivAt_rpow_mul_besselReal (ν p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x ^ (p + 1) * besselReal (ν + 1) x)
      (x ^ p * ((p - (2 * ν + 1)) * besselReal (ν + 1) x + 2 * besselReal ν x)) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx.ne')
  rw [add_sub_cancel_right] at h1
  refine (h1.fun_mul (hasDerivAt_besselReal (ν + 1) x)).congr_deriv ?_
  rw [Real.rpow_add_one hx.ne']
  linear_combination -2 * x ^ p * besselReal_rec ν x

/-! ## There is no last zero -/

/-- The solution `x^(ν+1/2) F_ν(x)` of the normal form of Bessel's equation. -/
private noncomputable def normalW (ν x : ℝ) : ℝ := x ^ (ν - 3 / 2 + 1 + 1) * besselReal ν x

/-- The derivative of `normalW`. -/
private noncomputable def normalW' (ν x : ℝ) : ℝ :=
  (ν + 1 / 2) * (x ^ (ν - 3 / 2 + 1) * besselReal ν x) -
    1 / 2 * (x ^ (ν - 3 / 2 + 1 + 1 + 1) * besselReal (ν + 1) x)

private theorem hasDerivAt_normalW (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (normalW ν) (normalW' ν x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := ν - 3 / 2 + 1 + 1) (Or.inl hx.ne')
  rw [add_sub_cancel_right] at h1
  refine (h1.fun_mul (hasDerivAt_besselReal ν x)).congr_deriv ?_
  rw [normalW', Real.rpow_add_one hx.ne' (ν - 3 / 2 + 1 + 1)]
  ring

private theorem hasDerivAt_normalW' (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (normalW' ν) (((ν ^ 2 - 1 / 4) / x ^ 2 - 1) * normalW ν x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := ν - 3 / 2 + 1) (Or.inl hx.ne')
  rw [add_sub_cancel_right] at h1
  have h2 := (h1.fun_mul (hasDerivAt_besselReal ν x)).const_mul (ν + 1 / 2)
  have h3 := (hasDerivAt_rpow_mul_besselReal ν (ν - 3 / 2 + 1 + 1) hx).const_mul (1 / 2)
  refine (h2.fun_sub h3).congr_deriv ?_
  rw [normalW, Real.rpow_add_one hx.ne' (ν - 3 / 2 + 1), Real.rpow_add_one hx.ne' (ν - 3 / 2)]
  field_simp
  ring

/-- The comparison with `sin ((x - X)/2)` on one half period. -/
private theorem sturm_aux {ν X : ℝ} (hX : 0 < X) (hq : ∀ x, X ≤ x → (ν ^ 2 - 1 / 4) / x ^ 2 ≤ 3 / 4)
    (σ : ℝ) (h : ∀ x, X ≤ x → 0 < σ * besselReal ν x) : False := by
  have hW (x : ℝ) (hx : X ≤ x) : 0 < σ * normalW ν x := by
    have h1 := mul_pos (Real.rpow_pos_of_pos (hX.trans_le hx) (ν - 3 / 2 + 1 + 1)) (h x hx)
    rw [normalW]
    linarith
  set D : ℝ → ℝ := fun x => σ * (normalW' ν x * Real.sin ((x - X) / 2) -
    normalW ν x * (Real.cos ((x - X) / 2) * (1 / 2))) with hD
  have hd (x : ℝ) (hx : X ≤ x) : HasDerivAt D
      (((ν ^ 2 - 1 / 4) / x ^ 2 - 3 / 4) * (σ * normalW ν x) * Real.sin ((x - X) / 2)) x := by
    have hx0 := hX.trans_le hx
    have h1 : HasDerivAt (fun x : ℝ => (x - X) / 2) (1 / 2) x :=
      ((hasDerivAt_id' x).sub_const X).div_const 2
    refine ((((hasDerivAt_normalW' ν hx0).fun_mul h1.sin).fun_sub
      ((hasDerivAt_normalW ν hx0).fun_mul (h1.cos.mul_const (1 / 2)))).const_mul σ).congr_deriv ?_
    ring
  have hanti : AntitoneOn D (Icc X (X + 2 * Real.pi)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hd x hx.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      rw [(hd x hx.1.le).deriv]
      have h1 : 0 ≤ Real.sin ((x - X) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
      have h2 : (ν ^ 2 - 1 / 4) / x ^ 2 - 3 / 4 ≤ 0 := by linarith [hq x hx.1.le]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h2 (hW x hx.1.le).le) h1
  have hle : X ≤ X + 2 * Real.pi := by linarith [Real.pi_pos]
  have h1 := hanti (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
  have h2 : D X = -(σ * normalW ν X) / 2 := by
    simp only [hD, sub_self, zero_div, Real.sin_zero, Real.cos_zero]
    ring
  have h3 : D (X + 2 * Real.pi) = σ * normalW ν (X + 2 * Real.pi) / 2 := by
    have h4 : (X + 2 * Real.pi - X) / 2 = Real.pi := by ring
    simp only [hD, h4, Real.sin_pi, Real.cos_pi]
    ring
  rw [h2, h3] at h1
  linarith [hW X le_rfl, hW _ hle]

/-- Beyond each point there is a zero. -/
theorem exists_besselReal_eq_zero (ν X₀ : ℝ) :
    ∃ x, X₀ < x ∧ x ∈ {x : ℝ | besselReal ν x = 0} := by
  by_contra hcon
  push Not at hcon
  set X : ℝ := max X₀ 0 + 2 * |ν| + 1 with hXdef
  have hν := abs_nonneg ν
  have h1 := le_max_left X₀ 0
  have h2 := le_max_right X₀ 0
  have hX0 : 0 < X := by linarith
  have hXX : X₀ < X := by linarith
  have hq (x : ℝ) (hx : X ≤ x) : (ν ^ 2 - 1 / 4) / x ^ 2 ≤ 3 / 4 := by
    have hx0 := hX0.trans_le hx
    rw [div_le_iff₀ (pow_pos hx0 2)]
    have h3 : |ν| ≤ x := by linarith
    have h4 : 2 * |ν| ≤ x := by linarith
    have h5 : (2 * |ν|) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    rw [mul_pow, sq_abs] at h5
    linarith [sq_nonneg x]
  have hne (x : ℝ) (hx : X ≤ x) : besselReal ν x ≠ 0 := hcon x (hXX.trans_le hx)
  have hoc : (besselReal ν '' Ici X).OrdConnected :=
    (isPreconnected_Ici.image _ (continuous_besselReal ν).continuousOn).ordConnected
  rcases lt_or_gt_of_ne (hne X le_rfl) with h3 | h3
  · refine sturm_aux hX0 hq (-1) fun x hx => ?_
    have h4 : besselReal ν x < 0 := by
      by_contra h5
      obtain ⟨y, hy, hy0⟩ := hoc.out (mem_image_of_mem _ (mem_Ici.2 le_rfl))
        (mem_image_of_mem _ (mem_Ici.2 hx)) ⟨h3.le, not_lt.1 h5⟩
      exact hne y hy hy0
    linarith
  · refine sturm_aux hX0 hq 1 fun x hx => ?_
    have h4 : 0 < besselReal ν x := by
      by_contra h5
      obtain ⟨y, hy, hy0⟩ := hoc.out (mem_image_of_mem _ (mem_Ici.2 hx))
        (mem_image_of_mem _ (mem_Ici.2 le_rfl)) ⟨not_lt.1 h5, h3.le⟩
      exact hne y hy hy0
    linarith

/-- In each bounded interval there are only finitely many zeros. -/
theorem finite_besselReal_zeros {ν : ℝ} (hν : -1 < ν) (R : ℝ) :
    ({x | besselReal ν x = 0} ∩ Ioc 0 R).Finite := by
  by_contra hinf
  obtain ⟨x₀, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc (a := (0 : ℝ)) (b := R)) fun x hx => Ioc_subset_Icc_self hx.2
  rw [accPt_iff_frequently_nhdsNE] at hacc
  have hne : ∀ᶠ x in 𝓝[≠] x₀, besselReal ν x ≠ 0 := by
    by_cases h0 : besselReal ν x₀ = 0
    · refine (hasDerivAt_besselReal ν x₀).eventually_ne ?_
      have h1 := (besselReal_eq_zero_iff ν x₀).1 h0
      have h2 := ne_zero_of_besselCore_eq_zero hν h1
      have h3 := besselCore_add_one_ne_zero hν h1
      refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero ?_ two_ne_zero)) ?_
      · exact ofReal_ne_zero.1 h2
      · rw [Ne, besselReal_eq_zero_iff]
        push_cast
        exact h3
    · exact ((continuous_besselReal ν).continuousAt.eventually_ne h0).filter_mono
        nhdsWithin_le_nhds
  exact hacc (hne.mono fun x hx h => hx h.1)

/-! ## A set of positive numbers in its order -/

/-- The positive elements of a set in their order: each one is the infimum of the elements that are
larger than the one before. -/
noncomputable def orderedSeq (S : Set ℝ) : ℕ → ℝ
  | 0 => sInf (S ∩ Ioi 0)
  | k + 1 => sInf (S ∩ Ioi (orderedSeq S k))

section OrderedSeq

variable {S : Set ℝ}

theorem isLeast_sInf_inter_Ioi (hfin : ∀ R, (S ∩ Ioc 0 R).Finite) (hinf : ∀ R, ∃ x, R < x ∧ x ∈ S)
    {c : ℝ} (hc : 0 ≤ c) : IsLeast (S ∩ Ioi c) (sInf (S ∩ Ioi c)) := by
  obtain ⟨y, hy, hyS⟩ := hinf c
  have hT : (S ∩ Ioc c y).Finite :=
    (hfin y).subset fun x hx => ⟨hx.1, hc.trans_lt hx.2.1, hx.2.2⟩
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (S ∩ Ioc c y) id hT ⟨y, hyS, hy, le_rfl⟩
  have h : IsLeast (S ∩ Ioi c) m := by
    refine ⟨⟨hm.1, hm.2.1⟩, fun x hx => ?_⟩
    rcases le_total x y with h1 | h1
    · exact hmin x ⟨hx.1, hx.2, h1⟩
    · exact hm.2.2.trans h1
  rwa [h.csInf_eq]

theorem orderedSeq_pos_mem (hfin : ∀ R, (S ∩ Ioc 0 R).Finite) (hinf : ∀ R, ∃ x, R < x ∧ x ∈ S)
    (k : ℕ) : 0 < orderedSeq S k ∧ orderedSeq S k ∈ S := by
  induction k with
  | zero =>
    have h := (isLeast_sInf_inter_Ioi hfin hinf le_rfl).1
    exact ⟨h.2, h.1⟩
  | succ k ih =>
    have h := (isLeast_sInf_inter_Ioi hfin hinf ih.1.le).1
    exact ⟨ih.1.trans h.2, h.1⟩

theorem orderedSeq_zero_le (hfin : ∀ R, (S ∩ Ioc 0 R).Finite) (hinf : ∀ R, ∃ x, R < x ∧ x ∈ S)
    {x : ℝ} (hx : x ∈ S) (h0 : 0 < x) : orderedSeq S 0 ≤ x :=
  (isLeast_sInf_inter_Ioi hfin hinf le_rfl).2 ⟨hx, h0⟩

theorem orderedSeq_succ_le (hfin : ∀ R, (S ∩ Ioc 0 R).Finite) (hinf : ∀ R, ∃ x, R < x ∧ x ∈ S)
    {x : ℝ} {k : ℕ} (hx : x ∈ S) (h0 : orderedSeq S k < x) : orderedSeq S (k + 1) ≤ x :=
  (isLeast_sInf_inter_Ioi hfin hinf (orderedSeq_pos_mem hfin hinf k).1.le).2 ⟨hx, h0⟩

theorem strictMono_orderedSeq (hfin : ∀ R, (S ∩ Ioc 0 R).Finite)
    (hinf : ∀ R, ∃ x, R < x ∧ x ∈ S) : StrictMono (orderedSeq S) :=
  strictMono_nat_of_lt_succ fun k =>
    (isLeast_sInf_inter_Ioi hfin hinf (orderedSeq_pos_mem hfin hinf k).1.le).1.2

theorem tendsto_orderedSeq (hfin : ∀ R, (S ∩ Ioc 0 R).Finite)
    (hinf : ∀ R, ∃ x, R < x ∧ x ∈ S) : Tendsto (orderedSeq S) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (strictMono_orderedSeq hfin hinf).monotone fun b => ?_
  by_contra hcon
  push Not at hcon
  refine Set.infinite_of_injective_forall_mem (strictMono_orderedSeq hfin hinf).injective
    (fun k => ?_) (hfin b)
  have h := orderedSeq_pos_mem hfin hinf k
  exact ⟨h.2, h.1, (hcon k).le⟩

theorem exists_orderedSeq_eq (hfin : ∀ R, (S ∩ Ioc 0 R).Finite)
    (hinf : ∀ R, ∃ x, R < x ∧ x ∈ S) {x : ℝ} (hx : x ∈ S) (h0 : 0 < x) :
    ∃ k, orderedSeq S k = x := by
  by_contra hcon
  push Not at hcon
  have hlt (k : ℕ) : orderedSeq S k < x := by
    induction k with
    | zero => exact lt_of_le_of_ne (orderedSeq_zero_le hfin hinf hx h0) (hcon 0)
    | succ k ih => exact lt_of_le_of_ne (orderedSeq_succ_le hfin hinf hx ih) (hcon (k + 1))
  obtain ⟨k, hk⟩ := ((tendsto_orderedSeq hfin hinf).eventually_ge_atTop x).exists
  exact absurd hk (not_le.2 (hlt k))

end OrderedSeq

/-! ## The theorem on the zeros -/

/-- The entire function `z^(-ν) J_ν(z)`. For `z = 0` its value is `2^(-ν)/Γ(ν + 1)`. -/
noncomputable def besselEntire (ν z : ℂ) : ℂ := 2 ^ (-ν) * besselCore ν z

/-- For `z ≠ 0` the entire function is `z^(-ν) J_ν(z)` with principal powers. -/
theorem besselEntire_eq (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselEntire ν z = z ^ (-ν) * besselJ ν z := by
  have h1 : (z / 2) ^ ν = z ^ ν * 2 ^ (-ν) := by
    have h2 : z / 2 = (((1 / 2 : ℝ) : ℂ)) * z := by
      push_cast
      ring
    have h3 : arg (((1 / 2 : ℝ) : ℂ)) = 0 := arg_ofReal_of_nonneg (by norm_num)
    rw [h2, mul_cpow (by rw [h3, zero_add]; exact ⟨neg_pi_lt_arg z, arg_le_pi z⟩), mul_comm]
    congr 1
    rw [cpow_neg, ← inv_cpow _ _ (by simpa using Real.pi_ne_zero.symm)]
    norm_num
  rw [besselJ_eq_core, besselEntire, h1, cpow_neg z]
  have h4 : z ^ ν ≠ 0 := by simp [cpow_eq_zero_iff, hz]
  field_simp

theorem besselEntire_eq_zero_iff (ν z : ℂ) : besselEntire ν z = 0 ↔ besselCore ν z = 0 := by
  rw [besselEntire, mul_eq_zero, or_iff_right]
  simp [cpow_eq_zero_iff]

/-- The positive zeros of `J_ν` in their order: `besselZero ν k` is `j_{ν,k+1}` of the handbook. -/
noncomputable def besselZero (ν : ℝ) : ℕ → ℝ := orderedSeq {x | besselReal ν x = 0}

theorem besselZero_pos {ν : ℝ} (hν : -1 < ν) (k : ℕ) : 0 < besselZero ν k :=
  (orderedSeq_pos_mem (finite_besselReal_zeros hν) (exists_besselReal_eq_zero ν) k).1

theorem besselReal_besselZero {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    besselReal ν (besselZero ν k) = 0 :=
  (orderedSeq_pos_mem (finite_besselReal_zeros hν) (exists_besselReal_eq_zero ν) k).2

theorem besselCore_besselZero {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    besselCore ν (besselZero ν k) = 0 :=
  (besselReal_eq_zero_iff ν _).1 (besselReal_besselZero hν k)

theorem strictMono_besselZero {ν : ℝ} (hν : -1 < ν) : StrictMono (besselZero ν) :=
  strictMono_orderedSeq (finite_besselReal_zeros hν) (exists_besselReal_eq_zero ν)

/-- The positive zeros of `J_ν` are the numbers `besselZero ν k`. -/
theorem besselJ_eq_zero_iff {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) :
    besselJ ν x = 0 ↔ ∃ k, besselZero ν k = x := by
  have h1 : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 := by
    simp [cpow_eq_zero_iff, hx.ne']
  rw [besselJ_eq_core, mul_eq_zero, or_iff_right h1, ← besselReal_eq_zero_iff]
  refine ⟨fun h => exists_orderedSeq_eq (finite_besselReal_zeros hν)
    (exists_besselReal_eq_zero ν) h hx, ?_⟩
  rintro ⟨k, rfl⟩
  exact besselReal_besselZero hν k

/-- Let `ν > -1`. All zeros of the entire function `z^(-ν) J_ν(z)` are real and simple, and there
are infinitely many. They are the numbers `± j_{ν,k}`, where `0 < j_{ν,1} < j_{ν,2} < ⋯` and
`j_{ν,k} → ∞`. Here `besselEntire ν` is the entire function and `besselZero ν k` is `j_{ν,k+1}`. -/
@[book "thm:bsfn-zeros"]
theorem bsfn_zeros {ν : ℝ} (hν : -1 < ν) :
    (Differentiable ℂ (besselEntire ν) ∧
      ∀ z : ℂ, z ≠ 0 → besselEntire ν z = z ^ (-ν : ℂ) * besselJ ν z) ∧
    (∀ z : ℂ, besselEntire ν z = 0 → z.im = 0 ∧ deriv (besselEntire ν) z ≠ 0) ∧
    {z : ℂ | besselEntire ν z = 0}.Infinite ∧
    {z : ℂ | besselEntire ν z = 0} =
      {z : ℂ | ∃ k, z = besselZero ν k ∨ z = -(besselZero ν k : ℂ)} ∧
    (∀ k, 0 < besselZero ν k) ∧ StrictMono (besselZero ν) ∧
    Tendsto (besselZero ν) atTop atTop := by
  have hd (z : ℂ) := (hasDerivAt_besselCore ν z).const_mul ((2 : ℂ) ^ (-ν : ℂ))
  have h2 : (2 : ℂ) ^ (-ν : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hset : {z : ℂ | besselEntire ν z = 0} =
      {z : ℂ | ∃ k, z = besselZero ν k ∨ z = -(besselZero ν k : ℂ)} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, besselEntire_eq_zero_iff]
    constructor
    · intro hz
      have him := im_eq_zero_of_besselCore_eq_zero hν hz
      have hzr : z = (z.re : ℂ) := (conj_eq_iff_re.1 (conj_eq_iff_im.2 him)).symm
      have hne : z.re ≠ 0 := by
        intro h0
        rw [h0, ofReal_zero] at hzr
        exact ne_zero_of_besselCore_eq_zero hν hz hzr
      have hz' : besselCore ν (z.re : ℂ) = 0 := by rwa [← hzr]
      rcases lt_or_gt_of_ne hne with h0 | h0
      · have h3 : besselReal ν (-z.re) = 0 := by
          rw [besselReal_eq_zero_iff, ofReal_neg, besselCore_neg]
          exact hz'
        obtain ⟨k, hk⟩ := exists_orderedSeq_eq (finite_besselReal_zeros hν)
          (exists_besselReal_eq_zero ν) h3 (neg_pos.2 h0)
        refine ⟨k, Or.inr ?_⟩
        rw [besselZero, hk, ofReal_neg, neg_neg]
        exact hzr
      · obtain ⟨k, hk⟩ := exists_orderedSeq_eq (finite_besselReal_zeros hν)
          (exists_besselReal_eq_zero ν) ((besselReal_eq_zero_iff ν _).2 hz') h0
        refine ⟨k, Or.inl ?_⟩
        rw [besselZero, hk]
        exact hzr
    · rintro ⟨k, rfl | rfl⟩
      · exact besselCore_besselZero hν k
      · rw [besselCore_neg]
        exact besselCore_besselZero hν k
  refine ⟨⟨fun z => (hd z).differentiableAt, fun z hz => besselEntire_eq ν hz⟩, fun z hz => ?_, ?_,
    hset, besselZero_pos hν, strictMono_besselZero hν,
    tendsto_orderedSeq (finite_besselReal_zeros hν) (exists_besselReal_eq_zero ν)⟩
  · rw [besselEntire_eq_zero_iff] at hz
    refine ⟨im_eq_zero_of_besselCore_eq_zero hν hz, ?_⟩
    have h3 : deriv (besselEntire ν) z =
        2 ^ (-ν : ℂ) * (-(z / 2) * besselCore (ν + 1) z) := (hd z).deriv
    rw [h3]
    exact mul_ne_zero h2 (mul_ne_zero
      (neg_ne_zero.2 (div_ne_zero (ne_zero_of_besselCore_eq_zero hν hz) two_ne_zero))
      (besselCore_add_one_ne_zero hν hz))
  · rw [hset]
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (besselZero ν k : ℂ))
      (ofReal_injective.comp (strictMono_besselZero hν).injective) fun k => ⟨k, Or.inl rfl⟩

/-! ## Interlacing -/

/-- Two sequences that separate each other. -/
theorem interlacing_of_separation {S T : Set ℝ} (hS : ∀ R, (S ∩ Ioc 0 R).Finite)
    (hS' : ∀ R, ∃ x, R < x ∧ x ∈ S) (hT : ∀ R, (T ∩ Ioc 0 R).Finite)
    (hT' : ∀ R, ∃ x, R < x ∧ x ∈ T) (h0 : ∀ y ∈ T, 0 < y → ∃ x ∈ S, 0 < x ∧ x < y)
    (h1 : ∀ y ∈ T, ∀ z ∈ T, 0 < y → y < z → ∃ x ∈ S, y < x ∧ x < z)
    (h2 : ∀ y ∈ S, ∀ z ∈ S, 0 < y → y < z → ∃ x ∈ T, y < x ∧ x < z) (k : ℕ) :
    orderedSeq S k < orderedSeq T k ∧ orderedSeq T k < orderedSeq S (k + 1) := by
  have mS := orderedSeq_pos_mem hS hS'
  have mT := orderedSeq_pos_mem hT hT'
  have sS := strictMono_orderedSeq hS hS'
  have sT := strictMono_orderedSeq hT hT'
  induction k with
  | zero =>
    constructor
    · obtain ⟨x, hx, hx0, hxy⟩ := h0 _ (mT 0).2 (mT 0).1
      exact (orderedSeq_zero_le hS hS' hx hx0).trans_lt hxy
    · obtain ⟨x, hx, hx0, hxy⟩ := h2 _ (mS 0).2 _ (mS 1).2 (mS 0).1 (sS zero_lt_one)
      exact (orderedSeq_zero_le hT hT' hx ((mS 0).1.trans hx0)).trans_lt hxy
  | succ k ih =>
    have h3 : orderedSeq S (k + 1) < orderedSeq T (k + 1) := by
      obtain ⟨x, hx, hx0, hxy⟩ := h1 _ (mT k).2 _ (mT (k + 1)).2 (mT k).1 (sT k.lt_succ_self)
      exact (orderedSeq_succ_le hS hS' hx (ih.1.trans hx0)).trans_lt hxy
    refine ⟨h3, ?_⟩
    obtain ⟨x, hx, hx0, hxy⟩ := h2 _ (mS (k + 1)).2 _ (mS (k + 1 + 1)).2 (mS (k + 1)).1
      (sS (k + 1).lt_succ_self)
    exact (orderedSeq_succ_le hT hT' hx (ih.2.trans hx0)).trans_lt hxy

/-- For `ν > -1` and `k ≥ 1` we have `j_{ν,k} < j_{ν+1,k} < j_{ν,k+1}`. Here `k` starts at 0. -/
@[book "prop:bsfn-interlacing"]
theorem bsfn_interlacing {ν : ℝ} (hν : -1 < ν) (k : ℕ) :
    besselZero ν k < besselZero (ν + 1) k ∧ besselZero (ν + 1) k < besselZero ν (k + 1) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hp : 0 < 2 * ν + 1 + 1 := by linarith
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => x ^ (2 * ν + 1 + 1) * besselReal (ν + 1) x)
        (x ^ (2 * ν + 1) * (2 * besselReal ν x)) x := by
    refine (hasDerivAt_rpow_mul_besselReal ν (2 * ν + 1) hx).congr_deriv ?_
    ring
  have hc : Continuous fun x : ℝ => x ^ (2 * ν + 1 + 1) * besselReal (ν + 1) x :=
    (Real.continuous_rpow_const hp.le).mul (continuous_besselReal _)
  have key (x : ℝ) (hx : 0 < x) (h : x ^ (2 * ν + 1) * (2 * besselReal ν x) = 0) :
      besselReal ν x = 0 := by
    have h1 := (mul_eq_zero.1 h).resolve_left (Real.rpow_pos_of_pos hx _).ne'
    linarith
  refine interlacing_of_separation (finite_besselReal_zeros hν) (exists_besselReal_eq_zero ν)
    (finite_besselReal_zeros hν1) (exists_besselReal_eq_zero (ν + 1)) ?_ ?_ ?_ k
  · intro y hy hy0
    have hy' : besselReal (ν + 1) y = 0 := hy
    obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hy0 hc.continuousOn
      (by rw [Real.zero_rpow hp.ne', zero_mul, hy', mul_zero]) fun x hx => hd x hx.1
    exact ⟨x, key x hx.1 hx0, hx⟩
  · intro y hy z hz hy0 hyz
    have hy' : besselReal (ν + 1) y = 0 := hy
    have hz' : besselReal (ν + 1) z = 0 := hz
    obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hyz hc.continuousOn
      (by rw [hy', hz', mul_zero, mul_zero]) fun x hx => hd x (hy0.trans hx.1)
    exact ⟨x, key x (hy0.trans hx.1) hx0, hx⟩
  · intro y hy z hz hy0 hyz
    have hy' : besselReal ν y = 0 := hy
    have hz' : besselReal ν z = 0 := hz
    obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hyz (continuous_besselReal ν).continuousOn
      (hy'.trans hz'.symm) fun x _ => hasDerivAt_besselReal ν x
    have h1 : -(x / 2) ≠ 0 := by
      have h2 := half_pos (hy0.trans hx.1)
      exact (neg_neg_of_pos h2).ne
    exact ⟨x, (mul_eq_zero.1 hx0).resolve_left h1, hx⟩

/-! ## Orthogonality -/

/-- The product of the two functions in terms of the entire function. -/
private theorem besselJ_mul_besselJ_mul (ν : ℝ) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) : besselJ ν ((a * r : ℝ) : ℂ) * besselJ ν ((b * r : ℝ) : ℂ) * r =
      ((a : ℂ) / 2) ^ (ν : ℂ) * ((b : ℂ) / 2) ^ (ν : ℂ) *
        (((r ^ (2 * ν + 1) : ℝ) : ℂ) * (besselCore ν (a * r) * besselCore ν (b * r))) := by
  have h1 (c : ℝ) (hc : 0 < c) : (((c * r : ℝ) : ℂ) / 2) ^ (ν : ℂ) =
      ((c : ℂ) / 2) ^ (ν : ℂ) * ((r ^ ν : ℝ) : ℂ) := by
    have h2 : ((c * r : ℝ) : ℂ) / 2 = ((c / 2 : ℝ) : ℂ) * (r : ℂ) := by
      push_cast
      ring
    rw [h2, mul_cpow_ofReal_nonneg (by positivity) hr.le, ofReal_cpow hr.le]
    push_cast
    rfl
  have h3 : ((r ^ (2 * ν + 1) : ℝ) : ℂ) = ((r ^ ν : ℝ) : ℂ) * ((r ^ ν : ℝ) : ℂ) * r := by
    rw [Real.rpow_add_one hr.ne', two_mul, Real.rpow_add hr]
    push_cast
    rfl
  rw [besselJ_eq_core, besselJ_eq_core, h1 a ha, h1 b hb, h3]
  push_cast
  ring

/-- Let `ν > -1`. Then the integral of `J_ν(j_k r) J_ν(j_l r) r` over `(0, 1)` is `0` for `k ≠ l`,
and it is `J_{ν+1}(j_k)² / 2` for `k = l`. -/
@[book "prop:bsfn-orthogonality"]
theorem bsfn_orthogonality {ν : ℝ} (hν : -1 < ν) (k l : ℕ) :
    ∫ r in (0 : ℝ)..1, besselJ ν ((besselZero ν k * r : ℝ) : ℂ) *
      besselJ ν ((besselZero ν l * r : ℝ) : ℂ) * r =
        if k = l then 1 / 2 * besselJ (ν + 1) (besselZero ν k) ^ 2 else 0 := by
  have hk := besselZero_pos hν k
  have hl := besselZero_pos hν l
  have h1 : ∫ r in (0 : ℝ)..1, besselJ ν ((besselZero ν k * r : ℝ) : ℂ) *
      besselJ ν ((besselZero ν l * r : ℝ) : ℂ) * r =
      ∫ r in (0 : ℝ)..1, ((besselZero ν k : ℂ) / 2) ^ (ν : ℂ) *
        ((besselZero ν l : ℂ) / 2) ^ (ν : ℂ) * (((r ^ (2 * ν + 1) : ℝ) : ℂ) *
          (besselCore ν (besselZero ν k * r) * besselCore ν (besselZero ν l * r))) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    rw [uIoc_of_le zero_le_one] at hr
    exact besselJ_mul_besselJ_mul ν hk hl hr.1
  rw [h1, intervalIntegral.integral_const_mul]
  split_ifs with hkl
  · subst hkl
    rw [lommel_one hν (besselCore_besselZero hν k), besselJ_eq_core]
    have h2 : (besselZero ν k : ℂ) / 2 ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.2 hk.ne') two_ne_zero
    rw [cpow_add _ _ h2, cpow_one]
    ring
  · have h2 := lommel_two hν (besselCore_besselZero hν k) (besselCore_besselZero hν l)
    have h3 : (besselZero ν k : ℂ) ^ 2 - (besselZero ν l : ℂ) ^ 2 ≠ 0 := by
      intro h4
      have h5 : besselZero ν k ^ 2 = besselZero ν l ^ 2 := by
        exact_mod_cast sub_eq_zero.1 h4
      exact hkl ((strictMono_besselZero hν).injective
        ((pow_left_inj₀ hk.le hl.le two_ne_zero).1 h5))
    rw [(mul_eq_zero.1 h2).resolve_left h3, mul_zero]

end Math3.N23
