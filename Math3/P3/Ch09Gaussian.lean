/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.P3.Ch07Gaussian
import Math3.P3.Ch09ConditionalExpectations

/-!
# P3 Chapter 9: Conditioning a Gaussian vector

This module states and proves the conditioning of a Gaussian vector from Chapter 9 of the volume
P3. It builds on the Gaussian vectors of Chapter 7 and the regular conditional laws of
`Math3.P3.Ch09ConditionalExpectations`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Matrix

variable {m : ℕ}

/-- The vector `a = Σ_YY⁻¹ c` of the regression of the first coordinate on the others, for a
covariance matrix `S` of size `1 + m`. -/
noncomputable def cexpGaussGain (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin m → ℝ :=
  (S.submatrix Fin.succ Fin.succ)⁻¹ *ᵥ fun l => S 0 l.succ

/-- The variance `v = Var X - ⟨a, c⟩` that is left after the regression. -/
noncomputable def cexpGaussVar (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  S 0 0 - cexpGaussGain S ⬝ᵥ fun l => S 0 l.succ

/-- The best guess `h(y) = μ_X + ⟨a, y - μ_Y⟩`. -/
noncomputable def cexpGaussPred (μ : EuclideanSpace ℝ (Fin (m + 1)))
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  μ 0 + ∑ l, cexpGaussGain S l * (y l - μ l.succ)

/-- The last `m` coordinates of a vector of `ℝ^{1 + m}`. -/
def cexpGaussTail (z : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun l => z l.succ

theorem measurable_cexpGaussTail : Measurable (cexpGaussTail (m := m)) :=
  (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun l => by fun_prop)

theorem measurable_cexpGaussPred (μ : EuclideanSpace ℝ (Fin (m + 1)))
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Measurable (cexpGaussPred μ S) := by
  unfold cexpGaussPred
  fun_prop

/-- The kernel `y ↦ N(h(y), v)`. -/
noncomputable def cexpGaussKernel (μ : EuclideanSpace ℝ (Fin (m + 1)))
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : CexpProbKernel (EuclideanSpace ℝ (Fin m)) ℝ where
  toFun y := gaussianReal (cexpGaussPred μ S y) (cexpGaussVar S).toNNReal
  isProb _ := inferInstance
  measurable_apply B hB := by
    set v := (cexpGaussVar S).toNNReal
    have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin m) × ℝ | cexpGaussPred μ S p.1 + p.2 ∈ B} :=
      ((measurable_cexpGaussPred μ S).comp measurable_fst |>.add measurable_snd) hB
    have e : ∀ y, gaussianReal (cexpGaussPred μ S y) v B = gaussianReal 0 v
        (Prod.mk y ⁻¹' {p : EuclideanSpace ℝ (Fin m) × ℝ | cexpGaussPred μ S p.1 + p.2 ∈ B}) :=
      fun y => by
        rw [← zero_add (cexpGaussPred μ S y), ← gaussianReal_map_const_add,
          Measure.map_apply (measurable_const_add _) hB]
        rfl
    have h2 : (fun y => gaussianReal (cexpGaussPred μ S y) v B) = fun y => gaussianReal 0 v
        (Prod.mk y ⁻¹' {p : EuclideanSpace ℝ (Fin m) × ℝ | cexpGaussPred μ S p.1 + p.2 ∈ B}) :=
      funext e
    change Measurable fun y => gaussianReal (cexpGaussPred μ S y) v B
    rw [h2]
    exact measurable_measure_prodMk_left hs

/-- The matrix that sends `z` to `(z_0 - ⟨a, (z_1, …, z_m)⟩, z_1, …, z_m)`. -/
noncomputable def cexpGaussMat (a : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i k => Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (motive := fun _ => ℝ) 1 (fun l => -a l) k) (fun j => if k = j.succ then 1 else 0) i

theorem cexpGaussMat_mulVec_zero (a : Fin m → ℝ) (x : Fin (m + 1) → ℝ) :
    (cexpGaussMat a *ᵥ x) 0 = x 0 - ∑ l, a l * x l.succ := by
  simp only [Matrix.mulVec, dotProduct, cexpGaussMat, Matrix.of_apply, Fin.cases_zero,
    Fin.cases_succ, Fin.sum_univ_succ]
  rw [one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

theorem cexpGaussMat_mulVec_succ (a : Fin m → ℝ) (x : Fin (m + 1) → ℝ) (j : Fin m) :
    (cexpGaussMat a *ᵥ x) j.succ = x j.succ := by
  simp [Matrix.mulVec, dotProduct, cexpGaussMat]

theorem cexpGaussMat_mul_zero (a : Fin m → ℝ) (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) : (cexpGaussMat a * N) 0 k = N 0 k - ∑ l, a l * N l.succ k := by
  simp only [Matrix.mul_apply, cexpGaussMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.sum_univ_succ]
  rw [one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

theorem cexpGaussMat_mul_transpose_succ (a : Fin m → ℝ) (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin (m + 1)) (j : Fin m) : (N * (cexpGaussMat a)ᵀ) i j.succ = N i j.succ := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  simp [cexpGaussMat]

theorem cexpGaussMat_mul_transpose_zero (a : Fin m → ℝ)
    (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin (m + 1)) :
    (N * (cexpGaussMat a)ᵀ) i 0 = N i 0 - ∑ l, a l * N i l.succ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cexpGaussMat, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_succ]
  rw [mul_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem cexp_gauss_integrable [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    {c : ℝ} {v : ℝ≥0} (h : P.map W = gaussianReal c v) : Integrable W P := by
  have hi : Integrable id (P.map W) := by
    rw [h]
    exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  exact (integrable_map_measure hi.aestronglyMeasurable hW.aemeasurable).1 hi

/-- **Proposition (conditioning a Gaussian vector).** Let `(X, Y)` be a Gaussian vector in
`ℝ^{1 + m}`, with `X` real and `Y = (Y_1, …, Y_m)`, with the means `μ_X` and `μ_Y`, the
covariance matrix `Σ_YY` of `Y`, and `c_j = Cov(X, Y_j)`. Let `Σ_YY` be invertible, let
`a = Σ_YY⁻¹ c`, and let `v = Var X - ⟨a, c⟩`. Then
1. `E[X | Y] = μ_X + ⟨a, Y - μ_Y⟩`;
2. the law `N(μ_X + ⟨a, y - μ_Y⟩, v)` is a regular conditional law of `X` given `Y = y`.
Moreover the error `W = X - E[X | Y]` is independent of `Y`, with the law `N(0, v)`.

In Lean: the vector `Z = (X, Y)` is a Gaussian vector with the mean `μ` and the covariance
matrix `S`, so `X = Z_0`, `Y` is `cexpGaussTail Z`, `Σ_YY` is `S` without its first row and
column, `c_j = S_{0, j+1}`, `a` is `cexpGaussGain S`, `v` is `cexpGaussVar S` and
`h(y) = μ_X + ⟨a, y - μ_Y⟩` is `cexpGaussPred μ S y`. The first part holds almost surely, with
`E[X | Y] = E[X | σ(Y)]`. The second part says that `0 ≤ v` and that the kernel
`y ↦ N(h(y), v)`, `cexpGaussKernel μ S`, is a regular conditional law. In the last part `W` is
`X - h(Y)`, which is `X - E[X | Y]` almost surely by the first part. -/
@[book "prop:cexp-gaussian"]
theorem cexp_gaussian [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ (Fin (m + 1))}
    {μ : EuclideanSpace ℝ (Fin (m + 1))} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hZ : LindGaussianVector P Z μ S) (hdet : (S.submatrix Fin.succ Fin.succ).det ≠ 0) :
    P[fun ω => Z ω 0 | MeasurableSpace.comap (fun ω => cexpGaussTail (Z ω)) inferInstance]
        =ᵐ[P] (fun ω => cexpGaussPred μ S (cexpGaussTail (Z ω))) ∧
      (0 ≤ cexpGaussVar S ∧
        IsCexpRegularCondLaw P (cexpGaussKernel μ S) (fun ω => Z ω 0)
          (fun ω => cexpGaussTail (Z ω))) ∧
      IndepFun (fun ω => Z ω 0 - cexpGaussPred μ S (cexpGaussTail (Z ω)))
        (fun ω => cexpGaussTail (Z ω)) P ∧
      P.map (fun ω => Z ω 0 - cexpGaussPred μ S (cexpGaussTail (Z ω))) =
        gaussianReal 0 (cexpGaussVar S).toNNReal := by
  -- notation
  set X : Ω → ℝ := fun ω => Z ω 0 with hXdef
  set Y : Ω → EuclideanSpace ℝ (Fin m) := fun ω => cexpGaussTail (Z ω) with hYdef
  set h := cexpGaussPred μ S with hhdef
  set W : Ω → ℝ := fun ω => X ω - h (Y ω) with hWdef
  set B := cexpGaussMat (cexpGaussGain S) with hB
  -- symmetry and `Σ a = c`
  have hsym : ∀ i j, S i j = S j i := fun i j =>
    (star_trivial (S i j)).symm.trans (hZ.posSemidef.1.apply j i)
  have hSa : S.submatrix Fin.succ Fin.succ *ᵥ cexpGaussGain S = fun l => S 0 l.succ := by
    rw [cexpGaussGain, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  have hsum : ∀ l : Fin m, ∑ i, cexpGaussGain S i * S i.succ l.succ = S 0 l.succ := fun l => by
    have h1 := congrFun hSa l
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [hsym i.succ l.succ, mul_comm]
  -- the covariance matrix of `(W, Y)`
  have hBS0 : (B * S) 0 0 = cexpGaussVar S := by
    rw [hB, cexpGaussMat_mul_zero, cexpGaussVar, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [hsym l.succ 0]
  have hBSs : ∀ l : Fin m, (B * S) 0 l.succ = 0 := fun l => by
    rw [hB, cexpGaussMat_mul_zero, hsum l, sub_self]
  have hM00 : (B * S * Bᵀ) 0 0 = cexpGaussVar S := by
    rw [hB, cexpGaussMat_mul_transpose_zero, ← hB, hBS0]
    simp only [hBSs, mul_zero, Finset.sum_const_zero, sub_zero]
  have hM0s : ∀ l : Fin m, (B * S * Bᵀ) 0 l.succ = 0 := fun l => by
    rw [hB, cexpGaussMat_mul_transpose_succ, ← hB, hBSs]
  -- the vector `(W, Y)` as an affine image of `Z`
  set cv : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (Pi.single 0 (-(B *ᵥ μ.ofLp) 0)) with hcv
  set V : Ω → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun ω => WithLp.toLp 2 (B *ᵥ (Z ω).ofLp) + cv with hVdef
  set M : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (B *ᵥ μ.ofLp) + cv with hMdef
  have hV : LindGaussianVector P V M (B * S * Bᵀ) := lind_gaussian_affine hZ B cv
  have hV0 : ∀ ω, V ω 0 = W ω := fun ω => by
    simp only [hVdef, hcv, hWdef, hhdef, hXdef, hYdef, PiLp.add_apply,
      Pi.single_eq_same, hB, cexpGaussMat_mulVec_zero, cexpGaussPred, cexpGaussTail]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hVs : ∀ ω (l : Fin m), V ω l.succ = Y ω l := fun ω l => by
    simp only [hVdef, hcv, hYdef, PiLp.add_apply, PiLp.toLp_apply, hB, cexpGaussMat_mulVec_succ,
      cexpGaussTail, Pi.single_eq_of_ne (Fin.succ_ne_zero l), add_zero]
  have hM0 : M 0 = 0 := by
    simp only [hMdef, hcv, PiLp.add_apply, Pi.single_eq_same, add_neg_cancel]
  -- measurability
  have hZm := hZ.measurable
  have hXm : Measurable X := by fun_prop
  have hYm : Measurable Y := measurable_cexpGaussTail.comp hZm
  have hhm : Measurable h := measurable_cexpGaussPred μ S
  have hWm : Measurable W := hXm.sub (hhm.comp hYm)
  -- independence
  have hind : IndepFun W Y P := by
    have h0 := (lind_uncorrelated_independent hV).2 {0} fun i hi j hj => by
      obtain rfl := Finset.mem_singleton.1 hi
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (fun hj0 => hj (Finset.mem_singleton.2 hj0))
      exact hM0s l
    have hφ : Measurable fun p : {i // i ∈ ({0} : Finset (Fin (m + 1)))} → ℝ =>
        p ⟨0, Finset.mem_singleton_self 0⟩ := measurable_pi_apply _
    have hψ : Measurable fun q : {j // j ∉ ({0} : Finset (Fin (m + 1)))} → ℝ =>
        (WithLp.toLp 2 fun l : Fin m =>
          q ⟨l.succ, fun h0 => Fin.succ_ne_zero l (Finset.mem_singleton.1 h0)⟩ :
            EuclideanSpace ℝ (Fin m)) :=
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
        (measurable_pi_iff.2 fun l => measurable_pi_apply _)
    refine (h0.comp hφ hψ).congr (ae_of_all _ fun ω => hV0 ω) (ae_of_all _ fun ω => ?_)
    exact congrArg (WithLp.toLp 2) (funext fun l => hVs ω l)
  -- the law of `W`
  have hlawW : P.map W = gaussianReal 0 (cexpGaussVar S).toNNReal := by
    have h1 := (measurePreserving_eval_multivariateGaussian (μ := M) hV.posSemidef
      (i := 0)).map_eq
    rw [← lind_gaussian_law hV, Measure.map_map (by fun_prop) hV.measurable, hM0, hM00] at h1
    rw [← h1]
    exact congrArg (fun f => P.map f) (funext fun ω => (hV0 ω).symm)
  have hv : 0 ≤ cexpGaussVar S := by
    rw [← hM00]
    exact hV.posSemidef.diag_nonneg
  -- integrability
  have hZi : ∀ i, Integrable (fun ω => Z ω i) P := fun i => by
    have h1 := (measurePreserving_eval_multivariateGaussian (μ := μ) hZ.posSemidef
      (i := i)).map_eq
    rw [← lind_gaussian_law hZ, Measure.map_map (by fun_prop) hZm] at h1
    exact cexp_gauss_integrable (by fun_prop) h1
  have hWi : Integrable W P := cexp_gauss_integrable hWm hlawW
  have hXi : Integrable X P := hZi 0
  have hhYi : Integrable (fun ω => h (Y ω)) P := by
    have e : (fun ω => h (Y ω)) = fun ω => X ω - W ω := funext fun ω => by
      simp only [hWdef]
      ring
    rw [e]
    exact hXi.sub hWi
  -- part 1
  have hpart1 : P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω => h (Y ω) := by
    have hXeq : X = W + fun ω => h (Y ω) :=
      funext fun ω => (sub_add_cancel (X ω) (h (Y ω))).symm
    have hmY : MeasurableSpace.comap Y inferInstance ≤ ‹MeasurableSpace Ω› := hYm.comap_le
    have hWc : P[W | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ => (0 : ℝ) := by
      have h1 := condExp_indep_eq hWm.comap_le hmY (comap_measurable W).stronglyMeasurable
        ((IndepFun_iff_Indep W Y P).1 hind)
      have h2 : ∫ ω, W ω ∂P = 0 := by
        rw [← hM0, ← (lind_gaussian_moments hV).1 0]
        exact integral_congr_ae (ae_of_all _ fun ω => (hV0 ω).symm)
      rw [h2] at h1
      exact h1
    have hhc : P[fun ω => h (Y ω) | MeasurableSpace.comap Y inferInstance] =
        fun ω => h (Y ω) :=
      condExp_of_stronglyMeasurable hmY (hhm.comp (comap_measurable Y)).stronglyMeasurable hhYi
    rw [hXeq]
    filter_upwards [condExp_add hWi hhYi (MeasurableSpace.comap Y inferInstance), hWc]
      with ω h1 h2
    rw [h1, Pi.add_apply, h2, hhc, zero_add]
  -- the joint law of `(Y, X)`
  have hmap : P.map (fun ω => (Y ω, X ω)) = P.map Y ⊗ₘ (cexpGaussKernel μ S).toKernel := by
    have hYW : Measurable fun ω => (Y ω, W ω) := hYm.prodMk hWm
    set F : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × ℝ :=
      fun p => (p.1, p.2 + h p.1) with hF
    have hFm : Measurable F := measurable_fst.prodMk (measurable_snd.add (hhm.comp measurable_fst))
    have e : (fun ω => (Y ω, X ω)) = F ∘ fun ω => (Y ω, W ω) := funext fun ω => by
      simp only [hF, Function.comp_apply, hWdef, sub_add_cancel]
    have hprod : P.map (fun ω => (Y ω, W ω)) = (P.map Y).prod (P.map W) :=
      (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hWm.aemeasurable).1 hind.symm
    rw [e, ← Measure.map_map hFm hYW, hprod, hlawW]
    ext s hs
    rw [Measure.map_apply hFm hs, Measure.prod_apply (hFm hs), Measure.compProd_apply hs]
    refine lintegral_congr fun y => ?_
    rw [CexpProbKernel.toKernel_apply]
    change _ = gaussianReal (h y) (cexpGaussVar S).toNNReal (Prod.mk y ⁻¹' s)
    rw [← zero_add (h y), ← gaussianReal_map_const_add,
      Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
    congr 1
    ext w
    change (y, w + h y) ∈ s ↔ (y, h y + w) ∈ s
    rw [add_comm w]
  -- part 2
  have hpart2 : IsCexpRegularCondLaw P (cexpGaussKernel μ S) X Y := by
    intro A hA
    have hκ := ae_of_ae_map hYm.aemeasurable
      (condDistrib_ae_eq_of_measure_eq_compProd hYm.aemeasurable hXm.aemeasurable hmap)
    filter_upwards [hκ, condDistrib_ae_eq_condExp hYm hXm hA] with ω h1 h2
    exact (congrArg (fun ν : Measure ℝ => ν.real A) h1.symm).trans h2
  exact ⟨hpart1, ⟨hv, hpart2⟩, hind, hlawW⟩

end Math3.P3
