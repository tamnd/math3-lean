/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Math3.P1.Ch06ContinuousDistributions
import Math3.P1.Ch11CentralLimitTheorem
import Math3.P1.Ch13Simulation
import Math3.P3.Ch06LevyContinuity

/-!
# P3 Chapter 7: Gaussian vectors and the central limit theorem in several dimensions

This module states and proves results of Chapter 7 of the volume P3.

* Gaussian vectors, their linear images, their moments and the independence of coordinates.
* The central limit theorem in `ℝ^d`.
* The limit law of Pearson's statistic.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Definition (Gaussian vector).** Let `μ ∈ ℝ^d`, and let `Σ` be a symmetric positive
semidefinite `d × d` matrix. A random vector `X` in `ℝ^d` is a Gaussian vector with the mean `μ`
and the covariance `Σ` when `φ_X(t) = E e^{i⟨t, X⟩} = exp(i⟨t, μ⟩ - ⟨t, Σt⟩/2)` for all `t` in
`ℝ^d`. -/
@[book "def:lind-gaussian-vector"]
structure LindGaussianVector (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) : Prop where
  measurable : Measurable X
  posSemidef : S.PosSemidef
  chf_eq : ∀ t : EuclideanSpace ℝ (Fin d), chfVec P X t =
    Complex.exp (Complex.I * ((t.ofLp ⬝ᵥ m.ofLp : ℝ) : ℂ) -
      1 / 2 * ((t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) : ℂ))

theorem lind_form_measurable {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (a : EuclideanSpace ℝ (Fin d)) : Measurable fun ω => ∑ i, a i * X ω i := by
  fun_prop

/-- A linear map of a Gaussian vector plus a constant is a Gaussian vector. -/
theorem lind_gaussian_affine {X : Ω → EuclideanSpace ℝ (Fin d)} {m : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (h : LindGaussianVector P X m S) {n : ℕ}
    (B : Matrix (Fin n) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    LindGaussianVector P (fun ω => WithLp.toLp 2 (B *ᵥ (X ω).ofLp) + c)
      (WithLp.toLp 2 (B *ᵥ m.ofLp) + c) (B * S * Bᵀ) := by
  have hX := h.measurable
  refine ⟨?_, ?_, fun t => ?_⟩
  · refine Measurable.add_const ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => ?_)) c
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.posSemidef.mul_mul_conjTranspose_same B
  · have h1 : ∀ v : Fin d → ℝ, t.ofLp ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ t.ofLp) ⬝ᵥ v := fun v => by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have h2 : ∀ ω, ∑ i, t i * (WithLp.toLp 2 (B *ᵥ (X ω).ofLp) + c) i =
        ∑ j, (WithLp.toLp 2 (Bᵀ *ᵥ t.ofLp)) j * X ω j + t.ofLp ⬝ᵥ c.ofLp := fun ω => by
      change t.ofLp ⬝ᵥ (B *ᵥ (X ω).ofLp + c.ofLp) = (Bᵀ *ᵥ t.ofLp) ⬝ᵥ (X ω).ofLp + _
      rw [dotProduct_add, h1]
    have h3 : chfVec P (fun ω => WithLp.toLp 2 (B *ᵥ (X ω).ofLp) + c) t =
        Complex.exp (Complex.I * ((t.ofLp ⬝ᵥ c.ofLp : ℝ) : ℂ)) *
          chfVec P X (WithLp.toLp 2 (Bᵀ *ᵥ t.ofLp)) := by
      rw [chfVec, chfVec, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change Complex.exp _ = Complex.exp _ * Complex.exp _
      rw [h2 ω, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h4 : t.ofLp ⬝ᵥ (WithLp.toLp 2 (B *ᵥ m.ofLp) + c).ofLp =
        (Bᵀ *ᵥ t.ofLp) ⬝ᵥ m.ofLp + t.ofLp ⬝ᵥ c.ofLp := by
      change t.ofLp ⬝ᵥ (B *ᵥ m.ofLp + c.ofLp) = _
      rw [dotProduct_add, h1]
    have h5 : t.ofLp ⬝ᵥ (B * S * Bᵀ) *ᵥ t.ofLp =
        (Bᵀ *ᵥ t.ofLp) ⬝ᵥ S *ᵥ (Bᵀ *ᵥ t.ofLp) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
    rw [h3, h.chf_eq, h4, h5, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- A vector with independent standard normal coordinates is Gaussian. -/
theorem lind_gaussian_standard [IsProbabilityMeasure P] {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable Z) (hind : iIndepFun (fun i ω => Z ω i) P)
    (hlaw : ∀ i, P.map (fun ω => Z ω i) = gaussianReal 0 1) : LindGaussianVector P Z 0 1 := by
  refine ⟨hZ, Matrix.PosSemidef.one, fun t => ?_⟩
  have hZi : ∀ i, Measurable fun ω => Z ω i := fun i => by fun_prop
  have h1 : ∀ i, chf P (fun ω => Z ω i) (t i) =
      Complex.exp (-(1 / 2 * ((t i * t i : ℝ) : ℂ))) := fun i => by
    rw [chf_eq_charFun (hZi i), hlaw i, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [(chf_vector_uniqueness.{_, 0} hZ).2.1 hind t, Finset.prod_congr rfl fun i _ => h1 i,
    ← Complex.exp_sum]
  congr 1
  have h2 : t.ofLp ⬝ᵥ (0 : EuclideanSpace ℝ (Fin d)).ofLp = 0 := by
    change t.ofLp ⬝ᵥ (0 : Fin d → ℝ) = 0
    exact dotProduct_zero _
  rw [h2, Matrix.one_mulVec, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Complex.ofReal_zero, mul_zero, zero_sub]
  rfl

/-- The value of the quadratic form of a covariance matrix is not negative. -/
theorem lind_quad_nonneg {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (a : Fin d → ℝ) :
    0 ≤ a ⬝ᵥ S *ᵥ a := by
  simpa using hS.dotProduct_mulVec_nonneg a

/-- The linear forms of a Gaussian vector are normal. -/
theorem lind_gaussian_form [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (h : LindGaussianVector P X m S) (a : EuclideanSpace ℝ (Fin d)) :
    P.map (fun ω => ∑ i, a i * X ω i) =
      gaussianReal (a.ofLp ⬝ᵥ m.ofLp) (a.ofLp ⬝ᵥ S *ᵥ a.ofLp).toNNReal := by
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [← chf_eq_charFun (lind_form_measurable h.measurable a), chf_linear_form, h.chf_eq,
    charFun_gaussianReal, Real.coe_toNNReal _ (lind_quad_nonneg h.posSemidef _)]
  have h1 : (s • a).ofLp = s • a.ofLp := rfl
  rw [h1, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  congr 1
  simp only [smul_eq_mul]
  push_cast
  ring

/-- The mean and the variance of a variable with a normal law. -/
theorem lind_normal_moments {Y : Ω → ℝ} (hY : Measurable Y) {m : ℝ} {v : ℝ≥0}
    (h : P.map Y = gaussianReal m v) :
    MemLp Y 2 P ∧ ∫ ω, Y ω ∂P = m ∧ Var[Y; P] = v := by
  have hG : HasGaussianLaw Y P :=
    (⟨hY.aemeasurable, h⟩ : HasLaw Y (gaussianReal m v) P).hasGaussianLaw
  refine ⟨hG.memLp_two, ?_, ?_⟩
  · have h1 := integral_map hY.aemeasurable (f := fun x : ℝ => x) (μ := P)
      measurable_id.aestronglyMeasurable
    rw [h, integral_id_gaussianReal] at h1
    exact h1.symm
  · have h1 := variance_map (X := id) (μ := P) (Y := Y) measurable_id.aemeasurable hY.aemeasurable
    rw [h, variance_id_gaussianReal] at h1
    exact h1.symm

/-- The mean and the variance of a linear form of a vector with finite second moments. -/
theorem lind_form_moments [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (h2 : ∀ i, MemLp (fun ω => X ω i) 2 P) {m : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hm : ∀ i, ∫ ω, X ω i ∂P = m i)
    (hS : ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; P] = S i j) (a : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => ∑ i, a i * X ω i) 2 P ∧ ∫ ω, ∑ i, a i * X ω i ∂P = a.ofLp ⬝ᵥ m.ofLp ∧
      Var[fun ω => ∑ i, a i * X ω i; P] = a.ofLp ⬝ᵥ S *ᵥ a.ofLp := by
  have h3 : ∀ i, MemLp (fun ω => a i * X ω i) 2 P := fun i => (h2 i).const_mul (a i)
  refine ⟨memLp_finsetSum _ fun i _ => h3 i, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => (h3 i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, hm i]
  · rw [variance_fun_sum h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hS i j]
    ring

/-- The law of a Gaussian vector is Mathlib's multivariate Gaussian measure. -/
theorem lind_gaussian_law [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (h : LindGaussianVector P X m S) : P.map X = multivariateGaussian m S := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← chfVec_eq_charFun h.measurable, h.chf_eq, charFun_multivariateGaussian h.posSemidef]
  have h1 : ⟪t, m⟫ = t.ofLp ⬝ᵥ m.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1]
  congr 1
  ring

/-- For each mean and each positive semidefinite matrix, the multivariate Gaussian measure is the
law of a Gaussian vector. -/
theorem lind_gaussian_exists (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : LindGaussianVector (multivariateGaussian m S) id m S := by
  refine ⟨measurable_id, hS, fun t => ?_⟩
  rw [chfVec_eq_charFun measurable_id, Measure.map_id, charFun_multivariateGaussian hS]
  have h1 : ⟪t, m⟫ = t.ofLp ⬝ᵥ m.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1]
  congr 1
  ring

section Factor

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A positive semidefinite matrix has the form `A Aᵀ`. -/
theorem lind_posSemidef_factor {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, S = A * Aᵀ := by
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  refine ⟨bᵀ, ?_⟩
  rw [Matrix.transpose_transpose, hb, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

end Factor

/-- The mean and the covariances of a Gaussian vector. -/
theorem lind_gaussian_moments [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (h : LindGaussianVector P X m S) :
    (∀ i, ∫ ω, X ω i ∂P = m i) ∧ ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; P] = S i j := by
  have hX := h.measurable
  constructor
  · intro i
    have h1 := (measurePreserving_eval_multivariateGaussian (μ := m) h.posSemidef (i := i)).map_eq
    rw [← lind_gaussian_law h, Measure.map_map (by fun_prop) hX] at h1
    exact (lind_normal_moments (by fun_prop) h1).2.1
  · intro i j
    have h1 := covariance_eval_multivariateGaussian (μ := m) h.posSemidef i j
    rw [← lind_gaussian_law h, covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable] at h1
    exact h1

/-- A vector whose linear forms are normal or constant is Gaussian. -/
theorem lind_gaussian_of_forms [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) (h : ∀ a : EuclideanSpace ℝ (Fin d), ∃ (m : ℝ) (v : ℝ≥0),
      P.map (fun ω => ∑ i, a i * X ω i) = gaussianReal m v) :
    ∃ m S, LindGaussianVector P X m S := by
  have hXi : ∀ i, Measurable fun ω => X ω i := fun i => by fun_prop
  have h2 : ∀ i, MemLp (fun ω => X ω i) 2 P := fun i => by
    obtain ⟨m, v, hv⟩ := h (EuclideanSpace.single i 1)
    have h3 : (fun ω => ∑ j, (EuclideanSpace.single i (1 : ℝ)) j * X ω j) = fun ω => X ω i := by
      funext ω
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [h3] at hv
    exact (lind_normal_moments (hXi i) hv).1
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => ∫ ω, X ω i ∂P
  let S : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => cov[fun ω => X ω i, fun ω => X ω j; P]
  have h3 := lind_form_moments h2 (m := m) (S := S) (fun _ => rfl) fun _ _ => rfl
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simp [S, covariance_comm]
    · have h4 := (h3 (WithLp.toLp 2 x)).2.2
      rw [star_trivial]
      exact h4 ▸ variance_nonneg _ _
  refine ⟨m, S, hX, hS, fun t => ?_⟩
  obtain ⟨r, v, hv⟩ := h t
  have h4 := lind_normal_moments (lind_form_measurable hX t) hv
  have h5 := chf_linear_form P X t 1
  rw [one_smul, chf_eq_charFun (lind_form_measurable hX t), hv, charFun_gaussianReal,
    ← h4.2.1, ← h4.2.2, (h3 t).2.1, (h3 t).2.2] at h5
  rw [← h5]
  congr 1
  push_cast
  ring

/-- **Proposition (properties of Gaussian vectors).** 1. For each `μ` and each symmetric positive
semidefinite `Σ`, there is a Gaussian vector `N(μ, Σ)`: if `Σ = A Aᵀ` and `Z` has independent
standard normal coordinates, then `μ + AZ ~ N(μ, Σ)`. 2. If `X ~ N(μ, Σ)` in `ℝ^d`, `B` is an
`m × d` matrix and `c ∈ ℝ^m`, then `BX + c ~ N(Bμ + c, B Σ Bᵀ)`. 3. A random vector `X` is
Gaussian if and only if `⟨a, X⟩` is normal or constant for each `a ∈ ℝ^d`. 4. If `X ~ N(μ, Σ)`,
then `E X = μ` and `Cov(X_i, X_j) = Σ_ij`.

In Lean: part 1 says that each such `Σ` has the form `A Aᵀ`, that a law `N(μ, Σ)` exists, and that
`μ + AZ` has this law. In part 3 the law `gaussianReal m 0` is the point mass at `m`, the law of a
constant. -/
@[book "prop:lind-gaussian-linear"]
theorem lind_gaussian_linear [IsProbabilityMeasure P] :
    ((∀ (m : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef →
        (∃ A : Matrix (Fin d) (Fin d) ℝ, S = A * Aᵀ) ∧
        ∃ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν ∧
          LindGaussianVector ν id m S) ∧
      ∀ (n : ℕ) (A : Matrix (Fin d) (Fin n) ℝ) (m : EuclideanSpace ℝ (Fin d))
        (Z : Ω → EuclideanSpace ℝ (Fin n)), Measurable Z → iIndepFun (fun i ω => Z ω i) P →
        (∀ i, P.map (fun ω => Z ω i) = gaussianReal 0 1) →
        LindGaussianVector P (fun ω => m + WithLp.toLp 2 (A *ᵥ (Z ω).ofLp)) m (A * Aᵀ)) ∧
    (∀ (X : Ω → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d))
      (S : Matrix (Fin d) (Fin d) ℝ), LindGaussianVector P X m S →
      ∀ (n : ℕ) (B : Matrix (Fin n) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin n)),
        LindGaussianVector P (fun ω => WithLp.toLp 2 (B *ᵥ (X ω).ofLp) + c)
          (WithLp.toLp 2 (B *ᵥ m.ofLp) + c) (B * S * Bᵀ)) ∧
    (∀ X : Ω → EuclideanSpace ℝ (Fin d), Measurable X →
      ((∃ m S, LindGaussianVector P X m S) ↔ ∀ a : EuclideanSpace ℝ (Fin d),
        ∃ (m : ℝ) (v : ℝ≥0), P.map (fun ω => ∑ i, a i * X ω i) = gaussianReal m v)) ∧
    ∀ (X : Ω → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d))
      (S : Matrix (Fin d) (Fin d) ℝ), LindGaussianVector P X m S →
      (∀ i, ∫ ω, X ω i ∂P = m i) ∧ ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; P] = S i j := by
  refine ⟨⟨fun m S hS => ⟨lind_posSemidef_factor hS, _, inferInstance, lind_gaussian_exists m hS⟩,
    fun n A m Z hZ hind hlaw => ?_⟩, fun X m S h n B c => lind_gaussian_affine h B c,
    fun X hX => ⟨?_, lind_gaussian_of_forms hX⟩, fun X m S h => lind_gaussian_moments h⟩
  · have h1 := lind_gaussian_affine (lind_gaussian_standard hZ hind hlaw) A m
    have h2 : WithLp.toLp 2 (A *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) + m = m := by
      have h3 : (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 := rfl
      rw [h3, Matrix.mulVec_zero, WithLp.toLp_zero, zero_add]
    rw [h2, Matrix.mul_one] at h1
    simpa only [add_comm] using h1
  · rintro ⟨m, S, h⟩ a
    exact ⟨_, _, lind_gaussian_form h a⟩

/-- **Proposition (uncorrelated Gaussian coordinates are independent).** Let `X ~ N(μ, Σ)`. If `Σ`
is diagonal, the coordinates `X_1, …, X_d` are independent. More generally, if the coordinates
split into two groups with `Σ_ij = 0` for `i` in the first and `j` in the second, the two groups
are independent.

In Lean: the first group is a finite set `s` of indices, and the second group is the rest. -/
@[book "prop:lind-uncorrelated-independent"]
theorem lind_uncorrelated_independent [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (h : LindGaussianVector P X m S) :
    ((∀ i j, i ≠ j → S i j = 0) → iIndepFun (fun i ω => X ω i) P) ∧
    ∀ s : Finset (Fin d), (∀ i ∈ s, ∀ j ∉ s, S i j = 0) →
      IndepFun (fun ω (i : {i // i ∈ s}) => X ω i) (fun ω (j : {j // j ∉ s}) => X ω j) P := by
  have hG : HasGaussianLaw X P := by
    refine ⟨h.measurable.aemeasurable, ?_⟩
    rw [lind_gaussian_law h]
    infer_instance
  have hcov := (lind_gaussian_moments h).2
  constructor
  · intro hS
    have h1 : HasGaussianLaw (fun ω i => X ω i) P :=
      hG.map_fun (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) i)
    exact HasGaussianLaw.iIndepFun_of_covariance_eq_zero (X := fun i ω => X ω i) h1
      fun i j hij => (hcov i j).trans (hS i j hij)
  · intro s hS
    have h1 : HasGaussianLaw (fun ω => ((fun i : {i // i ∈ s} => X ω i),
        fun j : {j // j ∉ s} => X ω j)) P :=
      hG.map_fun ((ContinuousLinearMap.pi fun i : {i // i ∈ s} =>
        EuclideanSpace.proj (𝕜 := ℝ) (i : Fin d)).prod
          (ContinuousLinearMap.pi fun j : {j // j ∉ s} =>
            EuclideanSpace.proj (𝕜 := ℝ) (j : Fin d)))
    exact HasGaussianLaw.indepFun_of_covariance_eval (X := fun (i : {i // i ∈ s}) ω => X ω i)
      (Y := fun (j : {j // j ∉ s}) ω => X ω j) h1 fun i j =>
        (hcov i j).trans (hS i i.2 j j.2)

/-! ### The central limit theorem in several dimensions -/

/-- The scaled and centered sums of random vectors are random vectors. -/
theorem lind_scaled_sum_measurable {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, Measurable (X n)) (m : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Measurable fun ω => (√n)⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • m) := by
  have h : Measurable fun ω => ∑ k ∈ Finset.range n, X k ω - (n : ℝ) • m :=
    (Finset.measurable_fun_sum _ fun k _ => hX k).sub_const _
  exact h.const_smul (√(n : ℝ))⁻¹

/-- **Theorem (the central limit theorem in ℝ^d).** Let `X_1, X_2, …` be independent random
vectors in `ℝ^d` with the same law, the mean `μ`, and finite second moments, with the matrix of
covariances `Σ`. Then `(X_1 + ⋯ + X_n - nμ)/√n ⇒ N(0, Σ)`.

In Lean: `Σ` is positive semidefinite, so that the law `N(0, Σ)` exists, and the limit is stated
for each vector `Z` with this law. -/
@[book "thm:lind-multivariate"]
theorem lind_multivariate [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X P) (hlaw : ∀ n, P.map (X n) = P.map (X 0))
    (h2 : ∀ i, MemLp (fun ω => X 0 ω i) 2 P) {m : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hm : ∀ i, ∫ ω, X 0 ω i ∂P = m i)
    (hS : ∀ i j, cov[fun ω => X 0 ω i, fun ω => X 0 ω j; P] = S i j)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] :
    S.PosSemidef ∧ ∀ Z : Ω' → EuclideanSpace ℝ (Fin d), LindGaussianVector P' Z 0 S →
      wconvInLaw (fun _ => P)
        (fun n ω => (√n)⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • m)) P' Z := by
  have hform := lind_form_moments h2 hm hS
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simp [← hS, covariance_comm]
    · have h4 := (hform (WithLp.toLp 2 x)).2.2
      rw [star_trivial]
      exact h4 ▸ variance_nonneg _ _
  intro Z hZ
  have hT : ∀ n : ℕ, Measurable fun ω =>
      (√n)⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • m) :=
    lind_scaled_sum_measurable hX m
  refine ((chf_cramer_wold (P := fun _ => P) hT hZ.measurable).out 2 1).1 fun t => ?_
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑ i, t i * x i
  have hg : Measurable g := by fun_prop
  have hU : ∀ k, IdentDistrib (fun ω => g (X k ω)) (fun ω => g (X 0 ω)) P P := fun k =>
    (⟨(hX k).aemeasurable, (hX 0).aemeasurable, hlaw k⟩ :
      IdentDistrib (X k) (X 0) P P).comp hg
  have hUind : iIndepFun (fun k ω => g (X k ω)) P := hind.comp (fun _ => g) fun _ => hg
  obtain ⟨hU2, hUm, hUv⟩ := hform t
  have hY : HasLaw (fun ω => ∑ i, t i * Z ω i)
      (gaussianReal 0 Var[fun ω => g (X 0 ω); P].toNNReal) P' := by
    refine ⟨(lind_form_measurable hZ.measurable t).aemeasurable, ?_⟩
    have h1 := lind_gaussian_form hZ t
    have h3 : t.ofLp ⬝ᵥ (0 : EuclideanSpace ℝ (Fin d)).ofLp = 0 := by
      change t.ofLp ⬝ᵥ (0 : Fin d → ℝ) = 0
      exact dotProduct_zero _
    rw [h3] at h1
    rw [h1]
    exact congrArg (fun v : ℝ => gaussianReal 0 v.toNNReal) hUv.symm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k ω => g (X k ω)) hY hU2
    hUind hU
  have h5 := (wconvWeak_iff_tendsto (μs := fun n : ℕ => P.map fun ω =>
      (√n)⁻¹ * (∑ k ∈ Finset.range n, g (X k ω) - n * ∫ ω, g (X 0 ω) ∂P))
    (μ := P'.map fun ω => ∑ i, t i * Z ω i)).2 hclt.tendsto
  have h6 : ∀ n : ℕ, (fun ω => ∑ i, t i *
      ((√n)⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • m)) i) = fun ω =>
      (√n)⁻¹ * (∑ k ∈ Finset.range n, g (X k ω) - n * ∫ ω, g (X 0 ω) ∂P) := fun n => by
    funext ω
    have h7 : ∀ i, (∑ k ∈ Finset.range n, X k ω) i = ∑ k ∈ Finset.range n, X k ω i := fun i => by
      change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (∑ k ∈ Finset.range n, X k ω) = _
      rw [map_sum]
      rfl
    have h8 : ∫ ω, g (X 0 ω) ∂P = ∑ i, t i * m i := hUm
    have h9 : ∑ k ∈ Finset.range n, g (X k ω) =
        ∑ i, t i * ∑ k ∈ Finset.range n, X k ω i := by
      simp only [g, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h8, h9, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, h7, smul_eq_mul, smul_eq_mul]
    ring
  simpa only [wconvInLaw, h6] using h5

/-! ### The chi-squared law -/

/-- The generating function of the square of a standard normal variable. -/
theorem lind_gaussian_sq_mgf {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  have h0 : 0 < 1 - 2 * t := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := fun x => by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add, NNReal.coe_one, mul_one, mul_one]
    congr 2
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_gaussian]
  have h2 : Real.pi / (1 / 2 - t) = 2 * Real.pi * (1 - 2 * t)⁻¹ := by
    have h3 : 1 / 2 - t ≠ 0 := by linarith
    field_simp
  rw [h2, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (1 - 2 * t)⁻¹, Real.sqrt_inv,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The generating function of the gamma law. -/
theorem lind_gamma_mgf {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    ∫ x, Real.exp (t * x) ∂(gammaMeasure a r) = (r / (r - t)) ^ a := by
  have hrt : 0 < r - t := sub_pos.2 ht
  have hc : 0 ≤ (r / (r - t)) ^ a := by positivity
  have hpt : ∀ x : ℝ, gammaPDF a r x * ENNReal.ofReal (Real.exp (t * x)) =
      ENNReal.ofReal ((r / (r - t)) ^ a) * gammaPDF a (r - t) x := fun x => by
    rw [gammaPDF, gammaPDF, ← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x),
      ← ENNReal.ofReal_mul hc]
    congr 1
    rw [gammaPDFReal, gammaPDFReal]
    split_ifs
    · have h1 : Real.exp (-(r * x)) * Real.exp (t * x) = Real.exp (-((r - t) * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 : (r / (r - t)) ^ a * (r - t) ^ a = r ^ a := by
        rw [Real.div_rpow hr.le hrt.le, div_mul_cancel₀ _ (by positivity)]
      rw [mul_assoc, h1, ← h2]
      ring
    · simp
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(gammaMeasure a r) =
      ENNReal.ofReal ((r / (r - t)) ^ a) := by
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
    simp only [Pi.mul_apply, hpt]
    have hm' : Measurable (gammaPDF a (r - t)) :=
      (measurable_gammaPDFReal a (r - t)).ennreal_ofReal
    rw [lintegral_const_mul _ hm',
      lintegral_gammaPDF_eq_one ha hrt, mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
    (by fun_prop), h1, ENNReal.toReal_ofReal hc]

/-- The sum of the squares of `n` independent standard normal variables has the chi-squared law
with `n` degrees of freedom. -/
theorem lind_chi_squared [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z P)
    (hlaw : ∀ j, P.map (Z j) = gaussianReal 0 1) :
    P.map (fun ω => ∑ j, Z j ω ^ 2) = P1.clChiSqLaw n := by
  have ha : (0 : ℝ) < n / 2 := by positivity
  have hY : Measurable fun ω => ∑ j, Z j ω ^ 2 := by fun_prop
  rw [P1.clChiSqLaw_eq]
  have : IsProbabilityMeasure (gammaMeasure ((n : ℝ) / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure ha (by norm_num)
  have h1 : ∀ t : ℝ, t < 1 / 2 → ∀ j, mgf (fun ω => Z j ω ^ 2) P t = (√(1 - 2 * t))⁻¹ :=
    fun t ht j => by
      rw [mgf, ← lind_gaussian_sq_mgf ht, ← hlaw j,
        integral_map (hZ j).aemeasurable (by fun_prop)]
  have h2 : ∀ t : ℝ, t < 1 / 2 → mgf (fun ω => ∑ j, Z j ω ^ 2) P t =
      (√(1 - 2 * t))⁻¹ ^ n := fun t ht => by
    have h3 : (fun ω => ∑ j, Z j ω ^ 2) = ∑ j, fun ω => Z j ω ^ 2 := by
      funext ω
      simp
    have h4 : iIndepFun (fun j ω => Z j ω ^ 2) P :=
      hind.comp (fun _ x => x ^ 2) fun _ => by fun_prop
    rw [h3, h4.mgf_sum (fun j => (hZ j).pow_const 2) Finset.univ,
      Finset.prod_congr rfl fun j _ => h1 t ht j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h3 : ∀ t : ℝ, t < 1 / 2 → 0 < √(1 - 2 * t) := fun t ht =>
    Real.sqrt_pos.2 (by linarith)
  have h4 : ∀ t : ℝ, t < 1 / 2 → mgf id (gammaMeasure ((n : ℝ) / 2) (1 / 2)) t =
      (√(1 - 2 * t))⁻¹ ^ n := fun t ht => by
    have h5 := lind_gamma_mgf ha (by norm_num : (0 : ℝ) < 1 / 2) ht
    have h6 : (1 / 2 : ℝ) / (1 / 2 - t) = (1 - 2 * t)⁻¹ := by
      have h7 : 1 / 2 - t ≠ 0 := by linarith
      have h8 : 1 - 2 * t ≠ 0 := by linarith
      field_simp
    have h9 : 0 ≤ (1 - 2 * t)⁻¹ := inv_nonneg.2 (by linarith)
    refine h5.trans ?_
    rw [h6, ← Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h9]
    congr 1
    ring
  refine P1.clt_measure_ext_of_mgf (s := 1 / 2) (by norm_num) (fun t ht => ?_)
    (fun t ht => ?_) fun t ht => ?_
  · refine Integrable.of_integral_ne_zero ?_
    have h5 := congrFun (mgf_id_map (μ := P) hY.aemeasurable) t
    rw [h2 t ht.2] at h5
    exact h5.trans_ne (pow_ne_zero _ (inv_ne_zero (h3 t ht.2).ne'))
  · refine Integrable.of_integral_ne_zero ?_
    exact (h4 t ht.2).trans_ne (pow_ne_zero _ (inv_ne_zero (h3 t ht.2).ne'))
  · rw [mgf_id_map hY.aemeasurable, h2 t ht.2, h4 t ht.2]

/-! ### Pearson's statistic -/

/-- The mean of a function of a variable with finitely many values. -/
theorem lind_cell_integral [IsProbabilityMeasure P] {k : ℕ} {J : Ω → Fin k} (hJ : Measurable J)
    {p : Fin k → ℝ} (hp : ∀ i, P.real {ω | J ω = i} = p i) (f : Fin k → ℝ) :
    ∫ ω, f (J ω) ∂P = ∑ j, p j * f j := by
  rw [← integral_map hJ.aemeasurable (f := f) (Measurable.of_discrete).aestronglyMeasurable,
    integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_measureReal_apply hJ (measurableSet_singleton j), smul_eq_mul, ← hp j]
  rfl

/-- The standardized indicators of the cells. -/
noncomputable def lindCell {k : ℕ} (p : Fin k → ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => ((if j = i then 1 else 0) - p i) / √(p i)

/-- The matrix of the covariances of the standardized indicators. -/
noncomputable def lindCellCov {k : ℕ} (p : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - √(p i) * √(p j)

theorem lind_cell_moments [IsProbabilityMeasure P] {k : ℕ} {J : Ω → Fin k} (hJ : Measurable J)
    {p : Fin k → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hp : ∀ i, P.real {ω | J ω = i} = p i) :
    (∀ i, MemLp (fun ω => lindCell p (J ω) i) 2 P) ∧
    (∀ i, ∫ ω, lindCell p (J ω) i ∂P = 0) ∧
    ∀ i j, cov[fun ω => lindCell p (J ω) i, fun ω => lindCell p (J ω) j; P] =
      lindCellCov p i j := by
  have hsq : ∀ i, √(p i) * √(p i) = p i := fun i => Real.mul_self_sqrt (hp0 i).le
  have hne : ∀ i, √(p i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hp0 i)).ne'
  have hL : ∀ i, MemLp (fun ω => lindCell p (J ω) i) 2 P := fun i => by
    refine MemLp.of_bound ?_ (∑ j, ‖lindCell p j i‖) (ae_of_all _ fun ω => ?_)
    · exact ((Measurable.of_discrete (f := fun j => lindCell p j i)).comp hJ).aestronglyMeasurable
    · exact Finset.single_le_sum (f := fun j => ‖lindCell p j i‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ (J ω))
  have hE : ∀ i, ∫ ω, lindCell p (J ω) i ∂P = 0 := fun i => by
    rw [lind_cell_integral hJ hp fun j => lindCell p j i]
    have h1 : ∀ j, p j * lindCell p j i = ((if j = i then p i else 0) - p j * p i) / √(p i) :=
      fun j => by
        change p j * (((if j = i then 1 else 0) - p i) / √(p i)) = _
        split_ifs with h
        · rw [h]; ring
        · ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp1, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i),
      one_mul, sub_self, zero_div]
  refine ⟨hL, hE, fun i l => ?_⟩
  rw [covariance_eq_sub (hL i) (hL l), hE i, hE l, mul_zero, sub_zero]
  change ∫ ω, lindCell p (J ω) i * lindCell p (J ω) l ∂P = _
  rw [lind_cell_integral hJ hp fun j => lindCell p j i * lindCell p j l]
  have h1 : ∀ j, p j * (lindCell p j i * lindCell p j l) =
      ((if j = i then (if i = l then p i else 0) else 0) - (if j = i then p i * p l else 0) -
        (if j = l then p i * p l else 0) + p j * (p i * p l)) / (√(p i) * √(p l)) := fun j => by
    change p j * (((if j = i then 1 else 0) - p i) / √(p i) *
      (((if j = l then 1 else 0) - p l) / √(p l))) = _
    by_cases h2 : j = i
    · subst h2
      by_cases h3 : j = l
      · subst h3
        simp only [ite_true]
        ring
      · simp only [h3, ite_true, ite_false]
        ring
    · by_cases h3 : j = l
      · subst h3
        simp only [h2, ite_true, ite_false]
        ring
      · simp only [h2, h3, ite_false]
        ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
  change _ = (if i = l then 1 else 0) - √(p i) * √(p l)
  rw [div_eq_iff (mul_ne_zero (hne i) (hne l))]
  have h4 : √(p i) * √(p l) * (√(p i) * √(p l)) = p i * p l := by
    calc _ = (√(p i) * √(p i)) * (√(p l) * √(p l)) := by ring
      _ = _ := by rw [hsq, hsq]
  split_ifs with h
  · subst h
    linear_combination h4 - hsq i
  · linear_combination h4

/-- The matrix of the standardized indicators is `B Bᵀ` for a matrix `B` with `k - 1` orthonormal
columns. -/
theorem lind_cell_factor {r : ℕ} {p : Fin (r + 1) → ℝ} (hp0 : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) :
    ∃ B : Matrix (Fin (r + 1)) (Fin r) ℝ, lindCellCov p = B * Bᵀ ∧ Bᵀ * B = 1 := by
  let q : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 fun i => √(p i)
  have hq : ‖q‖ = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← hp1]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp0 i).le
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have ho : Orthonormal ℝ (({Fin.last r} : Set (Fin (r + 1))).domRestrict fun _ => q) :=
    ⟨fun _ => hq, fun i j hij => (hij (Subtype.ext (i.2.trans j.2.symm))).elim⟩
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbq : b (Fin.last r) = q := hb _ rfl
  refine ⟨Matrix.of fun i j => b (Fin.castSucc j) i, ?_, ?_⟩
  · ext i l
    have h1 := b.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
      one_mul, conj_trivial] at h1
    rw [Fin.sum_univ_castSucc, hbq] at h1
    have h2 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (r + 1))) l =
        if i = l then 1 else 0 := by
      rw [PiLp.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [h2] at h1
    change _ + √(p i) * √(p l) = _ at h1
    change (if i = l then 1 else 0) - √(p i) * √(p l) =
      ∑ j, b (Fin.castSucc j) i * b (Fin.castSucc j) l
    rw [← h1, add_sub_cancel_right]
  · ext i l
    have h1 := orthonormal_iff_ite.1 b.orthonormal (Fin.castSucc i) (Fin.castSucc l)
    rw [Matrix.one_apply]
    refine Eq.trans ?_ (h1.trans (if_congr Fin.castSucc_inj rfl rfl))
    change ∑ j, b (Fin.castSucc i) j * b (Fin.castSucc l) j = _
    simp [PiLp.inner_apply, mul_comm]

/-- **Proposition (the limit law of Pearson's statistic).** Let `p_1, …, p_k > 0` with
`∑ p_i = 1`. Let `J_1, J_2, …` be independent with `P(J = i) = p_i`, let `O_i` be the number of
`m ≤ n` with `J_m = i`, and let `X_n² = ∑_i (O_i - n p_i)²/(n p_i)`. Then `X_n² ⇒ χ²(k - 1)`.

In Lean: `k ≥ 2`, because the chi-squared law of the book has at least one degree of freedom. The
sum of the `p_i` is `1` because they are the probabilities of the values of `J`. -/
@[book "prop:lind-pearson"]
theorem lind_pearson [IsProbabilityMeasure P] {k : ℕ} (hk : 2 ≤ k) {J : ℕ → Ω → Fin k}
    (hJ : ∀ n, Measurable (J n)) (hind : iIndepFun J P) {p : Fin k → ℝ} (hp0 : ∀ i, 0 < p i)
    (hp : ∀ n i, P.real {ω | J n ω = i} = p i) :
    IsProbabilityMeasure (P1.clChiSqLaw (k - 1)) ∧
    wconvWeak (fun n : ℕ => P.map fun ω => P1.simChiSquared (n : ℝ) p fun i =>
      P1.simCount (fun j : Fin n => J j) i ω) (P1.clChiSqLaw (k - 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 0 < r := by omega
  rw [Nat.add_sub_cancel]
  have hp1 : ∑ i, p i = 1 := by
    have h1 := lind_cell_integral (hJ 0) (hp 0) fun _ => 1
    simpa using h1.symm
  -- the vectors of the standardized indicators
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin (r + 1)) := fun n ω => lindCell p (J n ω)
  have hg : Measurable (lindCell p) := .of_discrete
  have hV : ∀ n, Measurable (V n) := fun n => hg.comp (hJ n)
  have hVind : iIndepFun V P := hind.comp (fun _ => lindCell p) fun _ => hg
  have hJlaw : ∀ n, P.map (J n) = P.map (J 0) := fun n => by
    refine Measure.ext_of_singleton fun i => ?_
    rw [Measure.map_apply (hJ n) (measurableSet_singleton i),
      Measure.map_apply (hJ 0) (measurableSet_singleton i)]
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    exact (hp n i).trans (hp 0 i).symm
  have hVlaw : ∀ n, P.map (V n) = P.map (V 0) := fun n => by
    have h1 : ∀ n, P.map (V n) = (P.map (J n)).map (lindCell p) := fun n =>
      (Measure.map_map hg (hJ n)).symm
    rw [h1, h1, hJlaw]
  obtain ⟨hV2, hVm, hVS⟩ := lind_cell_moments (hJ 0) hp0 hp1 (hp 0)
  obtain ⟨B, hB1, hB2⟩ := lind_cell_factor hp0 hp1
  -- the limit vector
  let P' : Measure (Fin r → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hZind : iIndepFun (fun (i : Fin r) (z : Fin r → ℝ) => z i) P' :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have hZlaw : ∀ i : Fin r, P'.map (fun z => z i) = gaussianReal 0 1 := fun i =>
    (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) i).map_eq
  have hW := lind_gaussian_affine (lind_gaussian_standard (P := P')
    (Z := fun z => WithLp.toLp 2 z) (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable hZind
    hZlaw) B 0
  have h0 : WithLp.toLp 2 (B *ᵥ (0 : EuclideanSpace ℝ (Fin r)).ofLp) +
      (0 : EuclideanSpace ℝ (Fin (r + 1))) = 0 := by
    have h3 : (0 : EuclideanSpace ℝ (Fin r)).ofLp = 0 := rfl
    rw [h3, Matrix.mulVec_zero, WithLp.toLp_zero, zero_add]
  rw [h0, Matrix.mul_one, ← hB1] at hW
  have hclt := (lind_multivariate hV hVind hVlaw hV2 (m := 0) (fun i => hVm i) hVS
    (P' := P')).2 _ hW
  -- the square of the norm
  let h : EuclideanSpace ℝ (Fin (r + 1)) → ℝ := fun y => ∑ i, y i ^ 2
  have hc : Continuous h := by fun_prop
  have hmap := (wconv_mapping hc.measurable).2 _ _ (fun _ => P)
    (fun n ω => (√n)⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • 0)) P' _
    (fun _ => inferInstance) inferInstance
    (lind_scaled_sum_measurable hV 0)
    hW.measurable hclt (by simp [hc.continuousAt])
  have hlim : P'.map (fun z => h (WithLp.toLp 2 (B *ᵥ z) + 0)) = P1.clChiSqLaw r := by
    rw [← lind_chi_squared hr (fun j => measurable_pi_apply j) hZind hZlaw]
    congr 1
    funext z
    have h1 : (B *ᵥ z) ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ z := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hB2,
        Matrix.one_mulVec]
    rw [add_zero]
    simpa only [dotProduct, ← pow_two] using h1
  have hstat : ∀ n : ℕ, (fun ω => h ((√n)⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • 0))) =
      fun ω => P1.simChiSquared (n : ℝ) p fun i => P1.simCount (fun j : Fin n => J j) i ω :=
    fun n => by
      funext ω
      rw [smul_zero, sub_zero, P1.simChiSquared]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∑ k ∈ Finset.range n, V k ω) i =
          (P1.simCount (fun j : Fin n => J j) i ω - n * p i) / √(p i) := by
        have h2 : (∑ k ∈ Finset.range n, V k ω) i = ∑ k ∈ Finset.range n, V k ω i := by
          change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] ℝ)
            (∑ k ∈ Finset.range n, V k ω) = _
          rw [map_sum]
          rfl
        have h3 : P1.simCount (fun j : Fin n => J j) i ω =
            ∑ k ∈ Finset.range n, if J k ω = i then (1 : ℝ) else 0 := by
          rw [P1.simCount, Finset.card_filter, Nat.cast_sum,
            Finset.sum_range fun k => if J k ω = i then (1 : ℝ) else 0]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [h2, h3]
        change ∑ k ∈ Finset.range n, ((if J k ω = i then 1 else 0) - p i) / √(p i) = _
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      rw [PiLp.smul_apply, h1, smul_eq_mul, mul_pow, div_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (hp0 i).le]
      ring
  refine ⟨?_, ?_⟩
  · rw [← hlim]
    infer_instance
  · have h1 : wconvWeak _ _ := hmap
    rw [hlim] at h1
    simpa only [hstat] using h1

end Math3.P3
