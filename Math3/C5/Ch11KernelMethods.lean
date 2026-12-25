/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Math3.Core

/-!
# C5 Chapter 11: Kernel Methods

The statements of Chapter 11 of C5 Data Analysis.

A kernel on a set `X` is a function `k : X → X → ℝ`. Sample points are maps `x : Fin n → X`
and coefficient vectors are maps `Fin n → ℝ`. A reproducing kernel Hilbert space is Mathlib's
class `RKHS ℝ H X ℝ` on a complete real inner product space `H`: the elements of `H` are
functions `X → ℝ` through a continuous injective linear map. Its kernel function `k(·, x)` is
`krnKf H x`, and its kernel is `krnKerBook H`. The support vector machine, the ridge problem and
the representer theorem are stated for such a space. Kernel PCA uses a feature map `φ : X → E`
into a real inner product space, and its eigen-decomposition is taken as data.

These statements are not stated here: thm:krn-mercer, prop:krn-bochner. Parts left out of
partial ties: the naming of the sign classifier in def:krn-soft-svm; the existence of a primal
minimizer and of a dual maximizer, and the equality of the optimal values, in thm:krn-svm-dual;
the case of optimal pairs that are not known to have equal primal and dual values in
prop:krn-support-vectors; the probability distributions of the frequencies and phases in
def:krn-random-features; the average over the frequencies and the tail bound in
thm:krn-random-features.
-/

namespace Math3.C5

open Finset Matrix Filter Topology
open scoped InnerProductSpace

universe u

/-! ### Positive semidefinite kernels -/

section Kernels

variable {X : Type*}

/-- **Definition (positive semidefinite kernel).** A function `k : X × X → ℝ` is a positive
semidefinite kernel if it is symmetric, `k(x, y) = k(y, x)`, and for every `n`, all points
`x₁, ..., xₙ ∈ X` and all reals `c₁, ..., cₙ` we have `∑ᵢ ∑ⱼ cᵢ cⱼ k(xᵢ, xⱼ) ≥ 0`. -/
@[book "def:krn-kernel"]
def KrnIsKernelBook (k : X → X → ℝ) : Prop :=
  (∀ x y, k x y = k y x) ∧
    ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)

/-- The quadratic form of a square matrix, written as a double sum. -/
theorem krn_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    star c ⬝ᵥ (A *ᵥ c) = ∑ i, ∑ j, c i * c j * A i j := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **Definition (positive semidefinite kernel), matrix form.** The kernel condition says
exactly that `k` is symmetric and that every Gram matrix `(k(xᵢ, xⱼ))ᵢⱼ` is positive
semidefinite. -/
theorem krnIsKernel_iff_book (k : X → X → ℝ) :
    KrnIsKernelBook k ↔ (∀ x y, k x y = k y x) ∧
      ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j => k (x i) (x j)).PosSemidef := by
  refine ⟨fun h => ⟨h.1, fun n x => ?_⟩, fun h => ⟨h.1, fun n x c => ?_⟩⟩
  · refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext fun i j => ?_, fun c => ?_⟩
    · simp only [Matrix.of_apply, star_trivial]
      exact h.1 _ _
    · rw [krn_quad]
      simpa only [Matrix.of_apply] using h.2 n x c
  · have h2 := (posSemidef_iff_dotProduct_mulVec.mp (h.2 n x)).2 c
    rw [krn_quad] at h2
    simpa only [Matrix.of_apply] using h2

/-- The kernel inequality for points indexed by any finite type. -/
theorem krn_quad_fintype {k : X → X → ℝ} (hk : KrnIsKernelBook k) {ι : Type*} [Fintype ι]
    (x : ι → X) (c : ι → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j) := by
  let e := Fintype.equivFin ι
  have h := hk.2 _ (fun i => x (e.symm i)) fun i => c (e.symm i)
  have r : ∀ F : ι → ℝ, ∑ i, F (e.symm i) = ∑ i, F i := fun F =>
    Fintype.sum_equiv e.symm _ _ fun _ => rfl
  calc (0 : ℝ) ≤ _ := h
    _ = ∑ i, ∑ j, c (e.symm i) * c j * k (x (e.symm i)) (x j) :=
        sum_congr rfl fun i _ => r fun j => c (e.symm i) * c j * k (x (e.symm i)) (x j)
    _ = _ := r fun i => ∑ j, c i * c j * k (x i) (x j)

/-- The kernel inequality for the points of a finite set. -/
theorem krn_quad_finset {k : X → X → ℝ} (hk : KrnIsKernelBook k) (s : Finset X) (c : X → ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * k a b := by
  have h := krn_quad_fintype hk (fun a : s => (a : X)) fun a => c a
  calc (0 : ℝ) ≤ _ := h
    _ = ∑ a : s, ∑ b ∈ s, c a * c b * k a b :=
        sum_congr rfl fun a _ => sum_coe_sort s fun b => c a * c b * k a b
    _ = _ := sum_coe_sort s fun a => ∑ b ∈ s, c a * c b * k a b

/-- **Theorem (Schur product theorem).** If `A` and `B` are positive semidefinite, then so is
their entrywise product `A ∘ B`. -/
@[book "thm:krn-schur"]
theorem krn_schur_book {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (A ⊙ B).PosSemidef :=
  hA.hadamard hB

theorem krn_congr {k k' : X → X → ℝ} (h : KrnIsKernelBook k) (e : ∀ x y, k x y = k' x y) :
    KrnIsKernelBook k' := by
  have : k = k' := funext fun x => funext fun y => e x y
  exact this ▸ h

theorem krn_one : KrnIsKernelBook fun (_ _ : X) => (1 : ℝ) := by
  refine ⟨fun _ _ => rfl, fun n x c => ?_⟩
  have e : ∑ i, ∑ j, c i * c j * (1 : ℝ) = (∑ i, c i) ^ 2 := by
    rw [sq, sum_mul_sum]
    simp only [mul_one]
  exact le_of_le_of_eq (sq_nonneg _) e.symm

theorem krn_smul {k : X → X → ℝ} (h : KrnIsKernelBook k) {a : ℝ} (ha : 0 ≤ a) :
    KrnIsKernelBook fun x y => a * k x y := by
  refine ⟨fun x y => by simp only [h.1 x y], fun n x c => ?_⟩
  have e : ∑ i, ∑ j, c i * c j * (a * k (x i) (x j)) =
      a * ∑ i, ∑ j, c i * c j * k (x i) (x j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  exact le_of_le_of_eq (mul_nonneg ha (h.2 n x c)) e.symm

theorem krn_add {k₁ k₂ : X → X → ℝ} (h₁ : KrnIsKernelBook k₁) (h₂ : KrnIsKernelBook k₂) :
    KrnIsKernelBook fun x y => k₁ x y + k₂ x y := by
  refine ⟨fun x y => by simp only [h₁.1 x y, h₂.1 x y], fun n x c => ?_⟩
  have e : ∑ i, ∑ j, c i * c j * (k₁ (x i) (x j) + k₂ (x i) (x j)) =
      ∑ i, ∑ j, c i * c j * k₁ (x i) (x j) + ∑ i, ∑ j, c i * c j * k₂ (x i) (x j) := by
    simp only [mul_add, sum_add_distrib]
  exact le_of_le_of_eq (add_nonneg (h₁.2 n x c) (h₂.2 n x c)) e.symm

/-- **Proposition (closure properties), part 1.** If `φ` maps `X` into a real inner product
space, then `k(x, y) = ⟨φ(x), φ(y)⟩` is a positive semidefinite kernel. -/
@[book "prop:krn-closure"]
theorem krn_closure_feature_book {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : X → E) : KrnIsKernelBook fun x y => ⟪φ x, φ y⟫_ℝ :=
  (krnIsKernel_iff_book _).mpr
    ⟨fun _ _ => real_inner_comm _ _, fun _ x => posSemidef_gram ℝ (φ ∘ x)⟩

/-- **Proposition (closure properties), part 2.** If `k₁` and `k₂` are positive semidefinite
kernels and `a, b ≥ 0`, then `a k₁ + b k₂` is a positive semidefinite kernel. -/
@[book "prop:krn-closure"]
theorem krn_closure_add_book {k₁ k₂ : X → X → ℝ} (h₁ : KrnIsKernelBook k₁)
    (h₂ : KrnIsKernelBook k₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    KrnIsKernelBook fun x y => a * k₁ x y + b * k₂ x y :=
  krn_add (krn_smul h₁ ha) (krn_smul h₂ hb)

/-- **Proposition (closure properties), part 3.** If `k₁` and `k₂` are positive semidefinite
kernels, then so is their product `k₁ k₂`. -/
@[book "prop:krn-closure"]
theorem krn_closure_mul_book {k₁ k₂ : X → X → ℝ} (h₁ : KrnIsKernelBook k₁)
    (h₂ : KrnIsKernelBook k₂) : KrnIsKernelBook fun x y => k₁ x y * k₂ x y := by
  rw [krnIsKernel_iff_book] at h₁ h₂ ⊢
  refine ⟨fun x y => by simp only [h₁.1 x y, h₂.1 x y], fun n x => ?_⟩
  exact (h₁.2 n x).hadamard (h₂.2 n x)

/-- **Proposition (closure properties), part 4.** A pointwise limit of positive semidefinite
kernels is a positive semidefinite kernel. -/
@[book "prop:krn-closure"]
theorem krn_closure_limit_book {ks : ℕ → X → X → ℝ} {k : X → X → ℝ}
    (h : ∀ m, KrnIsKernelBook (ks m))
    (hlim : ∀ x y, Tendsto (fun m => ks m x y) atTop (𝓝 (k x y))) : KrnIsKernelBook k := by
  refine ⟨fun x y => tendsto_nhds_unique (hlim x y) ((hlim y x).congr fun m => (h m).1 y x),
    fun n x c => ?_⟩
  have ht : Tendsto (fun m => ∑ i, ∑ j, c i * c j * ks m (x i) (x j)) atTop
      (𝓝 (∑ i, ∑ j, c i * c j * k (x i) (x j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hlim _ _).const_mul _
  exact ge_of_tendsto ht (Eventually.of_forall fun m => (h m).2 n x c)

theorem krn_pow {k : X → X → ℝ} (h : KrnIsKernelBook k) (m : ℕ) :
    KrnIsKernelBook fun x y => k x y ^ m := by
  induction m with
  | zero => exact krn_congr krn_one fun x y => (pow_zero _).symm
  | succ m ih => exact krn_congr (krn_closure_mul_book ih h) fun x y => (pow_succ _ _).symm

/-- **Proposition (closure properties), part 5, polynomials.** If `k` is a positive
semidefinite kernel and `a₀, a₁, ... ≥ 0`, then `∑_{m < N} aₘ k^m` is a positive semidefinite
kernel. -/
@[book "prop:krn-closure"]
theorem krn_closure_poly_book {k : X → X → ℝ} (h : KrnIsKernelBook k) (a : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (N : ℕ) : KrnIsKernelBook fun x y => ∑ m ∈ range N, a m * k x y ^ m := by
  induction N with
  | zero => exact krn_congr (krn_smul krn_one le_rfl) fun x y => by simp
  | succ N ih =>
    exact krn_congr (krn_add ih (krn_smul (krn_pow h N) (ha N)))
      fun x y => (sum_range_succ _ _).symm

/-- **Proposition (closure properties), part 5, exponential.** If `k` is a positive
semidefinite kernel, then so is `exp(k)`. -/
@[book "prop:krn-closure"]
theorem krn_closure_exp_book {k : X → X → ℝ} (h : KrnIsKernelBook k) :
    KrnIsKernelBook fun x y => Real.exp (k x y) := by
  refine krn_closure_limit_book
    (ks := fun N x y => ∑ m ∈ range N, (1 / (m.factorial : ℝ)) * k x y ^ m)
    (fun N => krn_closure_poly_book h _ (fun m => by positivity) N) fun x y => ?_
  have := (NormedSpace.expSeries_div_hasSum_exp (k x y)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at this
  refine this.congr fun N => sum_congr rfl fun m _ => ?_
  ring

/-- **Proposition (closure properties), part 6.** If `k` is a positive semidefinite kernel and
`f : X → ℝ`, then `f(x) k(x, y) f(y)` is a positive semidefinite kernel. -/
@[book "prop:krn-closure"]
theorem krn_closure_conj_book {k : X → X → ℝ} (h : KrnIsKernelBook k) (f : X → ℝ) :
    KrnIsKernelBook fun x y => f x * k x y * f y := by
  refine ⟨fun x y => by simp only [h.1 x y]; ring, fun n x c => ?_⟩
  refine le_of_le_of_eq (h.2 n x fun i => c i * f (x i)) ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by beta_reduce; ring

/-- The Gaussian kernel `exp(-‖x - y‖² / (2σ²))`. -/
noncomputable def krnGaussBook {E : Type*} [NormedAddCommGroup E] (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- **Proposition (the Gaussian kernel).** For `σ > 0` the Gaussian kernel
`k(x, y) = exp(-‖x - y‖² / (2σ²))` is a positive semidefinite kernel on `ℝ^p`.

In Lean: it is stated on any real inner product space and for every real `σ`. -/
@[book "prop:krn-gaussian"]
theorem krn_gaussian_book {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : ℝ) :
    KrnIsKernelBook (krnGaussBook (E := E) σ) := by
  have h := krn_closure_conj_book (krn_closure_exp_book
    (krn_smul (a := 1 / σ ^ 2) (krn_closure_feature_book fun x : E => x) (by positivity)))
    fun x : E => Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
  refine krn_congr h fun x y => ?_
  simp only [krnGaussBook, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real]
  ring

end Kernels

/-! ### Reproducing kernel Hilbert spaces -/

section RKHSSec

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H X ℝ]

variable (H) in
/-- **Definition (reproducing kernel Hilbert space).** A Hilbert space `H` of functions on `X`
has reproducing kernel `k` if `k(·, x) ∈ H` for every `x` and `f(x) = ⟨f, k(·, x)⟩` for all
`f ∈ H` and `x ∈ X`.

In Lean: `H` is a Mathlib `RKHS`, a real Hilbert space with a continuous injective linear map
into `X → ℝ`; the property says that the function `k(·, x)` is the image of some element of
`H` which reproduces values. -/
@[book "def:krn-rkhs"]
def KrnIsReproducingBook (k : X → X → ℝ) : Prop :=
  ∃ kx : X → H, (∀ x y, kx x y = k y x) ∧ ∀ (f : H) (x : X), f x = ⟪f, kx x⟫_ℝ

variable [CompleteSpace H]

variable (H) in
/-- The kernel function `k(·, x)` as an element of `H`. -/
noncomputable def krnKf (x : X) : H := RKHS.kerFun H x 1

variable (H) in
/-- **Definition (reproducing kernel Hilbert space), the kernel.** The reproducing kernel
`k(x, y)` of the space `H`. -/
@[book "def:krn-rkhs"]
noncomputable def krnKerBook (x y : X) : ℝ := RKHS.kernel H x y 1

theorem krn_apply (f : H) (x : X) : f x = ⟪f, krnKf H x⟫_ℝ := by
  simp [krnKf]

variable (H) in
theorem krn_kf_apply (x y : X) : krnKf H x y = krnKerBook H y x := by
  simp [krnKf, krnKerBook]

variable (H) in
theorem krn_inner_kf (a b : X) : ⟪krnKf H a, krnKf H b⟫_ℝ = krnKerBook H b a := by
  rw [← krn_apply, krn_kf_apply]

variable (H) in
theorem krn_ker_symm (x y : X) : krnKerBook H x y = krnKerBook H y x := by
  rw [← krn_inner_kf, ← krn_inner_kf, real_inner_comm]

variable (H) in
theorem krn_norm_kf (x : X) : ‖krnKf H x‖ = √(krnKerBook H x x) := by
  rw [norm_eq_sqrt_real_inner, krn_inner_kf]

variable (H) in
/-- **Definition (reproducing kernel Hilbert space), existence.** The kernel of `H` reproduces
the values of the functions in `H`. -/
theorem krn_rkhs_reproducing_book : KrnIsReproducingBook H (krnKerBook H) :=
  ⟨krnKf H, fun x y => krn_kf_apply H x y, fun f x => krn_apply f x⟩

/-- **Definition (reproducing kernel Hilbert space), uniqueness.** A reproducing kernel of `H`
is unique: it is the kernel of `H`. -/
theorem krn_rkhs_unique_book {k : X → X → ℝ} (hk : KrnIsReproducingBook H k) :
    k = krnKerBook H := by
  obtain ⟨kx, hkx, hrep⟩ := hk
  have e : ∀ x, kx x = krnKf H x := fun x =>
    ext_inner_left ℝ fun f => by rw [← hrep, ← krn_apply]
  funext y x
  rw [← hkx, e, krn_kf_apply]

/-- **Proposition (evaluation is continuous), part 1.** For `f ∈ H` and `x ∈ X`,
`|f(x)| ≤ ‖f‖ √k(x, x)`. -/
@[book "prop:krn-evaluation"]
theorem krn_evaluation_bound_book (f : H) (x : X) : |f x| ≤ ‖f‖ * √(krnKerBook H x x) := by
  rw [krn_apply f x, ← krn_norm_kf]
  exact abs_real_inner_le_norm _ _

/-- **Proposition (evaluation is continuous), part 2.** For `f ∈ H` and `x, y ∈ X`,
`|f(x) - f(y)| ≤ ‖f‖ √(k(x, x) + k(y, y) - 2 k(x, y))`. -/
@[book "prop:krn-evaluation"]
theorem krn_evaluation_diff_book (f : H) (x y : X) :
    |f x - f y| ≤
      ‖f‖ * √(krnKerBook H x x + krnKerBook H y y - 2 * krnKerBook H x y) := by
  have e : ‖krnKf H x - krnKf H y‖ =
      √(krnKerBook H x x + krnKerBook H y y - 2 * krnKerBook H x y) := by
    rw [norm_eq_sqrt_real_inner, inner_sub_left, inner_sub_right, inner_sub_right,
      krn_inner_kf, krn_inner_kf, krn_inner_kf, krn_inner_kf, krn_ker_symm H y x]
    congr 1
    ring
  rw [krn_apply f x, krn_apply f y, ← inner_sub_right, ← e]
  exact abs_real_inner_le_norm _ _

omit [CompleteSpace H] in
/-- **Proposition (evaluation is continuous), part 3, pointwise.** If `fₙ → f` in norm, then
`fₙ(x) → f(x)` for every `x`. -/
@[book "prop:krn-evaluation"]
theorem krn_evaluation_pointwise_book {fs : ℕ → H} {f : H} (h : Tendsto fs atTop (𝓝 f))
    (x : X) : Tendsto (fun n => fs n x) atTop (𝓝 (f x)) :=
  ((RKHS.continuous_eval_const x).tendsto f).comp h

/-- **Proposition (evaluation is continuous), part 3, uniform.** If `fₙ → f` in norm, then
`fₙ → f` uniformly on every set where `k(x, x)` is bounded. -/
@[book "prop:krn-evaluation"]
theorem krn_evaluation_uniform_book {fs : ℕ → H} {f : H} (h : Tendsto fs atTop (𝓝 f))
    (B : ℝ) :
    TendstoUniformlyOn (fun n x => fs n x) (fun x => f x) atTop
      {x | krnKerBook H x x ≤ B} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hd : 0 < ε / (√B + 1) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp h _ hd] with n hn x hx
  rw [dist_eq_norm, norm_sub_rev] at hn
  have h1 := krn_evaluation_bound_book (f - fs n) x
  rw [RKHS.coe_sub, Pi.sub_apply] at h1
  rw [Real.dist_eq]
  have h2 : √(krnKerBook H x x) ≤ √B := Real.sqrt_le_sqrt hx
  calc |f x - fs n x| ≤ ‖f - fs n‖ * √(krnKerBook H x x) := h1
    _ ≤ ‖f - fs n‖ * √B := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ε / (√B + 1) * √B := mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)
    _ < ε / (√B + 1) * (√B + 1) := mul_lt_mul_of_pos_left (by linarith) hd
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- **Theorem (Moore-Aronszajn), uniqueness.** Two reproducing kernel Hilbert spaces with the
same kernel are the same space: there is a linear isometry between them which keeps every
function. -/
@[book "thm:krn-moore-aronszajn"]
theorem krn_moore_aronszajn_unique_book {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [CompleteSpace H'] [RKHS ℝ H' X ℝ]
    (h : krnKerBook H = krnKerBook H') : ∃ e : H ≃ₗᵢ[ℝ] H', ∀ f : H, ⇑(e f) = ⇑f := by
  have hk : RKHS.kernel H = RKHS.kernel H' :=
    Matrix.ext fun x y => ContinuousLinearMap.ext_ring (congrFun (congrFun h x) y)
  exact ⟨RKHS.equiv hk, RKHS.coe_equiv hk⟩

variable (H) in
/-- **Theorem (Moore-Aronszajn), density.** The span of the kernel functions `k(·, x)` is dense
in `H`. -/
@[book "thm:krn-moore-aronszajn"]
theorem krn_moore_aronszajn_dense_book :
    (Submodule.span ℝ (Set.range (krnKf H))).topologicalClosure = ⊤ := by
  refine top_unique ?_
  rw [← RKHS.kerFun_dense H]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, v, rfl⟩
  have e : RKHS.kerFun H x v = v • krnKf H x := by
    rw [krnKf, ← map_smul, smul_eq_mul, mul_one]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-! ### The representer theorem and kernel ridge regression -/

variable (H) in
/-- The span `S` of the kernel functions `k(·, x₁), ..., k(·, xₙ)`. -/
noncomputable def krnSpanBook {n : ℕ} (x : Fin n → X) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun i => krnKf H (x i))

/-- The regularised risk `J(f, β) = L(f(x₁) + β, ..., f(xₙ) + β) + Ω(‖f‖)`. -/
def krnRiskBook {n : ℕ} (x : Fin n → X) (L : (Fin n → ℝ) → ℝ) (Ω : ℝ → ℝ) (f : H) (β : ℝ) :
    ℝ :=
  L (fun i => f (x i) + β) + Ω ‖f‖

theorem krn_rep_proj {n : ℕ} (x : Fin n → X) (f : H) :
    ∃ g ∈ krnSpanBook H x, (∀ i, g (x i) = f (x i)) ∧ ‖g‖ ≤ ‖f‖ ∧
      (f ∉ krnSpanBook H x → ‖g‖ < ‖f‖) := by
  have : FiniteDimensional ℝ (krnSpanBook H x) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace (krnSpanBook H x) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨g, hg, ho⟩ : ∃ g ∈ krnSpanBook H x, f - g ∈ (krnSpanBook H x)ᗮ :=
    ⟨_, Submodule.starProjection_apply_mem _ f, Submodule.sub_starProjection_mem_orthogonal f⟩
  have hv : ∀ i, g (x i) = f (x i) := fun i => by
    have hm : krnKf H (x i) ∈ krnSpanBook H x := Submodule.subset_span ⟨i, rfl⟩
    have h0 : ⟪krnKf H (x i), f - g⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hm ho
    rw [real_inner_comm, ← krn_apply, RKHS.coe_sub, Pi.sub_apply] at h0
    linarith
  have hpy : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖f - g‖ ^ 2 := by
    have h0 : ⟪g, f - g⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hg ho
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [show g + (f - g) = f by abel] at this
    rw [sq, sq, sq]
    exact this
  refine ⟨g, hg, hv, ?_, fun hf => ?_⟩
  · nlinarith [norm_nonneg f, norm_nonneg g, sq_nonneg ‖f - g‖]
  · have hne : f - g ≠ 0 := fun h => hf (by rwa [sub_eq_zero.mp h])
    have hpos := norm_pos_iff.mpr hne
    nlinarith [norm_nonneg f, norm_nonneg g]

/-- **Theorem (representer theorem), part 1.** Let `J(f) = L(f(x₁), ..., f(xₙ)) + Ω(‖f‖)` with
`Ω` nondecreasing on `[0, ∞)`, and let `S` be the span of `k(·, x₁), ..., k(·, xₙ)`. For every
`f ∈ H` there is `f_S ∈ S` with the same values at the sample points and `J(f_S) ≤ J(f)`. The
same holds with an offset `β` added to the values. -/
@[book "thm:krn-representer"]
theorem krn_representer_proj_book {n : ℕ} (x : Fin n → X) (L : (Fin n → ℝ) → ℝ) {Ω : ℝ → ℝ}
    (hΩ : MonotoneOn Ω (Set.Ici 0)) (f : H) (β : ℝ) :
    ∃ g ∈ krnSpanBook H x, (∀ i, g (x i) = f (x i)) ∧
      krnRiskBook x L Ω g β ≤ krnRiskBook x L Ω f β := by
  obtain ⟨g, hg, hv, hn, -⟩ := krn_rep_proj x f
  refine ⟨g, hg, hv, ?_⟩
  have : Ω ‖g‖ ≤ Ω ‖f‖ := hΩ (norm_nonneg g) (norm_nonneg f) hn
  simp only [krnRiskBook, hv]
  linarith

/-- **Theorem (representer theorem), part 1, minimizers.** If `J` has a minimizer, then it has
a minimizer in `S`. -/
@[book "thm:krn-representer"]
theorem krn_representer_exists_book {n : ℕ} (x : Fin n → X) (L : (Fin n → ℝ) → ℝ)
    {Ω : ℝ → ℝ} (hΩ : MonotoneOn Ω (Set.Ici 0))
    (h : ∃ (f : H) (β : ℝ), ∀ (g : H) (γ : ℝ), krnRiskBook x L Ω f β ≤ krnRiskBook x L Ω g γ) :
    ∃ f ∈ krnSpanBook H x, ∃ β : ℝ,
      ∀ (g : H) (γ : ℝ), krnRiskBook x L Ω f β ≤ krnRiskBook x L Ω g γ := by
  obtain ⟨f, β, hf⟩ := h
  obtain ⟨g, hg, -, hle⟩ := krn_representer_proj_book x L hΩ f β
  exact ⟨g, hg, β, fun h γ => hle.trans (hf h γ)⟩

/-- **Theorem (representer theorem), part 2.** If `Ω` is strictly increasing on `[0, ∞)`, then
every minimizer of `J` lies in `S`. -/
@[book "thm:krn-representer"]
theorem krn_representer_strict_book {n : ℕ} (x : Fin n → X) (L : (Fin n → ℝ) → ℝ)
    {Ω : ℝ → ℝ} (hΩ : StrictMonoOn Ω (Set.Ici 0)) {f : H} {β : ℝ}
    (hf : ∀ (g : H) (γ : ℝ), krnRiskBook x L Ω f β ≤ krnRiskBook x L Ω g γ) :
    f ∈ krnSpanBook H x := by
  by_contra hS
  obtain ⟨g, -, hv, -, hlt⟩ := krn_rep_proj x f
  have h1 : Ω ‖g‖ < Ω ‖f‖ := hΩ (norm_nonneg g) (norm_nonneg f) (hlt hS)
  have h2 := hf g β
  simp only [krnRiskBook, hv] at h2
  linarith

/-- **Theorem (representer theorem), the problem without offset.** Let
`J(f) = L(f(x₁), ..., f(xₙ)) + Ω(‖f‖)` with `Ω` nondecreasing on `[0, ∞)`. If `J` has a minimizer,
then it has one in `S`. If `Ω` is strictly increasing on `[0, ∞)`, then every minimizer of `J`
lies in `S`.

In Lean: `J(f)` is `krnRiskBook x L Ω f 0`, the risk with the offset `0`. -/
@[book "thm:krn-representer"]
theorem krn_representer_no_offset_book {n : ℕ} (x : Fin n → X) (L : (Fin n → ℝ) → ℝ)
    {Ω : ℝ → ℝ} :
    (MonotoneOn Ω (Set.Ici 0) →
      (∃ f : H, ∀ g : H, krnRiskBook x L Ω f 0 ≤ krnRiskBook x L Ω g 0) →
      ∃ f ∈ krnSpanBook H x, ∀ g : H, krnRiskBook x L Ω f 0 ≤ krnRiskBook x L Ω g 0) ∧
    (StrictMonoOn Ω (Set.Ici 0) → ∀ f : H,
      (∀ g : H, krnRiskBook x L Ω f 0 ≤ krnRiskBook x L Ω g 0) → f ∈ krnSpanBook H x) := by
  refine ⟨fun hΩ ⟨f, hf⟩ => ?_, fun hΩ f hf => ?_⟩
  · obtain ⟨g, hg, -, hle⟩ := krn_representer_proj_book x L hΩ f 0
    exact ⟨g, hg, fun h => hle.trans (hf h)⟩
  · by_contra hS
    obtain ⟨g, -, hv, -, hlt⟩ := krn_rep_proj x f
    have h1 : Ω ‖g‖ < Ω ‖f‖ := hΩ (norm_nonneg g) (norm_nonneg f) (hlt hS)
    have h2 := hf g
    simp only [krnRiskBook, hv] at h2
    linarith

/-- **Theorem (representer theorem), the form of `S`.** The elements of `S` are the functions
`∑ᵢ αᵢ k(·, xᵢ)`. -/
@[book "thm:krn-representer"]
theorem krn_representer_span_book {n : ℕ} (x : Fin n → X) (g : H) :
    g ∈ krnSpanBook H x ↔ ∃ α : Fin n → ℝ, g = ∑ i, α i • krnKf H (x i) := by
  rw [krnSpanBook, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨α, h⟩ => ⟨α, h.symm⟩, fun ⟨α, h⟩ => ⟨α, h.symm⟩⟩

variable (H) in
/-- The Gram matrix `K = (k(xᵢ, xⱼ))ᵢⱼ` of the kernel at the sample points. -/
noncomputable def krnGramBook {n : ℕ} (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => krnKerBook H (x i) (x j)

/-- The kernel ridge objective `J(f) = ∑ᵢ (yᵢ - f(xᵢ))² + λ‖f‖²`. -/
def krnRidgeBook {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (f : H) : ℝ :=
  ∑ i, (y i - f (x i)) ^ 2 + lam * ‖f‖ ^ 2

variable (H) in
/-- The kernel ridge fit `∑ᵢ αᵢ k(·, xᵢ)` with `α = (K + λI)⁻¹ y`. -/
noncomputable def krnRidgeFitBook {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) : H :=
  ∑ i, ((krnGramBook H x + lam • 1)⁻¹ *ᵥ y) i • krnKf H (x i)

theorem krn_sum_apply {ι : Type*} (s : Finset ι) (a : ι → ℝ) (p : ι → X) (z : X) :
    (∑ i ∈ s, a i • krnKf H (p i)) z = ∑ i ∈ s, a i * krnKerBook H z (p i) := by
  rw [krn_apply, sum_inner]
  simp only [real_inner_smul_left, krn_inner_kf]

variable (H) in
theorem krn_gram_posSemidef {n : ℕ} (x : Fin n → X) : (krnGramBook H x).PosSemidef := by
  have e : krnGramBook H x = Matrix.gram ℝ fun i => krnKf H (x i) := by
    ext i j
    rw [gram_apply, krn_inner_kf]
    exact krn_ker_symm H _ _
  rw [e]
  exact posSemidef_gram ℝ _

theorem krn_ridge_expand {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (α : Fin n → ℝ)
    {w : H} (hw : w = ∑ i, α i • krnKf H (x i)) (hα : ∀ j, y j - w (x j) = lam * α j)
    (f : H) :
    krnRidgeBook x y lam f =
      krnRidgeBook x y lam w + ∑ j, (f - w) (x j) ^ 2 + lam * ‖f - w‖ ^ 2 := by
  obtain ⟨g, rfl⟩ : ∃ g, f = w + g := ⟨f - w, by abel⟩
  have hc : ⟪w, g⟫_ℝ = ∑ i, α i * g (x i) := by
    rw [hw, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm, ← krn_apply]
  have e : ∀ j, (y j - (w + g) (x j)) ^ 2 =
      (y j - w (x j)) ^ 2 - 2 * lam * (α j * g (x j)) + g (x j) ^ 2 := fun j => by
    rw [RKHS.coe_add, Pi.add_apply]
    linear_combination (-2 * g (x j)) * hα j
  simp only [krnRidgeBook, e, add_sub_cancel_left, norm_add_sq_real, hc, sum_add_distrib,
    sum_sub_distrib, ← mul_sum]
  ring

/-- **Proposition (kernel ridge regression).** Let `λ > 0` and
`J(f) = ∑ᵢ (yᵢ - f(xᵢ))² + λ‖f‖²`. Then `J` has a unique minimizer over `H`, namely
`f̂ = ∑ᵢ αᵢ k(·, xᵢ)` with `α = (K + λI)⁻¹ y`, and the fitted values are
`(f̂(x₁), ..., f̂(xₙ)) = K (K + λI)⁻¹ y`. -/
@[book "prop:krn-ridge"]
theorem krn_ridge_book {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ f : H, krnRidgeBook x y lam (krnRidgeFitBook H x y lam) ≤ krnRidgeBook x y lam f) ∧
    (∀ f : H, krnRidgeBook x y lam f ≤ krnRidgeBook x y lam (krnRidgeFitBook H x y lam) →
      f = krnRidgeFitBook H x y lam) ∧
    (fun j => krnRidgeFitBook H x y lam (x j)) =
      (krnGramBook H x * (krnGramBook H x + lam • 1)⁻¹) *ᵥ y := by
  obtain ⟨α, hαd⟩ : ∃ α, α = (krnGramBook H x + lam • 1)⁻¹ *ᵥ y := ⟨_, rfl⟩
  have hw : krnRidgeFitBook H x y lam = ∑ i, α i • krnKf H (x i) := by
    rw [krnRidgeFitBook, hαd]
  have hP : (krnGramBook H x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add (krn_gram_posSemidef H x) (Matrix.PosDef.one.smul hlam)
  have hinv := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hsol : krnGramBook H x *ᵥ α + lam • α = y := by
    have h1 : (krnGramBook H x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ α = y := by
      rw [hαd, mulVec_mulVec, hinv, one_mulVec]
    rwa [add_mulVec, smul_mulVec, one_mulVec] at h1
  have hfit : ∀ j, krnRidgeFitBook H x y lam (x j) = (krnGramBook H x *ᵥ α) j := fun j => by
    rw [hw, krn_sum_apply]
    simp only [mulVec, dotProduct, krnGramBook, Matrix.of_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hα : ∀ j, y j - krnRidgeFitBook H x y lam (x j) = lam * α j := fun j => by
    have := congrFun hsol j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [hfit]
    linarith
  have hexp := krn_ridge_expand x y lam α hw hα
  refine ⟨fun f => ?_, fun f hf => ?_, funext fun j => ?_⟩
  · rw [hexp f]
    have h1 : 0 ≤ ∑ j, (f - krnRidgeFitBook H x y lam) (x j) ^ 2 :=
      sum_nonneg fun j _ => sq_nonneg _
    have h2 := mul_nonneg hlam.le (sq_nonneg ‖f - krnRidgeFitBook H x y lam‖)
    linarith
  · rw [hexp f] at hf
    have h1 : 0 ≤ ∑ j, (f - krnRidgeFitBook H x y lam) (x j) ^ 2 :=
      sum_nonneg fun j _ => sq_nonneg _
    have h2 := mul_nonneg hlam.le (sq_nonneg ‖f - krnRidgeFitBook H x y lam‖)
    have h3 : lam * ‖f - krnRidgeFitBook H x y lam‖ ^ 2 = 0 := by linarith
    have h4 : ‖f - krnRidgeFitBook H x y lam‖ = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hlam.ne'
      · exact (pow_eq_zero_iff two_ne_zero).mp h
    exact sub_eq_zero.mp (norm_eq_zero.mp h4)
  · rw [hfit, ← mulVec_mulVec, ← hαd]

/-! ### Support vector machines -/

/-- **Definition (hinge loss).** The hinge loss of a margin `m` is `max(0, 1 - m)`. -/
@[book "def:krn-hinge"]
def krnHingeBook (m : ℝ) : ℝ := max 0 (1 - m)

/-- **Definition (soft-margin support vector machine).** For labels `yᵢ ∈ {-1, 1}` and `C > 0`,
the soft-margin SVM minimizes `½‖f‖² + C ∑ᵢ max(0, 1 - yᵢ(f(xᵢ) + β))` over `f ∈ H` and
`β ∈ ℝ`, and classifies a point `x` by the sign of `f(x) + β`.

In Lean: the objective is defined for any real labels and any `C`; the sign classifier is not
named. -/
@[book "def:krn-soft-svm"]
noncomputable def krnSvmObjBook {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (C : ℝ) (f : H)
    (β : ℝ) : ℝ :=
  ‖f‖ ^ 2 / 2 + C * ∑ i, krnHingeBook (y i * (f (x i) + β))

variable (H) in
/-- The dual objective `∑ᵢ λᵢ - ½ ∑ᵢ ∑ⱼ λᵢ λⱼ yᵢ yⱼ k(xᵢ, xⱼ)`. -/
noncomputable def krnSvmDualBook {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : Fin n → ℝ) :
    ℝ :=
  ∑ i, lam i - (∑ i, ∑ j, lam i * lam j * y i * y j * krnKerBook H (x i) (x j)) / 2

/-- The dual constraints `0 ≤ λᵢ ≤ C` and `∑ᵢ λᵢ yᵢ = 0`. -/
def KrnSvmFeasibleBook {n : ℕ} (y : Fin n → ℝ) (C : ℝ) (lam : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i ∧ lam i ≤ C) ∧ ∑ i, lam i * y i = 0

variable (H) in
/-- The function `∑ᵢ λᵢ yᵢ k(·, xᵢ)`. -/
noncomputable def krnSvmW {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : Fin n → ℝ) : H :=
  ∑ i, (lam i * y i) • krnKf H (x i)

/-- The slack in the duality gap at one sample point. -/
def krnSvmSlack (C l m : ℝ) : ℝ :=
  (C - l) * krnHingeBook m + l * (krnHingeBook m - (1 - m))

theorem krn_svm_terms {l C m : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ C) :
    0 ≤ (C - l) * krnHingeBook m ∧ 0 ≤ l * (krnHingeBook m - (1 - m)) :=
  ⟨mul_nonneg (sub_nonneg.mpr h1) (le_max_left _ _),
    mul_nonneg h0 (sub_nonneg.mpr (le_max_right _ _))⟩

theorem krn_slack_nonneg {l C m : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ C) : 0 ≤ krnSvmSlack C l m :=
  add_nonneg (krn_svm_terms h0 h1).1 (krn_svm_terms h0 h1).2

theorem krn_svm_gap {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (C : ℝ) (lam : Fin n → ℝ)
    (hsum : ∑ i, lam i * y i = 0) (f : H) (β : ℝ) :
    krnSvmObjBook x y C f β - krnSvmDualBook H x y lam =
      ‖f - krnSvmW H x y lam‖ ^ 2 / 2 +
        ∑ i, krnSvmSlack C (lam i) (y i * (f (x i) + β)) := by
  have hfw : ⟪f, krnSvmW H x y lam⟫_ℝ = ∑ i, lam i * y i * f (x i) := by
    rw [krnSvmW, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, ← krn_apply]
  have hww : ‖krnSvmW H x y lam‖ ^ 2 =
      ∑ i, ∑ j, lam i * lam j * y i * y j * krnKerBook H (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq, krnSvmW, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, krn_inner_kf, krn_ker_symm H (x j)]
    ring
  have e : ∀ i, krnSvmSlack C (lam i) (y i * (f (x i) + β)) =
      C * krnHingeBook (y i * (f (x i) + β)) - lam i + lam i * y i * f (x i) +
        β * (lam i * y i) := fun i => by
    rw [krnSvmSlack]
    ring
  rw [norm_sub_sq_real, hfw, hww, sum_congr rfl fun i _ => e i, sum_add_distrib, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← mul_sum, hsum, krnSvmObjBook, krnSvmDualBook]
  ring

/-- **Theorem (SVM duality), weak duality.** For every `λ` with `0 ≤ λᵢ ≤ C` and
`∑ᵢ λᵢ yᵢ = 0`, the dual value is at most the primal value at every `(f, β)`.

In Lean: weak duality, that a dual value is never above a primal value. -/
theorem krn_svm_weak_duality_book {n : ℕ} (x : Fin n → X) {y : Fin n → ℝ} {C : ℝ}
    {lam : Fin n → ℝ} (hlam : KrnSvmFeasibleBook y C lam) (f : H) (β : ℝ) :
    krnSvmDualBook H x y lam ≤ krnSvmObjBook x y C f β := by
  have hg := krn_svm_gap x y C lam hlam.2 f β
  have h1 : 0 ≤ ∑ i, krnSvmSlack C (lam i) (y i * (f (x i) + β)) :=
    sum_nonneg fun i _ => krn_slack_nonneg (hlam.1 i).1 (hlam.1 i).2
  have h2 := sq_nonneg ‖f - krnSvmW H x y lam‖
  linarith

/-- **Theorem (SVM duality), optimality.** If a feasible `λ` has dual value equal to the primal
value at `(f, β)`, then `(f, β)` minimizes the primal objective, `λ` maximizes the dual
objective, and `f(x) + β = ∑ᵢ λᵢ yᵢ k(x, xᵢ) + β` for every `x`.

In Lean: the hypothesis is a pair with equal values.

Partial: That the primal problem has a minimizer, that the dual problem has a maximizer, and that
the two optimal values are equal, are left out. -/
theorem krn_svm_dual_equal_book {n : ℕ} (x : Fin n → X) {y : Fin n → ℝ} {C : ℝ}
    {lam : Fin n → ℝ} (hlam : KrnSvmFeasibleBook y C lam) {f : H} {β : ℝ}
    (heq : krnSvmObjBook x y C f β = krnSvmDualBook H x y lam) :
    (∀ (g : H) (γ : ℝ), krnSvmObjBook x y C f β ≤ krnSvmObjBook x y C g γ) ∧
    (∀ mu, KrnSvmFeasibleBook y C mu → krnSvmDualBook H x y mu ≤ krnSvmDualBook H x y lam) ∧
    ∀ z, f z + β = ∑ i, lam i * y i * krnKerBook H z (x i) + β := by
  refine ⟨fun g γ => heq.trans_le (krn_svm_weak_duality_book x hlam g γ),
    fun mu hmu => (krn_svm_weak_duality_book x hmu f β).trans_eq heq, fun z => ?_⟩
  have hg := krn_svm_gap x y C lam hlam.2 f β
  have h1 : 0 ≤ ∑ i, krnSvmSlack C (lam i) (y i * (f (x i) + β)) :=
    sum_nonneg fun i _ => krn_slack_nonneg (hlam.1 i).1 (hlam.1 i).2
  have h2 : ‖f - krnSvmW H x y lam‖ ^ 2 = 0 := by
    have := sq_nonneg ‖f - krnSvmW H x y lam‖
    linarith
  have h3 : f = krnSvmW H x y lam :=
    sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2))
  rw [h3, krnSvmW, krn_sum_apply]

theorem krn_hinge_mid (a b : ℝ) :
    krnHingeBook ((a + b) / 2) ≤ (krnHingeBook a + krnHingeBook b) / 2 := by
  unfold krnHingeBook
  have := le_max_left 0 (1 - a)
  have := le_max_right 0 (1 - a)
  have := le_max_left 0 (1 - b)
  have := le_max_right 0 (1 - b)
  exact max_le (by linarith) (by linarith)

omit [CompleteSpace H] in
/-- **Theorem (SVM duality), uniqueness of `f`.** All minimizers `(f, β)` of the soft-margin
objective have the same `f`. -/
theorem krn_svm_unique_book {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    {f₁ f₂ : H} {b₁ b₂ : ℝ}
    (h₁ : ∀ (f : H) (β : ℝ), krnSvmObjBook x y C f₁ b₁ ≤ krnSvmObjBook x y C f β)
    (h₂ : ∀ (f : H) (β : ℝ), krnSvmObjBook x y C f₂ b₂ ≤ krnSvmObjBook x y C f β) :
    f₁ = f₂ := by
  have hm := h₁ ((1 / 2 : ℝ) • (f₁ + f₂)) ((b₁ + b₂) / 2)
  have h12 := h₂ f₁ b₁
  have h21 := h₁ f₂ b₂
  have hh : ∑ i, krnHingeBook (y i * (((1 / 2 : ℝ) • (f₁ + f₂)) (x i) + (b₁ + b₂) / 2)) ≤
      (∑ i, krnHingeBook (y i * (f₁ (x i) + b₁)) +
        ∑ i, krnHingeBook (y i * (f₂ (x i) + b₂))) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun i _ => ?_
    have e : y i * (((1 / 2 : ℝ) • (f₁ + f₂)) (x i) + (b₁ + b₂) / 2) =
        (y i * (f₁ (x i) + b₁) + y i * (f₂ (x i) + b₂)) / 2 := by
      simp only [RKHS.coe_smul, RKHS.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [e]
    exact krn_hinge_mid _ _
  have hn : ‖(1 / 2 : ℝ) • (f₁ + f₂)‖ = 1 / 2 * ‖f₁ + f₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hp := parallelogram_law_with_norm_mul ℝ f₁ f₂
  have hc := mul_le_mul_of_nonneg_left hh hC
  unfold krnSvmObjBook at hm h12 h21
  rw [hn] at hm
  have hd : ‖f₁ - f₂‖ ^ 2 ≤ 0 := by nlinarith
  have h0 : ‖f₁ - f₂‖ = 0 := by nlinarith [norm_nonneg (f₁ - f₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem krn_svm_kkt {n : ℕ} (x : Fin n → X) {y : Fin n → ℝ} {C : ℝ} {lam : Fin n → ℝ}
    (hlam : KrnSvmFeasibleBook y C lam) {f : H} {β : ℝ}
    (heq : krnSvmObjBook x y C f β = krnSvmDualBook H x y lam) (i : Fin n) :
    (C - lam i) * krnHingeBook (y i * (f (x i) + β)) = 0 ∧
      lam i * (krnHingeBook (y i * (f (x i) + β)) - (1 - y i * (f (x i) + β))) = 0 := by
  have hg := krn_svm_gap x y C lam hlam.2 f β
  have hn : ∀ j ∈ univ, 0 ≤ krnSvmSlack C (lam j) (y j * (f (x j) + β)) :=
    fun j _ => krn_slack_nonneg (hlam.1 j).1 (hlam.1 j).2
  have h1 := sum_nonneg hn
  have h0 : ∑ j, krnSvmSlack C (lam j) (y j * (f (x j) + β)) = 0 := by
    have := sq_nonneg ‖f - krnSvmW H x y lam‖
    linarith
  have hi := (sum_eq_zero_iff_of_nonneg hn).mp h0 i (mem_univ i)
  obtain ⟨t1, t2⟩ := krn_svm_terms (m := y i * (f (x i) + β)) (hlam.1 i).1 (hlam.1 i).2
  unfold krnSvmSlack at hi
  constructor <;> linarith

/-- **Proposition (support vectors).** Let `(f*, β*)` and `λ*` be optimal for the primal and
the dual problems, with margins `mᵢ = yᵢ(f*(xᵢ) + β*)` and `C > 0`. Then: `λᵢ = 0` implies
`mᵢ ≥ 1`; `0 < λᵢ < C` implies `mᵢ = 1`; `λᵢ = C` implies `mᵢ ≤ 1`; `mᵢ > 1` implies `λᵢ = 0`;
`mᵢ < 1` implies `λᵢ = C`; and for labels `yᵢ ∈ {-1, 1}` with `0 < λᵢ < C`,
`β* = yᵢ - f*(xᵢ)`.

In Lean: we assume a feasible `λ` whose dual value equals the primal value at `(f, β)`, which is
what strong duality gives for optimal pairs.

Partial: That an optimal pair has equal primal and dual values (strong duality) is a hypothesis
here, and its proof is left out. -/
@[book "prop:krn-support-vectors"]
theorem krn_support_vectors_book {n : ℕ} (x : Fin n → X) {y : Fin n → ℝ} {C : ℝ} (hC : 0 < C)
    {lam : Fin n → ℝ} (hlam : KrnSvmFeasibleBook y C lam) {f : H} {β : ℝ}
    (heq : krnSvmObjBook x y C f β = krnSvmDualBook H x y lam) (i : Fin n) :
    (lam i = 0 → 1 ≤ y i * (f (x i) + β)) ∧
    (0 < lam i → lam i < C → y i * (f (x i) + β) = 1) ∧
    (lam i = C → y i * (f (x i) + β) ≤ 1) ∧
    (1 < y i * (f (x i) + β) → lam i = 0) ∧
    (y i * (f (x i) + β) < 1 → lam i = C) ∧
    (y i = 1 ∨ y i = -1 → 0 < lam i → lam i < C → β = y i - f (x i)) := by
  obtain ⟨ha, hb⟩ := krn_svm_kkt x hlam heq i
  unfold krnHingeBook at ha hb
  have hmax1 := le_max_left 0 (1 - y i * (f (x i) + β))
  have hmax2 := le_max_right 0 (1 - y i * (f (x i) + β))
  have hC0 := hlam.1 i
  have k1 : lam i < C → max 0 (1 - y i * (f (x i) + β)) = 0 := fun h => by
    rcases mul_eq_zero.mp ha with h' | h'
    · linarith
    · exact h'
  have k2 : 0 < lam i → max 0 (1 - y i * (f (x i) + β)) = 1 - y i * (f (x i) + β) :=
    fun h => by
      rcases mul_eq_zero.mp hb with h' | h'
      · linarith
      · linarith
  have hmid : 0 < lam i → lam i < C → y i * (f (x i) + β) = 1 := fun h0 h1 => by
    have := k1 h1
    have := k2 h0
    linarith
  refine ⟨fun h => ?_, hmid, fun h => ?_, fun h => ?_, fun h => ?_, fun hy h0 h1 => ?_⟩
  · have := k1 (by linarith)
    linarith
  · have := k2 (by linarith)
    linarith
  · by_contra hne
    have := k2 (lt_of_le_of_ne hC0.1 (Ne.symm hne))
    linarith
  · by_contra hne
    have := k1 (lt_of_le_of_ne hC0.2 hne)
    linarith
  · have h := hmid h0 h1
    rcases hy with hy | hy <;> rw [hy] at h ⊢ <;> linarith

end RKHSSec

/-- **Theorem (Moore-Aronszajn), existence.** For every positive semidefinite kernel `k` on
`X` there is a reproducing kernel Hilbert space whose kernel is `k`. -/
@[book "thm:krn-moore-aronszajn"]
theorem krn_moore_aronszajn_exists_book {X : Type u} {k : X → X → ℝ}
    (hk : KrnIsKernelBook k) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X ℝ), krnKerBook H = k := by
  let K : Matrix X X (ℝ →L[ℝ] ℝ) := Matrix.of fun x y => k x y • (1 : ℝ →L[ℝ] ℝ)
  have hK : K.PosSemidef := by
    refine RKHS.posSemidef_iff_re_sum_kernel'.mpr ⟨IsHermitian.ext fun x y => ?_, fun vv => ?_⟩
    · simp only [K, Matrix.of_apply, star_smul, star_trivial, star_one, hk.1 x y]
    · refine le_of_le_of_eq (krn_quad_finset hk vv.support vv) ?_
      simp only [RCLike.re_to_real, Finsupp.sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [K, Matrix.of_apply, smul_apply,
        one_apply_eq_self, smul_eq_mul, Real.inner_apply, hk.1 a b]
      ring
  have : Fact K.PosSemidef := ⟨hK⟩
  refine ⟨RKHS.OfKernel K, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  funext x y
  simp [krnKerBook, K]

/-! ### Kernel principal component analysis -/

section KPCA

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centring matrix `J = I - 11ᵀ / n`. -/
@[book "def:krn-kpca"]
noncomputable def krnCentringBook (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (1 / (n : ℝ)) • Matrix.of fun _ _ => 1

/-- The centred kernel matrix `K_c = J K J`. -/
@[book "def:krn-kpca"]
noncomputable def krnCentredGramBook {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  krnCentringBook n * K * krnCentringBook n

/-- **Definition (kernel PCA).** Given a kernel matrix `K`, kernel PCA forms the centred matrix
`K_c = J K J` with `J = I - 11ᵀ / n`, writes `K_c = ∑ⱼ μⱼ uⱼ uⱼᵀ` with orthonormal `uⱼ`, and
gives sample `i` the score `tᵢⱼ = √μⱼ uᵢⱼ` on component `j` when `μⱼ > 0`.

In Lean: the eigenvalues `μ` and the eigenvectors (the columns of `u`) are taken as data. -/
@[book "def:krn-kpca"]
noncomputable def krnKpcaScoreBook {n : ℕ} (μ : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  √(μ j) * u i j

/-- The Gram matrix `(⟨φ(xₐ), φ(x_b)⟩)ₐ_b` of the features. -/
def krnFeatGram {n : ℕ} (φ : X → E) (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => ⟪φ (x a), φ (x b)⟫_ℝ

/-- The centred feature `φ̃ᵢ = φ(xᵢ) - (1/n) ∑ₗ φ(xₗ)`. -/
noncomputable def krnCentredFeatBook {n : ℕ} (φ : X → E) (x : Fin n → X) (i : Fin n) : E :=
  φ (x i) - (1 / (n : ℝ)) • ∑ l, φ (x l)

theorem krn_centring_transpose (n : ℕ) : (krnCentringBook n)ᵀ = krnCentringBook n := by
  rw [krnCentringBook, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  rfl

theorem krn_centred_feat_eq {n : ℕ} (φ : X → E) (x : Fin n → X) (i : Fin n) :
    krnCentredFeatBook φ x i = ∑ a, krnCentringBook n i a • φ (x a) := by
  simp only [krnCentredFeatBook, krnCentringBook, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, sub_smul, sum_sub_distrib, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ↓reduceIte, smul_sum]

theorem krn_inner_comb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → E) (i l : Fin n) :
    ⟪∑ a, A i a • v a, ∑ b, A l b • v b⟫_ℝ =
      (A * Matrix.of (fun a b => ⟪v a, v b⟫_ℝ) * Aᵀ) i l := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- **Proposition (centring in feature space), part 1.** The centred kernel matrix is the Gram
matrix of the centred features: `(K_c)ᵢₗ = ⟨φ̃ᵢ, φ̃ₗ⟩` where `φ̃ᵢ = φ(xᵢ) - (1/n) ∑ₐ φ(xₐ)`. -/
@[book "prop:krn-centring"]
theorem krn_centring_gram_book {n : ℕ} (φ : X → E) (x : Fin n → X) (i l : Fin n) :
    krnCentredGramBook (krnFeatGram φ x) i l =
      ⟪krnCentredFeatBook φ x i, krnCentredFeatBook φ x l⟫_ℝ := by
  rw [krn_centred_feat_eq, krn_centred_feat_eq, krn_inner_comb, krnCentredGramBook,
    krn_centring_transpose, krnFeatGram]

/-- **Proposition (centring in feature space), part 1, positivity.** The centred kernel matrix
is positive semidefinite. -/
@[book "prop:krn-centring"]
theorem krn_centring_posSemidef_book {n : ℕ} (φ : X → E) (x : Fin n → X) :
    (krnCentredGramBook (krnFeatGram φ x)).PosSemidef := by
  have e : krnCentredGramBook (krnFeatGram φ x) = Matrix.gram ℝ (krnCentredFeatBook φ x) := by
    ext i l
    rw [krn_centring_gram_book, gram_apply]
  rw [e]
  exact posSemidef_gram ℝ _

/-- The kernel principal axis `vⱼ = μⱼ^{-1/2} ∑ᵢ uᵢⱼ φ̃ᵢ`. -/
noncomputable def krnAxisBook {n : ℕ} (φ : X → E) (x : Fin n → X) (μ : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : E :=
  (√(μ j))⁻¹ • ∑ i, u i j • krnCentredFeatBook φ x i

/-- **Proposition (centring in feature space), part 2, scores.** If `K_c uⱼ = μⱼ uⱼ` with
`μⱼ > 0` and `vⱼ = μⱼ^{-1/2} ∑ᵢ uᵢⱼ φ̃ᵢ`, then `⟨φ̃ᵢ, vⱼ⟩ = tᵢⱼ = √μⱼ uᵢⱼ`. -/
@[book "prop:krn-centring"]
theorem krn_centring_score_book {n : ℕ} (φ : X → E) (x : Fin n → X) (μ : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ)
    (heig : ∀ i j, ∑ l, krnCentredGramBook (krnFeatGram φ x) i l * u l j = μ j * u i j)
    {j : Fin n} (hj : 0 < μ j) (i : Fin n) :
    ⟪krnCentredFeatBook φ x i, krnAxisBook φ x μ u j⟫_ℝ = krnKpcaScoreBook μ u i j := by
  rw [krnAxisBook, real_inner_smul_right, inner_sum]
  simp only [real_inner_smul_right, ← krn_centring_gram_book]
  have hs : ∑ l, u l j * krnCentredGramBook (krnFeatGram φ x) i l = μ j * u i j := by
    rw [← heig i j]
    exact sum_congr rfl fun l _ => mul_comm _ _
  rw [hs, krnKpcaScoreBook, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hj).ne', ← mul_assoc,
    Real.mul_self_sqrt hj.le]

/-- **Proposition (centring in feature space), part 2, orthonormality.** If the `uⱼ` are
orthonormal eigenvectors of `K_c` with eigenvalues `μⱼ > 0`, then the axes `vⱼ` are
orthonormal.

In Lean: only `μⱼ' > 0` is needed for the pair `j, j'`. -/
@[book "prop:krn-centring"]
theorem krn_centring_orthonormal_book {n : ℕ} (φ : X → E) (x : Fin n → X) (μ : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ)
    (heig : ∀ i j, ∑ l, krnCentredGramBook (krnFeatGram φ x) i l * u l j = μ j * u i j)
    (horth : ∀ j j', ∑ i, u i j * u i j' = if j = j' then 1 else 0)
    {j j' : Fin n} (hj' : 0 < μ j') :
    ⟪krnAxisBook φ x μ u j, krnAxisBook φ x μ u j'⟫_ℝ = if j = j' then 1 else 0 := by
  have hs : ∀ i, ⟪krnCentredFeatBook φ x i, krnAxisBook φ x μ u j'⟫_ℝ = √(μ j') * u i j' :=
    fun i => krn_centring_score_book φ x μ u heig hj' i
  rw [krnAxisBook, real_inner_smul_left, sum_inner]
  simp only [real_inner_smul_left, hs]
  have e : ∑ i, u i j * (√(μ j') * u i j') = √(μ j') * ∑ i, u i j * u i j' := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e, horth]
  split_ifs with h
  · rw [h, mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr hj').ne']
  · rw [mul_zero, mul_zero]

/-- **Proposition (centring in feature space), part 2, eigenvectors.** Under the same
hypotheses, `∑ᵢ ⟨φ̃ᵢ, vⱼ⟩ φ̃ᵢ = μⱼ vⱼ`. -/
@[book "prop:krn-centring"]
theorem krn_centring_eigen_book {n : ℕ} (φ : X → E) (x : Fin n → X) (μ : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ)
    (heig : ∀ i j, ∑ l, krnCentredGramBook (krnFeatGram φ x) i l * u l j = μ j * u i j)
    {j : Fin n} (hj : 0 < μ j) :
    ∑ i, ⟪krnCentredFeatBook φ x i, krnAxisBook φ x μ u j⟫_ℝ • krnCentredFeatBook φ x i =
      μ j • krnAxisBook φ x μ u j := by
  have hs := fun i => krn_centring_score_book φ x μ u heig hj i
  simp only [hs]
  rw [krnAxisBook, smul_smul]
  have e : μ j * (√(μ j))⁻¹ = √(μ j) := by
    rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hj).ne', Real.mul_self_sqrt hj.le]
  rw [e, smul_sum]
  exact sum_congr rfl fun i _ => by rw [krnKpcaScoreBook, smul_smul]

end KPCA

/-! ### Random Fourier features -/

section RandomFeatures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Definition (random Fourier features).** For frequencies `w₁, ..., w_D` and phases
`b₁, ..., b_D`, the random feature map is `z(x) = √(2/D) (cos(⟨wⱼ, x⟩ + bⱼ))ⱼ`, where the `wⱼ`
are drawn from the normal distribution with covariance `σ⁻² I` and the `bⱼ` uniformly from
`[0, 2π)`.

In Lean: the map is defined for fixed `w` and `b`.

Partial: The random choice of the `w_j` (normal) and of the `b_j` (uniform) is left out. -/
@[book "def:krn-random-features"]
noncomputable def krnRffBook {D : ℕ} (w : Fin D → E) (b : Fin D → ℝ) (x : E) : Fin D → ℝ :=
  fun j => √(2 / D) * Real.cos (⟪w j, x⟫_ℝ + b j)

theorem krn_phase_avg (a c : ℝ) :
    1 / (2 * Real.pi) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), 2 * Real.cos (a + t) * Real.cos (c + t) =
      Real.cos (a - c) := by
  have e : ∀ t, 2 * Real.cos (a + t) * Real.cos (c + t) =
      Real.cos (a - c) + Real.cos (a + c + 2 * t) := fun t => by
    have h1 := Real.cos_sub (a + t) (c + t)
    have h2 := Real.cos_add (a + t) (c + t)
    rw [show a - c = (a + t) - (c + t) by ring, show a + c + 2 * t = (a + t) + (c + t) by ring]
    linarith
  have hd : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt (fun t => Real.sin (a + c + 2 * t) / 2)
      (Real.cos (a + c + 2 * t)) t := fun t _ =>
    ((((hasDerivAt_id' t).const_mul 2).const_add (a + c)).sin.div_const 2).congr_deriv
      (by ring)
  have hI : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (a + c + 2 * t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show a + c + 2 * (2 * Real.pi) = a + c + 2 * 0 + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, sub_self]
  simp only [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, hI, smul_eq_mul, sub_zero, add_zero, ← mul_assoc, one_div,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- **Theorem (random Fourier features).** For the Gaussian kernel, `E⟨z(x), z(y)⟩ = k(x, y)`,
and `P(|⟨z(x), z(y)⟩ - k(x, y)| ≥ ε) ≤ 2 exp(-D ε² / 8)`.

In Lean: the average over the phase. For a fixed frequency `w`, the mean of
`2 cos(⟨w, x⟩ + b) cos(⟨w, y⟩ + b)` over `b` uniform on `[0, 2π]` is `cos ⟨w, x - y⟩`.

Partial: The average over `w`, which gives `k(x, y)`, and the tail bound are left out. -/
theorem krn_random_features_phase_book (w x y : E) :
    1 / (2 * Real.pi) * ∫ b in (0 : ℝ)..(2 * Real.pi),
        2 * Real.cos (⟪w, x⟫_ℝ + b) * Real.cos (⟪w, y⟫_ℝ + b) =
      Real.cos ⟪w, x - y⟫_ℝ := by
  rw [krn_phase_avg, inner_sub_right]

end RandomFeatures

end Math3.C5
