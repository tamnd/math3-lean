/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.Compact
import Math3.N2.Ch04TotalDerivative

/-!
# N2 Chapter 7: extrema

This module states and proves the results of Chapter 7 of the volume N2.

* Fermat's rule in `ℝ^n`, critical points `ExtCritical` and saddle points `ExtSaddle`.
* The uniform bound of a positive definite quadratic form `extForm`, and the kind of a 2 by 2
  symmetric matrix from its determinant.
* Where the extrema of a function on a compact set lie, coercive functions `ExtCoercive` and the
  minimum of a coercive function.
* Least squares as a minimum.
* Convex functions `ExtConvex`, the tangent plane below the graph, and the global minimum at a
  critical point of a convex function.

The space `ℝ^n` is `EuclideanSpace ℝ (Fin n)`. The functions are defined on all of `ℝ^n`; an open
set `U` of the book is a hypothesis where it is needed, and the extrema are the local extrema
`IsLocalExtr` of Mathlib. In the section on least squares the vectors are maps `Fin n → ℝ`, and
the square of the norm is the dot product `⬝ᵥ`.

Not stated here: the second derivative test in `ℝ^n` (`thm:second-derivative-test-rn`) and in two
variables (`prop:two-by-two-test`), and convexity from the Hessian matrix
(`prop:ext-convex-hessian`). They use Taylor's formula of order 2, which Chapter 6 does not state.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N2

open Filter Topology Set Matrix
open scoped InnerProductSpace

variable {n m : ℕ}

/-! ### Critical points -/

/-- Fermat's rule in `ℝ^n`: let `U ⊆ ℝ^n` be open, let `f : U → ℝ`, and let `f` have a local
extremum at `a ∈ U`.

1. If the partial derivative `∂_i f(a)` exists, then `∂_i f(a) = 0`.
2. If `f` is differentiable at `a`, then `∇f(a) = 0`, and the directional derivative `D_u f(a)`
   is zero for each unit vector `u`.

In Lean: part 2 gives `D_u f(a) = 0` for each vector `u`. -/
@[book "thm:fermat-rn"]
theorem fermat_rn {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (h : IsLocalExtr f a) :
    (∀ i c, TotHasPartial f a i c → c = 0) ∧
      (DifferentiableAt ℝ f a → totGradient f a = 0 ∧ ∀ u, lineDeriv ℝ f a u = 0) := by
  refine ⟨fun i c hc => h.hasLineDerivAt_eq_zero ((totHasPartial_iff f a i c).1 hc), fun _ => ?_⟩
  have h0 := h.lineDeriv_eq_zero
  refine ⟨?_, fun u => congrFun h0 u⟩
  ext i
  simp [totGradient, totPartial, h0]

/-- Critical point: let `U ⊆ ℝ^n` be open, and let `f : U → ℝ` be differentiable at `a ∈ U`. The
point `a` is a critical point of `f` when `∇f(a) = 0`. The value `f(a)` is then a critical value
of `f`. -/
@[book "def:critical-point"]
def ExtCritical (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) : Prop :=
  DifferentiableAt ℝ f a ∧ totGradient f a = 0

/-- Saddle point: let `U ⊆ ℝ^n` be open, and let `a` be a critical point of `f : U → ℝ`. The point
`a` is a saddle point of `f` when `f` has no local extremum at `a`. -/
@[book "def:saddle-point"]
def ExtSaddle (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)) : Prop :=
  ExtCritical f a ∧ ¬ IsLocalExtr f a

/-! ### Quadratic forms -/

/-- The quadratic form `h^T A h = ∑ i j, A_{ij} h_i h_j` of a matrix `A`. -/
def extForm (A : Matrix (Fin n) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, A i j * h i * h j

theorem extForm_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    extForm A (c • h) = c ^ 2 * extForm A h := by
  simp only [extForm, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem continuous_extForm (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (extForm A) := by
  unfold extForm
  fun_prop

/-- A positive definite form is bounded below: let `A` be a symmetric positive definite `n × n`
matrix. Then there is an `m > 0` with `h^T A h ≥ m ‖h‖^2` for all `h ∈ ℝ^n`.

In Lean: positive definite means `0 < h^T A h` for `h ≠ 0`; the symmetry of `A` is not needed.
The claim of the book that the largest such `m` is the least eigenvalue of `A` is not stated. -/
@[book "lem:ext-definite-bound"]
theorem ext_definite_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 → 0 < extForm A h) :
    ∃ m > 0, ∀ h, m * ‖h‖ ^ 2 ≤ extForm A h := by
  have hsph : ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 →
      ‖h‖⁻¹ • h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun h hh => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.2 hh).ne']
  by_cases hS : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      hS (continuous_extForm A).continuousOn
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    refine ⟨extForm A u, hA u hu0, fun h => ?_⟩
    rcases eq_or_ne h 0 with rfl | hh
    · simp [extForm]
    · have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
      have h1 : extForm A u ≤ extForm A (‖h‖⁻¹ • h) := hmin (hsph h hh)
      have h2 : ‖h‖ • (‖h‖⁻¹ • h) = h := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have h3 := extForm_smul A ‖h‖ (‖h‖⁻¹ • h)
      rw [h2] at h3
      rw [h3]
      nlinarith [sq_nonneg ‖h‖]
  · refine ⟨1, one_pos, fun h => ?_⟩
    have hh : h = 0 := by
      by_contra hh
      exact hS ⟨_, hsph h hh⟩
    subst hh
    simp [extForm]

/-- The quadratic form `Q(h, k) = a h^2 + 2 b h k + c k^2` of the symmetric matrix with rows
`(a, b)` and `(b, c)`. -/
def extQ2 (a b c h k : ℝ) : ℝ :=
  a * h ^ 2 + 2 * b * h * k + c * k ^ 2

/-- The kind of a 2 by 2 symmetric matrix: let `A` have the rows `(a, b)` and `(b, c)`, and put
`D = ac - b^2 = det A`.

1. If `D > 0` and `a > 0`, then `A` is positive definite.
2. If `D > 0` and `a < 0`, then `A` is negative definite.
3. If `D < 0`, then `A` is indefinite.
4. If `D = 0`, then `A` is semidefinite and not definite.

In Lean: the kinds are written out with the form `Q = extQ2 a b c`. -/
@[book "prop:ext-two-by-two-forms"]
theorem ext_two_by_two_forms (a b c : ℝ) :
    (0 < a * c - b ^ 2 → 0 < a → ∀ h k, (h, k) ≠ (0, 0) → 0 < extQ2 a b c h k) ∧
      (0 < a * c - b ^ 2 → a < 0 → ∀ h k, (h, k) ≠ (0, 0) → extQ2 a b c h k < 0) ∧
      (a * c - b ^ 2 < 0 → ∃ h k h' k', 0 < extQ2 a b c h k ∧ extQ2 a b c h' k' < 0) ∧
      (a * c - b ^ 2 = 0 →
        ((∀ h k, 0 ≤ extQ2 a b c h k) ∨ ∀ h k, extQ2 a b c h k ≤ 0) ∧
          ∃ h k, (h, k) ≠ (0, 0) ∧ extQ2 a b c h k = 0) := by
  have key : ∀ h k, a * extQ2 a b c h k = (a * h + b * k) ^ 2 + (a * c - b ^ 2) * k ^ 2 :=
    fun h k => by unfold extQ2; ring
  have pos : 0 < a * c - b ^ 2 → ∀ h k, (h, k) ≠ (0, 0) → 0 < a * extQ2 a b c h k := by
    intro hD h k hhk
    rw [key]
    rcases eq_or_ne k 0 with rfl | hk
    · have hh : h ≠ 0 := fun hh => hhk (by simp [hh])
      have ha : a ≠ 0 := by
        rintro rfl
        nlinarith [sq_nonneg b]
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha hh)]
    · nlinarith [sq_nonneg (a * h + b * k), mul_pos hD (sq_pos_of_ne_zero hk)]
  refine ⟨fun hD ha h k hhk => ?_, fun hD ha h k hhk => ?_, fun hD => ?_, fun hD => ?_⟩
  · nlinarith [pos hD h k hhk]
  · nlinarith [pos hD h k hhk]
  · rcases lt_trichotomy a 0 with ha | ha | ha
    · refine ⟨-b, a, 1, 0, ?_, ?_⟩ <;> unfold extQ2
      · nlinarith [mul_pos_of_neg_of_neg ha hD]
      · linarith
    · have hb : b ≠ 0 := by
        rintro rfl
        simp [ha] at hD
      have e : ∀ t, 2 * b * (t / (2 * b)) = t := fun t => by field_simp
      refine ⟨(1 - c) / (2 * b), 1, (-1 - c) / (2 * b), 1, ?_, ?_⟩ <;>
        simp only [extQ2, ha, zero_mul, zero_add, mul_one, one_pow, e] <;> linarith
    · refine ⟨1, 0, -b, a, ?_, ?_⟩ <;> unfold extQ2
      · linarith
      · nlinarith [mul_neg_of_pos_of_neg ha hD]
  · have k2 : ∀ h k, a * extQ2 a b c h k = (a * h + b * k) ^ 2 := fun h k => by
      rw [key, hD, zero_mul, add_zero]
    have hz : extQ2 a b c (-b) a = 0 := by
      unfold extQ2
      linear_combination a * hD
    rcases lt_trichotomy a 0 with ha | ha | ha
    · refine ⟨Or.inr fun h k => ?_, -b, a, by simp [ha.ne], hz⟩
      nlinarith [sq_nonneg (a * h + b * k), k2 h k]
    · have hb : b = 0 := by
        have hb2 : b ^ 2 = 0 := by
          rw [ha] at hD
          linarith
        exact pow_eq_zero_iff two_ne_zero |>.1 hb2
      have hQ : ∀ h k, extQ2 a b c h k = c * k ^ 2 := fun h k => by
        unfold extQ2
        rw [ha, hb]
        ring
      refine ⟨?_, 1, 0, by simp, by rw [hQ]; ring⟩
      rcases le_or_gt 0 c with hc | hc
      · exact Or.inl fun h k => by rw [hQ]; exact mul_nonneg hc (sq_nonneg k)
      · exact Or.inr fun h k => by rw [hQ]; nlinarith [sq_nonneg k]
    · refine ⟨Or.inl fun h k => ?_, -b, a, by simp [ha.ne'], hz⟩
      nlinarith [sq_nonneg (a * h + b * k), k2 h k]

/-! ### Extrema on compact sets and coercive functions -/

/-- Where the extrema of a function on a compact set lie: let `K ⊆ ℝ^n` be compact and not empty,
and let `f : K → ℝ` be continuous, and differentiable at each interior point of `K`. Then `f`
takes a largest and a smallest value on `K`. Each point where it takes one of them is a critical
point of `f` in the interior of `K`, or a point of the boundary `∂K`. -/
@[book "prop:ext-candidates"]
theorem ext_candidates {K : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K)
    (hd : ∀ x ∈ interior K, DifferentiableAt ℝ f x) :
    (∃ p ∈ K, IsMaxOn f K p) ∧ (∃ q ∈ K, IsMinOn f K q) ∧
      ∀ q ∈ K, IsMaxOn f K q ∨ IsMinOn f K q →
        (q ∈ interior K ∧ ExtCritical f q) ∨ q ∈ frontier K := by
  refine ⟨hK.exists_isMaxOn hne hf, hK.exists_isMinOn hne hf, fun q hq hext => ?_⟩
  by_cases hi : q ∈ interior K
  · have hn : K ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 hi
    have hloc : IsLocalExtr f q := by
      rcases hext with h | h
      · exact Or.inr (IsMaxOn.isLocalMax h hn)
      · exact Or.inl (IsMinOn.isLocalMin h hn)
    exact Or.inl ⟨hi, hd q hi, ((fermat_rn hloc).2 (hd q hi)).1⟩
  · exact Or.inr (Set.mem_sdiff_of_mem (subset_closure hq) hi)

/-- Coercive function: a function `f : ℝ^n → ℝ` is coercive when `f(x) → ∞` as `‖x‖ → ∞`. That
is, for each `M` there is an `R` with `f(x) > M` for all `x` with `‖x‖ > R`. -/
@[book "def:coercive"]
def ExtCoercive (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ M, ∃ R, ∀ x, R < ‖x‖ → M < f x

/-- A coercive function has a minimum: let `f : ℝ^n → ℝ` be continuous and coercive. Then `f` has
a global minimum. If `f` is differentiable, each point of the minimum is a critical point. -/
@[book "prop:ext-coercive-min"]
theorem ext_coercive_min {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hc : ExtCoercive f) :
    (∃ q, ∀ x, f q ≤ f x) ∧ (Differentiable ℝ f → ∀ q, (∀ x, f q ≤ f x) → ExtCritical f q) := by
  refine ⟨?_, fun hd q hq => ?_⟩
  · obtain ⟨R, hR⟩ := hc (f 0)
    have hR0 : 0 ≤ R := by
      by_contra h
      exact lt_irrefl _ (hR 0 (by simpa using not_le.1 h))
    have h0mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 R :=
      mem_closedBall_zero_iff.2 (by simpa using hR0)
    obtain ⟨q, -, hq⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      ⟨0, h0mem⟩ hf.continuousOn
    refine ⟨q, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ R
    · exact hq (mem_closedBall_zero_iff.2 hx)
    · have h0 : f q ≤ f 0 := hq h0mem
      exact le_trans h0 (hR x (lt_of_not_ge hx)).le
  · have hm : IsMinOn f univ q := fun x _ => hq x
    have hl : IsLocalExtr f q := Or.inl (IsMinOn.isLocalMin hm univ_mem)
    exact ⟨hd q, ((fermat_rn hl).2 (hd q)).1⟩

/-! ### Least squares -/

/-- The error `E(x) = ‖Ax - b‖^2` of least squares, as a dot product. -/
def extLsq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)

theorem extLsq_add (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x h : Fin n → ℝ) :
    extLsq A b (x + h) =
      extLsq A b x + 2 * (h ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x - b))) + (A *ᵥ h) ⬝ᵥ (A *ᵥ h) := by
  have e1 : A *ᵥ (x + h) - b = (A *ᵥ x - b) + A *ᵥ h := by
    rw [mulVec_add]
    abel
  have e2 : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ h) = h ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x - b)) := by
    rw [mulVec_transpose, dotProduct_comm h, dotProduct_mulVec]
  unfold extLsq
  rw [e1, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (A *ᵥ h) (A *ᵥ x - b), e2]
  ring

theorem dotProduct_self_nonneg' {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Least squares as a minimum: let `A` be an `m × n` matrix, let `b ∈ ℝ^m`, and let
`E(x) = ‖Ax - b‖^2`.

1. A point `x̂` is a global minimum point of `E` if and only if `A^T A x̂ = A^T b`.
2. If the columns of `A` are independent, then `A^T A` is positive definite, and
   `x̂ = (A^T A)^{-1} A^T b` is the only minimum point of `E`.

In Lean: the columns of `A` are independent when `Ah = 0` only for `h = 0`. -/
@[book "prop:least-squares-minimum"]
theorem least_squares_minimum (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∀ x, (∀ y, extLsq A b x ≤ extLsq A b y) ↔ Aᵀ *ᵥ (A *ᵥ x) = Aᵀ *ᵥ b) ∧
      ((∀ h, A *ᵥ h = 0 → h = 0) →
        (∀ h, h ≠ 0 → 0 < h ⬝ᵥ ((Aᵀ * A) *ᵥ h)) ∧
          (∀ y, extLsq A b ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) ≤ extLsq A b y) ∧
          ∀ x, (∀ y, extLsq A b x ≤ extLsq A b y) → x = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by
  have hnormal : ∀ x, Aᵀ *ᵥ (A *ᵥ x) = Aᵀ *ᵥ b ↔ Aᵀ *ᵥ (A *ᵥ x - b) = 0 := fun x => by
    rw [mulVec_sub, sub_eq_zero]
  have part1 : ∀ x, (∀ y, extLsq A b x ≤ extLsq A b y) ↔ Aᵀ *ᵥ (A *ᵥ x) = Aᵀ *ᵥ b := by
    intro x
    rw [hnormal]
    constructor
    · intro hmin
      set g := Aᵀ *ᵥ (A *ᵥ x - b) with hg
      set G := g ⬝ᵥ g
      set K := (A *ᵥ g) ⬝ᵥ (A *ᵥ g)
      have hK : 0 ≤ K := dotProduct_self_nonneg' _
      have ht : ∀ t : ℝ, 0 ≤ -2 * t * G + t ^ 2 * K := fun t => by
        have h1 := hmin (x + (-t) • g)
        rw [extLsq_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
        nlinarith
      set t := G / (K + 1)
      have htK : t * (K + 1) = G := div_mul_cancel₀ G (by linarith)
      have h1 := ht t
      rw [← htK] at h1
      have h2 : t ^ 2 ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg t) hK]
      have h3 : t = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg t))
      have hG : G = 0 := by rw [← htK, h3, zero_mul]
      exact dotProduct_self_eq_zero.1 hG
    · intro hg y
      have h1 := extLsq_add A b x (y - x)
      rw [add_sub_cancel, hg, dotProduct_zero, mul_zero, add_zero] at h1
      rw [h1]
      linarith [dotProduct_self_nonneg' (A *ᵥ (y - x))]
  refine ⟨part1, fun hinj => ?_⟩
  have hform : ∀ h, h ⬝ᵥ ((Aᵀ * A) *ᵥ h) = (A *ᵥ h) ⬝ᵥ (A *ᵥ h) := fun h => by
    rw [← mulVec_mulVec, mulVec_transpose, dotProduct_comm h, dotProduct_mulVec]
  have hpos : ∀ h, h ≠ 0 → 0 < h ⬝ᵥ ((Aᵀ * A) *ᵥ h) := fun h hh => by
    rw [hform]
    refine lt_of_le_of_ne (dotProduct_self_nonneg' _) fun h0 => hh (hinj h ?_)
    exact dotProduct_self_eq_zero.1 h0.symm
  have hMinj : ∀ x y, (Aᵀ * A) *ᵥ x = (Aᵀ * A) *ᵥ y → x = y := fun x y hxy => by
    by_contra hne
    have h1 := hpos (x - y) (sub_ne_zero.2 hne)
    rw [mulVec_sub, hxy, sub_self, dotProduct_zero] at h1
    exact lt_irrefl _ h1
  have hunit : IsUnit (Aᵀ * A) := mulVec_injective_iff_isUnit.1 fun x y hxy => hMinj x y hxy
  have hdet : IsUnit (Aᵀ * A).det := (isUnit_iff_isUnit_det _).1 hunit
  have hsol : Aᵀ *ᵥ (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b))) = Aᵀ *ᵥ b := by
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine ⟨hpos, (part1 _).2 hsol, fun x hx => hMinj _ _ ?_⟩
  rw [← mulVec_mulVec, (part1 x).1 hx, ← mulVec_mulVec, hsol]

/-! ### Convex functions -/

/-- Convex function on `ℝ^n`: let `C ⊆ ℝ^n` be a convex set. A function `f : C → ℝ` is convex when
`f((1 - t)x + ty) ≤ (1 - t) f(x) + t f(y)` for all `x, y ∈ C` and all `t ∈ [0, 1]`. It is
strictly convex when the inequality is strict for `x ≠ y` and `0 < t < 1`.

In Lean: by `extConvex_iff`, on a convex set this is `ConvexOn ℝ C f` of Mathlib. Strictly convex
functions are `StrictConvexOn ℝ C f` of Mathlib. -/
@[book "def:convex-function-rn"]
def ExtConvex (C : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y

/-- On a convex set, the convex functions of the book are those of Mathlib. -/
theorem extConvex_iff {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} : ExtConvex C f ↔ ConvexOn ℝ C f := by
  constructor
  · intro h
    refine ⟨hC, ?_⟩
    intro x hx y hy a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    simpa [smul_eq_mul] using h x hx y hy b ⟨hb, by linarith⟩
  · intro h x hx y hy t ht
    simpa [smul_eq_mul] using h.2 hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring)

/-- The tangent plane lies below: let `C ⊆ ℝ^n` be open and convex, and let `f : C → ℝ` be
differentiable. Then `f` is convex if and only if `f(y) ≥ f(x) + ∇f(x) · (y - x)` for all
`x, y ∈ C`.

In Lean: the proof does not need `C` to be open. -/
@[book "prop:ext-convex-tangent"]
theorem ext_convex_tangent {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC : Convex ℝ C)
    (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    ConvexOn ℝ C f ↔ ∀ x ∈ C, ∀ y ∈ C, f x + ⟪totGradient f x, y - x⟫_ℝ ≤ f y := by
  constructor
  · intro hcv x hx y hy
    have hd := (hf x hx).hasFDerivAt.hasLineDerivAt (y - x)
    have ht := HasDerivAt.tendsto_slope_zero_right
      (hd : HasDerivAt (fun t : ℝ => f (x + t • (y - x))) _ 0)
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (f (x + (0 + t) • (y - x)) - f (x + (0 : ℝ) • (y - x))) ≤ f y - f x := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have h1 : x + (0 + t) • (y - x) = (1 - t) • x + t • y := by
        rw [zero_add, smul_sub, sub_smul, one_smul]
        abel
      have h2 := hcv.2 hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
      simp only [smul_eq_mul] at h2
      rw [h1, zero_smul, add_zero, smul_eq_mul, inv_mul_le_iff₀ ht.1]
      linarith
    have h3 := le_of_tendsto ht hle
    rw [← lineDeriv_eq_inner_totGradient (hf x hx), (hf x hx).lineDeriv_eq_fderiv]
    linarith
  · intro h
    refine ⟨hC, ?_⟩
    intro x hx y hy a b ha hb hab
    obtain ⟨z, hz⟩ : ∃ z, z = a • x + b • y := ⟨_, rfl⟩
    rw [← hz]
    have hzC : z ∈ C := hz ▸ hC hx hy ha hb hab
    have h1 := h z hzC x hx
    have h2 := h z hzC y hy
    have hsum : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub,
        show a • x - a • z + (b • y - b • z) = (a • x + b • y) - (a + b) • z by
          rw [add_smul]; abel,
        hab, one_smul, ← hz, sub_self]
    have key : a * ⟪totGradient f z, x - z⟫_ℝ + b * ⟪totGradient f z, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hsum,
        inner_zero_right]
    have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- A critical point of a convex function is a global minimum: let `C ⊆ ℝ^n` be open and convex,
let `f : C → ℝ` be convex and differentiable, and let `a ∈ C` be a critical point of `f`. Then
`f(a) ≤ f(x)` for all `x ∈ C`. If `f` is strictly convex, then `a` is the only point where `f`
takes this value.

In Lean: the proof does not need `C` to be open. -/
@[book "thm:convex-critical-global"]
theorem convex_critical_global {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC : Convex ℝ C)
    (hf : ∀ x ∈ C, DifferentiableAt ℝ f x) (hcv : ConvexOn ℝ C f)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ C) (hcr : ExtCritical f a) :
    (∀ x ∈ C, f a ≤ f x) ∧ (StrictConvexOn ℝ C f → ∀ x ∈ C, f x = f a → x = a) := by
  have hmin : ∀ x ∈ C, f a ≤ f x := fun x hx => by
    have h1 := (ext_convex_tangent hC hf).1 hcv a ha x hx
    rwa [hcr.2, inner_zero_left, add_zero] at h1
  refine ⟨hmin, fun hs x hx hfx => ?_⟩
  by_contra hne
  have hmid := hs.2 hx ha hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h1 := hmin _ (hC hx ha (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num))
  simp only [smul_eq_mul] at hmid
  linarith

end Math3.N2
