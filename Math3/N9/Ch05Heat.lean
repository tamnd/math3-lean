/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Math3.Core

/-!
# N9 Chapter 5: The heat equation

The statements of Chapter 5 of N9 Partial Differential Equations. The space `ℝⁿ` is
`EuclideanSpace ℝ (Fin n)` or a finite dimensional real inner product space `E`, and the
Laplacian is Mathlib's `Δ`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Laplacian InnerProductSpace Set MeasureTheory Real

section Similarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The function `u(x, t) = t^{-α} v(x / √t)` with the number `α` and the profile `v`. -/
noncomputable def phtSimilarity (α : ℝ) (v : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  t ^ (-α) * v ((√t)⁻¹ • x)

/-- A similarity solution of the heat equation: the function `u(x, t) = t^{-α} v(x / √t)`
solves `u_t = Δu` for `t > 0`. -/
@[book "def:pht-similarity"]
def PhtSimilaritySolution (α : ℝ) (v : E → ℝ) : Prop :=
  ∀ x t, 0 < t →
    deriv (fun s => phtSimilarity α v x s) t = Δ (fun y => phtSimilarity α v y t) x

end Similarity

/-! ### The heat kernel -/

/-- The heat kernel `K_t(x) = (4πt)^{-n/2} e^{-|x|²/(4t)}` on `ℝⁿ`. -/
noncomputable def phtKernel (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * t))

/-- The heat kernel is positive and has the integral `1`.

In Lean: that `K_t` is positive, from part 1, and that its integral is `1`, from part 2.

Partial: The smoothness and the heat equation of part 1, the second moment `2nt`, part 3 on the mass
outside a ball and part 4, `K_s * K_t = K_{s+t}`, are left out. -/
theorem pht_kernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (∀ x, 0 < phtKernel n t x) ∧ ∫ x, phtKernel n t x = 1 := by
  refine ⟨fun x => by unfold phtKernel; positivity, ?_⟩
  have hb : 0 < 1 / (4 * t) := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb
  rw [finrank_euclideanSpace_fin] at h
  have h4 : 0 < 4 * π * t := by positivity
  have he : ∀ x : EuclideanSpace ℝ (Fin n),
      rexp (-‖x‖ ^ 2 / (4 * t)) = rexp (-(1 / (4 * t)) * ‖x‖ ^ 2) := fun x => by
    congr 1
    ring
  simp only [phtKernel, he]
  rw [integral_const_mul, h, show π / (1 / (4 * t)) = 4 * π * t by
    rw [div_div_eq_mul_div, div_one]; ring, neg_div, rpow_neg h4.le,
    inv_mul_cancel₀ (rpow_pos_of_pos h4 _).ne']

/-! ### A periodic surface temperature -/

/-- The function `u(x, t) = B e^{-βx} cos(ωt - βx)` with `β = √(ω / (2k))`. -/
noncomputable def phtCellar (B ω k x t : ℝ) : ℝ :=
  B * rexp (-√(ω / (2 * k)) * x) * cos (ω * t - √(ω / (2 * k)) * x)

/-- A periodic surface temperature: `u(x, t) = B e^{-βx} cos(ωt - βx)` is bounded by `|B|` for
`x ≥ 0`, solves `u_t = k u_xx`, and has `u(0, t) = B cos ωt`. -/
@[book "prop:pht-cellar"]
theorem pht_cellar (B : ℝ) {ω k : ℝ} (hω : 0 < ω) (hk : 0 < k) :
    (∀ x t, 0 ≤ x → |phtCellar B ω k x t| ≤ |B|) ∧
      (∀ x t, deriv (fun t => phtCellar B ω k x t) t =
        k * deriv (fun x => deriv (fun x => phtCellar B ω k x t) x) x) ∧
      ∀ t, phtCellar B ω k 0 t = B * cos (ω * t) := by
  unfold phtCellar
  set β := √(ω / (2 * k)) with hβdef
  have hβ0 : 0 ≤ β := sqrt_nonneg _
  have hβ : β ^ 2 = ω / (2 * k) := sq_sqrt (by positivity)
  have hkβ : k * β ^ 2 * 2 = ω := by
    rw [hβ]
    field_simp
  refine ⟨fun x t hx => ?_, fun x t => ?_, fun t => by simp⟩
  · rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : rexp (-β * x) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    calc |B| * rexp (-β * x) * |cos (ω * t - β * x)| ≤ |B| * rexp (-β * x) * 1 :=
          mul_le_mul_of_nonneg_left (abs_cos_le_one _)
            (mul_nonneg (abs_nonneg B) (exp_pos _).le)
      _ ≤ |B| := by
          rw [mul_one]
          exact mul_le_of_le_one_right (abs_nonneg B) h1
  · have hE : ∀ x, HasDerivAt (fun x => rexp (-β * x)) (-β * rexp (-β * x)) x := fun x => by
      have := ((hasDerivAt_id' x).const_mul (-β)).exp
      convert this using 1
      ring
    have hS : ∀ x, HasDerivAt (fun x => ω * t - β * x) (-β) x := fun x => by
      have := ((hasDerivAt_id' x).const_mul β).const_sub (ω * t)
      convert this using 1
      ring
    have hT : HasDerivAt (fun t => ω * t - β * x) ω t := by
      have := ((hasDerivAt_id' t).const_mul ω).sub_const (β * x)
      convert this using 1
      ring
    have d1 : (fun x => deriv (fun x => B * rexp (-β * x) * cos (ω * t - β * x)) x) =
        fun x => B * β * rexp (-β * x) * (sin (ω * t - β * x) - cos (ω * t - β * x)) := by
      funext x
      have h : HasDerivAt (fun x => B * rexp (-β * x) * cos (ω * t - β * x)) _ x :=
        ((hE x).const_mul B).mul (hS x).cos
      rw [h.deriv]
      ring
    have d2 : deriv (fun x =>
        B * β * rexp (-β * x) * (sin (ω * t - β * x) - cos (ω * t - β * x))) x =
        -2 * B * β ^ 2 * rexp (-β * x) * sin (ω * t - β * x) := by
      have h : HasDerivAt (fun x =>
          B * β * rexp (-β * x) * (sin (ω * t - β * x) - cos (ω * t - β * x))) _ x :=
        ((hE x).const_mul (B * β)).mul ((hS x).sin.sub (hS x).cos)
      rw [h.deriv]
      ring
    have d3 : deriv (fun t => B * rexp (-β * x) * cos (ω * t - β * x)) t =
        B * rexp (-β * x) * (-sin (ω * t - β * x) * ω) :=
      (hT.cos.const_mul (B * rexp (-β * x))).deriv
    rw [d1, d2, d3]
    linear_combination (B * rexp (-β * x) * sin (ω * t - β * x)) * hkβ

/-! ### The space-time cylinder -/

section Cylinder

variable {E : Type*} [TopologicalSpace E]

/-- The space-time cylinder `U_T = U × (0, T]`. -/
@[book "def:pht-cylinder"]
def phtCylinder (U : Set E) (T : ℝ) : Set (E × ℝ) :=
  U ×ˢ Ioc 0 T

/-- The parabolic boundary `Γ_T = closure U_T \ U_T` of the cylinder.

In Lean: the second form `(Ū × {0}) ∪ (∂U × [0, T])` is the theorem `phtParabolicBoundary_eq`,
for an open `U` and `T > 0`. -/
@[book "def:pht-parabolic-boundary"]
def phtParabolicBoundary (U : Set E) (T : ℝ) : Set (E × ℝ) :=
  closure (phtCylinder U T) \ phtCylinder U T

/-- The parabolic boundary is `(Ū × {0}) ∪ (∂U × [0, T])`. -/
theorem phtParabolicBoundary_eq {U : Set E} (hU : IsOpen U) {T : ℝ} (hT : 0 < T) :
    phtParabolicBoundary U T = (closure U ×ˢ {0}) ∪ (frontier U ×ˢ Icc 0 T) := by
  ext ⟨x, t⟩
  simp only [phtParabolicBoundary, phtCylinder, closure_prod_eq, closure_Ioc hT.ne, mem_sdiff,
    mem_prod, mem_union, mem_Icc, mem_Ioc, mem_singleton_iff, frontier, hU.interior_eq]
  constructor
  · rintro ⟨⟨hx, ht0, htT⟩, hn⟩
    rcases ht0.eq_or_lt with h | h
    · exact Or.inl ⟨hx, h.symm⟩
    · exact Or.inr ⟨⟨hx, fun hxU => hn ⟨hxU, h, htT⟩⟩, ht0, htT⟩
  · rintro (⟨hx, rfl⟩ | ⟨⟨hx, hxU⟩, ht0, htT⟩)
    · exact ⟨⟨hx, le_rfl, hT.le⟩, fun h => lt_irrefl _ h.2.1⟩
    · exact ⟨⟨hx, ht0, htT⟩, fun h => hxU h.1⟩

end Cylinder

/-! ### Difference schemes -/

/-- The explicit scheme for the rod `[0, 1]` with the mesh `1/N`, the ratio `λ = τ / h²`, the
values `U_j^0` and the boundary values `0`:
`U_j^{k+1} = U_j^k + λ (U_{j+1}^k - 2U_j^k + U_{j-1}^k)` for `0 < j < N`. -/
noncomputable def phtExplicit (N : ℕ) (lam : ℝ) (U0 : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => U0 j
  | k + 1, j => if 0 < j ∧ j < N then
      phtExplicit N lam U0 k j + lam * (phtExplicit N lam U0 k (j + 1) -
        2 * phtExplicit N lam U0 k j + phtExplicit N lam U0 k (j - 1)) else 0

/-- The explicit scheme on the whole line, with `j ∈ ℤ`. -/
noncomputable def phtExplicitLine (lam : ℝ) (U0 : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, j => U0 j
  | k + 1, j => phtExplicitLine lam U0 k j + lam * (phtExplicitLine lam U0 k (j + 1) -
      2 * phtExplicitLine lam U0 k j + phtExplicitLine lam U0 k (j - 1))

/-- The explicit scheme: for `λ ≤ 1/2` the values stay between `min(0, min_j U_j^0)` and
`max(0, max_j U_j^0)`; on the whole line the data `(-1)^j` give `(1 - 4λ)^k (-1)^j`, which are
unbounded for `λ > 1/2`.

In Lean: part 1 with any bounds `lo ≤ 0 ≤ hi` of the data.

Partial: Part 2, the error bound, is left out. -/
@[book "prop:pht-explicit"]
theorem pht_explicit {lam : ℝ} (hl0 : 0 ≤ lam) :
    (lam ≤ 1 / 2 → ∀ (N : ℕ) (U0 : ℕ → ℝ) (lo hi : ℝ), lo ≤ 0 → 0 ≤ hi →
      (∀ j, lo ≤ U0 j ∧ U0 j ≤ hi) →
        ∀ k j, lo ≤ phtExplicit N lam U0 k j ∧ phtExplicit N lam U0 k j ≤ hi) ∧
    (∀ k j, phtExplicitLine lam (fun j => (-1 : ℝ) ^ j) k j = (1 - 4 * lam) ^ k * (-1) ^ j) ∧
    (1 / 2 < lam → ∀ M : ℝ, ∃ k, M < |phtExplicitLine lam (fun j => (-1 : ℝ) ^ j) k 0|) := by
  have h2 : ∀ k j, phtExplicitLine lam (fun j => (-1 : ℝ) ^ j) k j =
      (1 - 4 * lam) ^ k * (-1) ^ j := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [pow_zero, one_mul]
      rfl
    | succ k ih =>
      intro j
      simp only [phtExplicitLine, ih]
      rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      ring
  refine ⟨fun hl N U0 lo hi hlo hhi h0 k => ?_, h2, fun hl M => ?_⟩
  · induction k with
    | zero => exact h0
    | succ k ih =>
      intro j
      simp only [phtExplicit]
      split_ifs
      · obtain ⟨a1, a2⟩ := ih (j + 1)
        obtain ⟨b1, b2⟩ := ih j
        obtain ⟨c1, c2⟩ := ih (j - 1)
        constructor <;> nlinarith
      · exact ⟨hlo, hhi⟩
  · have h1 : 1 < |1 - 4 * lam| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M h1
    refine ⟨k, ?_⟩
    rw [h2, zpow_zero, mul_one, abs_pow]
    exact hk

end Math3.N9
