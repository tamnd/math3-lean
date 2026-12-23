/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.G3.Ch04FirstFundamentalForm

/-!
# G3 Chapter 7: the Theorema Egregium

This module states and proves the results of Chapter 7 of the volume G3.

* The Christoffel symbols of a chart and the linear systems that they solve, and the algorithm
  that finds them from a metric.
* The formula of Brioschi as a function of `E`, `F`, `G` and their derivatives, its form in
  orthogonal and in isothermal coordinates, and the algorithm that evaluates it.
* Intrinsic properties and abstract surfaces.

The Christoffel symbols are a map `Γ : Fin 2 → Fin 2 → Fin 2 → ℝ` with
`Γ k i j = Γ^{k+1}_{i+1 j+1}`, so that the index `0` stands for `u` and the index `1` for `v`.

Not stated here: the case `F = 0` of `prop:egr-christoffel-formulas`, the Gauss equation
(`thm:egr-gauss-equation`), the equations of Codazzi and Mainardi (`thm:egr-codazzi`), the
Theorema Egregium (`thm:egr-theorema-egregium`), the formula of Brioschi (`thm:egr-brioschi`),
maps of the Earth (`prop:egr-no-map`), the surfaces with the same curvature that are not
isometric (`prop:egr-same-k-not-isometric`), and the theorems of Bonnet (`thm:egr-bonnet`,
`thm:egr-bonnet-unique`). The theorems `thm:egr-orthogonal` and `thm:egr-isothermal` are stated
for the right side `egrBrioschi` of the formula of Brioschi.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real Matrix
open scoped ContDiff

/-! ### The Christoffel symbols -/

/-- Christoffel symbols: let `x : U → S` be a chart with the chart normal `N`. The Christoffel
symbols of `x` are the six functions `Γ^k_{ij}` on `U`, with `k = 1, 2` and `ij = 11, 12, 22`,
for which `x_uu = Γ^1_11 x_u + Γ^2_11 x_v + e N`, `x_uv = Γ^1_12 x_u + Γ^2_12 x_v + f N` and
`x_vv = Γ^1_22 x_u + Γ^2_22 x_v + g N`. We also write `Γ^k_21 = Γ^k_12`, since `x_vu = x_uv`.

In Lean: at one point, for the vectors `x_u`, `x_v`, `N`, `x_uu`, `x_uv`, `x_vv`, with
`e = ⟨N, x_uu⟩`, `f = ⟨N, x_uv⟩` and `g = ⟨N, x_vv⟩`. -/
@[book "def:egr-christoffel"]
def EgrChristoffel (xu xv N xuu xuv xvv : Fin 3 → ℝ) (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  xuu = Γ 0 0 0 • xu + Γ 1 0 0 • xv + (N ⬝ᵥ xuu) • N ∧
    xuv = Γ 0 0 1 • xu + Γ 1 0 1 • xv + (N ⬝ᵥ xuv) • N ∧
    xvv = Γ 0 1 1 • xu + Γ 1 1 1 • xv + (N ⬝ᵥ xvv) • N ∧ ∀ k, Γ k 1 0 = Γ k 0 1

/-- The Christoffel symbols from `E`, `F`, `G`: the Christoffel symbols of a chart are the
solutions of the three linear systems `E Γ^1_11 + F Γ^2_11 = E_u/2`,
`F Γ^1_11 + G Γ^2_11 = F_u - E_v/2`, `E Γ^1_12 + F Γ^2_12 = E_v/2`, `F Γ^1_12 + G Γ^2_12 = G_u/2`,
`E Γ^1_22 + F Γ^2_22 = F_v - G_u/2` and `F Γ^1_22 + G Γ^2_22 = G_v/2`. Each system has the
matrix `M` of the first form, so it has exactly one solution.

In Lean: the six equations, with the right sides written as `⟨x_uu, x_u⟩ = E_u/2`,
`⟨x_uu, x_v⟩ = F_u - E_v/2`, `⟨x_uv, x_u⟩ = E_v/2`, `⟨x_uv, x_v⟩ = G_u/2`,
`⟨x_vv, x_u⟩ = F_v - G_u/2` and `⟨x_vv, x_v⟩ = G_v/2`.

Partial: That each system has exactly one solution and the formulas for `F = 0` are left out. -/
@[book "prop:egr-christoffel-formulas"]
theorem egr_christoffel_formulas {xu xv N xuu xuv xvv : Fin 3 → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → ℝ} (hΓ : EgrChristoffel xu xv N xuu xuv xvv Γ)
    (hNu : N ⬝ᵥ xu = 0) (hNv : N ⬝ᵥ xv = 0) :
    xuu ⬝ᵥ xu = (xu ⬝ᵥ xu) * Γ 0 0 0 + (xu ⬝ᵥ xv) * Γ 1 0 0 ∧
      xuu ⬝ᵥ xv = (xu ⬝ᵥ xv) * Γ 0 0 0 + (xv ⬝ᵥ xv) * Γ 1 0 0 ∧
      xuv ⬝ᵥ xu = (xu ⬝ᵥ xu) * Γ 0 0 1 + (xu ⬝ᵥ xv) * Γ 1 0 1 ∧
      xuv ⬝ᵥ xv = (xu ⬝ᵥ xv) * Γ 0 0 1 + (xv ⬝ᵥ xv) * Γ 1 0 1 ∧
      xvv ⬝ᵥ xu = (xu ⬝ᵥ xu) * Γ 0 1 1 + (xu ⬝ᵥ xv) * Γ 1 1 1 ∧
      xvv ⬝ᵥ xv = (xu ⬝ᵥ xv) * Γ 0 1 1 + (xv ⬝ᵥ xv) * Γ 1 1 1 := by
  obtain ⟨h1, h2, h3, -⟩ := hΓ
  have d : ∀ (a b c : ℝ) (y : Fin 3 → ℝ),
      (a • xu + b • xv + c • N) ⬝ᵥ y = a * (xu ⬝ᵥ y) + b * (xv ⬝ᵥ y) + c * (N ⬝ᵥ y) := by
    intro a b c y
    simp [add_dotProduct]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [h1]
    simp only [d, hNu, dotProduct_comm xv xu]
    ring
  · conv_lhs => rw [h1]
    simp only [d, hNv]
    ring
  · conv_lhs => rw [h2]
    simp only [d, hNu, dotProduct_comm xv xu]
    ring
  · conv_lhs => rw [h2]
    simp only [d, hNv]
    ring
  · conv_lhs => rw [h3]
    simp only [d, hNu, dotProduct_comm xv xu]
    ring
  · conv_lhs => rw [h3]
    simp only [d, hNv]
    ring

/-- The solution `(r₁ G - F r₂, E r₂ - F r₁)/(EG - F^2)` of the system with the matrix
`!![E, F; F, G]` and the right side `(r₁, r₂)`, by Cramer's rule. -/
noncomputable def egrCramer (E F G r₁ r₂ : ℝ) : ℝ × ℝ :=
  ((r₁ * G - F * r₂) / (E * G - F ^ 2), (E * r₂ - F * r₁) / (E * G - F ^ 2))

/-- Christoffel symbols from a metric: the input is functions `E`, `F`, `G` on `U`, a point
`(u, v)` and a step `h`. Compute the six first derivatives of `E`, `F`, `G` at `(u, v)` by central
differences with the step `h`. For each `ij = 11, 12, 22`, form the right sides of the systems
and solve the system with the matrix `M` by Cramer's rule. Return the six symbols. -/
@[book "alg:egr-christoffel"]
noncomputable def egrChristoffelAlg (E F G : ℝ × ℝ → ℝ) (u v h : ℝ) :
    Fin 2 → Fin 2 → Fin 2 → ℝ :=
  let du := fun A : ℝ × ℝ → ℝ => (A (u + h, v) - A (u - h, v)) / (2 * h)
  let dv := fun A : ℝ × ℝ → ℝ => (A (u, v + h) - A (u, v - h)) / (2 * h)
  let s₁₁ := egrCramer (E (u, v)) (F (u, v)) (G (u, v)) (du E / 2) (du F - dv E / 2)
  let s₁₂ := egrCramer (E (u, v)) (F (u, v)) (G (u, v)) (dv E / 2) (du G / 2)
  let s₂₂ := egrCramer (E (u, v)) (F (u, v)) (G (u, v)) (dv F - du G / 2) (dv G / 2)
  fun k i j =>
    let s := if i = 0 ∧ j = 0 then s₁₁ else if i = 1 ∧ j = 1 then s₂₂ else s₁₂
    if k = 0 then s.1 else s.2

/-! ### The formula of Brioschi -/

/-- The right side of the formula of Brioschi (`thm:egr-brioschi`), with `D = EG - F^2`. -/
noncomputable def egrBrioschi (E F G Eu Ev Fu Fv Gu Gv Evv Fuv Guu : ℝ) : ℝ :=
  (det !![-Evv / 2 + Fuv - Guu / 2, Eu / 2, Fu - Ev / 2; Fv - Gu / 2, E, F; Gv / 2, F, G] -
    det !![0, Ev / 2, Gu / 2; Ev / 2, E, F; Gu / 2, F, G]) / (E * G - F ^ 2) ^ 2

/-- `K` in orthogonal coordinates: if `F = 0`, then
`K = -1/(2√(EG)) [(E_v/√(EG))_v + (G_u/√(EG))_u]`.

In Lean: the right side of the formula of Brioschi with `F = 0` and the derivatives of `F` equal
to `0`, and with the derivatives `(E_v/√(EG))_v` and `(G_u/√(EG))_u` written out. -/
@[book "thm:egr-orthogonal"]
theorem egr_orthogonal {E G Eu Ev Gu Gv Evv Guu : ℝ} (hE : 0 < E) (hG : 0 < G) :
    egrBrioschi E 0 G Eu Ev 0 0 Gu Gv Evv 0 Guu =
      -1 / (2 * √(E * G)) *
        ((Evv / √(E * G) - Ev * (Ev * G + E * Gv) / (2 * √(E * G) ^ 3)) +
          (Guu / √(E * G) - Gu * (Eu * G + E * Gu) / (2 * √(E * G) ^ 3))) := by
  have hs : √(E * G) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hE hG)).ne'
  have hs2 : √(E * G) ^ 2 = E * G := Real.sq_sqrt (mul_pos hE hG).le
  have key : -1 / (2 * √(E * G)) *
        ((Evv / √(E * G) - Ev * (Ev * G + E * Gv) / (2 * √(E * G) ^ 3)) +
          (Guu / √(E * G) - Gu * (Eu * G + E * Gu) / (2 * √(E * G) ^ 3))) =
      -(Evv + Guu) / (2 * √(E * G) ^ 2) +
        (Ev * (Ev * G + E * Gv) + Gu * (Eu * G + E * Gu)) / (4 * (√(E * G) ^ 2) ^ 2) := by
    field_simp
    ring
  have hE0 : E ≠ 0 := hE.ne'
  have hG0 : G ≠ 0 := hG.ne'
  rw [key, hs2, egrBrioschi, det_fin_three, det_fin_three]
  simp
  field_simp
  ring

/-- `K` in isothermal coordinates: if `E = G = λ` and `F = 0`, then `K = -Δ(log λ)/(2λ)` with
`Δ = ∂²/∂u² + ∂²/∂v²`.

In Lean: the right side of the formula of Brioschi with `E = G = λ` and `F = 0`, and with
`Δ(log λ) = ((λ_uu + λ_vv) λ - λ_u^2 - λ_v^2)/λ^2` written out. -/
@[book "thm:egr-isothermal"]
theorem egr_isothermal {l lu lv luu lvv : ℝ} (hl : l ≠ 0) :
    egrBrioschi l 0 l lu lv 0 0 lu lv lvv 0 luu =
      -(((luu + lvv) * l - lu ^ 2 - lv ^ 2) / l ^ 2) / (2 * l) := by
  rw [egrBrioschi, det_fin_three, det_fin_three]
  simp
  field_simp
  ring

/-- Gauss curvature from a metric: the input is functions `E`, `F`, `G` on `U`, a point `(u, v)`
and a step `h`. Evaluate `E`, `F`, `G` at the nine points `(u + ih, v + jh)` with
`i, j ∈ {-1, 0, 1}`. Compute the first derivatives by central differences, and `E_vv`, `G_uu` and
`F_uv` by the second differences `(a₊ - 2a₀ + a₋)/h^2` and `(a₊₊ - a₊₋ - a₋₊ + a₋₋)/(4h^2)`.
Return the value of the formula of Brioschi. -/
@[book "alg:egr-brioschi"]
noncomputable def egrBrioschiAlg (E F G : ℝ × ℝ → ℝ) (u v h : ℝ) : ℝ :=
  let du := fun A : ℝ × ℝ → ℝ => (A (u + h, v) - A (u - h, v)) / (2 * h)
  let dv := fun A : ℝ × ℝ → ℝ => (A (u, v + h) - A (u, v - h)) / (2 * h)
  let duu := fun A : ℝ × ℝ → ℝ => (A (u + h, v) - 2 * A (u, v) + A (u - h, v)) / h ^ 2
  let dvv := fun A : ℝ × ℝ → ℝ => (A (u, v + h) - 2 * A (u, v) + A (u, v - h)) / h ^ 2
  let duv := fun A : ℝ × ℝ → ℝ =>
    (A (u + h, v + h) - A (u + h, v - h) - A (u - h, v + h) + A (u - h, v - h)) / (4 * h ^ 2)
  egrBrioschi (E (u, v)) (F (u, v)) (G (u, v)) (du E) (dv E) (du F) (dv F) (du G) (dv G) (dvv E)
    (duv F) (duu G)

/-! ### Intrinsic properties and abstract surfaces -/

/-- Intrinsic property: let a quantity be given for each regular surface, as a function on the
surface. It is an intrinsic property when each local isometry keeps it. That is, if
`φ : V → S̄` is a local isometry, the quantity of `S̄` at `φ(p)` equals the quantity of `S` at
`p`. A quantity that is not intrinsic is extrinsic.

In Lean: a quantity `Q S p` at the points `p` of each surface `S`. -/
@[book "def:egr-intrinsic"]
def EgrIntrinsic (Q : Set (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (S S' V : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → Fin 3 → ℝ), FfmLocalIsometry S S' V φ →
    ∀ p ∈ V, Q S' (φ p) = Q S p

/-- Abstract surface: an abstract surface given by a metric is an open set `U ⊆ ℝ^2` with three
smooth functions `E`, `F`, `G` on `U` such that `E > 0` and `EG - F^2 > 0`. We write the metric
as `ds^2 = E du^2 + 2F du dv + G dv^2`. -/
@[book "def:egr-abstract-metric"]
def EgrAbstractSurface (U : Set (ℝ × ℝ)) (E F G : ℝ × ℝ → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ E U ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ G U ∧
    ∀ q ∈ U, 0 < E q ∧ 0 < E q * G q - F q ^ 2

end Math3.G3
