/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.Liouville
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Math3.Core

/-!
# N9 Chapter 3: The Laplace equation

The statements of Chapter 3 of N9 Partial Differential Equations. The space `ℝⁿ` is a finite
dimensional real inner product space `E`, the Laplacian is Mathlib's `Δ`, and a harmonic function
is Mathlib's `InnerProductSpace.HarmonicOnNhd`. Mathlib proves the mean value property, the
smoothness and the Liouville theorem only in the plane `ℂ`, so these statements are stated there.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Laplacian InnerProductSpace Metric Set MeasureTheory Real
open scoped ContDiff

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invariance under rigid motions and scaling: for an orthogonal map `R`, a vector `b` and a
number `λ`, the function `v(x) = u(λRx + b)` has `Δv(x) = λ² (Δu)(λRx + b)`.

In Lean: `u` is of class `C²` on all of `E`.

Partial: The case of a function on an open set `U`, and the remark that `v` is harmonic when `u` is,
are left out. -/
theorem plp_rotation (R : E ≃ₗᵢ[ℝ] E) (b : E) (lam : ℝ) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (x : E) :
    Δ (fun y => u (lam • R y + b)) x = lam ^ 2 * Δ u (lam • R x + b) := by
  set e := stdOrthonormalBasis ℝ E
  let A : E →L[ℝ] E := lam • (R.toContinuousLinearEquiv : E →L[ℝ] E)
  have hA : ∀ y, A y = lam • R y := fun _ => rfl
  have hw : ContDiff ℝ 2 (fun z => u (z + b)) := hu.comp (contDiff_id.add contDiff_const)
  have hg : (fun y => u (lam • R y + b)) = (fun z => u (z + b)) ∘ A := by
    funext y
    simp only [Function.comp_apply, hA]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e.map R), hg]
  simp only [ContinuousLinearMap.iteratedFDeriv_comp_right A hw x le_rfl,
    iteratedFDeriv_comp_add_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  have h2 : (fun j : Fin 2 => A (![e i, e i] j)) =
      fun j => (fun _ : Fin 2 => lam) j • ![R (e i), R (e i)] j := by
    funext j
    fin_cases j <;> rfl
  rw [h2, ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hA]

variable [MeasureSpace E] [BorelSpace E]

/-- The spherical mean `M_u(x, r)`: the average of `u(x + rξ)` over the unit sphere `S^{n-1}`
for the surface measure `σ`, and `M_u(x, 0) = u(x)`.

In Lean: the surface measure is Mathlib's `volume.toSphere`, whose total mass is `n ω_n`.

Partial: The second form, the integral over the sphere `∂B(x, r)`, is left out. -/
@[book "def:plp-spherical-mean"]
noncomputable def plpSphericalMean (u : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  if r = 0 then u x else ⨍ ξ, u (x + r • (ξ : E)) ∂(volume : Measure E).toSphere

/-- A subharmonic function on `U`: a function continuous on `U` such that each `x ∈ U` has a
radius `r_x > 0` with `B̄(x, r_x) ⊆ U` and `v(x) ≤ M_v(x, r)` for `0 < r ≤ r_x`.

In Lean: a superharmonic function `v` is one with `PlpSubharmonic (-v) U`. -/
@[book "def:plp-subharmonic"]
def PlpSubharmonic (v : E → ℝ) (U : Set E) : Prop :=
  ContinuousOn v U ∧ ∀ x ∈ U, ∃ rx > 0, closedBall x rx ⊆ U ∧
    ∀ r, 0 < r → r ≤ rx → v x ≤ plpSphericalMean v x r

omit [MeasureSpace E] [BorelSpace E] in
/-- The Neumann problem `-Δu = f` on `U`, `∂_ν u = h` on `∂U`: `u` is of class `C²` on `U`,
`u` and its derivative extend continuously to `Ū`, and the extended derivative in the direction
`ν` is `h` on the boundary.

In Lean: the outer unit normal `ν` is given as a function.

Partial: The condition that the boundary is of class `C¹` and that `ν` is its normal is left out. -/
@[book "def:plp-neumann"]
def PlpNeumann (U : Set E) (ν : E → E) (f h u : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u U ∧ (∀ x ∈ U, -Δ u x = f x) ∧ ContinuousOn u (closure U) ∧
    ∃ Du : E → E →L[ℝ] ℝ, ContinuousOn Du (closure U) ∧ (∀ x ∈ U, fderiv ℝ u x = Du x) ∧
      ∀ z ∈ frontier U, Du z (ν z) = h z

end Space

/-! ### Harmonic functions in the plane -/

/-- The mean value property: a harmonic function is the mean of its values on each circle, if it
is harmonic on a neighbourhood of the closed disc or harmonic on the open disc and continuous on
the closed disc.

In Lean: the plane `ℂ` only, with the circle mean `circleAverage`.

Partial: The case of `ℝⁿ`, the mean over a ball and part 2, the converse, are left out. -/
theorem plp_mean_value {f : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R) :
    (HarmonicOnNhd f (closedBall c R) → circleAverage f c R = f c) ∧
      (HarmonicContOnCl f (ball c R) → circleAverage f c R = f c) := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · rw [← abs_of_pos hR] at hf
    exact hf.circleAverage_eq
  · rw [← abs_of_pos hR] at hf
    exact hf.circleAverage_eq

/-- Harmonic functions are smooth: a harmonic function on `U` has continuous derivatives of all
orders on `U`.

In Lean: the plane `ℂ` only.

Partial: The case of `ℝⁿ`, and that each partial derivative is again harmonic, are left out. -/
theorem plp_smooth {f : ℂ → ℝ} {U : Set ℂ} (hf : HarmonicOnNhd f U) : ContDiffOn ℝ ∞ f U :=
  fun x hx => (HarmonicAt.analyticAt (hf x hx)).contDiffAt.contDiffWithinAt

/-- Harmonic functions are analytic: at each point of `U` a harmonic function is the sum of a
convergent power series.

In Lean: the plane `ℂ` only, as `AnalyticAt ℝ f x`.

Partial: The case of `ℝⁿ`, the radius `r / (2 e n^{3/2})` and the form of the Taylor series are left
out. -/
theorem plp_analytic {f : ℂ → ℝ} {U : Set ℂ} (hf : HarmonicOnNhd f U) {x : ℂ} (hx : x ∈ U) :
    AnalyticAt ℝ f x :=
  HarmonicAt.analyticAt (hf x hx)

/-- Liouville's theorem: a bounded harmonic function on the whole space is constant.

In Lean: the plane `ℂ` only.

Partial: The case of `ℝⁿ`, and part 2 on harmonic functions of polynomial growth, are left out. -/
theorem plp_liouville {f : ℂ → ℝ} (hf : HarmonicOnNhd f univ)
    (hb : Bornology.IsBounded (range f)) :
    ∃ C, ∀ z, f z = C :=
  ⟨f 0, fun z => bounded_harmonic_on_complex_plane_is_constant f hf hb z 0⟩

/-! ### The five-point scheme -/

/-- The grid points `(i, j)` with `0 ≤ i, j ≤ N`. -/
def plpGrid (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (N + 1) ×ˢ Finset.range (N + 1)

/-- The five-point Laplacian `Δ_h W` with the mesh `h` at the grid point `p`. -/
noncomputable def plpDiscreteLaplacian (h : ℝ) (W : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  (W (p.1 + 1, p.2) + W (p.1 - 1, p.2) + W (p.1, p.2 + 1) + W (p.1, p.2 - 1) - 4 * W p) / h ^ 2

/-- The discrete maximum principle: if `Δ_h W ≥ 0` at all interior points, then the maximum of
`W` over the interior points and the boundary points is attained at a boundary point.

In Lean: the square grid with the points `(i, j)`, `0 ≤ i, j ≤ N`, with `N ≥ 2`. The interior
points are those with `0 < i, j < N`. The boundary points are the other grid points, except the
four corners, where both `i` and `j` are `0` or `N`. -/
@[book "lem:plp-discrete-maximum"]
theorem plp_discrete_maximum (N : ℕ) (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h) (W : ℕ × ℕ → ℝ)
    (hW : ∀ i j, 0 < i → i < N → 0 < j → j < N → 0 ≤ plpDiscreteLaplacian h W (i, j)) :
    ∃ b ∈ plpGrid N, (b.1 = 0 ∨ b.1 = N ∨ b.2 = 0 ∨ b.2 = N) ∧
      ¬((b.1 = 0 ∨ b.1 = N) ∧ (b.2 = 0 ∨ b.2 = N)) ∧
      ∀ p ∈ plpGrid N, ¬((p.1 = 0 ∨ p.1 = N) ∧ (p.2 = 0 ∨ p.2 = N)) → W p ≤ W b := by
  classical
  have hG : ∀ p : ℕ × ℕ, p ∈ plpGrid N ↔ p.1 ≤ N ∧ p.2 ≤ N := by
    intro p
    simp only [plpGrid, Finset.mem_product, Finset.mem_range]
    omega
  set S := (plpGrid N).filter
    (fun p : ℕ × ℕ => ¬((p.1 = 0 ∨ p.1 = N) ∧ (p.2 = 0 ∨ p.2 = N))) with hSdef
  have hS : ∀ p : ℕ × ℕ, p ∈ S ↔
      (p.1 ≤ N ∧ p.2 ≤ N) ∧ ¬((p.1 = 0 ∨ p.1 = N) ∧ (p.2 = 0 ∨ p.2 = N)) := by
    intro p
    simp only [hSdef, plpGrid, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  obtain ⟨p0, hp0, hmax⟩ := S.exists_max_image W ⟨(1, 0), (hS _).2 (by simp only; omega)⟩
  obtain ⟨⟨i, j⟩, hbM, hb⟩ := (S.filter (fun p => W p = W p0)).exists_max_image
    Prod.fst ⟨p0, Finset.mem_filter.2 ⟨hp0, rfl⟩⟩
  obtain ⟨hbS, hbW⟩ := Finset.mem_filter.1 hbM
  have hbS' := (hS _).1 hbS
  simp only at hbS'
  refine ⟨(i, j), (hG _).2 hbS'.1, ?_, hbS'.2, fun p hp hpc =>
    (hmax p ((hS p).2 ⟨(hG p).1 hp, hpc⟩)).trans_eq hbW.symm⟩
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  have hbN := hbS'.1
  have H := hW i j (Nat.pos_of_ne_zero h1) (lt_of_le_of_ne hbN.1 h2)
    (Nat.pos_of_ne_zero h3) (lt_of_le_of_ne hbN.2 h4)
  simp only [plpDiscreteLaplacian] at H
  rw [le_div_iff₀ (by positivity), zero_mul] at H
  have e1 := hmax (i + 1, j) ((hS _).2 (by simp only; omega))
  have e2 := hmax (i - 1, j) ((hS _).2 (by simp only; omega))
  have e3 := hmax (i, j + 1) ((hS _).2 (by simp only; omega))
  have e4 := hmax (i, j - 1) ((hS _).2 (by simp only; omega))
  have hnext : (i + 1, j) ∈ S.filter (fun p => W p = W p0) :=
    Finset.mem_filter.2 ⟨(hS _).2 (by simp only; omega),
      le_antisymm e1 (by linarith)⟩
  exact absurd (hb _ hnext) (Nat.not_succ_le_self i)

end Math3.N9
