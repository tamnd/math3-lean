/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.PontryaginDual
import Math3.Core

/-!
# N8 Chapter 10: Locally compact abelian groups

The statements of Chapter 10 of N8 Fourier Analysis. An abelian group `G` is written additively,
as in the book. Mathlib's Pontryagin dual `PontryaginDual A` is the group of continuous
homomorphisms from a multiplicative monoid `A` to the circle, with the compact-open topology, so
the dual of `G` is `PontryaginDual (Multiplicative G)`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open MeasureTheory
open scoped ComplexConjugate ComplexOrder

/-! ### LCA groups and their characters -/

/-- A locally compact abelian group: an abelian topological group whose topology is Hausdorff and
locally compact. -/
@[book "def:pont-lca"]
def PontLCA (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop :=
  IsTopologicalAddGroup G ∧ T2Space G ∧ LocallyCompactSpace G

/-- A character of `G`: a continuous map `χ : G → 𝕋` with `χ(x + y) = χ(x) χ(y)`. -/
@[book "def:pont-character"]
def PontCharacter {G : Type*} [AddCommGroup G] [TopologicalSpace G] (χ : G → Circle) : Prop :=
  Continuous χ ∧ ∀ x y, χ (x + y) = χ x * χ y

/-- The Pontryagin dual `Ĝ`: the characters of `G` with the compact-open topology, Mathlib's
`PontryaginDual (Multiplicative G)`. -/
@[book "def:pont-dual"]
abbrev PontDual (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Type _ :=
  PontryaginDual (Multiplicative G)

/-- The elements of `PontDual G` are characters of `G`. -/
theorem pont_dual_character {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontDual G) : PontCharacter fun x : G => χ (Multiplicative.ofAdd x) :=
  ⟨(map_continuous χ).comp continuous_ofAdd, fun x y => by simp only [ofAdd_add, map_mul]⟩

/-- Compact and discrete groups: the dual of a compact group is discrete, and the dual of a
discrete group is compact. -/
@[book "thm:pont-compact-discrete"]
theorem pont_compact_discrete (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    (CompactSpace G → DiscreteTopology (PontDual G)) ∧
      (DiscreteTopology G → CompactSpace (PontDual G)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : CompactSpace (Multiplicative G) := h
    infer_instance
  · have : DiscreteTopology (Multiplicative G) := h
    infer_instance

/-! ### The Fourier transform -/

/-- The Fourier transform `f̂(χ) = ∫ f(x) conj(χ(x)) dx` on `G`, for a measure `μ` on `G`, which
is the Haar measure in the book. -/
@[book "def:pont-fourier"]
noncomputable def pontFourier {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) (f : G → ℂ) (χ : PontDual G) : ℂ :=
  ∫ x, f x * conj ((χ (Multiplicative.ofAdd x) : Circle) : ℂ) ∂μ

/-- The bound `|f̂(χ)| ≤ ‖f‖₁`. The continuity of `f̂` and its vanishing at infinity are not
stated. -/
@[book "prop:pont-riemann-lebesgue"]
theorem pont_riemann_lebesgue {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) (f : G → ℂ) (χ : PontDual G) :
    ‖pontFourier μ f χ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (ae_of_all _ fun x => ?_)))
  simp

/-- A positive definite function on an abelian group: `∑_{j,k} φ(x_j - x_k) z_j conj(z_k) ≥ 0`
for all points `x_j` and all complex numbers `z_j`. -/
@[book "def:pont-positive-definite"]
def PontPositiveDefinite {G : Type*} [AddCommGroup G] (φ : G → ℂ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → G) (z : Fin m → ℂ),
    0 ≤ ∑ j, ∑ k, φ (x j - x k) * z j * conj (z k)

end Math3.N8
