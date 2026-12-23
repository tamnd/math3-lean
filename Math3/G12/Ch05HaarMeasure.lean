/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Math3.Core

/-!
# G12 Lie Groups, Chapter 5: Haar measure

Left Haar measures, their uniqueness up to a positive factor, the modular function and compact
Lie algebras. The statements are for a locally compact group, which includes each Lie group.

Not stated here: the measure of a nowhere vanishing form, the Haar measure of a form, the
modular function and the adjoint representation, the unimodular semisimple, nilpotent and
discrete groups, the Haar measure in coordinates of the first kind, integrals over cosets and
invariant measures on quotients, the invariant scalar product and complete reducibility, compact
groups of matrices, the theorem on compact Lie algebras and the Gram-Schmidt process on normal
entries. The handbook gives the reasons. The Lean exercise of the chapter, on the measure
`dx/x`, is in `Math3.Exercises.G12.Ch05HaarMeasure`.
-/

namespace Math3.G12

open MeasureTheory Measure Set
open scoped NNReal ENNReal

section Haar

variable {G : Type*} [TopologicalSpace G] [Group G] [MeasurableSpace G]

/-- **Definition (left and right Haar measure).** A left Haar measure on `G` is a Radon measure
`μ ≠ 0` on `G` with `μ(gA) = μ(A)` for all `g ∈ G` and all Borel sets `A`. A right Haar measure
has `μ(Ag) = μ(A)` instead.

In Lean: a Radon measure is a regular measure that is finite on compact sets. The right Haar
measure is `IsRightHaar` below. -/
@[book "def:lhaa-left-haar"]
def IsLeftHaar (μ : Measure G) : Prop :=
  μ ≠ 0 ∧ IsFiniteMeasureOnCompacts μ ∧ μ.Regular ∧ μ.IsMulLeftInvariant

/-- A right Haar measure: a regular measure `μ ≠ 0`, finite on compact sets, with
`μ(Ag) = μ(A)`. -/
def IsRightHaar (μ : Measure G) : Prop :=
  μ ≠ 0 ∧ IsFiniteMeasureOnCompacts μ ∧ μ.Regular ∧ μ.IsMulRightInvariant

/-- A left Haar measure in the sense of `IsLeftHaar` is a Haar measure of Mathlib. -/
theorem IsLeftHaar.isHaarMeasure [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G}
    (h : IsLeftHaar μ) : IsHaarMeasure μ := by
  obtain ⟨h0, hc, hr, hl⟩ := h
  have : NeZero μ := ⟨h0⟩
  exact { }

/-- **Theorem (Haar measure of a Lie group), parts 2 and 3.** If `μ` and `ν` are left Haar
measures on `G`, then `ν = cμ` with a number `c > 0`. A left Haar measure is positive on
nonempty open sets. It has a finite total mass exactly if `G` is compact.

In Lean: for a locally compact group. The factor is Mathlib's `haarScalarFactor ν μ`, and the
uniqueness is `isMulLeftInvariant_eq_smul_of_regular`.

Partial: Part 1, the Haar measure `|ω|` of a left-invariant form `ω`, is not stated. -/
@[book "thm:lhaa-haar"]
theorem lhaa_haar [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] :
    (∀ μ ν : Measure G, IsLeftHaar μ → IsLeftHaar ν → ∃ c : ℝ≥0, 0 < c ∧ ν = c • μ) ∧
    ∀ μ : Measure G, IsLeftHaar μ →
      (∀ U : Set G, IsOpen U → U.Nonempty → 0 < μ U) ∧ (μ univ < ∞ ↔ CompactSpace G) := by
  refine ⟨fun μ ν hμ hν => ?_, fun μ hμ => ?_⟩
  · have := hμ.isHaarMeasure
    have := hν.isHaarMeasure
    have := hμ.2.2.1
    have := hν.2.2.1
    exact ⟨haarScalarFactor ν μ, haarScalarFactor_pos_of_isHaarMeasure ν μ,
      isMulLeftInvariant_eq_smul_of_regular ν μ⟩
  · have := hμ.isHaarMeasure
    refine ⟨fun U hU hne => hU.measure_pos μ hne, fun hfin => ?_, fun hc => ?_⟩
    · by_contra hnc
      have : NoncompactSpace G := not_compactSpace_iff.mp hnc
      exact (measure_univ_of_isMulLeftInvariant μ ▸ hfin).ne rfl
    · exact isCompact_univ.measure_lt_top

end Haar

section Modular

variable (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- **Definition (modular function).** The modular function of a Lie group `G` is the function
`Δ_G : G → (0, ∞)` with `μ_G(Ag) = Δ_G(g) μ_G(A)` for all Borel sets `A`. The group `G` is a
unimodular group if `Δ_G = 1`, that is, if `μ_G` is also a right Haar measure.

In Lean: for a locally compact group, with values in `ℝ≥0`. Mathlib's `modularCharacter g` is
`μ(A g⁻¹) / μ(A)`, so `Δ_G(g)` is `modularCharacter g⁻¹`. The rule `μ(Ag) = Δ_G(g) μ(A)` is
`measure_mul_right_eq` below, and its values are positive by `modularFunction_pos`. The
unimodular groups are `IsUnimodular` below. -/
@[book "def:lhaa-modular"]
noncomputable def modularFunction (g : G) : ℝ≥0 :=
  modularCharacter g⁻¹

/-- The group `G` is unimodular if its modular function is `1`. -/
def IsUnimodular : Prop :=
  ∀ g : G, modularFunction G g = 1

variable {G}

/-- The values of the modular function are positive. -/
theorem modularFunction_pos (g : G) : 0 < modularFunction G g :=
  modularCharacterFun_pos g⁻¹

/-- The rule `μ(Ag) = Δ_G(g) μ(A)` of the modular function, with `Ag` written as the preimage of
`A` under `x ↦ x g⁻¹`. -/
theorem measure_mul_right_eq [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [InnerRegular μ] (g : G) {A : Set G} (hA : MeasurableSet A) :
    μ ((· * g⁻¹) ⁻¹' A) = modularFunction G g * μ A := by
  rw [← map_apply (measurable_mul_const g⁻¹) hA, map_right_mul_eq_modularCharacterFun_smul μ g⁻¹]
  rfl

/-- **Proposition (four classes of unimodular groups), part 1.** A Lie group `G` is unimodular
if `G` is compact.

In Lean: for a compact group. The total mass `μ(G)` is finite and positive, and
`μ(G g) = Δ_G(g) μ(G)`.

Partial: The semisimple, the connected nilpotent and the discrete groups are not stated. -/
@[book "prop:lhaa-unimodular"]
theorem lhaa_unimodular [CompactSpace G] : IsUnimodular G := by
  intro g
  borelize G
  have h := measure_mul_right_eq (haar : Measure G) g MeasurableSet.univ
  rw [preimage_univ] at h
  have h0 : (haar : Measure G) univ ≠ 0 := (measure_pos_of_nonempty_interior _ (by simp)).ne'
  have h1 : (haar : Measure G) univ ≠ ∞ := (isCompact_univ.measure_lt_top).ne
  have h2 : ((modularFunction G g : ℝ≥0∞)) = 1 := (ENNReal.mul_eq_right h0 h1).mp h.symm
  exact_mod_cast h2

end Modular

/-- **Definition (compact Lie algebra).** A real Lie algebra `𝔤` of finite dimension is a compact
Lie algebra if it has a scalar product with `⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩` for all `X, Y, Z`.

In Lean: the scalar product is a symmetric bilinear form `B` with `B(x, x) > 0` for `x ≠ 0`. -/
@[book "def:lhaa-compact-algebra"]
def IsCompactLieAlgebra (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  FiniteDimensional ℝ L ∧ ∃ B : LinearMap.BilinForm ℝ L, B.IsSymm ∧ (∀ x : L, x ≠ 0 → 0 < B x x) ∧
    ∀ X Y Z : L, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆

end Math3.G12
