/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Math3.Core
import Math3.N7.Ch03BoundedOperators
import Math3.N7.Ch08Spectrum

/-!
# N7 Chapter 11: Banach algebras and Gelfand theory

The statements of Chapter 11 of N7 Functional Analysis. The scalars are complex. A Banach algebra
is a type with the classes `NormedRing`, `NormedAlgebra ℂ`, `CompleteSpace` and `NormOneClass` of
Mathlib, and a C*-algebra has the class `CStarAlgebra`. The algebra `ℓ¹(G)` with the convolution is
not in Mathlib, so this file constructs it.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.N7

open Filter Topology Set WeakDual
open scoped ENNReal NNReal InnerProductSpace InnerProduct ComplexConjugate

universe u v

/-! ### Banach algebras -/

section BanachAlgebra

/-- A **Banach algebra** with unit is a complex Banach space `A` with a product that is associative
and bilinear and satisfies `‖a b‖ ≤ ‖a‖ ‖b‖`, and with an element `1` that satisfies
`1 a = a 1 = a` and `‖1‖ = 1`.

In Lean: the product, the unit and the inequality `‖a b‖ ≤ ‖a‖ ‖b‖` are in the classes `NormedRing`
and `NormedAlgebra ℂ` of Mathlib. This property adds that `A` is complete and that `‖1‖ = 1`. The
algebra is commutative if it has the class `NormedCommRing`. -/
@[book "def:gelf-banach-algebra"]
structure GelfBanachAlgebra (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] : Prop where
  /-- The space is complete. -/
  complete : CompleteSpace A
  /-- The unit has the norm `1`. -/
  norm_one : ‖(1 : A)‖ = 1

/-- The product of a Banach algebra is bilinear and associative, and the norm of a product is at
most the product of the norms. -/
theorem gelf_algebra_laws {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] (a b c : A) (z : ℂ) :
    (a * b) * c = a * (b * c) ∧ (a + b) * c = a * c + b * c ∧ a * (b + c) = a * b + a * c ∧
      (z • a) * b = z • (a * b) ∧ a * (z • b) = z • (a * b) ∧ 1 * a = a ∧ a * 1 = a ∧
      ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  ⟨mul_assoc a b c, add_mul a b c, mul_add a b c, smul_mul_assoc z a b, mul_smul_comm z a b,
    one_mul a, mul_one a, norm_mul_le a b⟩

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℂ A] in
/-- **Proposition (the invertible elements form an open set).**

1. If `‖a‖ < 1`, then `1 - a` is invertible, its inverse is `∑ aⁿ`, and the norm of the inverse is
   at most `1 / (1 - ‖a‖)`.
2. Let `a` be invertible and `‖b - a‖ < 1 / ‖a⁻¹‖`. Then `b` is invertible. So the set of the
   invertible elements is open.
3. In part 2, let `q = ‖a⁻¹‖ ‖b - a‖`. Then `‖b⁻¹ - a⁻¹‖ ≤ ‖a⁻¹‖ q / (1 - q)`. So the map
   `a ↦ a⁻¹` is continuous on the set of the invertible elements.

In Lean: the invertible elements are the units `Aˣ`, and `Ring.inverse a` is the inverse of a unit
`a`. -/
@[book "prop:gelf-units-open"]
theorem gelf_units_open :
    (∀ a : A, ‖a‖ < 1 → ∃ b, (1 - a) * b = 1 ∧ b * (1 - a) = 1 ∧ HasSum (fun n : ℕ => a ^ n) b ∧
      ‖b‖ ≤ 1 / (1 - ‖a‖)) ∧
    (∀ (a : Aˣ) (b : A), ‖b - a‖ < 1 / ‖(↑a⁻¹ : A)‖ → IsUnit b) ∧
    IsOpen {a : A | IsUnit a} ∧
    (∀ a b : Aˣ, ‖(↑a⁻¹ : A)‖ * ‖(b : A) - a‖ < 1 → ‖(↑b⁻¹ : A) - ↑a⁻¹‖ ≤
      ‖(↑a⁻¹ : A)‖ * (‖(↑a⁻¹ : A)‖ * ‖(b : A) - a‖) / (1 - ‖(↑a⁻¹ : A)‖ * ‖(b : A) - a‖)) ∧
    ContinuousOn Ring.inverse {a : A | IsUnit a} := by
  refine ⟨fun a ha => ?_, fun a b hab => ?_, Units.isOpen, fun a b hab => ?_, ?_⟩
  · refine ⟨∑' n : ℕ, a ^ n, (Units.oneSub a ha).mul_inv, (Units.oneSub a ha).inv_mul,
      (summable_geometric_of_norm_lt_one ha).hasSum, ?_⟩
    refine (tsum_geometric_le_of_norm_lt_one a ha).trans (le_of_eq ?_)
    rw [norm_one, sub_self, zero_add, one_div]
  · rw [one_div] at hab
    exact ⟨a.ofNearby b hab, rfl⟩
  · set p := ‖(↑a⁻¹ : A)‖ with hp
    set d := ‖(b : A) - a‖ with hd
    have h1 : (↑b⁻¹ : A) - ↑a⁻¹ = -(↑b⁻¹ * ((b : A) - a) * ↑a⁻¹) := by
      rw [mul_sub, Units.inv_mul, sub_mul, one_mul, mul_assoc, Units.mul_inv, mul_one, neg_sub]
    have h2 : ‖(↑b⁻¹ : A) - ↑a⁻¹‖ ≤ ‖(↑b⁻¹ : A)‖ * (p * d) := by
      rw [h1, norm_neg]
      calc ‖(↑b⁻¹ : A) * ((b : A) - a) * ↑a⁻¹‖ ≤ ‖(↑b⁻¹ : A)‖ * d * p :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖(↑b⁻¹ : A)‖ * (p * d) := by ring
    have h3 : ‖(↑b⁻¹ : A)‖ ≤ p + ‖(↑b⁻¹ : A) - ↑a⁻¹‖ := by
      have h4 := norm_add_le (↑a⁻¹ : A) ((↑b⁻¹ : A) - ↑a⁻¹)
      rwa [add_sub_cancel] at h4
    have h4 : 0 < 1 - p * d := sub_pos.mpr hab
    have h5 : 0 ≤ p * d := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h6 : ‖(↑b⁻¹ : A)‖ * (1 - p * d) ≤ p := by nlinarith
    rw [le_div_iff₀ h4]
    calc ‖(↑b⁻¹ : A) - ↑a⁻¹‖ * (1 - p * d)
        ≤ ‖(↑b⁻¹ : A)‖ * (p * d) * (1 - p * d) := mul_le_mul_of_nonneg_right h2 h4.le
      _ = ‖(↑b⁻¹ : A)‖ * (1 - p * d) * (p * d) := by ring
      _ ≤ p * (p * d) := mul_le_mul_of_nonneg_right h6 h5
  · rintro _ ⟨a, rfl⟩
    exact (NormedRing.inverse_continuousAt a).continuousWithinAt

/-- **Proposition (the spectrum is compact and not empty).** For each `a ∈ A`, `σ(a)` is a compact
and nonempty subset of the disc `|z| ≤ ‖a‖`. -/
@[book "prop:gelf-spectrum"]
theorem gelf_spectrum (a : A) : IsCompact (spectrum ℂ a) ∧ (spectrum ℂ a).Nonempty ∧
    ∀ z ∈ spectrum ℂ a, ‖z‖ ≤ ‖a‖ :=
  have : Nontrivial A := NormOneClass.nontrivial
  ⟨spectrum.isCompact a, spectrum.nonempty a, fun _ hz => spectrum.norm_le_norm_of_mem hz⟩

/-- The **spectral radius** `r(a)`, which is the maximum of `|z|` for `z ∈ σ(a)`. -/
noncomputable def gelfRadius (a : A) : ℝ := (spectralRadius ℂ a).toReal

omit [NormOneClass A] in
private theorem gelf_radius_top (a : A) : spectralRadius ℂ a ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm a)

/-- The spectral radius is the maximum of `|z|` on the spectrum. -/
theorem gelf_radius_max (a : A) : (∃ z ∈ spectrum ℂ a, ‖z‖ = gelfRadius a) ∧
    ∀ z ∈ spectrum ℂ a, ‖z‖ ≤ gelfRadius a := by
  have : Nontrivial A := NormOneClass.nontrivial
  constructor
  · obtain ⟨z, hz, h⟩ := spectrum.exists_nnNorm_eq_spectralRadius a
    refine ⟨z, hz, ?_⟩
    rw [gelfRadius, ← h]
    rfl
  · intro z hz
    have h : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le z hz le_rfl
    exact ENNReal.toReal_mono (gelf_radius_top a) h

/-- **Proposition (Gelfand's formula).** For each `a ∈ A`, `r(a)` is the limit of `‖aⁿ‖^(1/n)` and
also the infimum of these numbers for `n ≥ 1`. -/
@[book "prop:gelf-radius"]
theorem gelf_radius (a : A) :
    Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 (gelfRadius a)) ∧
    IsGLB ((fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) '' Ici 1) (gelfRadius a) := by
  have h1 : Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 (gelfRadius a)) := by
    refine ((ENNReal.tendsto_toReal (gelf_radius_top a)).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a)).congr fun n => ?_
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨h1, ?_, fun c hc => ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    obtain ⟨z, hz, h2⟩ := (gelf_radius_max a).1
    have h3 := spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow a n hz)
    rw [norm_pow] at h3
    rw [← h2]
    calc ‖z‖ = (‖z‖ ^ n) ^ (1 / n : ℝ) := by
          rw [one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hn0]
      _ ≤ ‖a ^ n‖ ^ (1 / n : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h3 (by positivity)
  · refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hc ⟨n, hn, rfl⟩

/-- **Theorem (Gelfand-Mazur).** Let `A` be a Banach algebra with unit in which each nonzero element
is invertible. Then `A` is the set of the `z 1` with `z ∈ ℂ`. -/
@[book "thm:gelf-mazur"]
theorem gelf_mazur (h : ∀ a : A, a ≠ 0 → IsUnit a) (a : A) : ∃ z : ℂ, a = z • (1 : A) := by
  obtain ⟨z, hz⟩ := (gelf_spectrum a).2.1
  refine ⟨z, ?_⟩
  by_contra h1
  refine hz (h _ fun h2 => h1 ?_)
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (sub_eq_zero.mp h2).symm

end BanachAlgebra

/-! ### Characters -/

section Character

/-- A **character** of `A` is a linear map `φ : A → ℂ`, not identically `0`, with
`φ(a b) = φ(a) φ(b)` for all `a, b ∈ A`. -/
@[book "def:gelf-character"]
structure GelfCharacter {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] (φ : A →ₗ[ℂ] ℂ) :
    Prop where
  /-- The map is not zero. -/
  ne_zero : φ ≠ 0
  /-- The map is multiplicative. -/
  map_mul : ∀ a b, φ (a * b) = φ a * φ b

/-- A character has the value `1` at the unit. -/
theorem GelfCharacter.map_one {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (h : GelfCharacter φ) : φ 1 = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 0 := by
    by_contra h1
    exact h.ne_zero (LinearMap.ext fun a => not_not.mp fun h2 => h1 ⟨a, h2⟩)
  have h1 := h.map_mul 1 a
  rw [one_mul] at h1
  exact (mul_eq_right₀ ha).mp h1.symm

/-- A character as a homomorphism of algebras. -/
private noncomputable def gelfHom {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (h : GelfCharacter φ) : A →ₐ[ℂ] ℂ := AlgHom.ofLinearMap φ h.map_one h.map_mul

variable {A : Type u} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- **Lemma (characters have norm 1).** Let `φ` be a character of `A`. Then `φ(1) = 1`,
`φ(a) ∈ σ(a)` for each `a ∈ A`, and `φ` is bounded with `‖φ‖ = 1`.

In Lean: the last part says that `φ` is a bounded linear map `f` with `‖f‖ = 1`. -/
@[book "lem:gelf-character-norm"]
theorem gelf_character_norm {φ : A →ₗ[ℂ] ℂ} (h : GelfCharacter φ) :
    φ 1 = 1 ∧ (∀ a, φ a ∈ spectrum ℂ a) ∧ ∃ f : A →L[ℂ] ℂ, (∀ a, f a = φ a) ∧ ‖f‖ = 1 :=
  ⟨h.map_one, fun a => AlgHom.apply_mem_spectrum (gelfHom h) a,
    (gelfHom h).toContinuousLinearMap, fun _ => rfl, AlgHom.toContinuousLinearMap_norm _⟩

variable (A) in
/-- The **character space** `Δ(A)` of `A` is the set of the characters of `A`, with the weak-star
topology of `A*`.

In Lean: this is the set `WeakDual.characterSpace ℂ A` of Mathlib. `gelf_character_iff` shows that
its elements are the characters. -/
@[book "def:gelf-character-space"]
abbrev GelfCharacterSpace : Type u := characterSpace ℂ A

omit [NormOneClass A] in
/-- The elements of the character space are the characters. -/
theorem gelf_character_iff (φ : A →ₗ[ℂ] ℂ) :
    GelfCharacter φ ↔ ∃ f : GelfCharacterSpace A, ∀ a, f a = φ a := by
  constructor
  · intro h
    exact ⟨CharacterSpace.equivAlgHom.symm (gelfHom h), fun a => rfl⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun h => ?_, fun a b => ?_⟩
    · have h1 := hf 1
      rw [map_one, h, LinearMap.zero_apply] at h1
      exact one_ne_zero h1
    · rw [← hf, ← hf, ← hf, map_mul]

omit [NormOneClass A] in
/-- **Proposition (characters and maximal ideals).**

1. The map `φ ↦ ker φ` is a bijection from the characters of `A` onto the maximal ideals of `A`.
2. Each proper ideal of `A` lies in a maximal ideal. So `a ∈ A` is invertible if and only if
   `φ(a) ≠ 0` for each character `φ`. -/
@[book "prop:gelf-maximal"]
theorem gelf_maximal :
    Function.Bijective (fun φ : GelfCharacterSpace A =>
      (⟨RingHom.ker φ, inferInstance⟩ : {I : Ideal A // I.IsMaximal})) ∧
    (∀ I : Ideal A, I ≠ ⊤ → ∃ M : Ideal A, M.IsMaximal ∧ I ≤ M) ∧
    ∀ a : A, IsUnit a ↔ ∀ φ : GelfCharacterSpace A, φ a ≠ 0 := by
  refine ⟨⟨fun φ ψ h => CharacterSpace.ext_ker (congrArg Subtype.val h), fun ⟨I, hI⟩ => ?_⟩,
    fun I hI => I.exists_le_maximal hI, fun a => ⟨fun ha φ => (ha.map φ).ne_zero, fun h => ?_⟩⟩
  · refine ⟨I.toCharacterSpace,
      Subtype.ext (hI.eq_of_le (RingHom.ker_ne_top _) fun a ha => ?_).symm⟩
    exact I.toCharacterSpace_apply_eq_zero_of_mem ha
  · by_contra ha
    obtain ⟨φ, hφ⟩ := CharacterSpace.exists_apply_eq_zero ha
    exact h φ hφ

/-- **Theorem (the character space is compact).** The character space `Δ(A)` is a nonempty compact
Hausdorff space. -/
@[book "thm:gelf-compact-space"]
theorem gelf_compact_space : Nonempty (GelfCharacterSpace A) ∧ CompactSpace (GelfCharacterSpace A) ∧
    T2Space (GelfCharacterSpace A) := by
  have : Nontrivial A := NormOneClass.nontrivial
  obtain ⟨φ, -⟩ := CharacterSpace.exists_apply_eq_zero (not_isUnit_zero (M₀ := A))
  exact ⟨⟨φ⟩, inferInstance, inferInstance⟩

/-- **Proposition (the characters of `C(K)`).** Let `K` be a compact Hausdorff space. The characters
of `C(K)` are the evaluations `δ_s`, `s ∈ K`, and `s ↦ δ_s` is a homeomorphism of `K` onto
`Δ(C(K))`. -/
@[book "prop:gelf-ck-characters"]
theorem gelf_ck_characters {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    ∃ h : K ≃ₜ GelfCharacterSpace C(K, ℂ), ∀ s f, h s f = f s :=
  ⟨CharacterSpace.homeoEval K ℂ, fun _ _ => rfl⟩

/-! ### The Gelfand transform -/

/-- The **Gelfand transform** of `a ∈ A` is the function `â : Δ(A) → ℂ`, `â(φ) = φ(a)`. -/
@[book "def:gelf-transform"]
noncomputable def gelfHat (a : A) : GelfCharacterSpace A → ℂ := fun φ => φ a

/-- **Theorem (properties of the Gelfand transform).**

1. Each `â` is continuous on `Δ(A)`, and `a ↦ â` is a homomorphism of algebras from `A` to
   `C(Δ(A))`, with `1̂ = 1`.
2. The range of `â` is `σ(a)`.
3. `‖â‖ = r(a) ≤ ‖a‖`.
4. `a` is invertible if and only if `â` has no zero.

In Lean: the first part says that there is a homomorphism of algebras `Φ` with `Φ(a) = â`. A
homomorphism of algebras sends `1` to `1`. -/
@[book "thm:gelf-transform"]
theorem gelf_transform : ∃ Φ : A →ₐ[ℂ] C(GelfCharacterSpace A, ℂ),
    (∀ a, ⇑(Φ a) = gelfHat a) ∧ ∀ a, range (gelfHat a) = spectrum ℂ a ∧
      ‖Φ a‖ = gelfRadius a ∧ gelfRadius a ≤ ‖a‖ ∧ (IsUnit a ↔ ∀ φ, gelfHat a φ ≠ 0) := by
  have h1 : ∀ a : A, range (gelfHat a) = spectrum ℂ a := fun a => by
    ext z
    exact CharacterSpace.mem_spectrum_iff_exists.symm
  refine ⟨gelfandTransform ℂ A, fun a => rfl, fun a => ⟨h1 a, ?_, ?_, gelf_maximal.2.2 a⟩⟩
  · obtain ⟨⟨z, hz, h2⟩, h3⟩ := gelf_radius_max a
    refine le_antisymm ((ContinuousMap.norm_le _ (h2 ▸ norm_nonneg z)).mpr fun φ => h3 _ ?_) ?_
    · rw [← h1]
      exact ⟨φ, rfl⟩
    · rw [← h1] at hz
      obtain ⟨φ, rfl⟩ := hz
      rw [← h2]
      exact (gelfandTransform ℂ A a).norm_coe_le_norm φ
  · obtain ⟨⟨z, hz, h2⟩, -⟩ := gelf_radius_max a
    rw [← h2]
    exact (gelf_spectrum a).2.2 z hz

end Character

/-! ### C*-algebras -/

section CStar

/-- An involution on a Banach algebra `A` with unit is a map `a ↦ a*` with
`(a + b)* = a* + b*`, `(z a)* = conj(z) a*`, `(a b)* = b* a*` and `a** = a`. A **C*-algebra** is a
Banach algebra with unit and an involution with `‖a*‖ = ‖a‖` and `‖a* a‖ = ‖a‖²` for each `a`.

In Lean: the four rules of the involution are in the classes `StarRing` and `StarModule ℂ` of
Mathlib. The other theorems use the class `CStarAlgebra` of Mathlib. `gelf_c_star_iff` compares the
two notions. -/
@[book "def:gelf-c-star"]
structure GelfCStar (A : Type u) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A] :
    Prop where
  /-- The algebra is a Banach algebra with unit. -/
  banach : GelfBanachAlgebra A
  /-- The involution keeps the norm. -/
  norm_star : ∀ a : A, ‖star a‖ = ‖a‖
  /-- The norm of `a* a` is the square of the norm. -/
  norm_star_mul_self : ∀ a : A, ‖star a * a‖ = ‖a‖ ^ 2

/-- An algebra is a C*-algebra in the sense of the book if and only if it is complete, not zero, and
has the class `CStarRing` of Mathlib. -/
theorem gelf_c_star_iff {A : Type u} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] : GelfCStar A ↔ CompleteSpace A ∧ Nontrivial A ∧ CStarRing A := by
  constructor
  · intro h
    refine ⟨h.banach.complete, ⟨1, 0, fun h1 => ?_⟩, ⟨fun a => ?_⟩⟩
    · have h2 := h.banach.norm_one
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    · rw [h.norm_star_mul_self, sq]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, CStarRing.norm_one⟩, norm_star, fun a => by rw [CStarRing.norm_star_mul_self, sq]⟩

/-- **Proposition (self-adjoint and normal elements).** Let `A` be a C*-algebra. If `h ∈ A` is
self-adjoint, then `σ(h)` is a set of real numbers. If `a ∈ A` is normal, then `r(a) = ‖a‖`. -/
@[book "prop:gelf-self-adjoint-real"]
theorem gelf_self_adjoint_real {A : Type u} [CStarAlgebra A] [Nontrivial A] :
    (∀ h : A, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0) ∧
    ∀ a : A, IsStarNormal a → gelfRadius a = ‖a‖ := by
  refine ⟨fun h hh z hz => hh.im_eq_zero_of_mem_spectrum hz, fun a ha => ?_⟩
  rw [gelfRadius, IsStarNormal.spectralRadius_eq_nnNorm]
  rfl

/-- **Lemma (complex Stone-Weierstrass).** Let `K` be a compact Hausdorff space, and let `B` be a
self-adjoint subalgebra of the complex `C(K)` that contains the constants and separates the points
of `K`. Then `B` is dense in `C(K)`.

In Lean: a `StarSubalgebra` is self-adjoint and contains the constants. The space `K` need not be a
Hausdorff space, since this follows from the last condition. -/
@[book "lem:gelf-complex-sw"]
theorem gelf_complex_sw {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (B : StarSubalgebra ℂ C(K, ℂ)) (hB : ∀ s t, s ≠ t → ∃ f ∈ B, f s ≠ f t) :
    Dense (B : Set C(K, ℂ)) := by
  have h1 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B
    fun s t hst => by
      obtain ⟨f, hf, h2⟩ := hB s t hst
      exact ⟨f, ⟨f, hf, rfl⟩, h2⟩
  intro f
  have h2 : f ∈ B.topologicalClosure := h1 ▸ StarSubalgebra.mem_top
  exact h2

/-- **Theorem (commutative Gelfand-Naimark).** Let `A` be a commutative C*-algebra with unit. Then
the Gelfand transform `a ↦ â` is a bijection of `A` onto `C(Δ(A))` that keeps the norm, sends
products to products, and sends `a*` to the conjugate of `â`.

In Lean: `Φ` is a bijection that keeps the sums, the products, the multiples and the involution. -/
@[book "thm:gelf-naimark"]
theorem gelf_naimark {A : Type u} [CommCStarAlgebra A] :
    ∃ Φ : A ≃⋆ₐ[ℂ] C(GelfCharacterSpace A, ℂ), (∀ a, ⇑(Φ a) = gelfHat a) ∧
      (∀ a, ‖Φ a‖ = ‖a‖) ∧ (∀ a b, Φ (a * b) = Φ a * Φ b) ∧
      ∀ (a : A) (φ : GelfCharacterSpace A), gelfHat (star a) φ = conj (gelfHat a φ) :=
  ⟨gelfandStarTransform A, fun _ => rfl,
    fun a => (gelfandTransform_isometry A).norm_map_of_map_zero (map_zero _) a,
    fun a b => map_mul _ a b, fun a φ => map_star φ a⟩

end CStar

/-! ### The functional calculus -/

section Calculus

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma (the spectrum in a C*-subalgebra).** Let `B` be a closed subalgebra of `B(H)` that
contains `I` and contains `T*` with each `T ∈ B`. If `b ∈ B` has an inverse in `B(H)`, then
`b⁻¹ ∈ B`. So the spectrum of `b` in `B` is `σ(b)`. -/
@[book "lem:gelf-permanence"]
theorem gelf_permanence (B : StarSubalgebra ℂ (H →L[ℂ] H)) (hB : IsClosed (B : Set (H →L[ℂ] H)))
    (b : B) : (∀ c : H →L[ℂ] H, (b : H →L[ℂ] H) * c = 1 → c * b = 1 → c ∈ B) ∧
    spectrum ℂ b = spectrum ℂ (b : H →L[ℂ] H) := by
  have h0 := hB
  refine ⟨fun c h1 h2 => ?_, B.spectrum_eq⟩
  obtain ⟨d, hd⟩ := (B.coe_isUnit (a := b)).mp ⟨⟨b, c, h1, h2⟩, rfl⟩
  have h3 : ((↑d⁻¹ : B) : H →L[ℂ] H) * b = 1 := by
    rw [← hd]
    exact congrArg Subtype.val d.inv_mul
  have h4 : c = (↑d⁻¹ : B) := by
    rw [← one_mul c, ← h3, mul_assoc, h1, mul_one]
  rw [h4]
  exact (↑d⁻¹ : B).2

/-- The map `f ↦ f(T)` of a normal operator `T`, from `C(σ(T))` to `B(H)`. -/
noncomputable def gelfCalc (T : H →L[ℂ] H) (hT : IsStarNormal T) :
    C(spectrum ℂ T, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := cfcHom hT

/-- The rules of the functional calculus of `T` for a map `Φ` from `C(σ(T))` to `B(H)`. -/
structure GelfCalculus (T : H →L[ℂ] H) (Φ : C(spectrum ℂ T, ℂ) → H →L[ℂ] H) : Prop where
  /-- The map is additive. -/
  map_add : ∀ f g, Φ (f + g) = Φ f + Φ g
  /-- The map is homogeneous. -/
  map_smul : ∀ (z : ℂ) f, Φ (z • f) = z • Φ f
  /-- The map is multiplicative. -/
  map_mul : ∀ f g, Φ (f * g) = Φ f * Φ g
  /-- The conjugate function gives the adjoint. -/
  map_star : ∀ f, Φ (star f) = star (Φ f)
  /-- The map keeps the norm. -/
  norm_map : ∀ f, ‖Φ f‖ = ‖f‖
  /-- The function `1` gives `I`. -/
  map_one : Φ 1 = 1
  /-- The function `u(z) = z` gives `T`. -/
  map_id : Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) = T

theorem gelfCalc_calculus (T : H →L[ℂ] H) (hT : IsStarNormal T) :
    GelfCalculus T (gelfCalc T hT) :=
  ⟨map_add _, map_smul _, map_mul _, map_star _, fun f => norm_cfcHom T f hT, map_one _,
    cfcHom_id hT⟩

/-- **Theorem (continuous functional calculus).** Let `T ∈ B(H)` be normal. There is exactly one map
`f ↦ f(T)` from `C(σ(T))` to `B(H)` that is linear and multiplicative and satisfies
`conj(f)(T) = f(T)*`, `‖f(T)‖ = max |f|`, `1(T) = I` and `u(T) = T` for `u(z) = z`. Its range is
`C*(T)`. For a polynomial `p(z) = ∑ c_jk z^j conj(z)^k`, `p(T) = ∑ c_jk T^j (T*)^k`.

In Lean: the norm of `C(σ(T))` is the maximum of `|f|`. `C*(T)` is the closed star subalgebra
`StarAlgebra.elemental ℂ T`. The polynomial is a sum over a finite set `s` of pairs `(j, k)`. -/
@[book "thm:gelf-functional-calculus"]
theorem gelf_functional_calculus {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    ∃ Φ : C(spectrum ℂ T, ℂ) → H →L[ℂ] H, GelfCalculus T Φ ∧ (∀ Ψ, GelfCalculus T Ψ → Ψ = Φ) ∧
      range Φ = StarAlgebra.elemental ℂ T ∧
      ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (p : C(spectrum ℂ T, ℂ)),
        (∀ z, p z = ∑ j ∈ s, c j * ((z : ℂ) ^ j.1 * conj (z : ℂ) ^ j.2)) →
          Φ p = ∑ j ∈ s, c j • (T ^ j.1 * star T ^ j.2) := by
  have h0 := gelfCalc_calculus T hT
  refine ⟨gelfCalc T hT, h0, fun Ψ hΨ => ?_, ?_, fun s c p hp => ?_⟩
  · let F : C(spectrum ℂ T, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
      { toFun := Ψ
        map_one' := hΨ.map_one
        map_mul' := hΨ.map_mul
        map_zero' := by
          have h1 := hΨ.map_smul 0 0
          rwa [zero_smul, zero_smul] at h1
        map_add' := hΨ.map_add
        commutes' := fun z => by
          rw [Algebra.algebraMap_eq_smul_one, hΨ.map_smul, hΨ.map_one,
            Algebra.algebraMap_eq_smul_one]
        map_star' := hΨ.map_star }
    have h1 : Continuous F := (AddMonoidHomClass.isometry_of_norm F hΨ.norm_map).continuous
    have h2 := cfcHom_eq_of_continuous_of_map_id hT F h1 hΨ.map_id
    exact funext fun f => (congrArg (fun G : C(spectrum ℂ T, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) => G f) h2).symm
  · have h1 := range_cfcHom ℂ hT
    exact congrArg (fun S : StarSubalgebra ℂ (H →L[ℂ] H) => (S : Set (H →L[ℂ] H))) h1
  · let w : C(spectrum ℂ T, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
    have h1 : p = ∑ j ∈ s, c j • (w ^ j.1 * star w ^ j.2) := by
      ext z
      rw [hp, ContinuousMap.sum_apply]
      rfl
    have h2 : gelfCalc T hT w = T := h0.map_id
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_mul, map_pow, map_pow, map_star, h2]

/-- **Proposition (spectral mapping).** Let `T ∈ B(H)` be normal, and let `f ∈ C(σ(T))`. Then `f(T)`
is normal, and `σ(f(T)) = f(σ(T))`. For each `g ∈ C(f(σ(T)))`, `(g ∘ f)(T) = g(f(T))`.

In Lean: `g` is a function on the spectrum of `f(T)`, and `h` is the function `g ∘ f`. -/
@[book "prop:gelf-spectral-mapping"]
theorem gelf_spectral_mapping {T : H →L[ℂ] H} (hT : IsStarNormal T) (f : C(spectrum ℂ T, ℂ)) :
    ∃ hf : IsStarNormal (gelfCalc T hT f), spectrum ℂ (gelfCalc T hT f) = range f ∧
      ∀ (g : C(spectrum ℂ (gelfCalc T hT f), ℂ)) (h : C(spectrum ℂ T, ℂ)),
        (∀ (z : spectrum ℂ T) (hz : f z ∈ spectrum ℂ (gelfCalc T hT f)), h z = g ⟨f z, hz⟩) →
          gelfCalc T hT h = gelfCalc (gelfCalc T hT f) hf g := by
  have h1 : spectrum ℂ (gelfCalc T hT f) = range f := cfcHom_map_spectrum hT f
  refine ⟨cfcHom_predicate hT f, h1, fun g h hh => ?_⟩
  have h2 : ∀ z, f z ∈ spectrum ℂ (gelfCalc T hT f) := fun z => h1 ▸ mem_range_self z
  let f' : C(spectrum ℂ T, spectrum ℂ (gelfCalc T hT f)) :=
    ⟨fun z => ⟨f z, h2 z⟩, f.continuous.subtype_mk h2⟩
  have h3 : h = g.comp f' := ContinuousMap.ext fun z => hh z (h2 z)
  rw [h3]
  exact cfcHom_comp hT f f' (fun z => rfl) g

private theorem gelf_calc_positive {T : H →L[ℂ] H} (hT : IsStarNormal T) {r : ℂ → ℝ}
    (hr : ∀ z, 0 ≤ r z) (f : C(spectrum ℂ T, ℂ)) (hf : ∀ z, f z = (r z : ℂ)) :
    (gelfCalc T hT f).IsPositive := by
  let g : C(spectrum ℂ T, ℂ) := ⟨fun z => ((√(f z).re : ℝ) : ℂ), by fun_prop⟩
  have h1 : f = star g * g := by
    ext z
    change f z = conj ((√(f z).re : ℝ) : ℂ) * ((√(f z).re : ℝ) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, hf, Complex.ofReal_re, Real.mul_self_sqrt (hr _)]
  rw [h1, map_mul, map_star]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

private theorem gelf_positive_spectrum {T : H →L[ℂ] H} (hT : T.IsPositive) {z : ℂ}
    (hz : z ∈ spectrum ℂ T) : z = (z.re : ℂ) ∧ 0 ≤ z.re := by
  have h1 := hT.isSelfAdjoint.mem_spectrum_eq_re hz
  refine ⟨h1, spectrum_nonneg_of_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT) (𝕜 := ℝ) ?_⟩
  refine (spectrum.algebraMap_mem_iff ℂ).mp ?_
  change (z.re : ℂ) ∈ _
  rwa [← h1]

private theorem gelf_root {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃ (R : H →L[ℂ] H), R.IsPositive ∧ R * R = T ∧
      (∀ S : H →L[ℂ] H, S.IsPositive → S * S = T → S = R) ∧
      ∀ (f : C(spectrum ℂ T, ℂ)), (∀ z, f z = ((√(z : ℂ).re : ℝ) : ℂ)) →
        R = gelfCalc T hT.isSelfAdjoint.isStarNormal f := by
  have hn := hT.isSelfAdjoint.isStarNormal
  let f : C(spectrum ℂ T, ℂ) := ⟨fun z => ((√(z : ℂ).re : ℝ) : ℂ), by fun_prop⟩
  have h1 : gelfCalc T hn f * gelfCalc T hn f = T := by
    have h2 : f * f = (ContinuousMap.id ℂ).restrict (spectrum ℂ T) := by
      ext z
      have h3 := gelf_positive_spectrum hT z.2
      change ((√(z : ℂ).re : ℝ) : ℂ) * ((√(z : ℂ).re : ℝ) : ℂ) = z
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h3.2]
      exact h3.1.symm
    rw [← map_mul, h2]
    exact (gelfCalc_calculus T hn).map_id
  have h2 : (gelfCalc T hn f).IsPositive :=
    gelf_calc_positive hn (r := fun z => √z.re) (fun z => Real.sqrt_nonneg _) f fun z => rfl
  refine ⟨_, h2, h1, fun S hS h3 => ?_, fun g hg => ?_⟩
  · have h4 : CFC.sqrt T = S :=
      CFC.sqrt_unique h3 (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS)
    have h5 : CFC.sqrt T = gelfCalc T hn f :=
      CFC.sqrt_unique h1 (ContinuousLinearMap.nonneg_iff_isPositive.mpr h2)
    rw [← h4, h5]
  · rw [show f = g from ContinuousMap.ext fun z => (hg z).symm]

/-- **Proposition (square roots and polar decomposition).**

1. Let `T ∈ B(H)` be positive. There is exactly one positive `R ∈ B(H)` with `R² = T`, namely
   `R = f(T)` for `f(t) = √t`.
2. Let `T ∈ B(H)`, and let `|T|` be the positive root of `T* T`. Then `‖|T| x‖ = ‖T x‖` for each
   `x`, and `T = U |T|` for an operator `U` that keeps the norm on the closure of the range of `|T|`
   and is `0` on its orthogonal complement.
3. If `T` in part 2 has an inverse in `B(H)`, then `U = T |T|⁻¹` is unitary.

In Lean: `P` is the operator `|T|`, and part 1 shows that there is exactly one such `P`. In part 3,
`Q` is the inverse of `P`. -/
@[book "prop:gelf-square-root"]
theorem gelf_square_root :
    (∀ (T : H →L[ℂ] H) (hT : T.IsPositive), ∃ R : H →L[ℂ] H, R.IsPositive ∧ R * R = T ∧
      (∀ S : H →L[ℂ] H, S.IsPositive → S * S = T → S = R) ∧
      ∀ (f : C(spectrum ℂ T, ℂ)), (∀ z, f z = ((√(z : ℂ).re : ℝ) : ℂ)) →
        R = gelfCalc T hT.isSelfAdjoint.isStarNormal f) ∧
    ∀ T P : H →L[ℂ] H, P.IsPositive → P * P = star T * T → (∀ x, ‖P x‖ = ‖T x‖) ∧
      ∃ U : H →L[ℂ] H, U * P = T ∧ (∀ y ∈ closure (range P), ‖U y‖ = ‖y‖) ∧
        (∀ y, (∀ x, ⟪P x, y⟫_ℂ = 0) → U y = 0) ∧
        (IsUnit T → ∃ Q : H →L[ℂ] H, P * Q = 1 ∧ Q * P = 1 ∧ U = T * Q ∧
          star U * U = 1 ∧ U * star U = 1) := by
  refine ⟨fun T hT => gelf_root hT, fun T P hP hPT => ?_⟩
  have hPs : star P = P := hP.isSelfAdjoint
  have hn : ∀ x, ‖P x‖ = ‖T x‖ := fun x => by
    have h1 : ∀ S : H →L[ℂ] H, ⟪x, (star S * S) x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := fun S => by
      have h2 := ContinuousLinearMap.adjoint_inner_right S x (S x)
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (S x)
      refine h2.trans (h3.trans ?_)
      rw [Complex.ofReal_pow]
      rfl
    have h2 := h1 P
    rw [hPs, hPT, h1 T] at h2
    have h3 : ‖T x‖ ^ 2 = ‖P x‖ ^ 2 := by exact_mod_cast h2
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3).symm
  refine ⟨hn, ?_⟩
  let E : Submodule ℂ H := P.range.topologicalClosure
  have hE : IsClosed (E : Set H) := P.range.isClosed_topologicalClosure
  have hEc : CompleteSpace E := hE.completeSpace_coe
  have hPE : ∀ x, P x ∈ E := fun x => P.range.le_topologicalClosure ⟨x, rfl⟩
  let e : H →ₗ[ℂ] E := (P : H →ₗ[ℂ] H).codRestrict E hPE
  have he : DenseRange e := by
    rintro ⟨y, hy⟩
    refine closure_subtype.mpr ?_
    have h1 : ((↑) : E → H) '' range e = range P := by
      rw [← range_comp]
      rfl
    rw [h1]
    exact hy
  have hb : ∃ C, ∀ x, ‖(T : H →ₗ[ℂ] H) x‖ ≤ C * ‖e x‖ :=
    ⟨1, fun x => by rw [one_mul]; exact (hn x).ge⟩
  let V : E →L[ℂ] H := (T : H →ₗ[ℂ] H).extendOfNorm e
  have hV : ∀ x, V (e x) = T x := fun x => LinearMap.extendOfNorm_eq he hb x
  have hVn : ∀ y, ‖V y‖ = ‖y‖ := fun y => by
    refine isClosed_property (p := fun y => ‖V y‖ = ‖y‖) he
      (isClosed_eq V.continuous.norm continuous_norm) (fun x => ?_) y
    rw [hV]
    exact (hn x).symm
  let U : H →L[ℂ] H := V ∘L E.orthogonalProjectionOnto
  have hU : ∀ y (hy : y ∈ E), U y = V ⟨y, hy⟩ := fun y hy =>
    congrArg V (E.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩)
  have hUP : U * P = T := ContinuousLinearMap.ext fun x => (hU _ (hPE x)).trans (hV x)
  refine ⟨U, hUP, fun y hy => ?_, fun y hy => ?_, fun hT => ?_⟩
  · rw [hU y hy, hVn]
    rfl
  · have h1 : y ∈ Eᗮ := by
      rw [Submodule.orthogonal_closure]
      rintro _ ⟨x, rfl⟩
      exact hy x
    change V (E.orthogonalProjectionOnto y) = 0
    rw [E.orthogonalProjectionOnto_apply_of_mem_orthogonal h1, map_zero]
  · have h1 : IsUnit (P * P) := by
      rw [hPT]
      exact hT.star.mul hT
    obtain ⟨p, hp⟩ := isUnit_mul_self_iff.mp h1
    have h2 : P * ↑p⁻¹ = 1 := by rw [← hp, Units.mul_inv]
    have h3 : (↑p⁻¹ : H →L[ℂ] H) * P = 1 := by rw [← hp, Units.inv_mul]
    have h4 : U = T * ↑p⁻¹ := by rw [← hUP, mul_assoc, h2, mul_one]
    have h5 : star (↑p⁻¹ : H →L[ℂ] H) * P = 1 := by
      have h6 := congrArg star h2
      rwa [star_mul, hPs, star_one] at h6
    have h6 : star U * U = 1 := by
      rw [h4, star_mul, mul_assoc, ← mul_assoc (star T), ← hPT, mul_assoc P, h2, mul_one, h5]
    refine ⟨↑p⁻¹, h2, h3, h4, h6, ?_⟩
    obtain ⟨t, ht⟩ := hT
    have h7 : U * (P * ↑t⁻¹) = 1 := by rw [← mul_assoc, hUP, ← ht, Units.mul_inv]
    have h8 : star U = P * ↑t⁻¹ := by
      rw [← mul_one (star U), ← h7, ← mul_assoc, h6, one_mul]
    rw [h8, h7]

end Calculus

/-! ### Multiplication operators -/

section Multiplication

open MeasureTheory

open scoped Classical in
/-- The operator `M_g f = g f` on `L²[0, 1]` with complex scalars, for a bounded measurable `g`.

In Lean: it is `0` if `g` is not bounded and measurable. -/
noncomputable def gelfMul (g : ℝ → ℂ) : Lp ℂ 2 unitVol →L[ℂ] Lp ℂ 2 unitVol :=
  if h : MemLp g ∞ unitVol then
    (ContinuousLinearMap.mul ℂ ℂ).holderL unitVol ∞ 2 2 (h.toLp g)
  else 0

theorem gelfMul_apply {g : ℝ → ℂ} (h : MemLp g ∞ unitVol) (f : Lp ℂ 2 unitVol) :
    gelfMul g f =ᵐ[unitVol] fun x => g x * f x := by
  rw [gelfMul, dite_eq_left h]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (h.toLp g) f, h.coeFn_toLp]
    with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

private theorem gelf_mul_unique {g : ℝ → ℂ} (h : MemLp g ∞ unitVol)
    {S : Lp ℂ 2 unitVol →L[ℂ] Lp ℂ 2 unitVol}
    (hS : ∀ f, S f =ᵐ[unitVol] fun x => g x * f x) : gelfMul g = S :=
  ContinuousLinearMap.ext fun f => Lp.ext ((gelfMul_apply h f).trans (hS f).symm)

/-- The points of `[0, 1]` in the spectrum of `M`. -/
private theorem gelf_proj_mem (x : ℝ) :
    ((projIcc 0 1 (zero_le_one' ℝ) x : ℝ) : ℂ) ∈ spectrum ℂ sptrMulVar := by
  have h1 : spectrum ℂ sptrMulVar = (fun r : ℝ => (r : ℂ)) '' Icc 0 1 := sptr_multiplication.1
  rw [h1]
  exact ⟨_, (projIcc 0 1 (zero_le_one' ℝ) x).2, rfl⟩

/-- The function on the line that belongs to a function on the spectrum of `M`. -/
private noncomputable def gelfLift (f : C(spectrum ℂ sptrMulVar, ℂ)) : ℝ → ℂ :=
  fun x => f ⟨_, gelf_proj_mem x⟩

private theorem gelf_lift_continuous (f : C(spectrum ℂ sptrMulVar, ℂ)) :
    Continuous (gelfLift f) :=
  f.continuous.comp <| Continuous.subtype_mk
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)) _

private theorem gelf_lift_mem (f : C(spectrum ℂ sptrMulVar, ℂ)) :
    MemLp (gelfLift f) ∞ unitVol :=
  memLp_top_of_bound (gelf_lift_continuous f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

/-- The map `f ↦ M_f` from the continuous functions on the spectrum of `M`. -/
private noncomputable def gelfMulHom :
    C(spectrum ℂ sptrMulVar, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 unitVol →L[ℂ] Lp ℂ 2 unitVol) where
  toFun f := gelfMul (gelfLift f)
  map_one' := gelf_mul_unique (gelf_lift_mem 1) fun f =>
    Eventually.of_forall fun x => (one_mul (f x)).symm
  map_mul' f g := gelf_mul_unique (gelf_lift_mem (f * g)) fun k => by
    filter_upwards [gelfMul_apply (gelf_lift_mem f) (gelfMul (gelfLift g) k),
      gelfMul_apply (gelf_lift_mem g) k] with x h1 h2
    refine h1.trans ?_
    rw [h2, ← mul_assoc]
    rfl
  map_zero' := gelf_mul_unique (gelf_lift_mem 0) fun k => by
    filter_upwards [Lp.coeFn_zero ℂ 2 unitVol] with x h1
    exact h1.trans (zero_mul (k x)).symm
  map_add' f g := gelf_mul_unique (gelf_lift_mem (f + g)) fun k => by
    filter_upwards [Lp.coeFn_add (gelfMul (gelfLift f) k) (gelfMul (gelfLift g) k),
      gelfMul_apply (gelf_lift_mem f) k, gelfMul_apply (gelf_lift_mem g) k] with x h1 h2 h3
    refine h1.trans ?_
    rw [Pi.add_apply, h2, h3, ← add_mul]
    rfl
  commutes' z := gelf_mul_unique (gelf_lift_mem (algebraMap ℂ _ z)) fun k => by
    filter_upwards [Lp.coeFn_smul z k] with x h1
    exact h1
  map_star' f := by
    refine gelf_mul_unique (gelf_lift_mem (star f)) fun k => ?_
    have h1 : star (gelfMul (gelfLift f)) = gelfMul (gelfLift (star f)) := by
      refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun a b => ?_) |>.symm
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [gelfMul_apply (gelf_lift_mem (star f)) a, gelfMul_apply (gelf_lift_mem f) b]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul]
      have h3 : conj (gelfLift (star f) x) = gelfLift f x := Complex.conj_conj _
      rw [h3]
      ring
    rw [h1]
    exact gelfMul_apply (gelf_lift_mem (star f)) k

private theorem gelf_lift_ae {g : ℝ → ℂ} {f : C(spectrum ℂ sptrMulVar, ℂ)}
    (hf : ∀ z, f z = g (z : ℂ).re) : ∀ᵐ x ∂unitVol, gelfLift f x = g x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have h1 : gelfLift f x = g ((projIcc 0 1 (zero_le_one' ℝ) x : ℝ) : ℂ).re := hf _
  rw [h1, projIcc_of_mem _ hx, Complex.ofReal_re]

open scoped CStarAlgebra in
private theorem gelf_mulHom_continuous : Continuous gelfMulHom := map_continuous gelfMulHom

/-- The operator `M` of Chapter 8 is normal. -/
theorem gelf_mul_normal : IsStarNormal sptrMulVar := by
  have h1 : gelfMulHom ⟨fun z => ((z : ℂ).re : ℂ), by fun_prop⟩ = sptrMulVar := by
    refine gelf_mul_unique (gelf_lift_mem _) fun k => ?_
    filter_upwards [sptrMulVar_apply k, gelf_lift_ae (g := fun x => (x : ℂ))
      (f := ⟨fun z => ((z : ℂ).re : ℂ), by fun_prop⟩) fun z => rfl] with x h1 h2
    rw [h1, h2]
  rw [← h1]
  exact ⟨by rw [Commute, SemiconjBy, ← map_star, ← map_mul, ← map_mul, mul_comm]⟩

/-- **Corollary (multiplication by a continuous function).** Let `g ∈ C[0, 1]`, and let
`M_g f = g f` on `L²[0, 1]`. Then `M_g = g(M)`, and `σ(M_g) = g([0, 1])`.

In Lean: `g(M)` is `f(M)` for the function `f(z) = g(re z)` on `σ(M)`. -/
@[book "cor:gelf-multiplication"]
theorem gelf_multiplication {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) :
    (∀ k, gelfMul g k =ᵐ[unitVol] fun x => g x * k x) ∧
    (∃ f : C(spectrum ℂ sptrMulVar, ℂ), (∀ z, f z = g (z : ℂ).re) ∧
      gelfMul g = gelfCalc sptrMulVar gelf_mul_normal f) ∧
    spectrum ℂ (gelfMul g) = g '' Icc 0 1 := by
  have h1 : spectrum ℂ sptrMulVar = (fun r : ℝ => (r : ℂ)) '' Icc 0 1 := sptr_multiplication.1
  have h2 : ∀ z : spectrum ℂ sptrMulVar, (z : ℂ).re ∈ Icc (0 : ℝ) 1 ∧ ((z : ℂ).re : ℂ) = z :=
    fun z => by
      have h3 : (z : ℂ) ∈ (fun r : ℝ => (r : ℂ)) '' Icc 0 1 := h1 ▸ z.2
      obtain ⟨r, hr, h4⟩ := h3
      rw [← h4]
      exact ⟨by rwa [Complex.ofReal_re], by rw [Complex.ofReal_re]⟩
  let f : C(spectrum ℂ sptrMulVar, ℂ) := ⟨fun z => g (z : ℂ).re,
    hg.comp_continuous (Complex.continuous_re.comp continuous_subtype_val) fun z => (h2 z).1⟩
  have hf : ∀ z, f z = g (z : ℂ).re := fun z => rfl
  have h3 : MemLp g ∞ unitVol := (memLp_congr_ae (gelf_lift_ae hf)).mp (gelf_lift_mem f)
  have h4 : gelfMul g = gelfMulHom f := by
    refine gelf_mul_unique h3 fun k => (gelfMul_apply (gelf_lift_mem f) k).trans ?_
    filter_upwards [gelf_lift_ae hf] with x h5
    rw [h5]
  have h5 : gelfCalc sptrMulVar gelf_mul_normal = gelfMulHom := by
    refine cfcHom_eq_of_continuous_of_map_id gelf_mul_normal gelfMulHom
      gelf_mulHom_continuous ?_
    refine gelf_mul_unique (gelf_lift_mem _) fun k => ?_
    filter_upwards [sptrMulVar_apply k, gelf_lift_ae (g := fun x => (x : ℂ))
      (f := (ContinuousMap.id ℂ).restrict (spectrum ℂ sptrMulVar)) fun z => (h2 z).2.symm]
      with x h6 h7
    rw [h6, h7]
  have h6 : gelfMul g = gelfCalc sptrMulVar gelf_mul_normal f := by rw [h5, h4]
  refine ⟨gelfMul_apply h3, ⟨f, hf, h6⟩, ?_⟩
  obtain ⟨-, h7, -⟩ := gelf_spectral_mapping gelf_mul_normal f
  rw [h6, h7]
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (h2 z).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have h8 : (x : ℂ) ∈ spectrum ℂ sptrMulVar := h1 ▸ ⟨x, hx, rfl⟩
    exact ⟨⟨x, h8⟩, by rw [hf, Complex.ofReal_re]⟩

end Multiplication

/-! ### The algebra of absolutely summable families -/

/-- The space `ℓ¹(G)` of the families `x : G → ℂ` with `∑ |x_g| < ∞`. For a commutative monoid `G`
it is a Banach algebra with the convolution as product. -/
def GelfEllOne (G : Type) : Type := lp (fun _ : G => ℂ) 1

namespace GelfEllOne

section Space

variable {G : Type}

noncomputable instance : NormedAddCommGroup (GelfEllOne G) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : G => ℂ) 1))

noncomputable instance : NormedSpace ℂ (GelfEllOne G) :=
  inferInstanceAs (NormedSpace ℂ (lp (fun _ : G => ℂ) 1))

instance : CompleteSpace (GelfEllOne G) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : G => ℂ) 1))

/-- An element of `ℓ¹(G)` as an element of the space `lp` of Mathlib. -/
def toLp (x : GelfEllOne G) : lp (fun _ : G => ℂ) 1 := x

/-- The number `x_g` of a family `x`. -/
def coeff (x : GelfEllOne G) (g : G) : ℂ := x.toLp g

theorem ext {x y : GelfEllOne G} (h : ∀ g, x.coeff g = y.coeff g) : x = y :=
  lp.ext (funext h)

theorem coeff_add (x y : GelfEllOne G) (g : G) : (x + y).coeff g = x.coeff g + y.coeff g := rfl

theorem coeff_smul (z : ℂ) (x : GelfEllOne G) (g : G) : (z • x).coeff g = z * x.coeff g := rfl

/-- The norm of `ℓ¹(G)` is the sum of the absolute values. -/
theorem hasSum_norm (x : GelfEllOne G) : HasSum (fun g => ‖x.coeff g‖) ‖x‖ := by
  have h := lp.hasSum_norm (p := 1) (by rw [ENNReal.toReal_one]; exact one_pos) x.toLp
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact h

/-- The element of `ℓ¹(G)` that belongs to an absolutely summable family. -/
noncomputable def of (c : G → ℂ) (hc : Summable fun g => ‖c g‖) : GelfEllOne G :=
  (⟨c, memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hc)⟩ :
    lp (fun _ : G => ℂ) 1)

theorem coeff_of (c : G → ℂ) (hc : Summable fun g => ‖c g‖) (g : G) : (of c hc).coeff g = c g :=
  rfl

open scoped Classical in
/-- The family with the number `1` at `g` and the number `0` at each other place. -/
noncomputable def delta (g : G) : GelfEllOne G := lp.single (E := fun _ : G => ℂ) 1 g 1

theorem coeff_delta_self (g : G) : (delta g).coeff g = 1 := by
  classical exact lp.single_apply_self (E := fun _ : G => ℂ) 1 g 1

theorem coeff_delta_ne {g h : G} (hh : h ≠ g) : (delta g).coeff h = 0 := by
  classical exact lp.single_apply_ne (E := fun _ : G => ℂ) 1 g 1 hh

theorem norm_delta (g : G) : ‖delta g‖ = 1 := by
  classical exact (lp.norm_single (E := fun _ : G => ℂ) one_pos g 1).trans norm_one

theorem hasSum_delta (x : GelfEllOne G) : HasSum (fun g => x.coeff g • delta g) x := by
  classical
  have h1 : (fun g => x.coeff g • delta g) =
      fun g => (lp.single (E := fun _ : G => ℂ) 1 g (x.coeff g) : lp (fun _ : G => ℂ) 1) := by
    funext g
    refine GelfEllOne.ext fun h => ?_
    rw [coeff_smul]
    by_cases hh : h = g
    · subst hh
      rw [coeff_delta_self, mul_one]
      exact (lp.single_apply_self (E := fun _ : G => ℂ) 1 h _).symm
    · rw [coeff_delta_ne hh, mul_zero]
      exact (lp.single_apply_ne (E := fun _ : G => ℂ) 1 g _ hh).symm
  rw [h1]
  exact lp.hasSum_single ENNReal.one_ne_top x.toLp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Two bounded linear maps on `ℓ¹(G)` are equal if they agree on the elements `delta g`. -/
theorem hom_ext {S T : GelfEllOne G →L[ℂ] X} (h : ∀ g, S (delta g) = T (delta g))
    (x : GelfEllOne G) : S x = T x := by
  have h1 := S.hasSum (hasSum_delta x)
  have h2 := T.hasSum (hasSum_delta x)
  have h3 : (fun g => S (x.coeff g • delta g)) = fun g => T (x.coeff g • delta g) :=
    funext fun g => by rw [map_smul, map_smul, h]
  rw [h3] at h1
  exact h1.unique h2

private theorem lift_bound {v : G → X} (hv : ∀ g, ‖v g‖ ≤ 1) (x : GelfEllOne G) (g : G) :
    ‖x.coeff g • v g‖ ≤ ‖x.coeff g‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hv g)

variable [CompleteSpace X]

private theorem lift_summable {v : G → X} (hv : ∀ g, ‖v g‖ ≤ 1) (x : GelfEllOne G) :
    Summable fun g => x.coeff g • v g :=
  Summable.of_norm_bounded x.hasSum_norm.summable (lift_bound hv x)

/-- The bounded linear map `x ↦ ∑ x_g v_g` for a family `v` with `‖v_g‖ ≤ 1`. -/
noncomputable def lift (v : G → X) (hv : ∀ g, ‖v g‖ ≤ 1) : GelfEllOne G →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' g, x.coeff g • v g
      map_add' := fun x y => by
        rw [← (lift_summable hv x).tsum_add (lift_summable hv y)]
        exact tsum_congr fun g => by rw [coeff_add, add_smul]
      map_smul' := fun z x => by
        rw [RingHom.id_apply, ← (lift_summable hv x).tsum_const_smul z]
        exact tsum_congr fun g => by rw [coeff_smul, mul_smul] }
    1 fun x => by
      rw [one_mul]
      exact tsum_of_norm_bounded x.hasSum_norm (lift_bound hv x)

theorem lift_apply (v : G → X) (hv : ∀ g, ‖v g‖ ≤ 1) (x : GelfEllOne G) :
    lift v hv x = ∑' g, x.coeff g • v g := rfl

theorem norm_lift (v : G → X) (hv : ∀ g, ‖v g‖ ≤ 1) : ‖lift v hv‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem lift_delta (v : G → X) (hv : ∀ g, ‖v g‖ ≤ 1) (g : G) : lift v hv (delta g) = v g := by
  rw [lift_apply, tsum_eq_single g fun h hh => by rw [coeff_delta_ne hh, zero_smul],
    coeff_delta_self, one_smul]

open scoped Classical in
/-- The map `x ↦ x_g` as a bounded linear map. -/
noncomputable def coeffL (g : G) : GelfEllOne G →L[ℂ] ℂ :=
  lift (fun h => if h = g then 1 else 0) fun h => by
    split_ifs
    · exact norm_one.le
    · exact norm_zero.trans_le zero_le_one

theorem coeffL_apply (g : G) (x : GelfEllOne G) : coeffL g x = x.coeff g := by
  classical
  rw [coeffL, lift_apply, tsum_eq_single g fun h hh => by rw [ite_eq_right hh, smul_zero],
    ite_eq_left rfl, smul_eq_mul, mul_one]

end Space

section Algebra

variable {G : Type} [AddCommMonoid G]

/-- The convolution as a bounded bilinear map. -/
noncomputable def mulL : GelfEllOne G →L[ℂ] GelfEllOne G →L[ℂ] GelfEllOne G :=
  lift (fun g => lift (fun h => delta (g + h)) fun _ => (norm_delta _).le) fun _ => norm_lift _ _

theorem mulL_delta (g h : G) : mulL (delta g) (delta h) = delta (g + h) := by
  rw [mulL, lift_delta, lift_delta]

private theorem mulL_bound : ‖(mulL : GelfEllOne G →L[ℂ] GelfEllOne G →L[ℂ] GelfEllOne G)‖ ≤ 1 :=
  norm_lift _ _

attribute [local irreducible] mulL delta

private theorem mulL_assoc (x y z : GelfEllOne G) :
    mulL (mulL x y) z = mulL x (mulL y z) := by
  have h1 : ∀ g h k : G, mulL (mulL (delta g) (delta h)) (delta k) =
      mulL (delta g) (mulL (delta h) (delta k)) := fun g h k => by
    rw [mulL_delta, mulL_delta, mulL_delta, mulL_delta, add_assoc]
  have h2 : ∀ (g h : G) (z : GelfEllOne G), mulL (mulL (delta g) (delta h)) z =
      mulL (delta g) (mulL (delta h) z) := fun g h z =>
    (hom_ext (S := mulL (mulL (delta g) (delta h)))
      (T := (mulL (delta g)).comp (mulL (delta h)))
      (fun k => by rw [ContinuousLinearMap.comp_apply]; exact h1 g h k) z).trans
        (ContinuousLinearMap.comp_apply _ _ _)
  have h3 : ∀ (g : G) (y z : GelfEllOne G), mulL (mulL (delta g) y) z =
      mulL (delta g) (mulL y z) := fun g y z => by
    have h := hom_ext (S := (mulL.flip z).comp (mulL (delta g)))
      (T := (mulL (delta g)).comp (mulL.flip z)) (fun h => by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
        exact h2 g h z) y
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply] at h
  have h := hom_ext (S := (mulL.flip z).comp (mulL.flip y)) (T := mulL.flip (mulL y z))
    (fun g => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
      exact h3 g y z) x
  rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply] at h

private theorem mulL_comm (x y : GelfEllOne G) : mulL x y = mulL y x := by
  have h1 : ∀ (g : G) (y : GelfEllOne G), mulL (delta g) y = mulL y (delta g) := fun g y => by
    have h := hom_ext (S := mulL (delta g)) (T := mulL.flip (delta g)) (fun h => by
      rw [ContinuousLinearMap.flip_apply, mulL_delta, mulL_delta, add_comm]) y
    rwa [ContinuousLinearMap.flip_apply] at h
  have h := hom_ext (S := mulL.flip y) (T := mulL y) (fun g => by
    rw [ContinuousLinearMap.flip_apply]
    exact h1 g y) x
  rwa [ContinuousLinearMap.flip_apply] at h

private theorem mulL_one (x : GelfEllOne G) : mulL (delta 0) x = x := by
  have h := hom_ext (S := mulL (delta 0)) (T := ContinuousLinearMap.id ℂ _) (fun g => by
    rw [mulL_delta, zero_add, ContinuousLinearMap.id_apply]) x
  rwa [ContinuousLinearMap.id_apply] at h

private theorem mulL_norm (x y : GelfEllOne G) : ‖mulL x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine (mulL.le_opNorm₂ x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
  exact mul_le_of_le_one_left (norm_nonneg x) mulL_bound

noncomputable instance : NormedCommRing (GelfEllOne G) :=
  { (inferInstance : NormedAddCommGroup (GelfEllOne G)) with
    mul := fun x y => mulL x y
    one := delta 0
    left_distrib := fun x y z => map_add (mulL x) y z
    right_distrib := fun x y z =>
      congrArg (fun S : GelfEllOne G →L[ℂ] GelfEllOne G => S z) (map_add mulL x y)
    zero_mul := fun x =>
      congrArg (fun S : GelfEllOne G →L[ℂ] GelfEllOne G => S x) (map_zero mulL)
    mul_zero := fun x => map_zero (mulL x)
    mul_assoc := mulL_assoc
    one_mul := mulL_one
    mul_one := fun x => (mulL_comm x (delta 0)).trans (mulL_one x)
    mul_comm := mulL_comm
    norm_mul_le := mulL_norm }

noncomputable instance : NormedAlgebra ℂ (GelfEllOne G) :=
  { Algebra.ofModule
      (fun z x y =>
        congrArg (fun S : GelfEllOne G →L[ℂ] GelfEllOne G => S y) (map_smul mulL z x))
      (fun z x y => map_smul (mulL x) z y) with
    norm_smul_le := fun z x => NormedSpace.norm_smul_le z x }

instance : NormOneClass (GelfEllOne G) := ⟨norm_delta 0⟩

theorem mul_def (x y : GelfEllOne G) : x * y = mulL x y := rfl

theorem one_def : (1 : GelfEllOne G) = delta 0 := rfl

theorem delta_mul (g h : G) : delta g * delta h = delta (g + h) := mulL_delta g h

/-- The value of a character is `∑ x_g φ(delta g)`. -/
theorem character_apply (φ : GelfCharacterSpace (GelfEllOne G)) (x : GelfEllOne G) :
    φ x = ∑' g, x.coeff g * φ (delta g) := by
  have h := (hasSum_delta x).map φ (map_continuous φ)
  refine h.tsum_eq.symm.trans (tsum_congr fun g => ?_)
  change φ (x.coeff g • delta g) = _
  rw [map_smul, smul_eq_mul]

theorem character_ext {φ ψ : GelfCharacterSpace (GelfEllOne G)}
    (h : ∀ g, φ (delta g) = ψ (delta g)) : φ = ψ :=
  DFunLike.ext φ ψ fun x => by
    rw [character_apply, character_apply]
    exact tsum_congr fun g => by rw [h]

theorem character_bound (φ : GelfCharacterSpace (GelfEllOne G)) (g : G) : ‖φ (delta g)‖ ≤ 1 :=
  (spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ (delta g))).trans_eq (norm_delta g)

/-- The character that belongs to a bounded homomorphism from `G` to the multiplicative monoid
of `ℂ`. -/
noncomputable def character (χ : G → ℂ) (h0 : χ 0 = 1) (hχ : ∀ g h, χ (g + h) = χ g * χ h)
    (hb : ∀ g, ‖χ g‖ ≤ 1) : GelfCharacterSpace (GelfEllOne G) :=
  CharacterSpace.equivAlgHom.symm <|
    AlgHom.ofLinearMap (lift χ hb : GelfEllOne G →L[ℂ] ℂ).toLinearMap
      ((lift_delta χ hb 0).trans h0) fun x y => by
        have h1 : ∀ g h, lift χ hb (mulL (delta g) (delta h)) =
            lift χ hb (delta g) * lift χ hb (delta h) := fun g h => by
          rw [mulL_delta, lift_delta, lift_delta, lift_delta, hχ]
        have h2 : ∀ g y, lift χ hb (mulL (delta g) y) = lift χ hb (delta g) * lift χ hb y :=
          fun g y => hom_ext (S := (lift χ hb).comp (mulL (delta g)))
            (T := lift χ hb (delta g) • lift χ hb) (h1 g) y
        have h3 : lift χ hb (mulL x y) = lift χ hb y * lift χ hb x :=
          hom_ext (S := (lift χ hb).comp (mulL.flip y)) (T := lift χ hb y • lift χ hb)
            (fun g => (h2 g y).trans (mul_comm _ _)) x
        exact h3.trans (mul_comm _ _)

theorem character_val (χ : G → ℂ) (h0 : χ 0 = 1) (hχ : ∀ g h, χ (g + h) = χ g * χ h)
    (hb : ∀ g, ‖χ g‖ ≤ 1) (x : GelfEllOne G) :
    character χ h0 hχ hb x = ∑' g, x.coeff g * χ g := lift_apply χ hb x

theorem character_delta (χ : G → ℂ) (h0 : χ 0 = 1) (hχ : ∀ g h, χ (g + h) = χ g * χ h)
    (hb : ∀ g, ‖χ g‖ ≤ 1) (g : G) : character χ h0 hχ hb (delta g) = χ g :=
  lift_delta χ hb g

/-- The coordinates of a product. -/
theorem hasSum_coeff_mul (x y : GelfEllOne G) (n : G) :
    HasSum (fun k => x.coeff k * (mulL (delta k) y).coeff n) ((x * y).coeff n) := by
  have h := ((coeffL n).comp (mulL.flip y)).hasSum (hasSum_delta x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, coeffL_apply] at h
  have h1 : (fun k => ((coeffL n).comp (mulL.flip y)) (x.coeff k • delta k)) =
      fun k => x.coeff k * (mulL (delta k) y).coeff n := funext fun k => by
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      coeffL_apply]
  rwa [h1] at h

/-- The coordinates of `delta k * y` are fixed by the products of two elements `delta`. -/
theorem coeff_delta_mul {k n : G} {S : GelfEllOne G →L[ℂ] ℂ}
    (h : ∀ m, (delta (k + m)).coeff n = S (delta m)) (y : GelfEllOne G) :
    (mulL (delta k) y).coeff n = S y := by
  have h1 := hom_ext (S := (coeffL n).comp (mulL (delta k))) (T := S) (fun m => by
    rw [ContinuousLinearMap.comp_apply, mulL_delta, coeffL_apply, h]) y
  rwa [ContinuousLinearMap.comp_apply, coeffL_apply] at h1

end Algebra

/-- The product of `ℓ¹(ℤ)` is the convolution: `(x * y)_n = ∑ x_k y_(n-k)`. -/
theorem coeff_mul_int (x y : GelfEllOne ℤ) (n : ℤ) :
    (x * y).coeff n = ∑' k, x.coeff k * y.coeff (n - k) := by
  have h1 : ∀ k, (mulL (delta k) y).coeff n = y.coeff (n - k) := fun k => by
    refine (coeff_delta_mul (S := coeffL (n - k)) (fun h => ?_) y).trans (coeffL_apply _ _)
    rw [coeffL_apply]
    by_cases hh : n = k + h
    · rw [hh, add_sub_cancel_left, coeff_delta_self, coeff_delta_self]
    · rw [coeff_delta_ne hh, coeff_delta_ne fun h2 => hh (by rw [← h2, add_sub_cancel])]
  refine (hasSum_coeff_mul x y n).tsum_eq.symm.trans (tsum_congr fun k => ?_)
  rw [h1]

/-- The product of `ℓ¹(ℕ)` is the convolution: `(x * y)_n = ∑ x_k y_(n-k)`, with `k ≤ n`. -/
theorem coeff_mul_nat (x y : GelfEllOne ℕ) (n : ℕ) :
    (x * y).coeff n = ∑ k ∈ Finset.range (n + 1), x.coeff k * y.coeff (n - k) := by
  have h1 : ∀ k, k ≤ n → (mulL (delta k) y).coeff n = y.coeff (n - k) := fun k hk => by
    refine (coeff_delta_mul (S := coeffL (n - k)) (fun h => ?_) y).trans (coeffL_apply _ _)
    rw [coeffL_apply]
    by_cases hh : n = k + h
    · rw [hh, Nat.add_sub_cancel_left, coeff_delta_self, coeff_delta_self]
    · rw [coeff_delta_ne hh, coeff_delta_ne (by omega)]
  have h2 : ∀ k, n < k → (mulL (delta k) y).coeff n = 0 := fun k hk => by
    refine (coeff_delta_mul (S := 0) (fun h => ?_) y).trans (zero_apply _)
    rw [zero_apply, coeff_delta_ne (by omega)]
  refine (hasSum_coeff_mul x y n).tsum_eq.symm.trans ?_
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
    rw [h2 k (by rw [Finset.mem_range] at hk; omega), mul_zero]]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h1 k (by rw [Finset.mem_range] at hk; omega)]

end GelfEllOne

section EllOneCharacters

open GelfEllOne

/-- **Proposition (the characters of `ℓ¹(ℤ)`).** For `|w| = 1`, the map `φ_w(x) = ∑ x_n wⁿ` is a
character of `ℓ¹(ℤ)`. Each character has this form, and `w ↦ φ_w` is a homeomorphism of the unit
circle onto `Δ(ℓ¹(ℤ))`.

In Lean: the product of `ℓ¹(ℤ)` is the convolution by `GelfEllOne.coeff_mul_int`. -/
@[book "prop:gelf-l1-characters"]
theorem gelf_l1_characters : ∃ h : Circle ≃ₜ GelfCharacterSpace (GelfEllOne ℤ),
    ∀ w x, h w x = ∑' n : ℤ, x.coeff n * (w : ℂ) ^ n := by
  have hb : ∀ (w : Circle) (n : ℤ), ‖(w : ℂ) ^ n‖ ≤ 1 := fun w n => by
    rw [norm_zpow, Circle.norm_coe, one_zpow]
  let f : Circle → GelfCharacterSpace (GelfEllOne ℤ) := fun w =>
    character (fun n => (w : ℂ) ^ n) (zpow_zero _) (fun m n => zpow_add₀ w.coe_ne_zero m n) (hb w)
  have hf : ∀ w n, f w (delta n) = (w : ℂ) ^ n := fun w n => character_delta _ _ _ _ n
  have h1 : Continuous f := by
    refine continuous_induced_rng.mpr (WeakDual.continuous_of_continuous_eval fun x => ?_)
    change Continuous fun w : Circle => ∑' n : ℤ, x.coeff n * (w : ℂ) ^ n
    refine continuous_tsum (fun n => continuous_const.mul
      (continuous_subtype_val.zpow₀ n fun w => Or.inl (Circle.coe_ne_zero w)))
      x.hasSum_norm.summable fun n w => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb w n)
  have h2 : Function.Injective f := fun w v h => by
    have h3 := congrArg (fun φ : GelfCharacterSpace (GelfEllOne ℤ) => φ (delta 1)) h
    change f w (delta 1) = f v (delta 1) at h3
    rw [hf, hf, zpow_one, zpow_one] at h3
    exact Circle.ext h3
  have h3 : Function.Surjective f := fun φ => by
    have h4 : ∀ m n : ℤ, φ (delta (m + n)) = φ (delta m) * φ (delta n) := fun m n => by
      rw [← delta_mul, map_mul]
    have h5 : φ (delta 0) = 1 := by rw [← one_def, map_one]
    have h6 : φ (delta (-1)) * φ (delta 1) = 1 := by rw [← h4, neg_add_cancel, h5]
    have h7 : ‖φ (delta 1)‖ = 1 := by
      refine le_antisymm (character_bound φ 1) ?_
      have h8 := congrArg norm h6
      rw [norm_mul, norm_one] at h8
      calc (1 : ℝ) = ‖φ (delta (-1))‖ * ‖φ (delta 1)‖ := h8.symm
        _ ≤ 1 * ‖φ (delta 1)‖ :=
            mul_le_mul_of_nonneg_right (character_bound φ (-1)) (norm_nonneg _)
        _ = ‖φ (delta 1)‖ := one_mul _
    have h8 : ∀ n : ℕ, φ (delta (n : ℤ)) = φ (delta 1) ^ n := fun n => by
      induction n with
      | zero => rw [pow_zero]; exact h5
      | succ n ih => rw [Nat.cast_succ, h4, ih, pow_succ]
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = φ (delta 1) :=
      ⟨⟨φ (delta 1), mem_sphere_zero_iff_norm.mpr h7⟩, rfl⟩
    refine ⟨w, character_ext fun n => ?_⟩
    rw [hf, hw]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, h8]
    · rw [zpow_neg, zpow_natCast, ← h8]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← h4, add_neg_cancel, h5]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨h2, h3⟩) h1,
    fun w x => rfl⟩

/-- **Theorem (Wiener's lemma).** Let `f(t) = ∑ c_n e^{int}` with `∑ |c_n| < ∞`, and suppose that
`f(t) ≠ 0` for each real `t`. Then `1 / f(t) = ∑ d_n e^{int}` with `∑ |d_n| < ∞`. -/
@[book "thm:gelf-wiener"]
theorem gelf_wiener {c : ℤ → ℂ} (hc : Summable fun n => ‖c n‖)
    (h0 : ∀ t : ℝ, ∑' n : ℤ, c n * Complex.exp (Complex.I * n * t) ≠ 0) :
    ∃ d : ℤ → ℂ, (Summable fun n => ‖d n‖) ∧ ∀ t : ℝ,
      1 / ∑' n : ℤ, c n * Complex.exp (Complex.I * n * t) =
        ∑' n : ℤ, d n * Complex.exp (Complex.I * n * t) := by
  obtain ⟨h, hh⟩ := gelf_l1_characters
  have h1 : ∀ (t : ℝ) (n : ℤ), Complex.exp (Complex.I * n * t) = (Circle.exp t : ℂ) ^ n :=
    fun t n => by
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      exact congrArg _ (by ring)
  have h2 : ∀ (t : ℝ) (x : GelfEllOne ℤ),
      ∑' n : ℤ, x.coeff n * Complex.exp (Complex.I * n * t) = h (Circle.exp t) x := fun t x => by
    rw [hh]
    exact tsum_congr fun n => by rw [h1]
  have h3 : IsUnit (of c hc) := by
    refine (gelf_maximal.2.2 _).mpr fun φ => ?_
    obtain ⟨w, rfl⟩ := h.surjective φ
    have h4 := h0 (Complex.arg w)
    rw [← Circle.exp_arg w, ← h2]
    exact h4
  obtain ⟨u, hu⟩ := h3
  refine ⟨(↑u⁻¹ : GelfEllOne ℤ).coeff, (↑u⁻¹ : GelfEllOne ℤ).hasSum_norm.summable, fun t => ?_⟩
  have h4 : ∑' n : ℤ, c n * Complex.exp (Complex.I * n * t) = h (Circle.exp t) u := by
    rw [hu, ← h2]
    rfl
  rw [h2, h4, one_div]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, Units.mul_inv, map_one]

end EllOneCharacters

/-! ### The disc algebra -/

section Disc

open GelfEllOne Metric

/-- The **disc algebra** `A(𝔻)`: the continuous functions on the closed unit disc that are
holomorphic on the open disc, with the maximum norm.

In Lean: `f` is holomorphic on the open disc if it agrees there with a function that is
differentiable at each point of the open disc. -/
def gelfDiscAlgebra : Subalgebra ℂ C(closedBall (0 : ℂ) 1, ℂ) where
  carrier := {f | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
    ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ball (0 : ℂ) 1 → f z = F z}
  mul_mem' := by
    rintro f g ⟨F, hF, h1⟩ ⟨G, hG, h2⟩
    exact ⟨fun z => F z * G z, hF.mul hG, fun z hz => by
      rw [ContinuousMap.mul_apply, h1 z hz, h2 z hz]⟩
  add_mem' := by
    rintro f g ⟨F, hF, h1⟩ ⟨G, hG, h2⟩
    exact ⟨fun z => F z + G z, hF.add hG, fun z hz => by
      rw [ContinuousMap.add_apply, h1 z hz, h2 z hz]⟩
  algebraMap_mem' r := ⟨fun _ => r, differentiableOn_const _, fun _ _ => rfl⟩

private theorem gelf_disc_closed :
    IsClosed (gelfDiscAlgebra : Set C(closedBall (0 : ℂ) 1, ℂ)) := by
  classical
  refine IsSeqClosed.isClosed fun u f hu hf => ?_
  choose F hF1 hF2 using hu
  let F₀ : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else 0
  have h1 : TendstoUniformlyOn F F₀ atTop (ball 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn z hz
    have hz' := ball_subset_closedBall hz
    have h2 : F₀ z = f ⟨z, hz'⟩ := dite_eq_left hz'
    rw [h2, ← hF2 n ⟨z, hz'⟩ hz, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt hn
  refine ⟨F₀, h1.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hF1) isOpen_ball,
    fun z _ => ?_⟩
  have h2 : F₀ z = f ⟨z, z.2⟩ := dite_eq_left z.2
  exact h2.symm

instance : CompleteSpace gelfDiscAlgebra := gelf_disc_closed.completeSpace_coe

private theorem gelf_disc_nonempty : Nonempty (closedBall (0 : ℂ) 1) :=
  ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

instance : NormOneClass gelfDiscAlgebra := by
  have h1 := gelf_disc_nonempty
  constructor
  change ‖(1 : C(closedBall (0 : ℂ) 1, ℂ))‖ = 1
  exact norm_one

/-- The function `z` in the disc algebra. -/
private def gelfDiscZ : gelfDiscAlgebra :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun z => z, differentiableOn_id, fun _ _ => rfl⟩

/-- The polynomials are dense in the disc algebra. -/
theorem gelf_disc_dense (f : gelfDiscAlgebra) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : ℕ → ℂ), ∀ z : closedBall (0 : ℂ) 1,
      ‖f.1 z - ∑ k ∈ Finset.range n, c k * (z : ℂ) ^ k‖ ≤ ε := by
  obtain ⟨f, F, hF, h1⟩ := f
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, max (1 - δ) 0 < r ∧ r < 1 :=
    exists_between (max_lt (by linarith) one_pos)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
  have hrδ : 1 - r < δ := by
    have h3 := (le_max_left (1 - δ) 0).trans_lt hr
    linarith
  obtain ⟨a, ha1, ha2⟩ := exists_between hr1
  obtain ⟨b, hb1, hb2⟩ := exists_between ha2
  lift a to ℝ≥0 using (hr0.trans ha1).le
  lift b to ℝ≥0 using ((hr0.trans ha1).trans hb1).le
  have hb0 : 0 < b := NNReal.coe_pos.mp ((hr0.trans ha1).trans hb1)
  have h3 : DifferentiableOn ℂ F (closedBall 0 b) := hF.mono (closedBall_subset_ball hb2)
  have h4 := (h3.hasFPowerSeriesOnBall hb0).tendstoUniformlyOn
    (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hb1))
  obtain ⟨n, h5⟩ := (Metric.tendstoUniformlyOn_iff.mp h4 (ε / 2) (half_pos hε)).exists
  refine ⟨n, fun k => (cauchyPowerSeries F 0 b).coeff k * (r : ℂ) ^ k, fun z => ?_⟩
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have hrz : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le hz
  let y : closedBall (0 : ℂ) 1 := ⟨(r : ℂ) * z, mem_closedBall_zero_iff.mpr (hrz.trans hr1.le)⟩
  have h6 : dist (f z) (f y) < ε / 2 := by
    refine h2 ?_
    have h7 : (z : ℂ) - (r : ℂ) * z = ((1 - r : ℝ) : ℂ) * z := by
      push_cast
      ring
    change dist (z : ℂ) ((r : ℂ) * z) < δ
    rw [dist_eq_norm, h7, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) hz).trans_lt hrδ
  have h7 := h5 ((r : ℂ) * z) (mem_ball_zero_iff.mpr (hrz.trans_lt ha1))
  rw [zero_add, ← h1 y (mem_ball_zero_iff.mpr (hrz.trans_lt hr1))] at h7
  have h8 : (cauchyPowerSeries F 0 b).partialSum n ((r : ℂ) * z) =
      ∑ k ∈ Finset.range n, (cauchyPowerSeries F 0 b).coeff k * (r : ℂ) ^ k * (z : ℂ) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_pow]
    ring
  rw [h8] at h7
  rw [← dist_eq_norm]
  exact ((dist_triangle _ (f y) _).trans (add_le_add h6.le h7.le)).trans_eq (add_halves ε)

/-- A character of the disc algebra is the evaluation at the point `φ(z)`. -/
private theorem gelf_disc_eval (φ : GelfCharacterSpace gelfDiscAlgebra) :
    ∃ w : closedBall (0 : ℂ) 1, ∀ f : gelfDiscAlgebra, φ f = f.1 w := by
  have h1 : ‖φ gelfDiscZ‖ ≤ 1 := by
    refine (spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ gelfDiscZ)).trans ?_
    exact (ContinuousMap.norm_le _ zero_le_one).mpr fun z => mem_closedBall_zero_iff.mp z.2
  refine ⟨⟨φ gelfDiscZ, mem_closedBall_zero_iff.mpr h1⟩,
    fun f => eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨n, c, hc⟩ := gelf_disc_dense f (half_pos hε)
  let q : gelfDiscAlgebra := ∑ k ∈ Finset.range n, c k • gelfDiscZ ^ k
  have h2 : φ q = ∑ k ∈ Finset.range n, c k * φ gelfDiscZ ^ k := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_pow, smul_eq_mul]
  have h3 : ∀ z, q.1 z = ∑ k ∈ Finset.range n, c k * (z : ℂ) ^ k := fun z => by
    have h4 : q.1 = ∑ k ∈ Finset.range n, c k • gelfDiscZ.1 ^ k := by
      change gelfDiscAlgebra.val q = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_pow]; rfl
    rw [h4, ContinuousMap.sum_apply]
    rfl
  have h4 : ‖f - q‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z => ?_
    change ‖f.1 z - q.1 z‖ ≤ ε / 2
    rw [h3]
    exact hc z
  have h5 : dist (φ f) (φ q) ≤ ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    exact (spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ (f - q))).trans h4
  have h6 := hc ⟨φ gelfDiscZ, mem_closedBall_zero_iff.mpr h1⟩
  rw [← dist_eq_norm, dist_comm] at h6
  rw [h2] at h5
  exact ((dist_triangle _ _ _).trans (add_le_add h5 h6)).trans_eq (add_halves ε)

/-- **Proposition (the characters of `ℓ¹(ℕ)` and of the disc algebra).**

1. For `|w| ≤ 1`, the map `φ_w(x) = ∑ x_n wⁿ` is a character of `ℓ¹(ℕ)`. Each character has this
   form, and `w ↦ φ_w` is a homeomorphism of the closed unit disc onto `Δ(ℓ¹(ℕ))`.
2. The characters of the disc algebra are the evaluations `f ↦ f(w)` at the points `w` of the closed
   unit disc, and the same map is a homeomorphism of the closed disc onto the character space.

In Lean: the product of `ℓ¹(ℕ)` is the convolution by `GelfEllOne.coeff_mul_nat`. -/
@[book "prop:gelf-disc"]
theorem gelf_disc :
    (∃ h : closedBall (0 : ℂ) 1 ≃ₜ GelfCharacterSpace (GelfEllOne ℕ),
      ∀ w x, h w x = ∑' n : ℕ, x.coeff n * (w : ℂ) ^ n) ∧
    ∃ h : closedBall (0 : ℂ) 1 ≃ₜ GelfCharacterSpace gelfDiscAlgebra,
      ∀ (w : closedBall (0 : ℂ) 1) (f : gelfDiscAlgebra), h w f = f.1 w := by
  constructor
  · have hb : ∀ (w : closedBall (0 : ℂ) 1) (n : ℕ), ‖(w : ℂ) ^ n‖ ≤ 1 := fun w n => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp w.2)
    let f : closedBall (0 : ℂ) 1 → GelfCharacterSpace (GelfEllOne ℕ) := fun w =>
      character (fun n => (w : ℂ) ^ n) (pow_zero _) (fun m n => pow_add _ m n) (hb w)
    have hf : ∀ w n, f w (delta n) = (w : ℂ) ^ n := fun w n => character_delta _ _ _ _ n
    have h1 : Continuous f := by
      refine continuous_induced_rng.mpr (WeakDual.continuous_of_continuous_eval fun x => ?_)
      change Continuous fun w : closedBall (0 : ℂ) 1 => ∑' n : ℕ, x.coeff n * (w : ℂ) ^ n
      refine continuous_tsum (fun n => continuous_const.mul (continuous_subtype_val.pow n))
        x.hasSum_norm.summable fun n w => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb w n)
    have h2 : Function.Injective f := fun w v h => by
      have h3 := congrArg (fun φ : GelfCharacterSpace (GelfEllOne ℕ) => φ (delta 1)) h
      change f w (delta 1) = f v (delta 1) at h3
      rw [hf, hf, pow_one, pow_one] at h3
      exact Subtype.ext h3
    have h3 : Function.Surjective f := fun φ => by
      refine ⟨⟨φ (delta 1), mem_closedBall_zero_iff.mpr (character_bound φ 1)⟩,
        character_ext fun n => ?_⟩
      rw [hf]
      change φ (delta 1) ^ n = φ (delta n)
      induction n with
      | zero => rw [pow_zero, ← one_def, map_one]
      | succ n ih => rw [pow_succ, ih, ← map_mul, delta_mul]
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨h2, h3⟩) h1,
      fun w x => rfl⟩
  · let f : closedBall (0 : ℂ) 1 → GelfCharacterSpace gelfDiscAlgebra := fun w =>
      CharacterSpace.equivAlgHom.symm
        ((ContinuousMap.evalAlgHom ℂ ℂ w).comp gelfDiscAlgebra.val)
    have hf : ∀ w (g : gelfDiscAlgebra), f w g = g.1 w := fun w g => rfl
    have h1 : Continuous f := by
      refine continuous_induced_rng.mpr (WeakDual.continuous_of_continuous_eval fun g => ?_)
      exact g.1.continuous
    have h2 : Function.Injective f := fun w v h => by
      have h3 := congrArg (fun φ : GelfCharacterSpace gelfDiscAlgebra => φ gelfDiscZ) h
      exact Subtype.ext h3
    have h3 : Function.Surjective f := fun φ => by
      obtain ⟨w, hw⟩ := gelf_disc_eval φ
      exact ⟨w, DFunLike.ext _ _ fun g => (hw g).symm⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨h2, h3⟩) h1, hf⟩

end Disc

end Math3.N7
