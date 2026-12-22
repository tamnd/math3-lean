/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Math3.N7.Ch01BanachSpaces
import Math3.N7.Ch03BoundedOperators

/-!
# N7 Chapter 8: The spectrum of a bounded operator

The statements of Chapter 8 of N7 Functional Analysis. All the spaces have complex scalars. The
inner product `⟪x, y⟫_ℂ` is linear in the second slot, as in the book. The resolvent set and the
spectrum of an operator `T` are the sets `resolventSet ℂ T` and `spectrum ℂ T` of Mathlib for the
algebra of the bounded operators, and `sptr_resolvent_iff` shows that they are the sets of the
book. The adjoint of Mathlib has the notation `T†`. The operators `S`, `S*`, `M` and `V` of
Chapter 3 act there on spaces with real scalars, so this chapter defines them again on `ℓ²` and
`L²[0, 1]` with complex scalars.

Not stated here:

* `prop:sptr-blaschke-factorization`: an infinite Blaschke product needs the Blaschke condition on
  the zeros of a function of the Hardy space, which is a theorem of N5 that is not in Lean yet.
* `thm:sptr-beurling`: the book states it without a proof, and Mathlib has no Hardy space and no
  radial limits of its functions.
-/

namespace Math3.N7

open Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct ComplexConjugate

universe u v w

/-! ### The adjoint -/

section Adjoint

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
variable {H₃ : Type w} [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- Let `T ∈ B(H₁, H₂)`. The **Hilbert space adjoint** of `T` is the map `T* : H₂ → H₁` with
`⟨T* y, x⟩ = ⟨y, T x⟩` for all `x` and `y`.

In Lean: this is a property of a map `S`. The theorem `sptrHilbertAdjoint_iff` says that exactly
one map has it, and that this map is the adjoint `T†` of Mathlib. -/
@[book "def:sptr-hilbert-adjoint"]
def SptrHilbertAdjoint (T : H₁ →L[ℂ] H₂) (S : H₂ → H₁) : Prop :=
  ∀ y x, ⟪S y, x⟫_ℂ = ⟪y, T x⟫_ℂ

theorem sptrHilbertAdjoint_iff (T : H₁ →L[ℂ] H₂) (S : H₂ → H₁) :
    SptrHilbertAdjoint T S ↔ S = T† := by
  refine ⟨fun h => funext fun y => ext_inner_right ℂ fun x => ?_, fun h y x => ?_⟩
  · rw [h, ContinuousLinearMap.adjoint_inner_left]
  · rw [h, ContinuousLinearMap.adjoint_inner_left]

/-- **Theorem (properties of the adjoint).** Let `T`, `T₁`, `T₂` be bounded operators for which the
sums and products are defined, and let `c ∈ ℂ`.

1. `T*` is linear and bounded, and `‖T*‖ = ‖T‖`.
2. `(T*)* = T`.
3. `(T₁ + T₂)* = T₁* + T₂*`, `(c T)* = c̄ T*`, `(T₁ T₂)* = T₂* T₁*` and `I* = I`.
4. `‖T* T‖ = ‖T‖²`.
5. If `T` is a bijection with a bounded inverse, then so is `T*`, and `(T*)⁻¹ = (T⁻¹)*`.

In Lean: the adjoint `T†` is linear and bounded by its type. In part 5 the operator `R` is the
inverse of `T`. -/
@[book "thm:sptr-adjoint"]
theorem sptr_adjoint (T : H₁ →L[ℂ] H₂) :
    ‖T†‖ = ‖T‖ ∧ (T†)† = T ∧
    ((∀ T₂ : H₁ →L[ℂ] H₂, (T + T₂)† = T† + T₂†) ∧ (∀ c : ℂ, (c • T)† = conj c • T†) ∧
      (∀ A : H₂ →L[ℂ] H₃, (A ∘L T)† = T† ∘L A†) ∧
      (ContinuousLinearMap.id ℂ H₁)† = ContinuousLinearMap.id ℂ H₁) ∧
    ‖T† ∘L T‖ = ‖T‖ ^ 2 ∧
    ∀ R : H₂ →L[ℂ] H₁, T ∘L R = ContinuousLinearMap.id ℂ H₂ →
      R ∘L T = ContinuousLinearMap.id ℂ H₁ →
      T† ∘L R† = ContinuousLinearMap.id ℂ H₁ ∧ R† ∘L T† = ContinuousLinearMap.id ℂ H₂ := by
  refine ⟨LinearIsometryEquiv.norm_map _ T, ContinuousLinearMap.adjoint_adjoint T,
    ⟨fun T₂ => map_add _ T T₂, fun c => ?_, fun A => ContinuousLinearMap.adjoint_comp A T,
      ContinuousLinearMap.adjoint_id⟩, ?_, fun R h1 h2 => ⟨?_, ?_⟩⟩
  · exact LinearIsometryEquiv.map_smulₛₗ _ c T
  · rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  · rw [← ContinuousLinearMap.adjoint_comp, h2, ContinuousLinearMap.adjoint_id]
  · rw [← ContinuousLinearMap.adjoint_comp, h1, ContinuousLinearMap.adjoint_id]

/-- **Proposition (kernel and range).** Let `T ∈ B(H₁, H₂)`. Then `ker T* = T(H₁)^⊥`, and the
closure of `T(H₁)` is `(ker T*)^⊥`. The same holds with `T` and `T*` exchanged. -/
@[book "prop:sptr-kernel-range"]
theorem sptr_kernel_range (T : H₁ →L[ℂ] H₂) :
    (T†).ker = T.rangeᗮ ∧ T.range.topologicalClosure = (T†).kerᗮ ∧
    T.ker = (T†).rangeᗮ ∧ (T†).range.topologicalClosure = T.kerᗮ := by
  have h1 := T.orthogonal_range
  have h2 := T.orthogonal_ker
  have h3 := (T†).orthogonal_range
  have h4 := (T†).orthogonal_ker
  rw [ContinuousLinearMap.adjoint_adjoint] at h3 h4
  exact ⟨h1.symm, h4.symm, h3.symm, h2.symm⟩

end Adjoint

/-- Let `X` and `Y` be Banach spaces, and let `T ∈ B(X, Y)`. The **Banach space adjoint** of `T` is
the map `T' : Y* → X*` with `T' g = g ∘ T`, that is, `(T' g)(x) = g(T x)`. -/
@[book "def:sptr-banach-adjoint"]
noncomputable def sptrBanachAdjoint {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) :
    (Y →L[ℂ] ℂ) →L[ℂ] (X →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ X Y ℂ).flip T

theorem sptrBanachAdjoint_apply {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (g : Y →L[ℂ] ℂ)
    (x : X) : sptrBanachAdjoint T g x = g (T x) :=
  rfl

/-! ### The resolvent set and the spectrum -/

section Spectrum

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A number `z ∈ ℂ` is in the **resolvent set** of `T` if `z - T` is a bijection of `X` onto `X`
with a bounded inverse.

In Lean: this is the resolvent set of Mathlib, and `sptr_resolvent_iff` gives the condition of the
book. -/
@[book "def:sptr-spectrum"]
abbrev sptrResolventSet (T : X →L[ℂ] X) : Set ℂ := resolventSet ℂ T

/-- The **resolvent** of `T` is the map `R(z) = (z - T)⁻¹` on the resolvent set.

In Lean: the map has the value `0` outside the resolvent set. -/
@[book "def:sptr-spectrum"]
noncomputable abbrev sptrResolvent (T : X →L[ℂ] X) : ℂ → X →L[ℂ] X := resolvent T

/-- The **spectrum** `σ(T)` of `T` is the set of the numbers `z` that are not in the resolvent
set. -/
@[book "def:sptr-spectrum"]
abbrev sptrSpectrum (T : X →L[ℂ] X) : Set ℂ := spectrum ℂ T

private theorem sptr_alg_apply (T : X →L[ℂ] X) (z : ℂ) (x : X) :
    (algebraMap ℂ (X →L[ℂ] X) z - T) x = z • x - T x :=
  rfl

/-- A number `z` is in the resolvent set of `T`, with `R(z) = R`, if and only if the bounded
operator `R` is the inverse of `z - T`. -/
theorem sptr_resolvent_iff (T R : X →L[ℂ] X) (z : ℂ) :
    (z ∈ sptrResolventSet T ∧ sptrResolvent T z = R) ↔
      (∀ x, R (z • x - T x) = x) ∧ ∀ y, z • R y - T (R y) = y := by
  constructor
  · rintro ⟨h1, rfl⟩
    have h2 : resolvent T z * (algebraMap ℂ (X →L[ℂ] X) z - T) = 1 := Ring.inverse_mul_cancel _ h1
    have h3 : (algebraMap ℂ (X →L[ℂ] X) z - T) * resolvent T z = 1 := Ring.mul_inverse_cancel _ h1
    exact ⟨fun x => congr_arg (fun A : X →L[ℂ] X => A x) h2,
      fun y => congr_arg (fun A : X →L[ℂ] X => A y) h3⟩
  · rintro ⟨h1, h2⟩
    let e : (X →L[ℂ] X)ˣ := ⟨algebraMap ℂ (X →L[ℂ] X) z - T, R,
      ContinuousLinearMap.ext h2, ContinuousLinearMap.ext h1⟩
    exact ⟨e.isUnit, Ring.inverse_unit e⟩

private theorem sptr_left {T : X →L[ℂ] X} {z : ℂ} (h : z ∈ sptrResolventSet T) (x : X) :
    sptrResolvent T z (z • x - T x) = x :=
  ((sptr_resolvent_iff T _ z).mp ⟨h, rfl⟩).1 x

private theorem sptr_right {T : X →L[ℂ] X} {z : ℂ} (h : z ∈ sptrResolventSet T) (y : X) :
    z • sptrResolvent T z y - T (sptrResolvent T z y) = y :=
  ((sptr_resolvent_iff T _ z).mp ⟨h, rfl⟩).2 y

/-- On a Banach space, `z` is in the resolvent set if and only if `z - T` is a bijection. -/
theorem sptr_mem_resolventSet_iff [CompleteSpace X] (T : X →L[ℂ] X) (z : ℂ) :
    z ∈ sptrResolventSet T ↔ Function.Bijective fun x => z • x - T x := by
  refine (spectrum.mem_resolventSet_iff (R := ℂ)).trans ?_
  exact ContinuousLinearMap.isUnit_iff_bijective

private theorem sptr_neumann [CompleteSpace X] {v a R t : X →L[ℂ] X} (h1 : a * R = 1)
    (h2 : R * a = 1) (ht : ‖t‖ < 1) (hv : v = a * (1 - t)) :
    IsUnit v ∧ HasSum (fun n : ℕ => t ^ n * R) (Ring.inverse v) := by
  have h3 := geom_series_mul_neg t ht
  have h4 := mul_neg_geom_series t ht
  have h5 : HasSum (fun n : ℕ => t ^ n) (∑' n : ℕ, t ^ n) :=
    (summable_geometric_of_norm_lt_one ht).hasSum
  set S := ∑' n : ℕ, t ^ n
  have h6 : v * (S * R) = 1 := by
    rw [hv, mul_assoc, ← mul_assoc (1 - t), h4, one_mul, h1]
  have h7 : S * R * v = 1 := by
    rw [hv, mul_assoc, ← mul_assoc R, h2, one_mul, h3]
  let e : (X →L[ℂ] X)ˣ := ⟨v, S * R, h6, h7⟩
  have h8 : Ring.inverse v = S * R := Ring.inverse_unit e
  exact ⟨e.isUnit, h8 ▸ h5.mul_right R⟩

private theorem sptr_local [CompleteSpace X] (T : X →L[ℂ] X) {z w : ℂ}
    (hw : w ∈ sptrResolventSet T) (h : ‖z - w‖ * ‖sptrResolvent T w‖ < 1) :
    z ∈ sptrResolventSet T ∧
      HasSum (fun n : ℕ => (w - z) ^ n • sptrResolvent T w ^ (n + 1)) (sptrResolvent T z) := by
  have h1 : (algebraMap ℂ (X →L[ℂ] X) w - T) * resolvent T w = 1 := Ring.mul_inverse_cancel _ hw
  have h2 : resolvent T w * (algebraMap ℂ (X →L[ℂ] X) w - T) = 1 := Ring.inverse_mul_cancel _ hw
  have h3 : ‖(w - z) • resolvent T w‖ < 1 := by
    rw [norm_smul, ← norm_neg (w - z), neg_sub]
    exact h
  have h4 : algebraMap ℂ (X →L[ℂ] X) z - T =
      (algebraMap ℂ (X →L[ℂ] X) w - T) * (1 - (w - z) • resolvent T w) := by
    rw [mul_sub, mul_one, mul_smul_comm, h1, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  obtain ⟨h5, h6⟩ := sptr_neumann h1 h2 h3 h4
  refine ⟨h5, h6.congr_fun fun n => ?_⟩
  rw [smul_pow, smul_mul_assoc, pow_succ]

/-- **Theorem (the spectrum is compact).** Let `X` be a complex Banach space, and let `T ∈ B(X)`.

1. If `|z| > ‖T‖`, then `z` is in the resolvent set, `R(z) = ∑ₙ Tⁿ / zⁿ⁺¹`, and
   `‖R(z)‖ ≤ 1 / (|z| - ‖T‖)`.
2. Let `w` be in the resolvent set, and let `|z - w| < 1 / ‖R(w)‖`. Then `z` is in the resolvent
   set, and `R(z) = ∑ₙ (w - z)ⁿ R(w)ⁿ⁺¹`.
3. The spectrum `σ(T)` is closed, and it lies in the closed disc `|z| ≤ ‖T‖`. So it is compact. The
   resolvent is continuous on the resolvent set.

In Lean: the condition of part 2 is written as `|z - w| ‖R(w)‖ < 1`, so that it also makes sense
for the space `X = {0}`. -/
@[book "thm:sptr-closed-bounded"]
theorem sptr_closed_bounded [CompleteSpace X] (T : X →L[ℂ] X) :
    (∀ z : ℂ, ‖T‖ < ‖z‖ → z ∈ sptrResolventSet T ∧
      HasSum (fun n : ℕ => (z ^ (n + 1))⁻¹ • T ^ n) (sptrResolvent T z) ∧
      ‖sptrResolvent T z‖ ≤ 1 / (‖z‖ - ‖T‖)) ∧
    (∀ w ∈ sptrResolventSet T, ∀ z : ℂ, ‖z - w‖ * ‖sptrResolvent T w‖ < 1 →
      z ∈ sptrResolventSet T ∧
      HasSum (fun n : ℕ => (w - z) ^ n • sptrResolvent T w ^ (n + 1)) (sptrResolvent T z)) ∧
    IsClosed (sptrSpectrum T) ∧ sptrSpectrum T ⊆ Metric.closedBall 0 ‖T‖ ∧
    IsCompact (sptrSpectrum T) ∧ ContinuousOn (sptrResolvent T) (sptrResolventSet T) := by
  have key : ∀ z : ℂ, ‖T‖ < ‖z‖ → z ∈ sptrResolventSet T ∧
      HasSum (fun n : ℕ => (z ^ (n + 1))⁻¹ • T ^ n) (sptrResolvent T z) ∧
      ‖sptrResolvent T z‖ ≤ 1 / (‖z‖ - ‖T‖) := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg T).trans_lt hz)
    have h1 : (z • (1 : X →L[ℂ] X)) * (z⁻¹ • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, one_mul]
    have h2 : (z⁻¹ • (1 : X →L[ℂ] X)) * (z • 1) = 1 := by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, one_mul]
    have h3 : ‖z⁻¹ • T‖ < 1 := by
      rw [norm_smul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.mpr hz0)]
      exact hz
    have h4 : algebraMap ℂ (X →L[ℂ] X) z - T = (z • (1 : X →L[ℂ] X)) * (1 - z⁻¹ • T) := by
      rw [smul_mul_assoc, one_mul, smul_sub, smul_inv_smul₀ hz0, Algebra.algebraMap_eq_smul_one]
    obtain ⟨h5, h6⟩ := sptr_neumann h1 h2 h3 h4
    have h7 : z ∈ sptrResolventSet T := h5
    refine ⟨h7, h6.congr_fun fun n => ?_, ?_⟩
    · rw [smul_pow, smul_mul_smul_comm, mul_one, inv_pow, pow_succ, mul_inv]
    · refine ContinuousLinearMap.opNorm_le_bound _
        (one_div_nonneg.mpr (sub_nonneg.mpr hz.le)) fun y => ?_
      have h8 := sptr_right h7 y
      set x := sptrResolvent T z y
      have h9 : ‖z • x‖ ≤ ‖y‖ + ‖T‖ * ‖x‖ := by
        have h10 : z • x = y + T x := by rw [← h8, sub_add_cancel]
        rw [h10]
        exact (norm_add_le _ _).trans (by gcongr; exact T.le_opNorm x)
      rw [norm_smul] at h9
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hz)]
      linarith
  have h1 : IsClosed (sptrSpectrum T) := spectrum.isClosed T
  have h2 : sptrSpectrum T ⊆ Metric.closedBall 0 ‖T‖ := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (key z (not_le.mp h)).1
  refine ⟨key, fun w hw z h => sptr_local T hw h, h1, h2,
    (isCompact_closedBall 0 ‖T‖).of_isClosed_subset h1 h2, fun z hz => ?_⟩
  exact (spectrum.hasDerivAt_resolvent_const_left hz).continuousAt.continuousWithinAt

/-- The **point spectrum** `σ_p(T)` is the set of the `z ∈ ℂ` for which `z - T` is not one to one.
These are the eigenvalues of `T`. -/
@[book "def:sptr-parts"]
def sptrPoint (T : X →L[ℂ] X) : Set ℂ := {z | ¬ Function.Injective fun x => z • x - T x}

/-- The **continuous spectrum** `σ_c(T)` is the set of the `z` for which `z - T` is one to one and
has a dense range, but is not onto. -/
@[book "def:sptr-parts"]
def sptrContinuous (T : X →L[ℂ] X) : Set ℂ :=
  {z | (Function.Injective fun x => z • x - T x) ∧ (DenseRange fun x => z • x - T x) ∧
    ¬ Function.Surjective fun x => z • x - T x}

/-- The **residual spectrum** `σ_r(T)` is the set of the `z` for which `z - T` is one to one and its
range is not dense. -/
@[book "def:sptr-parts"]
def sptrResidual (T : X →L[ℂ] X) : Set ℂ :=
  {z | (Function.Injective fun x => z • x - T x) ∧ ¬ DenseRange fun x => z • x - T x}

/-- A number is in the point spectrum if and only if it is an eigenvalue. -/
theorem sptr_point_iff (T : X →L[ℂ] X) (z : ℂ) : z ∈ sptrPoint T ↔ ∃ x, x ≠ 0 ∧ T x = z • x := by
  have h1 : (Function.Injective fun x => z • x - T x) ↔ ∀ x, z • x - T x = 0 → x = 0 :=
    injective_iff_map_eq_zero (algebraMap ℂ (X →L[ℂ] X) z - T)
  change ¬ _ ↔ _
  rw [h1]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨h2, h3⟩ := Classical.not_imp.mp hx
    exact ⟨x, h3, (sub_eq_zero.mp h2).symm⟩
  · rintro ⟨x, h2, h3⟩ h
    exact h2 (h x (sub_eq_zero.mpr h3.symm))

/-- On a Banach space, the spectrum is the union of its three parts. -/
theorem sptr_spectrum_eq [CompleteSpace X] (T : X →L[ℂ] X) :
    sptrSpectrum T = sptrPoint T ∪ sptrContinuous T ∪ sptrResidual T := by
  ext z
  have h1 : z ∈ sptrSpectrum T ↔ ¬ Function.Bijective fun x => z • x - T x :=
    (sptr_mem_resolventSet_iff T z).not
  rw [h1]
  constructor
  · intro h
    by_cases h2 : Function.Injective fun x => z • x - T x
    · by_cases h3 : DenseRange fun x => z • x - T x
      · exact Or.inl (Or.inr ⟨h2, h3, fun h4 => h ⟨h2, h4⟩⟩)
      · exact Or.inr ⟨h2, h3⟩
    · exact Or.inl (Or.inl h2)
  · rintro ((h | h) | h) h2
    · exact h h2.1
    · exact h.2.2 h2.2
    · exact h.2 h2.2.denseRange

/-- A number `z ∈ ℂ` is an **approximate eigenvalue** of `T` if there are vectors `xₙ ∈ X` with
`‖xₙ‖ = 1` and `‖(z - T) xₙ‖ → 0`. The vectors `xₙ` are **approximate eigenvectors**. -/
@[book "def:sptr-approximate"]
def SptrApproximateEigenvalue (T : X →L[ℂ] X) (z : ℂ) : Prop :=
  ∃ x : ℕ → X, (∀ n, ‖x n‖ = 1) ∧ Tendsto (fun n => ‖z • x n - T (x n)‖) atTop (𝓝 0)

private theorem sptr_unit_vector {x : X} (hx : x ≠ 0) :
    ∃ y : X, ‖y‖ = 1 ∧ x = (‖x‖ : ℂ) • y := by
  have h : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, ?_, (smul_inv_smul₀ h x).symm⟩
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem sptr_below {T : X →L[ℂ] X} {z : ℂ} (h : ¬ SptrApproximateEigenvalue T z) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖z • x - T x‖ := by
  by_contra h1
  have h2 : ∀ n : ℕ, ∃ x : X, ‖x‖ = 1 ∧ ‖z • x - T x‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨x, hx⟩ := not_forall.mp (not_and.mp (not_exists.mp h1 _) hc)
    rw [not_le] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero, mul_zero] at hx
      exact (norm_nonneg _).not_gt hx
    obtain ⟨y, hy, hxy⟩ := sptr_unit_vector hx0
    refine ⟨y, hy, ?_⟩
    have h3 : z • x - T x = (‖x‖ : ℂ) • (z • y - T y) := by
      have h4 := map_smul (algebraMap ℂ (X →L[ℂ] X) z - T) (‖x‖ : ℂ) y
      rw [← hxy] at h4
      exact h4
    rw [h3, norm_smul, Complex.norm_real, norm_norm, mul_comm] at hx
    exact lt_of_mul_lt_mul_right hx (norm_nonneg x)
  choose x hx1 hx2 using h2
  exact h ⟨x, hx1, squeeze_zero (fun n => norm_nonneg _) (fun n => (hx2 n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **Proposition (the boundary of the spectrum).** Let `X` be a complex Banach space. Each boundary
point of `σ(T)` is an approximate eigenvalue of `T`. -/
@[book "prop:sptr-boundary"]
theorem sptr_boundary [CompleteSpace X] (T : X →L[ℂ] X) {z : ℂ}
    (hz : z ∈ frontier (sptrSpectrum T)) : SptrApproximateEigenvalue T z := by
  by_contra h
  obtain ⟨c, hc, h1⟩ := sptr_below h
  rw [frontier_eq_closure_inter_closure, (spectrum.isClosed T).closure_eq] at hz
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz.2 (c / 2) (half_pos hc)
  have hw' : w ∈ sptrResolventSet T := not_not.mp hw
  rw [dist_eq_norm] at hzw
  have h2 : ‖sptrResolvent T w‖ ≤ 2 / c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h3 := sptr_right hw' y
    set x := sptrResolvent T w y
    have h4 : z • x - T x = y + (z - w) • x := by
      rw [← h3, sub_smul]
      abel
    have h5 : ‖z • x - T x‖ ≤ ‖y‖ + c / 2 * ‖x‖ := by
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      gcongr
    have h6 := h1 x
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  refine hz.1 (sptr_local T hw' ?_).1
  calc ‖z - w‖ * ‖sptrResolvent T w‖ ≤ ‖z - w‖ * (2 / c) := by gcongr
    _ < c / 2 * (2 / c) := by gcongr
    _ = 1 := by field_simp

/-! ### The spectrum is not empty -/

/-- **Proposition (the resolvent identity).** Let `z` and `w` be in the resolvent set of `T`. Then
`R(z) - R(w) = (w - z) R(z) R(w)`, and `R(z) R(w) = R(w) R(z)`. -/
@[book "prop:sptr-resolvent-identity"]
theorem sptr_resolvent_identity (T : X →L[ℂ] X) {z w : ℂ} (hz : z ∈ sptrResolventSet T)
    (hw : w ∈ sptrResolventSet T) :
    sptrResolvent T z - sptrResolvent T w =
      (w - z) • (sptrResolvent T z * sptrResolvent T w) ∧
    sptrResolvent T z * sptrResolvent T w = sptrResolvent T w * sptrResolvent T z := by
  have key : ∀ {z w : ℂ}, z ∈ sptrResolventSet T → w ∈ sptrResolventSet T →
      sptrResolvent T z - sptrResolvent T w =
        (w - z) • (sptrResolvent T z * sptrResolvent T w) := by
    intro z w hz hw
    ext y
    change sptrResolvent T z y - sptrResolvent T w y =
      (w - z) • sptrResolvent T z (sptrResolvent T w y)
    have h1 := sptr_right hw y
    set x := sptrResolvent T w y
    have h2 : y = (z • x - T x) + (w - z) • x := by
      rw [← h1, sub_smul]
      abel
    have h3 : sptrResolvent T z y = x + (w - z) • sptrResolvent T z x := by
      rw [h2, map_add, map_smul, sptr_left hz]
    rw [h3, add_sub_cancel_left]
  refine ⟨key hz hw, ?_⟩
  rcases eq_or_ne z w with rfl | h
  · rfl
  · have h1 := key hw hz
    rw [← neg_sub (sptrResolvent T z), key hz hw, ← neg_smul, neg_sub] at h1
    exact smul_right_injective _ (sub_ne_zero.mpr h) h1

/-- **Lemma (the resolvent satisfies the Cauchy-Riemann equations), part 1.** Let `x ∈ X`, and let
`f ∈ X*`. The function `g(z) = f(R(z) x)` has continuous partial derivatives on the resolvent set of
`T`, with `∂g/∂s = -f(R(z)² x)` and `∂g/∂t = -i f(R(z)² x)`, for `z = s + i t`.

In Lean: the partial derivatives at `z` are the derivatives at `0` of the functions `s ↦ g(z + s)`
and `t ↦ g(z + i t)` of a real variable. -/
@[book "lem:sptr-cauchy-riemann"]
theorem sptr_cauchy_riemann_resolvent [CompleteSpace X] (T : X →L[ℂ] X) (f : X →L[ℂ] ℂ) (x : X) :
    (∀ z ∈ sptrResolventSet T,
      HasDerivAt (fun s : ℝ => f (sptrResolvent T (z + s) x))
        (-f ((sptrResolvent T z ^ 2) x)) 0 ∧
      HasDerivAt (fun t : ℝ => f (sptrResolvent T (z + Complex.I * t) x))
        (-Complex.I * f ((sptrResolvent T z ^ 2) x)) 0) ∧
    ContinuousOn (fun z => f ((sptrResolvent T z ^ 2) x)) (sptrResolventSet T) := by
  have h1 : ∀ z ∈ sptrResolventSet T, HasDerivAt (fun z => f (sptrResolvent T z x))
      (-f ((sptrResolvent T z ^ 2) x)) z := by
    intro z hz
    have h2 := (spectrum.hasDerivAt_resolvent_const_left hz)
    have h3 := (f.comp (ContinuousLinearMap.apply ℂ X x)).hasFDerivAt.comp_hasDerivAt z h2
    refine h3.congr_deriv ?_
    change f (-(resolvent T z ^ 2) x) = -f ((resolvent T z ^ 2) x)
    rw [map_neg]
  refine ⟨fun z hz => ⟨?_, ?_⟩, fun z hz => ?_⟩
  · have h2 : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    have h3 : HasDerivAt (fun z => f (sptrResolvent T z x)) (-f ((sptrResolvent T z ^ 2) x))
        (z + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]
      exact h1 z hz
    refine (h3.comp (0 : ℝ) h2).congr_deriv ?_
    rw [mul_one]
  · have h2 : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ)) (Complex.I * 1) 0 :=
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have h3 : HasDerivAt (fun z => f (sptrResolvent T z x)) (-f ((sptrResolvent T z ^ 2) x))
        (z + Complex.I * ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]
      exact h1 z hz
    refine (h3.comp (0 : ℝ) h2).congr_deriv ?_
    ring
  · have h2 : ContinuousAt (resolvent T) z :=
      (spectrum.hasDerivAt_resolvent_const_left hz).continuousAt
    have h3 : ContinuousAt (fun w => resolvent T w ^ 2) z := h2.pow 2
    have h4 : ContinuousAt (fun w => (resolvent T w ^ 2) x) z := h3.clm_apply continuousAt_const
    exact (f.continuous.continuousAt.comp h4).continuousWithinAt

/-- **Theorem (the spectrum is not empty).** Let `X ≠ {0}` be a complex Banach space, and let
`T ∈ B(X)`. Then `σ(T)` is not empty. -/
@[book "thm:sptr-nonempty"]
theorem sptr_nonempty [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    (sptrSpectrum T).Nonempty :=
  spectrum.nonempty T

/-! ### The spectral radius -/

/-- **Proposition (polynomials and the spectrum).** Let `X` be a complex Banach space, and let
`T ∈ B(X)`. For each polynomial `p` with complex coefficients, `σ(p(T)) = {p(z) : z ∈ σ(T)}`. -/
@[book "prop:sptr-polynomial-mapping"]
theorem sptr_polynomial_mapping [CompleteSpace X] (T : X →L[ℂ] X) (p : Polynomial ℂ) :
    sptrSpectrum (Polynomial.aeval T p) = (fun z => p.eval z) '' sptrSpectrum T :=
  spectrum.map_polynomial_aeval T p

/-- The spectral radius `r(T)` is the largest modulus of the numbers in `σ(T)`. -/
noncomputable def sptrRadius (T : X →L[ℂ] X) : ℝ := sSup ((fun z : ℂ => ‖z‖) '' sptrSpectrum T)

private theorem sptr_radius_spec [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    IsGreatest ((fun z : ℂ => ‖z‖) '' sptrSpectrum T) (sptrRadius T) ∧
      spectralRadius ℂ T = ENNReal.ofReal (sptrRadius T) := by
  obtain ⟨z, hz, h1⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  have h2 : IsGreatest ((fun z : ℂ => ‖z‖) '' sptrSpectrum T) ‖z‖ := by
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h3 : (‖w‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T :=
      le_biSup (fun k : ℂ => (‖k‖₊ : ℝ≥0∞)) (spectrum_subset_quasispectrum ℂ T hw)
    rw [← h1, ENNReal.coe_le_coe] at h3
    exact h3
  have h3 : sptrRadius T = ‖z‖ := h2.csSup_eq
  rw [h3]
  refine ⟨h2, ?_⟩
  rw [← h1, ofReal_norm]
  rfl

/-- **Theorem (Gelfand's formula).** Let `X ≠ {0}` be a complex Banach space, and let `T ∈ B(X)`.
Then `r(T) = lim ‖Tⁿ‖^(1/n) = inf_{n ≥ 1} ‖Tⁿ‖^(1/n)`.

In Lean: the theorem also says that `r(T)` is the modulus of a number in `σ(T)`. -/
@[book "thm:sptr-gelfand"]
theorem sptr_gelfand [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    IsGreatest ((fun z : ℂ => ‖z‖) '' sptrSpectrum T) (sptrRadius T) ∧
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (sptrRadius T)) ∧
    IsGLB ((fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) '' {n | 1 ≤ n}) (sptrRadius T) := by
  obtain ⟨h1, h2⟩ := sptr_radius_spec T
  have h0 : 0 ≤ sptrRadius T := by
    obtain ⟨w, -, h3⟩ := h1.1
    rw [← h3]
    exact norm_nonneg w
  have h3 : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (sptrRadius T)) := by
    have h4 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
    rw [h2] at h4
    have h5 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h4
    rw [ENNReal.toReal_ofReal h0] at h5
    refine h5.congr fun n => ?_
    exact ENNReal.toReal_ofReal (by positivity)
  refine ⟨h1, h3, ?_, fun b hb => ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : 1 ≤ n := hn
    obtain ⟨z, hz, h4⟩ := h1.1
    have h5 : z ^ n ∈ spectrum ℂ (T ^ n) := spectrum.pow_mem_pow T n hz
    have h6 := (sptr_closed_bounded (T ^ n)).2.2.2.1 h5
    rw [mem_closedBall_zero_iff, norm_pow] at h6
    have h7 : ‖z‖ = sptrRadius T := h4
    have h8 : (0 : ℝ) < n := by exact_mod_cast hn'
    rw [h7, ← Real.rpow_natCast] at h6
    change sptrRadius T ≤ ‖T ^ n‖ ^ (1 / (n : ℝ))
    rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos h0 (norm_nonneg _) h8).mpr h6
  · refine ge_of_tendsto h3 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hb ⟨n, hn, rfl⟩

end Spectrum

/-! ### Means on circles -/

/-- **Lemma (the resolvent satisfies the Cauchy-Riemann equations), part 2.** Let `h` have
continuous partial derivatives `p = ∂h/∂s` and `q = ∂h/∂t` on an open set `Ω`, with `q = i p`. Let
`0 < r₁ < r₂`, and let `Ω` contain the closed annulus `r₁ ≤ |z| ≤ r₂`. Then the means
`m(r) = (1/2π) ∫₀^{2π} h(r e^{iθ}) dθ` are equal for `r = r₁` and `r = r₂`. -/
@[book "lem:sptr-cauchy-riemann"]
theorem sptr_cauchy_riemann_means {Ω : Set ℂ} (hΩ : IsOpen Ω) {h p q : ℂ → ℂ}
    (hp : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => h (z + s)) (p z) 0)
    (hq : ∀ z ∈ Ω, HasDerivAt (fun t : ℝ => h (z + Complex.I * t)) (q z) 0)
    (cp : ContinuousOn p Ω) (cq : ContinuousOn q Ω) (hpq : ∀ z ∈ Ω, q z = Complex.I * p z)
    {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) (hA : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ → z ∈ Ω) :
    (1 / (2 * Real.pi) : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), h (r₁ * Complex.exp (θ * Complex.I)) =
    (1 / (2 * Real.pi) : ℝ) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h (r₂ * Complex.exp (θ * Complex.I)) := by
  have hd : ∀ z ∈ Ω, DifferentiableAt ℂ h z := by
    intro z hz
    let P : ℝ × ℝ → ℂ := fun v => v.1 + Complex.I * v.2
    have hP : Continuous P := by fun_prop
    have hPz : P (z.re, z.im) = z := by
      change (z.re : ℂ) + Complex.I * z.im = z
      rw [mul_comm]
      exact Complex.re_add_im z
    have hU : ∀ᶠ v in 𝓝 (z.re, z.im), P v ∈ Ω :=
      hP.continuousAt.eventually_mem (by rw [hPz]; exact hΩ.mem_nhds hz)
    have cp' : ContinuousAt p (P (z.re, z.im)) := by
      rw [hPz]
      exact cp.continuousAt (hΩ.mem_nhds hz)
    have cq' : ContinuousAt q (P (z.re, z.im)) := by
      rw [hPz]
      exact cq.continuousAt (hΩ.mem_nhds hz)
    let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1
    have h1 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (z.re, z.im))
      (f := fun s t : ℝ => h (s + Complex.I * t)) (f₁ := fun s t => L (p (s + Complex.I * t)))
      (f₂ := fun s t => L (q (s + Complex.I * t)))
      (by
        filter_upwards [hU] with v hv
        have h2 : HasDerivAt (fun s : ℝ => h (P v + s)) (p (P v)) (v.1 - v.1) := by
          rw [sub_self]
          exact hp _ hv
        have h3 := (h2.comp_sub_const v.1 v.1).hasFDerivAt
        have h4 : (fun s : ℝ => h (s + Complex.I * v.2)) =
            fun s : ℝ => h (P v + ((s - v.1 : ℝ) : ℂ)) := by
          funext s
          congr 1
          change (s : ℂ) + Complex.I * v.2 = v.1 + Complex.I * v.2 + ((s - v.1 : ℝ) : ℂ)
          push_cast
          ring
        rw [h4]
        exact h3)
      (by
        filter_upwards [hU] with v hv
        have h2 : HasDerivAt (fun s : ℝ => h (P v + Complex.I * s)) (q (P v)) (v.2 - v.2) := by
          rw [sub_self]
          exact hq _ hv
        have h3 := (h2.comp_sub_const v.2 v.2).hasFDerivAt
        have h4 : (fun s : ℝ => h (v.1 + Complex.I * s)) =
            fun s : ℝ => h (P v + Complex.I * ((s - v.2 : ℝ) : ℂ)) := by
          funext s
          congr 1
          change (v.1 : ℂ) + Complex.I * s = v.1 + Complex.I * v.2 + Complex.I * ((s - v.2 : ℝ) : ℂ)
          push_cast
          ring
        rw [h4]
        exact h3)
      (L.continuous.continuousAt.comp (cp'.comp hP.continuousAt))
      (L.continuous.continuousAt.comp (cq'.comp hP.continuousAt))
    have h3 := h1.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
    have h2 := h3.congr_of_eventuallyEq (f₁ := h) (Eventually.of_forall fun w => by
      change h w = h (w.re + Complex.I * w.im)
      rw [mul_comm, Complex.re_add_im])
    refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨h2.differentiableAt, ?_⟩
    rw [h2.fderiv]
    change (Complex.I.re • p (P (z.re, z.im)) + Complex.I.im • q (P (z.re, z.im))) =
      Complex.I • ((1 : ℂ).re • p (P (z.re, z.im)) + (1 : ℂ).im • q (P (z.re, z.im)))
    rw [hPz, hpq z hz]
    simp
  have h1 :=
    Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := 0) h0 h12.le (f := h) countable_empty
    (fun z hz => by
      have h2 := hz.1
      have h3 := hz.2
      rw [mem_closedBall_zero_iff] at h2
      rw [mem_ball_zero_iff, not_lt] at h3
      exact (hd z (hA z h3 h2)).continuousAt.continuousWithinAt)
    (fun z hz => by
      have h2 := hz.1.1
      have h3 := hz.1.2
      rw [mem_ball_zero_iff] at h2
      rw [mem_closedBall_zero_iff, not_le] at h3
      exact hd z (hA z h3.le h2.le))
  have h2 : ∀ r : ℝ, 0 < r → (∮ z in C(0, r), (z - 0)⁻¹ • h z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), h (r * Complex.exp (θ * Complex.I)) := by
    intro r hr
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h3 : circleMap 0 r θ = r * Complex.exp (θ * Complex.I) := zero_add _
    have h4 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    change deriv (circleMap 0 r) θ • (circleMap 0 r θ - 0)⁻¹ • h (circleMap 0 r θ) = _
    rw [deriv_circleMap, sub_zero, ← h3, smul_smul, mul_right_comm, mul_inv_cancel₀ h4, one_mul,
      smul_eq_mul]
  rw [h2 r₁ h0, h2 r₂ (h0.trans h12)] at h1
  rw [mul_left_cancel₀ Complex.I_ne_zero h1]

/-! ### Self-adjoint and normal operators -/

section SelfAdjoint

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **numerical range** of the operator `T` is the set `W(T) = {⟨x, T x⟩ : ‖x‖ = 1}`. -/
@[book "def:sptr-numerical-range"]
def sptrNumericalRange (T : H →L[ℂ] H) : Set ℂ := {c | ∃ x : H, ‖x‖ = 1 ∧ ⟪x, T x⟫_ℂ = c}

private theorem sptr_form_scale (T : H →L[ℂ] H) (r : ℝ) (x : H) :
    ⟪(r : ℂ) • x, T ((r : ℂ) • x)⟫_ℂ = ((r ^ 2 : ℝ) : ℂ) * ⟪x, T x⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

private theorem sptr_form_le (T : H →L[ℂ] H) {S : ℝ} (h : ∀ x : H, ‖x‖ = 1 → ‖⟪x, T x⟫_ℂ‖ ≤ S)
    (x : H) : ‖⟪x, T x⟫_ℂ‖ ≤ S * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨y, hy, hxy⟩ := sptr_unit_vector hx
    have h1 := sptr_form_scale T ‖x‖ y
    rw [← hxy] at h1
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    gcongr
    exact h y hy

private theorem sptr_form_norm (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) : ‖⟪x, T x⟫_ℂ‖ ≤ ‖T‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h := T.le_opNorm x
  rw [hx, mul_one] at h
  rwa [hx, one_mul]

variable [CompleteSpace H]

private theorem sptr_form_real {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H) :
    ((⟪x, T x⟫_ℂ).re : ℂ) = ⟪x, T x⟫_ℂ := by
  rw [← Complex.conj_eq_iff_re, inner_conj_symm]
  exact hT.isSymmetric x x

/-- **Proposition (the norm from the numerical range).** Let `T ∈ B(H)` be self-adjoint. Then
`‖T‖ = sup {|⟨x, T x⟩| : ‖x‖ = 1}`. -/
@[book "prop:sptr-numerical-norm"]
theorem sptr_numerical_norm {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ‖T‖ = sSup ((fun c : ℂ => ‖c‖) '' sptrNumericalRange T) := by
  have hb : BddAbove ((fun c : ℂ => ‖c‖) '' sptrNumericalRange T) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact sptr_form_norm T hx
  refine le_antisymm ?_ ?_
  · set S := sSup ((fun c : ℂ => ‖c‖) '' sptrNumericalRange T)
    have h0 : 0 ≤ S := Real.sSup_nonneg (by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg c)
    have h1 : ∀ x : H, ‖⟪x, T x⟫_ℂ‖ ≤ S * ‖x‖ ^ 2 :=
      sptr_form_le T fun x hx => le_csSup hb ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    refine ciSup_le fun x => ?_
    rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
    refine div_le_of_le_mul₀ (sq_nonneg _) h0 ((?_ : _ ≤ _).trans (h1 x))
    rw [ContinuousLinearMap.reApplyInnerSelf_apply,
      show ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ from hT.isSymmetric x x]
    exact Complex.abs_re_le_norm _
  · refine Real.sSup_le ?_ (norm_nonneg T)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact sptr_form_norm T hx

omit [CompleteSpace H] in
private theorem sptr_unit_bound {P : H →L[ℂ] H} (hP : IsUnit P) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖P x‖ := by
  obtain ⟨e, rfl⟩ := hP
  refine ⟨‖(↑e⁻¹ : H →L[ℂ] H)‖ + 1, by positivity, fun x => ?_⟩
  have h1 : (↑e⁻¹ : H →L[ℂ] H) ((e : H →L[ℂ] H) x) = x :=
    congr_arg (fun A : H →L[ℂ] H => A x) e.inv_mul
  calc ‖x‖ = ‖(↑e⁻¹ : H →L[ℂ] H) ((e : H →L[ℂ] H) x)‖ := by rw [h1]
    _ ≤ ‖(↑e⁻¹ : H →L[ℂ] H)‖ * ‖(e : H →L[ℂ] H) x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr; linarith

/-- The Cauchy-Schwarz inequality for the form of an operator `P ≥ 0`. -/
private theorem sptr_form_cauchy {P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (h0 : ∀ x, 0 ≤ (⟪x, P x⟫_ℂ).re) (x : H) :
    ‖P x‖ ^ 2 ≤ (‖P‖ + 1) * (⟪x, P x⟫_ℂ).re := by
  have hs : ∀ y z, ⟪P y, z⟫_ℂ = ⟪y, P z⟫_ℂ := hP.isSymmetric
  set K := ‖P‖
  have hK : 0 ≤ K := norm_nonneg P
  set t : ℝ := 1 / (K + 1) with ht
  have h1 := h0 (x - (t : ℂ) • P x)
  have h2 : (⟪x - (t : ℂ) • P x, P (x - (t : ℂ) • P x)⟫_ℂ).re =
      (⟪x, P x⟫_ℂ).re - 2 * t * ‖P x‖ ^ 2 + t ^ 2 * (⟪P x, P (P x)⟫_ℂ).re := by
    have h3 : ⟪x, P (P x)⟫_ℂ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hs, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h4 : ⟪P x, P x⟫_ℂ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal, h3, h4,
      ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    ring
  have h5 : (⟪P x, P (P x)⟫_ℂ).re ≤ K * ‖P x‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h6 := P.le_opNorm (P x)
    calc ‖P x‖ * ‖P (P x)‖ ≤ ‖P x‖ * (K * ‖P x‖) := by gcongr
      _ = K * ‖P x‖ ^ 2 := by ring
  have h7 : t ^ 2 * (⟪P x, P (P x)⟫_ℂ).re ≤ t ^ 2 * (K * ‖P x‖ ^ 2) := by gcongr
  have h8 : t * (K + 1) = 1 := by
    rw [ht]
    field_simp
  have h9 : t * ‖P x‖ ^ 2 ≤ (⟪x, P x⟫_ℂ).re := by
    have h10 : t ^ 2 * (K * ‖P x‖ ^ 2) = t * ‖P x‖ ^ 2 - t ^ 2 * ‖P x‖ ^ 2 := by
      linear_combination t * ‖P x‖ ^ 2 * h8
    nlinarith [sq_nonneg (t * ‖P x‖)]
  calc ‖P x‖ ^ 2 = (K + 1) * (t * ‖P x‖ ^ 2) := by linear_combination -‖P x‖ ^ 2 * h8
    _ ≤ _ := by gcongr

private theorem sptr_not_unit {P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (h0 : ∀ x, 0 ≤ (⟪x, P x⟫_ℂ).re)
    (h1 : ∀ δ : ℝ, 0 < δ → ∃ x : H, ‖x‖ = 1 ∧ (⟪x, P x⟫_ℂ).re < δ) : ¬ IsUnit P := by
  intro h
  obtain ⟨C, hC, h2⟩ := sptr_unit_bound h
  have hK : 0 ≤ ‖P‖ := norm_nonneg P
  obtain ⟨x, hx, h3⟩ := h1 (1 / (C ^ 2 * (‖P‖ + 1))) (by positivity)
  have h4 := h2 x
  rw [hx] at h4
  have h5 := sptr_form_cauchy hP h0 x
  have h6 : 1 ≤ C ^ 2 * ‖P x‖ ^ 2 := by
    rw [← mul_pow]
    exact one_le_pow₀ h4
  have h7 : C ^ 2 * ‖P x‖ ^ 2 ≤ C ^ 2 * ((‖P‖ + 1) * (⟪x, P x⟫_ℂ).re) := by gcongr
  rw [lt_div_iff₀ (by positivity)] at h3
  linarith

/-- **Theorem (the spectrum of a self-adjoint operator).** Let `T ∈ B(H)` be self-adjoint, and let
`a = inf {⟨x, T x⟩ : ‖x‖ = 1}` and `b = sup {⟨x, T x⟩ : ‖x‖ = 1}`. Then `σ(T) ⊆ [a, b]`, and both
`a` and `b` lie in `σ(T)`. In particular, `σ(T)` is real.

In Lean: the space `H` is not `{0}`, so that `a` and `b` are finite. The numbers `⟨x, T x⟩` are
real, which is the first part, and `a` and `b` are the infimum and the supremum of their real
parts. -/
@[book "thm:sptr-self-adjoint"]
theorem sptr_self_adjoint [Nontrivial H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a b : ℝ}
    (ha : a = sInf (Complex.re '' sptrNumericalRange T))
    (hb : b = sSup (Complex.re '' sptrNumericalRange T)) :
    (∀ c ∈ sptrNumericalRange T, c.im = 0) ∧
    sptrSpectrum T ⊆ (fun r : ℝ => (r : ℂ)) '' Icc a b ∧
    (a : ℂ) ∈ sptrSpectrum T ∧ (b : ℂ) ∈ sptrSpectrum T := by
  have hs : ∀ y z, ⟪T y, z⟫_ℂ = ⟪y, T z⟫_ℂ := hT.isSymmetric
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  obtain ⟨u₀, hu₀, -⟩ := sptr_unit_vector hx₀
  have hne : (Complex.re '' sptrNumericalRange T).Nonempty := ⟨_, _, ⟨u₀, hu₀, rfl⟩, rfl⟩
  have hbb : BddBelow (Complex.re '' sptrNumericalRange T) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (sptr_form_norm T hx))
  have hba : BddAbove (Complex.re '' sptrNumericalRange T) := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (Complex.re_le_norm _).trans (sptr_form_norm T hx)
  have h1 : ∀ x : H, ‖x‖ = 1 → (⟪x, T x⟫_ℂ).re ∈ Icc a b := fun x hx =>
    ⟨ha ▸ csInf_le hbb ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hb ▸ le_csSup hba ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
  have h2 : ∀ (r : ℝ) (x : H), (⟪x, (algebraMap ℂ (H →L[ℂ] H) r - T) x⟫_ℂ).re =
      r * ‖x‖ ^ 2 - (⟪x, T x⟫_ℂ).re := by
    intro r x
    rw [sptr_alg_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.sub_re, Complex.re_ofReal_mul]
    norm_cast
  have h3 : ∀ x : H, (⟪x, T x⟫_ℂ).re ∈ Icc (a * ‖x‖ ^ 2) (b * ‖x‖ ^ 2) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨y, hy, hxy⟩ := sptr_unit_vector hx
      have h4 := sptr_form_scale T ‖x‖ y
      rw [← hxy] at h4
      rw [h4, Complex.re_ofReal_mul, mul_comm a, mul_comm b]
      have h5 := h1 y hy
      exact ⟨mul_le_mul_of_nonneg_left h5.1 (sq_nonneg _),
        mul_le_mul_of_nonneg_left h5.2 (sq_nonneg _)⟩
  have h4 : ∀ r : ℝ, IsSelfAdjoint (algebraMap ℂ (H →L[ℂ] H) r - T) := fun r => by
    refine IsSelfAdjoint.sub ?_ hT
    rw [isSelfAdjoint_iff, ← algebraMap_star_comm]
    congr 1
  refine ⟨?_, fun z hz => ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    rw [← sptr_form_real hT x, Complex.ofReal_im]
  · by_contra hK
    set K : Set ℂ := (fun r : ℝ => (r : ℂ)) '' Icc a b
    have hKc : IsClosed K := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    have hKn : K.Nonempty := ⟨_, _, h1 u₀ hu₀, rfl⟩
    have hd : 0 < Metric.infDist z K := (hKc.notMem_iff_infDist_pos hKn).mp hK
    refine hz (ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
      (c := ⟨Metric.infDist z K, hd.le⟩) hd fun x => ?_)
    change ‖x‖ ^ 2 * Metric.infDist z K ≤ ‖⟪(algebraMap ℂ (H →L[ℂ] H) z - T) x, x⟫_ℂ‖
    rw [← inner_conj_symm, RCLike.norm_conj]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨y, hy, hxy⟩ := sptr_unit_vector hx
    have h5 := sptr_form_scale (algebraMap ℂ (H →L[ℂ] H) z - T) ‖x‖ y
    rw [← hxy] at h5
    rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    have h6 : ⟪y, (algebraMap ℂ (H →L[ℂ] H) z - T) y⟫_ℂ = z - ((⟪y, T y⟫_ℂ).re : ℂ) := by
      rw [sptr_alg_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hy,
        sptr_form_real hT]
      simp
    rw [h6, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨_, h1 y hy, rfl⟩
  · have h5 : IsSelfAdjoint (-(algebraMap ℂ (H →L[ℂ] H) a - T)) := (h4 a).neg
    have h6 : ∀ x : H, (⟪x, (-(algebraMap ℂ (H →L[ℂ] H) a - T)) x⟫_ℂ).re =
        (⟪x, T x⟫_ℂ).re - a * ‖x‖ ^ 2 := by
      intro x
      rw [neg_apply, inner_neg_right, Complex.neg_re, h2]
      ring
    refine fun h => sptr_not_unit h5 (fun x => ?_) (fun δ hδ => ?_) h.neg
    · rw [h6]
      exact sub_nonneg.mpr (h3 x).1
    · obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h7⟩ := exists_lt_of_csInf_lt hne
        (show sInf (Complex.re '' sptrNumericalRange T) < a + δ by linarith)
      refine ⟨x, hx, ?_⟩
      rw [h6, hx]
      linarith
  · refine fun h => sptr_not_unit (h4 b) (fun x => ?_) (fun δ hδ => ?_) h
    · rw [h2]
      exact sub_nonneg.mpr (h3 x).2
    · obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h7⟩ := exists_lt_of_lt_csSup hne
        (show b - δ < sSup (Complex.re '' sptrNumericalRange T) by linarith)
      refine ⟨x, hx, ?_⟩
      rw [h2, hx]
      linarith

/-- The range of `z - T` is dense if and only if `z̄ - T*` is one to one. -/
theorem sptr_dense_iff (T : H →L[ℂ] H) (z : ℂ) :
    (DenseRange fun x => z • x - T x) ↔ ∀ y : H, (T†) y = conj z • y → y = 0 := by
  set A : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - T
  have h1 : (DenseRange fun x => z • x - T x) ↔ A.range.topologicalClosure = ⊤ :=
    (Submodule.dense_iff_topologicalClosure_eq_top (s := A.range))
  have h2 : ∀ y : H, y ∈ A.rangeᗮ ↔ (T†) y = conj z • y := by
    intro y
    have h3 : ∀ x : H, ⟪A x, y⟫_ℂ = ⟪x, conj z • y - (T†) y⟫_ℂ := fun x => by
      rw [sptr_alg_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right]
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      have h4 : conj z • y - (T†) y = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), ← h3]
        exact h _ ⟨_, rfl⟩
      exact (sub_eq_zero.mp h4).symm
    · rintro h _ ⟨x, rfl⟩
      refine (h3 x).trans ?_
      rw [h, sub_self, inner_zero_right]
  rw [h1, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact forall_congr' fun y => by rw [h2]

/-- **Theorem (normal operators).** Let `T ∈ B(H)` be normal.

1. `‖T x‖ = ‖T* x‖` for each `x ∈ H`, and `ker (z - T) = ker (z̄ - T*)` for each `z ∈ ℂ`.
2. `T` has no residual spectrum.
3. `‖T²‖ = ‖T‖²`, and `r(T) = ‖T‖`. -/
@[book "thm:sptr-normal-radius"]
theorem sptr_normal_radius {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    ((∀ x, ‖T x‖ = ‖(T†) x‖) ∧ ∀ (z : ℂ) (x : H), z • x - T x = 0 ↔ conj z • x - (T†) x = 0) ∧
    sptrResidual T = ∅ ∧ ‖T ^ 2‖ = ‖T‖ ^ 2 ∧ sptrRadius T = ‖T‖ := by
  have h1 : ∀ x, ‖T x‖ = ‖(T†) x‖ := ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hT
  have h2 : ∀ (z : ℂ) (x : H), z • x - T x = 0 ↔ conj z • x - (T†) x = 0 := by
    intro z x
    have h3 : ‖z • x - T x‖ ^ 2 = ‖conj z • x - (T†) x‖ ^ 2 := by
      have h4 : ⟪conj z • x, (T†) x⟫_ℂ = conj ⟪z • x, T x⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm, map_smul, inner_smul_left,
          inner_smul_right, Complex.conj_conj]
      rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), h4, h1, norm_smul, norm_smul,
        RCLike.norm_conj, RCLike.conj_re]
    rw [← norm_eq_zero, ← norm_eq_zero (a := conj z • x - (T†) x),
      ← sq_eq_zero_iff (a := ‖z • x - T x‖), h3, sq_eq_zero_iff]
  refine ⟨⟨h1, h2⟩, ?_, ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun z hz => hz.2 ((sptr_dense_iff T z).mpr fun y hy => ?_)
    have h3 : z • y - T y = 0 := (h2 z y).mpr (sub_eq_zero.mpr hy.symm)
    refine hz.1 ?_
    change z • y - T y = z • 0 - T 0
    rw [h3, smul_zero, map_zero, sub_zero]
  · have h3 : ‖T ^ 2‖ = ‖T† ∘L T‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        have h4 : ‖(T ^ 2) x‖ = ‖(T† ∘L T) x‖ := by
          rw [sq]
          exact h1 (T x)
        rw [h4]
        exact ContinuousLinearMap.le_opNorm _ x
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
        have h4 : ‖(T† ∘L T) x‖ = ‖(T ^ 2) x‖ := by
          rw [sq]
          exact (h1 (T x)).symm
        rw [h4]
        exact ContinuousLinearMap.le_opNorm _ x
    rw [h3, ContinuousLinearMap.norm_adjoint_comp_self, sq]
  · rcases subsingleton_or_nontrivial H with hH | hH
    · have h3 : T = 0 := ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
      have h4 : sptrSpectrum T = ∅ := spectrum.of_subsingleton T
      rw [sptrRadius, h4, image_empty, Real.sSup_empty, h3, norm_zero]
    · have h3 := IsStarNormal.spectralRadius_eq_nnNorm T
      obtain ⟨h4, h5⟩ := sptr_radius_spec T
      have h0 : 0 ≤ sptrRadius T := by
        obtain ⟨w, -, h6⟩ := h4.1
        rw [← h6]
        exact norm_nonneg w
      rw [h5] at h3
      have h6 := congr_arg ENNReal.toReal h3
      rw [ENNReal.toReal_ofReal h0] at h6
      exact h6

end SelfAdjoint

/-! ### The shifts on `ℓ²` -/

section Shifts

/-- The sequence `(0, x₀, x₁, …)`. -/
def sptrShiftSeq (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

private theorem sptr_two_pos : 0 < (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat]
  exact two_pos

private theorem sptr_tail_mem {x : ℕ → ℂ} (h : Memℓp x 2) : Memℓp (fun n => x (n + 1)) 2 :=
  memℓp_gen ((summable_nat_add_iff 1).mpr (h.summable sptr_two_pos))

private theorem sptr_shift_mem {x : ℕ → ℂ} (h : Memℓp x 2) : Memℓp (sptrShiftSeq x) 2 :=
  memℓp_gen ((summable_nat_add_iff 1).mp (h.summable sptr_two_pos))

/-- The right shift `S (x₁, x₂, x₃, …) = (0, x₁, x₂, …)` on the space `ℓ²` with complex scalars. -/
noncomputable def sptrRight : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨sptrShiftSeq x, sptr_shift_mem (lp.memℓp x)⟩
      map_add' := fun x y => lp.ext <| funext fun n => by
        rcases n with _ | n
        · exact (add_zero (0 : ℂ)).symm
        · rfl
      map_smul' := fun c x => lp.ext <| funext fun n => by
        rcases n with _ | n
        · exact (mul_zero c).symm
        · rfl } 1 fun x => by
    change ‖(⟨sptrShiftSeq x, sptr_shift_mem (lp.memℓp x)⟩ : lp (fun _ : ℕ => ℂ) 2)‖ ≤ 1 * ‖x‖
    rw [one_mul, lp.norm_eq_tsum_rpow sptr_two_pos, lp.norm_eq_tsum_rpow sptr_two_pos,
      ((sptr_shift_mem (lp.memℓp x)).summable sptr_two_pos).tsum_eq_zero_add]
    simp [sptrShiftSeq]

/-- The left shift `S* (x₁, x₂, x₃, …) = (x₂, x₃, x₄, …)` on the space `ℓ²` with complex
scalars. -/
noncomputable def sptrLeft : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + 1), sptr_tail_mem (lp.memℓp x)⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl } 1 fun x => by
    change ‖(⟨fun n => x (n + 1), sptr_tail_mem (lp.memℓp x)⟩ : lp (fun _ : ℕ => ℂ) 2)‖ ≤ 1 * ‖x‖
    rw [one_mul]
    refine lp.norm_le_of_tsum_le sptr_two_pos (norm_nonneg x) ?_
    rw [lp.norm_rpow_eq_tsum sptr_two_pos x,
      ((lp.memℓp x).summable sptr_two_pos).tsum_eq_zero_add]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

theorem sptrRight_zero (x : lp (fun _ : ℕ => ℂ) 2) : sptrRight x 0 = 0 := rfl

theorem sptrRight_succ (x : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) : sptrRight x (n + 1) = x n := rfl

theorem sptrLeft_apply (x : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) : sptrLeft x n = x (n + 1) := rfl

/-- The left shift is the adjoint of the right shift. -/
theorem sptrRight_adjoint : sptrRight† = sptrLeft := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
  have hs : Summable fun n => ⟪x n, sptrRight y n⟫_ℂ := lp.summable_inner x (sptrRight y)
  have h : (∑' n, ⟪x n, sptrRight y n⟫_ℂ) =
      ⟪x 0, sptrRight y 0⟫_ℂ + ∑' n, ⟪x (n + 1), sptrRight y (n + 1)⟫_ℂ := hs.tsum_eq_zero_add
  rw [sptrRight_zero, inner_zero_right, zero_add] at h
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, h]
  exact tsum_congr fun n => by rw [sptrRight_succ, sptrLeft_apply]

theorem sptrLeft_adjoint : sptrLeft† = sptrRight := by
  rw [← sptrRight_adjoint, ContinuousLinearMap.adjoint_adjoint]

private theorem sptr_right_eigen {z : ℂ} {x : lp (fun _ : ℕ => ℂ) 2}
    (h : sptrRight x = z • x) : x = 0 := by
  have h0 : z * x 0 = 0 := (congr_arg (fun y : lp (fun _ : ℕ => ℂ) 2 => y 0) h).symm
  have h1 : ∀ n, z * x (n + 1) = x n := fun n =>
    (congr_arg (fun y : lp (fun _ : ℕ => ℂ) 2 => y (n + 1)) h).symm
  have h2 : ∀ n, x n = 0 := by
    rcases eq_or_ne z 0 with rfl | hz
    · intro n
      rw [← h1 n, zero_mul]
    · intro n
      induction n with
      | zero => exact (mul_eq_zero.mp h0).resolve_left hz
      | succ n ih => exact (mul_eq_zero.mp ((h1 n).trans ih)).resolve_left hz
  exact lp.ext (funext h2)

private theorem sptr_left_eigen {z : ℂ} (hz : 1 ≤ ‖z‖) {x : lp (fun _ : ℕ => ℂ) 2}
    (h : sptrLeft x = z • x) : x = 0 := by
  have h1 : ∀ n, x (n + 1) = z * x n := fun n =>
    congr_arg (fun y : lp (fun _ : ℕ => ℂ) 2 => y n) h
  have h2 : ∀ n, x n = z ^ n * x 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [h1, ih, pow_succ]; ring
  have h3 : ∀ n, ‖x 0‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x n‖ ^ (2 : ℝ≥0∞).toReal := fun n => by
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ sptr_two_pos.le
    rw [h2 n, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
  have h4 : ‖x 0‖ ^ (2 : ℝ≥0∞).toReal ≤ 0 :=
    ge_of_tendsto' ((lp.memℓp x).summable sptr_two_pos).tendsto_atTop_zero h3
  have h5 : x 0 = 0 := by
    by_contra h6
    exact absurd (Real.rpow_pos_of_pos (norm_pos_iff.mpr h6) (2 : ℝ≥0∞).toReal) h4.not_gt
  exact lp.ext (funext fun n => by rw [h2 n, h5, mul_zero]; rfl)

private theorem sptr_pow_mem {z : ℂ} (hz : ‖z‖ < 1) : Memℓp (fun n : ℕ => z ^ n) 2 := by
  refine memℓp_gen ?_
  have h1 : ∀ n : ℕ, ‖z ^ n‖ ^ (2 : ℝ≥0∞).toReal = (‖z‖ ^ 2) ^ n := fun n => by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [h1]
  exact summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ (norm_nonneg z) hz two_ne_zero)

/-- The vector `(1, z, z², …)` of `ℓ²`, for `|z| < 1`. -/
noncomputable def sptrGeometric (z : ℂ) (hz : ‖z‖ < 1) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨fun n => z ^ n, sptr_pow_mem hz⟩

theorem sptrGeometric_eigen (z : ℂ) (hz : ‖z‖ < 1) :
    sptrGeometric z hz ≠ 0 ∧ sptrLeft (sptrGeometric z hz) = z • sptrGeometric z hz := by
  constructor
  · intro h
    have h1 : z ^ 0 = 0 := congr_arg (fun y : lp (fun _ : ℕ => ℂ) 2 => y 0) h
    exact one_ne_zero ((pow_zero z).symm.trans h1)
  · exact lp.ext (funext fun n => pow_succ' z n)

private theorem sptr_disc {T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2} (hT : ‖T‖ ≤ 1)
    (h : ∀ z : ℂ, ‖z‖ < 1 → z ∈ sptrSpectrum T) : sptrSpectrum T = Metric.closedBall 0 1 := by
  obtain ⟨-, -, h1, h2, -, -⟩ := sptr_closed_bounded T
  refine (h2.trans (Metric.closedBall_subset_closedBall hT)).antisymm ?_
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_minimal (fun z hz => h z (mem_ball_zero_iff.mp hz)) h1

private theorem sptr_left_dense (z : ℂ) : DenseRange fun x => z • x - sptrLeft x := by
  refine (sptr_dense_iff sptrLeft z).mpr fun y hy => ?_
  rw [sptrLeft_adjoint] at hy
  exact sptr_right_eigen hy

private theorem sptr_left_ball {z : ℂ} : z ∈ sptrPoint sptrLeft ↔ ‖z‖ < 1 := by
  rw [sptr_point_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact not_le.mp fun h1 => hx (sptr_left_eigen h1 h)
  · exact fun h => ⟨_, sptrGeometric_eigen z h⟩

/-- **Proposition (the spectrum of the left shift).** For the left shift `S*` on `ℓ²`, `σ(S*)` is
the closed unit disc. The point spectrum is the open unit disc, with the eigenvectors
`(1, z, z², …)`, the continuous spectrum is the unit circle, and the residual spectrum is
empty. -/
@[book "prop:sptr-left-shift"]
theorem sptr_left_shift :
    sptrSpectrum sptrLeft = Metric.closedBall 0 1 ∧ sptrPoint sptrLeft = Metric.ball 0 1 ∧
    (∀ z hz, sptrLeft (sptrGeometric z hz) = z • sptrGeometric z hz) ∧
    sptrContinuous sptrLeft = Metric.sphere 0 1 ∧ sptrResidual sptrLeft = ∅ := by
  have h0 : ‖sptrLeft‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h1 : sptrSpectrum sptrLeft = Metric.closedBall 0 1 := sptr_disc h0 fun z hz => by
    rw [sptr_spectrum_eq]
    exact Or.inl (Or.inl (sptr_left_ball.mpr hz))
  have h2 : sptrPoint sptrLeft = Metric.ball 0 1 := by
    ext z
    rw [sptr_left_ball, mem_ball_zero_iff]
  have h3 : sptrResidual sptrLeft = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (sptr_left_dense z)
  refine ⟨h1, h2, fun z hz => (sptrGeometric_eigen z hz).2, ?_, h3⟩
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    have h4 : z ∈ sptrSpectrum sptrLeft := by
      rw [sptr_spectrum_eq]
      exact Or.inl (Or.inr h)
    rw [h1, mem_closedBall_zero_iff] at h4
    exact h4.antisymm (not_lt.mp fun h5 => sptr_left_ball.mpr h5 h.1)
  · intro h
    have h4 : z ∈ sptrSpectrum sptrLeft := by
      rw [h1, mem_closedBall_zero_iff]
      exact h.le
    rw [sptr_spectrum_eq, h3, union_empty] at h4
    exact h4.resolve_left fun h5 => (sptr_left_ball.mp h5).ne h

/-- **Proposition (the spectrum of the right shift).** For the right shift `S` on `ℓ²`, `σ(S)` is
the closed unit disc. The point spectrum is empty, the residual spectrum is the open unit disc, and
the continuous spectrum is the unit circle. -/
@[book "prop:sptr-shift"]
theorem sptr_shift :
    sptrSpectrum sptrRight = Metric.closedBall 0 1 ∧ sptrPoint sptrRight = ∅ ∧
    sptrResidual sptrRight = Metric.ball 0 1 ∧
    sptrContinuous sptrRight = Metric.sphere 0 1 := by
  have h0 : ‖sptrRight‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h2 : sptrPoint sptrRight = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨x, hx, h⟩ := (sptr_point_iff _ _).mp hz
    exact hx (sptr_right_eigen h)
  have hi : ∀ z : ℂ, Function.Injective fun x => z • x - sptrRight x := fun z =>
    not_not.mp fun h => (h2 ▸ (show z ∈ sptrPoint sptrRight from h) : z ∈ (∅ : Set ℂ)).elim
  have hd : ∀ z : ℂ, (DenseRange fun x => z • x - sptrRight x) ↔ 1 ≤ ‖z‖ := by
    intro z
    rw [sptr_dense_iff, sptrRight_adjoint]
    constructor
    · intro h
      refine not_lt.mp fun h1 => ?_
      have h3 : ‖conj z‖ < 1 := by rwa [RCLike.norm_conj]
      obtain ⟨h4, h5⟩ := sptrGeometric_eigen _ h3
      exact h4 (h _ h5)
    · intro h y hy
      exact sptr_left_eigen (by rwa [RCLike.norm_conj]) hy
  have hr : ∀ z : ℂ, z ∈ sptrResidual sptrRight ↔ ‖z‖ < 1 := fun z =>
    ⟨fun h => not_le.mp fun h1 => h.2 ((hd z).mpr h1),
      fun h => ⟨hi z, fun h1 => h.not_ge ((hd z).mp h1)⟩⟩
  have h1 : sptrSpectrum sptrRight = Metric.closedBall 0 1 := sptr_disc h0 fun z hz => by
    rw [sptr_spectrum_eq]
    exact Or.inr ((hr z).mpr hz)
  refine ⟨h1, h2, ?_, ?_⟩
  · ext z
    rw [hr, mem_ball_zero_iff]
  · ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · intro h
      have h4 : z ∈ sptrSpectrum sptrRight := by
        rw [sptr_spectrum_eq]
        exact Or.inl (Or.inr h)
      rw [h1, mem_closedBall_zero_iff] at h4
      exact h4.antisymm ((hd z).mp h.2.1)
    · intro h
      have h4 : z ∈ sptrSpectrum sptrRight := by
        rw [h1, mem_closedBall_zero_iff]
        exact h.le
      rw [sptr_spectrum_eq, h2, empty_union] at h4
      exact h4.resolve_right fun h5 => ((hr z).mp h5).ne h

end Shifts

/-! ### Multiplication by the variable -/

section Multiplication

open MeasureTheory

private theorem sptr_unit_real : unitVol.real univ = 1 := by
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one]

private theorem sptr_unit_prob : IsProbabilityMeasure unitVol :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- The constant function `1` in `L²[0, 1]`. -/
private noncomputable def sptrOne : Lp ℂ 2 unitVol :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top unitVol _) (1 : ℂ)

private theorem sptrOne_coe : sptrOne =ᵐ[unitVol] fun _ => (1 : ℂ) := by
  refine indicatorConstLp_coeFn.trans (Eventually.of_forall fun x => ?_)
  exact indicator_of_mem (mem_univ x) _

private theorem sptrOne_norm : ‖sptrOne‖ = 1 := by
  rw [sptrOne, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, sptr_unit_real,
    Real.one_rpow, norm_one, mul_one]

private theorem sptr_L2_nontrivial : Nontrivial (Lp ℂ 2 unitVol) :=
  ⟨sptrOne, 0, fun h => by simpa [h] using sptrOne_norm⟩

private theorem sptr_var_mem : MemLp (fun x : ℝ => (x : ℂ)) ∞ unitVol := by
  refine memLp_top_of_bound Complex.continuous_ofReal.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
  exact hx.2

/-- The operator `(M f)(x) = x f(x)` on the space `L²[0, 1]` with complex scalars. -/
noncomputable def sptrMulVar : Lp ℂ 2 unitVol →L[ℂ] Lp ℂ 2 unitVol :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL unitVol ∞ 2 2 (sptr_var_mem.toLp fun x : ℝ => (x : ℂ))

theorem sptrMulVar_apply (f : Lp ℂ 2 unitVol) :
    sptrMulVar f =ᵐ[unitVol] fun x => (x : ℂ) * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (sptr_var_mem.toLp fun x : ℝ => (x : ℂ)) f, sptr_var_mem.coeFn_toLp] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

private theorem sptr_mul_self_adjoint : IsSelfAdjoint sptrMulVar := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g => ?_
  change ⟪sptrMulVar f, g⟫_ℂ = ⟪f, sptrMulVar g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sptrMulVar_apply f, sptrMulVar_apply g] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  have h3 : (starRingEnd ℂ) (x : ℂ) = x := Complex.conj_ofReal x
  rw [h3]
  ring

private theorem sptr_mul_eigen {z : ℂ} {f : Lp ℂ 2 unitVol} (h : sptrMulVar f = z • f) :
    f = 0 := by
  refine Lp.ext ?_
  have h0 : ∀ᵐ x ∂unitVol, x ≠ z.re := compl_mem_ae_iff.mpr (measure_singleton z.re)
  filter_upwards [sptrMulVar_apply f, Lp.coeFn_smul z f, Lp.coeFn_zero ℂ 2 unitVol, h0]
    with x h1 h2 h3 h4
  rw [h, h2, Pi.smul_apply, smul_eq_mul] at h1
  rw [h3, Pi.zero_apply]
  have h5 : (z - x) * f x = 0 := by rw [sub_mul, h1, sub_self]
  refine (mul_eq_zero.mp h5).resolve_left fun h6 => h4 ?_
  rw [sub_eq_zero.mp h6, Complex.ofReal_re]

private theorem sptr_mul_range {c : ℂ} (hc : c ∈ sptrNumericalRange sptrMulVar) :
    c.re ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, hf, rfl⟩ := hc
  constructor
  · have h1 : ⟪f, sptrMulVar f⟫_ℂ = ((∫ x, x * ‖f x‖ ^ 2 ∂unitVol : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [sptrMulVar_apply f] with x h
      rw [h, RCLike.inner_apply, mul_assoc]
      have h2 : f x * (starRingEnd ℂ) (f x) = (‖f x‖ : ℂ) ^ 2 := RCLike.mul_conj (f x)
      rw [h2]
      push_cast
      rfl
    rw [h1, Complex.ofReal_re]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg hx.1 (by positivity)
  · refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hf, one_mul, ← hf]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [sptrMulVar_apply f, ae_restrict_mem measurableSet_Icc] with x h hx
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2

private theorem sptr_mul_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (c : ℂ) ∈ sptrSpectrum sptrMulVar := by
  intro hu
  obtain ⟨C, hC, hb⟩ := sptr_unit_bound (spectrum.mem_resolventSet_iff.mp hu)
  set e : ℝ := (2 * C)⁻¹
  have he : 0 < e := by positivity
  let f : Lp ℂ 2 unitVol := indicatorConstLp 2 (measurableSet_Icc (a := c - e) (b := c + e))
    (measure_ne_top unitVol _) (1 : ℂ)
  have h1 : 0 < unitVol.real (Icc (c - e) (c + e)) := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc,
      Real.volume_Icc]
    have h2 : (c - e) ⊔ 0 < (c + e) ⊓ 1 :=
      sup_lt_iff.mpr ⟨lt_inf_iff.mpr ⟨by linarith, by linarith [hc.2]⟩,
        lt_inf_iff.mpr ⟨by linarith [hc.1], one_pos⟩⟩
    rw [ENNReal.toReal_ofReal (sub_pos.mpr h2).le]
    exact sub_pos.mpr h2
  have h2 : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    exact Real.rpow_pos_of_pos h1 _
  have h3 : ‖(c : ℂ) • f - sptrMulVar f‖ ≤ e * ‖f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub ((c : ℂ) • f) (sptrMulVar f), Lp.coeFn_smul (c : ℂ) f,
      sptrMulVar_apply f, indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_Icc (a := c - e) (b := c + e))
        (hμs := measure_ne_top unitVol _) (c := (1 : ℂ))] with x g1 g2 g3 g4
    have g5 : f x = (Icc (c - e) (c + e)).indicator (fun _ => (1 : ℂ)) x := g4
    rw [g1, Pi.sub_apply, g2, Pi.smul_apply, g3, smul_eq_mul, ← sub_mul, norm_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ Icc (c - e) (c + e)
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rw [g5, indicator_of_notMem hx, norm_zero, mul_zero, mul_zero]
  have h4 : ‖f‖ ≤ C * (e * ‖f‖) := (hb f).trans (mul_le_mul_of_nonneg_left h3 hC.le)
  have h5 : C * (e * ‖f‖) = ‖f‖ / 2 := by
    simp only [e]
    field_simp
  linarith

/-- **Proposition (the spectrum of `M`).** For the multiplication `M` on `L²[0, 1]`,
`σ(M) = σ_c(M) = [0, 1]`. -/
@[book "prop:sptr-multiplication"]
theorem sptr_multiplication :
    sptrSpectrum sptrMulVar = (fun r : ℝ => (r : ℂ)) '' Icc 0 1 ∧
    sptrContinuous sptrMulVar = (fun r : ℝ => (r : ℂ)) '' Icc 0 1 := by
  have h1 : sptrSpectrum sptrMulVar = (fun r : ℝ => (r : ℂ)) '' Icc 0 1 := by
    have := sptr_L2_nontrivial
    refine Subset.antisymm ?_ ?_
    · refine (sptr_self_adjoint sptr_mul_self_adjoint rfl rfl).2.1.trans (image_mono ?_)
      refine Icc_subset_Icc (Real.sInf_nonneg ?_) (Real.sSup_le ?_ zero_le_one)
      · rintro _ ⟨c, hc, rfl⟩
        exact (sptr_mul_range hc).1
      · rintro _ ⟨c, hc, rfl⟩
        exact (sptr_mul_range hc).2
    · rintro _ ⟨c, hc, rfl⟩
      exact sptr_mul_mem hc
  have h2 : sptrPoint sptrMulVar = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨x, hx, h⟩ := (sptr_point_iff _ _).mp hz
    exact hx (sptr_mul_eigen h)
  have h3 : sptrResidual sptrMulVar = ∅ := eq_empty_of_forall_notMem fun z hz => by
    refine hz.2 ((sptr_dense_iff _ z).mpr fun y hy => ?_)
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp sptr_mul_self_adjoint] at hy
    exact sptr_mul_eigen hy
  refine ⟨h1, ?_⟩
  rw [← h1, sptr_spectrum_eq, h2, h3, empty_union, union_empty]

end Multiplication

/-! ### The Volterra operator -/

section Volterra

open MeasureTheory

private theorem sptr_L2_integrable (f : Lp ℂ 2 unitVol) : Integrable f unitVol :=
  (Lp.memLp f).integrable one_le_two

private theorem sptr_L2_interval (f : Lp ℂ 2 unitVol) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume x y := by
  have h1 : IntegrableOn f (Icc 0 1) volume := sptr_L2_integrable f
  rw [intervalIntegrable_iff]
  exact h1.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy))

private theorem sptr_zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one

private theorem sptr_one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one

private theorem sptr_prim_congr {f g : ℝ → ℂ} (h : f =ᵐ[unitVol] g) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∫ y in (0 : ℝ)..x, f y = ∫ y in (0 : ℝ)..x, g y := by
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset ?_ h)
  exact fun y hy => ⟨hy.1.le, hy.2.trans hx.2⟩

private theorem sptr_prim_continuous (f : Lp ℂ 2 unitVol) :
    ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, f y) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (sptr_L2_interval f sptr_zero_mem sptr_one_mem) left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at h

private theorem sptr_norm_integral (f : Lp ℂ 2 unitVol) : ∫ x, ‖f x‖ ∂unitVol ≤ ‖f‖ := by
  have := sptr_unit_prob
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two

private theorem sptr_prim_bound (f : Lp ℂ 2 unitVol) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖∫ y in (0 : ℝ)..x, f y‖ ≤ ‖f‖ := by
  refine le_trans ?_ (sptr_norm_integral f)
  rw [intervalIntegral.integral_of_le hx.1]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_set (sptr_L2_integrable f).norm
    (Eventually.of_forall fun y => norm_nonneg _) (Eventually.of_forall fun y hy => ?_)
  exact ⟨hy.1.le, hy.2.trans hx.2⟩

private theorem sptr_prim_memLp (f : Lp ℂ 2 unitVol) :
    MemLp (fun x => ∫ y in (0 : ℝ)..x, f y) 2 unitVol := by
  refine MemLp.of_bound ((sptr_prim_continuous f).aestronglyMeasurable measurableSet_Icc) ‖f‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact sptr_prim_bound f hx

private theorem sptr_norm_le {g : Lp ℂ 2 unitVol} {C : ℝ} (h : ∀ᵐ x ∂unitVol, ‖g x‖ ≤ C) :
    ‖g‖ ≤ C := by
  have h1 : ‖g‖ ≤ C * ‖sptrOne‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h, sptrOne_coe] with x h2 h3
    rw [h3, norm_one, mul_one]
    exact h2
  rwa [sptrOne_norm, mul_one] at h1

/-- The Volterra operator `(V f)(x) = ∫₀ˣ f(y) dy` on the space `L²[0, 1]` with complex scalars. -/
noncomputable def sptrVolterra : Lp ℂ 2 unitVol →L[ℂ] Lp ℂ 2 unitVol :=
  LinearMap.mkContinuous
    { toFun := fun f => (sptr_prim_memLp f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [sptr_prim_congr (Lp.coeFn_add f g) hx]
        exact intervalIntegral.integral_add (sptr_L2_interval f sptr_zero_mem hx)
          (sptr_L2_interval g sptr_zero_mem hx)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [sptr_prim_congr (Lp.coeFn_smul c f) hx]
        exact intervalIntegral.integral_smul c _ } 1 fun f => by
    change ‖(sptr_prim_memLp f).toLp _‖ ≤ 1 * ‖f‖
    rw [one_mul]
    refine sptr_norm_le ?_
    filter_upwards [(sptr_prim_memLp f).coeFn_toLp, ae_restrict_mem measurableSet_Icc] with x h hx
    rw [h]
    exact sptr_prim_bound f hx

theorem sptrVolterra_apply (f : Lp ℂ 2 unitVol) :
    sptrVolterra f =ᵐ[unitVol] fun x => ∫ y in (0 : ℝ)..x, f y :=
  (sptr_prim_memLp f).coeFn_toLp

private theorem sptr_volterra_pow (n : ℕ) (f : Lp ℂ 2 unitVol) :
    ∀ᵐ x ∂unitVol, ‖(sptrVolterra ^ (n + 1)) f x‖ ≤ x ^ n / n.factorial * ‖f‖ := by
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    filter_upwards [sptrVolterra_apply f, ae_restrict_mem measurableSet_Icc] with x h hx
    rw [h, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact sptr_prim_bound f hx
  | succ n ih =>
    set g := (sptrVolterra ^ (n + 1)) f
    have h1 : (sptrVolterra ^ (n + 1 + 1)) f = sptrVolterra g := by
      rw [pow_succ' sptrVolterra (n + 1)]
      rfl
    rw [h1]
    filter_upwards [sptrVolterra_apply g, ae_restrict_mem measurableSet_Icc] with x h hx
    rw [h]
    have h2 : ∀ᵐ y : ℝ, y ∈ Ioc 0 x → ‖g y‖ ≤ y ^ n / n.factorial * ‖f‖ := by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      refine ae_restrict_of_ae_restrict_of_subset ?_ ih
      exact fun y hy => ⟨hy.1.le, hy.2.trans hx.2⟩
    have h3 : Continuous fun y : ℝ => y ^ n / n.factorial * ‖f‖ := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.1 h2
      (h3.intervalIntegrable 0 x)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul, div_div,
      Nat.cast_succ]

private theorem sptr_volterra_norm (n : ℕ) :
    ‖sptrVolterra ^ (n + 1)‖ ≤ 1 / (n.factorial : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => sptr_norm_le ?_
  filter_upwards [sptr_volterra_pow n f, ae_restrict_mem measurableSet_Icc] with x h hx
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (by positivity)

private theorem sptr_volterra_spectrum {z : ℂ} (hz : z ∈ sptrSpectrum sptrVolterra) : z = 0 := by
  by_contra h0
  have h1 : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have h2 : ∀ n : ℕ, ‖z‖ ≤ ‖z‖⁻¹ ^ n / (n.factorial : ℝ) := fun n => by
    have h3 : z ^ (n + 1) ∈ sptrSpectrum (sptrVolterra ^ (n + 1)) :=
      spectrum.pow_mem_pow sptrVolterra (n + 1) hz
    have h4 := (sptr_closed_bounded (sptrVolterra ^ (n + 1))).2.2.2.1 h3
    rw [mem_closedBall_zero_iff, norm_pow] at h4
    have h5 := h4.trans (sptr_volterra_norm n)
    calc ‖z‖ = ‖z‖⁻¹ ^ n * ‖z‖ ^ (n + 1) := by
          rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h1.ne', one_pow, one_mul]
      _ ≤ ‖z‖⁻¹ ^ n * (1 / (n.factorial : ℝ)) := by gcongr
      _ = _ := mul_one_div _ _
  exact h1.not_ge (ge_of_tendsto' (FloorSemiring.tendsto_pow_div_factorial_atTop ‖z‖⁻¹) h2)

private theorem sptr_volterra_const {f : Lp ℂ 2 unitVol} {c : ℂ}
    (h : sptrVolterra f =ᵐ[unitVol] fun _ => c) : f = 0 := by
  have h1 : EqOn (fun x => ∫ y in (0 : ℝ)..x, f y) (fun _ => c) (Icc 0 1) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one ((sptrVolterra_apply f).symm.trans h)
      (sptr_prim_continuous f) continuousOn_const
  have h2 : ∀ᵐ x ∂unitVol, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, f y) (f x) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(sptr_L2_interval f sptr_zero_mem sptr_one_mem).ae_hasDerivAt_integral]
      with x h3 h4
    rw [uIcc_of_le zero_le_one] at h3
    exact h3 h4 0 sptr_zero_mem
  have h3 : ∀ᵐ x ∂unitVol, x ∈ Ioo (0 : ℝ) 1 := by
    have h4 : unitVol = (volume : Measure ℝ).restrict (Ioo 0 1) :=
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
    rw [h4]
    exact ae_restrict_mem measurableSet_Ioo
  refine Lp.ext ?_
  filter_upwards [h2, h3, Lp.coeFn_zero ℂ 2 unitVol] with x g1 g2 g3
  rw [g3, Pi.zero_apply]
  have g4 : (fun x => ∫ y in (0 : ℝ)..x, f y) =ᶠ[𝓝 x] fun _ => c :=
    h1.eventuallyEq_of_mem (Icc_mem_nhds g2.1 g2.2)
  exact g1.unique ((hasDerivAt_const x c).congr_of_eventuallyEq g4)

/-- The adjoint of `V`, by the change of the order of integration: `V* g = c - V g`, where `c` is
the integral of `g`. -/
private theorem sptr_volterra_adjoint (g f : Lp ℂ 2 unitVol) :
    ⟪g, sptrVolterra f⟫_ℂ =
      ⟪(∫ y in (0 : ℝ)..1, g y) • sptrOne - sptrVolterra g, f⟫_ℂ := by
  let k : ℝ → ℝ → ℂ := fun x t =>
    {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => conj (g p.1) * f p.2) (x, t)
  have hk : Integrable (Function.uncurry k) (unitVol.prod unitVol) := by
    have h1 : Integrable (fun p : ℝ × ℝ => conj (g p.1) * f p.2) (unitVol.prod unitVol) :=
      Integrable.mul_prod (f := fun x => conj (g x))
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (sptr_L2_integrable g))
        (sptr_L2_integrable f)
    exact h1.indicator (measurableSet_le measurable_snd measurable_fst)
  have k1 : ∀ x t, k x t = conj (g x) * (Iic x).indicator f t := fun x t => by
    by_cases h : t ≤ x
    · rw [indicator_of_mem (show t ∈ Iic x from h)]
      exact indicator_of_mem (show (x, t) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from h) _
    · rw [indicator_of_notMem (show t ∉ Iic x from h), mul_zero]
      exact indicator_of_notMem (show (x, t) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from h) _
  have k2 : ∀ x t, k x t = (Ici t).indicator (fun x => conj (g x)) x * f t := fun x t => by
    by_cases h : t ≤ x
    · rw [indicator_of_mem (show x ∈ Ici t from h)]
      exact indicator_of_mem (show (x, t) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from h) _
    · rw [indicator_of_notMem (show x ∉ Ici t from h), zero_mul]
      exact indicator_of_notMem (show (x, t) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from h) _
  have e1 : ⟪g, sptrVolterra f⟫_ℂ = ∫ x, ∫ t, k x t ∂unitVol ∂unitVol := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [sptrVolterra_apply f, ae_restrict_mem measurableSet_Icc] with x h hx
    simp_rw [k1]
    rw [integral_const_mul, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, h, RCLike.inner_apply, mul_comm,
      intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
    have h1 : Iic x ∩ Icc 0 1 = Icc 0 x := by
      ext y
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
    rw [h1]
  have e2 : ⟪(∫ y in (0 : ℝ)..1, g y) • sptrOne - sptrVolterra g, f⟫_ℂ =
      ∫ t, ∫ x, k x t ∂unitVol ∂unitVol := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((∫ y in (0 : ℝ)..1, g y) • sptrOne) (sptrVolterra g),
      Lp.coeFn_smul (∫ y in (0 : ℝ)..1, g y) sptrOne, sptrOne_coe, sptrVolterra_apply g,
      ae_restrict_mem measurableSet_Icc] with t h1 h2 h3 h4 ht
    simp_rw [k2]
    rw [integral_mul_const, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4,
      smul_eq_mul, mul_one, RCLike.inner_apply, mul_comm,
      intervalIntegral.integral_interval_sub_left (sptr_L2_interval g sptr_zero_mem sptr_one_mem)
        (sptr_L2_interval g sptr_zero_mem ht),
      intervalIntegral.integral_of_le ht.2, ← integral_Icc_eq_integral_Ioc]
    have h5 : Ici t ∩ Icc 0 1 = Icc t 1 := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.1.trans h.1, h.2⟩⟩
    rw [h5]
    congr 1
    exact integral_conj.symm
  rw [e1, e2, integral_integral_swap hk]

/-- **Proposition (the spectrum of `V`).** The Volterra operator `V` on `L²[0, 1]` has no
eigenvalues, and `σ(V) = σ_c(V) = {0}`. So `r(V) = 0`. -/
@[book "prop:sptr-volterra"]
theorem sptr_volterra :
    sptrPoint sptrVolterra = ∅ ∧ sptrSpectrum sptrVolterra = {0} ∧
    sptrContinuous sptrVolterra = {0} ∧ sptrRadius sptrVolterra = 0 := by
  have := sptr_L2_nontrivial
  have h1 : sptrSpectrum sptrVolterra = {0} :=
    (sptr_nonempty sptrVolterra).subset_singleton_iff.mp fun z hz => sptr_volterra_spectrum hz
  have h2 : sptrPoint sptrVolterra = ∅ := eq_empty_of_forall_notMem fun z hz => by
    have hz0 : z = 0 := sptr_volterra_spectrum (by
      rw [sptr_spectrum_eq]
      exact Or.inl (Or.inl hz))
    obtain ⟨f, hf, h⟩ := (sptr_point_iff _ _).mp hz
    rw [hz0, zero_smul] at h
    refine hf (sptr_volterra_const (c := 0) ?_)
    rw [h]
    exact Lp.coeFn_zero ℂ 2 unitVol
  have h3 : sptrResidual sptrVolterra = ∅ := eq_empty_of_forall_notMem fun z hz => by
    have hz0 : z = 0 := sptr_volterra_spectrum (by
      rw [sptr_spectrum_eq]
      exact Or.inr hz)
    refine hz.2 ((sptr_dense_iff _ z).mpr fun g hg => ?_)
    rw [hz0, map_zero, zero_smul] at hg
    have h4 : ∀ f, ⟪(∫ y in (0 : ℝ)..1, g y) • sptrOne - sptrVolterra g, f⟫_ℂ = 0 := fun f => by
      rw [← sptr_volterra_adjoint, ← ContinuousLinearMap.adjoint_inner_left, hg, inner_zero_left]
    have h5 := sub_eq_zero.mp (inner_self_eq_zero.mp (h4 _))
    refine sptr_volterra_const (c := ∫ y in (0 : ℝ)..1, g y) ?_
    rw [← h5]
    filter_upwards [Lp.coeFn_smul (∫ y in (0 : ℝ)..1, g y) sptrOne, sptrOne_coe] with x g1 g2
    rw [g1, Pi.smul_apply, g2, smul_eq_mul, mul_one]
  refine ⟨h2, h1, ?_, ?_⟩
  · rw [← h1, sptr_spectrum_eq, h2, h3, empty_union, union_empty]
  · rw [sptrRadius, h1, image_singleton, norm_zero, csSup_singleton]

end Volterra

end Math3.N7
