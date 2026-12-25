/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Math3.Core
import Math3.C8.Ch01NewtonTwoBody
import Math3.C8.Ch07HamiltonianMechanics
import Math3.C8.Rotations

/-!
# C8 Chapter 8: Canonical transformations

The statements of Chapter 8 of C8 Classical Mechanics. The chapter treats the maps that keep the
symplectic form, the Poisson bracket with its laws, the matrix condition for canonical maps, the
lift of a change of the coordinates `q`, the brackets of the angular momentum and of the Runge-Lenz
vector, the flows as canonical maps, and two symplectic methods for the computer.

In Lean the phase spaces are the images of charts, as in Chapter 7. The coordinates `(q, p)` are the
pairs of a vector and a covector, or the functions on `Fin n ⊕ Fin n` when the statement is about
matrices.

The book makes some of these statements for every symplectic manifold. Where Lean has only the case
of an open set of a vector space, the docstring says so, and the declaration has no `book`
attribute.

Not stated here:

* `thm:cano-darboux` (theorem of Darboux): the book gives the idea of the proof and leaves the full
  proof to the volume G16, and Mathlib does not have the theorem.
-/

namespace Math3.C8

section

open Set Filter Metric
open scoped Topology ContDiff

/-! ### Canonical maps -/

section Canonical

variable {Z Z' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z'] {P : Set Z} {P' : Set Z'}

/-- Let `(N, σ)` and `(N', σ')` be symplectic manifolds of the same dimension `2n`. A smooth map
`Φ : N → N'` is a **canonical transformation**, or a canonical map, if `Φ*σ' = σ`.

In Lean: `P` and `P'` are the images of charts. That the dimensions agree is a hypothesis of the
theorems that need it.

This is the case of symplectic manifolds that are open sets of vector spaces. -/
structure IsCanonicalMap (σ : SymplecticForm P) (σ' : SymplecticForm P') (Φ : Z → Z') : Prop where
  smooth : ContDiffOn ℝ ∞ Φ P
  mapsTo : MapsTo Φ P P'
  pull : ∀ z ∈ P, ∀ a b, σ'.form (Φ z) (fderiv ℝ Φ z a) (fderiv ℝ Φ z b) = σ.form z a b

/-- **Canonical coordinates** on an open set `U` of a symplectic manifold are a chart
`(q¹, …, qⁿ, p₁, …, pₙ)` on `U` with `σ = ∑ dqⁱ ∧ dpᵢ` on `U`.

In Lean: the chart `F` has its values in the pairs of a vector of `E` and a covector, where
`E` has the dimension `n`. A basis of `E` gives the `2n` coordinates. The inverse map is `G`.

This is the case of a phase space that is an open set of a vector space. -/
structure IsCanonicalChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : SymplecticForm P) (U : Set Z) (F : Z → Cot E) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ P
  smooth : ContDiffOn ℝ ∞ F U
  isOpen_image : IsOpen (F '' U)
  inverse : ∃ G : Cot E → Z, ContDiffOn ℝ ∞ G (F '' U) ∧ LeftInvOn G F U
  form : ∀ z ∈ U, ∀ a b, canonicalForm E (fderiv ℝ F z a) (fderiv ℝ F z b) = σ.form z a b

variable {σ : SymplecticForm P} {σ' : SymplecticForm P'} {Φ : Z → Z'}

theorem hasFDerivAt_of_smooth (σ : SymplecticForm P) (hΦ : ContDiffOn ℝ ∞ Φ P) {z : Z}
    (hz : z ∈ P) : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
  ((hΦ.differentiableOn (by simp)).differentiableAt (σ.isOpen.mem_nhds hz)).hasFDerivAt

theorem IsCanonicalMap.injective (h : IsCanonicalMap σ σ' Φ) {z : Z} (hz : z ∈ P) :
    Function.Injective (fderiv ℝ Φ z) :=
  (injective_iff_map_eq_zero _).mpr fun a ha => σ.nondeg z hz a fun b => by
    rw [← h.pull z hz, ha, map_zero, zero_apply]

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Z']

theorem IsCanonicalMap.surjective (h : IsCanonicalMap σ σ' Φ)
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ Z') {z : Z} (hz : z ∈ P) :
    Function.Surjective (fderiv ℝ Φ z) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ Φ z : Z →ₗ[ℝ] Z')) hdim).mp (h.injective hz)

/-- If the fields of all linear functions go along with `Φ`, then `Φ` keeps the form. -/
theorem pull_of_fields (σ : SymplecticForm P) (σ' : SymplecticForm P')
    (hΦ : ContDiffOn ℝ ∞ Φ P) (hm : MapsTo Φ P P')
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ Z')
    (h : ∀ l : Z' →L[ℝ] ℝ, ∀ z ∈ P, fderiv ℝ Φ z (σ.field (fun w => l (Φ w)) z) =
      σ'.field l (Φ z)) : IsCanonicalMap σ σ' Φ := by
  refine ⟨hΦ, hm, fun z hz a b => ?_⟩
  have hsurj : Function.Surjective (fderiv ℝ Φ z) := fun y => by
    refine ⟨σ.field (fun w => σ'.form (Φ z) y (Φ w)) z, ?_⟩
    rw [h (σ'.form (Φ z) y) z hz]
    refine (σ'.eq_field (hm hz) fun b' => ?_).symm
    rw [ContinuousLinearMap.fderiv]
  have hinj : Function.Injective (fderiv ℝ Φ z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ Φ z : Z →ₗ[ℝ] Z')) hdim).mpr hsurj
  have h1 := h (σ'.form (Φ z) (fderiv ℝ Φ z a)) z hz
  have h2 : fderiv ℝ Φ z a = σ'.field (σ'.form (Φ z) (fderiv ℝ Φ z a)) (Φ z) :=
    σ'.eq_field (hm hz) fun b' => by rw [ContinuousLinearMap.fderiv]
  have h3 : σ.field (fun w => σ'.form (Φ z) (fderiv ℝ Φ z a) (Φ w)) z = a :=
    hinj (h1.trans h2.symm)
  have h4 := σ.form_field hz (fun w => σ'.form (Φ z) (fderiv ℝ Φ z a) (Φ w)) b
  have h5 : HasFDerivAt (fun w => σ'.form (Φ z) (fderiv ℝ Φ z a) (Φ w)) _ z :=
    (σ'.form (Φ z) (fderiv ℝ Φ z a)).hasFDerivAt.comp z (hasFDerivAt_of_smooth σ hΦ hz)
  rw [h3, h5.fderiv] at h4
  exact h4.symm

/-- Let `Φ : N → N'` be a smooth map of symplectic manifolds of the same dimension. Then `Φ` is
canonical if and only if for every smooth `H` on `N'` the field `X_{H ∘ Φ}` on `N` is `Φ`-related to
`X_H`, that is, `dΦ_z(X_{H ∘ Φ}(z)) = X_H(Φ(z))`.

This is the case of symplectic manifolds that are open sets of vector spaces. -/
theorem canonical_iff_fields (σ : SymplecticForm P) (σ' : SymplecticForm P')
    (hΦ : ContDiffOn ℝ ∞ Φ P) (hm : MapsTo Φ P P')
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ Z') :
    IsCanonicalMap σ σ' Φ ↔ ∀ H : Z' → ℝ, ContDiffOn ℝ ∞ H P' → ∀ z ∈ P,
      fderiv ℝ Φ z (σ.field (fun w => H (Φ w)) z) = σ'.field H (Φ z) := by
  constructor
  · intro h H hH z hz
    exact field_map σ σ' hz (hm hz) (hasFDerivAt_of_smooth σ hΦ hz) (h.surjective hdim hz)
      (h.pull z hz) ((hH.differentiableOn (by simp)).differentiableAt
        (σ'.isOpen.mem_nhds (hm hz)))
  · intro h
    exact pull_of_fields σ σ' hΦ hm hdim fun l z hz => h l l.contDiff.contDiffOn z hz

/-! ### The Poisson bracket -/

/-- The **Poisson bracket** of two smooth functions `f` and `g` on `N` is the function
`{f, g} = σ(X_f, X_g)`. It is smooth, see `contDiffOn_bracket`.

This is the case of a phase space that is an open set of a vector space. -/
noncomputable def SymplecticForm.bracket (σ : SymplecticForm P) (f g : Z → ℝ) (z : Z) : ℝ :=
  σ.form z (σ.field f z) (σ.field g z)

namespace SymplecticForm

variable {f g h : Z → ℝ} {z : Z}

theorem contDiffOn_bracket (σ : SymplecticForm P)
    (hf : ContDiffOn ℝ ∞ f P) (hg : ContDiffOn ℝ ∞ g P) : ContDiffOn ℝ ∞ (σ.bracket f g) P :=
  (σ.smooth.clm_apply (σ.contDiffOn_field_slice hf)).clm_apply (σ.contDiffOn_field_slice hg)

/-- The bracket `{f, g}` is the rate of change `df(X_g)` of `f` along the flow of `g`. -/
theorem bracket_eq (σ : SymplecticForm P) (hz : z ∈ P) (f g : Z → ℝ) :
    σ.bracket f g z = fderiv ℝ f z (σ.field g z) := σ.form_field hz f _

omit [FiniteDimensional ℝ Z] in
theorem bracket_skew (σ : SymplecticForm P) (hz : z ∈ P) (f g : Z → ℝ) :
    σ.bracket g f z = -σ.bracket f g z := σ.skew z hz _ _

omit [FiniteDimensional ℝ Z] in
theorem bracket_congr (σ : SymplecticForm P) {f' g' : Z → ℝ} (hf : f =ᶠ[𝓝 z] f')
    (hg : g =ᶠ[𝓝 z] g') : σ.bracket f g z = σ.bracket f' g' z := by
  rw [bracket, bracket, field, field, field, field, hf.fderiv_eq, hg.fderiv_eq]

end SymplecticForm

end Canonical

section Rules

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {P : Set Z}
  (σ : SymplecticForm P) {f g h : Z → ℝ} {z : Z}

/-- Rule 1 for the bracket: it is bilinear over `ℝ`, and `{g, f} = -{f, g}`.

In Lean: at a point of the phase space at which the functions are differentiable.

This is the case of a phase space that is an open set of a vector space. -/
theorem bracket_bilinear (hz : z ∈ P) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h : Z → ℝ) (a b : ℝ) :
    σ.bracket (fun w => a * f w + b * g w) h z = a * σ.bracket f h z + b * σ.bracket g h z ∧
    σ.bracket h (fun w => a * f w + b * g w) z = a * σ.bracket h f z + b * σ.bracket h g z ∧
    σ.bracket g f z = -σ.bracket f g z := by
  have h1 : HasFDerivAt (fun w => a * f w + b * g w) (a • fderiv ℝ f z + b • fderiv ℝ g z) z :=
    (hf.hasFDerivAt.const_mul a).add (hg.hasFDerivAt.const_mul b)
  have h2 : σ.bracket (fun w => a * f w + b * g w) h z =
      a * σ.bracket f h z + b * σ.bracket g h z := by
    rw [σ.bracket_eq hz, σ.bracket_eq hz, σ.bracket_eq hz, h1.fderiv]
    rfl
  refine ⟨h2, ?_, σ.bracket_skew hz f g⟩
  rw [σ.bracket_skew hz _ h, h2, σ.bracket_skew hz h f, σ.bracket_skew hz h g]
  ring

/-- Rule 2 for the bracket: `{fg, h} = f{g, h} + {f, h}g`, and `{f, c} = 0` for a constant `c`.

This is the case of a phase space that is an open set of a vector space. -/
theorem bracket_mul (hz : z ∈ P) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (h : Z → ℝ) (c : ℝ) :
    σ.bracket (fun w => f w * g w) h z = f z * σ.bracket g h z + σ.bracket f h z * g z ∧
    σ.bracket h (fun _ => c) z = 0 := by
  have h1 : HasFDerivAt (fun w => f w * g w) (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  constructor
  · rw [σ.bracket_eq hz, σ.bracket_eq hz, σ.bracket_eq hz, h1.fderiv, mul_comm _ (g z)]
    rfl
  · rw [σ.bracket_skew hz (fun _ => c) h, σ.bracket_eq hz, fderiv_fun_const]
    exact neg_zero

/-- Rule 3 for the bracket: if `F` is smooth on an open set of `ℝᵏ` that contains the values of
`(f₁, …, fₖ)`, then `{F(f₁, …, fₖ), h} = ∑ ∂F/∂xⱼ(f₁, …, fₖ) {fⱼ, h}`.

In Lean: `∂F/∂xⱼ` is the derivative of `F` in the direction of the basis vector `eⱼ`.

This is the case of a phase space that is an open set of a vector space. -/
theorem bracket_chain {k : ℕ} (hz : z ∈ P) {φ : Fin k → Z → ℝ}
    (hφ : ∀ j, DifferentiableAt ℝ (φ j) z) {F : (Fin k → ℝ) → ℝ}
    (hF : DifferentiableAt ℝ F fun j => φ j z) (h : Z → ℝ) :
    σ.bracket (fun w => F fun j => φ j w) h z =
      ∑ j, fderiv ℝ F (fun j => φ j z) (Pi.single j 1) * σ.bracket (φ j) h z := by
  have h1 : HasFDerivAt (fun w j => φ j w) (ContinuousLinearMap.pi fun j => fderiv ℝ (φ j) z) z :=
    hasFDerivAt_pi.mpr fun j => (hφ j).hasFDerivAt
  have h2 : HasFDerivAt (fun w => F fun j => φ j w) _ z :=
    HasFDerivAt.comp (g := F) (f := fun w j => φ j w) z hF.hasFDerivAt h1
  rw [σ.bracket_eq hz, h2.fderiv]
  have h3 : (fun j => σ.bracket (φ j) h z) = ∑ j, σ.bracket (φ j) h z • Pi.single j (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h4 : (ContinuousLinearMap.pi fun j => fderiv ℝ (φ j) z) (σ.field h z) =
      fun j => σ.bracket (φ j) h z := funext fun j => (σ.bracket_eq hz (φ j) h).symm
  rw [ContinuousLinearMap.comp_apply, h4, h3, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The derivative of the function `dg(X_f)`. -/
theorem fderiv_apply_field (hf : ContDiffOn ℝ ∞ f P) (hg : ContDiffOn ℝ ∞ g P) (hz : z ∈ P)
    (b : Z) : fderiv ℝ (σ.bracket g f) z b =
      fderiv ℝ (fderiv ℝ g) z b (σ.field f z) + fderiv ℝ g z (fderiv ℝ (σ.field f) z b) := by
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.contDiffAt (σ.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have h1 := hdg.hasFDerivAt.clm_apply (σ.differentiableAt_field hf hz).hasFDerivAt
  have h2 : σ.bracket g f =ᶠ[𝓝 z] fun w => fderiv ℝ g w (σ.field f w) := by
    filter_upwards [σ.isOpen.mem_nhds hz] with w hw using σ.bracket_eq hw g f
  rw [h2.fderiv_eq, h1.fderiv, add_comm]
  rfl

/-- For smooth functions `f` and `g` on `N`, `[X_f, X_g] = -X_{{f, g}}`.

In Lean: `VectorField.lieBracket` is the bracket `[X, Y] = DY(X) - DX(Y)` of fields in a chart.

This is the case of a phase space that is an open set of a vector space. -/
theorem lieBracket_field (hf : ContDiffOn ℝ ∞ f P) (hg : ContDiffOn ℝ ∞ g P) (hz : z ∈ P) :
    VectorField.lieBracket ℝ (σ.field f) (σ.field g) z = -σ.field (σ.bracket f g) z := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine σ.nondeg z hz _ fun b => ?_
  have h1 := σ.deriv_form_field hg hz (σ.field f z) b
  have h2 := σ.infinitesimal hf hz (σ.field g z) b
  have h3 := fderiv_apply_field σ hf hg hz b
  have h4 := σ.form_field hz g (fderiv ℝ (σ.field f) z b)
  have h5 := σ.form_field hz (σ.bracket f g) b
  have h6 : fderiv ℝ (σ.bracket g f) z b = -fderiv ℝ (σ.bracket f g) z b := by
    have h7 : σ.bracket g f =ᶠ[𝓝 z] fun w => -σ.bracket f g w := by
      filter_upwards [σ.isOpen.mem_nhds hz] with w hw using σ.bracket_skew hw f g
    rw [h7.fderiv_eq, fderiv_fun_neg]
    rfl
  have h8 := ((hg.contDiffAt (σ.isOpen.mem_nhds hz)).isSymmSndFDerivAt (by simp)) b (σ.field f z)
  rw [VectorField.lieBracket, map_add, map_sub, add_apply, sub_apply, h5]
  linarith

/-- **Jacobi's identity.** For smooth functions `f`, `g`, `h` on `N`,
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`.

This is the case of a phase space that is an open set of a vector space. -/
theorem jacobi_identity (hf : ContDiffOn ℝ ∞ f P) (hg : ContDiffOn ℝ ∞ g P)
    (hh : ContDiffOn ℝ ∞ h P) (hz : z ∈ P) :
    σ.bracket f (σ.bracket g h) z + σ.bracket g (σ.bracket h f) z +
      σ.bracket h (σ.bracket f g) z = 0 := by
  have h1 := congrArg (fderiv ℝ f z) (lieBracket_field σ hg hh hz)
  rw [VectorField.lieBracket, map_sub, map_neg, ← σ.bracket_eq hz] at h1
  have h2 := fderiv_apply_field σ hh hf hz (σ.field g z)
  have h3 := fderiv_apply_field σ hg hf hz (σ.field h z)
  have h4 := ((hf.contDiffAt (σ.isOpen.mem_nhds hz)).isSymmSndFDerivAt (by simp)) (σ.field g z)
    (σ.field h z)
  have h5 := σ.bracket_eq hz (σ.bracket f h) g
  have h6 := σ.bracket_eq hz (σ.bracket f g) h
  have h7 : σ.bracket g (σ.bracket h f) z = σ.bracket (σ.bracket f h) g z := by
    have h8 : σ.bracket h f =ᶠ[𝓝 z] fun w => -1 * σ.bracket f h w + 0 * f w := by
      filter_upwards [σ.isOpen.mem_nhds hz] with w hw
      rw [σ.bracket_skew hw f h]
      ring
    rw [σ.bracket_congr (EventuallyEq.refl _ g) h8, (bracket_bilinear σ hz
      ((σ.contDiffOn_bracket hf hh).contDiffAt (σ.isOpen.mem_nhds hz) |>.differentiableAt (by simp))
      (hf.contDiffAt (σ.isOpen.mem_nhds hz) |>.differentiableAt (by simp)) g (-1) 0).2.1,
      σ.bracket_skew hz (σ.bracket f h) g]
    ring
  have h9 := σ.bracket_skew hz (σ.bracket f g) h
  linarith

/-! ### Integrals -/

/-- The function `f(t, z)` is constant along all solutions for the Hamiltonian function `H(t, z)`.
The solutions are those on open intervals. -/
def SymplecticForm.ConstAlong (H f : ℝ × Z → ℝ) : Prop :=
  ∀ (I : Set ℝ) (z : ℝ → Z), IsOpen I → IsPreconnected I → σ.IsMotion H I z →
    ∀ s ∈ I, ∀ t ∈ I, f (s, z s) = f (t, z t)

/-- The right side `∂f/∂t + {f, H}`, where the bracket is taken at a fixed time. -/
noncomputable def SymplecticForm.rate (H f : ℝ × Z → ℝ) (p : ℝ × Z) : ℝ :=
  fderiv ℝ f p (1, 0) + σ.bracket (fun w => f (p.1, w)) (fun w => H (p.1, w)) p.2

variable {H F G : ℝ × Z → ℝ}

omit [FiniteDimensional ℝ Z] in
theorem contDiffOn_slice (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun w => H (t, w)) P :=
  hH.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw => ⟨mem_univ _, hw⟩

omit [FiniteDimensional ℝ Z] in
theorem hasFDerivAt_pair (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) (hP : IsOpen P) {t : ℝ} {z : Z}
    (hz : z ∈ P) : HasFDerivAt H (fderiv ℝ H (t, z)) (t, z) ∧
      ∀ b, fderiv ℝ (fun w => H (t, w)) z b = fderiv ℝ H (t, z) (0, b) := by
  have h1 : HasFDerivAt H (fderiv ℝ H (t, z)) (t, z) :=
    ((hH.differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod hP).mem_nhds ⟨mem_univ _, hz⟩)).hasFDerivAt
  have h2 := (HasFDerivAt.comp (g := H) (f := fun w => (t, w)) z h1
    (hasFDerivAt_prodMk_right t z)).fderiv
  exact ⟨h1, fun b => congrArg (fun l : Z →L[ℝ] ℝ => l b) h2⟩

/-- Through every `(t, z)` there is a solution, defined at least for a short time. -/
theorem exists_motion (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) (t₀ : ℝ) (hz : z ∈ P) :
    ∃ ε > 0, ∃ x : ℝ → Z, x t₀ = z ∧ σ.IsMotion H (Ioo (t₀ - ε) (t₀ + ε)) x := by
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have hO : IsOpen (univ ×ˢ P : Set (ℝ × Z)) := isOpen_univ.prod σ.isOpen
  have hV : ContDiffAt ℝ 1
      (fun p : ℝ × Z => ((1 : ℝ), σ.field (fun w => H (p.1, w)) p.2)) (t₀, z) :=
    (contDiffOn_const.prodMk (σ.contDiffOn_field hH)).contDiffAt
      (hO.mem_nhds ⟨mem_univ _, hz⟩) |>.of_le (by simp)
  obtain ⟨r, hr, ε, hε, hsol⟩ := hV.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt
    t₀
  obtain ⟨y, hy0, hy⟩ := hsol (t₀, z) (mem_closedBall_self hr.le)
  have hd1 : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (fun s => (y s).1) 1 s := fun s hs =>
    (ContinuousLinearMap.fst ℝ ℝ Z).hasFDerivAt.comp_hasDerivAt s (hy s hs)
  have hd2 : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (fun s => (y s).2)
      (σ.field (fun w => H ((y s).1, w)) (y s).2) s := fun s hs =>
    (ContinuousLinearMap.snd ℝ ℝ Z).hasFDerivAt.comp_hasDerivAt s (hy s hs)
  have h0 : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  have h1 : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), (y s).1 = s := fun s hs => by
    have h2 : ∀ r ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt (fun r => (y r).1 - r) 0 r := fun r hr =>
      ((hd1 r hr).sub (hasDerivAt_id r)).congr_deriv (sub_self _)
    have h3 : (y s).1 - s = (y t₀).1 - t₀ := isOpen_Ioo.is_const_of_deriv_eq_zero
      isPreconnected_Ioo (fun r hr => (h2 r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (h2 r hr).deriv) hs h0
    rw [hy0, sub_self] at h3
    linarith
  have h4 : ∀ᶠ s in 𝓝 t₀, (y s).2 ∈ P ∧ s ∈ Ioo (t₀ - ε) (t₀ + ε) := by
    have h5 : (y t₀).2 ∈ P := by rw [hy0]; exact hz
    exact ((hd2 t₀ h0).continuousAt.eventually_mem (σ.isOpen.mem_nhds h5)).and
      (isOpen_Ioo.mem_nhds h0)
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.mp h4
  refine ⟨δ, hδ, fun s => (y s).2, congrArg Prod.snd hy0, fun s hs => ?_⟩
  rw [← Real.ball_eq_Ioo] at hs
  obtain ⟨h6, h7⟩ := h5 s hs
  have h8 := hd2 s h7
  rw [h1 s h7] at h8
  exact ⟨h6, h8⟩

/-- Let `H` and `f` be smooth functions of `(t, z)`. Along each solution `z(t)` of Hamilton's
equations for `H`, `d/dt f(t, z(t)) = ∂f/∂t + {f, H}`, where the bracket is taken at a fixed
time. So `f` is constant along all solutions if and only if `∂f/∂t + {f, H} = 0`.

This is the case of a phase space that is an open set of a vector space. -/
theorem first_integral (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ P)) :
    (∀ (I : Set ℝ) (z : ℝ → Z), σ.IsMotion H I z → ∀ t ∈ I,
      HasDerivAt (fun s => F (s, z s)) (σ.rate H F (t, z t)) t) ∧
    (σ.ConstAlong H F ↔ ∀ t, ∀ z ∈ P, σ.rate H F (t, z) = 0) := by
  have key : ∀ (I : Set ℝ) (z : ℝ → Z), σ.IsMotion H I z → ∀ t ∈ I,
      HasDerivAt (fun s => F (s, z s)) (σ.rate H F (t, z t)) t := by
    intro I z hz t ht
    obtain ⟨h1, h2⟩ := hz t ht
    obtain ⟨h3, h4⟩ := hasFDerivAt_pair (t := t) hF σ.isOpen h1
    have h5 := HasFDerivAt.comp_hasDerivAt t (l := F) (f := fun s => (s, z s)) h3
      ((hasDerivAt_id t).prodMk h2)
    refine h5.congr_deriv ?_
    rw [SymplecticForm.rate, σ.bracket_eq h1, h4, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨key, fun h t₀ z hz => ?_, fun h I z hI hc hz s hs t ht => ?_⟩
  · obtain ⟨ε, hε, x, hx0, hx⟩ := exists_motion σ hH t₀ hz
    have h0 : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
    have h1 := key _ x hx t₀ h0
    have h2 : (fun s => F (s, x s)) =ᶠ[𝓝 t₀] fun _ => F (t₀, x t₀) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs using
        h _ x isOpen_Ioo isPreconnected_Ioo hx s hs t₀ h0
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const t₀ _)
    rwa [hx0] at h3
  · have h1 : ∀ r ∈ I, HasDerivAt (fun s => F (s, z s)) 0 r := fun r hr => by
      have h2 := key I z hz r hr
      rwa [h r _ (hz r hr).1] at h2
    exact hI.is_const_of_deriv_eq_zero hc
      (fun r hr => (h1 r hr).differentiableAt.differentiableWithinAt) (fun r hr => (h1 r hr).deriv)
      hs ht

/-- If `f` and `H` do not depend on `t`, then `f` is a first integral of `X_H` if and only if
`{f, H} = 0`.

This is the case of a phase space that is an open set of a vector space. -/
theorem first_integral_autonomous (hh : ContDiffOn ℝ ∞ h P) (hf : ContDiffOn ℝ ∞ f P) :
    (∀ (I : Set ℝ) (z : ℝ → Z), IsOpen I → IsPreconnected I → σ.IsMotion (fun p => h p.2) I z →
      ∀ s ∈ I, ∀ t ∈ I, f (z s) = f (z t)) ↔ ∀ z ∈ P, σ.bracket f h z = 0 := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Z => h p.2) (univ ×ˢ P) :=
    hh.comp contDiffOn_snd fun p hp => hp.2
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × Z => f p.2) (univ ×ˢ P) :=
    hf.comp contDiffOn_snd fun p hp => hp.2
  have h3 : ∀ t, ∀ z ∈ P, σ.rate (fun p => h p.2) (fun p => f p.2) (t, z) = σ.bracket f h z := by
    intro t z hz
    have h4 : HasFDerivAt (fun p : ℝ × Z => f p.2) _ (t, z) := HasFDerivAt.comp (g := f) (t, z)
      ((hf.differentiableOn (by simp)).differentiableAt (σ.isOpen.mem_nhds hz)).hasFDerivAt
      hasFDerivAt_snd
    have h5 : fderiv ℝ (fun p : ℝ × Z => f p.2) (t, z) (1, 0) = 0 := by
      rw [h4.fderiv]
      exact (fderiv ℝ f z).map_zero
    rw [SymplecticForm.rate, h5, zero_add]
  refine (first_integral σ h1 h2).2.trans ⟨fun h z hz => ?_, fun h t z hz => ?_⟩
  · rw [← h3 0 z hz]
    exact h 0 z hz
  · rw [h3 t z hz]
    exact h z hz

/-- The derivative of a bracket in `t`: `∂{f, g}/∂t = {∂f/∂t, g} + {f, ∂g/∂t}`. -/
theorem deriv_bracket (hF : ContDiffOn ℝ ∞ F (univ ×ˢ P)) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ P))
    (t : ℝ) (hz : z ∈ P) :
    fderiv ℝ (fun p : ℝ × Z => σ.bracket (fun w => F (p.1, w)) (fun w => G (p.1, w)) p.2) (t, z)
      (1, 0) = σ.bracket (fun w => fderiv ℝ F (t, w) (1, 0)) (fun w => G (t, w)) z +
        σ.bracket (fun w => F (t, w)) (fun w => fderiv ℝ G (t, w) (1, 0)) z := by
  have hO : IsOpen (univ ×ˢ P : Set (ℝ × Z)) := isOpen_univ.prod σ.isOpen
  have hmem : (univ ×ˢ P : Set (ℝ × Z)) ∈ 𝓝 (t, z) := hO.mem_nhds ⟨mem_univ _, hz⟩
  -- the derivative in `t` of the field of `K(t, ·)` is the field of `∂K/∂t`
  have key : ∀ K : ℝ × Z → ℝ, ContDiffOn ℝ ∞ K (univ ×ˢ P) →
      ∃ D : ℝ × Z →L[ℝ] Z, HasFDerivAt (fun p : ℝ × Z => σ.field (fun w => K (p.1, w)) p.2) D
        (t, z) ∧ D (1, 0) = σ.field (fun w => fderiv ℝ K (t, w) (1, 0)) z := by
    intro K hK
    have hX := ((σ.contDiffOn_field hK).differentiableOn (by simp)).differentiableAt hmem
    refine ⟨_, hX.hasFDerivAt, σ.eq_field hz fun b => ?_⟩
    have hdK : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) (t, z)) (t, z) :=
      (((hK.contDiffAt hmem).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    have h1 := (((σ.differentiableAt_form hz).hasFDerivAt.comp (t, z)
      hasFDerivAt_snd).clm_apply hX.hasFDerivAt).clm_apply (hasFDerivAt_const b (t, z))
    have h2 := hdK.clm_apply (hasFDerivAt_const ((0 : ℝ), b) (t, z))
    have h3 : (fun p : ℝ × Z => σ.form p.2 (σ.field (fun w => K (p.1, w)) p.2) b) =ᶠ[𝓝 (t, z)]
        fun p => fderiv ℝ K p (0, b) := by
      filter_upwards [hmem] with p hp
      rw [σ.form_field hp.2]
      exact (hasFDerivAt_pair (t := p.1) hK σ.isOpen hp.2).2 b
    have h4 := congrArg (fun l : ℝ × Z →L[ℝ] ℝ => l (1, 0))
      ((h1.congr_of_eventuallyEq h3.symm).unique h2)
    have h5 : σ.form z (fderiv ℝ (fun p : ℝ × Z => σ.field (fun w => K (p.1, w)) p.2) (t, z)
        (1, 0)) b = fderiv ℝ (fderiv ℝ K) (t, z) (1, 0) (0, b) := by
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        zero_apply, map_zero, zero_add, ContinuousLinearMap.coe_snd', add_zero,
        Function.comp_apply] at h4
      exact h4
    have h6 := (hdK.comp z (hasFDerivAt_prodMk_right t z)).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : Z)) z)
    have h7 : fderiv ℝ (fun w => fderiv ℝ K (t, w) (1, 0)) z b =
        fderiv ℝ (fderiv ℝ K) (t, z) (0, b) (1, 0) := by
      have h8 : fderiv ℝ (fun w => fderiv ℝ K (t, w) (1, 0)) z = _ := h6.fderiv
      rw [h8]
      simp
    rw [h5, h7]
    exact (hK.contDiffAt hmem).isSymmSndFDerivAt (by simp) _ _
  obtain ⟨A, hA, hA1⟩ := key F hF
  obtain ⟨B, hB, hB1⟩ := key G hG
  have h1 := (((σ.differentiableAt_form hz).hasFDerivAt.comp (t, z)
    hasFDerivAt_snd).clm_apply hA).clm_apply hB
  have h2 : fderiv ℝ (fun p : ℝ × Z =>
    σ.bracket (fun w => F (p.1, w)) (fun w => G (p.1, w)) p.2) (t, z) = _ := h1.fderiv
  rw [h2, SymplecticForm.bracket, SymplecticForm.bracket, ← hA1, ← hB1]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    map_zero, ContinuousLinearMap.coe_snd', add_zero, Function.comp_apply, zero_apply]
  ring

/-- **Poisson's theorem.** Let `f` and `g` be constant along all solutions for `H`, where `f`, `g`
and `H` may depend on `t`. Then `{f, g}` is constant along all solutions.

This is the case of a phase space that is an open set of a vector space. -/
theorem poisson_theorem (hH : ContDiffOn ℝ ∞ H (univ ×ˢ P)) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ P))
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ P)) (h₁ : σ.ConstAlong H F) (h₂ : σ.ConstAlong H G) :
    σ.ConstAlong H fun p => σ.bracket (fun w => F (p.1, w)) (fun w => G (p.1, w)) p.2 := by
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × Z =>
      σ.bracket (fun w => F (p.1, w)) (fun w => G (p.1, w)) p.2) (univ ×ˢ P) :=
    ((σ.smooth.comp contDiffOn_snd mapsTo_snd_prod).clm_apply
      (σ.contDiffOn_field hF)).clm_apply (σ.contDiffOn_field hG)
  rw [(first_integral σ hH hs).2]
  rw [(first_integral σ hH hF).2] at h₁
  rw [(first_integral σ hH hG).2] at h₂
  intro t z hz
  have hf := contDiffOn_slice hF t
  have hg := contDiffOn_slice hG t
  have hh := contDiffOn_slice hH t
  have e : ∀ K : ℝ × Z → ℝ, (∀ t, ∀ z ∈ P, σ.rate H K (t, z) = 0) →
      (fun w => fderiv ℝ K (t, w) (1, 0)) =ᶠ[𝓝 z] fun w =>
        -1 * σ.bracket (fun w => K (t, w)) (fun w => H (t, w)) w + 0 * H (t, w) := fun K hK => by
    filter_upwards [σ.isOpen.mem_nhds hz] with w hw
    have h1 : fderiv ℝ K (t, w) (1, 0) +
      σ.bracket (fun w => K (t, w)) (fun w => H (t, w)) w = 0 := hK t w hw
    linarith
  have hd : ∀ {k : Z → ℝ}, ContDiffOn ℝ ∞ k P → DifferentiableAt ℝ k z := fun hk =>
    (hk.differentiableOn (by simp)).differentiableAt (σ.isOpen.mem_nhds hz)
  change fderiv ℝ (fun p : ℝ × Z =>
    σ.bracket (fun w => F (p.1, w)) (fun w => G (p.1, w)) p.2) (t, z) (1, 0) +
    σ.bracket (σ.bracket (fun w => F (t, w)) (fun w => G (t, w))) (fun w => H (t, w)) z = 0
  rw [deriv_bracket σ hF hG t hz, σ.bracket_congr (e F h₁) (EventuallyEq.refl _ _),
    σ.bracket_congr (EventuallyEq.refl _ _) (e G h₂),
    (bracket_bilinear σ hz (hd (σ.contDiffOn_bracket hf hh)) (hd hh) (fun w => G (t, w)) (-1) 0).1,
    (bracket_bilinear σ hz (hd (σ.contDiffOn_bracket hg hh)) (hd hh) (fun w => F (t, w)) (-1)
      0).2.1]
  have h1 := jacobi_identity σ hf hg hh hz
  have h2 : σ.bracket (fun w => G (t, w)) (σ.bracket (fun w => H (t, w)) (fun w => F (t, w))) z =
      -σ.bracket (fun w => G (t, w)) (σ.bracket (fun w => F (t, w)) (fun w => H (t, w))) z := by
    have h3 : σ.bracket (fun w => H (t, w)) (fun w => F (t, w)) =ᶠ[𝓝 z] fun w =>
        -1 * σ.bracket (fun w => F (t, w)) (fun w => H (t, w)) w + 0 * H (t, w) := by
      filter_upwards [σ.isOpen.mem_nhds hz] with w hw
      rw [σ.bracket_skew hw (fun w => F (t, w))]
      ring
    rw [σ.bracket_congr (EventuallyEq.refl _ _) h3, (bracket_bilinear σ hz
      (hd (σ.contDiffOn_bracket hf hh)) (hd hh) (fun w => G (t, w)) (-1) 0).2.1]
    ring
  have h4 := σ.bracket_skew hz (fun w => G (t, w))
    (σ.bracket (fun w => F (t, w)) (fun w => H (t, w)))
  have h5 := σ.bracket_skew hz (σ.bracket (fun w => F (t, w)) (fun w => G (t, w)))
    (fun w => H (t, w))
  linarith

end Rules

end

section

open Set Filter
open scoped Topology ContDiff Matrix

/-! ### The standard space of dimension `2n` -/

/-- The space `ℝ²ⁿ` with the coordinates `(q, p)`: the coordinate `qⁱ` has the index `inl i`, and
`pᵢ` has the index `inr i`. -/
abbrev PhaseVec (n : ℕ) := Fin n ⊕ Fin n → ℝ

section Standard

variable {n : ℕ}

/-- The form `∑ dqⁱ ∧ dpᵢ` on `ℝ²ⁿ`. -/
noncomputable def stdForm (n : ℕ) : PhaseVec n →L[ℝ] PhaseVec n →L[ℝ] ℝ :=
  ∑ i : Fin n, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ)
      (Sum.inl i)).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inr i)).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (Sum.inl i)))

theorem stdForm_apply (a b : PhaseVec n) : stdForm n a b =
    ∑ i, (a (Sum.inl i) * b (Sum.inr i) - a (Sum.inr i) * b (Sum.inl i)) := by
  simp [stdForm]

theorem stdForm_skew (a b : PhaseVec n) : stdForm n a b = -stdForm n b a := by
  rw [stdForm_apply, stdForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem stdForm_nondeg {a : PhaseVec n} (h : ∀ b, stdForm n a b = 0) : a = 0 := by
  funext x
  rcases x with i | i
  · have h1 := h (Pi.single (Sum.inr i) 1)
    rw [stdForm_apply] at h1
    simpa [Pi.single_apply] using h1
  · have h1 := h (Pi.single (Sum.inl i) 1)
    rw [stdForm_apply] at h1
    simpa [Pi.single_apply] using h1

/-- An open set of `ℝ²ⁿ` with the form `∑ dqⁱ ∧ dpᵢ`. This is a phase space in canonical
coordinates. -/
noncomputable def stdSpace (P : Set (PhaseVec n)) (hP : IsOpen P) : SymplecticForm P where
  form := fun _ => stdForm n
  isOpen := hP
  smooth := contDiffOn_const
  skew := fun _ _ a b => stdForm_skew a b
  closed := fun z _ a b c => by
    rw [fderiv_fun_const]
    simp
  nondeg := fun _ _ _ h => stdForm_nondeg h

theorem stdSpace_form (P : Set (PhaseVec n)) (hP : IsOpen P) (z : PhaseVec n) :
    (stdSpace P hP).form z = stdForm n := rfl

/-- The matrix `J` of the book, with the blocks `0`, `1`, `-1`, `0`. It is minus the matrix
`Matrix.J` of Mathlib. -/
def symJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 (-1) 0

theorem symJ_eq (n : ℕ) : symJ n = -Matrix.J (Fin n) ℝ := by
  rw [symJ, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]

theorem symJ_mul_symJ (n : ℕ) : symJ n * symJ n = -1 := by
  rw [symJ_eq, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.J_squared]

theorem stdForm_eq_dot (a b : PhaseVec n) : stdForm n a b = a ⬝ᵥ symJ n *ᵥ b := by
  rw [stdForm_apply, symJ, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    Matrix.one_mulVec, Matrix.neg_mulVec, zero_add, add_zero, Function.comp_apply, Pi.neg_apply,
    mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  ring

/-- The two matrix tests `DᵀJD = J` and `DJDᵀ = J` say the same. -/
theorem symJ_iff (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (Dᵀ * symJ n * D = symJ n ↔ D ∈ Matrix.symplecticGroup (Fin n) ℝ) ∧
      (D * symJ n * Dᵀ = symJ n ↔ D ∈ Matrix.symplecticGroup (Fin n) ℝ) := by
  constructor
  · rw [SymplecticGroup.mem_iff', symJ_eq, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
  · rw [SymplecticGroup.mem_iff, symJ_eq, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- The entries of `DᵀJD` are the values of the form on the columns of `D`. -/
theorem transpose_symJ_apply (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x y : Fin n ⊕ Fin n) : (Dᵀ * symJ n * D) x y = stdForm n (Dᵀ x) (Dᵀ y) := by
  rw [Matrix.mul_mul_apply, stdForm_eq_dot]

theorem symJ_transpose_apply (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x y : Fin n ⊕ Fin n) : (D * symJ n * Dᵀ) x y = stdForm n (D x) (D y) := by
  rw [Matrix.mul_mul_apply, stdForm_eq_dot, Matrix.transpose_transpose]

theorem symJ_apply (x y : Fin n ⊕ Fin n) :
    symJ n x y = stdForm n (Pi.single x 1) (Pi.single y 1) := by
  rw [stdForm_eq_dot]
  simp

/-- A matrix keeps the form if and only if `DᵀJD = J`. -/
theorem stdForm_mulVec_iff (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (∀ a b, stdForm n (D *ᵥ a) (D *ᵥ b) = stdForm n a b) ↔ Dᵀ * symJ n * D = symJ n := by
  have key : ∀ a b, stdForm n (D *ᵥ a) (D *ᵥ b) = a ⬝ᵥ (Dᵀ * symJ n * D) *ᵥ b := fun a b => by
    rw [stdForm_eq_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec a Dᵀ, Matrix.vecMul_transpose]
  constructor
  · intro h
    ext x y
    rw [symJ_apply, ← h, transpose_symJ_apply]
    have h1 : ∀ x, D *ᵥ Pi.single x 1 = Dᵀ x := fun x => by
      ext y
      simp
    rw [h1, h1]
  · intro h a b
    rw [key, h, stdForm_eq_dot]

/-- For a real `2n × 2n` matrix `P` the following are equivalent: the map `z ↦ Pz` of `ℝ²ⁿ` is
canonical; `PᵀJP = J`; `PJPᵀ = J`. In this case `P⁻¹ = -JPᵀJ` and `det P = 1`. -/
@[book "prop:cano-linear"]
theorem linear_canonical (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (IsCanonicalMap (stdSpace univ isOpen_univ) (stdSpace univ isOpen_univ) (fun z => P *ᵥ z) ↔
      Pᵀ * symJ n * P = symJ n) ∧
    (Pᵀ * symJ n * P = symJ n ↔ P * symJ n * Pᵀ = symJ n) ∧
    (Pᵀ * symJ n * P = symJ n → P⁻¹ = -(symJ n * Pᵀ * symJ n) ∧ P.det = 1) := by
  have hd : ∀ z, HasFDerivAt (fun z : PhaseVec n => P *ᵥ z)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)) z := fun z =>
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).hasFDerivAt
  have hs : ContDiff ℝ ∞ (fun z : PhaseVec n => P *ᵥ z) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)).contDiff
  refine ⟨?_, ?_, ?_⟩
  · rw [← stdForm_mulVec_iff]
    constructor
    · intro h a b
      have h1 := h.pull 0 (mem_univ _) a b
      rw [(hd 0).fderiv] at h1
      exact h1
    · intro h
      refine ⟨hs.contDiffOn, mapsTo_univ _ _, fun z _ a b => ?_⟩
      rw [(hd z).fderiv]
      exact h a b
  · rw [(symJ_iff P).1, (symJ_iff P).2]
  · intro h
    refine ⟨Matrix.inv_eq_left_inv ?_, SymplecticGroup.det_eq_one ((symJ_iff P).1.mp h)⟩
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, h,
      symJ_mul_symJ, neg_neg]

/-- For `n = 1` the condition `det P = 1` is also sufficient. -/
@[book "prop:cano-linear"]
theorem linear_canonical_plane (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    Pᵀ * symJ 1 * P = symJ 1 ↔ P.det = 1 := by
  refine ⟨fun h => ((linear_canonical P).2.2 h).2, fun h => ?_⟩
  have h1 : P.det = P (Sum.inl 0) (Sum.inl 0) * P (Sum.inr 0) (Sum.inr 0) -
      P (Sum.inl 0) (Sum.inr 0) * P (Sum.inr 0) (Sum.inl 0) := by
    rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 1)).symm P,
      Matrix.det_fin_two]
    rfl
  rw [h1] at h
  rw [← stdForm_mulVec_iff]
  intro a b
  simp only [stdForm_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  linear_combination (a (Sum.inl 0) * b (Sum.inr 0) - a (Sum.inr 0) * b (Sum.inl 0)) * h

/-! ### The bracket in coordinates -/

theorem apply_eq_sum (L : PhaseVec n →L[ℝ] ℝ) (b : PhaseVec n) :
    L b = ∑ x, b x * L (Pi.single x 1) := by
  conv_lhs => rw [← Finset.univ_sum_single b]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (Pi.single x (b x) : PhaseVec n) = b x • Pi.single x 1 := by
    ext y
    simp [Pi.single_apply]
  rw [h, map_smul, smul_eq_mul]

/-- The partial derivatives `∂f/∂qⁱ` (index `inl i`) and `∂f/∂pᵢ` (index `inr i`). -/
noncomputable def grad (f : PhaseVec n → ℝ) (z : PhaseVec n) : PhaseVec n :=
  fun x => fderiv ℝ f z (Pi.single x 1)

variable {P P' : Set (PhaseVec n)} {hP : IsOpen P} {hP' : IsOpen P'} {z : PhaseVec n}

theorem stdSpace_field (hz : z ∈ P) (f : PhaseVec n → ℝ) : (stdSpace P hP).field f z =
    Sum.elim (fun i => grad f z (Sum.inr i)) fun i => -grad f z (Sum.inl i) := by
  refine ((stdSpace P hP).eq_field hz fun b => ?_).symm
  rw [stdSpace_form, stdForm_apply, apply_eq_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sum.elim_inl, Sum.elim_inr, grad, grad]
  ring

/-- In canonical coordinates `{f, g} = ∑ (∂f/∂qⁱ ∂g/∂pᵢ - ∂f/∂pᵢ ∂g/∂qⁱ)`. -/
theorem stdSpace_bracket (hz : z ∈ P) (f g : PhaseVec n → ℝ) :
    (stdSpace P hP).bracket f g z = stdForm n (grad f z) (grad g z) := by
  rw [(stdSpace P hP).bracket_eq hz, stdSpace_field hz, apply_eq_sum, stdForm_apply,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sum.elim_inl, Sum.elim_inr, grad, grad, grad, grad]
  ring

/-! ### Tests for canonical maps -/

/-- The matrix `D` of the partial derivatives of a map. -/
noncomputable def jac (Φ : PhaseVec n → PhaseVec n) (z : PhaseVec n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun x y => fderiv ℝ Φ z (Pi.single y 1) x

theorem jac_mulVec (Φ : PhaseVec n → PhaseVec n) (z a : PhaseVec n) :
    jac Φ z *ᵥ a = fderiv ℝ Φ z a := by
  ext x
  have h := apply_eq_sum ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin n ⊕ Fin n => ℝ) x).comp (fderiv ℝ Φ z)) a
  change fderiv ℝ Φ z a x = ∑ y, a y * fderiv ℝ Φ z (Pi.single y 1) x at h
  rw [h]
  simp only [Matrix.mulVec, dotProduct, jac, Matrix.of_apply]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem jac_apply {Φ : PhaseVec n → PhaseVec n} (hΦ : DifferentiableAt ℝ Φ z)
    (x : Fin n ⊕ Fin n) : jac Φ z x = grad (fun w => Φ w x) z := by
  ext y
  have h : HasFDerivAt (fun w => Φ w x) _ z := hasFDerivAt_pi'.mp hΦ.hasFDerivAt x
  rw [grad, h.fderiv]
  rfl

end Standard

section Tests

variable {Z Z' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Z'] {P : Set Z} {P' : Set Z'}
  {Φ : Z → Z'}

/-- A smooth map `Φ : N → N'` of symplectic manifolds of the same dimension is canonical if and only
if it keeps all brackets, `{f ∘ Φ, g ∘ Φ} = {f, g} ∘ Φ` for all smooth `f` and `g` on `N'`.

This is the case of symplectic manifolds that are open sets of vector spaces. -/
theorem canonical_iff_brackets (σ : SymplecticForm P) (σ' : SymplecticForm P')
    (hΦ : ContDiffOn ℝ ∞ Φ P) (hm : MapsTo Φ P P')
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ Z') :
    IsCanonicalMap σ σ' Φ ↔ ∀ f g : Z' → ℝ, ContDiffOn ℝ ∞ f P' → ContDiffOn ℝ ∞ g P' →
      ∀ z ∈ P, σ.bracket (fun w => f (Φ w)) (fun w => g (Φ w)) z = σ'.bracket f g (Φ z) := by
  have hcomp : ∀ {f : Z' → ℝ}, ContDiffOn ℝ ∞ f P' → ∀ {z}, z ∈ P → ∀ b,
      fderiv ℝ (fun w => f (Φ w)) z b = fderiv ℝ f (Φ z) (fderiv ℝ Φ z b) := by
    intro f hf z hz b
    have h1 := ((hf.differentiableOn (by simp)).differentiableAt
      (σ'.isOpen.mem_nhds (hm hz))).hasFDerivAt
    have h2 := HasFDerivAt.comp (g := f) z h1 (hasFDerivAt_of_smooth σ hΦ hz)
    have h3 : fderiv ℝ (fun w => f (Φ w)) z = _ := h2.fderiv
    rw [h3]
    rfl
  constructor
  · intro h f g hf hg z hz
    rw [σ.bracket_eq hz, hcomp hf hz,
      (canonical_iff_fields σ σ' hΦ hm hdim).mp h g hg z hz, σ'.bracket_eq (hm hz)]
  · intro h
    refine pull_of_fields σ σ' hΦ hm hdim fun l z hz => ?_
    by_contra hne
    obtain ⟨β, hβ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.mpr hne)
    have h1 := h β l β.contDiff.contDiffOn l.contDiff.contDiffOn z hz
    rw [σ.bracket_eq hz, hcomp β.contDiff.contDiffOn hz, σ'.bracket_eq (hm hz),
      ContinuousLinearMap.fderiv] at h1
    exact hβ (by rw [map_sub, h1, sub_self])

/-- In canonical coordinates on both sides, let `D` be the matrix of the partial derivatives of `Φ`,
and let `(Q¹, …, Qⁿ, P₁, …, Pₙ)` be the components of `Φ`. Then `Φ` is canonical if and only if
`DᵀJD = J` at all points, if and only if `DJDᵀ = J` at all points, and if and only if
`{Qⁱ, Qʲ} = 0`, `{Pᵢ, Pⱼ} = 0` and `{Qⁱ, Pⱼ} = δᵢⱼ` for all `i` and `j`.

In Lean: `N` and `N'` are open sets of `ℝ²ⁿ`, the images of two canonical charts. For a covering
with canonical charts the statement is used for each pair of charts.

This is the case of symplectic manifolds that are open sets of vector spaces. -/
theorem canonical_iff_matrix {n : ℕ} {P P' : Set (PhaseVec n)} (hP : IsOpen P) (hP' : IsOpen P')
    {Φ : PhaseVec n → PhaseVec n} (hΦ : ContDiffOn ℝ ∞ Φ P) (hm : MapsTo Φ P P') :
    (IsCanonicalMap (stdSpace P hP) (stdSpace P' hP') Φ ↔
      ∀ z ∈ P, (jac Φ z)ᵀ * symJ n * jac Φ z = symJ n) ∧
    (IsCanonicalMap (stdSpace P hP) (stdSpace P' hP') Φ ↔
      ∀ z ∈ P, jac Φ z * symJ n * (jac Φ z)ᵀ = symJ n) ∧
    (IsCanonicalMap (stdSpace P hP) (stdSpace P' hP') Φ ↔ ∀ z ∈ P, ∀ i j,
      (stdSpace P hP).bracket (fun w => Φ w (Sum.inl i)) (fun w => Φ w (Sum.inl j)) z = 0 ∧
      (stdSpace P hP).bracket (fun w => Φ w (Sum.inr i)) (fun w => Φ w (Sum.inr j)) z = 0 ∧
      (stdSpace P hP).bracket (fun w => Φ w (Sum.inl i)) (fun w => Φ w (Sum.inr j)) z =
        if i = j then 1 else 0) := by
  have h1 : IsCanonicalMap (stdSpace P hP) (stdSpace P' hP') Φ ↔
      ∀ z ∈ P, (jac Φ z)ᵀ * symJ n * jac Φ z = symJ n := by
    constructor
    · intro h z hz
      rw [← stdForm_mulVec_iff]
      intro a b
      rw [jac_mulVec, jac_mulVec]
      exact h.pull z hz a b
    · intro h
      refine ⟨hΦ, hm, fun z hz a b => ?_⟩
      have h2 := (stdForm_mulVec_iff _).mpr (h z hz) a b
      rw [jac_mulVec, jac_mulVec] at h2
      exact h2
  have h2 : IsCanonicalMap (stdSpace P hP) (stdSpace P' hP') Φ ↔
      ∀ z ∈ P, jac Φ z * symJ n * (jac Φ z)ᵀ = symJ n := by
    rw [h1]
    exact forall₂_congr fun z _ => by rw [(symJ_iff _).1, (symJ_iff _).2]
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  refine forall₂_congr fun z hz => ?_
  have hd := (hasFDerivAt_of_smooth (stdSpace P hP) hΦ hz).differentiableAt
  have key : ∀ x y, (stdSpace P hP).bracket (fun w => Φ w x) (fun w => Φ w y) z =
      (jac Φ z * symJ n * (jac Φ z)ᵀ) x y := fun x y => by
    rw [stdSpace_bracket hz, symJ_transpose_apply, jac_apply hd, jac_apply hd]
  simp only [key]
  constructor
  · intro h i j
    rw [h, symJ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.one_apply]
    exact ⟨rfl, rfl, rfl⟩
  · intro h
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · rw [(h i j).1]
      rfl
    · rw [(h i j).2.2, symJ, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    · rw [symJ_transpose_apply, stdForm_skew, ← symJ_transpose_apply, (h j i).2.2, symJ,
        Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply]
      simp only [eq_comm]
    · rw [(h i j).2.1]
      rfl

end Tests

/-! ### Cotangent lifts -/

section Lift

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-- `h` is a diffeomorphism of the open set `W` onto the open set `W'`, and `g` is its inverse. -/
structure IsDiffeo {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (h : A → B) (g : B → A) (W : Set A) (W' : Set B) : Prop where
  isOpen : IsOpen W
  isOpen' : IsOpen W'
  smooth : ContDiffOn ℝ ∞ h W
  smooth' : ContDiffOn ℝ ∞ g W'
  mapsTo : MapsTo h W W'
  mapsTo' : MapsTo g W' W
  left_inv : LeftInvOn g h W
  right_inv : RightInvOn g h W'

/-- Let `h : Q → Q'` be a diffeomorphism. Its **cotangent lift** is the map `ĥ : T*Q → T*Q'` with
`ĥ(q, p) = (h(q), p ∘ (dh_q)⁻¹)`.

In Lean: `Q` and `Q'` are open sets, the images of charts.

This is the case of a configuration space that is an open set of a vector space. -/
noncomputable def cotLift (h : E → E') (z : Cot E) : Cot E' :=
  (h z.1, z.2.comp (fderiv ℝ h z.1).inverse)

namespace IsDiffeo

variable {h : E → E'} {g : E' → E} {W : Set E} {W' : Set E'}

theorem symm (D : IsDiffeo h g W W') : IsDiffeo g h W' W :=
  ⟨D.isOpen', D.isOpen, D.smooth', D.smooth, D.mapsTo', D.mapsTo, D.right_inv, D.left_inv⟩

theorem hasFDerivAt (D : IsDiffeo h g W W') {q : E} (hq : q ∈ W) :
    HasFDerivAt h (fderiv ℝ h q) q :=
  ((D.smooth.differentiableOn (by simp)).differentiableAt (D.isOpen.mem_nhds hq)).hasFDerivAt

/-- The derivatives of a diffeomorphism and its inverse are inverse to each other. -/
theorem fderiv_comp (D : IsDiffeo h g W W') {q : E} (hq : q ∈ W) :
    (fderiv ℝ g (h q)).comp (fderiv ℝ h q) = ContinuousLinearMap.id ℝ E := by
  have h1 := HasFDerivAt.comp (g := g) q (D.symm.hasFDerivAt (D.mapsTo hq)) (D.hasFDerivAt hq)
  refine (h1.congr_of_eventuallyEq ?_).unique (hasFDerivAt_id q)
  filter_upwards [D.isOpen.mem_nhds hq] with w hw using (D.left_inv hw).symm

theorem fderiv_comp' (D : IsDiffeo h g W W') {q : E} (hq : q ∈ W) :
    (fderiv ℝ h q).comp (fderiv ℝ g (h q)) = ContinuousLinearMap.id ℝ E' := by
  have h1 := D.symm.fderiv_comp (D.mapsTo hq)
  rwa [D.left_inv hq] at h1

theorem inverse_fderiv (D : IsDiffeo h g W W') {q : E} (hq : q ∈ W) :
    (fderiv ℝ h q).inverse = fderiv ℝ g (h q) :=
  ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.equivOfInverse (fderiv ℝ h q)
    (fderiv ℝ g (h q)) (fun a => congrArg (fun l : E →L[ℝ] E => l a) (D.fderiv_comp hq))
    fun a => congrArg (fun l : E' →L[ℝ] E' => l a) (D.fderiv_comp' hq))

theorem cotLift_eq (D : IsDiffeo h g W W') {q : E} (hq : q ∈ W) (p : E →L[ℝ] ℝ) :
    cotLift h (q, p) = (h q, p.comp (fderiv ℝ g (h q))) := by
  rw [cotLift, D.inverse_fderiv hq]

theorem contDiffOn_cotLift (D : IsDiffeo h g W W') :
    ContDiffOn ℝ ∞ (cotLift h) (W ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : Cot E => h z.1) (W ×ˢ univ) :=
    D.smooth.comp contDiffOn_fst fun z hz => hz.1
  have h2 : ContDiffOn ℝ ∞ (fun z : Cot E => fderiv ℝ g (h z.1)) (W ×ˢ univ) :=
    ContDiffOn.comp (g := fderiv ℝ g) (D.smooth'.fderiv_of_isOpen D.isOpen' (m := ∞) (by simp)) h1
      fun z hz => D.mapsTo hz.1
  exact (h1.prodMk (contDiffOn_snd.clm_comp h2)).congr fun z hz => D.cotLift_eq hz.1 z.2

theorem cotLift_symm (D : IsDiffeo h g W W') : LeftInvOn (cotLift g) (cotLift h) (W ×ˢ univ) := by
  rintro ⟨q, p⟩ ⟨hq, -⟩
  rw [D.cotLift_eq hq, D.symm.cotLift_eq (D.mapsTo hq), D.left_inv hq,
    ContinuousLinearMap.comp_assoc, D.fderiv_comp hq, ContinuousLinearMap.comp_id]

theorem cotLift (D : IsDiffeo h g W W') :
    IsDiffeo (cotLift h) (cotLift g) (W ×ˢ univ) (W' ×ˢ univ) where
  isOpen := D.isOpen.prod isOpen_univ
  isOpen' := D.isOpen'.prod isOpen_univ
  smooth := D.contDiffOn_cotLift
  smooth' := D.symm.contDiffOn_cotLift
  mapsTo := fun _ hz => ⟨D.mapsTo hz.1, mem_univ _⟩
  mapsTo' := fun _ hz => ⟨D.mapsTo' hz.1, mem_univ _⟩
  left_inv := D.cotLift_symm
  right_inv := D.symm.cotLift_symm

end IsDiffeo

/-- A smooth map that keeps the tautological one-form keeps `σ = -dλ`. -/
theorem canonical_of_tautological {P : Set (Cot E)} {P' : Set (Cot E')} (hP : IsOpen P)
    (hP' : IsOpen P') {Φ : Cot E → Cot E'} (hΦ : ContDiffOn ℝ ∞ Φ P) (hm : MapsTo Φ P P')
    (h : ∀ z ∈ P, ∀ b, tautological E' (Φ z) (fderiv ℝ Φ z b) = tautological E z b) :
    IsCanonicalMap (canonical P hP) (canonical P' hP') Φ := by
  refine ⟨hΦ, hm, fun z hz a b => ?_⟩
  have hd1 := hasFDerivAt_of_smooth (canonical P hP) hΦ hz
  have hd2 : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
    ((hΦ.contDiffAt (hP.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ Φ) z u v = fderiv ℝ (fderiv ℝ Φ) z v u :=
    (hΦ.contDiffAt (hP.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  have key : ∀ a b, tautological E' (fderiv ℝ Φ z a) (fderiv ℝ Φ z b) +
      tautological E' (Φ z) (fderiv ℝ (fderiv ℝ Φ) z a b) = tautological E a b := by
    intro a b
    have h0 := HasFDerivAt.comp (g := tautological E') z
      ((tautological E').hasFDerivAt (x := Φ z)) hd1
    have h1 := h0.clm_apply (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const b z))
    have h2 : HasFDerivAt (fun w => tautological E w b) _ z :=
      ((tautological E).hasFDerivAt (x := z)).clm_apply (hasFDerivAt_const b z)
    have h3 : (fun w => tautological E w b) =ᶠ[𝓝 z]
        fun w => tautological E' (Φ w) (fderiv ℝ Φ w b) := by
      filter_upwards [hP.mem_nhds hz] with w hw using (h w hw b).symm
    have h4 := congrArg (fun l : Cot E →L[ℝ] ℝ => l a) ((h1.congr_of_eventuallyEq h3).unique h2)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add, Function.comp_apply] at h4
    linarith
  have h1 := key a b
  have h2 := key b a
  rw [hsymm b a] at h2
  change tautological E' (fderiv ℝ Φ z b) (fderiv ℝ Φ z a) -
    tautological E' (fderiv ℝ Φ z a) (fderiv ℝ Φ z b) = tautological E b a - tautological E a b
  linarith

/-- The cotangent lift `ĥ` is a diffeomorphism. It keeps the tautological one-form, `ĥ*λ' = λ`, and
so it is canonical.

This is the case of a configuration space that is an open set of a vector space. -/
theorem cotangent_lift {h : E → E'} {g : E' → E} {W : Set E} {W' : Set E'}
    (D : IsDiffeo h g W W') :
    IsDiffeo (cotLift h) (cotLift g) (W ×ˢ univ) (W' ×ˢ univ) ∧
    (∀ z ∈ (W ×ˢ univ : Set (Cot E)), ∀ b,
      tautological E' (cotLift h z) (fderiv ℝ (cotLift h) z b) = tautological E z b) ∧
    IsCanonicalMap (canonical (W ×ˢ univ) (D.isOpen.prod isOpen_univ))
      (canonical (W' ×ˢ univ) (D.isOpen'.prod isOpen_univ)) (cotLift h) := by
  have key : ∀ z ∈ (W ×ˢ univ : Set (Cot E)), ∀ b,
      tautological E' (cotLift h z) (fderiv ℝ (cotLift h) z b) = tautological E z b := by
    rintro ⟨q, p⟩ hz b
    have h1 := HasFDerivAt.comp (g := Prod.fst) (q, p)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := cotLift h (q, p))) (D.cotLift.hasFDerivAt hz)
    have h2 := HasFDerivAt.comp (g := h) (q, p) (D.hasFDerivAt hz.1)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, p)))
    have h3 : (fderiv ℝ (cotLift h) (q, p) b).1 = fderiv ℝ h q b.1 :=
      congrArg (fun l : Cot E →L[ℝ] E' => l b) (HasFDerivAt.unique h1 h2)
    rw [tautological_apply, h3, D.cotLift_eq hz.1]
    change p (fderiv ℝ g (h q) (fderiv ℝ h q b.1)) = p b.1
    rw [show fderiv ℝ g (h q) (fderiv ℝ h q b.1) = b.1 from
      congrArg (fun l : E →L[ℝ] E => l b.1) (D.fderiv_comp hz.1)]
  exact ⟨D.cotLift, key, canonical_of_tautological _ _ D.cotLift.smooth D.cotLift.mapsTo key⟩

/-- The lift of `h₁ ∘ h₂` is the lift of `h₁` after the lift of `h₂`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem cotLift_comp {h₂ : E → E'} {g₂ : E' → E} {h₁ : E' → E''} {g₁ : E'' → E'} {W : Set E}
    {W' : Set E'} {W'' : Set E''} (D₁ : IsDiffeo h₁ g₁ W' W'') (D₂ : IsDiffeo h₂ g₂ W W') {q : E}
    (hq : q ∈ W) (p : E →L[ℝ] ℝ) :
    cotLift (fun x => h₁ (h₂ x)) (q, p) = cotLift h₁ (cotLift h₂ (q, p)) := by
  have D : IsDiffeo (fun x => h₁ (h₂ x)) (fun y => g₂ (g₁ y)) W W'' :=
    ⟨D₂.isOpen, D₁.isOpen', D₁.smooth.comp D₂.smooth D₂.mapsTo,
      D₂.smooth'.comp D₁.smooth' D₁.mapsTo', fun x hx => D₁.mapsTo (D₂.mapsTo hx),
      fun x hx => D₂.mapsTo' (D₁.mapsTo' hx),
      fun x hx => by rw [D₁.left_inv (D₂.mapsTo hx), D₂.left_inv hx],
      fun x hx => by rw [D₂.right_inv (D₁.mapsTo' hx), D₁.right_inv hx]⟩
  have hq' := D₂.mapsTo hq
  have h1 := HasFDerivAt.comp (g := g₂) (h₁ (h₂ q))
    (f := g₁) (f' := fderiv ℝ g₁ (h₁ (h₂ q))) (g' := fderiv ℝ g₂ (h₂ q))
    (by
      rw [D₁.left_inv hq']
      exact D₂.symm.hasFDerivAt hq')
    (D₁.symm.hasFDerivAt (D₁.mapsTo hq'))
  have h2 : fderiv ℝ (fun y => g₂ (g₁ y)) (h₁ (h₂ q)) = _ := h1.fderiv
  rw [D.cotLift_eq hq, D₂.cotLift_eq hq, D₁.cotLift_eq hq', h2, ContinuousLinearMap.comp_assoc]

/-! ### The momentum map -/

section Momentum

variable [FiniteDimensional ℝ E] {W : Set E}

/-- The function `M_X(q, p) = ⟨p, X(q)⟩` of a field `X` on the configuration space. -/
noncomputable def momentumFn (X : E → E) (z : Cot E) : ℝ := z.2 (X z.1)

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_momentumFn {X : E → E} (hX : ContDiffOn ℝ ∞ X W) :
    ContDiffOn ℝ ∞ (momentumFn X) (W ×ˢ univ) :=
  contDiffOn_snd.clm_apply (hX.comp contDiffOn_fst mapsTo_fst_prod)

omit [FiniteDimensional ℝ E] in
theorem fderiv_momentumFn {X : E → E} {z : Cot E} (hX : DifferentiableAt ℝ X z.1) (b : Cot E) :
    fderiv ℝ (momentumFn X) z b = z.2 (fderiv ℝ X z.1 b.1) + b.2 (X z.1) := by
  have h1 : HasFDerivAt (fun w : Cot E => X w.1) _ z :=
    HasFDerivAt.comp (g := X) z hX.hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h2 : HasFDerivAt (momentumFn X) _ z := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).clm_apply h1
  rw [h2.fderiv]
  rfl

/-- The Hamiltonian field of `M_X` is `(X(q), -p ∘ DX(q))`. -/
theorem field_momentumFn {P : Set (Cot E)} (hP : IsOpen P) {X : E → E} {z : Cot E} (hz : z ∈ P)
    (hX : DifferentiableAt ℝ X z.1) :
    (canonical P hP).field (momentumFn X) z = (X z.1, -z.2.comp (fderiv ℝ X z.1)) := by
  rw [canonical_field_iff hP hz]
  constructor
  · intro β
    rw [fderiv_momentumFn hX, map_zero, map_zero, zero_add]
  · intro b
    rw [fderiv_momentumFn hX, zero_apply, add_zero, neg_apply, neg_neg]
    rfl

/-- For fields `X` and `Y` on the configuration space, `{⟨p, X⟩, ⟨p, Y⟩} = -⟨p, [X, Y]⟩`. -/
theorem bracket_momentumFn {P : Set (Cot E)} (hP : IsOpen P) {X Y : E → E} {z : Cot E} (hz : z ∈ P)
    (hX : DifferentiableAt ℝ X z.1) (hY : DifferentiableAt ℝ Y z.1) :
    (canonical P hP).bracket (momentumFn X) (momentumFn Y) z =
      -momentumFn (VectorField.lieBracket ℝ X Y) z := by
  rw [(canonical P hP).bracket_eq hz, field_momentumFn hP hz hY, fderiv_momentumFn hX, momentumFn,
    VectorField.lieBracket, map_sub, neg_apply, ContinuousLinearMap.comp_apply]
  ring

/-- **Proposition (the momentum map), part 1.** The generator of the lifted action is the
Hamiltonian field of `M_ξ(q, p) = ⟨p, ξ_Q(q)⟩`.

In Lean: `h_s` is the action of the one-parameter group of `ξ`, near `s = 0` and near a point `q₀`
of an open set. It is smooth in `(s, q)`, and `h_0` is the identity. The field `X` is its generator
`ξ_Q`. The lifts are differentiated in `s` at `s = 0`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem momentum_generator {P : Set (Cot E)} (hP : IsOpen P) {h : ℝ × E → E} {X : E → E}
    {z : Cot E} (hz : z ∈ P) (hh : ContDiffAt ℝ ∞ h (0, z.1)) (h0 : ∀ᶠ q in 𝓝 z.1, h (0, q) = q)
    (hX : ∀ᶠ q in 𝓝 z.1, HasDerivAt (fun s => h (s, q)) (X q) 0) :
    HasDerivAt (fun s => cotLift (fun q => h (s, q)) z)
      ((canonical P hP).field (momentumFn X) z) 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨q, p⟩ := z
  change ContDiffAt ℝ ∞ h (0, q) at hh
  change ∀ᶠ x in 𝓝 q, h (0, x) = x at h0
  change ∀ᶠ x in 𝓝 q, HasDerivAt (fun s => h (s, x)) (X x) 0 at hX
  -- the derivatives of `h` near `(0, q)`
  have hev : ∀ᶠ w in 𝓝 ((0 : ℝ), q), ContDiffAt ℝ 1 h w :=
    (hh.of_le (by simp)).eventually (by simp)
  have hdd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (0, q)) (0, q) :=
    ((hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ h) (0, q) u v = fderiv ℝ (fderiv ℝ h) (0, q) v u :=
    hh.isSymmSndFDerivAt (by simp)
  have hslice : ∀ w : ℝ × E, ContDiffAt ℝ 1 h w → fderiv ℝ (fun x => h (w.1, x)) w.2 =
      (fderiv ℝ h w).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun w hw => by
    have h1 : HasFDerivAt h (fderiv ℝ h w) (w.1, w.2) :=
      (hw.differentiableAt (by simp)).hasFDerivAt
    exact (HasFDerivAt.comp (g := h) (f := fun x => (w.1, x)) w.2 h1
      (hasFDerivAt_prodMk_right w.1 w.2)).fderiv
  have hcurve : HasDerivAt (fun s : ℝ => (s, q)) ((1 : ℝ), (0 : E)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)
  -- the field `X` near `q`, and its derivative
  have hXeq : X =ᶠ[𝓝 q] fun x => fderiv ℝ h (0, x) (1, 0) := by
    have hc : Tendsto (fun x : E => ((0 : ℝ), x)) (𝓝 q) (𝓝 ((0 : ℝ), q)) :=
      (Continuous.prodMk_right (0 : ℝ)).tendsto q
    filter_upwards [hX, hc.eventually hev] with x hx hw
    have h1 := (hw.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun s : ℝ => (s, x)) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
    exact hx.unique h1
  have hXd : HasFDerivAt X
      (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
        (fderiv ℝ (fderiv ℝ h) (0, q))).comp (ContinuousLinearMap.inr ℝ ℝ E)) q := by
    have h1 : HasFDerivAt (fun x => fderiv ℝ h (0, x)) _ q :=
      HasFDerivAt.comp (g := fderiv ℝ h) (f := fun x : E => ((0 : ℝ), x)) q hdd
        (hasFDerivAt_prodMk_right (0 : ℝ) q)
    have h2 := (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp q h1
    exact h2.congr_of_eventuallyEq hXeq
  -- the derivative of `Dh_s(q)` in `s`
  have hD : HasDerivAt (fun s => fderiv ℝ (fun x => h (s, x)) q) (fderiv ℝ X q) 0 := by
    have h1 : HasDerivAt (fun s => fderiv ℝ h (s, q))
        (fderiv ℝ (fderiv ℝ h) (0, q) ((1 : ℝ), (0 : E))) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fderiv ℝ h) (f := fun s : ℝ => (s, q)) hdd hcurve
    have h2 := h1.clm_comp (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ ℝ E))
    have h3 : fderiv ℝ X q = (fderiv ℝ (fderiv ℝ h) (0, q) ((1 : ℝ), (0 : E))).comp
        (ContinuousLinearMap.inr ℝ ℝ E) := by
      rw [hXd.fderiv]
      ext b
      exact hsymm (0, b) (1, 0)
    rw [h3]
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [ContinuousLinearMap.comp_zero, add_zero]
    · filter_upwards [hcurve.continuousAt.eventually hev] with s hs using hslice (s, q) hs
  have hD0 : fderiv ℝ (fun x => h (0, x)) q = ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id (𝕜 := ℝ) q).congr_of_eventuallyEq h0).fderiv
  -- the derivative of the inverse
  have hI : HasDerivAt (fun s => (fderiv ℝ (fun x => h (s, x)) q).inverse) (-fderiv ℝ X q) 0 := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := Ring.inverse)
      (f := fun s => fderiv ℝ (fun x => h (s, x)) q) (by rw [hD0]; exact h1) hD
    rw [ContinuousLinearMap.ringInverse_eq_inverse] at h2
    refine HasDerivAt.congr_deriv h2 ?_
    simp
  rw [field_momentumFn hP hz hXd.differentiableAt]
  refine HasDerivAt.prodMk hX.self_of_nhds ?_
  refine ((hasDerivAt_const (0 : ℝ) p).clm_comp hI).congr_deriv ?_
  rw [ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.comp_neg]

/-- **Proposition (the momentum map), part 2.** `{M_ξ, M_η} = M_[ξ, η]`.

In Lean: the action enters through its generators `ρ ξ = ξ_Q`. For a left action they satisfy
`[ξ_Q, η_Q] = -[ξ, η]_Q`, and this is the hypothesis `hρ`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem momentum_bracket {𝔤 : Type*} [LieRing 𝔤] {P : Set (Cot E)} (hP : IsOpen P)
    {ρ : 𝔤 → E → E} (hs : ∀ ξ, ∀ z ∈ P, DifferentiableAt ℝ (ρ ξ) z.1)
    (hρ : ∀ ξ η, ∀ z ∈ P, VectorField.lieBracket ℝ (ρ ξ) (ρ η) z.1 = -ρ ⁅ξ, η⁆ z.1)
    (ξ η : 𝔤) {z : Cot E} (hz : z ∈ P) :
    (canonical P hP).bracket (momentumFn (ρ ξ)) (momentumFn (ρ η)) z =
      momentumFn (ρ ⁅ξ, η⁆) z := by
  rw [bracket_momentumFn hP hz (hs ξ z hz) (hs η z hz), momentumFn, hρ ξ η z hz, map_neg, neg_neg,
    momentumFn]

/-- **Proposition (the momentum map), part 3.** If a function `H` on `T*Q` is invariant under the
lifted action, then every `M_ξ` is a first integral of `X_H`.

In Lean: as in part 1, `h_s` is the action of the one-parameter group of `ξ` near `s = 0`.

This is the case of a configuration space that is an open set of a vector space. -/
theorem momentum_first_integral {P : Set (Cot E)} (hP : IsOpen P) {h : ℝ × E → E} {X : E → E}
    (hW : IsOpen W) (hPW : ∀ z ∈ P, z.1 ∈ W) (hh : ∀ q ∈ W, ContDiffAt ℝ ∞ h (0, q))
    (h0 : ∀ q ∈ W, h (0, q) = q) (hX : ∀ q ∈ W, HasDerivAt (fun s => h (s, q)) (X q) 0)
    (hXs : ContDiffOn ℝ ∞ X W) {H : Cot E → ℝ} (hH : ContDiffOn ℝ ∞ H P)
    (hinv : ∀ z ∈ P, ∀ᶠ s in 𝓝 (0 : ℝ), H (cotLift (fun q => h (s, q)) z) = H z) (I : Set ℝ)
    (z : ℝ → Cot E) (hI : IsOpen I) (hI' : IsPreconnected I)
    (hz : (canonical P hP).IsMotion (fun p => H p.2) I z) :
    ∀ s ∈ I, ∀ t ∈ I, momentumFn X (z s) = momentumFn X (z t) := by
  have hM : ContDiffOn ℝ ∞ (momentumFn X) P :=
    (contDiffOn_momentumFn hXs).mono fun w hw => ⟨hPW w hw, mem_univ _⟩
  refine (first_integral_autonomous (canonical P hP) hH hM).mpr (fun w hw => ?_) I z hI hI' hz
  have hWw := hW.mem_nhds (hPW w hw)
  have h1 := momentum_generator hP hw (hh _ (hPW w hw)) (by filter_upwards [hWw] using h0)
    (by filter_upwards [hWw] using hX)
  have h2 : cotLift (fun q => h (0, q)) w = w := by
    have h3 : fderiv ℝ (fun x => h (0, x)) w.1 = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id (𝕜 := ℝ) w.1).congr_of_eventuallyEq
        (by filter_upwards [hWw] using h0)).fderiv
    rw [cotLift, h3, ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id,
      h0 _ (hPW w hw)]
  have h4 : HasFDerivAt H (fderiv ℝ H w) (cotLift (fun q => h (0, q)) w) := by
    rw [h2]
    exact hasFDerivAt_of_smooth (canonical P hP) hH hw
  have h5 := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := H) h4 h1).unique
    ((hasDerivAt_const (0 : ℝ) (H w)).congr_of_eventuallyEq (hinv w hw))
  rw [(canonical P hP).bracket_skew hw H, (canonical P hP).bracket_eq hw, h5, neg_zero]

end Momentum

end Lift

end

section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

/-! ### Gradients on `ℝ³ × ℝ³` -/

/-- The linear map with the gradient `(a, b)`: `(x, y) ↦ a · x + b · y`. -/
noncomputable def gradForm (a b : E3) : E3 × E3 →L[ℝ] ℝ :=
  (innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ E3 E3) +
    (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem gradForm_apply (a b : E3) (x : E3 × E3) :
    gradForm a b x = ⟪a, x.1⟫_ℝ + ⟪b, x.2⟫_ℝ := rfl

/-- The function `f(q, p)` has the partial gradients `∂f/∂q = a` and `∂f/∂p = b` at `z`. -/
def HasGrad (f : E3 × E3 → ℝ) (a b : E3) (z : E3 × E3) : Prop := HasFDerivAt f (gradForm a b) z

section Grad

variable {f g : E3 × E3 → ℝ} {a b c d : E3} {z : E3 × E3}

theorem HasGrad.congr (h : HasGrad f a b z) (h1 : a = c) (h2 : b = d) : HasGrad f c d z := by
  rwa [← h1, ← h2]

theorem HasGrad.add (hf : HasGrad f a b z) (hg : HasGrad g c d z) :
    HasGrad (fun w => f w + g w) (a + c) (b + d) z :=
  (HasFDerivAt.add hf hg).congr_fderiv <| ContinuousLinearMap.ext fun x => by
    rw [add_apply, gradForm_apply, gradForm_apply, gradForm_apply, inner_add_left, inner_add_left]
    ring

theorem HasGrad.sub (hf : HasGrad f a b z) (hg : HasGrad g c d z) :
    HasGrad (fun w => f w - g w) (a - c) (b - d) z :=
  (HasFDerivAt.sub hf hg).congr_fderiv <| ContinuousLinearMap.ext fun x => by
    rw [sub_apply, gradForm_apply, gradForm_apply, gradForm_apply, inner_sub_left, inner_sub_left]
    ring

theorem HasGrad.const_mul (r : ℝ) (hf : HasGrad f a b z) :
    HasGrad (fun w => r * f w) (r • a) (r • b) z :=
  (HasFDerivAt.const_mul hf r).congr_fderiv <| ContinuousLinearMap.ext fun x => by
    rw [smul_apply, gradForm_apply, gradForm_apply, real_inner_smul_left, real_inner_smul_left,
      smul_eq_mul]
    ring

theorem HasGrad.mul (hf : HasGrad f a b z) (hg : HasGrad g c d z) :
    HasGrad (fun w => f w * g w) (f z • c + g z • a) (f z • d + g z • b) z :=
  (HasFDerivAt.mul hf hg).congr_fderiv <| ContinuousLinearMap.ext fun x => by
    rw [add_apply, smul_apply, smul_apply, gradForm_apply, gradForm_apply, gradForm_apply,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
    ring

theorem HasGrad.comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f z)) (hf : HasGrad f a b z) :
    HasGrad (fun w => φ (f w)) (φ' • a) (φ' • b) z :=
  (HasDerivAt.comp_hasFDerivAt z hφ hf).congr_fderiv <| ContinuousLinearMap.ext fun x => by
    rw [smul_apply, gradForm_apply, gradForm_apply, real_inner_smul_left, real_inner_smul_left,
      smul_eq_mul]
    ring

theorem hasGrad_inner_fst (u : E3) (z : E3 × E3) : HasGrad (fun w => ⟪u, w.1⟫_ℝ) u 0 z :=
  ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ E3 E3)).hasFDerivAt.congr_fderiv <|
    ContinuousLinearMap.ext fun x => by
      rw [gradForm_apply, inner_zero_left, add_zero]
      rfl

theorem hasGrad_inner_snd (u : E3) (z : E3 × E3) : HasGrad (fun w => ⟪u, w.2⟫_ℝ) 0 u z :=
  ((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ E3 E3)).hasFDerivAt.congr_fderiv <|
    ContinuousLinearMap.ext fun x => by
      rw [gradForm_apply, inner_zero_left, zero_add]
      rfl

theorem hasGrad_inner (z : E3 × E3) : HasGrad (fun w => ⟪w.1, w.2⟫_ℝ) z.2 z.1 z := by
  have h : HasFDerivAt (fun w : E3 × E3 => ⟪w.1, w.2⟫_ℝ) _ z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  rw [gradForm_apply, real_inner_comm x.1 z.2, add_comm]
  rfl

theorem hasGrad_norm_sq_fst (z : E3 × E3) :
    HasGrad (fun w => ‖w.1‖ ^ 2) ((2 : ℝ) • z.1) 0 z := by
  have h : HasFDerivAt (fun w : E3 × E3 => ‖w.1‖ ^ 2) _ z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).norm_sq
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  rw [gradForm_apply, inner_zero_left, add_zero, real_inner_smul_left, two_mul, two_smul]
  rfl

theorem hasGrad_norm_sq_snd (z : E3 × E3) :
    HasGrad (fun w => ‖w.2‖ ^ 2) 0 ((2 : ℝ) • z.2) z := by
  have h : HasFDerivAt (fun w : E3 × E3 => ‖w.2‖ ^ 2) _ z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  rw [gradForm_apply, inner_zero_left, zero_add, real_inner_smul_left, two_mul, two_smul]
  rfl

theorem hasDerivAt_inv_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => (√x)⁻¹) (-(√s ^ 3)⁻¹ / 2) s := by
  have h0 : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h1 : HasDerivAt (fun x : ℝ => (√x)⁻¹) (-(1 / (2 * √s)) / √s ^ 2) s :=
    (Real.hasDerivAt_sqrt hs.ne').inv h0
  refine h1.congr_deriv ?_
  field_simp

theorem hasGrad_inv_norm (hz : z.1 ≠ 0) :
    HasGrad (fun w => ‖w.1‖⁻¹) (-(‖z.1‖ ^ 3)⁻¹ • z.1) 0 z := by
  have h0 : 0 < ‖z.1‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have h1 := hasDerivAt_inv_sqrt h0
  rw [Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 : HasGrad (fun w : E3 × E3 => (√(‖w.1‖ ^ 2))⁻¹) _ _ z :=
    HasGrad.comp (φ := fun x : ℝ => (√x)⁻¹) h1 (hasGrad_norm_sq_fst z)
  have h3 : (fun w : E3 × E3 => (√(‖w.1‖ ^ 2))⁻¹) = fun w => ‖w.1‖⁻¹ :=
    funext fun w => by rw [Real.sqrt_sq (norm_nonneg _)]
  rw [h3] at h2
  refine h2.congr ?_ (smul_zero _)
  rw [smul_smul]
  congr 1
  ring

/-- With the partial gradients `(a, b)` of `f` and `(c, d)` of `g` the bracket is
`{f, g} = a · d - b · c`. -/
theorem bracket_grad {P : Set (E3 × E3)} (hP : IsOpen P) (hz : z ∈ P) (hf : HasGrad f a b z)
    (hg : HasGrad g c d z) : (euclidSpace P hP).bracket f g z = ⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ := by
  have h1 : (euclidSpace P hP).field g z = (d, -c) := by
    refine ((euclidSpace P hP).eq_field hz fun x => ?_).symm
    change euclidForm 3 (d, -c) x = _
    rw [HasFDerivAt.fderiv hg, gradForm_apply, euclidForm_apply, inner_neg_left]
    ring
  rw [(euclidSpace P hP).bracket_eq hz, h1, HasFDerivAt.fderiv hf, gradForm_apply, inner_neg_right]
  ring

end Grad

/-! ### The angular momentum -/

/-- The angular momentum `M = q × p`. -/
def angMom (z : E3 × E3) : E3 := cross z.1 z.2

theorem triple_cycle (x y w : E3) : ⟪cross x y, w⟫_ℝ = ⟪cross y w, x⟫_ℝ := by
  simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

theorem triple_self (x y : E3) : ⟪cross x y, x⟫_ℝ = 0 ∧ ⟪cross x y, y⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross_left, real_inner_comm, inner_cross_right]
  exact ⟨rfl, rfl⟩

/-- The rule `(u × v) · (q × p) = (u · q)(v · p) - (u · p)(v · q)`. -/
theorem inner_cross_cross (u v q p : E3) :
    ⟪cross u v, cross q p⟫_ℝ = ⟪u, q⟫_ℝ * ⟪v, p⟫_ℝ - ⟪u, p⟫_ℝ * ⟪v, q⟫_ℝ := by
  simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
  ring

theorem hasGrad_angMom (u : E3) (z : E3 × E3) :
    HasGrad (fun w => ⟪u, angMom w⟫_ℝ) (cross z.2 u) (cross u z.1) z := by
  have h1 : HasGrad (fun w => u 0 * (⟪e3 1, w.1⟫_ℝ * ⟪e3 2, w.2⟫_ℝ -
      ⟪e3 2, w.1⟫_ℝ * ⟪e3 1, w.2⟫_ℝ) + u 1 * (⟪e3 2, w.1⟫_ℝ * ⟪e3 0, w.2⟫_ℝ -
      ⟪e3 0, w.1⟫_ℝ * ⟪e3 2, w.2⟫_ℝ) + u 2 * (⟪e3 0, w.1⟫_ℝ * ⟪e3 1, w.2⟫_ℝ -
      ⟪e3 1, w.1⟫_ℝ * ⟪e3 0, w.2⟫_ℝ)) _ _ z :=
    ((((hasGrad_inner_fst (e3 1) z).mul (hasGrad_inner_snd (e3 2) z)).sub
        ((hasGrad_inner_fst (e3 2) z).mul (hasGrad_inner_snd (e3 1) z))).const_mul (u 0)).add
      ((((hasGrad_inner_fst (e3 2) z).mul (hasGrad_inner_snd (e3 0) z)).sub
        ((hasGrad_inner_fst (e3 0) z).mul (hasGrad_inner_snd (e3 2) z))).const_mul (u 1)) |>.add
      ((((hasGrad_inner_fst (e3 0) z).mul (hasGrad_inner_snd (e3 1) z)).sub
        ((hasGrad_inner_fst (e3 1) z).mul (hasGrad_inner_snd (e3 0) z))).const_mul (u 2))
  have he : ∀ (i : Fin 3) (x : E3), ⟪e3 i, x⟫_ℝ = x i := fun i x => by
    rw [e3, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp only [he] at h1
  have h2 : (fun w : E3 × E3 => ⟪u, angMom w⟫_ℝ) = fun w =>
      u 0 * (w.1 1 * w.2 2 - w.1 2 * w.2 1) + u 1 * (w.1 2 * w.2 0 - w.1 0 * w.2 2) +
        u 2 * (w.1 0 * w.2 1 - w.1 1 * w.2 0) :=
    funext fun w => inner3 _ _
  rw [h2]
  refine h1.congr ?_ ?_ <;> refine ext3 ?_ ?_ ?_ <;>
    simp [cross_zero_apply, cross_one_apply, cross_two_apply] <;> ring

section Angular

variable {P : Set (E3 × E3)} (hP : IsOpen P) {z : E3 × E3}

/-- **Proposition (brackets with the angular momentum).** `{Mᵢ, qʲ} = ∑ εᵢⱼₖ qᵏ`,
`{Mᵢ, pⱼ} = ∑ εᵢⱼₖ pₖ` and `{Mᵢ, Mⱼ} = ∑ εᵢⱼₖ Mₖ`. If `f` is a function of `|q|²`, `|p|²` and
`q · p`, then `{Mᵢ, f} = 0`. In particular `{Mᵢ, |M|²} = 0`.

In Lean: the components are taken in the directions of any two vectors `u` and `v`. For `u = eᵢ` and
`v = eⱼ` these are the equations of the book, as `eᵢ × eⱼ = ∑ εᵢⱼₖ eₖ`. The phase space is any open
set of `ℝ³ × ℝ³`. -/
@[book "prop:cano-angular-brackets"]
theorem angular_brackets (hz : z ∈ P) (u v : E3) :
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (fun w => ⟪v, w.1⟫_ℝ) z =
      ⟪cross u v, z.1⟫_ℝ ∧
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (fun w => ⟪v, w.2⟫_ℝ) z =
      ⟪cross u v, z.2⟫_ℝ ∧
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (fun w => ⟪v, angMom w⟫_ℝ) z =
      ⟪cross u v, angMom z⟫_ℝ ∧
    (∀ F : ℝ × ℝ × ℝ → ℝ, DifferentiableAt ℝ F (‖z.1‖ ^ 2, ‖z.2‖ ^ 2, ⟪z.1, z.2⟫_ℝ) →
      (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ)
        (fun w => F (‖w.1‖ ^ 2, ‖w.2‖ ^ 2, ⟪w.1, w.2⟫_ℝ)) z = 0) ∧
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (fun w => ‖angMom w‖ ^ 2) z = 0 := by
  have hM := hasGrad_angMom u z
  have key : ∀ F : ℝ × ℝ × ℝ → ℝ, DifferentiableAt ℝ F (‖z.1‖ ^ 2, ‖z.2‖ ^ 2, ⟪z.1, z.2⟫_ℝ) →
      (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ)
        (fun w => F (‖w.1‖ ^ 2, ‖w.2‖ ^ 2, ⟪w.1, w.2⟫_ℝ)) z = 0 := by
    intro F hF
    obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ F (‖z.1‖ ^ 2, ‖z.2‖ ^ 2, ⟪z.1, z.2⟫_ℝ) := ⟨_, rfl⟩
    have h0 : HasFDerivAt F L (‖z.1‖ ^ 2, ‖z.2‖ ^ 2, ⟪z.1, z.2⟫_ℝ) := by
      rw [hL]
      exact hF.hasFDerivAt
    have h1 : HasFDerivAt (fun w : E3 × E3 => F (‖w.1‖ ^ 2, ‖w.2‖ ^ 2, ⟪w.1, w.2⟫_ℝ)) _ z :=
      HasFDerivAt.comp (g := F) (f := fun w : E3 × E3 => (‖w.1‖ ^ 2, ‖w.2‖ ^ 2, ⟪w.1, w.2⟫_ℝ)) z h0
        (HasFDerivAt.prodMk (hasGrad_norm_sq_fst z)
          (HasFDerivAt.prodMk (hasGrad_norm_sq_snd z) (hasGrad_inner z)))
    have h2 : HasGrad (fun w : E3 × E3 => F (‖w.1‖ ^ 2, ‖w.2‖ ^ 2, ⟪w.1, w.2⟫_ℝ))
        ((2 * L (1, 0, 0)) • z.1 + L (0, 0, 1) • z.2)
        ((2 * L (0, 1, 0)) • z.2 + L (0, 0, 1) • z.1) z := by
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
      have h3 : ∀ r s t : ℝ, L (r, s, t) = r * L (1, 0, 0) + s * L (0, 1, 0) + t * L (0, 0, 1) := by
        intro r s t
        have h4 : (r, s, t) = r • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
            t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
        rw [h4, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
      change L (gradForm ((2 : ℝ) • z.1) 0 x, gradForm 0 ((2 : ℝ) • z.2) x, gradForm z.2 z.1 x) = _
      rw [h3]
      simp only [gradForm_apply, inner_add_left, real_inner_smul_left, inner_zero_left]
      ring
    rw [bracket_grad hP hz hM h2]
    simp only [inner_add_right, real_inner_smul_right, (triple_self z.2 u).1, (triple_self u z.1).2]
    rw [triple_cycle z.2 u z.1]
    ring
  refine ⟨?_, ?_, ?_, key, ?_⟩
  · rw [bracket_grad hP hz hM (hasGrad_inner_fst v z), inner_zero_right, zero_sub]
    simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
    ring
  · rw [bracket_grad hP hz hM (hasGrad_inner_snd v z), inner_zero_right, triple_cycle z.2 u v,
      sub_zero]
  · rw [bracket_grad hP hz hM (hasGrad_angMom v z), angMom]
    simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
    ring
  · have h1 := key (fun x => x.1 * x.2.1 - x.2.2 ^ 2) (by fun_prop)
    have h2 : (fun w => ‖angMom w‖ ^ 2) = fun w : E3 × E3 =>
        ‖w.1‖ ^ 2 * ‖w.2‖ ^ 2 - ⟪w.1, w.2⟫_ℝ ^ 2 := funext fun w => norm_sq_cross _ _
    rw [h2]
    exact h1

end Angular

/-! ### The Kepler problem -/

/-- The energy `H = |p|²/(2m) - k/|q|`. -/
noncomputable def kepH (m k : ℝ) (z : E3 × E3) : ℝ := (2 * m)⁻¹ * ‖z.2‖ ^ 2 - k * ‖z.1‖⁻¹

/-- The Runge-Lenz vector `A = p × M/m - k q/|q|` as a function of `(q, p)`. It is the vector of
Chapter 1 with `x' = p/m`. -/
noncomputable def lenz (m k : ℝ) (z : E3 × E3) : E3 := rungeLenz m k z.1 (m⁻¹ • z.2)

/-- The factor `√(m/(-2H))`. -/
noncomputable def lenzFactor (m h : ℝ) : ℝ := √(m / (-2 * h))

/-- The scaled vector `D = √(m/(-2H)) A`. -/
noncomputable def scaledLenz (m k : ℝ) (z : E3 × E3) : E3 := lenzFactor m (kepH m k z) • lenz m k z

/-- The open set `N₋` of the states with `q ≠ 0` and `H < 0`. -/
def boundStates (m k : ℝ) : Set (E3 × E3) := {z | z.1 ≠ 0 ∧ kepH m k z < 0}

section Kepler

variable {m k : ℝ} {z : E3 × E3}

theorem inner_lenz (hm : m ≠ 0) (u : E3) (z : E3 × E3) : ⟪u, lenz m k z⟫_ℝ =
    m⁻¹ * (‖z.2‖ ^ 2 * ⟪u, z.1⟫_ℝ - ⟪z.1, z.2⟫_ℝ * ⟪u, z.2⟫_ℝ) - k * (‖z.1‖⁻¹ * ⟪u, z.1⟫_ℝ) := by
  have h1 : ⟪u, cross z.2 (cross z.1 z.2)⟫_ℝ =
      ‖z.2‖ ^ 2 * ⟪u, z.1⟫_ℝ - ⟪z.1, z.2⟫_ℝ * ⟪u, z.2⟫_ℝ := by
    simp only [norm_sq3, inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
    ring
  rw [lenz, rungeLenz, angularMomentum, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, cross_smul, cross_smul, cross_smul, smul_cross, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, h1]
  field_simp

theorem hasGrad_lenz (hm : m ≠ 0) (hz : z.1 ≠ 0) (u : E3) : HasGrad (fun w => ⟪u, lenz m k w⟫_ℝ)
    (m⁻¹ • (‖z.2‖ ^ 2 • u - ⟪u, z.2⟫_ℝ • z.2) -
      k • (‖z.1‖⁻¹ • u - (⟪u, z.1⟫_ℝ * (‖z.1‖ ^ 3)⁻¹) • z.1))
    (m⁻¹ • ((2 * ⟪u, z.1⟫_ℝ) • z.2 - ⟪u, z.2⟫_ℝ • z.1 - ⟪z.1, z.2⟫_ℝ • u)) z := by
  have h1 := ((((hasGrad_norm_sq_snd z).mul (hasGrad_inner_fst u z)).sub
    ((hasGrad_inner z).mul (hasGrad_inner_snd u z))).const_mul m⁻¹).sub
      (((hasGrad_inv_norm hz).mul (hasGrad_inner_fst u z)).const_mul k)
  have h2 : (fun w => ⟪u, lenz m k w⟫_ℝ) = fun w : E3 × E3 =>
      m⁻¹ * (‖w.2‖ ^ 2 * ⟪u, w.1⟫_ℝ - ⟪w.1, w.2⟫_ℝ * ⟪u, w.2⟫_ℝ) -
        k * (‖w.1‖⁻¹ * ⟪u, w.1⟫_ℝ) := funext fun w => inner_lenz hm u w
  rw [h2]
  refine h1.congr ?_ ?_ <;> module

theorem hasGrad_kepH (m : ℝ) (hz : z.1 ≠ 0) : HasGrad (kepH m k) ((k * (‖z.1‖ ^ 3)⁻¹) • z.1)
    (m⁻¹ • z.2) z := by
  have h1 := ((hasGrad_norm_sq_snd z).const_mul (2 * m)⁻¹).sub ((hasGrad_inv_norm hz).const_mul k)
  refine HasGrad.congr (f := kepH m k) h1 ?_ ?_ <;> module

variable {P : Set (E3 × E3)} (hP : IsOpen P)

/-- The brackets of `M` and `A` with `H`. -/
theorem bracket_kepH (hm : m ≠ 0) (hz : z ∈ P) (h0 : z.1 ≠ 0) (u : E3) :
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (kepH m k) z = 0 ∧
      (euclidSpace P hP).bracket (fun w => ⟪u, lenz m k w⟫_ℝ) (kepH m k) z = 0 := by
  constructor
  · rw [bracket_grad hP hz (hasGrad_angMom u z) (hasGrad_kepH m h0), real_inner_smul_right,
      real_inner_smul_right, (triple_self z.2 u).1, (triple_self u z.1).2]
    ring
  · have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [bracket_grad hP hz (hasGrad_lenz hm h0 u) (hasGrad_kepH m h0)]
    simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (real_inner_comm z.1 z.2 : ⟪z.2, z.1⟫_ℝ = ⟪z.1, z.2⟫_ℝ)]
    field_simp
    ring

/-- **Proposition (the integrals of the Kepler problem), first part.** On the states with `q ≠ 0`,
`{Mᵢ, Aⱼ} = ∑ εᵢⱼₖ Aₖ` and `{Aᵢ, Aⱼ} = -(2H/m) ∑ εᵢⱼₖ Mₖ`.

In Lean: the components are taken in the directions of any two vectors `u` and `v`, and
`eᵢ × eⱼ = ∑ εᵢⱼₖ eₖ`. -/
@[book "prop:cano-kepler-algebra"]
theorem lenz_brackets (hm : m ≠ 0) (hz : z ∈ P) (h0 : z.1 ≠ 0) (u v : E3) :
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (fun w => ⟪v, lenz m k w⟫_ℝ) z =
      ⟪cross u v, lenz m k z⟫_ℝ ∧
    (euclidSpace P hP).bracket (fun w => ⟪u, lenz m k w⟫_ℝ) (fun w => ⟪v, lenz m k w⟫_ℝ) z =
      -(2 * kepH m k z / m) * ⟪cross u v, angMom z⟫_ℝ := by
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  constructor
  · rw [bracket_grad hP hz (hasGrad_angMom u z) (hasGrad_lenz hm h0 v), inner_lenz hm]
    simp only [inner_sub_right, real_inner_smul_right, (triple_self z.2 u).1,
      (triple_self u z.1).2]
    have h1 : ⟪cross u z.1, v⟫_ℝ = -⟪cross u v, z.1⟫_ℝ := by
      simp only [inner3, cross_zero_apply, cross_one_apply, cross_two_apply]
      ring
    rw [triple_cycle z.2 u v, triple_cycle z.2 u z.1, h1]
    ring
  · rw [bracket_grad hP hz (hasGrad_lenz hm h0 u) (hasGrad_lenz hm h0 v), angMom,
      inner_cross_cross, kepH]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (real_inner_comm z.1 z.2 : ⟪z.2, z.1⟫_ℝ = ⟪z.1, z.2⟫_ℝ),
      (real_inner_comm v z.1 : ⟪z.1, v⟫_ℝ = ⟪v, z.1⟫_ℝ),
      (real_inner_comm v z.2 : ⟪z.2, v⟫_ℝ = ⟪v, z.2⟫_ℝ)]
    field_simp
    ring

/-! ### The algebra of the bound states -/

theorem isOpen_boundStates (m k : ℝ) : IsOpen (boundStates m k) := by
  have h1 : IsOpen {z : E3 × E3 | z.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have h2 : ContinuousOn (kepH m k) {z : E3 × E3 | z.1 ≠ 0} := fun w hw =>
    (HasFDerivAt.continuousAt (hasGrad_kepH m hw)).continuousWithinAt
  exact h2.isOpen_inter_preimage h1 isOpen_Iio

theorem bracket_scaled (hm : 0 < m) (hz : z ∈ P) (hN : z ∈ boundStates m k) {g : E3 × E3 → ℝ}
    (hg : (euclidSpace P hP).bracket (kepH m k) g z = 0) (v : E3) :
    (euclidSpace P hP).bracket (fun w => ⟪v, scaledLenz m k w⟫_ℝ) g z =
      lenzFactor m (kepH m k z) *
        (euclidSpace P hP).bracket (fun w => ⟪v, lenz m k w⟫_ℝ) g z := by
  have hH := HasFDerivAt.differentiableAt (hasGrad_kepH (k := k) m hN.1)
  have hA := HasFDerivAt.differentiableAt (hasGrad_lenz (k := k) hm.ne' hN.1 v)
  have hh : -2 * kepH m k z ≠ 0 := (by linarith [hN.2] : (0 : ℝ) < -2 * kepH m k z).ne'
  have hφ : DifferentiableAt ℝ (lenzFactor m) (kepH m k z) :=
    DifferentiableAt.sqrt (f := fun h => m / (-2 * h))
      ((differentiableAt_const m).div (differentiableAt_fun_id.const_mul (-2)) hh)
      (div_ne_zero hm.ne' hh)
  have h0 := hφ.hasDerivAt.comp_hasFDerivAt z hH.hasFDerivAt
  have h1 : HasFDerivAt (fun w => lenzFactor m (kepH m k w))
      (deriv (lenzFactor m) (kepH m k z) • fderiv ℝ (kepH m k) z) z := h0
  have h2 : (euclidSpace P hP).bracket (fun w => lenzFactor m (kepH m k w)) g z = 0 := by
    rw [(euclidSpace P hP).bracket_eq hz, h1.fderiv, smul_apply,
      ← (euclidSpace P hP).bracket_eq hz, hg, smul_zero]
  have h3 : (fun w => ⟪v, scaledLenz m k w⟫_ℝ) = fun w =>
      lenzFactor m (kepH m k w) * ⟪v, lenz m k w⟫_ℝ :=
    funext fun w => real_inner_smul_right _ _ _
  rw [h3, (bracket_mul (euclidSpace P hP) hz h1.differentiableAt hA g 0).1, h2, zero_mul, add_zero]

/-- **Proposition (the integrals of the Kepler problem), second part.** On the states with `q ≠ 0`
and `H < 0`: `{Mᵢ, Mⱼ} = ∑ εᵢⱼₖ Mₖ`, `{Mᵢ, Dⱼ} = ∑ εᵢⱼₖ Dₖ` and `{Dᵢ, Dⱼ} = ∑ εᵢⱼₖ Mₖ`. -/
@[book "prop:cano-kepler-algebra"]
theorem scaled_brackets (hm : 0 < m) (hz : z ∈ P) (hN : z ∈ boundStates m k) (u v : E3) :
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (fun w => ⟪v, angMom w⟫_ℝ) z =
      ⟪cross u v, angMom z⟫_ℝ ∧
    (euclidSpace P hP).bracket (fun w => ⟪u, angMom w⟫_ℝ) (fun w => ⟪v, scaledLenz m k w⟫_ℝ) z =
      ⟪cross u v, scaledLenz m k z⟫_ℝ ∧
    (euclidSpace P hP).bracket (fun w => ⟪u, scaledLenz m k w⟫_ℝ)
      (fun w => ⟪v, scaledLenz m k w⟫_ℝ) z = ⟪cross u v, angMom z⟫_ℝ := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = euclidSpace P hP := ⟨_, rfl⟩
  have hMH : ∀ w, σ.bracket (kepH m k) (fun x => ⟪w, angMom x⟫_ℝ) z = 0 := fun w => by
    rw [σ.bracket_skew hz (fun x => ⟪w, angMom x⟫_ℝ), hσ, (bracket_kepH hP hm.ne' hz hN.1 w).1,
      neg_zero]
  have hAH : ∀ w, σ.bracket (kepH m k) (fun x => ⟪w, lenz m k x⟫_ℝ) z = 0 := fun w => by
    rw [σ.bracket_skew hz (fun x => ⟪w, lenz m k x⟫_ℝ), hσ, (bracket_kepH hP hm.ne' hz hN.1 w).2,
      neg_zero]
  have hs : ∀ w {g : E3 × E3 → ℝ}, σ.bracket (kepH m k) g z = 0 →
      σ.bracket (fun x => ⟪w, scaledLenz m k x⟫_ℝ) g z =
        lenzFactor m (kepH m k z) * σ.bracket (fun x => ⟪w, lenz m k x⟫_ℝ) g z := fun w g hg => by
    rw [hσ] at hg ⊢
    exact bracket_scaled hP hm hz hN hg w
  have hHH : σ.bracket (kepH m k) (kepH m k) z = 0 := by
    have h1 := σ.bracket_skew hz (kepH m k) (kepH m k)
    linarith
  have hDH : σ.bracket (kepH m k) (fun x => ⟪v, scaledLenz m k x⟫_ℝ) z = 0 := by
    rw [σ.bracket_skew hz (fun x => ⟪v, scaledLenz m k x⟫_ℝ), hs v hHH, hσ,
      (bracket_kepH hP hm.ne' hz hN.1 v).2, mul_zero, neg_zero]
  refine ⟨(angular_brackets hP hz u v).2.2.1, ?_, ?_⟩
  · rw [← hσ, σ.bracket_skew hz (fun x => ⟪v, scaledLenz m k x⟫_ℝ), hs v (hMH u),
      σ.bracket_skew hz (fun x => ⟪u, angMom x⟫_ℝ), hσ, (lenz_brackets hP hm.ne' hz hN.1 u v).1,
      scaledLenz, real_inner_smul_right]
    ring
  · rw [← hσ, hs u hDH, σ.bracket_skew hz (fun x => ⟪v, scaledLenz m k x⟫_ℝ), hs v (hAH u),
      σ.bracket_skew hz (fun x => ⟪u, lenz m k x⟫_ℝ), hσ,
      (lenz_brackets hP hm.ne' hz hN.1 u v).2]
    have hH := hN.2
    have h1 : 0 ≤ m / (-2 * kepH m k z) := (div_pos hm (by linarith)).le
    have h2 : lenzFactor m (kepH m k z) * lenzFactor m (kepH m k z) = m / (-2 * kepH m k z) :=
      Real.mul_self_sqrt h1
    have h3 : lenzFactor m (kepH m k z) * lenzFactor m (kepH m k z) *
        (-(2 * kepH m k z / m)) = 1 := by
      have h4 : kepH m k z ≠ 0 := hH.ne
      have h5 : m ≠ 0 := hm.ne'
      rw [h2]
      field_simp
    linear_combination ⟪cross u v, angMom z⟫_ℝ * h3

/-- A linear combination of the six functions `Mᵢ` and `Dᵢ`: `a · M + b · D`. -/
noncomputable def keplerComb (m k : ℝ) (x : E3 × E3) (z : E3 × E3) : ℝ :=
  ⟪x.1, angMom z⟫_ℝ + ⟪x.2, scaledLenz m k z⟫_ℝ

theorem contDiffOn_keplerComb (hm : 0 < m) (x : E3 × E3) :
    ContDiffOn ℝ ∞ (keplerComb m k x) (boundStates m k) ∧
      ContDiffOn ℝ ∞ (kepH m k) (boundStates m k) := by
  have hn' : ContDiffOn ℝ ∞ (fun w : E3 × E3 => ‖w.1‖) (boundStates m k) :=
    contDiffOn_fst.norm ℝ fun w hw => hw.1
  have hn : ContDiffOn ℝ ∞ (fun w : E3 × E3 => ‖w.1‖⁻¹) (boundStates m k) :=
    hn'.inv fun w hw => norm_ne_zero_iff.mpr hw.1
  have h1 : ContDiffOn ℝ ∞ (kepH m k) (boundStates m k) :=
    (contDiffOn_const.mul (contDiff_snd.norm_sq ℝ).contDiffOn).sub (contDiffOn_const.mul hn)
  have h2 : ContDiffOn ℝ ∞ (fun w => lenzFactor m (kepH m k w)) (boundStates m k) := by
    refine ContDiffOn.sqrt (contDiffOn_const.div (contDiffOn_const.mul h1) fun w hw => ?_)
      fun w hw => ?_
    · exact (by linarith [hw.2] : (0 : ℝ) < -2 * kepH m k w).ne'
    · exact (div_pos hm (by linarith [hw.2])).ne'
  have h3 : ContDiffOn ℝ ∞ (fun w => ⟪x.2, lenz m k w⟫_ℝ) (boundStates m k) := by
    have hi : ∀ u : E3, ContDiff ℝ ∞ (fun w : E3 × E3 => ⟪u, w.1⟫_ℝ) := fun u =>
      contDiff_const.inner ℝ contDiff_fst
    have hi' : ∀ u : E3, ContDiff ℝ ∞ (fun w : E3 × E3 => ⟪u, w.2⟫_ℝ) := fun u =>
      contDiff_const.inner ℝ contDiff_snd
    refine (((contDiffOn_const (c := m⁻¹)).mul (((contDiff_snd.norm_sq ℝ).mul (hi x.2)).sub
      ((contDiff_fst.inner ℝ contDiff_snd).mul (hi' x.2))).contDiffOn).sub
        ((contDiffOn_const (c := k)).mul (hn.mul (hi x.2).contDiffOn))).congr fun w _ => ?_
    exact inner_lenz hm.ne' x.2 w
  have h4 : ContDiff ℝ ∞ (fun w => ⟪x.1, angMom w⟫_ℝ) := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun w : E3 × E3 => w.1 i) := fun i =>
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E3 E3)).contDiff
    have hp' : ∀ i : Fin 3, ContDiff ℝ ∞ (fun w : E3 × E3 => w.2 i) := fun i =>
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E3 E3)).contDiff
    have h5 : (fun w : E3 × E3 => ⟪x.1, angMom w⟫_ℝ) = fun w =>
        x.1 0 * (w.1 1 * w.2 2 - w.1 2 * w.2 1) + x.1 1 * (w.1 2 * w.2 0 - w.1 0 * w.2 2) +
          x.1 2 * (w.1 0 * w.2 1 - w.1 1 * w.2 0) := funext fun w => inner3 _ _
    rw [h5]
    exact ((contDiff_const.mul (((hp 1).mul (hp' 2)).sub ((hp 2).mul (hp' 1)))).add
      (contDiff_const.mul (((hp 2).mul (hp' 0)).sub ((hp 0).mul (hp' 2))))).add
      (contDiff_const.mul (((hp 0).mul (hp' 1)).sub ((hp 1).mul (hp' 0))))
  refine ⟨?_, h1⟩
  refine (h4.contDiffOn.add (h2.mul h3)).congr fun w _ => ?_
  rw [keplerComb, scaledLenz, real_inner_smul_right]

/-- **Proposition (the integrals of the Kepler problem), third part.** On `N₋` the six functions
`Mᵢ`, `Dᵢ` are integrals, and they are linearly independent.

In Lean: this is stated for all linear combinations `a · M + b · D`. -/
@[book "prop:cano-kepler-algebra"]
theorem kepler_integrals (hm : 0 < m) (hk : 0 < k) :
    (∀ x : E3 × E3, ∀ (I : Set ℝ) (γ : ℝ → E3 × E3), IsOpen I → IsPreconnected I →
      (euclidSpace (boundStates m k) (isOpen_boundStates m k)).IsMotion (fun p => kepH m k p.2)
        I γ → ∀ s ∈ I, ∀ t ∈ I, keplerComb m k x (γ s) = keplerComb m k x (γ t)) ∧
    ∀ x : E3 × E3, (∀ z ∈ boundStates m k, keplerComb m k x z = 0) → x = 0 := by
  constructor
  · intro x
    obtain ⟨h1, h2⟩ := contDiffOn_keplerComb (k := k) hm x
    refine (first_integral_autonomous (euclidSpace (boundStates m k) (isOpen_boundStates m k))
      h2 h1).mpr fun z hz => ?_
    have hHH : (euclidSpace (boundStates m k) (isOpen_boundStates m k)).bracket (kepH m k)
        (kepH m k) z = 0 := by
      have h3 := (euclidSpace (boundStates m k) (isOpen_boundStates m k)).bracket_skew hz
        (kepH m k) (kepH m k)
      linarith
    have hD := bracket_scaled (isOpen_boundStates m k) hm hz hz hHH x.2
    obtain ⟨h4, h5⟩ := bracket_kepH (k := k) (isOpen_boundStates m k) hm.ne' hz hz.1 x.2
    rw [h5, mul_zero] at hD
    have hM := (bracket_kepH (k := k) (isOpen_boundStates m k) hm.ne' hz hz.1 x.1).1
    have hdM := HasFDerivAt.differentiableAt (hasGrad_angMom x.1 z)
    have hdD : DifferentiableAt ℝ (fun w => ⟪x.2, scaledLenz m k w⟫_ℝ) z := by
      have h6 := (contDiffOn_keplerComb (k := k) hm (0, x.2)).1
      have h7 := (h6.differentiableOn (by simp)).differentiableAt
        ((isOpen_boundStates m k).mem_nhds hz)
      have h8 : keplerComb m k (0, x.2) = fun w => ⟪x.2, scaledLenz m k w⟫_ℝ := funext fun w => by
        rw [keplerComb, inner_zero_left, zero_add]
      rwa [h8] at h7
    have h9 := (bracket_bilinear (euclidSpace (boundStates m k) (isOpen_boundStates m k)) hz
      hdM hdD (kepH m k) 1 1).1
    rw [hM, hD, mul_zero, add_zero] at h9
    simp only [one_mul] at h9
    exact h9
  · rintro ⟨a, b⟩ h
    have hn : ∀ i : Fin 3, ‖e3 i‖ = 1 := fun i => by
      rw [e3, PiLp.norm_single, norm_one]
    have hne : ∀ i : Fin 3, e3 i ≠ 0 := fun i hi => by
      have h1 := hn i
      rw [hi, norm_zero] at h1
      exact zero_ne_one h1
    have he : ∀ (x : E3) (i : Fin 3), ⟪x, e3 i⟫_ℝ = x i := fun x i => by
      rw [e3, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    -- the states at rest give `b = 0`
    have hb : ∀ i, b i = 0 := fun i => by
      have hH : kepH m k (e3 i, 0) = -k := by
        rw [kepH, norm_zero, hn]
        ring
      have h1 := h (e3 i, 0) ⟨hne i, by rw [hH]; linarith⟩
      have h2 : angMom (e3 i, 0) = 0 := by
        rw [angMom]
        vec3
      have h3 : 0 < lenzFactor m (-k) := Real.sqrt_pos.mpr (div_pos hm (by linarith))
      rw [keplerComb, h2, inner_zero_right, zero_add, scaledLenz, real_inner_smul_right, hH,
        inner_lenz hm.ne', norm_zero, hn, inner_zero_right] at h1
      change lenzFactor m (-k) * (m⁻¹ * (0 ^ 2 * ⟪b, e3 i⟫_ℝ - 0 * _) - k * (1⁻¹ * ⟪b, e3 i⟫_ℝ)) =
        0 at h1
      rw [he] at h1
      have h4 : lenzFactor m (-k) * k * b i = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h4).resolve_left (mul_pos h3 hk).ne'
    have hb0 : b = 0 := ext3 (hb 0) (hb 1) (hb 2)
    -- slow states with `p` at right angles to `q` give `a = 0`
    obtain ⟨c, hc, hc2⟩ : ∃ c : ℝ, 0 < c ∧ (2 * m)⁻¹ * c ^ 2 < k := by
      refine ⟨√(m * k), Real.sqrt_pos.mpr (mul_pos hm hk), ?_⟩
      rw [Real.sq_sqrt (mul_pos hm hk).le]
      field_simp
      linarith
    have ha : ∀ i j : Fin 3, ⟪a, cross (e3 i) (e3 j)⟫_ℝ = 0 := fun i j => by
      have h1 := h (e3 i, c • e3 j) ⟨hne i, by
        rw [kepH, norm_smul, hn, hn, Real.norm_of_nonneg hc.le]
        linarith⟩
      rw [keplerComb, hb0, inner_zero_left, add_zero, angMom, cross_smul, real_inner_smul_right]
        at h1
      exact (mul_eq_zero.mp h1).resolve_left hc.ne'
    have h0 : a 0 = 0 := by
      simpa [inner3, cross_zero_apply, cross_one_apply, cross_two_apply] using ha 1 2
    have h1 : a 1 = 0 := by
      simpa [inner3, cross_zero_apply, cross_one_apply, cross_two_apply] using ha 2 0
    have h2 : a 2 = 0 := by
      simpa [inner3, cross_zero_apply, cross_one_apply, cross_two_apply] using ha 0 1
    rw [hb0, show a = 0 from ext3 h0 h1 h2]
    rfl

/-! ### The Lie algebra `so(4)` -/

/-- The skew matrix `R(a, b)` with the block `x ↦ a × x`, the last column `b` and the last row
`-b`. -/
def soMat (x : E3 × E3) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -x.1 2, x.1 1, x.2 0;
    x.1 2, 0, -x.1 0, x.2 1;
    -x.1 1, x.1 0, 0, x.2 2;
    -x.2 0, -x.2 1, -x.2 2, 0]

theorem soMat_mem (x : E3 × E3) : soMat x ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [soMat]

/-- The pairs `(a, b)` of vectors are the skew `4 × 4` matrices. -/
def soEquiv : (E3 × E3) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 4) ℝ where
  toFun x := ⟨soMat x, soMat_mem x⟩
  map_add' x y := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [soMat] <;> ring
  map_smul' c x := Subtype.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [soMat]
  invFun A := (!₂[A.1 2 1, A.1 0 2, A.1 1 0], !₂[A.1 0 3, A.1 1 3, A.1 2 3])
  left_inv x := Prod.ext (ext3 rfl rfl rfl) (ext3 rfl rfl rfl)
  right_inv A := Subtype.ext <| by
    have h := (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ A.1).mp A.2
    have h1 : ∀ i j, A.1 j i = -A.1 i j := fun i j =>
      congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j) h
    have h2 : ∀ i, A.1 i i = 0 := fun i => by linarith [h1 i i]
    ext i j
    fin_cases i <;> fin_cases j
    · exact (h2 0).symm
    · exact (h1 1 0).symm
    · rfl
    · rfl
    · rfl
    · exact (h2 1).symm
    · exact (h1 2 1).symm
    · rfl
    · exact (h1 0 2).symm
    · rfl
    · exact (h2 2).symm
    · rfl
    · exact (h1 0 3).symm
    · exact (h1 1 3).symm
    · exact (h1 2 3).symm
    · exact (h2 3).symm

/-- The bracket of matrices in terms of the pairs: `[R(a, b), R(c, d)] = R(a × c + b × d,
a × d + b × c)`. -/
theorem soEquiv_lie (x y : E3 × E3) : ⁅soEquiv x, soEquiv y⁆ =
    soEquiv (cross x.1 y.1 + cross x.2 y.2, cross x.1 y.2 + cross x.2 y.1) := by
  refine Subtype.ext ?_
  change soMat x * soMat y - soMat y * soMat x = soMat _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [soMat, cross_zero_apply, cross_one_apply, cross_two_apply] <;> ring

/-- **Proposition (the integrals of the Kepler problem), last part.** The span of the six functions
`Mᵢ`, `Dᵢ` on `N₋` is a Lie algebra under the bracket, and it is isomorphic to the Lie algebra
`so(4)` of the skew `4 × 4` matrices.

In Lean: the span is the set of the functions `a · M + b · D`, and by `kepler_integrals` the pair
`(a, b)` belongs to only one function. The map `soEquiv` is linear and one-to-one from the pairs
onto `so(4)`, and it carries the bracket of functions to the bracket of matrices. -/
@[book "prop:cano-kepler-algebra"]
theorem kepler_so4 (hm : 0 < m) (x y : E3 × E3) (hz : z ∈ boundStates m k) :
    (euclidSpace (boundStates m k) (isOpen_boundStates m k)).bracket (keplerComb m k x)
      (keplerComb m k y) z = keplerComb m k (soEquiv.symm ⁅soEquiv x, soEquiv y⁆) z := by
  rw [soEquiv_lie, LinearEquiv.symm_apply_apply]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = euclidSpace (boundStates m k) (isOpen_boundStates m k) := ⟨_, rfl⟩
  have hdM : ∀ u : E3, DifferentiableAt ℝ (fun w => ⟪u, angMom w⟫_ℝ) z := fun u =>
    HasFDerivAt.differentiableAt (hasGrad_angMom u z)
  have hdD : ∀ v : E3, DifferentiableAt ℝ (fun w => ⟪v, scaledLenz m k w⟫_ℝ) z := fun v => by
    have h6 := (contDiffOn_keplerComb (k := k) hm (0, v)).1
    have h7 := (h6.differentiableOn (by simp)).differentiableAt
      ((isOpen_boundStates m k).mem_nhds hz)
    have h8 : keplerComb m k (0, v) = fun w => ⟪v, scaledLenz m k w⟫_ℝ := funext fun w => by
      rw [keplerComb, inner_zero_left, zero_add]
    rwa [h8] at h7
  have hl : ∀ (w : E3 × E3) (g : E3 × E3 → ℝ), σ.bracket (keplerComb m k w) g z =
      σ.bracket (fun v => ⟪w.1, angMom v⟫_ℝ) g z +
        σ.bracket (fun v => ⟪w.2, scaledLenz m k v⟫_ℝ) g z := fun w g => by
    have h := (bracket_bilinear σ hz (hdM w.1) (hdD w.2) g 1 1).1
    simp only [one_mul] at h
    exact h
  have hr : ∀ (w : E3 × E3) (g : E3 × E3 → ℝ), σ.bracket g (keplerComb m k w) z =
      σ.bracket g (fun v => ⟪w.1, angMom v⟫_ℝ) z +
        σ.bracket g (fun v => ⟪w.2, scaledLenz m k v⟫_ℝ) z := fun w g => by
    have h := (bracket_bilinear σ hz (hdM w.1) (hdD w.2) g 1 1).2.1
    simp only [one_mul] at h
    exact h
  have key := fun u v => scaled_brackets (k := k) (isOpen_boundStates m k) hm hz hz u v
  rw [← hσ] at key ⊢
  rw [hl, hr, hr, (key _ _).1, (key _ _).2.1, (key _ _).2.2,
    σ.bracket_skew hz (fun v => ⟪y.1, angMom v⟫_ℝ), (key _ _).2.1, keplerComb, inner_add_left,
    inner_add_left, cross_comm x.2 y.1, inner_neg_left]
  ring

end Kepler

end

section

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-! ### Diffeomorphisms of open sets -/

section Diffeo

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem IsDiffeo.image_eq {h : A → B} {g : B → A} {W : Set A} {W' : Set B}
    (D : IsDiffeo h g W W') : h '' W = W' :=
  Subset.antisymm (image_subset_iff.mpr D.mapsTo) fun w hw => ⟨g w, D.mapsTo' hw, D.right_inv hw⟩

/-- The composition of two diffeomorphisms of open sets, on the largest set where it is defined. -/
theorem IsDiffeo.comp {h₁ : A → B} {g₁ : B → A} {W₁ : Set A} {W₁' : Set B}
    {h₂ : B → C} {g₂ : C → B} {W₂ : Set B} {W₂' : Set C}
    (D₂ : IsDiffeo h₂ g₂ W₂ W₂') (D₁ : IsDiffeo h₁ g₁ W₁ W₁') :
    IsDiffeo (fun z => h₂ (h₁ z)) (fun z => g₁ (g₂ z)) (W₁ ∩ h₁ ⁻¹' W₂) (W₂' ∩ g₂ ⁻¹' W₁') where
  isOpen := D₁.smooth.continuousOn.isOpen_inter_preimage D₁.isOpen D₂.isOpen
  isOpen' := D₂.smooth'.continuousOn.isOpen_inter_preimage D₂.isOpen' D₁.isOpen'
  smooth := ContDiffOn.comp (g := h₂) (f := h₁) D₂.smooth (D₁.smooth.mono inter_subset_left)
    fun _ hz => hz.2
  smooth' := ContDiffOn.comp (g := g₁) (f := g₂) D₁.smooth' (D₂.smooth'.mono inter_subset_left)
    fun _ hz => hz.2
  mapsTo := fun z hz => ⟨D₂.mapsTo hz.2, by
    change g₂ (h₂ (h₁ z)) ∈ W₁'
    rw [D₂.left_inv hz.2]
    exact D₁.mapsTo hz.1⟩
  mapsTo' := fun z hz => ⟨D₁.mapsTo' hz.2, by
    change h₁ (g₁ (g₂ z)) ∈ W₂
    rw [D₁.right_inv hz.2]
    exact D₂.mapsTo' hz.1⟩
  left_inv := fun z hz => by
    change g₁ (g₂ (h₂ (h₁ z))) = z
    rw [D₂.left_inv hz.2, D₁.left_inv hz.1]
  right_inv := fun z hz => by
    change h₂ (h₁ (g₁ (g₂ z))) = z
    rw [D₁.right_inv hz.2, D₂.right_inv hz.1]

/-- A smooth map that is one-to-one on an open set, with an invertible derivative at each point, is
a diffeomorphism onto an open set. -/
theorem exists_isDiffeo [CompleteSpace A] {Φ : A → B} {S : Set A} (hS : IsOpen S)
    (hΦ : ContDiffOn ℝ ∞ Φ S) (hinj : InjOn Φ S)
    (hd : ∀ z ∈ S, ∃ e : A ≃L[ℝ] B, HasFDerivAt Φ (e : A →L[ℝ] B) z) :
    ∃ G, IsDiffeo Φ G S (Φ '' S) := by
  have key : ∀ z ∈ S, ContDiffAt ℝ ∞ (Function.invFunOn Φ S) (Φ z) ∧ Φ '' S ∈ 𝓝 (Φ z) := by
    intro z hz
    obtain ⟨e, he⟩ := hd z hz
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h1 := hΦ.contDiffAt (hS.mem_nhds hz)
    have h2 : HasStrictFDerivAt Φ (e : A →L[ℝ] B) z := h1.hasStrictFDerivAt he hn
    refine ⟨?_, ?_⟩
    · refine (h1.to_localInverse he hn).congr_of_eventuallyEq ?_
      have h4 := h2.localInverse_tendsto.eventually (hS.mem_nhds hz)
      filter_upwards [h4, h2.eventually_right_inverse] with w h5 h6
      have h7 : ∃ a ∈ S, Φ a = w := ⟨_, h5, h6⟩
      exact hinj (Function.invFunOn_mem h7) h5 ((Function.invFunOn_eq h7).trans h6.symm)
    · rw [← h2.map_nhds_eq_of_equiv]
      exact image_mem_map (hS.mem_nhds hz)
  refine ⟨Function.invFunOn Φ S, hS, isOpen_iff_mem_nhds.mpr ?_, hΦ, ?_, mapsTo_image _ _, ?_,
    hinj.leftInvOn_invFunOn, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).2
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).1.contDiffWithinAt
  · exact fun w hw => Function.invFunOn_mem hw
  · exact fun w hw => Function.invFunOn_eq hw

/-- In finite dimension a linear map of a space to itself with the kernel `0` is invertible. -/
theorem exists_equiv_of_ker [FiniteDimensional ℝ A] (L : A →L[ℝ] A)
    (h : ∀ a, L a = 0 → a = 0) : ∃ e : A ≃L[ℝ] A, (e : A →L[ℝ] A) = L := by
  have hinj : Function.Injective (L : A →ₗ[ℝ] A) := (injective_iff_map_eq_zero _).mpr h
  exact ⟨(LinearEquiv.ofInjectiveEndo (L : A →ₗ[ℝ] A) hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun a => rfl⟩

end Diffeo

/-! ### Canonical coordinates for an area form -/

section Planar

/-- The form `dx ∧ dy` on the plane. -/
noncomputable def planeForm : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem planeForm_apply (a b : ℝ × ℝ) : planeForm a b = a.1 * b.2 - a.2 * b.1 := rfl

/-- The function `Y(x, y) = ∫ f(x, s) ds` over `s` from `y₀` to `y`. -/
noncomputable def stripArea (f : ℝ × ℝ → ℝ) (y₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ s in y₀..z.2, f (z.1, s)

theorem stripArea_eq (f : ℝ × ℝ → ℝ) (y₀ : ℝ) (z : ℝ × ℝ) :
    stripArea f y₀ z = (z.2 - y₀) * ∫ u in (0 : ℝ)..1, f (z.1, y₀ + (z.2 - y₀) * u) := by
  have h1 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun s => f (z.1, s)) (z.2 - y₀) y₀
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h1
  exact h1.symm

variable {f : ℝ × ℝ → ℝ} {x₀ y₀ a b : ℝ}

theorem segment_mem {y : ℝ} (hy : y ∈ Ioo (y₀ - b) (y₀ + b)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    y₀ + (y - y₀) * u ∈ Ioo (y₀ - b) (y₀ + b) := by
  have h1 : |y - y₀| < b := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h2 : |(y - y₀) * u| ≤ |y - y₀| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hu.2
  have h3 := abs_lt.mp (h2.trans_lt h1)
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

theorem contDiffOn_stripArea
    (hf : ContDiffOn ℝ ∞ f (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b))) :
    ContDiffOn ℝ ∞ (stripArea f y₀) (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b)) := by
  have hR : IsOpen (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b)) := isOpen_Ioo.prod isOpen_Ioo
  have h1 : ContDiffOn ℝ ∞ (Function.uncurry fun (z : ℝ × ℝ) (u : ℝ) =>
      f (z.1, y₀ + (z.2 - y₀) * u))
      ((Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b)) ×ˢ uIcc (0 : ℝ) 1) := by
    have h2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.1.1, y₀ + (p.1.2 - y₀) * p.2)) := by
      fun_prop
    refine ContDiffOn.comp (g := f)
      (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, y₀ + (p.1.2 - y₀) * p.2)) hf h2.contDiffOn ?_
    intro p hp
    have h3 := hp.2
    rw [uIcc_of_le zero_le_one] at h3
    exact ⟨hp.1.1, segment_mem hp.1.2 h3⟩
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ∫ u in (0 : ℝ)..1, f (z.1, y₀ + (z.2 - y₀) * u))
      (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b)) :=
    ContDiffOn.parametric_intervalIntegral (μ := volume) hR h1
  have h3 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => z.2 - y₀) := by fun_prop
  exact (h3.contDiffOn.mul h2).congr fun z _ => stripArea_eq f y₀ z

theorem hasDerivAt_stripArea
    (hf : ContinuousOn f (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b))) {x y : ℝ}
    (hx : x ∈ Ioo (x₀ - a) (x₀ + a)) (hy : y ∈ Ioo (y₀ - b) (y₀ + b)) :
    HasDerivAt (fun s => stripArea f y₀ (x, s)) (f (x, y)) y := by
  have h1 : ContinuousOn (fun s => f (x, s)) (Ioo (y₀ - b) (y₀ + b)) :=
    ContinuousOn.comp (g := f) (f := fun s => (x, s)) hf (by fun_prop) fun s hs => ⟨hx, hs⟩
  have h0 : y₀ ∈ Ioo (y₀ - b) (y₀ + b) := by
    have hb : 0 < b := by linarith [hy.1, hy.2]
    exact ⟨by linarith, by linarith⟩
  have h2 : uIcc y₀ y ⊆ Ioo (y₀ - b) (y₀ + b) := ordConnected_Ioo.uIcc_subset h0 hy
  exact intervalIntegral.integral_hasDerivAt_right (h1.mono h2).intervalIntegrable
    (h1.stronglyMeasurableAtFilter isOpen_Ioo y hy) (h1.continuousAt (isOpen_Ioo.mem_nhds hy))

/-- Let `f` be a smooth function without zeros on an open set `U` of the plane, and let
`σ = f dx ∧ dy`. Let the open rectangle `R` about `(x₀, y₀)` with the half sides `a` and `b` lie in
`U`. Then `X = x` and `Y(x, y) = ∫ f(x, s) ds`, over `s` from `y₀` to `y`, are canonical coordinates
on `R`: the map `(X, Y)` is a diffeomorphism of `R` onto an open set, and `dX ∧ dY = σ`. -/
@[book "prop:cano-darboux-planar"]
theorem darboux_planar {U : Set (ℝ × ℝ)} (hf : ContDiffOn ℝ ∞ f U) (hf0 : ∀ z ∈ U, f z ≠ 0)
    (hR : Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b) ⊆ U) :
    (∃ G, IsDiffeo (fun z => (z.1, stripArea f y₀ z)) G
      (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b))
      ((fun z => (z.1, stripArea f y₀ z)) '' (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b)))) ∧
    ∀ z ∈ Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b), ∀ c d,
      planeForm (fderiv ℝ (fun z => (z.1, stripArea f y₀ z)) z c)
        (fderiv ℝ (fun z => (z.1, stripArea f y₀ z)) z d) = f z * planeForm c d := by
  have hO : IsOpen (Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b)) := isOpen_Ioo.prod isOpen_Ioo
  have hY := contDiffOn_stripArea (hf.mono hR)
  have hfc := (hf.mono hR).continuousOn
  have hd : ∀ z ∈ Ioo (x₀ - a) (x₀ + a) ×ˢ Ioo (y₀ - b) (y₀ + b), ∃ k : ℝ,
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (fun z => (z.1, stripArea f y₀ z)) L z ∧
        ∀ c, L c = (c.1, c.1 * k + c.2 * f z) := by
    intro z hz
    have h1 : HasFDerivAt (stripArea f y₀) (fderiv ℝ (stripArea f y₀) z) z :=
      ((hY.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
    have h2 : fderiv ℝ (stripArea f y₀) z (0, 1) = f z := by
      have h3 : HasDerivAt (fun s => (z.1, s)) ((0 : ℝ), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
      have h4 := HasFDerivAt.comp_hasDerivAt z.2 (l := stripArea f y₀) (f := fun s => (z.1, s))
        h1 h3
      exact h4.unique (hasDerivAt_stripArea hfc hz.1 hz.2)
    refine ⟨fderiv ℝ (stripArea f y₀) z (1, 0),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (stripArea f y₀) z),
      hasFDerivAt_fst.prodMk h1, fun c => ?_⟩
    have h5 : c = c.1 • ((1 : ℝ), (0 : ℝ)) + c.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have h6 : fderiv ℝ (stripArea f y₀) z c =
        c.1 * fderiv ℝ (stripArea f y₀) z (1, 0) + c.2 * f z := by
      conv_lhs => rw [h5]
      rw [map_add, map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul]
    exact Prod.ext rfl h6
  refine ⟨exists_isDiffeo hO (contDiff_fst.contDiffOn.prodMk hY) ?_ ?_, ?_⟩
  · -- two points with the same image: by Rolle's theorem `f` has a zero between them
    have hlt : ∀ x ∈ Ioo (x₀ - a) (x₀ + a), ∀ y ∈ Ioo (y₀ - b) (y₀ + b),
        ∀ y' ∈ Ioo (y₀ - b) (y₀ + b), y < y' →
          stripArea f y₀ (x, y) ≠ stripArea f y₀ (x, y') := by
      intro x hx y hy y' hy' hlt h
      have hs : Icc y y' ⊆ Ioo (y₀ - b) (y₀ + b) := ordConnected_Ioo.out hy hy'
      obtain ⟨s, hs1, hs2⟩ := exists_hasDerivAt_eq_zero (f' := fun s => f (x, s)) hlt
        (fun s hs3 => (hasDerivAt_stripArea hfc hx (hs hs3)).continuousAt.continuousWithinAt) h
        fun s hs3 => hasDerivAt_stripArea hfc hx (hs (Ioo_subset_Icc_self hs3))
      exact hf0 _ (hR ⟨hx, hs (Ioo_subset_Icc_self hs1)⟩) hs2
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ h
    obtain rfl : x = x' := congrArg Prod.fst h
    have h1 : stripArea f y₀ (x, y) = stripArea f y₀ (x, y') := congrArg Prod.snd h
    rcases lt_trichotomy y y' with h2 | h2 | h2
    · exact (hlt x hx y hy y' hy' h2 h1).elim
    · rw [h2]
    · exact (hlt x hx y' hy' y hy h2 h1.symm).elim
  · intro z hz
    obtain ⟨k, L, h1, h2⟩ := hd z hz
    obtain ⟨e, he⟩ := exists_equiv_of_ker L fun c hc => by
      rw [h2] at hc
      have h3 : c.1 = 0 := congrArg Prod.fst hc
      have h4 : c.1 * k + c.2 * f z = 0 := congrArg Prod.snd hc
      rw [h3, zero_mul, zero_add] at h4
      exact Prod.ext h3 ((mul_eq_zero.mp h4).resolve_right (hf0 z (hR hz)))
    exact ⟨e, he ▸ h1⟩
  · intro z hz c d
    obtain ⟨k, L, h1, h2⟩ := hd z hz
    rw [h1.fderiv, h2, h2, planeForm_apply, planeForm_apply]
    ring

end Planar

/-! ### Symplectic integrators -/

section Integrators

variable {n : ℕ}

/-- The kick `(q, p) ↦ (q, p - h ∇U(q))`. -/
noncomputable def kick (U : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (z.1, z.2 - h • gradient U z.1)

/-- The drift `(q, p) ↦ (q + h ∇T(p), p)`. -/
noncomputable def drift (T : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := (z.1 + h • gradient T z.2, z.2)

/-- The step of the **symplectic Euler method** is `(q, p) ↦ (q₊, p₊)` with
`p₊ = p - h ∇U(q)` and `q₊ = q + h ∇T(p₊)`. In Lean `h` may have any sign. -/
@[book "def:cano-symplectic-euler"]
noncomputable def symplecticEuler (T U : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (z.1 + h • gradient T (z.2 - h • gradient U z.1), z.2 - h • gradient U z.1)

/-- The step of the **Störmer-Verlet method** is `(q, p) ↦ (q₊, p₊)` with
`p' = p - (h/2) ∇U(q)`, `q₊ = q + h ∇T(p')` and `p₊ = p' - (h/2) ∇U(q₊)`. In Lean `h` may have any
sign. -/
@[book "def:cano-stormer-verlet"]
noncomputable def verlet (T U : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (z.1 + h • gradient T (z.2 - (h / 2) • gradient U z.1),
    z.2 - (h / 2) • gradient U z.1 -
      (h / 2) • gradient U (z.1 + h • gradient T (z.2 - (h / 2) • gradient U z.1)))

theorem kick_fst (U : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : (kick U h z).1 = z.1 := by
  rw [kick]

theorem symplecticEuler_eq (T U : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) :
    symplecticEuler T U h = fun z => drift T h (kick U h z) := rfl

theorem verlet_eq (T U : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) :
    verlet T U h = fun z => kick U (h / 2) (drift T h (kick U (h / 2) z)) := rfl

/-- The map `Φ` keeps the form `∑ dqⁱ ∧ dpᵢ` at the points of `S`. -/
def KeepsForm (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ z ∈ S, ∃ L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
    HasFDerivAt Φ L z ∧ ∀ a b, euclidForm n (L a) (L b) = euclidForm n a b

theorem KeepsForm.comp {Φ Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {S S' : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (h₂ : KeepsForm Ψ S')
    (h₁ : KeepsForm Φ S) : KeepsForm (fun z => Ψ (Φ z)) (S ∩ Φ ⁻¹' S') := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨L, h3, h4⟩ := h₁ z hz
  obtain ⟨M, h5, h6⟩ := h₂ (Φ z) hz'
  exact ⟨M.comp L, HasFDerivAt.comp (g := Ψ) (f := Φ) z h5 h3, fun a b =>
    (h6 (L a) (L b)).trans (h4 a b)⟩

/-- The derivative of a gradient is a symmetric map. -/
theorem fderiv_gradient_symm {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsOpen Q) (hU : ContDiffOn ℝ ∞ U Q)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Q) (a b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ (gradient U) q a) b = inner ℝ a (fderiv ℝ (gradient U) q b) := by
  have h1 : fderiv ℝ (fderiv ℝ U) q a b = fderiv ℝ (fderiv ℝ U) q b a :=
    (hU.contDiffAt (hQ.mem_nhds hq)).isSymmSndFDerivAt (by simp) a b
  rw [real_inner_comm (fderiv ℝ (gradient U) q b) a, inner_fderiv_gradient hQ hU hq,
    inner_fderiv_gradient hQ hU hq, h1]

variable {T U : EuclideanSpace ℝ (Fin n) → ℝ} {W : Set (EuclideanSpace ℝ (Fin n))}

theorem kick_keeps (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (h : ℝ) :
    KeepsForm (kick U h) (W ×ˢ univ) := by
  rintro z ⟨hz, -⟩
  have h1 : HasFDerivAt (gradient U) (fderiv ℝ (gradient U) z.1) z.1 :=
    (((contDiffOn_gradient hW hU).differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds hz)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      gradient U w.1) _ z := HasFDerivAt.comp (g := gradient U) z h1 hasFDerivAt_fst
  refine ⟨_, hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (h2.const_smul h)), fun a b => ?_⟩
  have h3 := fderiv_gradient_symm hW hU hz a.1 b.1
  rw [euclidForm_apply, euclidForm_apply]
  change inner ℝ a.1 (b.2 - h • fderiv ℝ (gradient U) z.1 b.1) -
    inner ℝ (a.2 - h • fderiv ℝ (gradient U) z.1 a.1) b.1 = inner ℝ a.1 b.2 - inner ℝ a.2 b.1
  rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, h3]
  ring

theorem drift_keeps (hT : ContDiff ℝ ∞ T) (h : ℝ) : KeepsForm (drift T h) univ := by
  intro z _
  have h1 : HasFDerivAt (gradient T) (fderiv ℝ (gradient T) z.2) z.2 :=
    (((contDiffOn_gradient isOpen_univ hT.contDiffOn).differentiableOn (by simp)).differentiableAt
      univ_mem).hasFDerivAt
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      gradient T w.2) _ z := HasFDerivAt.comp (g := gradient T) z h1 hasFDerivAt_snd
  refine ⟨_, (hasFDerivAt_fst.add (h2.const_smul h)).prodMk hasFDerivAt_snd, fun a b => ?_⟩
  have h3 := fderiv_gradient_symm isOpen_univ hT.contDiffOn (mem_univ z.2) a.2 b.2
  rw [euclidForm_apply, euclidForm_apply]
  change inner ℝ (a.1 + h • fderiv ℝ (gradient T) z.2 a.2) b.2 -
    inner ℝ a.2 (b.1 + h • fderiv ℝ (gradient T) z.2 b.2) = inner ℝ a.1 b.2 - inner ℝ a.2 b.1
  rw [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, h3]
  ring

theorem kick_isDiffeo (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (h : ℝ) :
    IsDiffeo (kick U h) (kick U (-h)) (W ×ˢ univ) (W ×ˢ univ) := by
  have h1 : ∀ h : ℝ, ContDiffOn ℝ ∞ (kick U h) (W ×ˢ univ) := fun h =>
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (ContDiffOn.const_smul h
      ((contDiffOn_gradient hW hU).comp contDiffOn_fst mapsTo_fst_prod)))
  have h2 : ∀ h : ℝ, LeftInvOn (kick U (-h)) (kick U h) (W ×ˢ univ) := fun h z _ =>
    Prod.ext rfl (by
      change z.2 - h • gradient U z.1 - -h • gradient U z.1 = z.2
      rw [neg_smul, sub_neg_eq_add, sub_add_cancel])
  refine ⟨hW.prod isOpen_univ, hW.prod isOpen_univ, h1 h, h1 (-h), fun z hz => ⟨hz.1, mem_univ _⟩,
    fun z hz => ⟨hz.1, mem_univ _⟩, h2 h, ?_⟩
  have h3 := h2 (-h)
  rwa [neg_neg] at h3

theorem drift_isDiffeo (hT : ContDiff ℝ ∞ T) (h : ℝ) :
    IsDiffeo (drift T h) (drift T (-h)) univ univ := by
  have h1 : ∀ h : ℝ, ContDiffOn ℝ ∞ (drift T h) univ := fun h =>
    (contDiffOn_fst.add (ContDiffOn.const_smul h
      ((contDiffOn_gradient isOpen_univ hT.contDiffOn).comp contDiffOn_snd
        fun z _ => mem_univ _))).prodMk contDiffOn_snd
  have h2 : ∀ h : ℝ, LeftInvOn (drift T (-h)) (drift T h) univ := fun h z _ =>
    Prod.ext (by
      change z.1 + h • gradient T z.2 + -h • gradient T z.2 = z.1
      rw [neg_smul, add_neg_cancel_right]) rfl
  refine ⟨isOpen_univ, isOpen_univ, h1 h, h1 (-h), mapsTo_univ _ _, mapsTo_univ _ _, h2 h, ?_⟩
  have h3 := h2 (-h)
  rwa [neg_neg] at h3

/-- A diffeomorphism that keeps the form is a canonical map onto its image. -/
theorem KeepsForm.isCanonicalMap {Φ Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {S S' : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (h : KeepsForm Φ S)
    (D : IsDiffeo Φ Ψ S S') :
    IsCanonicalMap (euclidSpace S D.isOpen) (euclidSpace S' D.isOpen') Φ := by
  refine ⟨D.smooth, D.mapsTo, fun z hz a b => ?_⟩
  obtain ⟨L, h1, h2⟩ := h z hz
  rw [h1.fderiv]
  exact h2 a b

/-- Let `U` be smooth on an open set `W` of `ℝⁿ` and `T` smooth on `ℝⁿ`. For each `h` the step of
the symplectic Euler method is a canonical diffeomorphism from `W × ℝⁿ` onto an open subset of
`ℝ²ⁿ`.

In Lean: the set `S'` is the image, and `Ψ` is the inverse map. -/
@[book "prop:cano-euler-canonical"]
theorem euler_canonical (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (hT : ContDiff ℝ ∞ T) (h : ℝ) :
    ∃ Ψ S', ∃ D : IsDiffeo (symplecticEuler T U h) Ψ (W ×ˢ univ) S',
      symplecticEuler T U h '' (W ×ˢ univ) = S' ∧
      IsCanonicalMap (euclidSpace (W ×ˢ univ) D.isOpen) (euclidSpace S' D.isOpen')
        (symplecticEuler T U h) := by
  have e1 : (W ×ˢ univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ∩
      kick U h ⁻¹' univ = W ×ˢ univ := by rw [preimage_univ, inter_univ]
  have h1 := (drift_isDiffeo hT h).comp (kick_isDiffeo hW hU h)
  have h2 := (drift_keeps hT h).comp (kick_keeps hW hU h)
  rw [e1] at h1 h2
  have h3 : IsDiffeo (symplecticEuler T U h) (fun z => kick U (-h) (drift T (-h) z)) (W ×ˢ univ)
      (univ ∩ drift T (-h) ⁻¹' (W ×ˢ univ)) := by
    rw [symplecticEuler_eq]
    exact h1
  have h4 : KeepsForm (symplecticEuler T U h) (W ×ˢ univ) := by
    rw [symplecticEuler_eq]
    exact h2
  exact ⟨_, _, h3, h3.image_eq, KeepsForm.isCanonicalMap h4 h3⟩

/-- The open set of all `(q, p)` in `W × ℝⁿ` with `q₊` in `W`, on which the Störmer-Verlet step is
defined. -/
def verletDomain (T U : EuclideanSpace ℝ (Fin n) → ℝ) (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : ℝ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {z | z.1 ∈ W ∧ (verlet T U h z).1 ∈ W}

theorem verletDomain_eq (T U : EuclideanSpace ℝ (Fin n) → ℝ) (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : ℝ) : ((W ×ˢ univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ∩
      kick U (h / 2) ⁻¹' univ) ∩ (fun z => drift T h (kick U (h / 2) z)) ⁻¹' (W ×ˢ univ) =
      verletDomain T U W h := by
  rw [verletDomain, verlet_eq]
  ext z
  simp only [mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true, mem_ofPred_eq, kick_fst]

theorem verletDomain_neg (T U : EuclideanSpace ℝ (Fin n) → ℝ) (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : ℝ) : (W ×ˢ univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ∩
      kick U (-(h / 2)) ⁻¹' (univ ∩ drift T (-h) ⁻¹' (W ×ˢ univ)) = verletDomain T U W (-h) := by
  rw [verletDomain, verlet_eq, neg_div]
  ext z
  simp only [mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true, true_and, mem_ofPred_eq,
    kick_fst]

theorem verlet_neg_eq (T U : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ) :
    verlet T U (-h) =
      fun z => kick U (-(h / 2)) (drift T (-h) (kick U (-(h / 2)) z)) := by
  rw [verlet_eq, neg_div]

theorem verlet_isDiffeo (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (hT : ContDiff ℝ ∞ T) (h : ℝ) :
    IsDiffeo (verlet T U h) (verlet T U (-h)) (verletDomain T U W h) (verletDomain T U W (-h)) := by
  have h1 := (kick_isDiffeo hW hU (h / 2)).comp
    ((drift_isDiffeo hT h).comp (kick_isDiffeo hW hU (h / 2)))
  rw [verletDomain_eq, verletDomain_neg] at h1
  rw [verlet_neg_eq, verlet_eq T U h]
  exact h1

theorem verlet_keeps (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (hT : ContDiff ℝ ∞ T) (h : ℝ) :
    KeepsForm (verlet T U h) (verletDomain T U W h) := by
  have h2 := (kick_keeps hW hU (h / 2)).comp
    ((drift_keeps hT h).comp (kick_keeps hW hU (h / 2)))
  rw [verletDomain_eq] at h2
  rw [verlet_eq T U h]
  exact h2

/-- With `U` and `T` as in `euler_canonical`, let `S_h` be the step of the Störmer-Verlet method on
the open set of all `(q, p)` in `W × ℝⁿ` with `q₊` in `W`. Then `S_h` is a canonical diffeomorphism
onto its image, and its inverse is `S_{-h}`.

In Lean: the image is the set on which `S_{-h}` is defined. -/
@[book "prop:cano-verlet-canonical"]
theorem verlet_canonical (hW : IsOpen W) (hU : ContDiffOn ℝ ∞ U W) (hT : ContDiff ℝ ∞ T) (h : ℝ) :
    ∃ D : IsDiffeo (verlet T U h) (verlet T U (-h)) (verletDomain T U W h)
        (verletDomain T U W (-h)),
      verlet T U h '' verletDomain T U W h = verletDomain T U W (-h) ∧
      IsCanonicalMap (euclidSpace _ D.isOpen) (euclidSpace _ D.isOpen') (verlet T U h) := by
  have h3 := verlet_isDiffeo hW hU hT h
  exact ⟨h3, h3.image_eq, KeepsForm.isCanonicalMap (verlet_keeps hW hU hT h) h3⟩

end Integrators

end

end Math3.C8
