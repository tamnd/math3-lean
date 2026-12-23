/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Math3.Core

/-!
# G12 Lie Groups, Chapter 2: The exponential map

This file states the chapter on the exponential map. It covers:

* discrete subgroups of `ℝⁿ`: each one is spanned over `ℤ` by linearly independent vectors;
* locally isomorphic groups;
* commuting matrices: `exp X exp Y = exp(X + Y) = exp Y exp X`.

Not stated here: commuting elements of a general Lie group, connected abelian Lie groups, the rules
for the left velocity, the derivative of the exponential map and its regular points, the product as
an integral, Dynkin's series, nilpotent Lie algebras, local isomorphism, coordinates of the first
and second kind, the analytic structure, continuous homomorphisms are smooth, one smooth structure,
no small subgroups, the theorem of Gleason and Yamabe, the recursion for the parts, and the error of
a splitting method. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G12

open scoped Manifold ContDiff

/-! ### Discrete subgroups of a vector space -/

/-- **Discrete subgroups of a vector space.** Let $\Gamma$ be a discrete subgroup of
$\mathbb{R}^n$. Then there are linearly independent vectors $v_1, \dots, v_k$ with
$\Gamma = \mathbb{Z} v_1 + \dots + \mathbb{Z} v_k$.

In Lean: `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, and a discrete subgroup is a subgroup with the
discrete topology. The proof uses Mathlib's lattices: `Γ` is a lattice in its real span, and a
basis of `Γ` over `ℤ` is a basis of the span over `ℝ` (`Module.Basis.ofZLatticeBasis`). -/
@[book "lem:gexp-discrete"]
theorem gexp_discrete {n : ℕ} (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology Γ] :
    ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin n)), LinearIndependent ℝ v ∧
      Γ = (Submodule.span ℤ (Set.range v)).toAddSubgroup := by
  classical
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Γ.toIntSubmodule
  have : DiscreteTopology L := ‹DiscreteTopology Γ›
  let V := Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))
  let f := V.subtype
  let L₀ := L.comap (f.restrictScalars ℤ)
  have hrange : L ≤ LinearMap.range (f.restrictScalars ℤ) := fun x hx =>
    LinearMap.mem_range.mpr ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
  have h_img : f '' L₀ = L := by
    rw [← LinearMap.coe_restrictScalars ℤ f, ← Submodule.map_coe (f.restrictScalars ℤ),
      Submodule.map_comap_eq_self hrange]
  have : DiscreteTopology L₀ := by
    refine DiscreteTopology.preimage_of_continuous_injective
      (L : Set (EuclideanSpace ℝ (Fin n))) ?_
      (Submodule.injective_subtype _)
    exact LinearMap.continuous_of_finiteDimensional f
  have : IsZLattice ℝ L₀ := ⟨by
    rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff,
      Submodule.map_span, Submodule.map_top, Submodule.range_subtype, h_img]⟩
  let b := (Module.Free.chooseBasis ℤ L₀).reindex (Fintype.equivFin _)
  let c := b.ofZLatticeBasis ℝ L₀
  refine ⟨_, fun i => (c i : EuclideanSpace ℝ (Fin n)),
    c.linearIndependent.map' f (Submodule.ker_subtype _), ?_⟩
  have h1 : Set.range (fun i => (c i : EuclideanSpace ℝ (Fin n))) =
      (f.restrictScalars ℤ) '' Set.range c := by
    rw [← Set.range_comp]
    rfl
  have hspan : Submodule.span ℤ (Set.range fun i => (c i : EuclideanSpace ℝ (Fin n))) = L := by
    rw [h1, ← Submodule.map_span, Module.Basis.ofZLatticeBasis_span ℝ L₀ b]
    exact Submodule.map_comap_eq_self hrange
  rw [hspan]
  rfl

/-! ### Locally isomorphic groups -/

/-- **Locally isomorphic groups.** Two Lie groups $G$ and $H$ are locally isomorphic if there is a
diffeomorphism $f \colon U \to V$ between neighborhoods of $e$ in $G$ and in $H$, with
$f(gh) = f(g) f(h)$ for all $g, h \in U$ with $gh \in U$.

In Lean: `U` and `V` are open sets that contain `1`, `f` maps `U` to `V` with the inverse `f'`,
and `f` and `f'` are smooth on `U` and on `V`. The groups are real manifolds modelled on the
normed spaces `E` and `F`. -/
@[book "def:gexp-locally-isomorphic"]
def LocallyIsomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G]
    (H : Type*) [TopologicalSpace H] [ChartedSpace F H] [Group H] : Prop :=
  ∃ (U : Set G) (V : Set H) (f : G → H) (f' : H → G),
    IsOpen U ∧ (1 : G) ∈ U ∧ IsOpen V ∧ (1 : H) ∈ V ∧
    Set.MapsTo f U V ∧ Set.MapsTo f' V U ∧ Set.LeftInvOn f' f U ∧ Set.RightInvOn f' f V ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f U ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f' V ∧
    ∀ g ∈ U, ∀ h ∈ U, g * h ∈ U → f (g * h) = f g * f h

/-! ### Commuting elements -/

/-- **Commuting elements.** Let $X, Y \in \mathfrak{g}$ with $[X, Y] = 0$. Then
$\exp X \exp Y = \exp(X + Y) = \exp Y \exp X$.

In Lean: for real or complex `n × n` matrices, where `[X, Y] = XY - YX` and `exp` is the
exponential of matrices. Mathlib has the first equation as `Matrix.exp_add_of_commute`.

Partial: the lemma for the exponential map of a general Lie group is not stated. -/
@[book "lem:gexp-commuting"]
theorem gexp_commuting {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) 𝕂)
    (h : X * Y - Y * X = 0) :
    NormedSpace.exp X * NormedSpace.exp Y = NormedSpace.exp (X + Y) ∧
      NormedSpace.exp (X + Y) = NormedSpace.exp Y * NormedSpace.exp X := by
  have hc : Commute X Y := sub_eq_zero.mp h
  refine ⟨(Matrix.exp_add_of_commute X Y hc).symm, ?_⟩
  rw [add_comm]
  exact Matrix.exp_add_of_commute Y X hc.symm

end Math3.G12
