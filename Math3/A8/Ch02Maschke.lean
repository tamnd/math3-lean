/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 2: Maschke's theorem

This file states the chapter on complete reducibility. It covers:

* completely reducible representations and Maschke's theorem;
* the semisimplicity of the group algebra;
* the averaging element and the dimension of the invariants;
* invariant inner products, unitary representations and orthogonal complements;
* the diagonalizability of each `ρ g`, and the Fourier transform on a finite group.

Not stated here: the converse of Maschke's theorem, multiplicities as dimensions of spaces of
intertwining maps, and the decomposition of the regular representation. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open Representation Module Polynomial
open scoped MonoidAlgebra InnerProductSpace

namespace Math3.A8

/-- **Completely reducible representation.** A representation $V$ of $G$ over $k$ is completely
reducible when it is a direct sum $V = V_1 \oplus \dots \oplus V_m$ of irreducible
subrepresentations. The zero representation is the empty sum.

In Lean: there are finitely many subrepresentations `W i`, each irreducible, whose submodules
make `V` an internal direct sum. -/
@[book "def:msk-completely-reducible"]
def IsCompletelyReducibleBook {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Subrepresentation ρ),
    (∀ i, (W i).toRepresentation.IsIrreducible) ∧
      DirectSum.IsInternal fun i => (W i).toSubmodule

/-- **Maschke's theorem.** Let $G$ be a finite group and $k$ a field whose characteristic does not
divide $|G|$. Let $V$ be a representation of $G$ over $k$ and $W$ a subrepresentation of $V$.
Then $W$ has an invariant complement. So every representation of $G$ over $k$ is completely
reducible.

In Lean: Mathlib's instance `IsSemisimpleRepresentation ρ` makes the lattice of the
subrepresentations complemented. The hypothesis `NeZero (Nat.card G : k)` says that the
characteristic does not divide $|G|$.

Partial: The second sentence, that every representation is completely reducible in the sense of
`IsCompletelyReducibleBook`, is not proved here. -/
@[book "thm:msk-maschke"]
theorem msk_maschke {k G V : Type*} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (W : Subrepresentation ρ) :
    ∃ W' : Subrepresentation ρ, IsCompl W W' :=
  exists_isCompl W

/-- **The group algebra is semisimple.** If $\operatorname{char} k$ does not divide $|G|$, then
$k[G]$ is a semisimple ring. So every $k[G]$-module is semisimple and projective.

In Lean: Mathlib's instances from `Mathlib.RepresentationTheory.Maschke`, and
`Module.projective_of_isSemisimpleRing`. -/
@[book "cor:msk-semisimple"]
theorem msk_semisimple (k G : Type*) [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    IsSemisimpleRing k[G] ∧
      ∀ (M : Type u) [AddCommGroup M] [Module k[G] M],
        IsSemisimpleModule k[G] M ∧ Module.Projective k[G] M :=
  ⟨inferInstance, fun _ _ _ => ⟨inferInstance, Module.projective_of_isSemisimpleRing _ _⟩⟩

/-- **Averaging element and averaging operator.** Let $\operatorname{char} k$ not divide $|G|$.
The averaging element of $k[G]$ is $e = \frac{1}{|G|} \sum_{g \in G} g$. On a representation $V$
it acts by the averaging operator $\rho(e) = \frac{1}{|G|}\sum_g \rho(g)$, also called the
Reynolds operator.

In Lean: Mathlib's `GroupAlgebra.average k G`. The operator is `Representation.averageMap ρ`. -/
@[book "def:msk-averaging"]
noncomputable abbrev averagingBook (k G : Type*) [CommSemiring k] [Group G] [Fintype G]
    [Invertible (Fintype.card G : k)] : k[G] :=
  GroupAlgebra.average k G

/-- **Dimension of the invariants.** Let $k$ have characteristic $0$, and let $V$ be a
representation of $G$ over $k$. Then
$\dim V^G = \frac{1}{|G|}\sum_{g \in G} \operatorname{tr}\rho(g)$.

In Lean: Mathlib's `Representation.card_inv_mul_sum_char_eq_finrank`, for `V` of finite
dimension. -/
@[book "prop:msk-invariants-dim"]
theorem msk_invariants_dim {k G V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    (finrank k (invariants ρ) : k) =
      (Fintype.card G : k)⁻¹ * ∑ g : G, LinearMap.trace k V (ρ g) := by
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← card_inv_mul_sum_char_eq_finrank, Nat.card_eq_fintype_card]
  rfl

/-- The averaged form $\langle u, v \rangle_G = \frac{1}{|G|}\sum_g \langle \rho(g)u, \rho(g)v
\rangle$ of an inner product. -/
noncomputable def averagedInnerBook {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) (u v : V) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ⟪ρ g u, ρ g v⟫_ℂ

/-- **Invariant inner product.** Let $V$ be a finite-dimensional representation of a finite group
$G$ over $\mathbb{C}$, and let $\langle \cdot , \cdot \rangle$ be any inner product on $V$. Then
$\langle u, v \rangle_G = \frac{1}{|G|}\sum_{g \in G} \langle \rho(g)u, \rho(g)v \rangle$ is an
inner product on $V$, and $\langle \rho(h)u, \rho(h)v \rangle_G = \langle u, v \rangle_G$ for all
$h \in G$ and $u, v \in V$.

In Lean: `averagedInnerBook ρ` is conjugate symmetric, positive definite, and linear in the
second argument, and each `ρ h` keeps it. -/
@[book "thm:msk-invariant-inner-product"]
theorem msk_invariant_inner_product {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) :
    (∀ u v, starRingEnd ℂ (averagedInnerBook ρ v u) = averagedInnerBook ρ u v) ∧
    (∀ u, u ≠ 0 → 0 < (averagedInnerBook ρ u u).re) ∧
    (∀ u v w, averagedInnerBook ρ u (v + w) = averagedInnerBook ρ u v + averagedInnerBook ρ u w) ∧
    (∀ (c : ℂ) u v, averagedInnerBook ρ u (c • v) = c * averagedInnerBook ρ u v) ∧
    ∀ h u v, averagedInnerBook ρ (ρ h u) (ρ h v) = averagedInnerBook ρ u v := by
  refine ⟨fun u v => ?_, fun u hu => ?_, fun u v w => ?_, fun c u v => ?_, fun h u v => ?_⟩
  · simp [averagedInnerBook, map_sum, inner_conj_symm]
  · have hsum : 0 < ∑ g : G, ‖ρ g u‖ ^ 2 :=
      Finset.sum_pos' (fun g _ => by positivity)
        ⟨1, Finset.mem_univ _, by simpa using pow_pos (norm_pos_iff.mpr hu) 2⟩
    have he : averagedInnerBook ρ u u =
        (((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ρ g u‖ ^ 2 : ℝ) : ℂ) := by
      simp [averagedInnerBook, inner_self_eq_norm_sq_to_K]
    rw [he, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hsum
  · simp [averagedInnerBook, inner_add_right, Finset.sum_add_distrib, mul_add]
  · simp only [averagedInnerBook, map_smul, inner_smul_right, ← Finset.mul_sum]
    ring
  · unfold averagedInnerBook
    congr 1
    simp only [← mul_apply_eq_comp, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

/-- **Unitary representation.** A unitary representation of $G$ is a representation $\rho$ on a
complex inner product space $V$ such that each $\rho(g)$ is a unitary operator, so that
$\langle \rho(g)u, \rho(g)v \rangle = \langle u, v \rangle$. A matrix representation is unitary
when $\rho(g)^*\rho(g) = I$ for every $g$.

In Lean: each `ρ g` keeps the inner product. Each `ρ g` is invertible, so it is unitary. -/
@[book "def:msk-unitary"]
def IsUnitaryRepBook {G V : Type*} [Monoid G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ (g : G) (u v : V), ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ

/-- **Orthogonal complements.** Let $V$ be a unitary representation and $W$ a subrepresentation.
Then the orthogonal complement $W^{\perp}$ is a subrepresentation, and $V = W \oplus W^{\perp}$.

In Lean: for `V` of finite dimension and a submodule `W` that each `ρ g` keeps, each `ρ g` keeps
`Wᗮ`, and Mathlib's `Submodule.isCompl_orthogonal` gives the sum. -/
@[book "cor:msk-unitary-complement"]
theorem msk_unitary_complement {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsUnitaryRepBook ρ) (W : Submodule ℂ V) (hW : ∀ (g : G), ∀ w ∈ W, ρ g w ∈ W) :
    (∀ (g : G), ∀ v ∈ Wᗮ, ρ g v ∈ Wᗮ) ∧ IsCompl W Wᗮ := by
  refine ⟨fun g v hv => ?_, Submodule.isCompl_orthogonal W⟩
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  have h := hv (ρ g⁻¹ w) (hW g⁻¹ w hw)
  rw [← hρ g, self_inv_apply] at h
  exact h

/-- **Diagonalizable with roots of unity.** Let $\rho$ be a representation of $G$ over
$\mathbb{C}$, and let $g \in G$ have order $n$. Then $\rho(g)$ is diagonalizable, and its
eigenvalues are $n$-th roots of unity.

In Lean: for `V` of finite dimension, the eigenspaces of `ρ g` span `V`, and each eigenvalue `μ`
has `μ ^ n = 1`. The map `ρ g` is a root of the squarefree polynomial `X ^ n - 1`. -/
@[book "prop:msk-diagonalizable"]
theorem msk_diagonalizable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) {n : ℕ} (hn : 0 < n)
    (hg : orderOf g = n) :
    (⨆ μ : ℂ, Module.End.eigenspace (ρ g) μ) = ⊤ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (ρ g) μ → μ ^ n = 1 := by
  have hpow : ρ g ^ n = 1 := by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hss : Module.End.IsSemisimple (ρ g) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := (X ^ n - 1 : ℂ[X]))
      ((X_pow_sub_one_separable_iff (F := ℂ)).mpr (Nat.cast_ne_zero.mpr hn.ne')).squarefree
      (by rw [map_sub, map_pow, aeval_X, map_one, hpow, sub_self])
  refine ⟨hss.iSup_eigenspace_eq_top, fun μ hμ => ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 := hv.pow_apply n
  rw [hpow, one_apply_eq_self] at h1
  have h2 : (μ ^ n - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv.2)

/-- **Fourier transform on a finite group.** Let $f \colon G \to \mathbb{C}$. The Fourier
transform on a finite group $G$ sends $f$ to the matrix $\hat{f}(\rho) = \sum_{g \in G}
f(g)\rho(g)$ at each representation $\rho$ of $G$. The Fourier transform of $f$ is the list
$\hat{f}(\rho_1), \dots, \hat{f}(\rho_r)$ over the irreducible representations $\rho_i$ on $W_i$.

In Lean: the linear map `∑ g, f g • ρ g` of `V`, at one representation `ρ`. -/
@[book "def:msk-fourier"]
noncomputable def fourierBook {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (f : G → ℂ) (ρ : Representation ℂ G V) : Module.End ℂ V :=
  ∑ g : G, f g • ρ g

end Math3.A8
