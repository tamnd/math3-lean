/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Group
import Math3.A8.Ch05InductionReciprocity
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 6: Mackey theory

This file states the chapter on Mackey theory and Clifford theory. It covers:

* double cosets and conjugate representations;
* the inertia group of a character of a normal subgroup;
* the Borel subgroup of `GL₂`, the Steinberg character, the principal series and cuspidal
  representations.

Not stated here: the size of a double coset, the Mackey formula, intertwining numbers, Mackey's
irreducibility criterion and its form for normal subgroups, Clifford's theorem and the Clifford
correspondence, restriction to a subgroup of index two, the little group method, the affine
group, the two double cosets of `GL₂`, the values of the Steinberg character, the principal series
and the irreducible characters of `GL₂`. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Representation Module

namespace Math3.A8

/-- **Double coset.** Let $H$ and $K$ be subgroups of $G$, and let $g \in G$. The double coset of
$g$ is the set $HgK = \{hgk : h \in H, \ k \in K\}$. The set of all double cosets is written
$H \backslash G / K$.

In Lean: Mathlib's `DoubleCoset.doubleCoset g H K`. The set of all double cosets is Mathlib's
`DoubleCoset.Quotient H K`. -/
@[book "def:mck-double-coset"]
abbrev doubleCosetBook {G : Type*} [Group G] (H K : Subgroup G) (g : G) : Set G :=
  DoubleCoset.doubleCoset g H K

/-- **Conjugate representation.** Let $\sigma: H \to \mathrm{GL}(W)$ be a representation, and let
$s \in G$. The conjugate representation ${}^s\sigma$ is the representation of $sHs^{-1}$ on the
same space $W$ given by ${}^s\sigma(x) = \sigma(s^{-1}xs)$ for $x \in sHs^{-1}$. We write
${}^sW$ for $W$ with this action. For a class function $\psi$ on $H$, the conjugate ${}^s\psi$
is the class function $x \mapsto \psi(s^{-1}xs)$ on $sHs^{-1}$.

In Lean: `σ` composed with the inverse of conjugation by `s`, from the image of `H` under
`MulAut.conj s` back to `H`. `conjugateClassBook` is the conjugate of a function on `H`. -/
@[book "def:mck-conjugate"]
noncomputable def conjugateRepBook {k G W : Type*} [CommSemiring k] [Group G] [AddCommMonoid W]
    [Module k W] {H : Subgroup G} (σ : Representation k H W) (s : G) :
    Representation k (H.map ((MulAut.conj s : G ≃* G) : G →* G)) W :=
  σ.comp ((MulAut.conj s).subgroupMap H).symm.toMonoidHom

/-- The conjugate ${}^s\psi$ of a function `ψ` on `H`, a function on the image of `H` under
conjugation by `s`. -/
noncomputable def conjugateClassBook {G : Type*} [Group G] {H : Subgroup G} (ψ : H → ℂ) (s : G) :
    H.map ((MulAut.conj s : G ≃* G) : G →* G) → ℂ :=
  fun x => ψ (((MulAut.conj s).subgroupMap H).symm x)

/-- **Inertia group.** Let $\theta \in \operatorname{Irr}(N)$. The inertia group of a character
$\theta$ is its stabilizer $I_G(\theta) = \{g \in G : {}^g\theta = \theta\}$.

In Lean: for a normal subgroup `N` and every function `θ : N → ℂ`, the subgroup of the `g` with
`θ (g * n * g⁻¹) = θ n` for all `n ∈ N`. This is the condition ${}^g\theta = \theta$, read at
`g * n * g⁻¹`. -/
@[book "def:mck-inertia"]
def inertiaBook {G : Type*} [Group G] (N : Subgroup G) (hN : N.Normal) (θ : N → ℂ) :
    Subgroup G where
  carrier := {g | ∀ (n : G) (hn : n ∈ N), θ ⟨g * n * g⁻¹, hN.conj_mem n hn g⟩ = θ ⟨n, hn⟩}
  mul_mem' {a b} ha hb := by
    intro n hn
    have h1 := ha (b * n * b⁻¹) (hN.conj_mem n hn b)
    have h2 := hb n hn
    rw [← h2, ← h1]
    exact congrArg θ (Subtype.ext (by group))
  one_mem' := by
    intro n hn
    exact congrArg θ (Subtype.ext (by group))
  inv_mem' {a} ha := by
    intro n hn
    have h1 := ha (a⁻¹ * n * a⁻¹⁻¹) (hN.conj_mem n hn a⁻¹)
    rw [← h1]
    exact congrArg θ (Subtype.ext (by group))

/-- The group `GL₂(F)`. -/
abbrev GL2Book (F : Type*) [Field F] : Type _ :=
  Matrix.GeneralLinearGroup (Fin 2) F

/-- The Borel subgroup `B` of the upper triangular matrices in `GL₂(F)`. -/
def borelBook (F : Type*) [Field F] : Subgroup (GL2Book F) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    have ha' : (a : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := ha
    have hb' : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := hb
    change ((a * b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
    ring
  one_mem' := by
    change ((1 : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp
  inv_mem' {a} ha := by
    have ha' : (a : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := ha
    change ((a⁻¹ : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [ha']

/-- The diagonal entries of an element of the Borel subgroup are not zero. -/
theorem borel_diag_ne_zero {F : Type*} [Field F] (b : borelBook F) :
    ((b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 ∧
      ((b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
  have hb : ((b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := b.2
  have h1 := congrArg Matrix.det (b : GL2Book F).mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at h1
  have h2 := left_ne_zero_of_mul_eq_one h1
  rw [Matrix.det_fin_two, hb, mul_zero, sub_zero] at h2
  exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩

/-- **Steinberg character.** The Steinberg representation of $G$ is the irreducible
representation with the character $\mathrm{St} = \pi - 1$, where $\pi = \operatorname{Ind}_B^G 1$
is the permutation character on the $q + 1$ lines.

In Lean: the character $\pi - 1$, with $\pi$ the permutation character of `GL₂(F)` on the cosets
of the Borel subgroup `borelBook F`. These cosets match the lines of $F^2$. -/
@[book "def:mck-steinberg"]
noncomputable def steinbergBook (F : Type*) [Field F] (g : GL2Book F) : ℂ :=
  permCharacterBook (GL2Book F) (GL2Book F ⧸ borelBook F) g - 1

/-- **Principal series.** The principal series representation $W(\alpha, \beta)$ is
$\operatorname{Ind}_B^G(\alpha \otimes \beta)$, of degree $[G : B] = q + 1$. We write
$W(\alpha, \beta)$ also for its character.

In Lean: the character $W(\alpha, \beta)$, as the class function induced from the character of
`B` that sends an upper triangular matrix to $\alpha(a_{11})\beta(a_{22})$.

Partial: The representation itself is not built here, only its character. -/
@[book "def:mck-principal-series"]
noncomputable def principalSeriesBook (F : Type*) [Field F] [Fintype (GL2Book F)]
    (α β : Fˣ →* ℂˣ) : GL2Book F → ℂ :=
  inducedClassBook (borelBook F) fun b =>
    (α (Units.mk0 _ (borel_diag_ne_zero b).1) : ℂ) *
      (β (Units.mk0 _ (borel_diag_ne_zero b).2) : ℂ)

/-- **Cuspidal representation.** An irreducible representation $V$ of $G$ is a cuspidal
representation when no nonzero vector of $V$ is fixed by $U$.

In Lean: `U` is the group of the upper triangular matrices with `1` on the diagonal. -/
@[book "def:mck-cuspidal"]
def IsCuspidalBook {F V : Type*} [Field F] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL2Book F) V) : Prop :=
  ρ.IsIrreducible ∧
    ∀ v : V, (∀ u : GL2Book F, (u : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (u : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 → (u : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 →
        ρ u v = v) → v = 0

end Math3.A8
