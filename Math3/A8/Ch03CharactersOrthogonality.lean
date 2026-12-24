/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.FinGroupCharZero
import Math3.A8.Ch02Maschke
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 3: Characters and orthogonality

This file states the chapter on characters. It covers:

* the character of a representation and its basic properties;
* the characters of sums, duals, tensor products and spaces of linear maps;
* class functions and their inner product;
* the orthogonality relations, the dimension of the intertwining maps and the irreducibility
  test;
* the inner product with the regular character;
* the central character and virtual characters.

Not stated here: symmetric and exterior squares, multiplicities, the fact that the character
determines the representation, the basis of irreducible characters, the count of irreducible
characters, Fourier inversion, class sums, central idempotents, and the irreducibility of virtual
characters. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Representation Module
open scoped ComplexConjugate

namespace Math3.A8

/-- **Character.** The character of a representation $\rho: G \to \mathrm{GL}(V)$ is the function
$\chi_\rho: G \to \mathbb{C}$ with $\chi_\rho(g) = \operatorname{tr}\rho(g)$. We also write
$\chi_V$. The degree of $\chi_\rho$ is the degree of $\rho$. The character of an irreducible
representation is an irreducible character, and $\operatorname{Irr}(G)$ is the set of the
irreducible characters of $G$.

In Lean: Mathlib's `ρ.character`, the trace of `ρ g`. The set $\operatorname{Irr}(G)$ is
`irrBook G` below. -/
@[book "def:chor-character"]
noncomputable abbrev characterBook {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) : G → k :=
  ρ.character

/-- The set $\operatorname{Irr}(G)$ of the irreducible complex characters of `G`. Each
representation of finite dimension is equivalent to one on `Fin n → ℂ`, so these spaces are
enough. -/
def irrBook (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ρ.IsIrreducible ∧ χ = ρ.character}

/-- The trace of a map on a space that is the sum of the eigenspaces of `f`, when the map acts on
the eigenspace of `μ` as the scalar `c μ`. -/
theorem chor_trace_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hf : (⨆ μ : ℂ, Module.End.eigenspace f μ) = ⊤) :
    ∃ s : Finset ℂ, (∀ μ, μ ∈ s ↔ Module.End.HasEigenvalue f μ) ∧
      ∀ (φ : Module.End ℂ V) (c : ℂ → ℂ),
        (∀ μ, ∀ v ∈ Module.End.eigenspace f μ, φ v = c μ • v) →
          LinearMap.trace ℂ V φ =
            ∑ μ ∈ s, c μ * (finrank ℂ (Module.End.eigenspace f μ) : ℂ) := by
  classical
  have hind := Module.End.eigenspaces_iSupIndep f
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hf
  have hN : {μ | Module.End.eigenspace f μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  refine ⟨hN.toFinset, fun μ => ?_, fun φ c hφ => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact Module.End.hasEigenvalue_iff.symm
  have hmaps : ∀ μ, Set.MapsTo φ (Module.End.eigenspace f μ) (Module.End.eigenspace f μ) :=
    fun μ v hv => by
      rw [SetLike.mem_coe, hφ μ v hv]
      exact Submodule.smul_mem _ _ hv
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hN hmaps]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hres : φ.restrict (hmaps μ) = c μ • LinearMap.id := by
    ext v
    exact hφ μ v v.2
  rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- Over `ℂ`, the character of a finite group satisfies $\chi(g^{-1}) = \overline{\chi(g)}$. -/
theorem chor_char_inv {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    ρ.character g⁻¹ = conj (ρ.character g) := by
  obtain ⟨hsup, hroot⟩ := msk_diagonalizable ρ g (orderOf_pos g) rfl
  obtain ⟨s, hs, htr⟩ := chor_trace_eigen (ρ g) hsup
  have h1 : ρ.character g =
      ∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) :=
    htr (ρ g) id (fun μ v hv => Module.End.mem_eigenspace_iff.mp hv)
  have h2 : ρ.character g⁻¹ =
      ∑ μ ∈ s, μ⁻¹ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) := by
    refine htr (ρ g⁻¹) (fun μ => μ⁻¹) (fun μ v hv => ?_)
    change ρ g⁻¹ v = μ⁻¹ • v
    have hv' : ρ g v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    have h3 : v = μ • ρ g⁻¹ v := by rw [← map_smul, ← hv', inv_self_apply]
    rcases eq_or_ne μ 0 with rfl | hμ
    · have hv0 : v = 0 := by rw [h3, zero_smul]
      rw [hv0, map_zero, smul_zero]
    · calc ρ g⁻¹ v = μ⁻¹ • (μ • ρ g⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
        _ = μ⁻¹ • v := by rw [← h3]
  have hconj : ∀ μ ∈ s, μ⁻¹ = conj μ := fun μ hμ =>
    Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (hroot μ ((hs μ).mp hμ)) (orderOf_pos g).ne')
  rw [h2, h1, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [map_mul, map_natCast, hconj μ hμ]

/-- **Basic properties of characters.** Let $\chi$ be the character of a representation
$\rho: G \to \mathrm{GL}(V)$ of degree $n$, and let $g, h \in G$.
1. $\chi(1) = n$, and $\chi(hgh^{-1}) = \chi(g)$.
2. If $g$ has order $m$, then $\rho(g)$ is diagonalizable, and its eigenvalues
$\lambda_1, \dots, \lambda_n$ satisfy $\lambda_i^m = 1$. So $\chi(g) = \lambda_1 + \dots +
\lambda_n$ is a sum of $m$th roots of unity.
3. $\chi(g^{-1}) = \overline{\chi(g)}$.
4. $|\chi(g)| \le \chi(1)$, with equality exactly when $\rho(g)$ is a scalar $cI$.

In Lean: for a finite group and `V` of finite dimension over `ℂ`. In part 2 the eigenspaces of
`ρ g` span `V`, each eigenvalue `μ` has `μ ^ orderOf g = 1`, and `χ g` is the sum over a finite
set `s` of such `μ`, each counted with the dimension of its eigenspace.

Partial: The equality case of part 4, that $|\chi(g)| = \chi(1)$ exactly when $\rho(g)$ is a
scalar, is not proved here. -/
@[book "prop:chor-basic"]
theorem chor_basic {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g h : G) :
    (ρ.character 1 = finrank ℂ V ∧ ρ.character (h * g * h⁻¹) = ρ.character g) ∧
    ((⨆ μ : ℂ, Module.End.eigenspace (ρ g) μ) = ⊤ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (ρ g) μ → μ ^ orderOf g = 1) ∧
      ∃ s : Finset ℂ, (∀ μ ∈ s, μ ^ orderOf g = 1) ∧
        ρ.character g = ∑ μ ∈ s, (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ) ∧
    ρ.character g⁻¹ = conj (ρ.character g) ∧
    ‖ρ.character g‖ ≤ finrank ℂ V := by
  obtain ⟨hsup, hroot⟩ := msk_diagonalizable ρ g (orderOf_pos g) rfl
  obtain ⟨s, hs, htr⟩ := chor_trace_eigen (ρ g) hsup
  have h1 : ρ.character g =
      ∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) :=
    htr (ρ g) id (fun μ v hv => Module.End.mem_eigenspace_iff.mp hv)
  have hn : (finrank ℂ V : ℂ) =
      ∑ μ ∈ s, 1 * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) := by
    have h := htr LinearMap.id (fun _ => 1) (fun μ v _ => (one_smul ℂ v).symm)
    rwa [LinearMap.trace_id] at h
  have hn' : finrank ℂ V = ∑ μ ∈ s, finrank ℂ (Module.End.eigenspace (ρ g) μ) := by
    simp only [one_mul] at hn
    exact_mod_cast hn
  have hnorm : ∀ μ ∈ s, ‖μ‖ = 1 := fun μ hμ =>
    Complex.norm_eq_one_of_pow_eq_one (hroot μ ((hs μ).mp hμ)) (orderOf_pos g).ne'
  refine ⟨⟨char_one ρ, char_conj ρ g h⟩, ⟨hsup, hroot, s, fun μ hμ => hroot μ ((hs μ).mp hμ), ?_⟩,
    chor_char_inv ρ g, ?_⟩
  · rw [h1]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  · rw [h1]
    calc ‖∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ)‖
        ≤ ∑ μ ∈ s, ‖μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ μ ∈ s, (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) :=
          Finset.sum_congr rfl fun μ hμ => by
            rw [norm_mul, hnorm μ hμ, one_mul, Complex.norm_natCast]
      _ = finrank ℂ V := by rw [hn', Nat.cast_sum]

/-- **Characters of constructions.** Let $V$ and $W$ be representations of $G$ with the
characters $\chi_V$ and $\chi_W$. Then for all $g \in G$:
1. $\chi_{V \oplus W}(g) = \chi_V(g) + \chi_W(g)$;
2. $\chi_{V^{*}}(g) = \overline{\chi_V(g)}$;
3. $\chi_{V \otimes W}(g) = \chi_V(g)\chi_W(g)$;
4. $\chi_{\operatorname{Hom}(V, W)}(g) = \overline{\chi_V(g)}\,\chi_W(g)$.

In Lean: for a finite group over `ℂ`, with Mathlib's `prod`, `dual`, `tprod` and `linHom`. -/
@[book "prop:chor-constructions"]
theorem chor_constructions {G V W : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g ∧
    ρ.dual.character g = conj (ρ.character g) ∧
    (ρ.tprod σ).character g = ρ.character g * σ.character g ∧
    (linHom ρ σ).character g = conj (ρ.character g) * σ.character g := by
  refine ⟨LinearMap.trace_prodMap' (ρ g) (σ g), ?_, by rw [char_tensor, Pi.mul_apply], ?_⟩
  · rw [char_dual, chor_char_inv]
  · rw [char_linHom, chor_char_inv]

/-- **Class function.** A class function on $G$ is a function $\varphi: G \to \mathbb{C}$ with
$\varphi(hgh^{-1}) = \varphi(g)$ for all $g, h \in G$. The class functions form a complex vector
space $\mathcal{C}(G)$.

In Lean: the subspace of `G → ℂ` of the functions that are constant on conjugates. -/
@[book "def:chor-class-function"]
def classFunctionBook (G : Type*) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := {φ | ∀ g h : G, φ (h * g * h⁻¹) = φ g}
  add_mem' {a b} ha hb := by
    intro g h
    change a (h * g * h⁻¹) + b (h * g * h⁻¹) = a g + b g
    rw [ha g h, hb g h]
  zero_mem' := by
    intro g h
    rfl
  smul_mem' c a ha := by
    intro g h
    change c * a (h * g * h⁻¹) = c * a g
    rw [ha g h]

/-- **Inner product of class functions.** The inner product of characters, and more generally of
class functions $\varphi, \psi \in \mathcal{C}(G)$, is
$\langle \varphi, \psi \rangle = \frac{1}{|G|}\sum_{g \in G}\varphi(g)\overline{\psi(g)}$.

In Lean: the formula, for all functions `G → ℂ` on a finite group. -/
@[book "def:chor-inner-product"]
noncomputable def classInnerBook {G : Type*} [Fintype G] (φ ψ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, φ g * conj (ψ g)

/-- **Orthogonality relations.** Let $\chi$ and $\psi$ be the characters of irreducible
representations $V$ and $W$ of $G$. Then $\langle \chi, \chi \rangle = 1$, and
$\langle \chi, \psi \rangle = 0$ when $V$ and $W$ are not equivalent. These are the
orthogonality relations.

In Lean: for a finite group and spaces of finite dimension over `ℂ`, from Mathlib's
`char_orthonormal`. -/
@[book "thm:chor-orthogonality"]
theorem chor_orthogonality {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible]
    [σ.IsIrreducible] :
    classInnerBook ρ.character ρ.character = 1 ∧
      (IsEmpty (Representation.Equiv ρ σ) → classInnerBook ρ.character σ.character = 0) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  unfold classInnerBook
  simp only [← chor_char_inv]
  refine ⟨?_, fun h => ?_⟩
  · rw [char_orthonormal ρ ρ]
    split_ifs with h'
    · rfl
    · exact absurd ⟨Representation.Equiv.refl ρ⟩ h'
  · rw [char_orthonormal ρ σ]
    split_ifs with h'
    · exact (h.false h'.some.symm).elim
    · rfl

/-- **Dimension of intertwining maps.** For representations $V$ and $W$ of $G$,
$\dim \operatorname{Hom}_G(V, W) = \langle \chi_V, \chi_W \rangle = \langle \chi_W, \chi_V
\rangle$.

In Lean: for a finite group and spaces of finite dimension over `ℂ`, from Mathlib's
`card_inv_mul_sum_char_mul_char_eq_finrank`. -/
@[book "prop:chor-hom-dim"]
theorem chor_hom_dim {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (finrank ℂ (IntertwiningMap ρ σ) : ℂ) = classInnerBook ρ.character σ.character ∧
      (finrank ℂ (IntertwiningMap ρ σ) : ℂ) = classInnerBook σ.character ρ.character := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have h2 : classInnerBook σ.character ρ.character = finrank ℂ (IntertwiningMap ρ σ) := by
    unfold classInnerBook
    simp only [← chor_char_inv]
    exact h
  refine ⟨?_, h2.symm⟩
  rw [← h2]
  unfold classInnerBook
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [Equiv.inv_apply, chor_char_inv, chor_char_inv, Complex.conj_conj, mul_comm]

/-- **Irreducibility test.** A representation $V \ne 0$ is irreducible exactly when
$\langle \chi_V, \chi_V \rangle = 1$.

In Lean: for `V : FDRep ℂ G` over a finite group, irreducible means `Simple V`, which already
excludes `V = 0`. It comes from Mathlib's `FDRep.simple_iff_char_is_norm_one`. -/
@[book "thm:chor-irreducibility"]
theorem chor_irreducibility {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) :
    CategoryTheory.Simple V ↔ classInnerBook V.character V.character = 1 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : NeZero (Nat.card G : ℂ) := ⟨hc⟩
  rw [FDRep.simple_iff_char_is_norm_one]
  unfold classInnerBook
  have hV : ∀ g, V.character g⁻¹ = conj (V.character g) := fun g => chor_char_inv V.ρ g
  simp only [← hV]
  rw [inv_mul_eq_one₀ hc]
  exact eq_comm

/-- **The regular character.** Let $\chi_{\mathrm{reg}}$ be the character of the regular
representation. For each irreducible character $\chi$, $\langle \chi_{\mathrm{reg}}, \chi \rangle
= \chi(1)$. So $\operatorname{Irr}(G)$ is finite, $\chi_{\mathrm{reg}} = \sum_{\chi \in
\operatorname{Irr}(G)}\chi(1)\chi$, and $|G| = \sum_{\chi \in \operatorname{Irr}(G)}\chi(1)^2$.

In Lean: $\langle \chi_{\mathrm{reg}}, \chi_W \rangle = \chi_W(1)$ for every representation `σ`
of finite dimension, irreducible or not, from Mathlib's `leftRegularMapEquiv`.

Partial: The consequences, that $\operatorname{Irr}(G)$ is finite, the formula for
$\chi_{\mathrm{reg}}$ and the formula for $|G|$, are not proved here. -/
@[book "cor:chor-regular"]
theorem chor_regular {G W : Type*} [Group G] [Fintype G] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ G W) :
    classInnerBook (leftRegular ℂ G).character σ.character = σ.character 1 := by
  rw [← (chor_hom_dim (leftRegular ℂ G) σ).1, (leftRegularMapEquiv σ).finrank_eq, char_one]

/-- An element of the center of `ℂ[G]` acts on an irreducible representation as a scalar. -/
theorem chor_central_scalar {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    ∃ c : ℂ, ρ.asAlgebraHom z = c • LinearMap.id := by
  let f : IntertwiningMap ρ ρ :=
    { toLinearMap := ρ.asAlgebraHom z
      isIntertwining' := fun g => by
        have hz := Subalgebra.mem_center_iff.mp z.2 (MonoidAlgebra.of ℂ G g)
        change ρ.asAlgebraHom z * ρ g = ρ g * ρ.asAlgebraHom z
        rw [← asAlgebraHom_of (ρ := ρ) g, ← map_mul, ← map_mul, hz] }
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun φ : IntertwiningMap ρ ρ => φ v) hc
  simp only [IntertwiningMap.algebraMap_apply] at h
  have h2 : (ρ.asAlgebraHom z) v = (c • (1 : IntertwiningMap ρ ρ)) v := h.symm
  rw [LinearMap.smul_apply, LinearMap.id_apply, h2]
  rfl

/-- **Central character.** The central character of $\chi \in \operatorname{Irr}(G)$ is the map
$\omega_\chi: Z(\mathbb{C}[G]) \to \mathbb{C}$ with $\rho(z) = \omega_\chi(z)I$.

In Lean: the scalar by which `z` acts, chosen with `chor_central_scalar`, for an irreducible
`ρ` of finite dimension. `centralCharacterBook_spec` gives $\rho(z) = \omega_\chi(z)I$. -/
@[book "def:chor-central-character"]
noncomputable def centralCharacterBook {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) : ℂ :=
  Classical.choose (chor_central_scalar ρ z)

/-- The defining property of the central character: `z` acts as `centralCharacterBook ρ z`
times the identity. -/
theorem centralCharacterBook_spec {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    ρ.asAlgebraHom z = centralCharacterBook ρ z • LinearMap.id :=
  Classical.choose_spec (chor_central_scalar ρ z)

/-- **Virtual character.** A virtual character of $G$ is a difference $\chi - \psi$ of two
characters of $G$. The virtual characters form the set $R(G) \subset \mathcal{C}(G)$.

In Lean: the differences of the characters of two complex representations on `Fin m → ℂ` and
`Fin n → ℂ`. Each representation of finite dimension is equivalent to one of these. -/
@[book "def:chor-virtual"]
def virtualCharacterBook (G : Type*) [Group G] : Set (G → ℂ) :=
  {θ | ∃ (m n : ℕ) (ρ : Representation ℂ G (Fin m → ℂ)) (σ : Representation ℂ G (Fin n → ℂ)),
    θ = ρ.character - σ.character}

end Math3.A8
