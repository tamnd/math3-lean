/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Math3.Core

/-!
# A5 Galois Theory, Chapter 2: algebraic extensions and splitting fields

This file states the chapter on splitting fields. It covers:

* split polynomials and the splitting of a product;
* the existence and the uniqueness of splitting fields;
* the extension of an embedding to a simple extension;
* the automorphisms of an extension and their action on the roots;
* symmetric polynomials, the fundamental theorem and Newton's identities;
* the resultant.

Not stated here: the bound $n!$ on the degree of a splitting field, the automorphism group of
$\mathbb{Q}(\sqrt[3]{2}, \omega)$, symmetric functions of the roots, and the resultant that gives
the polynomial of a sum of two roots. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v w

open Polynomial Module

namespace Math3.A5

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

/-- **Splitting of a polynomial.** Let $L/K$ be an extension and $f \in K[x]$ a polynomial of
degree $n \geq 1$. Then $f$ splits over $L$ when
$f = c\,(x - \alpha_1)(x - \alpha_2) \cdots (x - \alpha_n)$ with $c \in K$ and
$\alpha_1, \dots, \alpha_n \in L$.

In Lean: there are `c : K` and a multiset `s` of elements of `L` with
`f = C c * ∏ (X - C a)` over `L`. The theorem `splf_splits` shows that this is Mathlib's
`(f.map (algebraMap K L)).Splits`. -/
@[book "def:splf-splits"]
def SplitsBook (f : K[X]) : Prop :=
  ∃ c : K, ∃ s : Multiset L,
    f.map (algebraMap K L) = C (algebraMap K L c) * (s.map fun a => X - C a).prod

/-- The book's splitting is Mathlib's `Polynomial.Splits` of the image of `f` in `L[X]`. -/
theorem splf_splits (f : K[X]) : SplitsBook K L f ↔ (f.map (algebraMap K L)).Splits := by
  constructor
  · rintro ⟨c, s, h⟩
    rw [h]
    refine (Splits.C _).mul (Splits.multisetProd fun g hg => ?_)
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hg
    exact Splits.X_sub_C a
  · intro h
    obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp h
    rw [leadingCoeff_map] at hm
    exact ⟨f.leadingCoeff, m, hm⟩

/-- **Splitting and factors.** Let $L/K$ be an extension and $f = gh$ with $g, h \in K[x]$ of
degree at least 1. Then $f$ splits over $L$ exactly when $g$ and $h$ both split over $L$.

In Lean: `Polynomial.splits_mul`, for nonzero `g` and `h`. -/
@[book "prop:splf-split-factors"]
theorem splf_split_factors {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    ((g * h).map (algebraMap K L)).Splits ↔
      (g.map (algebraMap K L)).Splits ∧ (h.map (algebraMap K L)).Splits := by
  rw [Polynomial.map_mul]
  exact splits_mul (Polynomial.map_ne_zero hg) (Polynomial.map_ne_zero hh)

/-- **Existence of a field with all the roots.** Let $f \in K[x]$ have degree $n \geq 1$. There
is an extension $L/K$ such that $f$ splits over $L$ as $f = c(x - \alpha_1) \cdots (x - \alpha_n)$
and $L = K(\alpha_1, \dots, \alpha_n)$. For every such $L$, $[L : K] \le n!$.

In Lean: Mathlib's `SplittingField f`, with `SplittingField.splits` and
`SplittingField.adjoin_rootSet`, and it is finite over `K`.
Partial: The bound $[L : K] \le n!$ is left out. -/
@[book "thm:splf-existence"]
theorem splf_existence (f : K[X]) :
    (f.map (algebraMap K f.SplittingField)).Splits ∧
      Algebra.adjoin K (f.rootSet f.SplittingField) = ⊤ ∧
      FiniteDimensional K f.SplittingField :=
  ⟨SplittingField.splits f, SplittingField.adjoin_rootSet f, inferInstance⟩

/-- **Splitting field.** Let $f \in K[x]$ have degree $n \geq 1$. An extension $L/K$ is a
splitting field of $f$ over $K$ when $f$ splits over $L$ as $c(x - \alpha_1) \cdots (x - \alpha_n)$
and $L = K(\alpha_1, \dots, \alpha_n)$.

In Lean: `f` splits over `L` in the sense of `SplitsBook`, and the roots of `f` in `L` generate
`L` as a field. The theorem `splf_splitting_field` shows that this is Mathlib's
`Polynomial.IsSplittingField K L f`. -/
@[book "def:splf-splitting-field"]
def IsSplittingFieldBook (f : K[X]) : Prop :=
  SplitsBook K L f ∧ IntermediateField.adjoin K (f.rootSet L) = ⊤

/-- The book's splitting field is Mathlib's `Polynomial.IsSplittingField`. -/
theorem splf_splitting_field (f : K[X]) :
    IsSplittingFieldBook K L f ↔ IsSplittingField K L f := by
  have halg : ∀ x ∈ f.rootSet L, IsAlgebraic K x := fun x hx =>
    ⟨f, fun h0 => (mem_rootSet'.mp hx).1 (by rw [h0, Polynomial.map_zero]),
      (mem_rootSet'.mp hx).2⟩
  have e := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
  rw [IsSplittingFieldBook, splf_splits]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← e, h2, IntermediateField.top_toSubalgebra]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, IntermediateField.toSubalgebra_injective ?_⟩
    rw [e, h2, IntermediateField.top_toSubalgebra]

/-- **The degree of a splitting field.** Let $L$ be a splitting field of $f \in K[x]$ of degree
$n$. Then $L/K$ is finite and $[L : K] \le n!$. If $f$ has an irreducible factor of degree $d$,
then $d$ divides $[L : K]$.

In Lean: `IsSplittingField.finiteDimensional`, and for an irreducible factor `p` the degree of
`p` is the degree of the minimal polynomial of a root, which divides `finrank K L` by
`minpoly.degree_dvd`.
Partial: The bound $[L : K] \le n!$ is left out. -/
@[book "prop:splf-degree-bound"]
theorem splf_degree_bound (f : K[X]) (hf : f ≠ 0) [IsSplittingField K L f] :
    FiniteDimensional K L ∧
      ∀ p : K[X], Irreducible p → p ∣ f → p.natDegree ∣ finrank K L := by
  have := IsSplittingField.finiteDimensional L f
  refine ⟨inferInstance, fun p hp hpf => ?_⟩
  have hs : (p.map (algebraMap K L)).Splits :=
    (IsSplittingField.splits L f).of_dvd (Polynomial.map_ne_zero hf)
      (Polynomial.map_dvd _ hpf)
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible hp).ne')
  have ha' : aeval a p = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hm := minpoly.eq_of_irreducible hp ha'
  have hdeg : p.natDegree = (minpoly K a).natDegree := by
    rw [← hm, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
  rw [hdeg]
  exact minpoly.degree_dvd (IsIntegral.of_finite K a)

/-- **Extending an isomorphism to a simple extension.** Let $\sigma \colon K \to K'$ be an
isomorphism of fields. Let $\alpha$ be algebraic over $K$ with minimal polynomial $m$, and let
$\alpha'$ be a root of $m^\sigma$ in an extension of $K'$. Then there is exactly one isomorphism
$\tau \colon K(\alpha) \to K'(\alpha')$ with $\tau(c) = \sigma(c)$ for $c \in K$ and
$\tau(\alpha) = \alpha'$. Moreover, let $M$ be an extension of $K'$. The homomorphisms
$K(\alpha) \to M$ that agree with $\sigma$ on $K$ correspond one to one to the distinct roots of
$m^\sigma$ in $M$. So there are at most $\deg m = [K(\alpha) : K]$ of them.

In Lean: for each root `β` of the minimal polynomial in `M` there is exactly one `K`-algebra map
`K⟮α⟯ →ₐ[K] M` that sends `α` to `β`, from
`IntermediateField.algHomAdjoinIntegralEquiv`, and the number of these maps is at most the
degree of the minimal polynomial.
Partial: The isomorphism $\sigma$ is the algebra map of `M` over `K`. The statement does not
show that the image of $\tau$ is the field $K'(\alpha')$. -/
@[book "thm:splf-extension"]
theorem splf_extension {α : L} (hα : IsIntegral K α) (M : Type w) [Field M] [Algebra K M] :
    (∀ β ∈ (minpoly K α).aroots M,
      ∃! τ : IntermediateField.adjoin K {α} →ₐ[K] M,
        τ (IntermediateField.AdjoinSimple.gen K α) = β) ∧
      Nat.card (IntermediateField.adjoin K {α} →ₐ[K] M) ≤ (minpoly K α).natDegree := by
  refine ⟨fun β hβ => ?_, ?_⟩
  · refine ⟨(IntermediateField.algHomAdjoinIntegralEquiv K hα).symm ⟨β, hβ⟩,
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hα ⟨β, hβ⟩,
      fun τ hτ => ?_⟩
    refine IntermediateField.algHom_ext_of_eq_adjoin K rfl fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hτ.trans
      (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hα ⟨_, hβ⟩).symm
  · have := IntermediateField.adjoin.finiteDimensional hα
    rw [← IntermediateField.adjoin.finrank hα]
    exact card_algHom_le_finrank K _ M

/-- **Uniqueness of splitting fields.** Let $\sigma \colon K \to K'$ be an isomorphism of fields
and $f \in K[x]$ of degree at least 1. Let $L$ be a splitting field of $f$ over $K$ and $L'$ a
splitting field of $f^\sigma$ over $K'$. Then: (1) $\sigma$ extends to an isomorphism
$L \to L'$; (2) the number of isomorphisms $L \to L'$ that extend $\sigma$ is at most $[L : K]$;
(3) the number equals $[L : K]$ when the roots of $f^\sigma$ in $L'$ are distinct.

In Lean: `IsSplittingField.algEquiv` for (1), `card_algHom_le_finrank` for (2), and for (3) the
extension is Galois by `IsGalois.of_separable_splitting_field`, so that
`IsGalois.card_aut_eq_finrank` applies.
Partial: The isomorphism $\sigma$ is the identity of $K$, so that $L$ and $L'$ are two splitting
fields of $f$ over the same field. -/
@[book "thm:splf-uniqueness"]
theorem splf_uniqueness (f : K[X]) (L' : Type w) [Field L'] [Algebra K L']
    [IsSplittingField K L f] [IsSplittingField K L' f] :
    Nonempty (L ≃ₐ[K] L') ∧ Nat.card (L →ₐ[K] L') ≤ finrank K L ∧
      (f ≠ 0 → (f.map (algebraMap K L')).roots.Nodup →
        Nat.card (L →ₐ[K] L') = finrank K L) := by
  have := IsSplittingField.finiteDimensional L f
  let e : L ≃ₐ[K] L' :=
    (IsSplittingField.algEquiv L f).trans (IsSplittingField.algEquiv L' f).symm
  refine ⟨⟨e⟩, card_algHom_le_finrank K L L', fun hf hd => ?_⟩
  have hsep : f.Separable := (separable_map (algebraMap K L')).mp
    ((nodup_roots_iff_of_splits (Polynomial.map_ne_zero hf) (IsSplittingField.splits L' f)).mp hd)
  have := IsGalois.of_separable_splitting_field (p := f) (F := K) (E := L) hsep
  have h1 : Nat.card (L →ₐ[K] L') = Nat.card (L →ₐ[K] L) :=
    Nat.card_congr
      { toFun := fun φ => (e.symm : L' →ₐ[K] L).comp φ
        invFun := fun ψ => (e : L →ₐ[K] L').comp ψ
        left_inv := fun φ => by ext; simp
        right_inv := fun ψ => by ext; simp }
  rw [h1, ← Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- **Splitting fields over the same field.** Any two splitting fields $L_1$ and $L_2$ of
$f \in K[x]$ over $K$ are isomorphic by an isomorphism that fixes every element of $K$.

In Lean: both are isomorphic to Mathlib's `SplittingField f` by `IsSplittingField.algEquiv`. -/
@[book "cor:splf-unique-over-k"]
theorem splf_unique_over_k (f : K[X]) (L' : Type w) [Field L'] [Algebra K L']
    [IsSplittingField K L f] [IsSplittingField K L' f] : Nonempty (L ≃ₐ[K] L') :=
  ⟨(IsSplittingField.algEquiv L f).trans (IsSplittingField.algEquiv L' f).symm⟩

/-- **Automorphism of an extension.** Let $L/K$ be an extension. An automorphism of an extension
$L/K$, or a K-automorphism of $L$, is an isomorphism of fields $\sigma \colon L \to L$ with
$\sigma(c) = c$ for every $c \in K$. The K-automorphisms of $L$ form a group under composition,
written $\operatorname{Aut}(L/K)$.

In Lean: Mathlib's `L ≃ₐ[K] L`, a group whose product is composition, see
`splf_automorphism`. -/
@[book "def:splf-automorphism"]
abbrev AutBook : Type v :=
  L ≃ₐ[K] L

/-- The product in `AutBook K L` is composition. -/
theorem splf_automorphism (σ τ : AutBook K L) (x : L) : (σ * τ) x = σ (τ x) :=
  rfl

/-- Two automorphisms that agree on a set that generates `L` as a field are equal. -/
theorem autBook_ext {s : Set L} (hs : IntermediateField.adjoin K s = ⊤) {σ τ : L ≃ₐ[K] L}
    (h : ∀ x ∈ s, σ x = τ x) : σ = τ := by
  let E : IntermediateField K L :=
    { carrier := {x | σ x = τ x}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add, map_add, ha, hb]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      algebraMap_mem' := fun c => by simp only [Set.mem_ofPred_eq, AlgEquiv.commutes]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at *
        rw [map_inv₀, map_inv₀, hx] }
  have hle : IntermediateField.adjoin K s ≤ E := IntermediateField.adjoin_le_iff.mpr h
  ext x
  exact hle (by rw [hs]; exact IntermediateField.mem_top)

/-- **Automorphisms permute the roots.** Let $\sigma \in \operatorname{Aut}(L/K)$ and
$f \in K[x]$. (1) If $\alpha \in L$ is a root of $f$, then so is $\sigma(\alpha)$. So $\sigma$
permutes the set $R$ of roots of $f$ in $L$. (2) If $L = K(\alpha_1, \dots, \alpha_n)$, then
$\sigma$ is determined by the values $\sigma(\alpha_1), \dots, \sigma(\alpha_n)$. (3) If $L$ is
generated over $K$ by the set $R$, then sending $\sigma$ to its restriction to $R$ is an
injective group homomorphism from $\operatorname{Aut}(L/K)$ to the group of permutations of $R$.

In Lean: (1) from `Polynomial.aeval_algHom_apply` and (2) from `autBook_ext`. Part 3 is
`splf_roots_permuted_restrict`. -/
@[book "prop:splf-roots-permuted"]
theorem splf_roots_permuted (f : K[X]) :
    (∀ σ : L ≃ₐ[K] L, ∀ α : L, aeval α f = 0 → aeval (σ α) f = 0) ∧
    (∀ s : Set L, IntermediateField.adjoin K s = ⊤ →
      ∀ σ τ : L ≃ₐ[K] L, (∀ x ∈ s, σ x = τ x) → σ = τ) := by
  refine ⟨fun σ α h => ?_, fun s hs σ τ h => autBook_ext K L hs h⟩
  rw [show σ α = (σ : L →ₐ[K] L) α from rfl, aeval_algHom_apply, h, map_zero]

/-- **Automorphisms permute the roots**, part 3. If $L$ is generated over $K$ by the set $R$ of
roots of $f$, then sending $\sigma$ to its restriction to $R$ is an injective group homomorphism
from $\operatorname{Aut}(L/K)$ to the group of permutations of $R$.

In Lean: the group homomorphism is `(Gal.galActionHom f L).comp (Gal.restrict f L)`, which is
the restriction to the roots by `Gal.galActionHom_restrict`, and it is one to one by
`autBook_ext`.
Partial: The statement is proved only when $f$ splits over $L$. -/
@[book "prop:splf-roots-permuted"]
theorem splf_roots_permuted_restrict (f : K[X]) [Fact ((f.map (algebraMap K L)).Splits)]
    (hR : IntermediateField.adjoin K (f.rootSet L) = ⊤) :
    Function.Injective ((Gal.galActionHom f L).comp (Gal.restrict f L)) ∧
      ∀ σ : L ≃ₐ[K] L, ∀ x : f.rootSet L,
        ((Gal.galActionHom f L).comp (Gal.restrict f L) σ x : L) = σ x := by
  refine ⟨fun σ τ h => autBook_ext K L hR fun x hx => ?_, fun σ x => ?_⟩
  · have := congrArg (fun π : Equiv.Perm (f.rootSet L) => (π ⟨x, hx⟩ : L)) h
    simpa only [MonoidHom.comp_apply, Gal.galActionHom_restrict] using this
  · exact Gal.galActionHom_restrict f L σ x

/-- **The order of the automorphism group.** Let $L$ be a splitting field of $f \in K[x]$ over
$K$. Then $\lvert\operatorname{Aut}(L/K)\rvert \le [L : K]$, with equality when the roots of $f$
in $L$ are distinct.

In Lean: from `splf_uniqueness` with `L' = L`, since the automorphisms of `L` are its
`K`-algebra maps to itself. -/
@[book "thm:splf-aut-bound"]
theorem splf_aut_bound (f : K[X]) [IsSplittingField K L f] :
    Nat.card (L ≃ₐ[K] L) ≤ finrank K L ∧
      (f ≠ 0 → (f.map (algebraMap K L)).roots.Nodup →
        Nat.card (L ≃ₐ[K] L) = finrank K L) := by
  have := IsSplittingField.finiteDimensional L f
  have hc : Nat.card (L ≃ₐ[K] L) = Nat.card (L →ₐ[K] L) :=
    Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).toEquiv
  obtain ⟨-, h2, h3⟩ := splf_uniqueness K L f L
  exact ⟨hc ▸ h2, fun hf hd => hc ▸ h3 hf hd⟩

section Symmetric

variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]

/-- **Symmetric polynomials.** A polynomial $p \in R[x_1, \dots, x_n]$ is a symmetric polynomial
when $\pi p = p$ for every $\pi \in S_n$. The elementary symmetric polynomials are
$e_k = \sum_{i_1 < i_2 < \dots < i_k} x_{i_1}x_{i_2}\cdots x_{i_k}$ for $k = 1, \dots, n$, with
$e_0 = 1$ and $e_k = 0$ for $k > n$. The power sums are $p_k = x_1^k + x_2^k + \dots + x_n^k$ for
$k \geq 1$.

In Lean: `IsSymmetricBook`, `esymmBook` and `psumBook`, which are Mathlib's
`MvPolynomial.IsSymmetric`, `MvPolynomial.esymm` and `MvPolynomial.psum` by
`splf_symmetric`. -/
@[book "def:splf-symmetric"]
def IsSymmetricBook (p : MvPolynomial σ R) : Prop :=
  ∀ π : Equiv.Perm σ, MvPolynomial.rename π p = p

/-- The elementary symmetric polynomial $e_k$, a sum over the subsets of size $k$. -/
@[book "def:splf-symmetric"]
noncomputable def esymmBook (k : ℕ) : MvPolynomial σ R :=
  ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, MvPolynomial.X i

/-- The power sum $p_k$. -/
@[book "def:splf-symmetric"]
noncomputable def psumBook (k : ℕ) : MvPolynomial σ R :=
  ∑ i, MvPolynomial.X i ^ k

/-- The book's symmetric polynomials, elementary symmetric polynomials and power sums are
Mathlib's. -/
theorem splf_symmetric (p : MvPolynomial σ R) (k : ℕ) :
    (IsSymmetricBook σ R p ↔ p.IsSymmetric) ∧ esymmBook σ R k = MvPolynomial.esymm σ R k ∧
      psumBook σ R k = MvPolynomial.psum σ R k :=
  ⟨Iff.rfl, rfl, rfl⟩

/-- **The fundamental theorem on symmetric polynomials.** Every symmetric polynomial
$p \in R[x_1, \dots, x_n]$ is a polynomial in $e_1, \dots, e_n$ with coefficients in $R$: there is
$q \in R[y_1, \dots, y_n]$ with $p = q(e_1, \dots, e_n)$. The polynomial $q$ is unique.

In Lean: the map `MvPolynomial.esymmAlgHom`, which sends $y_i$ to $e_{i+1}$, is one to one
(`MvPolynomial.esymmAlgHom_injective`) and onto the symmetric polynomials
(`MvPolynomial.esymmAlgHom_surjective`). -/
@[book "thm:splf-symmetric-fundamental"]
theorem splf_symmetric_fundamental {n : ℕ} (hn : Fintype.card σ = n) (p : MvPolynomial σ R)
    (hp : p.IsSymmetric) :
    ∃! q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm σ R (i + 1)) q = p := by
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective R hn.le
    (⟨p, (MvPolynomial.mem_symmetricSubalgebra p).mpr hp⟩ :
      MvPolynomial.symmetricSubalgebra σ R)
  refine ⟨q, by beta_reduce; rw [← MvPolynomial.esymmAlgHom_apply, hq], fun q' hq' => ?_⟩
  beta_reduce at hq'
  apply MvPolynomial.esymmAlgHom_injective R hn.ge
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply, hq', hq]

/-- **Newton's identities.** In $R[x_1, \dots, x_n]$, for every $m \geq 1$,
$p_m - e_1p_{m-1} + e_2p_{m-2} - \dots + (-1)^{m-1}e_{m-1}p_1 + (-1)^m m\,e_m = 0$, with
$e_k = 0$ for $k > n$.

In Lean: `MvPolynomial.mul_esymm_eq_sum`, which writes the same identity as
$m\,e_m = (-1)^{m+1} \sum_{i < m} (-1)^i e_i p_{m-i}$. -/
@[book "prop:splf-newton-identities"]
theorem splf_newton_identities (m : ℕ) :
    (m : MvPolynomial σ R) * MvPolynomial.esymm σ R m = (-1) ^ (m + 1) *
      ∑ a ∈ Finset.antidiagonal m with a.1 < m,
        (-1) ^ a.1 * MvPolynomial.esymm σ R a.1 * MvPolynomial.psum σ R a.2 :=
  MvPolynomial.mul_esymm_eq_sum σ R m

end Symmetric

/-- **Resultant.** Let $f = a\prod_{i=1}^m(x - \alpha_i)$ and $g = b\prod_{j=1}^n(x - \beta_j)$
have degrees $m, n \geq 1$, with all roots in a field $L \supseteq K$. The resultant of $f$ and
$g$ is $\operatorname{Res}(f, g) = a^n\prod_{i=1}^m g(\alpha_i)
= a^nb^m\prod_{i=1}^m\prod_{j=1}^n(\alpha_i - \beta_j)$.

In Lean: the first form, $a^n\prod_i g(\alpha_i)$, with the roots of `f` in `L` counted with
multiplicity. Mathlib's `Polynomial.resultant` is defined by the Sylvester matrix, and
`Polynomial.resultant_eq_prod_roots_sub` gives the second form for monic split polynomials. -/
@[book "def:splf-resultant"]
noncomputable def resultantBook (f g : K[X]) : L :=
  algebraMap K L f.leadingCoeff ^ g.natDegree *
    ((f.map (algebraMap K L)).roots.map fun a => aeval a g).prod

end Math3.A5
