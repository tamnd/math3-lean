/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 6: the fundamental theorem

This file states the chapter on the fundamental theorem of Galois theory. It covers:

* the Galois group of an extension and of a polynomial, and its action on the roots;
* fixed fields, characters, Dedekind's theorem and Artin's theorem;
* Galois extensions and their characterizations;
* minimal polynomials as products over orbits;
* the fundamental theorem and conjugate fields;
* the fundamental theorem of algebra.

Not stated here: the three worked examples with $V_4$, $S_3$ and $D_4$, the theorem on
constructible numbers and 2-groups, and the Galois groups of composite fields. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open Polynomial Module IntermediateField

open scoped Pointwise

namespace Math3.A5

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- **Galois group.** Let $L/K$ be a finite extension. The Galois group of $L/K$ is the group
$\operatorname{Gal}(L/K) = \operatorname{Aut}(L/K)$ of the field automorphisms of $L$ that fix
every element of $K$, under composition.

In Lean: the group `L ≃ₐ[K] L` of $K$-algebra automorphisms; the extension need not be finite.
-/
@[book "def:ftgt-galois-group"]
abbrev GaloisGroupBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Type v :=
  L ≃ₐ[K] L

/-- The product in the Galois group is composition. -/
theorem ftgt_galois_group (σ τ : GaloisGroupBook K L) (x : L) : (σ * τ) x = σ (τ x) :=
  rfl

/-- **Galois group of a polynomial.** Let $f \in K[x]$ be a separable polynomial and $L$ a
splitting field of $f$ over $K$. The Galois group of a polynomial $f$ over $K$ is
$\operatorname{Gal}(f) = \operatorname{Gal}(L/K)$.

In Lean: `Polynomial.Gal`, the automorphisms of the splitting field that Mathlib builds. -/
@[book "def:ftgt-poly-group"]
abbrev polyGaloisGroupBook (f : K[X]) : Type u :=
  f.Gal

/-- The Galois group of $f$ is the Galois group of any splitting field of $f$. -/
theorem ftgt_poly_group (f : K[X]) [IsSplittingField K L f] :
    Nonempty (polyGaloisGroupBook f ≃* (L ≃ₐ[K] L)) :=
  ⟨AlgEquiv.autCongr (IsSplittingField.algEquiv L f).symm⟩

/-- The orbit of a root of an irreducible polynomial over a normal extension is the set of all
roots of that polynomial. -/
theorem orbit_eq_rootSet [Normal K L] {g : K[X]} (hg : Irreducible g) {α : L}
    (hα : α ∈ g.rootSet L) : MulAction.orbit (L ≃ₐ[K] L) α = g.rootSet L := by
  have hg0 := hg.ne_zero
  have hm : g * C g.leadingCoeff⁻¹ = minpoly K α :=
    minpoly.eq_of_irreducible hg (mem_rootSet.mp hα).2
  ext β
  rw [← Normal.minpoly_eq_iff_mem_orbit L, eq_comm,
    minpoly.eq_iff_aeval_minpoly_eq_zero (Algebra.IsIntegral.isIntegral α), ← hm, mem_rootSet]
  simp [hg0]

/-- **Irreducible means transitive.** Let $f \in K[x]$ be separable of degree $n$, with roots in a
splitting field $L$, and $G = \operatorname{Gal}(f)$.

1. If $g$ is an irreducible factor of $f$ in $K[x]$, then the roots of $g$ form one orbit of
   $G$.
2. $f$ is irreducible over $K$ exactly when $G$ acts transitively on the roots of $f$.
3. If $f$ is irreducible, then $n$ divides $\lvert G\rvert$.

In Lean: $G$ is `L ≃ₐ[K] L` for the splitting field $L$. Part 1 holds for every irreducible $g$
with a root in $L$, and part 2 asks for $n \geq 1$. -/
@[book "prop:ftgt-transitive"]
theorem ftgt_transitive {f : K[X]} (hsep : f.Separable) [IsSplittingField K L f] :
    (∀ g : K[X], Irreducible g → ∀ α ∈ g.rootSet L,
        MulAction.orbit (L ≃ₐ[K] L) α = g.rootSet L) ∧
      (0 < f.natDegree → (Irreducible f ↔
        ∀ α ∈ f.rootSet L, ∀ β ∈ f.rootSet L, ∃ σ : L ≃ₐ[K] L, σ α = β)) ∧
      (Irreducible f → f.natDegree ∣ Nat.card (L ≃ₐ[K] L)) := by
  have hG : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  have hsplit : (f.map (algebraMap K L)).Splits := IsSplittingField.splits L f
  have hcard : Fintype.card (f.rootSet L) = f.natDegree := card_rootSet_eq_natDegree hsep hsplit
  have h1 : ∀ g : K[X], Irreducible g → ∀ α ∈ g.rootSet L,
      MulAction.orbit (L ≃ₐ[K] L) α = g.rootSet L := fun g hg α hα => orbit_eq_rootSet hg hα
  have hroot : 0 < f.natDegree → ∃ α, α ∈ f.rootSet L := by
    intro hd
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hd
    obtain ⟨a, ha⟩ := hsplit.exists_eval_eq_zero
      (by rw [degree_map]; exact (natDegree_pos_iff_degree_pos.mp hd).ne')
    exact ⟨a, mem_rootSet.mpr ⟨hf0, by rwa [aeval_def, eval₂_eq_eval_map]⟩⟩
  refine ⟨h1, fun hd => ⟨fun hf α hα β hβ => ?_, fun ht => ?_⟩, fun hf => ?_⟩
  · rw [← h1 f hf α hα] at hβ
    obtain ⟨σ, hσ⟩ := hβ
    exact ⟨σ, hσ⟩
  · obtain ⟨α, hα⟩ := hroot hd
    have hf0 : f ≠ 0 := (mem_rootSet.mp hα).1
    have hαi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
    have hm0 : minpoly K α ≠ 0 := minpoly.ne_zero hαi
    have hmα : α ∈ (minpoly K α).rootSet L := mem_rootSet.mpr ⟨hm0, minpoly.aeval K α⟩
    have hsub : f.rootSet L ⊆ (minpoly K α).rootSet L := by
      intro β hβ
      obtain ⟨σ, rfl⟩ := ht α hα β hβ
      rw [← h1 _ (minpoly.irreducible hαi) α hmα]
      exact ⟨σ, rfl⟩
    have hle : f.natDegree ≤ (minpoly K α).natDegree := by
      rw [← hcard, ← card_rootSet_eq_natDegree (IsGalois.separable K α) (IsGalois.splits K α)]
      exact Set.card_le_card hsub
    obtain ⟨q, hq⟩ := minpoly.dvd K α (mem_rootSet.mp hα).2
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hf0 hq
    have hdeg : f.natDegree = (minpoly K α).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hm0 hq0]
    have hqd : q.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hqd
    obtain ⟨c, rfl⟩ := hqd
    have hc : c ≠ 0 := by
      rintro rfl
      exact hq0 C_0
    rw [hq]
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))).mpr
      (minpoly.irreducible hαi)
  · obtain ⟨α, hα⟩ := hroot (Irreducible.natDegree_pos hf)
    rw [← Subgroup.index_mul_card (MulAction.stabilizer (L ≃ₐ[K] L) α),
      MulAction.index_stabilizer, h1 f hf α hα, Set.ncard_eq_toFinset_card', Set.toFinset_card,
      hcard]
    exact dvd_mul_right _ _

/-- **Fixed field.** Let $L$ be a field and $H$ a set of automorphisms of $L$. The fixed field of
$H$ is $L^H = \{ a \in L : h(a) = a \text{ for every } h \in H \}$.

In Lean: a subfield of $L$, for a set of ring automorphisms. -/
@[book "def:ftgt-fixed-field"]
def fixedFieldBook {L : Type v} [Field L] (H : Set (L ≃+* L)) : Subfield L where
  carrier := {a | ∀ h ∈ H, h a = a}
  mul_mem' {a b} ha hb := by
    intro h hh
    rw [map_mul, ha h hh, hb h hh]
  one_mem' := by
    intro h _
    exact map_one h
  add_mem' {a b} ha hb := by
    intro h hh
    rw [map_add, ha h hh, hb h hh]
  zero_mem' := by
    intro h _
    exact map_zero h
  neg_mem' {a} ha := by
    intro h hh
    rw [map_neg, ha h hh]
  inv_mem' a ha := by
    intro h hh
    rw [map_inv₀, ha h hh]

/-- For a subgroup of $\operatorname{Gal}(L/K)$, the fixed field of Mathlib is the fixed field
of the book. -/
theorem ftgt_fixed_field (H : Subgroup (L ≃ₐ[K] L)) (x : L) :
    x ∈ fixedField H ↔ x ∈ fixedFieldBook (AlgEquiv.toRingEquiv '' (H : Set (L ≃ₐ[K] L))) := by
  rw [mem_fixedField_iff]
  constructor
  · rintro h _ ⟨σ, hσ, rfl⟩
    exact h σ hσ
  · intro h σ hσ
    exact h _ ⟨σ, hσ, rfl⟩

/-- **Character.** Let $G$ be a group and $L$ a field. A character of a group $G$ into $L$ is a
group homomorphism $\chi \colon G \to L^\times$ to the multiplicative group of $L$.

In Lean: a monoid homomorphism `G →* Lˣ`. -/
@[book "def:ftgt-character"]
abbrev CharacterBook (G : Type*) (L : Type v) [Group G] [Field L] : Type _ :=
  G →* Lˣ

/-- **Dedekind's theorem on the independence of characters.** Let $\chi_1, \dots, \chi_n$ be
distinct characters of a group $G$ into a field $L$. If $c_1, \dots, c_n \in L$ and
$c_1\chi_1(g) + \dots + c_n\chi_n(g) = 0$ for every $g \in G$, then $c_1 = \dots = c_n = 0$.

In Lean: the proof reduces to `linearIndependent_monoidHom`. -/
@[book "thm:ftgt-dedekind"]
theorem ftgt_dedekind {G : Type*} [Group G] {n : ℕ} (χ : Fin n → CharacterBook G L)
    (hχ : Function.Injective χ) (c : Fin n → L) (h : ∀ g : G, ∑ i, c i * (χ i g : L) = 0) :
    c = 0 := by
  have hinj : Function.Injective fun i => (Units.coeHom L).comp (χ i) := by
    intro i j hij
    exact hχ (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun hij g))
  have hli := (linearIndependent_monoidHom G L).comp _ hinj
  funext i
  refine Fintype.linearIndependent_iff.mp hli c ?_ i
  funext g
  simpa using h g

/-- **Artin's theorem.** Let $H$ be a finite group of automorphisms of a field $L$, and
$F = L^H$. Then $[L : F] = \lvert H\rvert$ and $\operatorname{Gal}(L/F) = H$.

In Lean: $H$ is a finite group that acts faithfully on $L$, and $F$ is
`FixedPoints.subfield H L`. The second part says that each automorphism of $L$ over $F$ is the
action of exactly one element of $H$. -/
@[book "thm:ftgt-artin"]
theorem ftgt_artin (H : Type*) [Group H] [Fintype H] [MulSemiringAction H L] [FaithfulSMul H L] :
    finrank (FixedPoints.subfield H L) L = Fintype.card H ∧
      ∀ σ : L ≃ₐ[FixedPoints.subfield H L] L, ∃! h : H, ∀ x : L, σ x = h • x := by
  refine ⟨FixedPoints.finrank_eq_card H L, fun σ => ?_⟩
  obtain ⟨h, hh⟩ := (FixedPoints.toAlgAutMulEquiv H L).surjective σ
  refine ⟨h, fun x => by rw [← hh]; rfl, fun h' hh' => ?_⟩
  apply (FixedPoints.toAlgAutMulEquiv H L).injective
  rw [hh]
  ext x
  exact (hh' x).symm

/-- **Galois extension.** A finite extension $L/K$ is a Galois extension, or $L$ is Galois over
$K$, when it is normal and separable.

In Lean: the extension need not be finite. -/
@[book "def:ftgt-galois-extension"]
def IsGaloisExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  Normal K L ∧ Algebra.IsSeparable K L

/-- The book's Galois extensions are the ones of Mathlib, `IsGalois`. -/
theorem ftgt_galois_extension (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    IsGaloisExtBook K L ↔ IsGalois K L := by
  rw [isGalois_iff, IsGaloisExtBook, and_comm]

/-- **Characterizations of Galois extensions.** Let $L/K$ be a finite extension and
$G = \operatorname{Aut}(L/K)$. The following are equivalent.

- (a) $L$ is the splitting field over $K$ of a separable polynomial.
- (b) $L/K$ is normal and separable, that is, Galois.
- (c) $\lvert G\rvert = [L : K]$.
- (d) $L^G = K$.

In Lean: `IsGalois.tfae`; in (d) the fixed field of the whole group is the bottom field. -/
@[book "thm:ftgt-galois-equiv"]
theorem ftgt_galois_equiv [FiniteDimensional K L] : List.TFAE [
    ∃ f : K[X], f.Separable ∧ f.IsSplittingField K L,
    IsGaloisExtBook K L,
    Nat.card (L ≃ₐ[K] L) = finrank K L,
    fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥] := by
  have h := IsGalois.tfae (F := K) (E := L)
  have hb : IsGaloisExtBook K L ↔ IsGalois K L := ftgt_galois_extension K L
  tfae_have 1 ↔ 2 := (h.out 4 1).trans hb.symm
  tfae_have 3 ↔ 2 := (h.out 3 1).trans hb.symm
  tfae_have 4 ↔ 2 := (h.out 2 1).trans hb.symm
  tfae_finish

/-- **Minimal polynomials from orbits.** Let $L/K$ be Galois with group $G$, and $\alpha \in L$.
Then $m_\alpha = \prod_{\beta}\,(x - \beta)$, where $\beta$ runs over the distinct elements
$\sigma(\alpha)$, $\sigma \in G$. So the degree of $\alpha$ over $K$ is the size of its orbit,
which is $[G : G_\alpha]$ for the stabilizer $G_\alpha$.

In Lean: the identity is stated in $L[x]$, for a finite Galois extension. -/
@[book "prop:ftgt-orbit-minpoly"]
theorem ftgt_orbit_minpoly [FiniteDimensional K L] [IsGalois K L] [DecidableEq L] (α : L) :
    (minpoly K α).map (algebraMap K L) =
        ∏ β ∈ Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α), (X - C β) ∧
      (minpoly K α).natDegree = (Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α)).card ∧
      (minpoly K α).natDegree = (MulAction.stabilizer (L ≃ₐ[K] L) α).index := by
  have hi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hmα : α ∈ (minpoly K α).rootSet L :=
    mem_rootSet.mpr ⟨minpoly.ne_zero hi, minpoly.aeval K α⟩
  have ho := orbit_eq_rootSet (minpoly.irreducible hi) hmα
  have hoi : MulAction.orbit (L ≃ₐ[K] L) α =
      ↑(Finset.univ.image fun σ : L ≃ₐ[K] L => σ α) := by
    ext β
    simp [MulAction.mem_orbit_iff, AlgEquiv.smul_def]
  have hs : Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α) =
      ((minpoly K α).map (algebraMap K L)).roots.toFinset := by
    ext β
    rw [← Finset.mem_coe, ← hoi, ho, mem_rootSet', Multiset.mem_toFinset, mem_roots', IsRoot.def,
      eval_map_algebraMap]
  have hprod : (minpoly K α).map (algebraMap K L) =
      ∏ β ∈ ((minpoly K α).map (algebraMap K L)).roots.toFinset, (X - C β) := by
    have hsep : (minpoly K α).Separable := IsGalois.separable K α
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hsep.map)]
    exact (IsGalois.splits K α).eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hdeg : (minpoly K α).natDegree = (Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α)).card := by
    rw [← natDegree_map (algebraMap K L), hprod, hs, natDegree_finsetProd_X_sub_C_eq_card]
  refine ⟨by rw [hs]; exact hprod, hdeg, ?_⟩
  rw [hdeg, MulAction.index_stabilizer, hoi, Set.ncard_coe_finset]

/-- **Galois over an intermediate field.** Let $L/K$ be Galois and $E$ an intermediate field.
Then $L/E$ is Galois, and $\operatorname{Gal}(L/E)$ is a subgroup of $\operatorname{Gal}(L/K)$
of order $[L : E]$.

In Lean: the subgroup is `E.fixingSubgroup`, and `IntermediateField.fixingSubgroupEquiv` matches
it with `L ≃ₐ[E] L`. -/
@[book "prop:ftgt-galois-over-intermediate"]
theorem ftgt_galois_over_intermediate [FiniteDimensional K L] [IsGalois K L]
    (E : IntermediateField K L) :
    IsGalois E L ∧ Nonempty (E.fixingSubgroup ≃* (L ≃ₐ[E] L)) ∧
      Nat.card E.fixingSubgroup = finrank E L :=
  ⟨inferInstance, ⟨E.fixingSubgroupEquiv⟩, IsGalois.card_fixingSubgroup_eq_finrank E⟩

/-- **Conjugate fields and conjugate subgroups.** Let $L/K$ be Galois with group $G$, let $E$ be
an intermediate field, $H$ a subgroup of $G$, and $\sigma \in G$. Then
$\operatorname{Gal}(L/\sigma(E)) = \sigma\operatorname{Gal}(L/E)\sigma^{-1}$ and
$L^{\sigma H\sigma^{-1}} = \sigma(L^H)$.

In Lean: $\sigma H \sigma^{-1}$ is `MulAut.conj σ • H`. -/
@[book "prop:ftgt-conjugate-fields"]
theorem ftgt_conjugate_fields [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L)
    (H : Subgroup (L ≃ₐ[K] L)) (σ : L ≃ₐ[K] L) :
    (E.map (σ : L →ₐ[K] L)).fixingSubgroup = MulAut.conj σ • E.fixingSubgroup ∧
      fixedField (MulAut.conj σ • H) = (fixedField H).map (σ : L →ₐ[K] L) := by
  refine ⟨IsGalois.map_fixingSubgroup E σ, ?_⟩
  conv_lhs => rw [← fixingSubgroup_fixedField H, ← IsGalois.map_fixingSubgroup]
  exact IsGalois.fixedField_fixingSubgroup _

/-- **Fundamental theorem of Galois theory.** Let $L/K$ be a finite Galois extension with group
$G = \operatorname{Gal}(L/K)$.

1. The maps $H \mapsto L^H$ and $E \mapsto \operatorname{Gal}(L/E)$ are inverse bijections
   between the subgroups $H$ of $G$ and the intermediate fields $E$ of $L/K$. They reverse
   inclusion.
2. For each intermediate field $E$, $[L : E] = \lvert\operatorname{Gal}(L/E)\rvert$ and
   $[E : K] = [G : \operatorname{Gal}(L/E)]$.
3. $E/K$ is Galois exactly when $\operatorname{Gal}(L/E)$ is a normal subgroup of $G$. Then
   restriction $\sigma \mapsto \sigma|_E$ is a surjective homomorphism
   $G \to \operatorname{Gal}(E/K)$ with kernel $\operatorname{Gal}(L/E)$, so
   $\operatorname{Gal}(E/K) \cong G/\operatorname{Gal}(L/E)$.

In Lean: $\operatorname{Gal}(L/E)$ is `E.fixingSubgroup` and $L^H$ is `fixedField H`. -/
@[book "thm:ftgt-fundamental"]
theorem ftgt_fundamental [FiniteDimensional K L] [IsGalois K L] :
    (∀ H : Subgroup (L ≃ₐ[K] L), (fixedField H).fixingSubgroup = H) ∧
      (∀ E : IntermediateField K L, fixedField E.fixingSubgroup = E) ∧
      (∀ E₁ E₂ : IntermediateField K L, E₁ ≤ E₂ ↔ E₂.fixingSubgroup ≤ E₁.fixingSubgroup) ∧
      (∀ E : IntermediateField K L,
        finrank E L = Nat.card E.fixingSubgroup ∧ finrank K E = E.fixingSubgroup.index) ∧
      (∀ E : IntermediateField K L, IsGalois K E ↔ E.fixingSubgroup.Normal) ∧
      (∀ (E : IntermediateField K L) [IsGalois K E],
        Function.Surjective
          (AlgEquiv.restrictNormalHom E : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E)) ∧
        (AlgEquiv.restrictNormalHom E : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E)).ker = E.fixingSubgroup ∧
        Nonempty (((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) ≃* (E ≃ₐ[K] E))) := by
  refine ⟨fun H => fixingSubgroup_fixedField H, fun E => IsGalois.fixedField_fixingSubgroup E,
    fun E₁ E₂ => ?_, fun E => ⟨(IsGalois.card_fixingSubgroup_eq_finrank E).symm,
      finrank_eq_fixingSubgroup_index L E⟩, fun E => ⟨fun _ => inferInstance, fun _ => ?_⟩,
    fun E _ => ⟨AlgEquiv.restrictNormalHom_surjective L, restrictNormalHom_ker E, ⟨?_⟩⟩⟩
  · rw [← le_fixedField_iff_le_fixingSubgroup, IsGalois.fixedField_fixingSubgroup]
  · have h := IsGalois.of_fixedField_normal_subgroup E.fixingSubgroup
    rwa [IsGalois.fixedField_fixingSubgroup] at h
  · exact (QuotientGroup.quotientMulEquivOfEq (restrictNormalHom_ker E).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective L))

/-- **The fundamental theorem of algebra.** Every nonconstant polynomial $f \in \mathbb{C}[x]$
has a root in $\mathbb{C}$.

In Lean: `Complex.exists_root`; nonconstant means of positive degree. -/
@[book "thm:ftgt-fta"]
theorem ftgt_fta (f : ℂ[X]) (hf : 0 < degree f) : ∃ z : ℂ, IsRoot f z :=
  Complex.exists_root hf

end Math3.A5
