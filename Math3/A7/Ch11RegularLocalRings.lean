/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Math3.A7.Ch01PrimeSpectrum
import Math3.A7.Ch06Nullstellensatz
import Math3.A7.Ch08Completion
import Math3.A7.Ch09HilbertSamuel

/-!
# A7 Chapter 11: Regular local rings

The statements of Chapter 11 of A7 Commutative Algebra. The cotangent space of a local ring is
Mathlib's `IsLocalRing.CotangentSpace`, a regular local ring is `IsRegularLocalRing`, and a regular
ring is `IsRegularRing`. The dimension theorem and the multiplicity come from Chapter 9, the
completion from Chapter 8 and the points of affine space from Chapter 6.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.A7

universe u v w

open scoped Pointwise

/-! ### Section 11.2: the cotangent space -/

/-- The Zariski cotangent space of a local ring `(A, m, k)` is the `k`-vector space `m/m²`.

In Lean: this is `IsLocalRing.CotangentSpace A`, a module over `IsLocalRing.ResidueField A`. The
class of `x ∈ m` is `(IsLocalRing.maximalIdeal A).toCotangent x`. -/
@[book "def:rlr-cotangent"]
abbrev RlrCotangent (A : Type u) [CommRing A] [IsLocalRing A] : Type u :=
  IsLocalRing.CotangentSpace A

/-- The embedding dimension of a Noetherian local ring `(A, m, k)` is `edim A = dim_k m/m²`. -/
@[book "def:rlr-edim"]
noncomputable def rlrEdim (A : Type u) [CommRing A] [IsLocalRing A] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField A) (RlrCotangent A)

private theorem rlr_span_iff {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {ι : Type v} (x : ι → A) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal A) :
    Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ↔
      Submodule.span (IsLocalRing.ResidueField A) (Set.range fun i =>
        (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩) = ⊤ := by
  have h1 : (Set.range fun i => (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩) =
      (IsLocalRing.maximalIdeal A).toCotangent ''
        Set.range (fun i => (⟨x i, hx i⟩ : IsLocalRing.maximalIdeal A)) := by
    rw [← Set.range_comp]
    rfl
  have h2 := Submodule.map_injective_of_injective
    (Submodule.injective_subtype (IsLocalRing.maximalIdeal A))
  rw [h1, IsLocalRing.CotangentSpace.span_image_eq_top_iff, ← h2.eq_iff, Submodule.map_span,
    ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
  rfl

private theorem rlr_edim_le {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (x : Fin r → A) (h : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A) :
    rlrEdim A ≤ r := by
  have hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal A := fun i =>
    h ▸ Ideal.subset_span ⟨i, rfl⟩
  have h1 := (rlr_span_iff x hx).mp h
  have h2 := finrank_range_le_card (R := IsLocalRing.ResidueField A) (fun i =>
    (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩)
  rw [Set.finrank, h1, finrank_top, Fintype.card_fin] at h2
  exact h2

private theorem rlr_exists_gen (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ x : Fin (rlrEdim A) → A, Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A := by
  let b := Module.finBasis (IsLocalRing.ResidueField A) (RlrCotangent A)
  choose y hy using fun i => (IsLocalRing.maximalIdeal A).toCotangent_surjective (b i)
  refine ⟨fun i => (y i : A), (rlr_span_iff _ fun i => (y i).2).mpr ?_⟩
  simp only [Subtype.coe_eta, hy]
  exact b.span_eq

private theorem rlr_dim_le (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim A ≤ rlrEdim A := by
  have h := ringKrullDim_le_spanFinrank_maximalIdeal A
  rwa [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h

/-- Let `(A, m, k)` be a Noetherian local ring.
1. Elements `x_1, ..., x_r ∈ m` generate `m` exactly when their classes span `m/m²`. So `edim A` is
   finite, and it is the least number of generators of `m`.
2. `dim A ≤ edim A`. -/
@[book "prop:rlr-dim-edim"]
theorem rlr_dim_edim (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    (∀ (r : ℕ) (x : Fin r → A) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal A),
      Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ↔
        Submodule.span (IsLocalRing.ResidueField A) (Set.range fun i =>
          (IsLocalRing.maximalIdeal A).toCotangent ⟨x i, hx i⟩) = ⊤) ∧
    Module.Finite (IsLocalRing.ResidueField A) (RlrCotangent A) ∧
    IsLeast {r : ℕ | ∃ x : Fin r → A, Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A}
      (rlrEdim A) ∧
    ringKrullDim A ≤ rlrEdim A :=
  ⟨fun _ x hx => rlr_span_iff x hx, inferInstance,
    ⟨rlr_exists_gen A, fun _ ⟨x, hx⟩ => rlr_edim_le x hx⟩, rlr_dim_le A⟩

/-- The image of an ideal `I` in `m/m²`: the classes of the elements of `I ∩ m`. It is a
`k`-subspace of `m/m²`. -/
def rlrImage {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A) :
    Submodule (IsLocalRing.ResidueField A) (RlrCotangent A) where
  carrier := {v | ∃ x : IsLocalRing.maximalIdeal A, (x : A) ∈ I ∧
    (IsLocalRing.maximalIdeal A).toCotangent x = v}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I.add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨a • x, I.mul_mem_left a hx, ?_⟩
    rw [map_smul]
    exact (algebraMap_smul (IsLocalRing.ResidueField A) a _).symm

private theorem rlr_comap_max {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] (hs : Function.Surjective (algebraMap A B)) :
    (IsLocalRing.maximalIdeal B).comap (algebraMap A B) = IsLocalRing.maximalIdeal A :=
  IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ hs)

private theorem rlr_length_cot (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    Module.length A (RlrCotangent A) = rlrEdim A := by
  rw [Module.length_eq_of_surjective (R := IsLocalRing.ResidueField A)
    IsLocalRing.residue_surjective, Module.length_eq_finrank]
  rfl

private theorem rlr_edim_surj
    {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] (hs : Function.Surjective (algebraMap A B)) :
    rlrEdim B + Module.finrank (IsLocalRing.ResidueField A)
      (rlrImage (RingHom.ker (algebraMap A B))) = rlrEdim A := by
  have hN : IsNoetherianRing B := isNoetherianRing_of_surjective A B _ hs
  have hk : RingHom.ker (algebraMap A B) ≤ IsLocalRing.maximalIdeal A :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  have eq : (IsLocalRing.maximalIdeal B).comap (algebraMap A B) =
      RingHom.ker (algebraMap A B) ⊔ IsLocalRing.maximalIdeal A := by
    rw [rlr_comap_max hs, sup_eq_right.mpr hk]
  have h1 := Ideal.mapCotangent_surjective_of_comap_eq hs eq
  have h2 := Ideal.mapCotangent_ker_of_surjective hs eq
  have h3 : (rlrImage (RingHom.ker (algebraMap A B))).restrictScalars A =
      LinearMap.ker (Ideal.mapCotangent (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)
        (Algebra.ofId A B) (le_of_le_of_eq le_sup_right eq.symm)) := by
    rw [h2]
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.1, rfl⟩
  have h4 := Module.length_eq_add_of_exact _ _ (Submodule.injective_subtype _) h1
    (LinearMap.exact_subtype_ker_map _)
  have h5 : Module.length A (IsLocalRing.maximalIdeal B).Cotangent = rlrEdim B := by
    rw [Module.length_eq_of_surjective (R := B) hs]
    exact rlr_length_cot B
  have h6 : Module.length A ((rlrImage (RingHom.ker (algebraMap A B))).restrictScalars A) =
      Module.finrank (IsLocalRing.ResidueField A)
        (rlrImage (RingHom.ker (algebraMap A B))) := by
    rw [← Module.length_eq_finrank]
    exact Module.length_eq_of_surjective (S := A) (R := IsLocalRing.ResidueField A)
      (M := rlrImage (RingHom.ker (algebraMap A B))) IsLocalRing.residue_surjective
  rw [h5, ← h3, h6] at h4
  have h7 := (rlr_length_cot A).symm.trans h4
  norm_cast at h7
  omega

private theorem rlr_image_span_singleton {A : Type u} [CommRing A] [IsLocalRing A]
    (x : IsLocalRing.maximalIdeal A) :
    rlrImage (Ideal.span {(x : A)}) =
      Submodule.span (IsLocalRing.ResidueField A)
        {(IsLocalRing.maximalIdeal A).toCotangent x} := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 : y = a • x := Subtype.ext ha.symm
    rw [h1, map_smul, ← algebraMap_smul (IsLocalRing.ResidueField A) a]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨x, Ideal.mem_span_singleton_self _, rfl⟩

private theorem rlr_local_quot {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
    (hI : I ≤ IsLocalRing.maximalIdeal A) : IsLocalRing (A ⧸ I) := by
  have h1 : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hI)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

private theorem rlr_edim_quot {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    rlrEdim (A ⧸ I) + Module.finrank (IsLocalRing.ResidueField A) (rlrImage I) = rlrEdim A := by
  have h := rlr_edim_surj (A := A) (B := A ⧸ I) Ideal.Quotient.mk_surjective
  rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at h

private theorem rlr_edim_quot_not {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A) (hx2 : x ∉ IsLocalRing.maximalIdeal A ^ 2)
    [IsLocalRing (A ⧸ Ideal.span {x})] : rlrEdim (A ⧸ Ideal.span {x}) + 1 = rlrEdim A := by
  have h := rlr_edim_quot (Ideal.span {x})
  have h1 := rlr_image_span_singleton (⟨x, hx⟩ : IsLocalRing.maximalIdeal A)
  rw [h1, finrank_span_singleton] at h
  · exact h
  · rwa [Ne, Ideal.toCotangent_eq_zero]

/-- Let `(A, m, k)` be a Noetherian local ring and `I ⊆ m` an ideal. Let `W` be the image of `I` in
`m/m²`. Then `edim A/I = edim A - dim_k W`. If `I = (x)`, this is `edim A - 1` for `x ∉ m²` and
`edim A` for `x ∈ m²`.

In Lean: `W` is `rlrImage I`. The first claim holds for every proof that `A/I` is a local ring, and
such a proof exists. The dimensions are written as `edim A/I + dim_k W = edim A`, so that no
subtraction in `ℕ` is needed. -/
@[book "lem:rlr-cut"]
theorem rlr_cut {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    (∀ I : Ideal A, I ≤ IsLocalRing.maximalIdeal A → ∃ _ : IsLocalRing (A ⧸ I),
      rlrEdim (A ⧸ I) + Module.finrank (IsLocalRing.ResidueField A) (rlrImage I) = rlrEdim A) ∧
    (∀ x ∈ IsLocalRing.maximalIdeal A, ∃ _ : IsLocalRing (A ⧸ Ideal.span {x}),
      (x ∉ IsLocalRing.maximalIdeal A ^ 2 → rlrEdim (A ⧸ Ideal.span {x}) + 1 = rlrEdim A) ∧
      (x ∈ IsLocalRing.maximalIdeal A ^ 2 → rlrEdim (A ⧸ Ideal.span {x}) = rlrEdim A)) := by
  refine ⟨fun I hI => ⟨rlr_local_quot hI, ?_⟩, fun x hx =>
    ⟨rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx), ?_, ?_⟩⟩
  · have := rlr_local_quot hI
    exact rlr_edim_quot I
  · have := rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    exact fun hx2 => rlr_edim_quot_not hx hx2
  · have := rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    intro hx2
    have h := rlr_edim_quot (Ideal.span {x})
    have h1 := rlr_image_span_singleton (⟨x, hx⟩ : IsLocalRing.maximalIdeal A)
    rw [h1, (Ideal.toCotangent_eq_zero _ _).mpr hx2, Submodule.span_zero_singleton,
      finrank_bot] at h
    exact h

/-! ### Section 11.3: regular local rings -/

/-- A Noetherian local ring `(A, m, k)` is a regular local ring if `edim A = dim A`.

In Lean: this is `IsRegularLocalRing A`, which contains that `A` is local and Noetherian. It asks
that the least number of generators of `m` is `dim A`. By `rlr_regular_iff` this is
`edim A = dim A`. -/
@[book "def:rlr-regular-local"]
abbrev RlrRegularLocal (A : Type u) [CommRing A] : Prop := IsRegularLocalRing A

private theorem rlr_regular_iff (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    RlrRegularLocal A ↔ ringKrullDim A = rlrEdim A :=
  (IsRegularLocalRing.iff_finrank_cotangentSpace A).trans eq_comm

private theorem rlr_dim_eq (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ringKrullDim A = rlrEdim A :=
  (rlr_regular_iff A).mp inferInstance

private theorem rlr_regular_of_le {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : (rlrEdim A : WithBot ℕ∞) ≤ ringKrullDim A) : IsRegularLocalRing A :=
  (rlr_regular_iff A).mpr (le_antisymm (rlr_dim_le A) h)

/-! ### Section 11.4: a regular local ring is a domain -/

/-- Let `(A, m, k)` be a local ring with `m ≠ m²`, and let `p_1, ..., p_r` be primes different from
`m`. Then some `x ∈ m` lies outside `m²` and outside all the `p_i`.

In Lean: the primes are a family over a finite type `ι`. -/
@[book "lem:rlr-avoid"]
theorem rlr_avoid {A : Type u} [CommRing A] [IsLocalRing A]
    (hm : IsLocalRing.maximalIdeal A ≠ IsLocalRing.maximalIdeal A ^ 2) {ι : Type v} [Finite ι]
    (p : ι → Ideal A) (hp : ∀ i, (p i).IsPrime) (hne : ∀ i, p i ≠ IsLocalRing.maximalIdeal A) :
    ∃ x ∈ IsLocalRing.maximalIdeal A, x ∉ IsLocalRing.maximalIdeal A ^ 2 ∧ ∀ i, x ∉ p i := by
  have := Fintype.ofFinite ι
  let f : Option ι → Ideal A := fun o => o.elim (IsLocalRing.maximalIdeal A ^ 2) p
  by_contra! hcon
  have h1 : (IsLocalRing.maximalIdeal A : Set A) ⊆
      ⋃ i ∈ ((Finset.univ : Finset (Option ι)) : Set (Option ι)), (f i : Set A) := by
    intro x hx
    by_cases hx2 : x ∈ IsLocalRing.maximalIdeal A ^ 2
    · exact Set.mem_iUnion₂.mpr ⟨none, Finset.mem_coe.mpr (Finset.mem_univ _), hx2⟩
    · obtain ⟨i, hi⟩ := hcon x hx hx2
      exact Set.mem_iUnion₂.mpr ⟨some i, Finset.mem_coe.mpr (Finset.mem_univ _), hi⟩
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime none none fun i _ hi _ => by
    cases i with
    | none => exact absurd rfl hi
    | some i => exact hp i).mp h1
  cases i with
  | none => exact hm (le_antisymm hi (Ideal.pow_le_self two_ne_zero))
  | some i => exact hne i ((IsLocalRing.maximalIdeal.isMaximal A).eq_of_le (hp i).ne_top hi).symm

private theorem rlr_quot_regular {A : Type u} [CommRing A] [IsRegularLocalRing A] {x : A}
    (hx : x ∈ IsLocalRing.maximalIdeal A) (hx2 : x ∉ IsLocalRing.maximalIdeal A ^ 2) :
    IsRegularLocalRing (A ⧸ Ideal.span {x}) ∧
      ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A := by
  have h0 := rlr_local_quot ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have h1 := rlr_edim_quot_not hx hx2
  have h2 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hx
  have h3 : x • (⊤ : Ideal A) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  rw [h3, rlr_dim_eq A, ← h1] at h2
  have h4 := rlr_dim_le (A ⧸ Ideal.span {x})
  have h5 : (rlrEdim (A ⧸ Ideal.span {x}) : WithBot ℕ∞) ≤
      ringKrullDim (A ⧸ Ideal.span {x}) := by
    rw [Nat.cast_add, Nat.cast_one] at h2
    exact ENat.WithBot.add_le_add_one_right_iff.mp h2
  refine ⟨rlr_regular_of_le h5, ?_⟩
  rw [le_antisymm h4 h5, rlr_dim_eq A, ← h1, Nat.cast_add, Nat.cast_one]

private theorem rlr_field_of_edim {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : rlrEdim A = 0) : IsField A :=
  IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mp h

private theorem rlr_domain_aux (n : ℕ) : ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    rlrEdim A = n → IsDomain A := by
  induction n with
  | zero => exact fun A _ _ h => (rlr_field_of_edim h).isDomain
  | succ n ih =>
    intro A _ _ hn
    have hm : IsLocalRing.maximalIdeal A ≠ IsLocalRing.maximalIdeal A ^ 2 := by
      intro h
      have h1 : Subsingleton (IsLocalRing.maximalIdeal A).Cotangent :=
        (IsLocalRing.maximalIdeal A).cotangent_subsingleton_iff.mpr
          ((pow_two _).symm.trans h.symm)
      have h2 : rlrEdim A = 0 :=
        IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mpr
          (IsLocalRing.subsingleton_cotangentSpace_iff.mp h1)
      omega
    have hfin : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
    obtain ⟨x, hx, hx2, hxp⟩ := rlr_avoid hm (fun p : minimalPrimes A => (p : Ideal A))
      (fun p => p.2.1.1) (by
        intro p hp
        have h1 : (IsLocalRing.maximalIdeal A).height = 0 :=
          Ideal.height_eq_zero_iff.mpr (hp ▸ p.2)
        have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
        rw [h1, rlr_dim_eq A, hn] at h2
        have h3 : (0 : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_injective h2
        norm_cast at h3)
    obtain ⟨hr, -⟩ := rlr_quot_regular hx hx2
    have h1 := rlr_edim_quot_not hx hx2
    have hd := ih (A ⧸ Ideal.span {x}) (by omega)
    have hxpr : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hd
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := Ideal.span {x}))
    have hp1 : p.IsPrime := hp.1.1
    have h2 : p ≤ IsLocalRing.maximalIdeal A • p := by
      intro y hy
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hpx hy)
      have h3 : a ∈ p := (hp1.mem_or_mem hy).resolve_right (hxp ⟨p, hp⟩)
      rw [mul_comm]
      exact Submodule.smul_mem_smul hx h3
    have h3 := Submodule.eq_bot_of_le_smul_of_le_jacobson _ p (IsNoetherian.noetherian p) h2
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
    rw [h3] at hp1
    exact IsDomain.of_bot_isPrime A

/-- Every regular local ring is an integral domain. -/
@[book "thm:rlr-domain"]
theorem rlr_domain (A : Type u) [CommRing A] [IsRegularLocalRing A] : IsDomain A :=
  rlr_domain_aux _ A rfl

/-- Let `(A, m, k)` be a Noetherian local ring of dimension `1`. Then `A` is regular exactly when
`A` is a discrete valuation ring.

In Lean: `IsDiscreteValuationRing A` can only be written for a domain, so the statement has the
form `∃ _ : IsDomain A, IsDiscreteValuationRing A`. -/
@[book "prop:rlr-dimension-one"]
theorem rlr_dimension_one (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h1 : ringKrullDim A = 1) :
    RlrRegularLocal A ↔ ∃ _ : IsDomain A, IsDiscreteValuationRing A := by
  constructor
  · intro hr
    have hd := rlr_domain A
    refine ⟨hd, ?_⟩
    have h2 : rlrEdim A = 1 := by
      have h3 := (rlr_dim_eq A).symm.trans h1
      exact_mod_cast h3
    have hnf : ¬ IsField A := by
      intro hf
      have := IsLocalRing.finrank_cotangentSpace_eq_zero_iff.mpr hf
      change rlrEdim A = 0 at this
      omega
    have h3 := ((IsDiscreteValuationRing.TFAE A hnf).out 1 6 :)
    exact h3.mpr h2
  · rintro ⟨hd, hv⟩
    exact inferInstance

/-! ### Section 11.3, continued: local rings of affine space -/

private theorem rlr_gen_step {A : Type u} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ m : Ideal A, m.IsMaximal → ∃ x : Fin n → A, Ideal.span (Set.range x) = m)
    (M : Ideal (Polynomial A)) (hM : M.IsMaximal) :
    ∃ x : Fin (n + 1) → Polynomial A, Ideal.span (Set.range x) = M := by
  have hm : (M.comap Polynomial.C).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
  obtain ⟨x, hx⟩ := h _ hm
  let := Ideal.Quotient.field (M.comap Polynomial.C)
  let φ := Polynomial.mapRingHom (Ideal.Quotient.mk (M.comap Polynomial.C))
  have hφ : Function.Surjective φ :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hk : RingHom.ker φ = (M.comap Polynomial.C).map Polynomial.C := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hkM : RingHom.ker φ ≤ M := hk ▸ Ideal.map_comap_le
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (M.map φ)).principal
  have hgM : g ∈ M.map φ := by
    rw [hg]
    exact Submodule.mem_span_singleton_self g
  obtain ⟨G, hG, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hgM
  refine ⟨Fin.cons G fun i => Polynomial.C (x i), ?_⟩
  have h1 : Ideal.span (Set.range fun i => (Polynomial.C (x i) : Polynomial A)) =
      RingHom.ker φ := by
    rw [hk, ← hx, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [Fin.range_cons, Ideal.span_insert, h1]
  refine le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hG) hkM) fun f hf => ?_
  have h2 : φ f ∈ Ideal.span {φ G} := by
    have h3 := Ideal.mem_map_of_mem φ hf
    rwa [hg] at h3
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h2
  obtain ⟨c, rfl⟩ := hφ c
  have h3 : f - c * G ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hc, sub_self]
  rw [← sub_add_cancel f (c * G), add_comm]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self G)) h3

private theorem rlr_gen_polynomial (k : Type u) [Field k] : ∀ (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) k)), m.IsMaximal →
    ∃ x : Fin n → MvPolynomial (Fin n) k, Ideal.span (Set.range x) = m
  | 0, m, hm => by
    refine ⟨fun i => i.elim0, ?_⟩
    have h0 : IsField (MvPolynomial (Fin 0) k) :=
      (MvPolynomial.isEmptyRingEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)
    have h1 := (Ring.isField_iff_maximal_bot.mp h0).eq_of_le hm.ne_top bot_le
    rw [Set.range_eq_empty, Ideal.span_empty, h1]
  | n + 1, m, hm => by
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    have hm' : (m.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
    obtain ⟨x, hx⟩ := rlr_gen_step (rlr_gen_polynomial k n) _ hm'
    refine ⟨fun i => e.symm (x i), ?_⟩
    have h1 := congrArg (Ideal.map (e.symm : _ →+* MvPolynomial (Fin (n + 1)) k)) hx
    rw [Ideal.map_span, ← Set.range_comp] at h1
    refine h1.trans ?_
    exact Ideal.map_comap_of_surjective _ e.symm.surjective m

/-- Let `k` be any field, `P = k[x_1, ..., x_n]` and `n` a maximal ideal of `P`. Then `n` is
generated by `n` elements, and `P_n` is a regular local ring of dimension `n`.

In Lean: the maximal ideal is called `m`. -/
@[book "prop:rlr-polynomial-local"]
theorem rlr_polynomial_local (k : Type u) [Field k] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) k)) [hm : m.IsMaximal] :
    (∃ x : Fin n → MvPolynomial (Fin n) k, Ideal.span (Set.range x) = m) ∧
      RlrRegularLocal (Localization.AtPrime m) ∧
      ringKrullDim (Localization.AtPrime m) = n := by
  refine ⟨rlr_gen_polynomial k n m hm, inferInstance, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  have h1 := (nlst_polynomial_dimension.{u, u} k n).1.2 ⟨m, hm.isPrime⟩ hm
  rw [(prsp_height_eq _).2] at h1
  exact congrArg _ h1

/-! ### Section 11.6: regular systems of parameters -/

/-- Let `(A, m, k)` be a regular local ring of dimension `d`. A regular system of parameters of `A`
is a sequence of `d` elements `x_1, ..., x_d` that generate `m`. -/
@[book "def:rlr-regular-parameters"]
def RlrParameters {A : Type u} [CommRing A] [IsRegularLocalRing A] {d : ℕ} (x : Fin d → A) :
    Prop :=
  ringKrullDim A = d ∧ Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A

private theorem rlr_image_span {A : Type u} [CommRing A] [IsLocalRing A] {i : ℕ} (x : Fin i → A)
    (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    rlrImage (Ideal.span (Set.range x)) =
      Submodule.span (IsLocalRing.ResidueField A) (Set.range fun j =>
        (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩) := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hy
    have h1 : y = ∑ j, c j • (⟨x j, hx j⟩ : IsLocalRing.maximalIdeal A) := by
      apply Subtype.ext
      rw [← hc, Submodule.coe_sum]
      rfl
    rw [h1, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, ← algebraMap_smul (IsLocalRing.ResidueField A) (c j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨_, Ideal.subset_span ⟨j, rfl⟩, rfl⟩

private theorem rlr_span_le {A : Type u} [CommRing A] [IsLocalRing A] {i : ℕ} {x : Fin i → A}
    (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal A := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact hx j

private theorem rlr_dim_quot_span
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {i : ℕ}
    {x : Fin i → A} (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span (Set.range x)) + i := by
  classical
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image x) (by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
    rintro _ ⟨j, rfl⟩
    exact hx j)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h1
  refine h1.trans (add_le_add_right ?_ _)
  have h2 := Finset.card_image_le (s := Finset.univ) (f := x)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact_mod_cast h2

private theorem rlr_indep_iff {A : Type u} [CommRing A] [IsLocalRing A] {i : ℕ}
    (x : Fin i → A) (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩) ↔
    Module.finrank (IsLocalRing.ResidueField A) (rlrImage (Ideal.span (Set.range x))) = i := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, rlr_image_span x hx, eq_comm]
  rfl

private theorem rlr_extend {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {i : ℕ}
    (x : Fin i → A) [IsLocalRing (A ⧸ Ideal.span (Set.range x))] :
    ∃ z : Fin (rlrEdim (A ⧸ Ideal.span (Set.range x))) → A,
      Ideal.span (Set.range (Fin.append x z)) = IsLocalRing.maximalIdeal A := by
  obtain ⟨w, hw⟩ := rlr_exists_gen (A ⧸ Ideal.span (Set.range x))
  choose z hz using fun j => Ideal.Quotient.mk_surjective (w j)
  refine ⟨z, ?_⟩
  have h1 := rlr_comap_max (A := A) (B := A ⧸ Ideal.span (Set.range x))
    Ideal.Quotient.mk_surjective
  have h2 : (Ideal.span (Set.range z)).map
      (algebraMap A (A ⧸ Ideal.span (Set.range x))) =
        IsLocalRing.maximalIdeal (A ⧸ Ideal.span (Set.range x)) := by
    rw [Ideal.map_span, ← Set.range_comp, ← hw]
    exact congrArg (fun f => Ideal.span (Set.range f)) (funext hz)
  rw [← h2, Ideal.Quotient.algebraMap_eq,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h1
  rw [← h1, sup_comm, ← Ideal.span_union]
  congr 1
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      exact Or.inl ⟨j, rfl⟩
    · rw [Fin.append_right]
      exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd _ j, Fin.append_left _ _ _⟩
    · exact ⟨Fin.natAdd _ j, Fin.append_right _ _ _⟩

private theorem rlr_quotient_aux {A : Type u} [CommRing A] [IsRegularLocalRing A] {i : ℕ}
    (x : Fin i → A) (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A) :
    [IsRegularLocalRing (A ⧸ Ideal.span (Set.range x)) ∧
        ringKrullDim (A ⧸ Ideal.span (Set.range x)) + i = ringKrullDim A,
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩),
      ∃ (e : ℕ) (z : Fin e → A), RlrParameters (Fin.append x z)].TFAE := by
  have h0 := rlr_local_quot (rlr_span_le hx)
  have h1 := rlr_edim_quot (Ideal.span (Set.range x))
  tfae_have 1 → 2 := by
    rintro ⟨hr, hd⟩
    rw [rlr_indep_iff]
    rw [rlr_dim_eq A, rlr_dim_eq (A ⧸ Ideal.span (Set.range x))] at hd
    have h2 : rlrEdim (A ⧸ Ideal.span (Set.range x)) + i = rlrEdim A := by exact_mod_cast hd
    omega
  tfae_have 2 → 1 := by
    rw [rlr_indep_iff]
    intro h2
    rw [h2] at h1
    have h3 := rlr_dim_quot_span hx
    rw [rlr_dim_eq A, ← h1, Nat.cast_add] at h3
    have h4 := ENat.WithBot.add_le_add_natCast_right_iff.mp h3
    refine ⟨rlr_regular_of_le h4, ?_⟩
    rw [le_antisymm (rlr_dim_le _) h4, rlr_dim_eq A, ← h1, Nat.cast_add]
  tfae_have 2 → 3 := by
    rw [rlr_indep_iff]
    intro h2
    obtain ⟨z, hz⟩ := rlr_extend x
    refine ⟨_, z, ?_, hz⟩
    rw [rlr_dim_eq A, ← h1, h2, add_comm]
  tfae_have 3 → 2 := by
    rintro ⟨e, z, hd, hz⟩
    have hy : ∀ j, Fin.append x z j ∈ IsLocalRing.maximalIdeal A := fun j =>
      hz ▸ Ideal.subset_span ⟨j, rfl⟩
    have h2 := (rlr_span_iff _ hy).mp hz
    have h3 := linearIndependent_of_top_le_span_of_card_eq_finrank h2.ge (by
      rw [Fintype.card_fin]
      have h4 := (rlr_dim_eq A).symm.trans hd
      have h5 : rlrEdim A = i + e := by exact_mod_cast h4
      exact h5.symm)
    have h4 := h3.comp (Fin.castAdd e) (Fin.castAdd_injective i e)
    have h5 : ((fun l => (IsLocalRing.maximalIdeal A).toCotangent ⟨Fin.append x z l, hy l⟩) ∘
        Fin.castAdd e) = fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩ :=
      funext fun j => congrArg _ (Subtype.ext (Fin.append_left x z j))
    rwa [h5] at h4
  tfae_finish

/-- Let `(A, m, k)` be a regular local ring of dimension `d`.
1. Let `x_1, ..., x_i ∈ m`. Three conditions are equivalent. The ring `A/(x_1, ..., x_i)` is regular
   of dimension `d - i`. The classes of `x_1, ..., x_i` in `m/m²` are linearly independent. The
   elements `x_1, ..., x_i` are part of a regular system of parameters of `A`.
2. Let `I ⊆ m` be an ideal such that `A/I` is regular. Then `I` is generated by part of a regular
   system of parameters of `A`.

In Lean: the dimension `d - i` is stated as `dim A/(x_1, ..., x_i) + i = dim A`. "Part of" means
that there are `z_1, ..., z_e` such that `x_1, ..., x_i, z_1, ..., z_e` is a regular system of
parameters. -/
@[book "prop:rlr-quotient"]
theorem rlr_quotient (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    (∀ (i : ℕ) (x : Fin i → A) (hx : ∀ j, x j ∈ IsLocalRing.maximalIdeal A),
      [IsRegularLocalRing (A ⧸ Ideal.span (Set.range x)) ∧
          ringKrullDim (A ⧸ Ideal.span (Set.range x)) + i = ringKrullDim A,
        LinearIndependent (IsLocalRing.ResidueField A)
          (fun j => (IsLocalRing.maximalIdeal A).toCotangent ⟨x j, hx j⟩),
        ∃ (e : ℕ) (z : Fin e → A), RlrParameters (Fin.append x z)].TFAE) ∧
    (∀ I : Ideal A, I ≤ IsLocalRing.maximalIdeal A → IsRegularLocalRing (A ⧸ I) →
      ∃ (i : ℕ) (x : Fin i → A), Ideal.span (Set.range x) = I ∧
        ∃ (e : ℕ) (z : Fin e → A), RlrParameters (Fin.append x z)) := by
  refine ⟨fun i x hx => rlr_quotient_aux x hx, fun I hI hr => ?_⟩
  let b := Module.finBasis (IsLocalRing.ResidueField A) (rlrImage I)
  have hb : ∀ j, ∃ y : IsLocalRing.maximalIdeal A, (y : A) ∈ I ∧
    (IsLocalRing.maximalIdeal A).toCotangent y = b j := fun j => (b j).2
  choose y hy hyb using hb
  have hli : LinearIndependent (IsLocalRing.ResidueField A)
      (fun j => (IsLocalRing.maximalIdeal A).toCotangent (y j)) := by
    simp only [hyb]
    exact b.linearIndependent.map' (rlrImage I).subtype (Submodule.ker_subtype _)
  have hT := rlr_quotient_aux (fun j => (y j : A)) fun j => (y j).2
  have h12 := hT.out 1 2
  have h23 := hT.out 2 3
  refine ⟨_, fun j => (y j : A), ?_, h23.mp hli⟩
  obtain ⟨hB, hd⟩ := h12.mpr hli
  have hle : Ideal.span (Set.range fun j => (y j : A)) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hy j
  have hdom := rlr_domain (A ⧸ Ideal.span (Set.range fun j => (y j : A)))
  refine le_antisymm hle fun a ha => ?_
  by_contra hna
  let q := Ideal.Quotient.mk (Ideal.span (Set.range fun j => (y j : A)))
  have h0 : q a ∈ nonZeroDivisors (A ⧸ Ideal.span (Set.range fun j => (y j : A))) :=
    mem_nonZeroDivisors_of_ne_zero fun h => hna (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor h0
  let f : ((A ⧸ Ideal.span (Set.range fun j => (y j : A))) ⧸ Ideal.span {q a}) →+* A ⧸ I :=
    Ideal.Quotient.lift _ (Ideal.Quotient.factor hle) (by
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [map_mul]
      have : Ideal.Quotient.factor hle (q a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [this, mul_zero])
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ (q c), rfl⟩
  have h2 := ringKrullDim_le_of_surjective f hf
  have h3 := rlr_edim_quot I
  have h4 := (add_le_add_left h2 1).trans h1
  rw [rlr_dim_eq A, rlr_dim_eq (A ⧸ Ideal.span (Set.range fun j => (y j : A)))] at hd
  rw [rlr_dim_eq (A ⧸ I), rlr_dim_eq (A ⧸ Ideal.span (Set.range fun j => (y j : A)))] at h4
  have h5 : rlrEdim (A ⧸ Ideal.span (Set.range fun j => (y j : A))) +
    Module.finrank (IsLocalRing.ResidueField A) (rlrImage I) = rlrEdim A := by exact_mod_cast hd
  have h6 : rlrEdim (A ⧸ I) + 1 ≤ rlrEdim (A ⧸ Ideal.span (Set.range fun j => (y j : A))) := by
    exact_mod_cast h4
  omega

/-- Let `A` be a regular local ring and `f ∈ m` nonzero. Then `A/(f)` is regular if and only if
`f ∉ m²`. -/
@[book "cor:rlr-hypersurface"]
theorem rlr_hypersurface {A : Type u} [CommRing A] [IsRegularLocalRing A] {f : A}
    (hf : f ∈ IsLocalRing.maximalIdeal A) (h0 : f ≠ 0) :
    IsRegularLocalRing (A ⧸ Ideal.span {f}) ↔ f ∉ IsLocalRing.maximalIdeal A ^ 2 := by
  refine ⟨fun hr hf2 => ?_, fun h => (rlr_quot_regular hf h).1⟩
  have hd := rlr_domain A
  obtain ⟨_, h1⟩ := (rlr_cut (A := A)).2 f hf
  have h2 := h1.2 hf2
  have h3 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h0)
  rw [rlr_dim_eq A, rlr_dim_eq (A ⧸ Ideal.span {f}), h2] at h3
  have h4 : rlrEdim A + 1 ≤ rlrEdim A := by exact_mod_cast h3
  omega

/-! ### Regularity and completion -/

private theorem rlr_completion_dim (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim (AdicCompletion (IsLocalRing.maximalIdeal A) A) = ringKrullDim A := by
  have hN := acmp_noetherian A (IsLocalRing.maximalIdeal A)
  have h1 := AdicCompletion.maximalIdeal_eq_map (R := A)
  have hlo : (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A)).LiesOver
      (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap
      (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A))).symm⟩
  have h2 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (IsLocalRing.maximalIdeal A)
    (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A))
  rw [← h1, Ideal.map_quotient_self] at h2
  have h3 : Nontrivial (AdicCompletion (IsLocalRing.maximalIdeal A) A ⧸
      IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A)) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [Ideal.height_bot, add_zero] at h2
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h2,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

/-- Let `(A, m, k)` be a Noetherian local ring with `m`-adic completion `Â`. Then `A` is regular if
and only if `Â` is regular. In that case a regular system of parameters of `A` is also one of `Â`.

In Lean: `Â` is `AdicCompletion m A`. -/
@[book "prop:rlr-completion"]
theorem rlr_completion (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    (IsRegularLocalRing A ↔
      IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A)) ∧
    ∀ (_ : IsRegularLocalRing A)
      (_ : IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A))
      (d : ℕ) (x : Fin d → A), RlrParameters x →
        RlrParameters fun i =>
          algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A) (x i) := by
  have hN := acmp_noetherian A (IsLocalRing.maximalIdeal A)
  refine ⟨?_, ?_⟩
  · rw [isRegularLocalRing_iff, isRegularLocalRing_iff, rlr_completion_dim,
      AdicCompletion.spanFinrank_maximalIdeal_eq]
  · rintro _ _ d x ⟨h1, h2⟩
    refine ⟨(rlr_completion_dim A).trans h1, ?_⟩
    rw [AdicCompletion.maximalIdeal_eq_map, ← h2, Ideal.map_span, ← Set.range_comp]
    rfl

open MvPolynomial

/-! ### Section 11.7: the Jacobian criterion -/

section Jacobian

variable {k : Type u} [Field k] {n m : ℕ}

/-- The ideal `(x_1 - a_1, ..., x_n - a_n)` of the polynomial ring, for a point `a`. -/
noncomputable abbrev rlrPoint (a : Fin n → k) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun j => X j - C (a j))

/-- The Jacobian matrix `J(a)` of the polynomials `f_1, ..., f_m` at the point `a`, with the entry
`(∂f_i/∂x_j)(a)` in row `i` and column `j`. -/
noncomputable def rlrJacobian (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k) :
    Matrix (Fin m) (Fin n) k :=
  Matrix.of fun i j => eval a (pderiv j (f i))

/-- The gradient of a polynomial at a point. -/
noncomputable def rlrGrad (a : Fin n → k) : MvPolynomial (Fin n) k →ₗ[k] (Fin n → k) where
  toFun f := fun j => eval a (pderiv j f)
  map_add' f g := by
    ext j
    simp
  map_smul' c f := by
    ext j
    simp

private theorem rlr_grad_mul (a : Fin n → k) (f g : MvPolynomial (Fin n) k) :
    rlrGrad a (f * g) = eval a g • rlrGrad a f + eval a f • rlrGrad a g := by
  ext j
  simp only [rlrGrad, LinearMap.coe_mk, AddHom.coe_mk, pderiv_mul, map_add, map_mul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem rlr_grad_X (a : Fin n → k) (i : Fin n) :
    rlrGrad a (X i - C (a i)) = Pi.single i 1 := by
  classical
  ext j
  change eval a (pderiv j (X i - C (a i))) = _
  rw [map_sub, pderiv_C, pderiv_X, sub_zero]
  by_cases h : i = j
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), map_zero]

private theorem rlr_eval_point (a : Fin n → k) {f : MvPolynomial (Fin n) k} (hf : f ∈ rlrPoint a) :
    eval a f = 0 := by
  have h : rlrPoint a ≤ RingHom.ker (eval a) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp
  exact h hf

/-- The first terms of the Taylor expansion of `f` at `a`. -/
theorem rlr_taylor (a : Fin n → k) (f : MvPolynomial (Fin n) k) :
    f - C (eval a f) - ∑ j, C (rlrGrad a f j) * (X j - C (a j)) ∈ rlrPoint a ^ 2 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : rlrGrad a (C c) = 0 := by
      ext j
      simp [rlrGrad]
    simp [h]
  | add p q hp hq =>
    have h : p + q - C (eval a (p + q)) - ∑ j, C (rlrGrad a (p + q) j) * (X j - C (a j)) =
        (p - C (eval a p) - ∑ j, C (rlrGrad a p j) * (X j - C (a j))) +
          (q - C (eval a q) - ∑ j, C (rlrGrad a q j) * (X j - C (a j))) := by
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    rw [h]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have h1 : rlrGrad a (p * X i) = a i • rlrGrad a p + eval a p • Pi.single i 1 := by
      have h2 : (X i : MvPolynomial (Fin n) k) = (X i - C (a i)) + C (a i) := by ring
      have h3 : rlrGrad a (C (a i)) = 0 := by
        ext j
        simp [rlrGrad]
      rw [rlr_grad_mul, eval_X, h2, map_add, rlr_grad_X, h3, add_zero]
    have h2 : ∑ j, C (rlrGrad a (p * X i) j) * (X j - C (a j)) =
        C (a i) * ∑ j, C (rlrGrad a p j) * (X j - C (a j)) + C (eval a p) * (X i - C (a i)) := by
      rw [h1, Finset.mul_sum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul,
        Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · exact fun h => absurd (Finset.mem_univ i) h
    have h3 : p * X i - C (eval a (p * X i)) - ∑ j, C (rlrGrad a (p * X i) j) * (X j - C (a j)) =
        (p - C (eval a p) - ∑ j, C (rlrGrad a p j) * (X j - C (a j))) * X i +
          (∑ j, C (rlrGrad a p j) * (X j - C (a j))) * (X i - C (a i)) := by
      rw [h2, map_mul, eval_X, map_mul]
      ring
    rw [h3]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    refine Ideal.mul_mem_mul (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_) ?_
    · exact Ideal.subset_span ⟨j, rfl⟩
    · exact Ideal.subset_span ⟨i, rfl⟩

private theorem rlr_mem_point (a : Fin n → k) {f : MvPolynomial (Fin n) k} :
    f ∈ rlrPoint a ↔ eval a f = 0 := by
  refine ⟨rlr_eval_point a, fun h => ?_⟩
  have h1 := Ideal.pow_le_self two_ne_zero (rlr_taylor a f)
  rw [h, map_zero, sub_zero] at h1
  rw [← sub_add_cancel f (∑ j, C (rlrGrad a f j) * (X j - C (a j)))]
  exact Ideal.add_mem _ h1 (Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

private theorem rlr_mem_point_sq
    (a : Fin n → k) {f : MvPolynomial (Fin n) k} (hf : f ∈ rlrPoint a) :
    f ∈ rlrPoint a ^ 2 ↔ rlrGrad a f = 0 := by
  constructor
  · intro h
    rw [pow_two] at h
    refine Submodule.mul_induction_on h (fun p hp q hq => ?_) fun p q hp hq => ?_
    · rw [rlr_grad_mul, rlr_eval_point a hp, rlr_eval_point a hq, zero_smul, zero_smul, add_zero]
    · rw [map_add, hp, hq, add_zero]
  · intro h
    have h1 := rlr_taylor a f
    rw [h, rlr_eval_point a hf] at h1
    simpa using h1

private theorem rlr_point_maximal (a : Fin n → k) : (rlrPoint a).IsMaximal := by
  have h : rlrPoint a = RingHom.ker (eval a) := by
    ext f
    exact rlr_mem_point a
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective (eval a) fun c => ⟨C c, eval_C c⟩

/-- The image of `(x_1 - a_1, ..., x_n - a_n)` in the quotient `P/I`. If `a` is a common zero of the
elements of `I`, these are the classes of the polynomials that vanish at `a`. -/
noncomputable abbrev rlrPointIdeal (I : Ideal (MvPolynomial (Fin n) k)) (a : Fin n → k) :
    Ideal (MvPolynomial (Fin n) k ⧸ I) :=
  (rlrPoint a).map (Ideal.Quotient.mk I)

private theorem rlr_pointIdeal_maximal {I : Ideal (MvPolynomial (Fin n) k)} {a : Fin n → k}
    (hI : ∀ f ∈ I, eval a f = 0) : (rlrPointIdeal I a).IsMaximal := by
  have := rlr_point_maximal a
  have h : RingHom.ker (Ideal.Quotient.mk I) ≤ rlrPoint a := by
    rw [Ideal.mk_ker]
    exact fun f hf => (rlr_mem_point a).mpr (hI f hf)
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective h

private theorem rlr_mem_pointIdeal {I : Ideal (MvPolynomial (Fin n) k)} {a : Fin n → k}
    (hI : ∀ f ∈ I, eval a f = 0) (f : MvPolynomial (Fin n) k) :
    Ideal.Quotient.mk I f ∈ rlrPointIdeal I a ↔ eval a f = 0 := by
  have h : I ≤ rlrPoint a := fun f hf => (rlr_mem_point a).mpr (hI f hf)
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, sup_eq_left.mpr h, rlr_mem_point]

private theorem rlr_grad_span (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ha : ∀ i, eval a (f i) = 0) (g : MvPolynomial (Fin n) k) (hg : g ∈ rlrPoint a) :
    g ∈ rlrPoint a ^ 2 ⊔ Ideal.span (Set.range f) ↔
      rlrGrad a g ∈ Submodule.span k (Set.range (rlrJacobian f a).row) := by
  have hrow : ∀ i, (rlrJacobian f a).row i = rlrGrad a (f i) := fun i => rfl
  have hfN : ∀ i, f i ∈ rlrPoint a := fun i => (rlr_mem_point a).mpr (ha i)
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
    rw [map_add, (rlr_mem_point_sq a (Ideal.pow_le_self two_ne_zero hu)).mp hu, zero_add, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_eq_mul, rlr_grad_mul, ha i, zero_smul, zero_add, ← hrow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
    have h1 : ∑ i, C (c i) * f i ∈ Ideal.span (Set.range f) :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h2 : g - ∑ i, C (c i) * f i ∈ rlrPoint a := Ideal.sub_mem _ hg
      (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hfN i))
    have h3 : g - ∑ i, C (c i) * f i ∈ rlrPoint a ^ 2 := by
      rw [rlr_mem_point_sq a h2, map_sub, sub_eq_zero, map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrow, ← smul_eq_C_mul, map_smul]
    rw [← sub_add_cancel g (∑ i, C (c i) * f i)]
    exact Submodule.add_mem_sup h3 h1

private theorem rlr_edim_rank (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ha : ∀ i, eval a (f i) = 0) (M : Ideal (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)))
    [hMp : M.IsMaximal] (hM : M = rlrPointIdeal (Ideal.span (Set.range f)) a) :
    rlrEdim (Localization.AtPrime M) + (rlrJacobian f a).rank = n := by
  let P := MvPolynomial (Fin n) k
  let A := Localization.AtPrime M
  let mA := IsLocalRing.maximalIdeal A
  have hmem : ∀ g : P, g ∈ rlrPoint a → algebraMap P A g ∈ mA := by
    intro g hg
    rw [IsScalarTower.algebraMap_apply P (P ⧸ Ideal.span (Set.range f)) A]
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A M _).mpr ?_
    rw [hM]
    exact Ideal.mem_map_of_mem _ hg
  let ψ : (rlrPoint a).restrictScalars k →ₗ[k] mA.Cotangent :=
    { toFun := fun g => mA.toCotangent ⟨algebraMap P A g, hmem _ g.2⟩
      map_add' := fun g h => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (map_add _ _ _))
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
        exact congrArg _ (Subtype.ext (map_smul (IsScalarTower.toAlgHom k P A) c (g : P))) }
  have hsurj : ∀ (e : ℕ) (y : A), ∃ g : P, y - algebraMap P A g ∈ mA ^ e := by
    intro e y
    obtain ⟨b, hb⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow M A e).surjective
      (Ideal.Quotient.mk _ y)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] at hb
    exact ⟨g, Ideal.Quotient.eq.mp hb.symm⟩
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨y, rfl⟩ := mA.toCotangent_surjective y
    obtain ⟨g, hg⟩ := hsurj 2 (y : A)
    have h1 : algebraMap P A g ∈ mA := by
      have h2 := Ideal.sub_mem _ y.2 (Ideal.pow_le_self two_ne_zero hg)
      rwa [sub_sub_cancel] at h2
    rw [IsScalarTower.algebraMap_apply P (P ⧸ Ideal.span (Set.range f)) A,
      IsLocalization.AtPrime.to_map_mem_maximal_iff A M, hM] at h1
    have h2 := (rlr_mem_pointIdeal (I := Ideal.span (Set.range f)) (a := a) (by
      intro p hp
      refine rlr_eval_point a (Ideal.span_le.mpr ?_ hp)
      rintro _ ⟨i, rfl⟩
      exact (rlr_mem_point a).mpr (ha i)) g).mp h1
    refine ⟨⟨g, (rlr_mem_point a).mpr h2⟩, ?_⟩
    refine (mA.toCotangent_eq.mpr ?_).symm
    exact hg
  have hkerψ : ∀ g : (rlrPoint a).restrictScalars k, ψ g = 0 ↔
      rlrGrad a (g : P) ∈ Submodule.span k (Set.range (rlrJacobian f a).row) := by
    intro g
    rw [← rlr_grad_span f a ha g g.2]
    refine (mA.toCotangent_eq_zero _).trans ?_
    have h1 : (algebraMap P A (g : P) ∈ mA ^ 2) ↔
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) (g : P)) ∈ M ^ 2 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
        ← (IsLocalization.AtPrime.equivQuotMaximalIdealPow M A 2).map_eq_zero_iff]
      have h2 := IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk M A 2
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) (g : P))
      exact iff_of_eq (congrArg (· = 0) h2.symm)
    refine h1.trans ?_
    rw [hM, ← Ideal.map_pow, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  let R := Submodule.span k (Set.range (rlrJacobian f a).row)
  let q : (rlrPoint a).restrictScalars k →ₗ[k] (Fin n → k) ⧸ R :=
    R.mkQ ∘ₗ (rlrGrad a).domRestrict _
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨y, rfl⟩ := R.mkQ_surjective y
    refine ⟨⟨∑ j, C (y j) * (X j - C (a j)), Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩, ?_⟩
    refine congrArg R.mkQ ?_
    change rlrGrad a (∑ j, C (y j) * (X j - C (a j))) = y
    rw [map_sum]
    simp only [← smul_eq_C_mul, map_smul, rlr_grad_X]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hker : LinearMap.ker ψ = LinearMap.ker q := by
    ext g
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hkerψ]
    exact (Submodule.Quotient.mk_eq_zero R).symm
  let e₁ : mA.Cotangent ≃ₗ[k] _ := (ψ.quotKerEquivOfSurjective hψ).symm
  let e₂ := Submodule.quotEquivOfEq _ _ hker
  let e₃ := q.quotKerEquivOfSurjective hq
  let e : mA.Cotangent ≃ₗ[k] (Fin n → k) ⧸ R := e₁.trans (e₂.trans e₃)
  have hfin : Module.Finite k mA.Cotangent := Module.Finite.equiv e.symm
  have hk : Function.Surjective (algebraMap k (IsLocalRing.ResidueField A)) := by
    intro y
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨g, hg⟩ := hsurj 1 y
    rw [pow_one] at hg
    refine ⟨eval a g, ?_⟩
    rw [IsScalarTower.algebraMap_apply k A (IsLocalRing.ResidueField A)]
    refine Ideal.Quotient.eq.mpr ?_
    have h1 : algebraMap P A (g - C (eval a g)) ∈ mA := hmem _ ((rlr_mem_point a).mpr (by simp))
    rw [map_sub] at h1
    have h2 : algebraMap P A (C (eval a g)) = algebraMap k A (eval a g) :=
      (IsScalarTower.algebraMap_apply k P A _).symm
    rw [h2] at h1
    have h3 := Ideal.neg_mem_iff _ |>.mpr (Ideal.add_mem _ hg h1)
    rwa [show -(y - algebraMap P A g + (algebraMap P A g - algebraMap k A (eval a g))) =
      algebraMap k A (eval a g) - y by ring] at h3
  have hNA : IsNoetherianRing A := IsLocalization.isNoetherianRing M.primeCompl A inferInstance
  have hlen : (rlrEdim A : ℕ∞) = Module.finrank k mA.Cotangent := by
    rw [← Module.length_eq_finrank k mA.Cotangent]
    have _ : IsScalarTower k (IsLocalRing.ResidueField A) (RlrCotangent A) := by
      refine .of_algebraMap_smul fun c v => ?_
      rw [IsScalarTower.algebraMap_apply k A (IsLocalRing.ResidueField A), algebraMap_smul]
      exact algebraMap_smul A c v
    have h1 := Module.length_eq_of_surjective (S := k) (R := IsLocalRing.ResidueField A)
      (M := RlrCotangent A) hk
    refine Eq.trans ?_ h1.symm
    exact (Module.length_eq_finrank _ _).symm
  have h1 : rlrEdim A = Module.finrank k mA.Cotangent := by exact_mod_cast hlen
  have h2 := Submodule.finrank_quotient_add_finrank R
  rw [Module.finrank_fin_fun] at h2
  rw [Matrix.rank_eq_finrank_span_row]
  change rlrEdim A + _ = n
  rw [h1, e.finrank_eq]
  exact h2

/-- Let `k` be any field, `P = k[x_1, ..., x_n]`, `I = (f_1, ..., f_m)` an ideal of `P`, and
`a ∈ k^n` a common zero of the `f_i`. Let `m_a = (x_1 - a_1, ..., x_n - a_n)` and `A = (P/I)_{m_a}`.
Then `edim A = n - rank J(a)`.

In Lean: `m_a` is the image `rlrPointIdeal I a` of this ideal in `P/I`, and part of the claim is
that it is a prime. The formula is written as `edim A + rank J(a) = n`. -/
@[book "lem:rlr-rank"]
theorem rlr_rank (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (ha : ∀ i, eval a (f i) = 0) :
    ∃ _ : (rlrPointIdeal (Ideal.span (Set.range f)) a).IsPrime,
      rlrEdim (Localization.AtPrime (rlrPointIdeal (Ideal.span (Set.range f)) a)) +
        (rlrJacobian f a).rank = n := by
  have hI : ∀ g ∈ Ideal.span (Set.range f), eval a g = 0 := by
    intro g hg
    refine rlr_eval_point a (Ideal.span_le.mpr ?_ hg)
    rintro _ ⟨i, rfl⟩
    exact (rlr_mem_point a).mpr (ha i)
  have hm := rlr_pointIdeal_maximal hI
  exact ⟨hm.isPrime, rlr_edim_rank f a ha _ rfl⟩

private theorem rlr_linear_part (f : MvPolynomial (Fin n) k) :
    homogeneousComponent 1 f = ∑ j, rlrGrad 0 f j • X j := by
  classical
  have h1 : ∀ j, rlrGrad 0 f j = f.coeff (Finsupp.single j 1) := by
    intro j
    change eval 0 (pderiv j f) = _
    rw [eval_zero]
    have h := coeff_pderiv (i := j) f 0
    rw [zero_add] at h
    refine h.trans ?_
    simp
  ext d
  rw [coeff_homogeneousComponent]
  have h2 : (∑ j, rlrGrad 0 f j • (X j : MvPolynomial (Fin n) k)).coeff d =
      ∑ j, if Finsupp.single j 1 = d then f.coeff (Finsupp.single j 1) else 0 := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_smul, coeff_X, h1, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [h2]
  by_cases hd : d.degree = 1
  · obtain ⟨j, rfl⟩ : ∃ j, d = Finsupp.single j 1 := by
      have h3 : d ≠ 0 := by
        rintro rfl
        simp at hd
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h3
      have h4 : Finsupp.single j 1 ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
      have h5 := congrArg Finsupp.degree (tsub_add_cancel_of_le h4)
      rw [map_add, Finsupp.degree_single, hd, Nat.add_eq_right, Finsupp.degree_eq_zero_iff] at h5
      have h6 := tsub_add_cancel_of_le h4
      rw [h5, zero_add] at h6
      exact ⟨j, h6.symm⟩
    rw [ite_eq_left hd, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact ite_eq_right fun h => hij (Finsupp.single_left_injective one_ne_zero h)
    · exact fun h => absurd (Finset.mem_univ j) h
  · rw [ite_eq_right hd]
    refine (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hd ?_).symm
    rw [← h, Finsupp.degree_single]

/-- Let `I = (f_1, ..., f_m)` be an ideal of `P = k[x_1, ..., x_n]` with `f_i(0) = 0` for all `i`.
Let `A` be the localization of `P/I` at the maximal ideal `(x_1, ..., x_n)`. Then `edim A = n - r`,
where `r` is the dimension of the span of the linear parts of `f_1, ..., f_m`.

In Lean: part of the claim is that the image of `(x_1, ..., x_n)` in `P/I` is a prime. The formula
is written as `edim A + r = n`. The linear part of `f` is `homogeneousComponent 1 f`. -/
@[book "lem:rlr-linear"]
theorem rlr_linear (f : Fin m → MvPolynomial (Fin n) k) (hf : ∀ i, eval 0 (f i) = 0) :
    ∃ _ : ((Ideal.span (Set.range X)).map (Ideal.Quotient.mk (Ideal.span (Set.range f)))).IsPrime,
      rlrEdim (Localization.AtPrime
          ((Ideal.span (Set.range X)).map (Ideal.Quotient.mk (Ideal.span (Set.range f))))) +
        Module.finrank k (Submodule.span k (Set.range fun i => homogeneousComponent 1 (f i))) =
          n := by
  have h0 : rlrPoint (0 : Fin n → k) = Ideal.span (Set.range X) := by
    refine congrArg (fun g : Fin n → MvPolynomial (Fin n) k => Ideal.span (Set.range g)) ?_
    ext1 j
    simp
  have h1 := rlr_rank f 0 hf
  rw [rlrPointIdeal, h0, Matrix.rank_eq_finrank_span_row] at h1
  obtain ⟨hp, h1⟩ := h1
  refine ⟨hp, ?_⟩
  let L : (Fin n → k) →ₗ[k] MvPolynomial (Fin n) k :=
    Fintype.linearCombination k (X : Fin n → MvPolynomial (Fin n) k)
  have hL : Function.Injective L := by
    have h2 : LinearIndependent k (X : Fin n → MvPolynomial (Fin n) k) := linearIndependent_X _ _
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp h2
  have h2 : (Submodule.span k (Set.range (rlrJacobian f 0).row)).map L =
      Submodule.span k (Set.range fun i => homogeneousComponent 1 (f i)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun g : Fin m → MvPolynomial (Fin n) k => Submodule.span k (Set.range g)) ?_
    ext1 i
    rw [rlr_linear_part]
    rfl
  rw [← h2, ← (Submodule.equivMapOfInjective L hL _).finrank_eq]
  exact h1

end Jacobian

section JacobianCriterion

variable {k : Type u} [Field k] {n m : ℕ}

private theorem rlr_edim_rank' (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k)
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : Ideal.span (Set.range f) = I)
    (ha : ∀ i, eval a (f i) = 0) (h : (rlrPointIdeal I a).IsPrime) :
    rlrEdim (Localization.AtPrime (rlrPointIdeal I a)) + (rlrJacobian f a).rank = n := by
  subst hI
  exact (rlr_rank f a ha).choose_spec

/-- The variety `X` is regular at the point `a` of `X`: the local ring of `X` at `a`, which is the
localization of `k[X]` at the ideal `m_a` of the functions that vanish at `a`, is a regular local
ring. If this does not hold, then `X` is singular at `a`. The ideal `m_a` is written as the image of
`(x_1 - a_1, ..., x_n - a_n)`, and it is prime for each `a` in `X`. -/
def RlrRegularAt (X : Set (Fin n → k)) (a : Fin n → k) : Prop :=
  ∃ _ : (rlrPointIdeal (vanishingIdeal k X) a).IsPrime,
    RlrRegularLocal (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a))

private theorem rlr_local_dim [IsAlgClosed k] {X : Set (Fin n → k)} (hX : NlstIrreducible X) {d : ℕ}
    (hd : prspDim (nlstCoordinateRing X) = d) (M : Ideal (nlstCoordinateRing X))
    [hM : M.IsMaximal] : ringKrullDim (Localization.AtPrime M) = d := by
  have hp : (vanishingIdeal k X).IsPrime := (nlst_varieties.2.2.2.1 X hX.1).mp hX
  have h1 := (nlst_catenary (k := k) (nlstCoordinateRing X)).1 ⟨M, hM.isPrime⟩
  have h2 : prspDim (nlstCoordinateRing X ⧸ M) = 0 := by
    let _ := Ideal.Quotient.field M
    exact ringKrullDim_eq_zero_of_field _
  rw [hd] at h1
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)]
  have h3 := (prsp_height_eq (⟨M, hM.isPrime⟩ : PrimeSpectrum (nlstCoordinateRing X))).2
  rw [h3] at h1
  change ((M.height : ℕ∞) : WithBot ℕ∞) + prspDim (nlstCoordinateRing X ⧸ M) = d at h1
  rwa [h2, add_zero] at h1

/-- **Jacobian criterion.** Let `k` be an algebraically closed field and `X ⊆ k^n` an irreducible
affine variety of dimension `d`. Let `f_1, ..., f_m` generate the ideal `I(X)`. Then for every
`a ∈ X` the rank of `J(a)` is at most `n - d`, and `X` is regular at `a` if and only if the rank of
`J(a)` is `n - d`.

In Lean: the dimension of `X` is the Krull dimension of the coordinate ring. The statement also says
`d ≤ n`, so that `n - d` is not a truncated difference. -/
@[book "thm:rlr-jacobian"]
theorem rlr_jacobian [IsAlgClosed k] {X : Set (Fin n → k)} (hX : NlstIrreducible X) {d : ℕ}
    (hd : prspDim (nlstCoordinateRing X) = d) (f : Fin m → MvPolynomial (Fin n) k)
    (hf : Ideal.span (Set.range f) = vanishingIdeal k X) :
    d ≤ n ∧ ∀ a ∈ X, (rlrJacobian f a).rank ≤ n - d ∧
      (RlrRegularAt X a ↔ (rlrJacobian f a).rank = n - d) := by
  have h : ∀ a ∈ X, d + (rlrJacobian f a).rank ≤ n ∧
      (RlrRegularAt X a ↔ d + (rlrJacobian f a).rank = n) := by
    intro a ha
    have h1 : ∀ g ∈ vanishingIdeal k X, eval a g = 0 := by
      intro g hg
      have h2 := mem_vanishingIdeal_iff.mp hg a ha
      rwa [aeval_eq_eval] at h2
    have hm := rlr_pointIdeal_maximal h1
    have h2 := rlr_edim_rank' f a _ hf
      (fun i => h1 _ (by rw [← hf]; exact Ideal.subset_span ⟨i, rfl⟩)) hm.isPrime
    have h3 := rlr_local_dim hX hd (rlrPointIdeal (vanishingIdeal k X) a)
    have h4 := rlr_dim_le (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a))
    have h5 := rlr_regular_iff (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a))
    have h6 : RlrRegularAt X a ↔
        RlrRegularLocal (Localization.AtPrime (rlrPointIdeal (vanishingIdeal k X) a)) :=
      ⟨fun h => h.choose_spec, fun h => ⟨hm.isPrime, h⟩⟩
    rw [h6, h5, h3]
    rw [h3] at h4
    norm_cast at h4 ⊢
    omega
  obtain ⟨b, hb⟩ := hX.2.1
  have hdn := (h b hb).1
  refine ⟨by omega, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := h a ha
  rw [h2]
  omega

private theorem rlr_rank_rows {l : ℕ} (A : Matrix (Fin m) (Fin l) k) {s : ℕ} (hs : s ≤ A.rank) :
    ∃ r : Fin s ↪ Fin m, LinearIndependent k (fun i => A.row (r i)) := by
  obtain ⟨κ, b, hb, h1, h2⟩ := exists_linearIndependent' k A.row
  have h3 : Finite κ := Finite.of_injective b hb
  let _ := Fintype.ofFinite κ
  have h4 : A.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row, ← h1, finrank_span_eq_card h2]
  rw [h4] at hs
  obtain ⟨e⟩ : Nonempty (Fin s ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  exact ⟨e.trans ⟨b, hb⟩, h2.comp e e.injective⟩

private theorem rlr_rank_minor (A : Matrix (Fin m) (Fin n) k) (s : ℕ) :
    s ≤ A.rank ↔ ∃ (r : Fin s ↪ Fin m) (c : Fin s ↪ Fin n), (A.submatrix r c).det ≠ 0 := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := rlr_rank_rows A hs
    have h1 : (A.submatrix r id).transpose.rank = s := by
      rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
      exact (finrank_span_eq_card hr).trans (Fintype.card_fin s)
    obtain ⟨c, hc⟩ := rlr_rank_rows _ h1.ge
    refine ⟨r, c, ?_⟩
    have h2 : IsUnit (A.submatrix r c).transpose := Matrix.linearIndependent_row_iff_isUnit.mp hc
    have h3 := (Matrix.isUnit_iff_isUnit_det _).mp h2
    rw [Matrix.det_transpose] at h3
    exact h3.ne_zero
  · rintro ⟨r, c, h⟩
    have h1 : IsUnit (A.submatrix r c) := (Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit
    have h2 := Matrix.rank_of_isUnit _ h1
    rw [Fintype.card_fin] at h2
    rw [← h2]
    exact Matrix.rank_submatrix_le A r c

/-- Let `X ⊆ k^n` be as in the Jacobian criterion. The points where `X` is singular form a closed
subset of `X`. It is the zero set of `f_1, ..., f_m` and of all minors of size `n - d` of the matrix
`(∂f_i/∂x_j)`. These are the determinants of its submatrices with `n - d` rows and `n - d` columns.

In Lean: a submatrix is given by injective maps `r` and `c` that list the chosen rows and columns.
An order of the list changes the determinant by a sign only, so the zero set is the same. -/
@[book "cor:rlr-singular-locus"]
theorem rlr_singular_locus [IsAlgClosed k] {X : Set (Fin n → k)} (hX : NlstIrreducible X) {d : ℕ}
    (hd : prspDim (nlstCoordinateRing X) = d) (f : Fin m → MvPolynomial (Fin n) k)
    (hf : Ideal.span (Set.range f) = vanishingIdeal k X) :
    {a ∈ X | ¬ RlrRegularAt X a} ⊆ X ∧ NlstVariety {a ∈ X | ¬ RlrRegularAt X a} ∧
      {a ∈ X | ¬ RlrRegularAt X a} = {a | (∀ i, eval a (f i) = 0) ∧
        ∀ (r : Fin (n - d) ↪ Fin m) (c : Fin (n - d) ↪ Fin n),
          eval a (((Matrix.of fun i j => pderiv j (f i)).submatrix r c).det) = 0} := by
  obtain ⟨-, h1⟩ := rlr_jacobian hX hd f hf
  have h2 : ∀ a, a ∈ X ↔ ∀ i, eval a (f i) = 0 := by
    intro a
    have h3 := (nlst_varieties.1 X hX.1).2
    constructor
    · intro ha i
      have h4 : f i ∈ vanishingIdeal k X := by
        rw [← hf]
        exact Ideal.subset_span ⟨i, rfl⟩
      have h5 := mem_vanishingIdeal_iff.mp h4 a ha
      rwa [aeval_eq_eval] at h5
    · intro ha
      rw [← h3, mem_zeroLocus_iff]
      intro p hp
      rw [aeval_eq_eval]
      rw [← hf] at hp
      refine rlr_eval_point a (Ideal.span_le.mpr ?_ hp)
      rintro _ ⟨i, rfl⟩
      exact (rlr_mem_point a).mpr (ha i)
  have h3 : ∀ (a : Fin n → k) (r : Fin (n - d) ↪ Fin m) (c : Fin (n - d) ↪ Fin n),
      eval a (((Matrix.of fun i j => pderiv j (f i)).submatrix r c).det) =
        ((rlrJacobian f a).submatrix r c).det := by
    intro a r c
    rw [RingHom.map_det]
    rfl
  have h4 : {a ∈ X | ¬ RlrRegularAt X a} = {a | (∀ i, eval a (f i) = 0) ∧
        ∀ (r : Fin (n - d) ↪ Fin m) (c : Fin (n - d) ↪ Fin n),
          eval a (((Matrix.of fun i j => pderiv j (f i)).submatrix r c).det) = 0} := by
    ext a
    refine Iff.trans (and_congr_right fun ha => ?_) (and_congr_left fun _ => h2 a)
    have h5 := rlr_rank_minor (rlrJacobian f a) (n - d)
    have h6 : (¬ RlrRegularAt X a) ↔ ¬ n - d ≤ (rlrJacobian f a).rank := by
      rw [(h1 a ha).2]
      have := (h1 a ha).1
      omega
    rw [h6, h5]
    push Not
    exact forall_congr' fun r => forall_congr' fun c => by rw [h3]
  refine ⟨fun a ha => ha.1, ?_, h4⟩
  rw [h4]
  refine ⟨Ideal.span (Set.range f ∪ Set.range fun s : (Fin (n - d) ↪ Fin m) × (Fin (n - d) ↪ Fin n)
    => ((Matrix.of fun i j => pderiv j (f i)).submatrix s.1 s.2).det), ?_⟩
  ext a
  rw [zeroLocus_span]
  simp only [aeval_eq_eval, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h5, h6⟩ p (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · exact h5 i
    · exact h6 s.1 s.2
  · intro h5
    exact ⟨fun i => h5 _ (.inl ⟨i, rfl⟩), fun r c => h5 _ (.inr ⟨(r, c), rfl⟩)⟩

end JacobianCriterion

/-! ### Section 11.5: the graded ring -/

section Forms

private theorem rlr_eval_mem {R : Type u} [CommRing R] {d s : ℕ} {x : Fin d → R} {I K : Ideal R}
    (hx : ∀ i, x i ∈ I) {H : MvPolynomial (Fin d) R} (hH : H.IsHomogeneous s)
    (hK : ∀ e, H.coeff e ∈ K) : eval x H ∈ K * I ^ s := by
  rw [eval_eq]
  refine Ideal.sum_mem _ fun e he => Ideal.mul_mem_mul (hK e) ?_
  have h1 : e.degree = s := by
    by_contra h
    exact (mem_support_iff.mp he) (hH.coeff_eq_zero h)
  rw [← h1, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

private theorem rlr_exists_form {R : Type u} [CommRing R] {d : ℕ} (x : Fin d → R) (s : ℕ) :
    ∀ y ∈ Ideal.span (Set.range x) ^ s,
      ∃ G : MvPolynomial (Fin d) R, G.IsHomogeneous s ∧ eval x G = y := by
  induction s with
  | zero => exact fun y _ => ⟨C y, isHomogeneous_C _ _, eval_C _⟩
  | succ s ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun p hp q hq => ?_) ?_
    · obtain ⟨G, hG, rfl⟩ := ih p hp
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hq
      refine ⟨G * ∑ i, C (c i) * X i, hG.mul ?_, ?_⟩
      · refine IsHomogeneous.sum _ _ _ fun i _ => ?_
        have h := (isHomogeneous_C (Fin d) (c i)).mul (isHomogeneous_X R i)
        rwa [zero_add] at h
      · simp [map_sum]
    · rintro _ _ ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', map_add _ _ _⟩

/-- Dividing a regular local ring by the first of its parameters. -/
theorem rlr_step {A : Type u} [CommRing A] [IsRegularLocalRing A] {d : ℕ} {x : Fin (d + 1) → A}
    (hx : RlrParameters x) :
    ∃ _ : IsRegularLocalRing (A ⧸ Ideal.span {x 0}),
      RlrParameters (fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) ∧
      (∀ a, Ideal.Quotient.mk (Ideal.span {x 0}) a ∈
        IsLocalRing.maximalIdeal (A ⧸ Ideal.span {x 0}) ↔ a ∈ IsLocalRing.maximalIdeal A) ∧
      IsLocalRing.maximalIdeal A =
        Ideal.span {x 0} ⊔ Ideal.span (Set.range fun i : Fin d => x i.succ) := by
  obtain ⟨hd, hx⟩ := hx
  have h1 : IsLocalRing.maximalIdeal A =
      Ideal.span {x 0} ⊔ Ideal.span (Set.range fun i : Fin d => x i.succ) := by
    rw [← hx, ← Ideal.span_union]
    refine congrArg _ ?_
    ext y
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Fin.exists_fin_succ]
    exact or_congr eq_comm Iff.rfl
  have h0 : x 0 ∈ IsLocalRing.maximalIdeal A := by
    rw [← hx]
    exact Ideal.subset_span ⟨0, rfl⟩
  have h2 : x 0 ∉ IsLocalRing.maximalIdeal A ^ 2 := by
    intro h2
    have h3 : IsLocalRing.maximalIdeal A ≤ Ideal.span (Set.range fun i : Fin d => x i.succ) := by
      refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
      rw [smul_eq_mul, ← pow_two]
      refine h1.le.trans (sup_le ?_ le_sup_left)
      exact ((Ideal.span_singleton_le_iff_mem _).mpr h2).trans le_sup_right
    have h4 : Ideal.span (Set.range fun i : Fin d => x i.succ) = IsLocalRing.maximalIdeal A :=
      le_antisymm (h1.symm ▸ le_sup_right) h3
    have h5 := rlr_edim_le _ h4
    have h6 := rlr_dim_eq A
    rw [hd] at h6
    have h7 : d + 1 = rlrEdim A := by exact_mod_cast h6
    omega
  obtain ⟨h3, h4⟩ := rlr_quot_regular h0 h2
  have h5 := rlr_comap_max (A := A) (B := A ⧸ Ideal.span {x 0}) Ideal.Quotient.mk_surjective
  rw [Ideal.Quotient.algebraMap_eq] at h5
  refine ⟨h3, ⟨?_, ?_⟩, ?_, h1⟩
  · rw [hd] at h4
    push_cast at h4
    exact ENat.WithBot.add_le_add_one_right_iff.mp h4.le |>.antisymm
      (ENat.WithBot.add_le_add_one_right_iff.mp h4.ge)
  · apply Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    rw [h5, h1]
    have h6 : (Ideal.span (Set.range fun i : Fin d => x i.succ)).map
        (Ideal.Quotient.mk (Ideal.span {x 0})) =
          Ideal.span (Set.range fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) :=
      by
        rw [Ideal.map_span, ← Set.range_comp]
        rfl
    rw [← h6, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_comm]
  · intro a
    rw [← h5]
    rfl

/-- Forms of degree `s` in regular parameters: if the value lies in `m^(s+1)`, then all
coefficients lie in `m`. This is the statement in dimension `d`. -/
def RlrForms (d : ℕ) : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A] (x : Fin d → A), RlrParameters x →
    ∀ (s : ℕ) (H : MvPolynomial (Fin d) A), H.IsHomogeneous s →
      eval x H ∈ IsLocalRing.maximalIdeal A ^ (s + 1) →
        ∀ e, H.coeff e ∈ IsLocalRing.maximalIdeal A

private theorem rlr_crux
    {d : ℕ} (IH : RlrForms.{u} d) {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {x : Fin (d + 1) → A} (hx : RlrParameters x) (s : ℕ) {y : A}
    (hy : x 0 * y ∈ IsLocalRing.maximalIdeal A ^ (s + 1)) :
    y ∈ IsLocalRing.maximalIdeal A ^ s := by
  obtain ⟨hB, hpar, hmem, hm⟩ := rlr_step hx
  have hdom := rlr_domain A
  let J : Ideal A := Ideal.span (Set.range fun i : Fin d => x i.succ)
  have hJm : J ≤ IsLocalRing.maximalIdeal A := hm.symm ▸ le_sup_right
  have hxm : ∀ i, x i ∈ IsLocalRing.maximalIdeal A := fun i => hx.2 ▸ Ideal.subset_span ⟨i, rfl⟩
  have step : ∀ (N : ℕ) (w : A), x 0 * w ∈ J ^ N → ∃ z ∈ J ^ N, x 0 * (w - z) ∈ J ^ (N + 1) := by
    intro N w hw
    obtain ⟨G, hG, hGw⟩ := rlr_exists_form _ N _ hw
    have h1 : ∀ e, G.coeff e ∈ IsLocalRing.maximalIdeal A := by
      intro e
      rw [← hmem]
      have h2 := IH _ _ hpar N (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) (hG.map _) (by
        have h3 := (eval₂_comp_left (Ideal.Quotient.mk (Ideal.span {x 0})) (RingHom.id A)
          (fun i : Fin d => x i.succ) G)
        have h4 : eval (fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ))
            (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) =
              Ideal.Quotient.mk (Ideal.span {x 0}) (eval (fun i : Fin d => x i.succ) G) := by
          rw [eval_map]
          exact h3.symm
        rw [h4, hGw, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))]
        exact Ideal.zero_mem _) e
      rwa [coeff_map] at h2
    have h2 : eval (fun i : Fin d => x i.succ) G ∈ IsLocalRing.maximalIdeal A * J ^ N :=
      rlr_eval_mem (fun i => Ideal.subset_span (Set.mem_range_self i)) hG h1
    rw [hGw, hm, Ideal.sup_mul, ← pow_succ'] at h2
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h2
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    refine ⟨z, hz, ?_⟩
    have h3 : x 0 * (w - z) = v := by
      rw [mul_sub, ← huv]
      ring
    rwa [h3]
  have h1 : ∃ z ∈ IsLocalRing.maximalIdeal A ^ s, x 0 * (y - z) ∈ J ^ (s + 1) := by
    have h2 : ∀ t : ℕ, IsLocalRing.maximalIdeal A ^ (t + 1) ≤
        Ideal.span {x 0} * IsLocalRing.maximalIdeal A ^ t ⊔ J ^ (t + 1) := by
      intro t
      induction t with
      | zero =>
        rw [zero_add, pow_one, pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
        exact hm.le
      | succ t ih =>
        rw [pow_succ' _ (t + 1)]
        nth_rewrite 1 [hm]
        rw [Ideal.sup_mul]
        refine sup_le le_sup_left ((Ideal.mul_mono_right ih).trans ?_)
        rw [Ideal.mul_sup, ← pow_succ' J (t + 1)]
        refine sup_le_sup_right ?_ _
        rw [mul_left_comm, pow_succ' _ t]
        exact Ideal.mul_mono_right (Ideal.mul_mono_left hJm)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (h2 s hy)
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    refine ⟨z, hz, ?_⟩
    have h3 : x 0 * (y - z) = v := by
      rw [mul_sub, ← huv]
      ring
    rwa [h3]
  have h2 : ∀ N : ℕ, ∃ z ∈ IsLocalRing.maximalIdeal A ^ s, x 0 * (y - z) ∈ J ^ (s + 1 + N) := by
    intro N
    induction N with
    | zero => exact h1
    | succ N ih =>
      obtain ⟨z, hz, h3⟩ := ih
      obtain ⟨z', hz', h4⟩ := step _ _ h3
      refine ⟨z + z', Ideal.add_mem _ hz ?_, ?_⟩
      · exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_right_mono hJm _ hz')
      · rw [← sub_sub]
        exact h4
  let K : Ideal A := Ideal.span {x 0} * IsLocalRing.maximalIdeal A ^ s
  have h3 : Ideal.Quotient.mk K (x 0 * y) = 0 := by
    have hK : K ≤ IsLocalRing.maximalIdeal A :=
      Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).mpr (hxm 0))
    have hloc := rlr_local_quot hK
    have h4 := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal (A ⧸ K))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    rw [← Submodule.mem_bot (R := A ⧸ K), ← h4, Submodule.mem_iInf]
    intro N
    obtain ⟨z, hz, h5⟩ := h2 N
    have h6 : Ideal.Quotient.mk K (x 0 * y) = Ideal.Quotient.mk K (x 0 * (y - z)) := by
      refine Ideal.Quotient.eq.mpr ?_
      rw [show x 0 * y - x 0 * (y - z) = x 0 * z by ring]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz
    rw [h6]
    have h7 : x 0 * (y - z) ∈ IsLocalRing.maximalIdeal A ^ N :=
      Ideal.pow_le_pow_right (by omega) (Ideal.pow_right_mono hJm _ h5)
    have h8 := Ideal.mem_map_of_mem (Ideal.Quotient.mk K) h7
    rw [Ideal.map_pow] at h8
    refine Ideal.pow_right_mono ?_ N h8
    rw [Ideal.map_le_iff_le_comap]
    exact (rlr_comap_max (A := A) (B := A ⧸ K) Ideal.Quotient.mk_surjective).ge
  obtain ⟨z, hz, h4⟩ := Ideal.mem_span_singleton_mul.mp (Ideal.Quotient.eq_zero_iff_mem.mp h3)
  have h5 : x 0 ≠ 0 := by
    intro h0
    have h7 := hpar.1
    have h8 := hx.1
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, ringKrullDim_eq_of_ringEquiv (.quotientBot A),
      h8] at h7
    have h10 : d + 1 = d := by exact_mod_cast h7
    omega
  rwa [← mul_left_cancel₀ h5 h4]

private theorem rlr_forms_zero {A : Type u} [CommRing A] {I : Ideal A} {d : ℕ} {x : Fin d → A}
    {H : MvPolynomial (Fin d) A} (hH : H.IsHomogeneous 0) (hev : eval x H ∈ I ^ (0 + 1))
    (e : Fin d →₀ ℕ) : H.coeff e ∈ I := by
  classical
  have h1 : H = C (H.coeff 0) := by
    rw [← mem_homogeneousSubmodule, homogeneousSubmodule_zero, Submodule.mem_one] at hH
    obtain ⟨c, rfl⟩ := hH
    rw [algebraMap_eq, coeff_zero_C]
  rw [h1, eval_C, zero_add, pow_one] at hev
  rw [h1, coeff_C]
  split_ifs
  · exact hev
  · exact Ideal.zero_mem _

private theorem rlr_forms : ∀ d : ℕ, RlrForms.{u} d := by
  intro d
  induction d with
  | zero =>
    intro A _ _ x hx s H hH hev e
    have h1 : e = 0 := Subsingleton.elim _ _
    subst h1
    cases s with
    | zero => exact rlr_forms_zero hH hev 0
    | succ s =>
      rw [hH.coeff_eq_zero (by simp)]
      exact Ideal.zero_mem _
  | succ d IH =>
    intro A _ _ x hx s
    obtain ⟨hB, hpar, hmem, hm⟩ := rlr_step hx
    have hxm : ∀ i, x i ∈ IsLocalRing.maximalIdeal A := fun i => hx.2 ▸ Ideal.subset_span ⟨i, rfl⟩
    induction s with
    | zero =>
      exact fun H hH hev => rlr_forms_zero hH hev
    | succ s ihs =>
      intro H hH hev
      let p := finSuccEquiv A d H
      let G := p.coeff 0
      let H' := (finSuccEquiv A d).symm p.divX
      have hG : G.IsHomogeneous (s + 1) :=
        hH.finSuccEquiv_coeff_isHomogeneous 0 (s + 1) (zero_add _)
      have hH'c : ∀ (i : ℕ) (e : Fin d →₀ ℕ), H'.coeff (e.cons i) = H.coeff (e.cons (i + 1)) := by
        intro i e
        rw [← finSuccEquiv_coeff_coeff, ← finSuccEquiv_coeff_coeff, AlgEquiv.apply_symm_apply,
          Polynomial.coeff_divX]
      have hdeg : ∀ (i : ℕ) (e : Fin d →₀ ℕ), (e.cons i).degree = i + e.degree := by
        intro i e
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
        simp
      have hH' : H'.IsHomogeneous s := by
        intro e he
        rw [← Finsupp.cons_tail e, hH'c] at he
        have h1 : (e.tail.cons (e 0 + 1)).degree = s + 1 := by
          by_contra h
          exact he (hH.coeff_eq_zero h)
        have h2 := hdeg (e 0) e.tail
        rw [Finsupp.cons_tail] at h2
        rw [hdeg] at h1
        have h3 : Finsupp.weight 1 e = e.degree :=
          (DFunLike.congr_fun Finsupp.degree_eq_weight_one e).symm
        rw [h3]
        omega
      have hevH : eval x H = x 0 * eval x H' + eval (fun i : Fin d => x i.succ) G := by
        have h1 : ∀ F, eval x F = Polynomial.eval (x 0) (Polynomial.map
            (eval fun i : Fin d => x i.succ) (finSuccEquiv A d F)) := by
          intro F
          rw [← eval_eq_eval_mv_eval']
          exact congrArg (fun v => eval v F) (Fin.cons_self_tail x).symm
        rw [h1 H, h1 H', AlgEquiv.apply_symm_apply]
        change Polynomial.eval (x 0) (Polynomial.map _ p) = _
        conv_lhs => rw [← Polynomial.divX_mul_X_add p]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_comm]
      have hGc : ∀ e, G.coeff e ∈ IsLocalRing.maximalIdeal A := by
        intro e
        rw [← hmem]
        have h2 := IH _ _ hpar (s + 1) (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) (hG.map _) (by
          have h3 := (eval₂_comp_left (Ideal.Quotient.mk (Ideal.span {x 0})) (RingHom.id A)
            (fun i : Fin d => x i.succ) G)
          have h4 : eval (fun i : Fin d => Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ))
              (map (Ideal.Quotient.mk (Ideal.span {x 0})) G) =
                Ideal.Quotient.mk (Ideal.span {x 0}) (eval x H) := by
            rw [eval_map, hevH, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), zero_add]
            exact h3.symm
          rw [h4]
          have h5 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {x 0})) hev
          rw [Ideal.map_pow] at h5
          refine Ideal.pow_right_mono ?_ _ h5
          rw [Ideal.map_le_iff_le_comap]
          exact fun a ha => (hmem a).mpr ha) e
        rwa [coeff_map] at h2
      have h1 : eval (fun i : Fin d => x i.succ) G ∈ IsLocalRing.maximalIdeal A ^ (s + 1 + 1) := by
        rw [pow_succ']
        exact rlr_eval_mem (fun i => hxm i.succ) hG hGc
      have h2 : x 0 * eval x H' ∈ IsLocalRing.maximalIdeal A ^ (s + 1 + 1) := by
        have h3 := Ideal.sub_mem _ hev h1
        rwa [hevH, add_sub_cancel_right] at h3
      have h3 := ihs H' hH' (rlr_crux IH hx _ h2)
      intro e
      rw [← Finsupp.cons_tail e]
      cases e 0 with
      | zero =>
        rw [← finSuccEquiv_coeff_coeff]
        exact hGc _
      | succ i =>
        rw [← hH'c]
        exact h3 _

end Forms

section GradedRing

variable {A : Type u} [CommRing A]

/-- The class of `a ∈ I^n` in the part `I^n / I^(n+1)` of the associated graded ring of `I`. -/
noncomputable def rlrClass (I : Ideal A) (n : ℕ) : ↥(I ^ n) →ₗ[A] acmpGraded I where
  toFun a := Ideal.Quotient.mk _ ⟨Polynomial.monomial n (a : A), reesAlgebra.monomial_mem.mpr a.2⟩
  map_add' a b := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add _ _ _))
  map_smul' c a := by
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) ((Ideal.Quotient.mkₐ A (I.map (algebraMap A
      (reesAlgebra I)))).toLinearMap.map_smul c ⟨Polynomial.monomial n (a : A),
        reesAlgebra.monomial_mem.mpr a.2⟩)
    exact (Polynomial.smul_monomial c n (a : A)).symm

/-- The part of degree `n` of the associated graded ring of `I`, a copy of `I^n / I^(n+1)`. -/
noncomputable def rlrPiece (I : Ideal A) (n : ℕ) : Submodule A (acmpGraded I) :=
  LinearMap.range (rlrClass I n)

private theorem rlr_class_eq_zero {I : Ideal A} {n : ℕ} {a : ↥(I ^ n)} (h : rlrClass I n a = 0) :
    (a : A) ∈ I ^ (n + 1) := by
  have h1 := (mem_map_algebraMap_reesAlgebra_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h) n
  rwa [Polynomial.coeff_monomial_same] at h1

private theorem rlr_rees_coeff
    {I : Ideal A} {d : ℕ} (x : Fin d → I) (H : MvPolynomial (Fin d) A) (n : ℕ) :
    ((aeval (fun i => (⟨Polynomial.monomial 1 (x i : A), reesAlgebra.monomial_mem.mpr (by
      rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I)) H : reesAlgebra I) : Polynomial A).coeff n =
      eval (fun i => (x i : A)) (homogeneousComponent n H) := by
  have h0 := comp_aeval_apply (fun i => (⟨Polynomial.monomial 1 (x i : A),
    reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I))
      (reesAlgebra I).val H
  refine (congrArg (fun p : Polynomial A => p.coeff n) h0).trans ?_
  induction H using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    have h1 : aeval (fun i => ((reesAlgebra I).val (⟨Polynomial.monomial 1 (x i : A),
        reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I)))
          (monomial e a) =
        Polynomial.monomial e.degree (a * e.prod fun i k => (x i : A) ^ k) := by
      rw [aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, mul_assoc]
      refine congrArg _ ?_
      rw [Finsupp.prod, Finsupp.prod, map_prod, Finsupp.degree_apply,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      change (Polynomial.monomial 1 (x i : A)) ^ e i = _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, mul_pow, Polynomial.C_pow]
    refine (congrArg (fun p : Polynomial A => p.coeff n) h1).trans ?_
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h : e.degree = n
    · rw [ite_eq_left h, ite_eq_left h.symm, eval_monomial]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]
  | add p q hp hq =>
    have hp' := hp (comp_aeval_apply _ _ p)
    have hq' := hq (comp_aeval_apply _ _ q)
    simp only [map_add, Polynomial.coeff_add] at hp' hq' ⊢
    rw [hp', hq']

/-- The map from the polynomial ring to the associated graded ring that sends `X_i` to the class
of `x_i`. -/
noncomputable def rlrToGraded {I : Ideal A} {d : ℕ} (x : Fin d → I) :
    MvPolynomial (Fin d) (A ⧸ I) →ₐ[A ⧸ I] acmpGraded I :=
  aeval fun i => rlrClass I 1 ⟨x i, by rw [pow_one]; exact (x i).2⟩

private theorem rlr_toGraded_map
    {I : Ideal A} {d : ℕ} (x : Fin d → I) (H : MvPolynomial (Fin d) A) :
    rlrToGraded x (map (Ideal.Quotient.mk I) H) = Ideal.Quotient.mk _
      (aeval (fun i => (⟨Polynomial.monomial 1 (x i : A), reesAlgebra.monomial_mem.mpr (by
        rw [pow_one]; exact (x i).2)⟩ : reesAlgebra I)) H) := by
  rw [rlrToGraded, ← Ideal.Quotient.algebraMap_eq, aeval_map_algebraMap]
  exact (comp_aeval_apply _ (Ideal.Quotient.mkₐ A (I.map (algebraMap A (reesAlgebra I)))) H).symm

private theorem rlr_toGraded_form
    {I : Ideal A} {d n : ℕ} (x : Fin d → I) {G : MvPolynomial (Fin d) A}
    (hG : G.IsHomogeneous n) (h : eval (fun i => (x i : A)) G ∈ I ^ n) :
    rlrToGraded x (map (Ideal.Quotient.mk I) G) =
      rlrClass I n ⟨eval (fun i => (x i : A)) G, h⟩ := by
  rw [rlr_toGraded_map]
  refine congrArg _ (Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)))
  rw [rlr_rees_coeff, homogeneousComponent_of_mem hG, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  by_cases hj : j = n
  · rw [ite_eq_left hj, ite_eq_left hj.symm]
  · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), map_zero]

private theorem rlr_form_mem {I : Ideal A} {d n : ℕ} (x : Fin d → I) {G : MvPolynomial (Fin d) A}
    (hG : G.IsHomogeneous n) : eval (fun i => (x i : A)) G ∈ I ^ n := by
  have h := rlr_eval_mem (K := ⊤) (fun i => (x i).2) hG fun _ => trivial
  rwa [Ideal.top_mul] at h

private theorem rlr_toGraded_surjective {I : Ideal A} {d : ℕ} (x : Fin d → I)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = I) :
    Function.Surjective (rlrToGraded x) := by
  have h1 : ∀ n (a : ↥(I ^ n)), rlrClass I n a ∈ (rlrToGraded x).range := by
    rintro n ⟨a, ha⟩
    obtain ⟨G, hG, rfl⟩ := rlr_exists_form (fun i => (x i : A)) n a (by rwa [hx])
    exact ⟨_, rlr_toGraded_form x hG ha⟩
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h2 := congrArg (Ideal.Quotient.mk (I.map (algebraMap A (reesAlgebra I))))
    (reesAlgebra.as_sum_support f)
  rw [map_sum] at h2
  have h3 : Ideal.Quotient.mk (I.map (algebraMap A (reesAlgebra I))) f ∈ (rlrToGraded x).range := by
    rw [h2]
    exact Subalgebra.sum_mem _ fun i _ => h1 i ⟨_, (mem_reesAlgebra_iff I _).mp f.2 i⟩
  exact h3

private theorem rlr_map_component {I : Ideal A} {d n : ℕ} (H : MvPolynomial (Fin d) A)
    (hH : (map (Ideal.Quotient.mk I) H).IsHomogeneous n) :
    map (Ideal.Quotient.mk I) (homogeneousComponent n H) = map (Ideal.Quotient.mk I) H := by
  ext e
  rw [coeff_map, coeff_homogeneousComponent]
  split_ifs with h
  · rw [coeff_map]
  · rw [map_zero, hH.coeff_eq_zero h]

private theorem rlr_toGraded_iso [IsRegularLocalRing A] {d : ℕ} (hd : ringKrullDim A = d)
    (x : Fin d → IsLocalRing.maximalIdeal A)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A) :
    Function.Bijective (rlrToGraded x) ∧
      ∀ n p, p.IsHomogeneous n ↔ rlrToGraded x p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n := by
  have hinj : Function.Injective (rlrToGraded x) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨H, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective p
    rw [rlr_toGraded_map] at hp
    have h1 := (mem_map_algebraMap_reesAlgebra_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    ext e
    have h2 := h1 e.degree
    rw [rlr_rees_coeff] at h2
    have h3 := rlr_forms d A (fun i => (x i : A)) ⟨hd, hx⟩ e.degree _
      (homogeneousComponent_isHomogeneous _ _) h2 e
    rw [coeff_homogeneousComponent, ite_eq_left rfl] at h3
    rw [coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
  refine ⟨⟨hinj, rlr_toGraded_surjective x hx⟩, fun n p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨H, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective p
    rw [← rlr_map_component H hp]
    have h1 := homogeneousComponent_isHomogeneous n H
    exact ⟨_, (rlr_toGraded_form x h1 (rlr_form_mem x h1)).symm⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨G, hG, rfl⟩ := rlr_exists_form (fun i => (x i : A)) n a (by rwa [hx])
    rw [← rlr_toGraded_form x hG ha] at h
    rw [← hinj h]
    exact hG.map _

/-- **Theorem (the graded ring of a regular local ring).** Let `(A, m, k)` be a Noetherian local
ring of dimension `d`. Then `A` is regular if and only if the associated graded ring of `m` is
isomorphic to `k[X_1, ..., X_d]` as a graded `k`-algebra, where each `X_i` has degree `1`.

If `A` is regular and `x_1, ..., x_d` generate `m`, then sending `X_i` to the class of `x_i` in
`m/m²` gives such an isomorphism.

In Lean: `k` is written as `A ⧸ m`, and the graded ring is `acmpGraded m` with its part
`rlrPiece m n` of degree `n`. An isomorphism `φ` of `k`-algebras is graded if a polynomial `p` is
homogeneous of degree `n` exactly when `φ p` lies in the part of degree `n`. -/
@[book "thm:rlr-graded"]
theorem rlr_graded (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (d : ℕ)
    (hd : ringKrullDim A = d) :
    (RlrRegularLocal A ↔
      ∃ φ : MvPolynomial (Fin d) (A ⧸ IsLocalRing.maximalIdeal A)
          ≃ₐ[A ⧸ IsLocalRing.maximalIdeal A] acmpGraded (IsLocalRing.maximalIdeal A),
        ∀ n p, p.IsHomogeneous n ↔ φ p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n) ∧
    (RlrRegularLocal A → ∀ x : Fin d → IsLocalRing.maximalIdeal A,
      Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A →
      ∃ φ : MvPolynomial (Fin d) (A ⧸ IsLocalRing.maximalIdeal A)
          ≃ₐ[A ⧸ IsLocalRing.maximalIdeal A] acmpGraded (IsLocalRing.maximalIdeal A),
        (∀ n p, p.IsHomogeneous n ↔ φ p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n) ∧
          ∀ i, φ (X i) = rlrClass (IsLocalRing.maximalIdeal A) 1
            ⟨x i, by rw [pow_one]; exact (x i).2⟩) := by
  have h2 : RlrRegularLocal A → ∀ x : Fin d → IsLocalRing.maximalIdeal A,
      Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A →
      ∃ φ : MvPolynomial (Fin d) (A ⧸ IsLocalRing.maximalIdeal A)
          ≃ₐ[A ⧸ IsLocalRing.maximalIdeal A] acmpGraded (IsLocalRing.maximalIdeal A),
        (∀ n p, p.IsHomogeneous n ↔ φ p ∈ rlrPiece (IsLocalRing.maximalIdeal A) n) ∧
          ∀ i, φ (X i) = rlrClass (IsLocalRing.maximalIdeal A) 1
            ⟨x i, by rw [pow_one]; exact (x i).2⟩ := by
    intro hr x hx
    obtain ⟨h3, h4⟩ := rlr_toGraded_iso hd x hx
    exact ⟨AlgEquiv.ofBijective _ h3, h4, fun i => aeval_X _ i⟩
  refine ⟨⟨fun hr => ?_, ?_⟩, h2⟩
  · obtain ⟨x, hx⟩ : ∃ x : Fin d → A, Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A := by
      have h3 : rlrEdim A = d := by
        have h4 := rlr_dim_eq A
        rw [hd] at h4
        exact_mod_cast h4.symm
      subst h3
      exact rlr_exists_gen A
    obtain ⟨φ, h3, -⟩ := h2 hr (fun i => ⟨x i, hx ▸ Ideal.subset_span ⟨i, rfl⟩⟩) hx
    exact ⟨φ, h3⟩
  · rintro ⟨φ, hφ⟩
    have h3 : ∀ i, ∃ y : IsLocalRing.maximalIdeal A, rlrClass (IsLocalRing.maximalIdeal A) 1
        ⟨y, by rw [pow_one]; exact y.2⟩ = φ (X i) := by
      intro i
      obtain ⟨⟨y, hy⟩, h⟩ := (hφ 1 _).mp (isHomogeneous_X _ i)
      exact ⟨⟨y, by rwa [pow_one] at hy⟩, h⟩
    choose y hy using h3
    have h4 : IsLocalRing.maximalIdeal A ≤ Ideal.span (Set.range fun i => (y i : A)) := by
      refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
      intro a ha
      obtain ⟨p, hp⟩ := φ.surjective (rlrClass (IsLocalRing.maximalIdeal A) 1
        ⟨a, by rwa [pow_one]⟩)
      have h5 : p ∈ homogeneousSubmodule (Fin d) (A ⧸ IsLocalRing.maximalIdeal A) 1 :=
        (hφ 1 p).mpr ⟨_, hp.symm⟩
      rw [homogeneousSubmodule_one_eq_span_X] at h5
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h5
      choose b hb using fun i => Ideal.Quotient.mk_surjective (c i)
      have h6 : ∑ i, b i * (y i : A) ∈ IsLocalRing.maximalIdeal A ^ 1 := by
        rw [pow_one]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (y i).2
      have h7 : rlrClass (IsLocalRing.maximalIdeal A) 1 ⟨∑ i, b i * (y i : A), h6⟩ = φ p := by
        rw [← hc, map_sum]
        have h8 : (⟨∑ i, b i * (y i : A), h6⟩ : ↥(IsLocalRing.maximalIdeal A ^ 1)) =
            ∑ i, b i • ⟨(y i : A), by rw [pow_one]; exact (y i).2⟩ := by
          refine Subtype.ext ?_
          rw [AddSubmonoidClass.coe_finsetSum]
          rfl
        rw [h8, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hy, map_smul, ← hb i]
        exact (algebraMap_smul (A ⧸ IsLocalRing.maximalIdeal A) (b i) (φ (X i))).symm
      rw [hp, ← sub_eq_zero, ← map_sub] at h7
      have h8 := rlr_class_eq_zero h7
      have h9 : a = ∑ i, b i * (y i : A) - (∑ i, b i * (y i : A) - a) := by ring
      rw [h9]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [smul_eq_mul, ← pow_two]
        exact h8
    have h5 : Ideal.span (Set.range fun i => (y i : A)) = IsLocalRing.maximalIdeal A := by
      refine le_antisymm ?_ h4
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (y i).2
    refine rlr_regular_of_le ?_
    rw [hd]
    exact_mod_cast rlr_edim_le _ h5

end GradedRing

section Lengths

private theorem rlr_length_step {A : Type u} [CommRing A] [IsRegularLocalRing A] {d : ℕ}
    {x : Fin (d + 1) → A} (hx : RlrParameters x) (n : ℕ)
    [IsRegularLocalRing (A ⧸ Ideal.span {x 0})] :
    Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) =
      Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ n) +
        Module.length (A ⧸ Ideal.span {x 0}) ((A ⧸ Ideal.span {x 0}) ⧸
          IsLocalRing.maximalIdeal (A ⧸ Ideal.span {x 0}) ^ (n + 1)) := by
  let B := A ⧸ Ideal.span {x 0}
  have hx0 : x 0 ∈ IsLocalRing.maximalIdeal A := hx.2 ▸ Ideal.subset_span ⟨0, rfl⟩
  have hcomap := rlr_comap_max (A := A) (B := B) Ideal.Quotient.mk_surjective
  have hmap : IsLocalRing.maximalIdeal B ^ (n + 1) =
      (IsLocalRing.maximalIdeal A ^ (n + 1)).map (Ideal.Quotient.mk (Ideal.span {x 0})) := by
    rw [Ideal.map_pow, ← hcomap]
    exact congrArg (· ^ (n + 1))
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
  have hmemB : ∀ a : A,
      Ideal.Quotient.mk (Ideal.span {x 0}) a ∈ IsLocalRing.maximalIdeal B ^ (n + 1) ↔
      a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) ⊔ Ideal.span {x 0} := by
    intro a
    rw [hmap, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker]
  let f : (A ⧸ IsLocalRing.maximalIdeal A ^ n) →ₗ[A] (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) :=
    Submodule.mapQ _ _ (LinearMap.mulLeft A (x 0)) fun a ha => by
      change x 0 * a ∈ IsLocalRing.maximalIdeal A ^ (n + 1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hx0 ha
  let g : (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) →ₗ[A]
      (B ⧸ IsLocalRing.maximalIdeal B ^ (n + 1)) :=
    Submodule.liftQ _
      (((Submodule.mkQ (IsLocalRing.maximalIdeal B ^ (n + 1))).restrictScalars A).comp
        (Submodule.mkQ (Ideal.span {x 0}))) fun a ha => by
        refine (Submodule.Quotient.mk_eq_zero _).mpr ((hmemB a).mpr (Submodule.mem_sup_left ha))
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    have h1 : x 0 * a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) :=
      (Submodule.Quotient.mk_eq_zero _).mp ha
    exact (Submodule.Quotient.mk_eq_zero _).mpr (rlr_crux (rlr_forms d) hx n h1)
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ b
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  have hfg : Function.Exact f g := by
    intro a
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    have h1 : g (Submodule.mkQ _ a) = 0 ↔
        a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) ⊔ Ideal.span {x 0} :=
      (Submodule.Quotient.mk_eq_zero _).trans (hmemB a)
    rw [h1]
    constructor
    · intro h
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      refine ⟨Submodule.Quotient.mk c, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      change x 0 * c - (u + c * x 0) ∈ IsLocalRing.maximalIdeal A ^ (n + 1)
      rw [show x 0 * c - (u + c * x 0) = -u by ring]
      exact Ideal.neg_mem_iff _ |>.mpr hu
    · rintro ⟨c, hc⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c
      have h2 : x 0 * c - a ∈ IsLocalRing.maximalIdeal A ^ (n + 1) :=
        (Submodule.Quotient.eq _).mp hc
      rw [show a = -(x 0 * c - a) + c * x 0 by ring]
      exact Submodule.add_mem_sup (Ideal.neg_mem_iff _ |>.mpr h2)
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  rw [Module.length_eq_add_of_exact f g hf hg hfg]
  congr 1
  exact Module.length_eq_of_surjective (S := A) (R := B) Ideal.Quotient.mk_surjective

private theorem rlr_length_one (A : Type u) [CommRing A] [IsLocalRing A] :
    Module.length A (A ⧸ IsLocalRing.maximalIdeal A) = 1 := by
  have h := isSimpleModule_iff_isCoatom.mpr
    (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal A))
  exact Module.length_eq_one _ _

private theorem rlr_length_aux
    : ∀ (d : ℕ) (A : Type u) [CommRing A] [IsRegularLocalRing A] (x : Fin d → A),
    RlrParameters x → ∀ n : ℕ,
      Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) = ((n + d).choose d : ℕ) := by
  intro d
  induction d with
  | zero =>
    intro A _ _ x hx n
    have h1 : IsLocalRing.maximalIdeal A = ⊥ := by
      rw [← hx.2, Set.range_eq_empty, Ideal.span_empty]
    have h2 : IsLocalRing.maximalIdeal A ^ (n + 1) = IsLocalRing.maximalIdeal A := by
      rw [h1, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero n)]
    rw [h2, rlr_length_one, Nat.choose_zero_right, Nat.cast_one]
  | succ d IH =>
    intro A _ _ x hx n
    obtain ⟨hB, hpar, -, -⟩ := rlr_step hx
    induction n with
    | zero => rw [zero_add, pow_one, rlr_length_one, zero_add, Nat.choose_self, Nat.cast_one]
    | succ n ihn =>
      rw [rlr_length_step hx, ihn, IH _ _ hpar, ← Nat.cast_add]
      congr 1
      rw [show n + 1 + (d + 1) = (n + (d + 1)) + 1 by omega, Nat.choose_succ_succ, add_comm,
        show n + 1 + d = n + (d + 1) by omega]

/-- **Corollary (lengths in a regular local ring).** Let `(A, m, k)` be a regular local ring of
dimension `d`. Then the length of `A/m^n` is the binomial coefficient `(n + d - 1 choose d)` for all
`n ≥ 1`, and `A` has multiplicity `1`. -/
@[book "cor:rlr-lengths"]
theorem rlr_lengths (A : Type u) [CommRing A] [IsRegularLocalRing A] (d : ℕ)
    (hd : ringKrullDim A = d) :
    (∀ n ≥ 1, Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ n) =
      ((n + d - 1).choose d : ℕ)) ∧
      hsamMultiplicity (IsLocalRing.maximalIdeal A) A = 1 := by
  have h3 : rlrEdim A = d := by
    have h4 := rlr_dim_eq A
    rw [hd] at h4
    exact_mod_cast h4.symm
  have h4 : ∃ x : Fin d → A, RlrParameters x := by
    obtain ⟨x, hx⟩ := rlr_exists_gen A
    subst h3
    exact ⟨x, hd, hx⟩
  obtain ⟨x, hx⟩ := h4
  have h1 : ∀ n ≥ 1, Module.length A (A ⧸ IsLocalRing.maximalIdeal A ^ n) =
      ((n + d - 1).choose d : ℕ) := by
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [rlr_length_aux d A x hx n]
    congr 2
    omega
  refine ⟨h1, ?_⟩
  have h5 : hsamDelta A = d := by
    have h6 := (hsam_dimension (A := A)).1.trans (hsam_dimension (A := A)).2
    rw [prspDim, hd] at h6
    exact_mod_cast h6.symm
  have hfac : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have h7 : hsamPoly (IsLocalRing.maximalIdeal A) A =
      Polynomial.C ((d.factorial : ℚ)⁻¹) * ascPochhammer ℚ d := by
    refine hsam_eventually_unique (hsam_poly_spec hsam_maximal_def) ⟨1, fun n hn => ?_⟩
    have h8 : hsamLength (IsLocalRing.maximalIdeal A) A n = (n + d - 1).choose d := by
      rw [hsamLength, smul_eq_mul, Ideal.mul_top, h1 n hn]
      rfl
    change ((hsamLength (IsLocalRing.maximalIdeal A) A n : ℕ) : ℚ) = _
    rw [h8, Polynomial.eval_mul, Polynomial.eval_C, ascPochhammer_nat_eq_natCast_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, inv_mul_cancel_left₀ hfac]
  have h8 : (ascPochhammer ℚ d).coeff d = 1 := by
    have h9 := monic_ascPochhammer ℚ d
    rw [Polynomial.Monic, Polynomial.leadingCoeff, ascPochhammer_natDegree] at h9
    exact h9
  rw [hsamMultiplicity, h5, h7, Polynomial.coeff_C_mul, h8, mul_one, mul_inv_cancel₀ hfac]

end Lengths

/-! ### Section 11.8: regular rings -/

/-- A Noetherian ring `A` is a regular ring if `A_p` is a regular local ring for every prime ideal
`p` of `A`.

In Lean: Mathlib's class `IsRegularRing`, which contains that `A` is Noetherian. -/
@[book "def:rlr-regular-ring"]
abbrev RlrRegularRing (A : Type u) [CommRing A] : Prop := IsRegularRing A

/-- A ring is a regular ring exactly when it is Noetherian and all its localizations at primes are
regular local rings. -/
theorem rlr_regular_ring_iff (A : Type u) [CommRing A] :
    RlrRegularRing A ↔ IsNoetherianRing A ∧
      ∀ (p : Ideal A) [p.IsPrime], RlrRegularLocal (Localization.AtPrime p) :=
  ⟨fun h => ⟨inferInstance, isRegularRing_iff.mp h⟩, fun ⟨_, h⟩ => isRegularRing_iff.mpr h⟩

/-- If `A` is a regular ring, then so is `A[x]`. In particular `k[x_1, ..., x_n]` and
`ℤ[x_1, ..., x_n]` are regular rings, for every field `k`. -/
@[book "prop:rlr-polynomial"]
theorem rlr_polynomial :
    (∀ (A : Type u) [CommRing A], RlrRegularRing A → RlrRegularRing (Polynomial A)) ∧
      (∀ (k : Type u) [Field k] (n : ℕ), RlrRegularRing (MvPolynomial (Fin n) k)) ∧
      ∀ n : ℕ, RlrRegularRing (MvPolynomial (Fin n) ℤ) :=
  ⟨fun _ _ _ => inferInstance, fun _ _ _ => inferInstance, fun _ => inferInstance⟩

end Math3.A7
