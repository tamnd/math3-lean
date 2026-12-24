/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Math3.Core

/-!
# A6 Chapter 11: The Artin-Wedderburn theorem

This module states and proves results of Chapter 11 of the volume A6.

* Minimal left ideals, simple rings, and the ideals of matrix rings.
* Wedderburn's theorem and the Artin-Wedderburn theorem, and the form over an algebraically
  closed field.
* Semisimple rings by nilpotent ideals, the group algebra `ℂ[G]`, and commutative semisimple
  rings.

Not stated here: right Artinian and the column module in `thm:artw-matrix-simple`, `R ≅ L^n`
in `lem:artw-minimal-semisimple`, the uniqueness parts of `thm:artw-wedderburn`,
`thm:artw-artin-wedderburn` and `thm:artw-commutative`, the count `r` and the class sums in
`thm:artw-sum-of-squares`, the converse in `thm:artw-no-nilpotent`, part 3 of
`thm:artw-commutative`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

universe u

section Ideals

variable {R : Type*} [Ring R]

variable (R) in
/-- **Definition.** A minimal left ideal of a ring `R` is a left ideal `L ≠ 0` that contains
no left ideal except `0` and `L`.

In Lean: an atom of the lattice `Ideal R` of left ideals. -/
@[book "def:artw-minimal-left-ideal"]
abbrev IsMinimalLeftIdealBook (L : Ideal R) : Prop :=
  IsAtom L

variable (R) in
/-- **Definition.** A ring `R` is a simple ring when `R ≠ 0` and its only two-sided ideals are
`0` and `R`.

In Lean: the Mathlib class `IsSimpleRing R`: the lattice of two-sided ideals is nontrivial and
has only `⊥` and `⊤`. -/
@[book "def:artw-simple-ring"]
abbrev IsSimpleRingBook : Prop :=
  IsSimpleRing R

/-- **Theorem.** Let `D` be a division ring and `n ≥ 1`. Then `M_n(D)` is a simple ring, it is
left and right Artinian, and it is semisimple. Its only simple left module, up to
isomorphism, is the column module `D^n`, and `End_{M_n(D)}(D^n) ≅ D^op`.

In Lean: `M_n(D)` is simple, left Artinian and semisimple, by the Mathlib instances, for a nonempty
finite index type.

Partial: That the ring is right Artinian, the column module and its endomorphisms are left out. -/
@[book "thm:artw-matrix-simple"]
theorem matrix_simple_ring_book (D : Type*) [DivisionRing D] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    IsSimpleRing (Matrix ι ι D) ∧ IsArtinianRing (Matrix ι ι D) ∧
      IsSemisimpleRing (Matrix ι ι D) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Proposition.** Let `R` be a ring and `n ≥ 1`. The two-sided ideals of `M_n(R)` are the
sets `M_n(I)`, where `I` is a two-sided ideal of `R`, and different `I` give different ideals.
In particular `M_n(R)` is simple exactly when `R` is simple.

In Lean: the order isomorphism `TwoSidedIdeal.orderIsoMatrix`, which sends `I` to the
matrices with all entries in `I`, and `OrderIso.isSimpleOrder_iff`. -/
@[book "prop:artw-matrix-ideals"]
theorem matrix_ideals_book {n : Type*} [Fintype n] [Nonempty n] :
    (∃ e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R),
      ∀ (I : TwoSidedIdeal R) (A : Matrix n n R), A ∈ e I ↔ ∀ i j, A i j ∈ I) ∧
    (IsSimpleRing (Matrix n n R) ↔ IsSimpleRing R) := by
  classical
  refine ⟨⟨TwoSidedIdeal.orderIsoMatrix, fun _ _ => Iff.rfl⟩, ?_⟩
  rw [isSimpleRing_iff, isSimpleRing_iff]
  exact (TwoSidedIdeal.orderIsoMatrix (R := R) (n := n)).isSimpleOrder_iff.symm

end Ideals

section Wedderburn

variable {R : Type u} [Ring R]

/-- **Lemma.** Let `R` be a simple ring with a minimal left ideal `L`. Then `R` is a
semisimple ring, `_R R ≅ L^n` for some `n ≥ 1`, and each simple left `R`-module is
isomorphic to `L`.

In Lean: `IsSimpleRing.tfae` gives that `R` is semisimple and Artinian, and
`IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule` gives `M ≅ L` for each simple `M`.

Partial: The isomorphism `R ≅ L^n` is left out. -/
@[book "lem:artw-minimal-semisimple"]
theorem minimal_semisimple_book [IsSimpleRing R] (L : Ideal R) (hL : IsAtom L) :
    IsSemisimpleRing R ∧ ∀ (M : Type*) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
      Nonempty (M ≃ₗ[R] L) := by
  have hI : ∃ I : Ideal R, IsAtom I := ⟨L, hL⟩
  have h3 : IsSemisimpleRing R := ((IsSimpleRing.tfae (R := R)).out 3 1).mp hI
  have : IsArtinianRing R := ((IsSimpleRing.tfae (R := R)).out 3 2).mp hI
  have : IsSimpleModule R L := isSimpleModule_iff_isAtom.mpr hL
  exact ⟨h3, fun M _ _ _ => IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule R M L⟩

/-- **Theorem (Wedderburn).** Let `R` be a simple ring that is left Artinian. Then
`R ≅ M_n(D)` for a division ring `D` and an integer `n ≥ 1`. The integer `n` is unique, and
`D` is unique up to isomorphism.

In Lean: the existence, by `IsSimpleRing.exists_ringEquiv_matrix_divisionRing`.

Partial: The uniqueness is left out. -/
@[book "thm:artw-wedderburn"]
theorem wedderburn_book [IsSimpleRing R] [IsArtinianRing R] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D),
      Nonempty (R ≃+* Matrix (Fin n) (Fin n) D) :=
  IsSimpleRing.exists_ringEquiv_matrix_divisionRing R

/-- **Theorem (Artin-Wedderburn).** Let `R` be a semisimple ring. Then
`R ≅ M_{n_1}(D_1) × ... × M_{n_r}(D_r)` for division rings `D_1, ..., D_r` and integers
`n_i ≥ 1`. Here `r` is the number of simple left `R`-modules up to isomorphism, and the pairs
`(n_i, D_i)` are unique up to order and isomorphism of the `D_i`. Conversely, each such
product is a semisimple ring.

In Lean: the existence, by `IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing`, and the
converse, by the Mathlib instances.

Partial: The count `r` and the uniqueness are left out. -/
@[book "thm:artw-artin-wedderburn"]
theorem artin_wedderburn_book :
    (IsSemisimpleRing R → ∃ (r : ℕ) (D : Fin r → Type u) (d : Fin r → ℕ)
      (_ : ∀ i, DivisionRing (D i)), (∀ i, NeZero (d i)) ∧
        Nonempty (R ≃+* Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))) ∧
    ∀ (r : ℕ) (D : Fin r → Type u) (d : Fin r → ℕ) [∀ i, DivisionRing (D i)],
      IsSemisimpleRing (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
  ⟨fun _ => IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R,
    fun _ _ _ _ => inferInstance⟩

end Wedderburn

/-- **Corollary.** Let `k` be algebraically closed, and let `R` be a semisimple `k`-algebra.
Then `R ≅ M_{n_1}(k) × ... × M_{n_r}(k)`, and `dim_k R = n_1^2 + ... + n_r^2`.

In Lean: `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed`, for `R` of finite
dimension over `k`; the dimension of the product is `∑ n_i^2`. -/
@[book "cor:artw-closed"]
theorem closed_book (k R : Type*) [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [IsSemisimpleRing R] [FiniteDimensional k R] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (R ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) ∧
      Module.finrank k R = ∑ i, d i ^ 2 := by
  obtain ⟨r, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k R
  refine ⟨r, d, hd, ⟨e⟩, ?_⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, sq]

/-- **Theorem.** A left Artinian ring with no nilpotent left ideal other than `0` is
semisimple. So a left Artinian ring is semisimple exactly when it has no nonzero nilpotent
left ideal.

In Lean: the Jacobson radical of an Artinian ring is nilpotent, by
`IsArtinianRing.isNilpotent_jacobson`, so it is `0`, and
`IsArtinianRing.isSemisimpleRing_iff_jacobson` applies.

Partial: The converse in the last sentence is left out. -/
@[book "thm:artw-no-nilpotent"]
theorem no_nilpotent_book {R : Type*} [Ring R] [IsArtinianRing R]
    (h : ∀ I : Ideal R, IsNilpotent I → I = ⊥) : IsSemisimpleRing R :=
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (h _ (IsArtinianRing.isNilpotent_jacobson R))

/-- **Theorem.** Let `G` be a finite group. Then
`ℂ[G] ≅ M_{n_1}(ℂ) × ... × M_{n_r}(ℂ)`, where `r` is the number of conjugacy classes of `G`,
and `|G| = n_1^2 + ... + n_r^2`. The class sums `z_C = ∑_{g ∈ C} g`, one for each class `C`,
form a basis of the center of `ℂ[G]`.

In Lean: Maschke's theorem makes `ℂ[G]` semisimple, and
`IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed` gives the product and `|G| = ∑ n_i^2`.

Partial: That `r` is the number of conjugacy classes, and the class sums, are left out. -/
@[book "thm:artw-sum-of-squares"]
theorem sum_of_squares_book (G : Type*) [Group G] [Fintype G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ∧
      Fintype.card G = ∑ i, d i ^ 2 := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have e0 := MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := G)
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) := Module.Finite.equiv e0.symm
  obtain ⟨r, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨r, d, hd, ⟨e⟩, ?_⟩
  rw [← Module.finrank_finsupp_self (R := ℂ), ← e0.finrank_eq, e.toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, sq]

/-- **Theorem.** 1. A commutative semisimple ring is a finite product of fields, unique up to
order and isomorphism. 2. A commutative Artinian ring with no nilpotent element other than
`0` is a finite product of fields. 3. Let `k` be a field and `f ∈ k[x]` of degree at least
`1`. Then `k[x]/(f)` is semisimple exactly when `f` has no square factor. If
`f = c p_1 ... p_m` with distinct monic irreducible `p_i` and `c ∈ kˣ`, then
`k[x]/(f) ≅ ∏_{i=1}^m k[x]/(p_i)`.

In Lean: part 2, by `IsArtinianRing.equivPi` onto the product of the fields `R/m` over the finitely
many maximal ideals `m`, and the existence in part 1, since a commutative semisimple ring is
Artinian and reduced.

Partial: The uniqueness and part 3 are left out. -/
@[book "thm:artw-commutative"]
theorem artw_commutative_book (R : Type u) [CommRing R] :
    (IsArtinianRing R → IsReduced R → ∃ (ι : Type u) (_ : Finite ι) (K : ι → Type u)
      (_ : ∀ i, Field (K i)), Nonempty (R ≃+* Π i, K i)) ∧
    (IsSemisimpleRing R → ∃ (ι : Type u) (_ : Finite ι) (K : ι → Type u)
      (_ : ∀ i, Field (K i)), Nonempty (R ≃+* Π i, K i)) := by
  have h2 : IsArtinianRing R → IsReduced R → ∃ (ι : Type u) (_ : Finite ι) (K : ι → Type u)
      (_ : ∀ i, Field (K i)), Nonempty (R ≃+* Π i, K i) := fun _ _ =>
    ⟨MaximalSpectrum R, inferInstance, fun I => R ⧸ I.asIdeal,
      fun I => have := I.isMaximal; Ideal.Quotient.field I.asIdeal,
      ⟨(IsArtinianRing.equivPi R).toRingEquiv⟩⟩
  exact ⟨h2, fun _ => h2 inferInstance inferInstance⟩

end Math3.A6
