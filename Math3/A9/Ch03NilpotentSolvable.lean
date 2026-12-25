/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Semisimple.Basic
import Math3.Core

/-!
# A9 Chapter 3: Nilpotent and solvable Lie algebras

The statements of Chapter 3 of A9 Lie Algebras. The derived series is Mathlib's
`LieAlgebra.derivedSeries`, the lower central series is `LieModule.lowerCentralSeries`, the
radical is `LieAlgebra.radical`, and solvable and nilpotent algebras are the classes
`LieAlgebra.IsSolvable` and `LieRing.IsNilpotent`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

/-! ### Solvable algebras -/

/-- The derived series `L ⊇ L⁽¹⁾ ⊇ L⁽²⁾ ⊇ ...` with `L⁽ⁱ⁺¹⁾ = ⁅L⁽ⁱ⁾, L⁽ⁱ⁾⁆`.

In Lean: Mathlib's `LieAlgebra.derivedSeries k L i`, an ideal of `L`. -/
@[book "def:nsol-derived-series"]
abbrev nsolDerivedSeries (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (i : ℕ) : LieIdeal k L :=
  derivedSeries k L i

/-- A Lie algebra is solvable when its derived series reaches `0`.

In Lean: Mathlib's class `LieAlgebra.IsSolvable L`. It is the condition of the book by
`nsol_solvable_iff`. -/
@[book "def:nsol-solvable"]
abbrev NsolSolvable (L : Type v) [LieRing L] : Prop := IsSolvable L

/-- A Lie algebra is solvable exactly when some term of its derived series is `0`. -/
theorem nsol_solvable_iff : NsolSolvable L ↔ ∃ n, nsolDerivedSeries k L n = ⊥ :=
  isSolvable_iff k L

/-- **Proposition (subalgebras, quotients and extensions).** Subalgebras and images of a solvable
algebra are solvable, and so is every quotient `L/I`. An extension of a solvable algebra by a
solvable ideal is solvable, and the sum of two solvable ideals is solvable. -/
@[book "prop:nsol-solvable-closed"]
theorem nsol_solvable_closed {L' : Type w} [LieRing L'] [LieAlgebra k L'] :
    (IsSolvable L → ∀ K : LieSubalgebra k L, IsSolvable K) ∧
      (IsSolvable L → ∀ φ : L →ₗ⁅k⁆ L', IsSolvable φ.range) ∧
      (IsSolvable L → ∀ I : LieIdeal k L, IsSolvable (L ⧸ I)) ∧
      (∀ I : LieIdeal k L, IsSolvable I → IsSolvable (L ⧸ I) → IsSolvable L) ∧
      (∀ I J : LieIdeal k L, IsSolvable I → IsSolvable J → IsSolvable ↥(I + J)) :=
  ⟨fun _ K => Function.Injective.lieAlgebra_isSolvable (f := K.incl) Subtype.val_injective,
    fun _ _ => inferInstance,
    fun _ I => I.surjective_mkQ.lieAlgebra_isSolvable,
    fun I h₁ h₂ => isSolvable_of_isSolvable_ideal_quotient I h₁ h₂,
    fun _ _ _ _ => inferInstance⟩

/-- **Proposition (the radical).** A Lie algebra of finite dimension has a solvable ideal that
contains every solvable ideal, Mathlib's `LieAlgebra.radical`. It is the only one, since two such
ideals contain each other. -/
@[book "prop:nsol-radical"]
theorem nsol_radical [FiniteDimensional k L] :
    IsSolvable (radical k L) ∧ ∀ I : LieIdeal k L, IsSolvable I ↔ I ≤ radical k L :=
  ⟨inferInstance, LieIdeal.solvable_iff_le_radical k L⟩

/-- The radical `Rad L`, the largest solvable ideal.

In Lean: Mathlib's `LieAlgebra.radical k L`, the supremum of the solvable ideals. -/
@[book "def:nsol-radical"]
abbrev nsolRadical (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    LieIdeal k L :=
  radical k L

/-! ### Nilpotent algebras -/

/-- The lower central series `L ⊇ L¹ ⊇ L² ⊇ ...` with `Lⁱ⁺¹ = ⁅L, Lⁱ⁆`.

In Lean: Mathlib's `LieModule.lowerCentralSeries k L L i`, the series of `L` as a module over
itself. -/
@[book "def:nsol-lower-central"]
abbrev nsolLowerCentral (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (i : ℕ) : LieIdeal k L :=
  lowerCentralSeries k L L i

/-- A Lie algebra is nilpotent when its lower central series reaches `0`.

In Lean: Mathlib's `LieRing.IsNilpotent L`. -/
@[book "def:nsol-nilpotent"]
abbrev NsolNilpotent (L : Type v) [LieRing L] : Prop := LieRing.IsNilpotent L

/-- **Proposition (nilpotent algebras are solvable).** `L⁽ⁱ⁾ ⊆ Lⁱ` for all `i`, and a nilpotent
algebra is solvable. -/
@[book "prop:nsol-nilpotent-solvable"]
theorem nsol_nilpotent_solvable :
    (∀ i, nsolDerivedSeries k L i ≤ nsolLowerCentral k L i) ∧ (NsolNilpotent L → IsSolvable L) :=
  ⟨derivedSeries_le_lowerCentralSeries k L, fun _ => inferInstance⟩

/-- **Proposition (the center of a nilpotent algebra).** A nonzero nilpotent algebra has a nonzero
center, and `L` is nilpotent when `L / Z(L)` is. -/
@[book "prop:nsol-center"]
theorem nsol_center :
    (Nontrivial L → NsolNilpotent L → Nontrivial (center k L)) ∧
      (NsolNilpotent (L ⧸ center k L) → NsolNilpotent L) :=
  ⟨fun _ _ => non_trivial_center_of_isNilpotent, nilpotent_of_nilpotent_quotient le_rfl⟩

/-- An element `x` is ad-nilpotent when `ad x` is a nilpotent operator. -/
@[book "def:nsol-ad-nilpotent"]
def NsolAdNilpotent (k : Type u) [Field k] {L : Type v} [LieRing L] [LieAlgebra k L] (x : L) :
    Prop :=
  IsNilpotent (ad k L x)

/-- **Lemma (the adjoint of a nilpotent matrix).** Let `x ∈ gl(V)` be a nilpotent operator with
`x^n = 0`. Then `(ad x)^(2n - 1) = 0` on `gl(V)`. So `x` is an ad-nilpotent element of `gl(V)`, and
of every subalgebra of `gl(V)` that contains it.

In Lean: `gl(V)` is `Module.End k V`. The operator `ad x` is the difference of the left and the
right multiplication by `x`, which commute. -/
@[book "lem:nsol-ad-of-nilpotent"]
theorem nsol_ad_of_nilpotent {V : Type w} [AddCommGroup V] [Module k V] {x : Module.End k V}
    {n : ℕ} (hx : x ^ n = 0) :
    ad k (Module.End k V) x ^ (2 * n - 1) = 0 ∧ NsolAdNilpotent k x ∧
      ∀ (K : LieSubalgebra k (Module.End k V)) (hK : x ∈ K),
        NsolAdNilpotent k (⟨x, hK⟩ : K) := by
  have h : ad k (Module.End k V) x ^ (2 * n - 1) = 0 := by
    rw [ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply, sub_eq_add_neg]
    have hc : Commute (LinearMap.mulLeft k x) (LinearMap.mulRight k x) :=
      LinearMap.commute_mulLeft_right x x
    refine hc.neg_right.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := n) (n := n)
      ?_ ?_ (by omega)
    · rw [LinearMap.pow_mulLeft, hx, LinearMap.mulLeft_zero_eq_zero]
    · rw [neg_pow, LinearMap.pow_mulRight, hx, LinearMap.mulRight_zero_eq_zero, mul_zero]
  have hn : NsolAdNilpotent k x := ⟨_, h⟩
  exact ⟨h, hn, fun K hK => LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad K hn⟩

/-- **Theorem (a common vector killed by nilpotent operators).** Let `V ≠ 0` have finite dimension
and let `L` be a Lie algebra acting on `V` by nilpotent operators. Then some `v ≠ 0` is killed by
every element of `L`.

In Lean: the module is nilpotent by Mathlib's `LieModule.isNilpotent_iff_forall`, and the vector
comes from `LieModule.nontrivial_max_triv_of_isNilpotent`. The book's subalgebra of `gl(V)` is the
case of a subalgebra acting on `V`. -/
@[book "thm:nsol-engel-common"]
theorem nsol_engel_common {V : Type w} [AddCommGroup V] [Module k V] [LieRingModule L V]
    [LieModule k L V] [FiniteDimensional k L] [FiniteDimensional k V] [Nontrivial V]
    (hL : ∀ x : L, IsNilpotent (toEnd k L V x)) : ∃ v : V, v ≠ 0 ∧ ∀ x : L, ⁅x, v⁆ = 0 := by
  have : LieModule.IsNilpotent L V := (LieModule.isNilpotent_iff_forall (R := k)).mpr hL
  have := nontrivial_max_triv_of_isNilpotent k L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : maxTrivSubmodule k L V)
  exact ⟨v, fun h => hv0 (by simp [h]), (mem_maxTrivSubmodule k L V v).mp hv⟩

/-- **Theorem (Engel's theorem).** A Lie algebra of finite dimension is nilpotent exactly when
each of its elements is ad-nilpotent.

In Lean: Mathlib's `LieAlgebra.isNilpotent_iff_forall`. -/
@[book "thm:nsol-engel"]
theorem nsol_engel [FiniteDimensional k L] : NsolNilpotent L ↔ ∀ x : L, NsolAdNilpotent k x :=
  LieAlgebra.isNilpotent_iff_forall (R := k)

/-- **Theorem (Lie's theorem).** Let `k` be algebraically closed of characteristic `0`, let `L`
be solvable, and let `V ≠ 0` be a module of finite dimension. Then there are `v ≠ 0` and a linear
form `λ` with `x v = λ x v` for all `x`.

In Lean: Mathlib's `LieModule.exists_nontrivial_weightSpace_of_isSolvable`. The book's solvable
subalgebra of `gl(V)` is the case of a subalgebra acting on `V`. -/
@[book "thm:nsol-lie"]
theorem nsol_lie [CharZero k] [IsAlgClosed k] [IsSolvable L] {V : Type w} [AddCommGroup V]
    [Module k V] [LieRingModule L V] [LieModule k L V] [FiniteDimensional k V] [Nontrivial V] :
    ∃ (lam : Module.Dual k L) (v : V), v ≠ 0 ∧ ∀ x : L, ⁅x, v⁆ = lam x • v := by
  obtain ⟨lam, hlam⟩ := exists_nontrivial_weightSpace_of_isSolvable k L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace V lam)
  exact ⟨lam, v, fun h => hv0 (by simp [h]), (mem_weightSpace lam v).mp hv⟩

/-! ### Semisimple algebras -/

/-- A Lie algebra is semisimple when it is not `0` and its radical is `0`.

In Lean: Mathlib's `HasTrivialRadical k L` says that the radical is `0`. Mathlib's own
`LieAlgebra.IsSemisimple` is the sum of simple ideals, which the book proves equivalent in
Chapter 4. -/
@[book "def:nsol-semisimple"]
def NsolSemisimple (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] : Prop :=
  Nontrivial L ∧ HasTrivialRadical k L

/-- **Proposition (no abelian ideals).** A nonzero Lie algebra `L` is semisimple exactly when it
has no nonzero abelian ideal.

In Lean: Mathlib's `LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals`. -/
@[book "prop:nsol-no-abelian"]
theorem nsol_no_abelian [Nontrivial L] :
    NsolSemisimple k L ↔ ∀ I : LieIdeal k L, IsLieAbelian I → I = ⊥ := by
  rw [NsolSemisimple, ← hasTrivialRadical_iff_no_abelian_ideals]
  exact and_iff_right ‹_›

end Math3.A9
