/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Math3.Core

/-!
# A9 Chapter 7: Root systems

The statements of Chapter 7 of A9 Lie Algebras. The book works with a finite set `Φ` of vectors
in a Euclidean space `E`. Mathlib works with a root pairing `P : RootPairing ι R M N` over a field
`R`: a family of roots `P.root i` in `M` and coroots `P.coroot i` in a space `N` in perfect
pairing with `M`, such that the reflection `x ↦ x - ⟨x, α^∨⟩ α` of each root keeps the roots.
The number `⟨β, α⟩ = 2(β, α)/(α, α)` of the book is `P.pairing j i` for `β = P.root j` and
`α = P.root i`, and `P.pairingIn ℤ j i` is the same number as an integer when `P` is
crystallographic. The roots of a root pairing are never `0`, and a root pairing keeps its roots
under the reflections by its definition.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open Set

section RootPairing

variable {ι R M N : Type*} [Finite ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A root system: a finite root pairing whose roots span `M` (and whose coroots span `N`), which
is reduced, so that the only multiples of a root `α` that are roots are `±α`, and
crystallographic, so that every `⟨β, α⟩` is an integer. -/
@[book "def:rsys-root-system"]
def RsysIsRootSystem (P : RootPairing ι R M N) : Prop :=
  P.IsRootSystem ∧ P.IsReduced ∧ P.IsCrystallographic

/-- The rank of a root system in `M` is the dimension of `M`. -/
@[book "def:rsys-rank"]
noncomputable abbrev rsysRank (_P : RootPairing ι R M N) : ℕ :=
  Module.finrank R M

/-- An isomorphism of root pairings: a linear isomorphism of the spaces of roots, with its dual
isomorphism of the spaces of coroots, that carries roots to roots and coroots to coroots.

In Lean: Mathlib's `RootPairing.Equiv P Q`. -/
@[book "def:rsys-isomorphism"]
abbrev RsysIso {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
    [Module R N₂] (P : RootPairing ι R M N) (Q : RootPairing ι₂ R M₂ N₂) :=
  RootPairing.Equiv P Q

/-- The dual root system, with the coroots as roots.

In Lean: Mathlib's `RootPairing.flip P`. -/
@[book "def:rsys-dual"]
abbrev rsysDual (P : RootPairing ι R M N) : RootPairing ι R N M :=
  P.flip

omit [Finite ι] [CharZero R] in
/-- **Proposition (the dual is a root system).** The dual of a root system is a root system,
`⟨β^∨, α^∨⟩ = ⟨α, β⟩`, and the dual of the dual is the root system itself.

In Lean: Mathlib's instance on `P.flip.IsRootSystem`, `RootPairing.pairing_flip` and
`RootPairing.flip_flip`.

Partial: That the rank is the same and that `s_{α^∨} = s_α` are left out. -/
@[book "prop:rsys-dual"]
theorem rsys_dual (P : RootPairing ι R M N) :
    (P.IsRootSystem → P.flip.IsRootSystem) ∧
    (∀ i j : ι, P.flip.pairing j i = P.pairing i j) ∧ P.flip.flip = P :=
  ⟨fun _ => inferInstance, fun _ _ => rfl, P.flip_flip⟩

/-- **Proposition (angles and lengths of two roots).** For roots `α = P.root i` and `β = P.root j`
with `β ≠ ±α`, the pair `(⟨α, β⟩, ⟨β, α⟩)` is one of the pairs of the table, or a pair of it in
the other order; so `⟨α, β⟩⟨β, α⟩ ∈ {0, 1, 2, 3}`.

In Lean: Mathlib's `RootPairing.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed'`.

Partial: The angles and the ratio of the lengths in the table are left out. -/
@[book "prop:rsys-pairs"]
theorem rsys_pairs (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced] {i j : ι}
    (hij : P.root i ≠ P.root j) (hij' : P.root i ≠ -P.root j) :
    (P.pairingIn ℤ i j, P.pairingIn ℤ j i) ∈
      ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1), (-1, -3),
        (-3, -1)} : Set (ℤ × ℤ)) :=
  P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' (i := i) (j := j) hij hij'

/-- **Corollary (differences and sums of roots).** Let `α = P.root i` and `β = P.root j` with
`β ≠ ±α`. If `⟨α, β⟩ > 0`, then `α - β` is a root; if `⟨α, β⟩ < 0`, then `α + β` is a root. The
sign of `⟨α, β⟩` is the sign of `(α, β)`.

In Lean: Mathlib's `RootPairing.root_sub_root_mem_of_pairingIn_pos` and
`RootPairing.root_add_root_mem_of_pairingIn_neg`. -/
@[book "cor:rsys-difference"]
theorem rsys_difference (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]
    {i j : ι} (hij : P.root i ≠ P.root j) (hij' : P.root i ≠ -P.root j) :
    (0 < P.pairingIn ℤ i j → P.root i - P.root j ∈ range P.root) ∧
    (P.pairingIn ℤ i j < 0 → P.root i + P.root j ∈ range P.root) :=
  ⟨fun h => P.root_sub_root_mem_of_pairingIn_pos h (by rintro rfl; exact hij rfl),
    fun h => P.root_add_root_mem_of_pairingIn_neg h hij'⟩

/-- **Proposition (root strings in a root system).** Let `α = P.root i` and `β = P.root j` be
linearly independent. There are `r, q ≥ 0` such that `β + z α` is a root exactly for
`-r ≤ z ≤ q`, with `r - q = ⟨β, α⟩`, and `r + q ≤ 3`, so the string has at most `4` roots.

In Lean: `r` and `q` are Mathlib's `RootPairing.chainBotCoeff i j` and
`RootPairing.chainTopCoeff i j`, and the three parts are `RootPairing.root_add_zsmul_mem_range_iff`,
`RootPairing.chainBotCoeff_sub_chainTopCoeff` and
`RootPairing.chainBotCoeff_add_chainTopCoeff_le_three`. -/
@[book "prop:rsys-strings"]
theorem rsys_strings (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced] {i j : ι}
    (h : LinearIndependent R ![P.root i, P.root j]) :
    (∀ z : ℤ, P.root j + z • P.root i ∈ range P.root ↔
      z ∈ Icc (-P.chainBotCoeff i j : ℤ) (P.chainTopCoeff i j)) ∧
    (P.chainBotCoeff i j - P.chainTopCoeff i j : ℤ) = P.pairingIn ℤ j i ∧
    P.chainBotCoeff i j + P.chainTopCoeff i j ≤ 3 :=
  ⟨fun _ => P.root_add_zsmul_mem_range_iff h, P.chainBotCoeff_sub_chainTopCoeff h,
    P.chainBotCoeff_add_chainTopCoeff_le_three⟩

/-- A base of a root pairing: a set of simple roots, linearly independent, such that every root
is a sum of simple roots with coefficients that are all `≥ 0` or all `≤ 0`. Mathlib asks the same
of the coroots.

In Lean: Mathlib's `RootPairing.Base P`, whose field `support` is the set of the indices of the
simple roots. -/
@[book "def:rsys-base"]
abbrev RsysBase (P : RootPairing ι R M N) :=
  P.Base

/-- The height `ht(β) = ∑ k_α` of a root `β = ∑ k_α α` with respect to a base.

In Lean: Mathlib's `RootPairing.Base.height`. -/
@[book "def:rsys-height"]
noncomputable abbrev rsysHeight {P : RootPairing ι R M N} (b : P.Base) (i : ι) : ℤ :=
  b.height i

/-- A root is positive with respect to a base when its coefficients are all `≥ 0`, which is the
same as a positive height.

In Lean: Mathlib's `RootPairing.Base.IsPos`. -/
@[book "def:rsys-positive"]
abbrev RsysIsPos {P : RootPairing ι R M N} (b : P.Base) (i : ι) : Prop :=
  b.IsPos i

/-- **Lemma (simple roots form obtuse or right angles).** For two different simple roots `α` and
`β`, `⟨α, β⟩ ≤ 0`, so `(α, β) ≤ 0`.

In Lean: Mathlib's `RootPairing.Base.pairingIn_le_zero_of_ne`.

Partial: The case of the sets `Δ(γ)` for a regular vector `γ` is left out. -/
@[book "lem:rsys-obtuse"]
theorem rsys_obtuse {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base) {i j : ι}
    (hij : i ≠ j) (hi : i ∈ b.support) (hj : j ∈ b.support) :
    P.pairingIn ℤ i j ≤ 0 :=
  b.pairingIn_le_zero_of_ne hij hi hj

/-- **Theorem (bases from regular vectors).** Every root system has a base.

In Lean: Mathlib's `RootPairing.nonempty_base`.

Partial: Only that a base exists is proved. That the bases are the sets `Δ(γ)` of the regular
vectors `γ` is left out. -/
theorem rsys_base_exists (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] : Nonempty P.Base :=
  P.nonempty_base

/-- **Proposition (positive roots from simple roots).** Let `β = P.root i` be a positive root. There
is a simple root `α` with `⟨α, β⟩ > 0`; `β` is a sum of simple roots whose partial sums are all
roots; and every property of roots that holds for the simple roots and passes from a root `γ` to
`s_α γ` for simple `α` holds for `β`, which is the statement that `β` is
`s_{α'_1} ⋯ s_{α'_p}(α)` for simple roots.

In Lean: Mathlib's `RootPairing.Base.IsPos.exists_mem_support_pos_pairingIn`,
`RootPairing.Base.exists_eq_sum_and_forall_sum_mem_of_isPos` and
`RootPairing.Base.IsPos.induction_on_reflect`.

Partial: That `β - α` and `s_α β` are positive is left out. -/
@[book "prop:rsys-add-simple"]
theorem rsys_add_simple {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {i : ι} (hi : b.IsPos i) :
    (∃ j ∈ b.support, 0 < P.pairingIn ℤ j i) ∧
    (∃ n, ∃ f : Fin n → ι, range f ⊆ b.support ∧ P.root i = ∑ m, P.root (f m) ∧
      ∀ m, ∑ m' ≤ m, P.root (f m') ∈ range P.root) ∧
    ∀ p : ι → Prop, (∀ k ∈ b.support, p k) →
      (∀ k l, p k → l ∈ b.support → p (P.reflectionPerm l k)) → p i :=
  ⟨hi.exists_mem_support_pos_pairingIn, b.exists_eq_sum_and_forall_sum_mem_of_isPos hi,
    fun _ h₁ h₂ => hi.induction_on_reflect h₁ h₂⟩

/-- The root lattice: the sums `∑ n_β β` of roots with integers `n_β`. -/
@[book "def:rsys-root-lattice"]
abbrev rsysRootLattice (P : RootPairing ι R M N) : Submodule ℤ M :=
  Submodule.span ℤ (range P.root)

/-- An irreducible root pairing: the only subspaces of `M` that are kept by all the reflections
are `0` and `M`, and `M` is not `0`. For a root system this is the same as the condition of the
book that `Φ` is not an orthogonal union of two nonempty sets.

In Lean: Mathlib's class `RootPairing.IsIrreducible`. -/
@[book "def:rsys-irreducible"]
abbrev RsysIsIrreducible (P : RootPairing ι R M N) : Prop :=
  P.IsIrreducible

end RootPairing

section Lie

open LieAlgebra LieModule LieAlgebra.IsKilling

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- **Theorem (root systems from Lie algebras).** The roots of `L` with respect to `H` form a
reduced crystallographic root system in `H^*`, whose rank is `dim H`.

In Lean: Mathlib's `LieAlgebra.IsKilling.rootSystem H`, with its instances.

Partial: The root system lies in the dual `H^*` over `K`. The real span `E` of the roots, with
the inner product of the book, is left out. -/
@[book "thm:rsys-from-lie"]
theorem rsys_from_lie :
    (rootSystem H).IsRootSystem ∧ (rootSystem H).IsReduced ∧
    (rootSystem H).IsCrystallographic ∧
    Module.finrank K (Module.Dual K H) = Module.finrank K H :=
  ⟨inferInstance, inferInstance, inferInstance, Subspace.dual_finrank_eq⟩

/-- **Theorem (simple algebras and irreducible root systems).** `L` is simple exactly when its root
system is irreducible.

In Lean: Mathlib's `LieAlgebra.IsKilling.isSimple_iff_isIrreducible`. -/
@[book "thm:rsys-simple-irreducible"]
theorem rsys_simple_irreducible : (rootSystem H).IsIrreducible ↔ IsSimple K L :=
  isSimple_iff_isIrreducible

end Lie

end Math3.A9
