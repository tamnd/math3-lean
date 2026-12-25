/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Killing
import Math3.A9.Ch03NilpotentSolvable

/-!
# A9 Chapter 4: The Killing form and Cartan's criteria

The statements of Chapter 4 of A9 Lie Algebras. The trace form of a module `M` is Mathlib's
`LieModule.traceForm k L M`, and the Killing form is `killingForm k L`. The radical of the Killing
form is the ideal `LieIdeal.killingCompl k L ⊤`, and Mathlib's class `LieAlgebra.IsKilling k L`
says that this ideal is `0`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open LieAlgebra LieModule

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

/-! ### Trace forms -/

/-- The trace form of a module `M`: `β_M(x, y) = tr(x_M y_M)`.

In Lean: Mathlib's `LieModule.traceForm k L M`. -/
@[book "def:kill-trace-form"]
noncomputable abbrev killTraceForm (k : Type u) [Field k] (L : Type v) [LieRing L]
    [LieAlgebra k L] (M : Type w) [AddCommGroup M] [Module k M] [LieRingModule L M]
    [LieModule k L M] : LinearMap.BilinForm k L :=
  traceForm k L M

/-- The Killing form `κ(x, y) = tr(ad x ad y)`, the trace form of the adjoint module.

In Lean: Mathlib's `killingForm k L`. -/
@[book "def:kill-killing-form"]
noncomputable abbrev killKillingForm (k : Type u) [Field k] (L : Type v) [LieRing L]
    [LieAlgebra k L] : LinearMap.BilinForm k L :=
  killingForm k L

/-- A bilinear form on `L` is invariant when `(⁅x, y⁆, z) = (x, ⁅y, z⁆)`. -/
@[book "def:kill-invariant"]
def KillInvariant (β : LinearMap.BilinForm k L) : Prop :=
  ∀ x y z : L, β ⁅x, y⁆ z = β x ⁅y, z⁆

/-- **Proposition (trace forms are invariant).** Every trace form is symmetric and invariant.

In Lean: Mathlib's `LieModule.traceForm_isSymm` and `LieModule.traceForm_apply_lie_apply`. -/
@[book "prop:kill-invariant"]
theorem kill_invariant (M : Type w) [AddCommGroup M] [Module k M] [LieRingModule L M]
    [LieModule k L M] :
    LinearMap.IsSymm (killTraceForm k L M) ∧ KillInvariant (killTraceForm k L M) :=
  ⟨traceForm_isSymm k L M, traceForm_apply_lie_apply k L M⟩

/-- **Proposition (the orthogonal space of an ideal).** For an invariant form and an ideal `I`,
the space `I^⊥` of the `x` with `(y, x) = 0` for all `y ∈ I` is closed under brackets with `L`,
so it is an ideal. -/
@[book "prop:kill-perp-ideal"]
theorem kill_perp_ideal {β : LinearMap.BilinForm k L} (hβ : KillInvariant β) (I : LieIdeal k L)
    {x : L} (hx : ∀ y ∈ I, β y x = 0) (z : L) : ∀ y ∈ I, β y ⁅z, x⁆ = 0 := by
  intro y hy
  rw [← hβ]
  refine hx _ ?_
  rw [← lie_skew]
  exact neg_mem (I.lie_mem hy)

/-- **Proposition (the Killing form of an ideal).** On an ideal `I` of `L`, the Killing form of
`I` is the restriction of the Killing form of `L`.

In Lean: Mathlib's `LieIdeal.killingForm_eq`. -/
@[book "prop:kill-ideal-restriction"]
theorem kill_ideal_restriction [FiniteDimensional k L] (I : LieIdeal k L) (x y : I) :
    killingForm k I x y = killingForm k L x y := by
  rw [LieIdeal.killingForm_eq]
  rfl

/-! ### Cartan's criteria -/

/-- **Corollary (solvability from the Killing form).** Over a field of characteristic `0`, if
`κ(x, y) = 0` for all `x ∈ L` and `y ∈ ⁅L, L⁆`, then `L` is solvable.

In Lean: Mathlib's `LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`. The form `κ` is
symmetric, so the order of `x` and `y` does not matter. The case `κ = 0` is
`kill_solvable_killing_zero`. -/
@[book "cor:kill-solvable-killing"]
theorem kill_solvable_killing [CharZero k] [FiniteDimensional k L]
    (h : ∀ x, ∀ y ∈ derivedSeries k L 1, killingForm k L x y = 0) : IsSolvable L :=
  isSolvable_of_killingForm_apply_lie_eq_zero h

/-- **Corollary (solvability from the Killing form), the case `κ = 0`.** Over a field of
characteristic `0`, `L` is solvable when `κ = 0`. -/
@[book "cor:kill-solvable-killing"]
theorem kill_solvable_killing_zero [CharZero k] [FiniteDimensional k L]
    (h : killingForm k L = 0) : IsSolvable L :=
  kill_solvable_killing fun x y _ => DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- **Lemma (abelian ideals are orthogonal to everything).** An abelian ideal lies in the radical
of the Killing form.

In Lean: Mathlib's `LieIdeal.le_killingCompl_top_of_isLieAbelian`. -/
@[book "lem:kill-abelian-ideal"]
theorem kill_abelian_ideal [FiniteDimensional k L] (I : LieIdeal k L) [IsLieAbelian I] :
    I ≤ LieIdeal.killingCompl k L ⊤ :=
  I.le_killingCompl_top_of_isLieAbelian

/-- **Lemma (the radical of the Killing form is solvable).** Over a field of characteristic `0`
the radical of the Killing form is a solvable ideal, so it lies in `Rad L`.

In Lean: Mathlib's `LieAlgebra.killingCompl_top_le_radical`. -/
@[book "lem:kill-rad-solvable"]
theorem kill_rad_solvable [CharZero k] [FiniteDimensional k L] :
    IsSolvable (LieIdeal.killingCompl k L ⊤) ∧ LieIdeal.killingCompl k L ⊤ ≤ radical k L :=
  ⟨(LieIdeal.solvable_iff_le_radical k L _).mpr (killingCompl_top_le_radical k L),
    killingCompl_top_le_radical k L⟩

/-- **Theorem (Cartan's criterion for semisimplicity).** Over a field of characteristic `0`, a
nonzero Lie algebra of finite dimension is semisimple exactly when its Killing form is
nondegenerate.

In Lean: Mathlib's `LieAlgebra.hasTrivialRadical_iff_isKilling`. -/
@[book "thm:kill-cartan-semisimple"]
theorem kill_cartan_semisimple [CharZero k] [FiniteDimensional k L] [Nontrivial L] :
    NsolSemisimple k L ↔ (killingForm k L).Nondegenerate := by
  constructor
  · rintro ⟨-, h⟩
    exact IsKilling.killingForm_nondegenerate k L
  · intro h
    have hk := LieIdeal.coe_killingCompl_top (R := k) (L := L)
    rw [h.ker_eq_bot] at hk
    have : IsKilling k L := ⟨by ext x; simpa using SetLike.ext_iff.mp hk x⟩
    exact ⟨‹_›, inferInstance⟩

/-! ### Semisimple algebras -/

/-- **Lemma (an ideal and its orthogonal space).** When the Killing form is
nondegenerate, `L = I ⊕ I^⊥` for every ideal `I`.

In Lean: Mathlib's `LieIdeal.isCompl_killingCompl`.

Partial: That `[I, I^⊥] = 0`, that ideals of `I` are ideals of `L`, and that `I` and `I^⊥` are `0`
or semisimple are left out. -/
@[book "lem:kill-split"]
theorem kill_split [FiniteDimensional k L] [IsKilling k L] (I : LieIdeal k L) :
    IsCompl I (LieIdeal.killingCompl k L I) :=
  I.isCompl_killingCompl

/-- **Theorem (the simple ideals of a semisimple algebra).** Let `L` be a semisimple Lie algebra
over a field of characteristic `0`. Then there are ideals `L_1, ..., L_m` of `L`, each of them a
simple Lie algebra, with `L = L_1 ⊕ ... ⊕ L_m`. Every simple ideal of `L` is one of the `L_i`. For
`i ≠ j`, `⁅L_i, L_j⁆ = 0` and `κ(L_i, L_j) = 0`.

In Lean: the ideals `L_i` are all the ideals of `L` that are simple Lie algebras. They form a
finite set, they are independent, and their supremum is `L`, so `L` is their direct sum. -/
@[book "thm:kill-simple-ideals"]
theorem kill_simple_ideals [CharZero k] [FiniteDimensional k L] (h : NsolSemisimple k L) :
    {I : LieIdeal k L | IsSimple k I}.Finite ∧ sSupIndep {I : LieIdeal k L | IsSimple k I} ∧
      sSup {I : LieIdeal k L | IsSimple k I} = ⊤ ∧
      ∀ I J : LieIdeal k L, IsSimple k I → IsSimple k J → I ≠ J →
        ⁅I, J⁆ = ⊥ ∧ ∀ x ∈ I, ∀ y ∈ J, killingForm k L x y = 0 := by
  have := h.2
  have hS : {I : LieIdeal k L | IsSimple k I} = {I : LieIdeal k L | IsAtom I} := by
    ext I
    refine ⟨fun hI => ?_, IsSemisimple.isSimple_of_isAtom I⟩
    have hI : IsSimple k I := hI
    have hI0 : I ≠ ⊥ := by
      rintro rfl
      exact hI.non_abelian inferInstance
    obtain ⟨J, hJ, hJI⟩ := (eq_bot_or_exists_atom_le I).resolve_left hI0
    suffices hle : I ≤ J by
      rw [Set.mem_ofPred_eq, le_antisymm hle hJI]
      exact hJ
    rcases hI.eq_bot_or_eq_top (J.comap I.incl) with h0 | h1
    · refine absurd ((LieSubmodule.eq_bot_iff J).mpr fun x hx => ?_) hJ.1
      have hm : (⟨x, hJI hx⟩ : I) ∈ J.comap I.incl := LieIdeal.mem_comap.mpr hx
      rw [h0, LieSubmodule.mem_bot] at hm
      exact congrArg Subtype.val hm
    · intro x hx
      have hm : (⟨x, hx⟩ : I) ∈ J.comap I.incl := by
        rw [h1]
        exact LieSubmodule.mem_top _
      exact LieIdeal.mem_comap.mp hm
  have hind : sSupIndep {I : LieIdeal k L | IsSimple k I} := by
    rw [hS]
    exact IsSemisimple.sSupIndep_isAtom
  refine ⟨WellFoundedGT.finite_of_sSupIndep hind, hind, ?_, fun I J hI hJ hne => ?_⟩
  · rw [hS]
    exact IsSemisimple.sSup_atoms_eq_top
  have hdis : I ⊓ J = ⊥ := (hind.pairwiseDisjoint hI hJ hne).eq_bot
  refine ⟨eq_bot_iff.mpr (LieSubmodule.lie_le_inf I J |>.trans hdis.le), fun x hx y hy => ?_⟩
  have h0 : ad k L x ∘ₗ ad k L y = 0 := by
    ext z
    have hz : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J :=
      ⟨lie_mem_left k L I x _ hx, lie_mem_right k L J x _ (lie_mem_left k L J y z hy)⟩
    rw [hdis, LieSubmodule.mem_bot] at hz
    exact hz
  rw [killingForm_apply_apply, h0, map_zero]

/-- **Theorem (derivations of a semisimple algebra are inner).** When the Killing form is
nondegenerate, every derivation of `L` is `ad x` for exactly one `x`.

In Lean: Mathlib's `LieDerivation.IsKilling.exists_eq_ad`, and the injectivity of `ad`. -/
@[book "thm:kill-derivations-inner"]
theorem kill_derivations_inner [FiniteDimensional k L] [IsKilling k L]
    (D : LieDerivation k L L) : ∃! x : L, LieDerivation.ad k L x = D := by
  obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine ⟨x, hx, fun y hy => ?_⟩
  exact LieDerivation.injective_ad_of_center_eq_bot (center_eq_bot k L) (hy.trans hx.symm)

/-- **Proposition (isomorphisms preserve the Killing form).** An isomorphism `φ` satisfies
`κ_L'(φ x, φ y) = κ_L(x, y)`.

In Lean: Mathlib's `LieAlgebra.killingForm_of_equiv_apply`.

Partial: The claim on the signature over the real numbers is left out. -/
@[book "prop:kill-iso"]
theorem kill_iso [FiniteDimensional k L] {L' : Type w} [LieRing L'] [LieAlgebra k L']
    [FiniteDimensional k L'] (φ : L ≃ₗ⁅k⁆ L') (x y : L) :
    killingForm k L' (φ x) (φ y) = killingForm k L x y :=
  killingForm_of_equiv_apply φ x y

end Math3.A9
