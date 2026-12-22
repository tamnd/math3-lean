/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MonoidAlgebra.Defs
import Math3.A9.Ch11HighestWeight

/-!
# A9 Chapter 12: The Weyl character formula

The statements of Chapter 12 of A9 Lie Algebras. The group ring `ℤ[Λ]`, the Weyl vector and the
Weyl denominator are stated for a root pairing `P : RootPairing ι R M N` with a base `b`, as in
Chapter 11. The group ring of an additive group `G` is Mathlib's `AddMonoidAlgebra ℤ G`, in which
`e^μ` is `AddMonoidAlgebra.single μ 1`.

The formal character is stated in Mathlib's setting of Chapter 6, for a Cartan subalgebra `H`,
as an element of the group ring `ℤ[H^*]` of the dual of `H`, which contains `ℤ[Λ]`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open LieAlgebra LieModule

section RootPairing

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The group ring `ℤ[Λ]` of the weight lattice, with the basis `e^μ` and `e^μ e^ν = e^{μ+ν}`.

In Lean: Mathlib's `AddMonoidAlgebra ℤ Λ`. -/
@[book "def:wchf-group-ring"]
abbrev wchfGroupRing (P : RootPairing ι R M N) : Type _ :=
  AddMonoidAlgebra ℤ (hwmWeightLattice P)

/-- The Weyl vector `ρ = ½ ∑_{α > 0} α`, half the sum of the positive roots of a base. -/
@[book "def:wchf-weyl-vector"]
noncomputable def wchfWeylVector [CharZero R] {P : RootPairing ι R M N} (b : P.Base) : M :=
  (2 : R)⁻¹ • ∑ᶠ (i : ι) (_ : b.IsPos i), P.root i

/-- The Weyl denominator `D = e^ρ ∏_{α > 0} (1 - e^{-α})`, as an element of the group ring of `M`,
which contains `ℤ[Λ]`. -/
@[book "def:wchf-denominator"]
noncomputable def wchfDenominator [CharZero R] {P : RootPairing ι R M N} (b : P.Base) :
    AddMonoidAlgebra ℤ M :=
  AddMonoidAlgebra.single (wchfWeylVector b) 1 *
    ∏ᶠ (i : ι) (_ : b.IsPos i), (1 - AddMonoidAlgebra.single (-P.root i) 1)

end RootPairing

section Lie

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L) [LieRing.IsNilpotent H]

/-- The formal character `ch V = ∑_μ (dim V_μ) e^μ` of a module `V` of finite dimension, as an
element of the group ring of `H^*`.

In Lean: `V_μ` is Mathlib's `LieModule.genWeightSpace V μ`, which is the weight space of the book
when `H` acts on `V` by semisimple operators. -/
@[book "def:wchf-formal-character"]
noncomputable def wchfCharacter (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] : AddMonoidAlgebra ℤ (Module.Dual K H) :=
  ∑ᶠ μ : Module.Dual K H,
    AddMonoidAlgebra.single μ (Module.finrank K (genWeightSpace V (μ : H → K)) : ℤ)

end Lie

end Math3.A9
