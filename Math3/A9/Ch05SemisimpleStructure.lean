/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Semisimple
import Math3.Core

/-!
# A9 Chapter 5: Semisimple Lie algebras and Weyl's theorem

The statements of Chapter 5 of A9 Lie Algebras. A semisimple element is an element `x` whose
adjoint map `ad x` is a semisimple operator, which over `ℂ` means a diagonalizable operator. The
Casimir element of a nondegenerate form `β` is built from a basis `b` of `L` and the dual basis
`β.dualBasis hβ b`.

The labelled statements that are not stated here have a reason in the handbook.
-/

namespace Math3.A9

open LieAlgebra LieModule

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

/-- An element `x` of `L` is a semisimple element when `ad x` is a semisimple operator on `L`.
Over `ℂ`, and over any perfect field, a semisimple operator on a space of finite dimension is the
same as an operator that is diagonalizable over the algebraic closure. -/
@[book "def:ssla-semisimple-element"]
abbrev SslaSemisimpleElement (x : L) : Prop :=
  Module.End.IsSemisimple (ad k L x)

/-- The Casimir element `c_β = ∑ᵢ (xᵢ)_W (yᵢ)_W` of a nondegenerate form `β` on a module `W`, for
a basis `xᵢ = b i` of `L` with the dual basis `yᵢ` under `β`. -/
@[book "def:ssla-casimir"]
noncomputable def sslaCasimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : LinearMap.BilinForm k L) (hβ : β.Nondegenerate) (b : Module.Basis ι k L)
    (W : Type w) [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W] :
    Module.End k W :=
  ∑ i, toEnd k L W (b i) * toEnd k L W (β.dualBasis hβ b i)

end Math3.A9
