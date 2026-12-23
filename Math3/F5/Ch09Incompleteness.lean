/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F2.Ch10Arithmetic

/-!
# F5 Chapter 9: the incompleteness theorems

The definitions of Chapter 9 of F5 Computability. Formulas of `L_A` are Mathlib's formulas of the
language `paLanguage` of F2, and the bounded formulas are those of `PaDeltaZero`. A block of
quantifiers `∃ y₁ ⋯ ∃ y_n` is Mathlib's `BoundedFormula.exs`, which closes all the bound variables
of a formula.

These statements are not stated here: `thm:ginc-sigma-one-complete`, `prop:ginc-graph`,
`thm:ginc-ce-sigma-one`, `lem:ginc-order`, `thm:ginc-representability`, `prop:ginc-rosser`,
`thm:ginc-undecidable`, `prop:ginc-th-n-not-ce`, `def:ginc-essentially-undecidable`,
`prop:ginc-q-essentially`, `prop:ginc-interpretation`, `prop:ginc-robinson-q`,
`prop:ginc-derivability`, `thm:ginc-lob` and `thm:ginc-tennenbaum`. They have a reason in the
handbook.
-/

namespace Math3.F5

open FirstOrder FirstOrder.Language Math3.F2

universe u

/-- A `Σ₁` formula of `L_A`: `∃ y₁ ⋯ ∃ y_n φ` with `φ` bounded. -/
@[book "def:ginc-sigma-one"]
def GincSigmaOne {α : Type u} (φ : paLanguage.Formula α) : Prop :=
  ∃ (n : ℕ) (δ : paLanguage.BoundedFormula α n), PaDeltaZero δ ∧ φ = δ.exs

/-- A `Π₁` formula of `L_A`: `∀ y₁ ⋯ ∀ y_n φ` with `φ` bounded. -/
@[book "def:ginc-sigma-one"]
def GincPiOne {α : Type u} (φ : paLanguage.Formula α) : Prop :=
  ∃ (n : ℕ) (δ : paLanguage.BoundedFormula α n), PaDeltaZero δ ∧ φ = δ.alls

/-- A relation `R ⊆ ℕ^k` is `Σ₁`: a `Σ₁` formula defines it in the standard model `𝔑`. -/
@[book "def:ginc-sigma-one"]
def GincSigmaOneRel {k : ℕ} (R : Set (Fin k → ℕ)) : Prop :=
  ∃ φ : paLanguage.Formula (Fin k), GincSigmaOne φ ∧ ∀ v, v ∈ R ↔ φ.Realize v

end Math3.F5
