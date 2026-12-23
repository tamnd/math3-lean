/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Math3.G7.Ch04Dimension

/-!
# G7 Chapter 7: Bézout's theorem

The statements of Chapter 7 of G7 Algebraic Varieties. The intersection number of two plane
curves `f, g ∈ k[x, y]` at `p ∈ 𝔸²` is the dimension of `𝒪_{𝔸², p}/(f, g)`, where `𝒪_{𝔸², p}` is
the localization of `MvPolynomial (Fin 2) k` at the ideal of `p`. The Hilbert function of a
projective variety counts the forms of each degree modulo `I(X)`, and the degree is read off its
Hilbert polynomial.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

/-- The intersection number `i_p(f, g) = dim_k 𝒪_{𝔸², p}/(f, g)` of `f, g ∈ k[x, y]` at
`p ∈ 𝔸²`, a number `≥ 0` or `∞`.

In Lean: for polynomials in `k[x, y]` at a point of `𝔸²`.

Partial: The number `i_p(F, G)` of two forms at a point of `ℙ²` is left out. -/
@[book "def:bzt-number"]
noncomputable def bztNumber (p : Fin 2 → k) (f g : MvPolynomial (Fin 2) k) : ℕ∞ :=
  Cardinal.toENat <| Module.rank k <|
    Localization.AtPrime (pointToPoint (k := k) p).asIdeal ⧸
      Ideal.map (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.AtPrime (pointToPoint (k := k) p).asIdeal)) (Ideal.span {f, g})

/-- Rules 4 and 7 for the intersection number: `i_p(f, g) = i_p(g, f)`, and
`i_p(f, g + af) = i_p(f, g)`.

In Lean: rules 4 and 7. Rule 7 holds for each `a`, with no condition `g + af ≠ 0`.

Partial: Rules 1, 2, 3, 5 and 6 and the uniqueness of a function with the seven rules are left
out. -/
theorem bzt_rules (p : Fin 2 → k) (f g : MvPolynomial (Fin 2) k) :
    bztNumber p f g = bztNumber p g f ∧
      ∀ a : MvPolynomial (Fin 2) k, bztNumber p f (g + a * f) = bztNumber p f g := by
  refine ⟨?_, fun a => ?_⟩
  · rw [bztNumber, bztNumber, Set.pair_comm]
  · rw [bztNumber, bztNumber, Ideal.span_pair_add_mul_left]

/-- The Hilbert function of `X ⊆ ℙⁿ`: `m ↦ dim_k (S/I(X))_m = dim_k S_m - dim_k I(X)_m`. -/
noncomputable def bztHilbertFn (X : Set (PvarSpace k n)) (m : ℕ) : ℕ :=
  Module.finrank k (homogeneousSubmodule (Fin (n + 1)) k m) -
    Module.finrank k
      ((pvarIdeal X).restrictScalars k ⊓ homogeneousSubmodule (Fin (n + 1)) k m : Submodule k _)

/-- `P` is the Hilbert polynomial `P_X` of `X ⊆ ℙⁿ`: `P(m) = dim_k (S/I(X))_m` for all large `m`.

In Lean: `X` is any subset of `ℙⁿ`, and the existence of `P_X` is not stated. -/
@[book "def:bzt-hilbert-polynomial"]
def BztHilbertPolynomial (X : Set (PvarSpace k n)) (P : Polynomial ℚ) : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, P.eval (m : ℚ) = bztHilbertFn X m

/-- `δ` is the degree of the projective variety `X` of dimension `r`: `δ = r!` times the leading
coefficient of `P_X`.

In Lean: `X` is a nonempty projective variety of finite dimension `r` with Hilbert polynomial `P`
of degree `r`; the facts that `P_X` exists, has degree `r` and gives an integer `δ ≥ 1` are not
stated. -/
@[book "def:bzt-degree"]
def BztDegree (X : Set (PvarSpace k n)) (δ : ℚ) : Prop :=
  PvarVariety X ∧ X.Nonempty ∧ ∃ (r : ℕ) (P : Polynomial ℚ), vdimDim X = r ∧
    BztHilbertPolynomial X P ∧ P.natDegree = r ∧ δ = r.factorial * P.leadingCoeff

/-- The multiplicity `i_Z(X, F)` of a component `Z` of `X ∩ V(F)`: the length of the localization
of `S/(I(X) + (F))` at the prime `I(Z)`, written as `S_{I(Z)}/(I(X) + (F))S_{I(Z)}`.

In Lean: `X`, `Z` and `F` are any subsets and any polynomial with `I(Z)` prime; the conditions that
`X` is irreducible of dimension at least `1`, that `F` is a form not `0` on `X`, and that `Z` is a
component of `X ∩ V(F)` are not part of the definition. -/
@[book "def:bzt-component-multiplicity"]
noncomputable def bztComponentMult (X Z : Set (PvarSpace k n)) [(pvarIdeal Z).IsPrime]
    (F : MvPolynomial (Fin (n + 1)) k) : ℕ∞ :=
  Module.length (Localization.AtPrime (pvarIdeal Z))
    (Localization.AtPrime (pvarIdeal Z) ⧸
      Ideal.map (algebraMap (MvPolynomial (Fin (n + 1)) k) (Localization.AtPrime (pvarIdeal Z)))
        (pvarIdeal X ⊔ Ideal.span {F}))

end Math3.G7
