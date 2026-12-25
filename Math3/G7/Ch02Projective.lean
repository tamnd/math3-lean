/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finsupp.Fin
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Basic
import Math3.Core

/-!
# G7 Chapter 2: Projective varieties

The statements of Chapter 2 of G7 Algebraic Varieties. The projective space `ℙⁿ` is
`ℙ k (Fin (n + 1) → k)`, the space of the lines of `kⁿ⁺¹`, and `[a]` is `Projectivization.mk k a`.
A point `p` has the chosen homogeneous coordinates `p.rep`. The ring `S = k[x₀, …, xₙ]` is
`MvPolynomial (Fin (n + 1)) k`, graded by the total degree, and a form is a homogeneous polynomial.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial Topology
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type*) [Field k] (n : ℕ)

/-- The projective `n`-space `ℙⁿ` over `k`, the set of the one-dimensional subspaces of `kⁿ⁺¹`.
The line spanned by `a ≠ 0` is `Projectivization.mk k a h`. -/
@[book "def:pvar-space"]
abbrev PvarSpace : Type _ := ℙ k (Fin (n + 1) → k)

variable {k n}

/-- The standard affine piece `Uᵢ`, the points `[a]` with `aᵢ ≠ 0`. The condition does not depend
on the choice of homogeneous coordinates.

In Lean: the map `φᵢ` is `pvarChart`.

Partial: The claim that `φᵢ` is a bijection, with the inverse that puts the number `1` at the place
`i`, is left out. -/
@[book "def:pvar-piece"]
def pvarPiece (i : Fin (n + 1)) : Set (PvarSpace k n) :=
  {p | p.rep i ≠ 0}

/-- The map `φᵢ : Uᵢ → 𝔸ⁿ`, `[a] ↦ (a₀/aᵢ, …, aᵢ₋₁/aᵢ, aᵢ₊₁/aᵢ, …, aₙ/aᵢ)`. -/
noncomputable def pvarChart (i : Fin (n + 1)) (p : PvarSpace k n) : Fin n → k :=
  fun j => p.rep (i.succAbove j) / p.rep i

/-- The radical of a homogeneous ideal of `S` is homogeneous. -/
@[book "lem:pvar-radical"]
theorem pvar_radical {J : Ideal (MvPolynomial (Fin (n + 1)) k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k)) :
    J.radical.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) k) :=
  hJ.radical

/-- The zero set `V(T) ⊆ ℙⁿ` of a set `T` of forms: the points where every `F ∈ T` vanishes. For
forms the condition does not depend on the homogeneous coordinates. -/
def pvarZero (T : Set (MvPolynomial (Fin (n + 1)) k)) : Set (PvarSpace k n) :=
  {p | ∀ F ∈ T, eval p.rep F = 0}

/-- A projective variety in `ℙⁿ` is a set `V(T)` for a set `T` of forms; the zero set `V(T)` is
`pvarZero T`, and the ideal `I(X)` is `pvarIdeal X`.

In Lean: projective hypersurfaces and the zero set `V(J)` of a homogeneous ideal are not defined
apart. -/
@[book "def:pvar-variety"]
def PvarVariety (X : Set (PvarSpace k n)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin (n + 1)) k), (∀ F ∈ T, ∃ d, F.IsHomogeneous d) ∧ X = pvarZero T

/-- The ideal `I(X)` of the polynomials that vanish at every `a ≠ 0` with `[a] ∈ X`. -/
def pvarIdeal (X : Set (PvarSpace k n)) : Ideal (MvPolynomial (Fin (n + 1)) k) :=
  vanishingIdeal k {a | ∃ h : a ≠ 0, Projectivization.mk k a h ∈ X}

theorem mem_pvarZero {T : Set (MvPolynomial (Fin (n + 1)) k)} {p : PvarSpace k n} :
    p ∈ pvarZero T ↔ ∀ F ∈ T, eval p.rep F = 0 :=
  Iff.rfl

theorem pvarVariety_empty : PvarVariety (∅ : Set (PvarSpace k n)) :=
  ⟨{1}, fun F hF =>
    ⟨0, (Set.mem_singleton_iff.1 hF) ▸ isHomogeneous_one (σ := Fin (n + 1)) (R := k)⟩, by
    ext p
    simp [pvarZero]⟩

theorem pvarVariety_sInter (A : Set (Set (PvarSpace k n))) (hA : ∀ X ∈ A, PvarVariety X) :
    PvarVariety (⋂₀ A) := by
  have hA' : ∀ X ∈ A, ∃ T : Set (MvPolynomial (Fin (n + 1)) k),
      (∀ F ∈ T, ∃ d, F.IsHomogeneous d) ∧ X = pvarZero T := hA
  choose! T hTh hTX using hA'
  refine ⟨⋃ X ∈ A, T X, fun F hF => ?_, ?_⟩
  · obtain ⟨X, hX, hF⟩ := Set.mem_iUnion₂.1 hF
    exact hTh X hX F hF
  · ext p
    rw [Set.mem_sInter, mem_pvarZero]
    constructor
    · intro h F hF
      obtain ⟨X, hX, hF⟩ := Set.mem_iUnion₂.1 hF
      have hp := h X hX
      rw [hTX X hX, mem_pvarZero] at hp
      exact hp F hF
    · intro h X hX
      rw [hTX X hX, mem_pvarZero]
      exact fun F hF => h F (Set.mem_iUnion₂.2 ⟨X, hX, hF⟩)

theorem pvarVariety_union {A B : Set (PvarSpace k n)} (hA : PvarVariety A) (hB : PvarVariety B) :
    PvarVariety (A ∪ B) := by
  obtain ⟨T, hT, rfl⟩ := hA
  obtain ⟨T', hT', rfl⟩ := hB
  refine ⟨{H | ∃ F ∈ T, ∃ G ∈ T', H = F * G}, ?_, ?_⟩
  · rintro _ ⟨F, hF, G, hG, rfl⟩
    obtain ⟨d, hd⟩ := hT F hF
    obtain ⟨e, he⟩ := hT' G hG
    exact ⟨d + e, hd.mul he⟩
  · ext p
    rw [Set.mem_union, mem_pvarZero, mem_pvarZero, mem_pvarZero]
    constructor
    · rintro (h | h) _ ⟨F, hF, G, hG, rfl⟩
      · rw [map_mul, h F hF, zero_mul]
      · rw [map_mul, h G hG, mul_zero]
    · intro h
      by_contra hn
      obtain ⟨hn1, hn2⟩ := not_or.1 hn
      push Not at hn1 hn2
      obtain ⟨F, hF, hF0⟩ := hn1
      obtain ⟨G, hG, hG0⟩ := hn2
      have h0 := h (F * G) ⟨F, hF, G, hG, rfl⟩
      rw [map_mul] at h0
      exact mul_ne_zero hF0 hG0 h0

variable (k n) in
/-- The Zariski topology on `ℙⁿ`, whose closed sets are the projective varieties
(`pvar_isClosed_iff`). A projective variety carries the topology of a subset, the topology of the
subtype. -/
@[book "def:pvar-topology", instance_reducible]
def pvarZariski : TopologicalSpace (PvarSpace k n) :=
  TopologicalSpace.ofClosed {X | PvarVariety X} pvarVariety_empty pvarVariety_sInter
    fun _ hA _ hB => pvarVariety_union hA hB

theorem pvar_isClosed_iff (X : Set (PvarSpace k n)) :
    IsClosed[pvarZariski k n] X ↔ PvarVariety X := by
  rw [← @isOpen_compl_iff _ X (pvarZariski k n)]
  change Xᶜᶜ ∈ {X | PvarVariety X} ↔ _
  rw [compl_compl]
  exact Iff.rfl

/-- The affine cone `C(X) = {0} ∪ {a ≠ 0 : [a] ∈ X}` over a set `X ⊆ ℙⁿ`. -/
@[book "def:pvar-cone"]
def pvarCone (X : Set (PvarSpace k n)) : Set (Fin (n + 1) → k) :=
  {a | a = 0 ∨ ∃ h : a ≠ 0, Projectivization.mk k a h ∈ X}

/-- The homogenization `fʰ = x₀ᵈ f(x₁/x₀, …, xₙ/x₀)` of a polynomial `f` of degree `d`: each
monomial `xᵐ` of `f` becomes `x₀^(d - |m|) xᵐ`.

In Lean: the dehomogenization `F(1, x₁, …, xₙ)` of a form is `pvarDehomogenize`. -/
@[book "def:pvar-homogenization"]
noncomputable def pvarHomogenize (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin (n + 1)) k :=
  ∑ m ∈ f.support, monomial (Finsupp.cons (f.totalDegree - m.degree) m) (f.coeff m)

/-- The dehomogenization `F(1, x₁, …, xₙ)` of a polynomial `F` of `S`. -/
noncomputable def pvarDehomogenize (F : MvPolynomial (Fin (n + 1)) k) : MvPolynomial (Fin n) k :=
  aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) k) F

/-- The point `[1 : a₁ : ⋯ : aₙ]` of the piece `U₀` for `a ∈ kⁿ`. -/
def pvarEmbed (a : Fin n → k) : PvarSpace k n :=
  Projectivization.mk k (Fin.cons 1 a : Fin (n + 1) → k) fun h => by simpa using congrFun h 0

/-- The projective closure `X̄` of an affine variety `X ⊆ 𝔸ⁿ = U₀`, the closure of `X` in `ℙⁿ`.
The points at infinity of `X` are the points of `X̄` with `x₀ = 0`.

In Lean: `X` is any subset of `kⁿ`, and the points at infinity are `pvarAtInfinity`. -/
@[book "def:pvar-closure"]
def pvarClosure (X : Set (Fin n → k)) : Set (PvarSpace k n) :=
  closure[pvarZariski k n] (pvarEmbed '' X)

/-- The points at infinity of `X ⊆ 𝔸ⁿ`, the points of `X̄` with `x₀ = 0`. -/
def pvarAtInfinity (X : Set (Fin n → k)) : Set (PvarSpace k n) :=
  {p | p ∈ pvarClosure X ∧ p.rep 0 = 0}

/-- The twisted cubic, the set of the points `[s³ : s²t : st² : t³]` of `ℙ³` for `(s, t) ≠ 0`.

In Lean: the images under projective maps of `ℙ³`, also called twisted cubics, are not
defined. -/
@[book "def:pvar-twisted-cubic"]
def pvarTwistedCubic : Set (PvarSpace k 3) :=
  {q | ∃ s t : k, ∃ h : ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3] ≠ 0,
    q = Projectivization.mk k ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3] h}

/-- Points `p₁, …, pₘ` of `ℙⁿ` are in general linear position if any `n + 1` of them are
independent, that is their coordinate vectors are a basis of `kⁿ⁺¹`.

In Lean: the conditions `n ≥ 1` and `m ≥ n + 1` are not part of the definition. -/
@[book "def:pvar-general-position"]
def PvarGeneralPosition {m : ℕ} (p : Fin m → PvarSpace k n) : Prop :=
  ∀ s : Fin (n + 1) ↪ Fin m, Projectivization.Independent (p ∘ s)

/-- Over a finite field with `q` elements, `ℙⁿ` has `1 + q + ⋯ + qⁿ = (qⁿ⁺¹ - 1)/(q - 1)` points.
In particular a line has `q + 1` points and the plane has `q² + q + 1`.

In Lean: `q` is `Nat.card k`, the quotient is the one of natural numbers, and the line and the plane
are `ℙ¹` and `ℙ²`. -/
@[book "prop:pvar-count-space"]
theorem pvar_count_space [Finite k] :
    Nat.card (PvarSpace k n) = ∑ i ∈ Finset.range (n + 1), Nat.card k ^ i ∧
      Nat.card (PvarSpace k n) = (Nat.card k ^ (n + 1) - 1) / (Nat.card k - 1) ∧
      Nat.card (PvarSpace k 1) = Nat.card k + 1 ∧
      Nat.card (PvarSpace k 2) = Nat.card k ^ 2 + Nat.card k + 1 := by
  have h (m : ℕ) : Nat.card (PvarSpace k m) = ∑ i ∈ Finset.range (m + 1), Nat.card k ^ i :=
    Projectivization.card_of_finrank (k := k) (h := Module.finrank_fin_fun (R := k))
  refine ⟨h n, (h n).trans (Nat.geomSum_eq Finite.one_lt_card _), ?_, ?_⟩
  · rw [h, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  · rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring

end Math3.G7
