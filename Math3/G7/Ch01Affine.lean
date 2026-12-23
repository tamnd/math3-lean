/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# G7 Chapter 1: Affine varieties and the Nullstellensatz in geometry

The statements of Chapter 1 of G7 Algebraic Varieties. A point of `𝔸ⁿ` is a function
`Fin n → k`, a polynomial is an element of `MvPolynomial (Fin n) k`, and its value at `a` is
`MvPolynomial.eval a f`. The sets `V(J)` and `I(X)` are `MvPolynomial.zeroLocus k J` and
`MvPolynomial.vanishingIdeal k X`. A function on a variety `X` is given by a polynomial.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open MvPolynomial Topology

variable (k : Type*) [Field k] (n : ℕ)

/-- Affine `n`-space `𝔸ⁿ = kⁿ` over `k`, the set of the points `(a₁, …, aₙ)`. Its functions are
the polynomials of `MvPolynomial (Fin n) k`, with the value `MvPolynomial.eval a f` at `a`. -/
@[book "def:avar-affine-space"]
abbrev AvarAffineSpace : Type _ := Fin n → k

/-- The Zariski topology of `𝔸ⁿ`, induced from the prime spectrum of `k[x₁, …, xₙ]` by the map
`a ↦ 𝔪_a`. Its closed sets are the sets `V(S)` of the common zeros of a set `S` of polynomials
(`avar_isClosed_iff`), that is the affine varieties in `𝔸ⁿ`. The Zariski topology of a variety
`X ⊆ 𝔸ⁿ` is its topology as a subspace, the topology of the subtype `X`. -/
@[book "def:avar-topology", instance_reducible]
noncomputable def avarZariski : TopologicalSpace (Fin n → k) :=
  TopologicalSpace.induced (pointToPoint (k := k)) inferInstance

variable {k n}

/-- A point lies over the zero set of `S` in the spectrum exactly when it is a common zero of
`S`. -/
theorem avar_mem_preimage_zeroLocus (S : Set (MvPolynomial (Fin n) k)) (x : Fin n → k) :
    x ∈ pointToPoint (k := k) ⁻¹' PrimeSpectrum.zeroLocus S ↔ ∀ p ∈ S, aeval x p = 0 :=
  show (∀ p ∈ S, p ∈ vanishingIdeal k {x}) ↔ _ from
    forall₂_congr fun p _ => mem_vanishingIdeal_singleton_iff x p

/-- The closed sets of the Zariski topology of `𝔸ⁿ` are the zero sets `V(S)`. -/
theorem avar_isClosed_iff (X : Set (Fin n → k)) :
    IsClosed[avarZariski k n] X ↔
      ∃ S : Set (MvPolynomial (Fin n) k), X = {x | ∀ p ∈ S, aeval x p = 0} := by
  rw [avarZariski, isClosed_induced_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).1 ht
    exact ⟨S, Set.ext fun x => avar_mem_preimage_zeroLocus S x⟩
  · rintro ⟨S, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus S, PrimeSpectrum.isClosed_zeroLocus S,
      Set.ext fun x => avar_mem_preimage_zeroLocus S x⟩

/-- An affine variety `X ⊆ 𝔸ⁿ` is irreducible if it is closed and an irreducible topological
space in the Zariski topology: it is not empty and not a union of two closed subsets that both
differ from `X`. -/
@[book "def:avar-irreducible"]
def AvarIrreducible (X : Set (Fin n → k)) : Prop :=
  IsClosed[avarZariski k n] X ∧ @IsIrreducible _ (avarZariski k n) X

/-- The dictionary for `X = 𝔸ⁿ` over an algebraically closed field: `I(V(J)) = rad(J)` for every
ideal `J`, and the maximal ideals are the ideals `𝔪_p = I({p})` of the points.

In Lean: the case `X = 𝔸ⁿ` of parts 1 and 3 only; the bijection with the closed subvarieties,
part 2 on prime ideals, part 4 on `k[X]/I_X(Y)` and the case of a general variety `X` are not
stated. -/
@[book "thm:avar-dictionary"]
theorem avar_dictionary [IsAlgClosed k] :
    (∀ J : Ideal (MvPolynomial (Fin n) k), vanishingIdeal k (zeroLocus k J) = J.radical) ∧
      ∀ J : Ideal (MvPolynomial (Fin n) k),
        J.IsMaximal ↔ ∃ p : Fin n → k, J = vanishingIdeal k {p} :=
  ⟨vanishingIdeal_zeroLocus_eq_radical, fun _ => isMaximal_iff_eq_vanishingIdeal_singleton⟩

/-- An affine hypersurface in `𝔸ⁿ` is a set `V(f)` for a polynomial `f` that is not constant,
that is of positive total degree. -/
@[book "def:avar-hypersurface"]
def AvarHypersurface (X : Set (Fin n → k)) : Prop :=
  ∃ f : MvPolynomial (Fin n) k, 0 < f.totalDegree ∧ X = {a | eval a f = 0}

/-- A polynomial map of varieties `φ : X → Y` for `X ⊆ 𝔸ⁿ` and `Y ⊆ 𝔸ᵐ`: there are polynomials
`f₁, …, fₘ` with `φ(p) = (f₁(p), …, fₘ(p))` for `p ∈ X`, and `φ` maps `X` into `Y`.

In Lean: the pullback `φ^*g = g ∘ φ` is composition of functions, and isomorphisms are not
defined. -/
@[book "def:avar-polynomial-map"]
def AvarPolynomialMap {m : ℕ} (X : Set (Fin n → k)) (Y : Set (Fin m → k))
    (φ : (Fin n → k) → Fin m → k) : Prop :=
  (∃ f : Fin m → MvPolynomial (Fin n) k, ∀ p ∈ X, φ p = fun i => eval p (f i)) ∧
    Set.MapsTo φ X Y

/-- The product `X × Y ⊆ 𝔸ⁿ⁺ᵐ` of `X ⊆ 𝔸ⁿ` and `Y ⊆ 𝔸ᵐ`: the points whose first `n`
coordinates form a point of `X` and whose last `m` coordinates form a point of `Y`. Its topology
is the Zariski topology of `𝔸ⁿ⁺ᵐ`. -/
@[book "def:avar-product"]
def avarProduct {m : ℕ} (X : Set (Fin n → k)) (Y : Set (Fin m → k)) : Set (Fin (n + m) → k) :=
  {z | (fun i => z (Fin.castAdd m i)) ∈ X ∧ (fun j => z (Fin.natAdd n j)) ∈ Y}

/-- The principal open set `D(f) = X \ V(f)` of the points of `X` where `f` does not vanish. -/
@[book "def:avar-principal"]
def avarPrincipal (X : Set (Fin n → k)) (f : MvPolynomial (Fin n) k) : Set (Fin n → k) :=
  {p | p ∈ X ∧ eval p f ≠ 0}

/-- The points of the nodal cubic `C : y² = x³ + x²`. The map `t ↦ (t² - 1, t³ - t)` sends `k`
onto `C`; a point `(a, b)` of `C` with `a ≠ 0` comes only from `t = b / a`; and the only point of
`C` with `a = 0` is the origin, which comes from `t = 1` and `t = -1`. -/
@[book "prop:avar-node-points"]
theorem avar_node_points :
    (∀ a b : k, b ^ 2 = a ^ 3 + a ^ 2 ↔ ∃ t : k, a = t ^ 2 - 1 ∧ b = t ^ 3 - t) ∧
      (∀ a b t : k, a ≠ 0 → a = t ^ 2 - 1 → b = t ^ 3 - t → t = b / a) ∧
      (∀ b : k, b ^ 2 = 0 ^ 3 + 0 ^ 2 → b = 0) ∧
      ∀ t : k, (0 = t ^ 2 - 1 ∧ (0 : k) = t ^ 3 - t) ↔ t = 1 ∨ t = -1 := by
  refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, fun a b t ha h1 h2 => ?_, fun b h => ?_, fun t => ?_⟩
  · by_cases ha : a = 0
    · subst ha
      refine ⟨1, by ring, ?_⟩
      have hb : b ^ 2 = 0 := by linear_combination h
      rw [pow_eq_zero_iff two_ne_zero |>.1 hb]
      ring
    · have hb2 : (b / a) ^ 2 = a + 1 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 ha), h]
        ring
      refine ⟨b / a, by rw [hb2]; ring, ?_⟩
      rw [show (b / a) ^ 3 - b / a = b / a * ((b / a) ^ 2 - 1) by ring, hb2,
        add_sub_cancel_right]
      field_simp
  · rintro ⟨t, rfl, rfl⟩
    ring
  · rw [eq_div_iff ha, h1, h2]
    ring
  · exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linear_combination h)
  · constructor
    · rintro ⟨h, -⟩
      have h' : (t - 1) * (t + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 h' with h' | h'
      · exact Or.inl (by linear_combination h')
      · exact Or.inr (by linear_combination h')
    · rintro (rfl | rfl) <;> constructor <;> ring

end Math3.G7
