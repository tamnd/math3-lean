/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Antichain
import Mathlib.Order.Grade
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Partition.Finpartition
import Math3.Core

/-!
# D2 Chapter 9: Posets, Incidence Algebras and Möbius Inversion

The statements of Chapter 9 of D2 Combinatorics. A poset is a type with `PartialOrder`, and a
locally finite poset also has `LocallyFiniteOrder`, so that each interval `[s, t]` is the finite
set `Finset.Icc s t`. The incidence algebra is Mathlib's `IncidenceAlgebra ℚ P`, with the zeta
function `IncidenceAlgebra.zeta` and the Möbius function `IncidenceAlgebra.mu`.

These statements are not stated here: the intervals of the partition lattice
`prop:mob-partition-intervals`, the claim on chains of `prop:mob-zeta-powers`, the general case of
`thm:mob-incidence-inverse`, the converse directions of `thm:mob-inversion-below` and
`thm:mob-inversion-above`, the divisor lattice `thm:mob-divisor`, the subspace lattice
`thm:mob-subspace`, the Möbius function of the partition lattice `thm:mob-partition-lattice`, the
connected graphs `prop:mob-connected-graphs`, Hall's theorem `thm:mob-hall`, the primitive roots
`lem:mob-primitive`, the count of Lyndon words `thm:mob-lyndon-count`, and the irreducible
polynomials `cor:mob-irreducible-count`.
-/

namespace Math3.D2

open Finset

/-! ### Posets and lattices -/

/-- A chain in a poset `P` is a subset `C ⊆ P` in which each two elements are comparable: `s ≤ t` or
`t ≤ s`.

In Lean: Mathlib's `IsChain (· ≤ ·) C`.

Partial: The length of a finite chain and the maximal chains are left out. -/
@[book "def:mob-chain"]
def IsChainBook {P : Type*} [Preorder P] (C : Set P) : Prop :=
  IsChain (· ≤ ·) C

/-- An antichain in a poset `P` is a subset `A ⊆ P` in which no two different elements are
comparable. -/
@[book "def:mob-antichain"]
def IsAntichainBook {P : Type*} [Preorder P] (A : Set P) : Prop :=
  IsAntichain (· ≤ ·) A

/-- Let `P` be a poset and `s ≤ t` in `P`. The interval `[s, t]` is the set of the `u ∈ P` with
`s ≤ u ≤ t`, with the order of `P`. -/
@[book "def:mob-interval"]
def intervalBook {P : Type*} [Preorder P] (s t : P) : Set P :=
  Set.Icc s t

/-- A poset is locally finite if each of its intervals is a finite set.

In Lean: a `Prop`. Mathlib's class `LocallyFiniteOrder` gives the intervals as finite sets, and so
it makes a poset locally finite, by `isLocallyFiniteBook_of_locallyFiniteOrder`. -/
@[book "def:mob-locally-finite"]
def IsLocallyFiniteBook (P : Type*) [Preorder P] : Prop :=
  ∀ s t : P, (Set.Icc s t).Finite

theorem isLocallyFiniteBook_of_locallyFiniteOrder (P : Type*) [Preorder P]
    [LocallyFiniteOrder P] : IsLocallyFiniteBook P :=
  fun s t => Set.finite_Icc s t

/-- A finite poset `P` with a least element `0̂` is graded of rank `n` if each maximal chain of `P`
has length `n`. Its rank function `ρ` gives to each `t ∈ P` the length of a maximal chain of the
interval `[0̂, t]`.

In Lean: the rank function, as Mathlib's class `GradeOrder ℕ P`: the function `grade ℕ` is strictly
monotone and goes up by 1 along each cover.

Partial: The condition that each maximal chain has the length `n` is left out. -/
abbrev GradedBook (P : Type*) [Preorder P] : Type _ :=
  GradeOrder ℕ P

/-- A lattice is a poset `L` in which each two elements `s, t` have a least upper bound `s ∨ t`,
their join, and a greatest lower bound `s ∧ t`, their meet.

In Lean: Mathlib's class `Lattice L`, with `s ⊔ t` and `s ⊓ t`. -/
@[book "def:mob-lattice"]
abbrev LatticeBook (L : Type*) : Type _ :=
  Lattice L

/-- Let `σ` and `τ` be set partitions of `[n]`. Then `σ` refines `τ`, written `σ ≤ τ`, if each block
of `σ` lies inside a block of `τ`. The set partitions of `[n]` ordered by refinement form the
partition lattice `Π_n`.

In Lean: Mathlib's `Finpartition` of the set `Fin n`, with its order of refinement. The join of two
partitions is not part of this definition. -/
@[book "def:mob-partition-lattice"]
abbrev PartitionLatticeBook (n : ℕ) : Type :=
  Finpartition (univ : Finset (Fin n))

/-! ### The incidence algebra -/

/-- Let `P` be a locally finite poset. The incidence algebra `I(P)` is the set of the functions `f`
that give a rational number `f(s, t)` to each pair `s ≤ t` in `P`, with the convolution
`(f g)(s, t) = ∑_{s ≤ u ≤ t} f(s, u) g(u, t)`.

In Lean: Mathlib's `IncidenceAlgebra ℚ P`, whose functions are 0 off the pairs `s ≤ t`. -/
@[book "def:mob-incidence-algebra"]
abbrev IncidenceAlgebraBook (P : Type*) [LE P] : Type _ :=
  IncidenceAlgebra ℚ P

/-- The zeta function of a locally finite poset `P` is the function `ζ ∈ I(P)` with `ζ(s, t) = 1`
for all `s ≤ t`. -/
@[book "def:mob-zeta"]
def zetaBook (P : Type*) [LE P] [DecidableLE P] : IncidenceAlgebraBook P :=
  IncidenceAlgebra.zeta ℚ

/-- Let `s ≤ t` in a locally finite poset, and let `k ≥ 1`. Then `ζ^k(s, t)` is the number of
multichains `s = u_0 ≤ u_1 ≤ ⋯ ≤ u_k = t`, and `(ζ - δ)^k(s, t)` is the number of chains
`s = u_0 < u_1 < ⋯ < u_k = t`.

In Lean: the case `k = 2`, `ζ^2(s, t) = |[s, t]|`.

Partial: The case of a general `k` in part 1 and part 2 on the powers of `ζ - δ` are left out. -/
theorem zeta_powers_book (P : Type*) [Preorder P] [LocallyFiniteOrder P] [DecidableLE P]
    (s t : P) : (zetaBook P * zetaBook P) s t = #(Icc s t) :=
  IncidenceAlgebra.zeta_mul_zeta s t

/-- Let `P` be a locally finite poset. The Möbius function of `P` is the inverse `μ = ζ⁻¹` of its
zeta function in `I(P)`.

In Lean: Mathlib's `IncidenceAlgebra.mu`, defined by the recursion of `prop:mob-recursion`. It is
the inverse of `ζ` by `incidence_inverse_book`. -/
@[book "def:mob-mobius"]
def muBook (P : Type*) [Preorder P] [LocallyFiniteOrder P] [DecidableEq P] :
    IncidenceAlgebraBook P :=
  IncidenceAlgebra.mu ℚ

/-- Let `P` be a locally finite poset and `f ∈ I(P)`. Then `f` has an inverse in `I(P)` if and only
if `f(s, s) ≠ 0` for each `s ∈ P`. The inverse `g` is unique, with `f g = g f = δ`.

In Lean: the case `f = ζ`, with the inverse `μ` on both sides.

Partial: The case of a general `f` in the incidence algebra, with the condition `f(s, s) ≠ 0`, the
uniqueness and the recursion for the inverse, is left out. -/
theorem incidence_inverse_book (P : Type*) [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    [DecidableLE P] : muBook P * zetaBook P = 1 ∧ zetaBook P * muBook P = 1 := by
  unfold muBook zetaBook
  exact ⟨by rw [IncidenceAlgebra.mu_mul_zeta], by rw [IncidenceAlgebra.zeta_mul_mu]⟩

/-- Let `P` be a locally finite poset. Then `μ(s, s) = 1` for each `s`, and for `s < t`,
`μ(s, t) = -∑_{s ≤ u < t} μ(s, u) = -∑_{s < u ≤ t} μ(u, t)`. In particular `μ(s, t) = -1` when `t`
covers `s`. -/
@[book "prop:mob-recursion"]
theorem recursion_book {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (s t : P) (hst : s < t) :
    muBook P s s = 1 ∧ muBook P s t = -∑ u ∈ Ico s t, muBook P s u ∧
      muBook P s t = -∑ u ∈ Ioc s t, muBook P u t ∧ (s ⋖ t → muBook P s t = -1) := by
  refine ⟨IncidenceAlgebra.mu_self s, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hst.ne,
    IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne hst.ne, fun h => ?_⟩
  have hI : Ico s t = {s} := Finset.coe_injective (by simpa using h.Ico_eq)
  rw [muBook, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hst.ne, hI, sum_singleton,
    IncidenceAlgebra.mu_self]

/-! ### Möbius inversion -/

/-- Let `P` be a poset in which each set `{s : s ≤ t}` is finite, and let `f, g : P → ℚ`. Then
`g(t) = ∑_{s ≤ t} f(s)` for all `t` if and only if `f(t) = ∑_{s ≤ t} g(s) μ(s, t)` for all `t`.

In Lean: the direction from `g` to `f`, for a locally finite poset with a least element.

Partial: The converse, from `f` to `g`, and the posets without a least element are left out. -/
theorem inversion_below_book {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [DecidableEq P] (f g : P → ℚ) (h : ∀ t, g t = ∑ s ∈ Iic t, f s) (t : P) :
    f t = ∑ s ∈ Iic t, g s * muBook P s t := by
  rw [IncidenceAlgebra.moebius_inversion_bot f g h t]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- Let `P` be a poset in which each set `{t : t ≥ s}` is finite, and let `f, g : P → ℚ`. Then
`g(s) = ∑_{t ≥ s} f(t)` for all `s` if and only if `f(s) = ∑_{t ≥ s} μ(s, t) g(t)` for all `s`.

In Lean: the direction from `g` to `f`, for a locally finite poset with a greatest element.

Partial: The converse, from `f` to `g`, and the posets without a greatest element are left out. -/
theorem inversion_above_book {P : Type*} [PartialOrder P] [OrderTop P] [LocallyFiniteOrder P]
    [DecidableEq P] (f g : P → ℚ) (h : ∀ s, g s = ∑ t ∈ Ici s, f t) (s : P) :
    f s = ∑ t ∈ Ici s, muBook P s t * g t :=
  IncidenceAlgebra.moebius_inversion_top f g h s

/-- Let `P` and `Q` be locally finite posets. The Möbius function of `P × Q` is
`μ_{P × Q}((s, s'), (t, t')) = μ_P(s, t) μ_Q(s', t')`. -/
@[book "thm:mob-product"]
theorem product_book {P Q : Type*} [PartialOrder P] [PartialOrder Q] [LocallyFiniteOrder P]
    [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q] [DecidableLE P] [DecidableLE Q]
    (s t : P) (s' t' : Q) :
    muBook (P × Q) (s, s') (t, t') = muBook P s t * muBook Q s' t' := by
  unfold muBook
  rw [← IncidenceAlgebra.mu_prod_mu ℚ (α := P) (β := Q), IncidenceAlgebra.prod_mk]

/-! ### Computing Möbius functions -/

/-- For subsets `S ⊆ T` of a finite set, `μ(S, T) = (-1)^{|T \ S|}`.

In Lean: the poset of the finite subsets `Finset α`. -/
@[book "thm:mob-boolean"]
theorem boolean_book {α : Type*} [DecidableEq α] (S T : Finset α) (h : S ⊆ T) :
    muBook (Finset α) S T = (-1) ^ #(T \ S) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases eq_or_ne S T with rfl | hne
    · simp [muBook]
    · have hdisj : ∀ V ∈ (T \ S).powerset, Disjoint S V := fun V hV =>
        Finset.disjoint_of_subset_right (Finset.mem_powerset.1 hV) Finset.disjoint_sdiff
      have hne' : (T \ S).Nonempty :=
        Finset.sdiff_nonempty.2 fun hTS => hne (Finset.Subset.antisymm h hTS)
      have hsum : ∑ U ∈ Icc S T, ((-1 : ℚ) ^ #(U \ S)) = 0 := by
        rw [Finset.Icc_eq_image_powerset h, Finset.sum_image]
        · calc ∑ V ∈ (T \ S).powerset, (-1 : ℚ) ^ #((S ∪ V) \ S)
              = ∑ V ∈ (T \ S).powerset, (-1 : ℚ) ^ #V :=
                Finset.sum_congr rfl fun V hV => by
                  rw [Finset.union_sdiff_cancel_left (hdisj V hV)]
            _ = 0 := by exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hne'
        · intro V hV W hW hVW
          rw [← Finset.union_sdiff_cancel_left (hdisj V hV),
            ← Finset.union_sdiff_cancel_left (hdisj W hW)]
          exact congrArg (· \ S) hVW
      rw [Finset.Icc_eq_cons_Ico h, Finset.sum_cons] at hsum
      have hrec : ∑ U ∈ Ico S T, IncidenceAlgebra.mu ℚ S U =
          ∑ U ∈ Ico S T, (-1 : ℚ) ^ #(U \ S) :=
        Finset.sum_congr rfl fun U hU => by
          rw [Finset.mem_Ico] at hU
          exact ih U hU.2 hU.1
      unfold muBook
      rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hne, hrec]
      linarith

/-- Let `A_1, …, A_n` be subsets of a finite set `U`. For `J ⊆ [n]` let `A_J` be the intersection of
the `A_i` with `i ∈ J`, with `A_∅ = U`. Then `|U \ ⋃ A_i| = ∑_{J ⊆ [n]} (-1)^{|J|} |A_J|`.

In Lean: Mathlib's `Finset.inclusion_exclusion_card_inf_compl`, with `U` the finite type `α` and an
index set `s`. The set `U \ ⋃ A_i` is the intersection of the complements `A_iᶜ`. -/
@[book "prop:mob-inclusion-exclusion"]
theorem mob_inclusion_exclusion_book {ι α : Type*} [Fintype α] [DecidableEq α] (s : Finset ι)
    (A : ι → Finset α) :
    #(s.inf fun i => (A i)ᶜ) = ∑ J ∈ s.powerset, (-1 : ℤ) ^ #J * #(J.inf A) :=
  Finset.inclusion_exclusion_card_inf_compl s A

/-- For each `n ≥ 1`, `∑_{d ∣ n} φ(d) = n`. Hence
`φ(n) = ∑_{d ∣ n} μ(d) n/d = n ∏_{p ∣ n} (1 - 1/p)`, where the product runs over the primes that
divide `n`.

In Lean: the sum `∑_{d ∣ n} μ(d) n/d` runs over the pairs `(d, n/d)` of
`Nat.divisorsAntidiagonal n`, with Mathlib's arithmetic Möbius function
`ArithmeticFunction.moebius`. -/
@[book "prop:mob-totient-sum"]
theorem totient_sum_book (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, Nat.totient d = n ∧
      (Nat.totient n : ℤ) = ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * x.2 ∧
      (Nat.totient n : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  refine ⟨Nat.sum_totient n, ?_, Nat.totient_eq_mul_prod_factors n⟩
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d => (Nat.totient d : ℤ)) (g := fun m => (m : ℤ))).1
    (fun m _ => by exact_mod_cast Nat.sum_totient m) n hn
  exact h.symm

/-! ### Lyndon words -/

/-- A word `w` of length `n ≥ 1` is primitive if it is not a power `u^m = u u ⋯ u` of a shorter word
`u` with `m ≥ 2`.

In Lean: a word is a list. -/
@[book "def:mob-lyndon"]
def IsPrimitiveWordBook {α : Type*} (w : List α) : Prop :=
  w ≠ [] ∧ ∀ (u : List α) (m : ℕ), 2 ≤ m → w ≠ (List.replicate m u).flatten

/-- A Lyndon word is a primitive word that is smaller in the dictionary order than each of its other
rotations.

In Lean: the dictionary order is the order `<` of lists.

Partial: The primitive necklaces, the classes of the primitive words under rotation, are left
out. -/
@[book "def:mob-lyndon"]
def IsLyndonWordBook {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  IsPrimitiveWordBook w ∧ ∀ k, 0 < k → k < w.length → w < w.rotate k

end Math3.D2
