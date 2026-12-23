/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Combinatorics.Enumerative.Schroder
import Mathlib.RingTheory.PowerSeries.Schroder
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.Cycle
import Mathlib.SetTheory.Cardinal.Finite
import Math3.Core
import Math3.D2.Ch01Involutions

/-!
# D2 Chapter 7: The Symbolic Method

The statements of Chapter 7 of D2 Combinatorics. A combinatorial class is a type `α` with a size
function `size : α → ℕ` whose fibers are finite. For a class with finitely many objects the
generating function is the sum `∑ a, X ^ size a` over the objects, as in the first sum of
`eq:smb-class-gf`, and the constructions are stated in this form.

These statements are not stated here: the sum and the product of infinite classes in
`thm:smb-sum-product`, the sequence construction `thm:smb-sequence`, the rules
`lem:smb-exp-log`, the multiset construction `thm:smb-multiset` with `cor:smb-partitions-again`, the
form with `exp` of `thm:smb-powerset`, the series of the cycle construction `thm:smb-cycle`, the
Motzkin numbers `prop:smb-motzkin`, the Narayana formula `prop:smb-narayana`, and the rooted trees
`thm:smb-rooted-trees` and `thm:smb-otter`.
-/

namespace Math3.D2

open Finset PowerSeries

/-! ### Classes, sums and products -/

/-- A combinatorial class is a set `𝒜` with a size function from `𝒜` to the integers `n ≥ 0` such
that each set `𝒜_n` of the objects of size `n` is finite. Its counting sequence is `a_n = |𝒜_n|`,
and its generating function is `A(x) = ∑_{α ∈ 𝒜} x^{|α|} = ∑_{n ≥ 0} a_n x^n`.

In Lean: the class is a type `α` with `size : α → ℕ`, and `IsClassBook size` says that the fibers
are finite. The generating function is `classGFBook size`, with the coefficient `Nat.card 𝒜_n`. -/
@[book "def:smb-class"]
def IsClassBook {α : Type*} (size : α → ℕ) : Prop :=
  ∀ n, {a | size a = n}.Finite

/-- The generating function `∑_{n ≥ 0} a_n x^n` of a class, with `a_n = |𝒜_n|`. -/
@[book "def:smb-class"]
noncomputable def classGFBook {α : Type*} (size : α → ℕ) : PowerSeries ℕ :=
  mk fun n => Nat.card {a // size a = n}

/-- Let `𝒜` and `ℬ` be classes. The sum `𝒜 + ℬ` is the union of a copy of `𝒜` and a copy of `ℬ`
that do not meet, each object with its old size.

In Lean: the copies are `Sum.inl` and `Sum.inr`, so the sum is the type `α ⊕ β`. -/
@[book "def:smb-sum-product"]
def sumSizeBook {α β : Type*} (sa : α → ℕ) (sb : β → ℕ) : α ⊕ β → ℕ :=
  Sum.elim sa sb

/-- The product `𝒜 × ℬ` is the set of pairs `(α, β)`, with the size `|α| + |β|`. -/
@[book "def:smb-sum-product"]
def prodSizeBook {α β : Type*} (sa : α → ℕ) (sb : β → ℕ) : α × β → ℕ :=
  fun p => sa p.1 + sb p.2

/-- Let `𝒜` and `ℬ` be classes with the generating functions `A(x)` and `B(x)`. Then `𝒜 + ℬ` and
`𝒜 × ℬ` are classes, and their generating functions are `A(x) + B(x)` and `A(x) B(x)`.

In Lean: classes with finitely many objects, with each generating function written as the sum over
the objects.

Partial: The case of classes with infinitely many objects is left out. -/
theorem sum_product_book {α β : Type*} [Fintype α] [Fintype β] (sa : α → ℕ) (sb : β → ℕ) :
    ∑ x, (X : PowerSeries ℕ) ^ sumSizeBook sa sb x = ∑ a, X ^ sa a + ∑ b, X ^ sb b ∧
      ∑ p, (X : PowerSeries ℕ) ^ prodSizeBook sa sb p = (∑ a, X ^ sa a) * ∑ b, X ^ sb b := by
  refine ⟨Fintype.sum_sum_type _, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [prodSizeBook, pow_add]

/-! ### Sequences and compositions -/

/-- Let `ℬ` be a class with no object of size 0. The sequence construction `SEQ(ℬ)` is the class
of the finite sequences `(β_1, …, β_k)` with `k ≥ 0` and each `β_i ∈ ℬ`, with the size
`|β_1| + ⋯ + |β_k|`.

In Lean: the sequences are the lists of `β`, and this is their size. -/
@[book "def:smb-sequence"]
def seqSizeBook {β : Type*} (size : β → ℕ) : List β → ℕ :=
  fun l => (l.map size).sum

/-- A composition of an integer `n ≥ 0` is a sequence `(c_1, …, c_k)` of positive integers with
`c_1 + ⋯ + c_k = n`. The `c_i` are its parts, and `k` is the number of parts.

In Lean: Mathlib's `Composition n`, with the list `blocks` of the parts and `length` for `k`. -/
@[book "def:smb-composition"]
abbrev CompositionBook (n : ℕ) : Type := Composition n

/-- Let `S` be a set of positive integers and let `c_S(n)` be the number of compositions of `n`
with all parts in `S`. Then `∑ c_S(n) x^n = 1/(1 - ∑_{s ∈ S} x^s)`. For `S` the set of all
positive integers, `n ≥ 1` has `2^{n-1}` compositions, and `C(n-1, k-1)` of them have `k` parts.

In Lean: the count `2^{n-1}`, which is `composition_card`.

Partial: The generating function for a set `S` of allowed parts, and the count of the compositions
with `k` parts, are left out. -/
theorem compositions_book (n : ℕ) : Fintype.card (CompositionBook n) = 2 ^ (n - 1) :=
  composition_card n

/-! ### Multisets and sets -/

/-- Let `ℬ` be a class with `b_0 = 0`. The multiset construction `MSET(ℬ)` is the class of the
finite multisets of objects of `ℬ`, with the size of a multiset the sum of the sizes of its
elements, counted with their multiplicities.

In Lean: the multisets are `Multiset β`, and this is their size. -/
@[book "def:smb-multiset"]
def msetSizeBook {β : Type*} (size : β → ℕ) : Multiset β → ℕ :=
  fun s => (s.map size).sum

/-- Let `ℬ` be a class with `b_0 = 0`. The powerset construction `PSET(ℬ)` is the class of the
finite subsets of `ℬ`, with the size of a subset the sum of the sizes of its elements.

In Lean: the subsets are `Finset β`, and this is their size. -/
@[book "def:smb-powerset"]
def psetSizeBook {β : Type*} (size : β → ℕ) : Finset β → ℕ :=
  fun t => ∑ b ∈ t, size b

/-- Let `ℬ` be a class with `b_0 = 0`. Then
`PSET(ℬ)(x) = ∏_{n ≥ 1} (1 + x^n)^{b_n} = exp(∑_{k ≥ 1} (-1)^{k-1} B(x^k)/k)`.

In Lean: a class `ℬ` with finitely many objects, with one factor `1 + x^{|β|}` for each object `β`.

Partial: The case of classes with infinitely many objects and the form with `exp` are left out. -/
theorem powerset_book {β : Type*} [Fintype β] (size : β → ℕ) :
    ∑ t ∈ (univ : Finset β).powerset, (X : PowerSeries ℕ) ^ psetSizeBook size t =
      ∏ b, (1 + X ^ size b) := by
  classical
  simp_rw [add_comm (1 : PowerSeries ℕ)]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  rfl

/-! ### Parameters and Schröder numbers -/

/-- Let `𝒜` be a class and let `χ` be a function from `𝒜` to the integers `k ≥ 0`, a parameter.
The bivariate generating function of `𝒜` and `χ` is
`A(x, u) = ∑_{α ∈ 𝒜} x^{|α|} u^{χ(α)} = ∑_{n, k ≥ 0} a_{n,k} x^n u^k`.

In Lean: a class with finitely many objects, and a power series in `x` whose coefficients are
polynomials in `u`.

Partial: A class with infinitely many objects is left out, and most classes of the chapter are of
this kind. -/
noncomputable def bgfBook {α : Type*} [Fintype α] (size χ : α → ℕ) : PowerSeries (Polynomial ℕ) :=
  ∑ a, C (Polynomial.X ^ χ a) * X ^ size a

/-- The series `R(x) = ∑ r_n x^n` of the large Schröder numbers satisfies `R = 1 + xR + xR^2`,
with the values `1, 2, 6, 22, 90, 394, 1806`. Let `s_n` be the number of plane trees with `n + 1`
leaves in which each vertex that is not a leaf has at least two children. Then `r_n = 2 s_n` for
`n ≥ 1`.

In Lean: `largeSchroderSeries` and `Nat.largeSchroder`, with the first three values, and Mathlib's
small Schröder numbers `Nat.smallSchroder (n + 1)` for `s_n`.

Partial: The closed form of `R`, the values from `22` on, the paths that the numbers `r_n` count,
and the plane trees that the numbers `s_n` count are left out. -/
theorem schroeder_book :
    largeSchroderSeries = 1 + X * largeSchroderSeries + X * largeSchroderSeries ^ 2 ∧
      Nat.largeSchroder 0 = 1 ∧ Nat.largeSchroder 1 = 2 ∧ Nat.largeSchroder 2 = 6 ∧
      ∀ n, n ≠ 0 → Nat.largeSchroder n = 2 * Nat.smallSchroder (n + 1) :=
  ⟨largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq,
    Nat.largeSchroder_zero, Nat.largeSchroder_one, Nat.largeSchroder_two,
    fun _ hn => (Nat.two_mul_smallSchroder_succ hn).symm⟩

/-! ### Cycles -/

/-- Let `ℬ` be a class with `b_0 = 0`. A cycle of `ℬ` is a sequence `(β_1, …, β_k)` with `k ≥ 1` up
to rotation: the sequences `(β_1, …, β_k)` and `(β_{j+1}, …, β_k, β_1, …, β_j)` give the same
cycle. The cycle construction `CYC(ℬ)` is the class of these cycles, with the size of the sequence.

In Lean: the cycles are Mathlib's `Cycle β`, the lists up to rotation, other than the empty
cycle. The size is `cycSizeBook`. -/
@[book "def:smb-cycle"]
abbrev CycleBook (β : Type*) : Type _ :=
  {c : Cycle β // c ≠ Cycle.nil}

/-- The size of a cycle: the sum of the sizes of its elements. -/
@[book "def:smb-cycle"]
def cycSizeBook {β : Type*} (size : β → ℕ) : CycleBook β → ℕ :=
  fun c => (c.1.toMultiset.map size).sum

/-! ### Narayana numbers -/

mutual

/-- The number of edges of a plane tree: one for each child of each node. -/
@[book "def:smb-narayana"]
def treeEdgesBook : PlaneTreeBook → ℕ
  | .node cs => cs.length + forestEdgesBook cs

/-- The number of edges of a list of plane trees. -/
@[book "def:smb-narayana"]
def forestEdgesBook : List PlaneTreeBook → ℕ
  | [] => 0
  | t :: ts => treeEdgesBook t + forestEdgesBook ts

end

mutual

/-- The number of leaves of a plane tree: the nodes with no child. -/
@[book "def:smb-narayana"]
def treeLeavesBook : PlaneTreeBook → ℕ
  | .node [] => 1
  | .node (t :: ts) => forestLeavesBook (t :: ts)

/-- The number of leaves of a list of plane trees. -/
@[book "def:smb-narayana"]
def forestLeavesBook : List PlaneTreeBook → ℕ
  | [] => 0
  | t :: ts => treeLeavesBook t + forestLeavesBook ts

end

/-- For `n ≥ 1` and `1 ≤ k ≤ n`, the Narayana number `N(n, k)` is the number of plane trees with
`n` edges and `k` leaves. A leaf is a vertex with no child.

In Lean: the plane trees are `PlaneTreeBook` of Chapter 1, and the number is defined for all `n`
and `k`. -/
@[book "def:smb-narayana"]
noncomputable def narayanaBook (n k : ℕ) : ℕ :=
  Nat.card {t : PlaneTreeBook // treeEdgesBook t = n ∧ treeLeavesBook t = k}

/-! ### Mean and variance -/

/-- The coefficient of `x^n` in the bivariate generating function: the sum of `u^{χ(α)}` over the
objects `α` of size `n`. -/
theorem coeff_bgfBook {α : Type*} [Fintype α] (size χ : α → ℕ) (n : ℕ) :
    coeff n (bgfBook size χ) = ∑ a ∈ univ.filter (size · = n), Polynomial.X ^ χ a := by
  rw [bgfBook, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_C_mul_X_pow]
  exact if_congr eq_comm rfl rfl

/-- Let `A_u` and `A_{uu}` be the first and second derivatives of `A(x, u)` in `u`. Then
`E χ = [x^n] A_u(x, 1) / a_n` and `E(χ(χ - 1)) = [x^n] A_{uu}(x, 1) / a_n`, and
`Var χ = E(χ(χ - 1)) + E χ - (E χ)^2`.

In Lean: the objects of size `n` have the uniform distribution. The first two parts are the sums
`∑ χ(α)` and `∑ χ(α)(χ(α) - 1)` over the objects of size `n`, before the division by `a_n`. The
third part is the formula for the variance `(1/a_n) ∑ (χ(α) - E χ)^2` when `a_n ≠ 0`.

Partial: The case of classes with infinitely many objects is left out. -/
@[book "thm:smb-mean-variance"]
theorem mean_variance_book {α : Type*} [Fintype α] (size χ : α → ℕ) (n : ℕ) :
    (Polynomial.derivative (coeff n (bgfBook size χ))).eval 1 =
        ∑ a ∈ univ.filter (size · = n), χ a ∧
      (Polynomial.derivative (Polynomial.derivative (coeff n (bgfBook size χ)))).eval 1 =
        ∑ a ∈ univ.filter (size · = n), χ a * (χ a - 1) ∧
      ((univ.filter (size · = n)).card ≠ 0 → ∀ E : ℚ,
        E = (∑ a ∈ univ.filter (size · = n), (χ a : ℚ)) / (univ.filter (size · = n)).card →
        (∑ a ∈ univ.filter (size · = n), ((χ a : ℚ) - E) ^ 2) / (univ.filter (size · = n)).card =
          (∑ a ∈ univ.filter (size · = n), (χ a : ℚ) * (χ a - 1)) /
            (univ.filter (size · = n)).card + E - E ^ 2) := by
  refine ⟨?_, ?_, fun hN E hE => ?_⟩
  · rw [coeff_bgfBook, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Polynomial.derivative_X_pow]
  · rw [coeff_bgfBook, Polynomial.derivative_sum, Polynomial.derivative_sum,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Polynomial.derivative_X_pow]
  · have hN' : ((univ.filter (size · = n)).card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hs : ∑ a ∈ univ.filter (size · = n), (χ a : ℚ) =
        E * (univ.filter (size · = n)).card := by
      rw [hE]
      field_simp
    have hsq : ∀ a, ((χ a : ℚ) - E) ^ 2 = (χ a : ℚ) * (χ a - 1) + χ a - 2 * E * χ a + E ^ 2 :=
      fun a => by ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hs]
    field_simp
    ring

end Math3.D2
