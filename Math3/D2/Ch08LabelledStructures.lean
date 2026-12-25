/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Partition.Finpartition
import Math3.Core

/-!
# D2 Chapter 8: Labelled Structures

The statements of Chapter 8 of D2 Combinatorics. A labelled class is given here by its counting
sequence `a : ℕ → ℕ`, and its exponential generating function is the series `∑ a_n x^n / n!` over
`ℚ`. The labelled objects themselves are not modelled, except for the mappings and the alternating
permutations.

These statements are not stated here: the series of the set and cycle constructions
`thm:lbl-set-cycle`, the exponential formula `thm:lbl-exponential-formula`, the connected
graphs `thm:lbl-connected-graphs`, the restricted cycles and blocks `prop:lbl-restricted-blocks`,
the involutions `prop:lbl-involutions`, the odd cycles `prop:lbl-odd-cycles`, the series of the
Stirling numbers of the second kind and the series in `x` of `thm:lbl-stirling-bgf`, Dobiński's
formula `thm:lbl-dobinski`, the rooted trees `thm:lbl-tree-equation`, the decomposition and the
series of the mappings in `thm:lbl-mappings`, the zigzag recurrence `lem:lbl-zigzag-recurrence`,
André's theorem `thm:lbl-andre`, and the boustrophedon `prop:lbl-boustrophedon`.
-/

namespace Math3.D2

open Finset PowerSeries
open scoped Nat

/-! ### Labelled classes and the labelled product -/

/-- A labelled object of size `n` is an object built on the set `[n] = {1, …, n}`, with each label
used once. A labelled class is a combinatorial class whose objects of size `n` are labelled objects
of size `n`. Its exponential generating function is
`A(x) = ∑_{α ∈ 𝒜} x^{|α|}/|α|! = ∑_{n ≥ 0} a_n x^n/n!`.

In Lean: the series `∑_{n ≥ 0} a_n x^n/n!` over `ℚ` of a counting sequence `a`. -/
@[book "def:lbl-labelled-class"]
noncomputable def egfBook (a : ℕ → ℕ) : PowerSeries ℚ :=
  mk fun n => (a n : ℚ) / n !

/-- Let `𝒜` and `ℬ` be labelled classes. A labelled product of `α ∈ 𝒜_k` and `β ∈ ℬ_m` is a pair
`(ι_S(α), ι_T(β))`, where `S` and `T` split `[k + m]` into two sets with `|S| = k` and `|T| = m`.
The labelled product `𝒜 ⋆ ℬ` is the class of all labelled products.

In Lean: the counting sequence `c_n = ∑_{k=0}^{n} C(n, k) a_k b_{n-k}` of `𝒜 ⋆ ℬ`, with one binomial
coefficient for the choice of the set `S`.

Partial: The class of the labelled products is left out. Only its counting sequence is defined. -/
def labelledProductBook (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k * a k * b (n - k)

/-- Let `𝒜` and `ℬ` be labelled classes. Then `𝒜 ⋆ ℬ` has the exponential generating function
`A(x) B(x)`, and its counting sequence is `c_n = ∑_{k=0}^{n} C(n, k) a_k b_{n-k}`. -/
@[book "thm:lbl-product"]
theorem labelled_product_book (a b : ℕ → ℕ) :
    egfBook (labelledProductBook a b) = egfBook a * egfBook b := by
  ext n
  simp only [egfBook, labelledProductBook, coeff_mk, coeff_mul]
  rw [show ((∑ k ∈ range (n + 1), n.choose k * a k * b (n - k) : ℕ) : ℚ) =
      ∑ p ∈ antidiagonal n, ((n.choose p.1 : ℚ) * a p.1 * b p.2) by
    push_cast
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (n.choose i : ℚ) * a i * b j) n).symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  rw [Finset.mem_antidiagonal] at hp
  subst hp
  rw [Nat.cast_add_choose]
  have hi : (i ! : ℚ) ≠ 0 := by positivity
  have hj : (j ! : ℚ) ≠ 0 := by positivity
  have hij : ((i + j)! : ℚ) ≠ 0 := by positivity
  field_simp

/-- Let `𝒜` and `ℬ` be labelled classes, with `A k` the objects of `𝒜` on `[k]` and `B k` the
objects of `ℬ` on `[k]`. The counting sequence of `𝒜 ⋆ ℬ` is
`c_n = ∑_{k=0}^{n} C(n, k) a_k b_{n-k}`.

In Lean: a labelled product of size `n` is given by the label set `S ⊆ [n]` of the first part,
an object of `𝒜` on `S` and an object of `ℬ` on the complement of `S`. The objects on `S` and on
its complement are given by objects on `[|S|]` and on `[n - |S|]`, through the order-preserving
relabellings. -/
@[book "thm:lbl-product"]
theorem labelled_product_count (A B : ℕ → Type*) [∀ k, Fintype (A k)] [∀ k, Fintype (B k)]
    (n : ℕ) :
    Fintype.card (Σ S : Finset (Fin n), A S.card × B (n - S.card)) =
      labelledProductBook (fun k => Fintype.card (A k)) (fun k => Fintype.card (B k)) n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod]
  rw [← powerset_univ,
    sum_powerset_apply_card (f := fun k => Fintype.card (A k) * Fintype.card (B (n - k)))]
  simp [labelledProductBook, mul_assoc]

/-! ### Derangements and the Stirling numbers -/

/-- The derangements have the exponential generating function
`D(x) = exp(log(1/(1 - x)) - x) = exp(-x)/(1 - x)`.

In Lean: Mathlib's `numDerangements n` is the number of derangements of `[n]`, by
`card_derangements_eq_numDerangements`. The identity is stated in the form
`D(x) (1 - x) = exp(-x)`, with `exp(-x)` as `evalNegHom (exp ℚ)`. -/
@[book "cor:lbl-derangements-egf"]
theorem derangements_egf_book :
    egfBook numDerangements * (1 - X) = evalNegHom (exp ℚ) := by
  ext n
  rw [mul_sub, mul_one, map_sub, evalNegHom, coeff_rescale, coeff_exp]
  rcases n with _ | n
  · simp [egfBook]
  · rw [coeff_succ_mul_X]
    simp only [egfBook, coeff_mk]
    have h : (numDerangements (n + 1) : ℚ) = (n + 1) * numDerangements n - (-1) ^ n := by
      exact_mod_cast numDerangements_succ n
    rw [h, Nat.factorial_succ, Nat.cast_mul]
    have hn : (n ! : ℚ) ≠ 0 := by positivity
    simp only [eq_ratCast, Rat.cast_id, one_div]
    push_cast
    field_simp
    ring

/-- Let `c(n, k)` and `S(n, k)` be the Stirling numbers of the first and the second kind. Then
`∑_{n,k ≥ 0} c(n, k) u^k x^n/n! = exp(u log(1/(1 - x)))` and
`∑_{n,k ≥ 0} S(n, k) u^k x^n/n! = exp(u (exp x - 1))`. Moreover the coefficient of `x^n/n!` in the
first series is the rising factorial `u (u + 1) ⋯ (u + n - 1)`.

In Lean: the last claim, for the numbers `c(n, k)`: `∑_k c(n, k) u^k = u (u + 1) ⋯ (u + n - 1)`
coefficient by coefficient, with Mathlib's `Nat.stirlingFirst` and `ascPochhammer`.

Partial: The two series with `exp` and `log` are left out. -/
theorem stirling_bgf_book (n k : ℕ) :
    (ascPochhammer ℕ n).coeff k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_add, Polynomial.coeff_add, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_mul_C]
    rcases k with _ | k
    · rw [Polynomial.coeff_mul_X_zero, ih]
      rcases n with _ | n <;> simp
    · rw [Polynomial.coeff_mul_X, ih, ih, Nat.stirlingFirst_succ_succ]
      simp only [Nat.cast_id]
      ring

/-! ### Mappings -/

/-- A mapping of `[n]` is a function `f : [n] → [n]`. Its functional graph is the directed graph on
`[n]` with an arc from `i` to `f(i)` for each `i`.

In Lean: the type `Fin n → Fin n`.

Partial: The functional graph of a mapping is left out. -/
@[book "def:lbl-mapping"]
abbrev MappingBook (n : ℕ) : Type := Fin n → Fin n

/-- A point `i` is cyclic for the mapping `f` if `f^k(i) = i` for some `k ≥ 1`. -/
@[book "def:lbl-mapping"]
def IsCyclicPointBook {n : ℕ} (f : MappingBook n) (i : Fin n) : Prop :=
  ∃ k ≥ 1, f^[k] i = i

/-- Let `ℳ` be the class of the mappings, with `m_n = n^n`. Then `ℳ ≅ SET(CYC(𝒯))`, and
`M(x) = ∑_{n ≥ 0} n^n x^n/n! = 1/(1 - T(x))`.

In Lean: the count `m_n = n^n`.

Partial: The decomposition `SET(CYC(T))` of the mappings, the series `1/(1 - T(x))` and the series
of the connected mappings are left out. -/
theorem mappings_book (n : ℕ) : Fintype.card (MappingBook n) = n ^ n := by
  simp [MappingBook]

/-! ### Alternating permutations -/

/-- A permutation `w = w_1 w_2 ⋯ w_n` of `[n]` is alternating, or up-down, if
`w_1 < w_2 > w_3 < w_4 > ⋯`, so that `w_i < w_{i+1}` for odd `i` and `w_i > w_{i+1}` for even `i`.

In Lean: a permutation of `Fin n`, whose positions start at `0`, so the odd positions `i` of the
book are the even values `i - 1`. -/
@[book "def:lbl-alternating"]
def IsAlternatingBook {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → if i.val % 2 = 0 then w i < w j else w j < w i

instance decidableIsAlternatingBook {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Decidable (IsAlternatingBook w) := by
  unfold IsAlternatingBook
  infer_instance

/-- The Euler zigzag number `E_n` is the number of alternating permutations of `[n]`, with
`E_0 = E_1 = 1`. -/
@[book "def:lbl-alternating"]
def zigzagBook (n : ℕ) : ℕ :=
  Fintype.card {w : Equiv.Perm (Fin n) // IsAlternatingBook w}

/-! ### Labelled sets and cycles -/

/-- Let `𝒜` be a labelled class with `a_0 = 0`, and let `k ≥ 0`. The class `SET_k(𝒜)` has the sets
`{γ_1, …, γ_k}` of the parts of the objects `(γ_1, …, γ_k)` of `SEQ_k(𝒜)`.

In Lean: the counting sequence of `SET_k(𝒜)`, as in the rest of the chapter. An object of size `n`
is a partition of `[n]` into `k` blocks with an object of `𝒜` on each block, so the count is the sum
over these partitions of `∏_B a_{|B|}`. -/
def setKBook (a : ℕ → ℕ) (k n : ℕ) : ℕ :=
  ∑ P ∈ univ.filter (fun P : Finpartition (univ : Finset (Fin n)) => P.parts.card = k),
    ∏ B ∈ P.parts, a B.card

/-- The set construction `SET(𝒜)` is the sum of the classes `SET_k(𝒜)` over `k ≥ 0`.

In Lean: its counting sequence. A partition of `[n]` has at most `n` blocks. -/
def setBook (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), setKBook a k n

/-- For `k ≥ 1`, the class `CYC_k(𝒜)` has the objects of `SEQ_k(𝒜)` up to rotation.

In Lean: its counting sequence, `(k - 1)!` times that of `SET_k(𝒜)`. The `k` parts of an object have
disjoint labels, so they are distinct, and their `k!` orders fall into classes of `k` rotations.
This count is the definition here. -/
def cycKBook (a : ℕ → ℕ) (k n : ℕ) : ℕ :=
  (k - 1)! * setKBook a k n

/-- The labelled cycle construction `CYC(𝒜)` is the sum of the classes `CYC_k(𝒜)` over `k ≥ 1`.

In Lean: its counting sequence.

Partial: The classes of the sets and of the cycles are left out. Only their counting sequences are
defined. -/
def labelledCycBook (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 n, cycKBook a k n

end Math3.D2
