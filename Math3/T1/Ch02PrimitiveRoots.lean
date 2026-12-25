/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Math3.T1.Ch01IntegersModN

/-!
# T1 Chapter 2: Primitive Roots

The statements of Chapter 2 of T1 Elementary Number Theory. The order `ord_n(a)` of a class `a`
of `ℤ/nℤ` is Mathlib's `orderOf a`, and Carmichael's function is Mathlib's
`ArithmeticFunction.carmichael`.

These statements are not stated here: `prop:ord-count-of-order-d`, the count and the list of
the primitive roots in `thm:ord-primitive-p`, `prop:ord-test`, `prop:ord-lift-step`,
`prop:ord-lift-prime-power`, `prop:ord-two-power`, `prop:ord-index-rules`,
`thm:ord-power-residue`, `prop:ord-carmichael-formula` and `prop:ord-decimal-period`.
-/

namespace Math3.T1

open scoped Nat

/-! ### Orders -/

/-- The order of `a` modulo `n`, the least `k ≥ 1` with `a^k ≡ 1 (mod n)`.

In Lean: Mathlib's `orderOf` in `ZMod n`. -/
@[book "def:ord-order"]
noncomputable abbrev ordBook (n : ℕ) (a : ZMod n) : ℕ :=
  orderOf a

/-- Let `d = ord_n(a)`. Then `a^m ≡ 1 (mod n)` if and only if `d ∣ m`. -/
@[book "prop:ord-divides"]
theorem pow_eq_one_iff_ord_dvd {n : ℕ} (a : ZMod n) (m : ℕ) : a ^ m = 1 ↔ orderOf a ∣ m :=
  orderOf_dvd_iff_pow_eq_one.symm

/-- Let `a` be a unit modulo `n` with `d = ord_n(a)`. Then `a^i ≡ a^j (mod n)` if and only if
`i ≡ j (mod d)`. -/
@[book "prop:ord-divides"]
theorem pow_eq_pow_iff_modEq_ord {n : ℕ} (u : (ZMod n)ˣ) (i j : ℕ) :
    (u : ZMod n) ^ i = (u : ZMod n) ^ j ↔ i ≡ j [MOD orderOf (u : ZMod n)] := by
  rw [orderOf_units, ← pow_eq_pow_iff_modEq, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, Units.val_inj]

/-- The order of a unit modulo `n` divides `φ(n)`. -/
@[book "prop:ord-divides"]
theorem ord_dvd_totient {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) : orderOf u ∣ φ n := by
  rw [← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

/-- Let `d = ord_n(a)` and `k ≥ 1`. Then `ord_n(a^k) = d / gcd(k, d)`. -/
@[book "prop:ord-order-of-power"]
theorem ord_pow {n : ℕ} (a : ZMod n) {k : ℕ} (hk : k ≠ 0) :
    orderOf (a ^ k) = orderOf a / Nat.gcd (orderOf a) k :=
  orderOf_pow' a hk

/-- For each `n ≥ 1`, the sum of `φ(d)` over the positive divisors `d` of `n` is `n`. -/
@[book "thm:ord-sum-phi"]
theorem sum_totient (n : ℕ) : ∑ d ∈ n.divisors, φ d = n :=
  Nat.sum_totient n

/-! ### Primitive roots -/

/-- A class `g` with `gcd(g, n) = 1` is a primitive root modulo `n` if `ord_n(g) = φ(n)`. -/
@[book "def:ord-primitive-root"]
def IsPrimitiveRootModBook (n : ℕ) (g : ZMod n) : Prop :=
  IsUnit g ∧ orderOf g = φ n

/-- Each prime `p` has a primitive root.

In Lean: the statement is the existence of a primitive root.

Partial: The number of primitive roots, and that the others are powers of one of them, are left
out. -/
@[book "thm:ord-primitive-p"]
theorem exists_primitiveRoot {p : ℕ} (hp : p.Prime) : ∃ g : ZMod p, IsPrimitiveRootModBook p g := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨g, g.isUnit, ?_⟩
  rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- There is a primitive root modulo `n ≥ 2` if and only if `n` is 2, 4, `p^k` or `2p^k`, for an
odd prime `p` and `k ≥ 1`.

In Lean: a primitive root exists when the group `(ℤ/nℤ)ˣ` is cyclic, and this is Mathlib's
`ZMod.isCyclic_units_iff`. -/
@[book "thm:ord-which-n"]
theorem isCyclic_units_iff (n : ℕ) :
    IsCyclic (ZMod n)ˣ ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m) :=
  ZMod.isCyclic_units_iff n

/-- Let `g` be a primitive root modulo `n` and `a` a unit. The index `ind_g(a)` is the unique
`k` with `0 ≤ k < φ(n)` and `g^k ≡ a (mod n)`.

In Lean: the relation "`k` is the index of `a` to the base `g`". -/
@[book "def:ord-index"]
def IsIndexBook (n : ℕ) (g a : ZMod n) (k : ℕ) : Prop :=
  k < φ n ∧ g ^ k = a

/-- A unit `a` is a `k`-th power residue modulo `n` if `x^k ≡ a (mod n)` has a solution. -/
@[book "def:ord-power-residue"]
def IsPowerResidueBook (n k : ℕ) (a : ZMod n) : Prop :=
  IsUnit a ∧ ∃ x : ZMod n, x ^ k = a

/-- Carmichael's function `λ_C(n)`, the least `e ≥ 1` with `a^e ≡ 1 (mod n)` for each unit `a`.

In Lean: Mathlib's `ArithmeticFunction.carmichael`, the exponent of the group `(ℤ/nℤ)ˣ` for
`n ≥ 1`. -/
@[book "def:ord-carmichael"]
noncomputable abbrev carmichaelBook (n : ℕ) : ℕ :=
  ArithmeticFunction.carmichael n

end Math3.T1
