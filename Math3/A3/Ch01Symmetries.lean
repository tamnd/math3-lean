/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finite.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Math3.Core

/-!
# A3 Chapter 1: Symmetries and Groups

This module states and proves the results of Chapter 1 of the volume A3 Groups. A group of the
book is a type with `Group G` in Mathlib, and an abelian group is a type with `CommGroup G`.
The book words each notion with elements. This file gives the book form where Mathlib has no
name for it, and otherwise uses the names of Mathlib: `orderOf` for the order of an element,
`Nat.card` for the order of a group, `Equiv.Perm` for the symmetric group, `DihedralGroup` for
the dihedral group, `GL` for the general linear group, `(ZMod n)ˣ` for the group of units
modulo `n` and `G ≃* H` for an isomorphism.

The dihedral group of Mathlib is given by its elements `r i` and `sr i` with `i : ZMod n`, not as
the symmetries of a polygon. The book element `r` is `r 1`, and `s` is `sr 0`.

The lemma `lem:grp-three-points` on maps of the plane that fix three points is not tied: it is
a fact of plane geometry, and the book uses it only to count the symmetries of a polygon.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

open Equiv

/-- The plane of the book: the Euclidean space `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- **Definition (Symmetry of a figure).** Let `F` be a set of points in the plane. A symmetry of
`F` is a bijection `g` of the plane onto itself that keeps all distances and that maps `F` onto
`F`. A bijection of the plane that keeps all distances is an `IsometryEquiv` of Mathlib. -/
@[book "def:grp-symmetry"]
def IsSymmetry (F : Set Plane) (g : Plane ≃ᵢ Plane) : Prop :=
  g '' F = F

/-- **Definition (Binary operation).** A binary operation on a set `G` is a function
`G × G → G`. In Lean it is a function of two arguments, `G → G → G`. -/
@[book "def:grp-binary-operation"]
abbrev BinaryOperation (G : Type*) : Type _ :=
  G → G → G

/-- **Definition (Group).** A group is a set `G` with a binary operation such that the operation
is associative, there is an element `e` with `ea = a = ae` for all `a`, and each `a` has an
element `b` with `ab = e = ba`. -/
@[book "def:grp-group"]
def GroupAxioms (G : Type*) [Mul G] : Prop :=
  (∀ a b c : G, a * b * c = a * (b * c)) ∧
    ∃ e : G, (∀ a : G, e * a = a ∧ a * e = a) ∧ ∀ a : G, ∃ b : G, a * b = e ∧ b * a = e

/-- A group of Mathlib satisfies the group axioms of the book. -/
theorem groupAxioms_of_group (G : Type*) [Group G] : GroupAxioms G :=
  ⟨mul_assoc, 1, fun a => ⟨one_mul a, mul_one a⟩, fun a => ⟨a⁻¹, mul_inv_cancel a,
    inv_mul_cancel a⟩⟩

/-- **Definition (Abelian group).** A group `G` is abelian if `ab = ba` for all `a` and `b`. -/
@[book "def:grp-abelian"]
def IsAbelian (G : Type*) [Mul G] : Prop :=
  ∀ a b : G, a * b = b * a

/-- An abelian group of Mathlib, `CommGroup G`, is abelian in the sense of the book. -/
theorem isAbelian_of_commGroup (G : Type*) [CommGroup G] : IsAbelian G :=
  mul_comm

/-- **Definition (Order of a group).** The order of a group `G` is the number of its elements,
written `|G|`. This is `Nat.card G`, which is `0` for an infinite group. -/
@[book "def:grp-group-order"]
noncomputable abbrev groupOrder (G : Type*) : ℕ :=
  Nat.card G

/-- **Definition (Cayley table).** Let `G` be a finite group with the elements `g₁, ..., gₙ`. The
Cayley table of `G` is the square array whose entry in the row `i` and the column `j` is the
product `gᵢ gⱼ`. -/
@[book "def:grp-cayley-table"]
def cayleyTable {G : Type*} [Mul G] {n : ℕ} (g : Fin n → G) : Matrix (Fin n) (Fin n) G :=
  fun i j => g i * g j

section Group

variable {G : Type*} [Group G]

/-- **Proposition (The identity and inverses are unique).** A group has exactly one identity.
Each element `a` of a group has exactly one inverse, written `a⁻¹`. -/
@[book "prop:grp-unique-identity"]
theorem unique_identity :
    (∀ e : G, (∀ a : G, e * a = a ∧ a * e = a) → e = 1) ∧
      ∀ a b : G, a * b = 1 → b * a = 1 → b = a⁻¹ := by
  refine ⟨fun e he => ?_, fun a b hab _ => (inv_eq_of_mul_eq_one_right hab).symm⟩
  simpa using (he 1).2

/-- **Proposition (Cancellation).** If `ab = ac`, then `b = c`. If `ba = ca`, then `b = c`. The
equation `ax = b` has exactly one solution `x = a⁻¹b`, and `ya = b` has exactly one solution
`y = ba⁻¹`. -/
@[book "prop:grp-cancellation"]
theorem cancellation (a b c : G) :
    (a * b = a * c → b = c) ∧ (b * a = c * a → b = c) ∧
      (∃! x : G, a * x = b) ∧ (∃! y : G, y * a = b) := by
  refine ⟨mul_left_cancel, mul_right_cancel, ⟨a⁻¹ * b, by simp, fun x hx => ?_⟩,
    ⟨b * a⁻¹, by simp, fun y hy => ?_⟩⟩
  · rw [← hx, inv_mul_cancel_left]
  · rw [← hy, mul_inv_cancel_right]

/-- **Proposition (The inverse of a product).** `(ab)⁻¹ = b⁻¹a⁻¹` and `(a⁻¹)⁻¹ = a`. -/
@[book "prop:grp-inverse-of-product"]
theorem inverse_of_product (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ ∧ a⁻¹⁻¹ = a :=
  ⟨mul_inv_rev a b, inv_inv a⟩

end Group

/-- A way to place brackets in a product: a single factor, or the product of two bracketed
products. -/
inductive Bracketing (G : Type*) where
  /-- A single factor. -/
  | atom : G → Bracketing G
  /-- The product of two bracketed products. -/
  | mul : Bracketing G → Bracketing G → Bracketing G

namespace Bracketing

variable {G : Type*}

/-- The value of a bracketed product. -/
def eval [Mul G] : Bracketing G → G
  | atom a => a
  | mul x y => eval x * eval y

/-- The factors of a bracketed product, from left to right. -/
def factors : Bracketing G → List G
  | atom a => [a]
  | mul x y => factors x ++ factors y

/-- The first factor of a bracketed product. -/
def first : Bracketing G → G
  | atom a => a
  | mul x _ => first x

theorem factors_eq_cons (t : Bracketing G) : t.factors = t.first :: t.factors.tail := by
  induction t with
  | atom a => rfl
  | mul x y hx _ => simp only [factors, first]; rw [hx]; rfl

end Bracketing

/-- The standard product `[a₁ a₂ ⋯ aₙ] = a₁ [a₂ ⋯ aₙ]` of the factors `a₁` and `a₂, ..., aₙ`. -/
def standardProduct {G : Type*} [Mul G] : G → List G → G
  | a, [] => a
  | a, b :: l => a * standardProduct b l

theorem standardProduct_append {G : Type*} [Semigroup G] (a b : G) (l m : List G) :
    standardProduct a l * standardProduct b m = standardProduct a (l ++ b :: m) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [standardProduct, List.cons_append, mul_assoc, ih]

/-- **Proposition (General associativity).** In a set with an associative binary operation,
every way of placing brackets in a product `a₁ a₂ ⋯ aₙ` gives the standard product
`[a₁ a₂ ⋯ aₙ]`. -/
@[book "prop:grp-general-associativity"]
theorem general_associativity {G : Type*} [Semigroup G] (t : Bracketing G) :
    t.eval = standardProduct t.first t.factors.tail := by
  induction t with
  | atom a => rfl
  | mul x y hx hy =>
    simp only [Bracketing.eval, Bracketing.first, Bracketing.factors]
    rw [hx, hy, standardProduct_append, x.factors_eq_cons, y.factors_eq_cons]
    rfl

/-- **Definition (The group of units modulo n).** The group of units modulo `n` is the set
`U(n)` of the classes `[a]` in `ℤ/n` with `gcd(a, n) = 1`, with the product `[a][b] = [ab]`. In
Mathlib it is the group of units `(ZMod n)ˣ`. -/
@[book "def:grp-units-mod-n"]
abbrev UnitsMod (n : ℕ) : Type :=
  (ZMod n)ˣ

/-- A class of `ℤ/n` is a unit exactly when its representative is prime to `n`. -/
theorem isUnit_iff_coprime (n : ℕ) (a : ℕ) : IsUnit (a : ZMod n) ↔ a.Coprime n :=
  ZMod.isUnit_iff_coprime a n

/-- **Proposition (The units form a group).** For `n ≥ 2`, `U(n)` is an abelian group of order
`φ(n)`, where `φ` is Euler's function. -/
@[book "prop:grp-units-group"]
theorem units_group (n : ℕ) [NeZero n] :
    IsAbelian (UnitsMod n) ∧ Nat.card (UnitsMod n) = n.totient :=
  ⟨mul_comm, by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]⟩

/-- **Definition (General linear group).** Let `F` be a field and `n ≥ 1`. The general linear
group `GLₙ(F)` is the set of the invertible `n × n` matrices over `F`, with the matrix product.
In Mathlib it is `GL (Fin n) F`. -/
@[book "def:grp-general-linear"]
abbrev GeneralLinear (n : ℕ) (F : Type*) [Field F] : Type _ :=
  GL (Fin n) F

/-- **Definition (The Klein four-group).** The Klein four-group `V₄` is the group
`{e, a, b, c}` of order 4 in which `a² = b² = c² = e` and the product of any two of `a`, `b`, `c`
is the third. Here it is the group `ℤ/2 × ℤ/2`, written with a multiplication. -/
@[book "def:grp-klein-four"]
abbrev KleinFour : Type :=
  Multiplicative (ZMod 2 × ZMod 2)

/-- The group `KleinFour` is a Klein four-group in the sense of Mathlib, `IsKleinFour`. -/
theorem isKleinFour_kleinFour : IsKleinFour KleinFour :=
  inferInstance

/-- **Definition (Dihedral group).** The dihedral group `Dₙ` is the group of the symmetries of a
regular `n`-gon. In Mathlib it is `DihedralGroup n`, with the turns `r i` and the reflections
`sr i` for `i : ZMod n`. -/
@[book "def:grp-dihedral"]
abbrev Dihedral (n : ℕ) : Type :=
  DihedralGroup n

open DihedralGroup in
/-- **Theorem (The elements of `Dₙ`).** The group `Dₙ` has exactly `2n` elements,
`e, r, ..., r^(n-1)` and `s, rs, ..., r^(n-1) s`. The `r^k` are the turns by `360k/n` degrees,
and the `r^k s` are reflections. In Mathlib the turn `r^k` is `r k`.

Partial: The count and the list of the elements are proved. The reading of `r^k` as a turn and
of `r^k s` as a reflection is left out, since `Dₙ` is the abstract group `DihedralGroup n` and
not a group of maps of the plane. -/
@[book "thm:grp-dihedral-elements"]
theorem dihedral_elements (n : ℕ) :
    Nat.card (Dihedral n) = 2 * n ∧
      ∀ g : Dihedral n, ∃ k : ZMod n, g = r k ∨ g = r k * sr 0 := by
  refine ⟨nat_card, fun g => ?_⟩
  cases g with
  | r i => exact ⟨i, Or.inl rfl⟩
  | sr i => exact ⟨-i, Or.inr (by rw [r_mul_sr, zero_sub, neg_neg])⟩

open DihedralGroup in
/-- **Proposition (The rules of `Dₙ`).** In `Dₙ`, `rⁿ = e`, `s² = e` and `srs = r⁻¹`. Hence
`s r^k = r^(-k) s` for every `k`, and every reflection `r^k s` is its own inverse. -/
@[book "prop:grp-dihedral-relations"]
theorem dihedral_relations (n : ℕ) :
    (r 1 : Dihedral n) ^ n = 1 ∧ (sr 0 : Dihedral n) ^ 2 = 1 ∧
      sr 0 * r 1 * sr 0 = (r 1 : Dihedral n)⁻¹ ∧
      (∀ k : ZMod n, (sr 0 : Dihedral n) * r k = r (-k) * sr 0) ∧
      ∀ k : ZMod n, ((r k : Dihedral n) * sr 0)⁻¹ = r k * sr 0 := by
  refine ⟨r_one_pow_n, by rw [sq, sr_mul_self], ?_, fun k => ?_, fun k => ?_⟩
  · rw [sr_mul_r, sr_mul_sr, inv_r]
    simp
  · rw [sr_mul_r, r_mul_sr]
    simp
  · rw [r_mul_sr]
    exact inv_eq_of_mul_eq_one_right (sr_mul_self _)

/-- **Definition (Symmetric group).** Let `X` be a set. The symmetric group `S_X` is the set of
all bijections `X → X`, with composition as the operation. In Mathlib it is `Equiv.Perm X`. -/
@[book "def:grp-symmetric-group"]
abbrev SymmetricGroup (X : Type*) : Type _ :=
  Perm X

/-- **Proposition (The order of `Sₙ`).** The group `Sₙ` has `n!` elements. -/
@[book "prop:grp-symmetric-order"]
theorem symmetric_order (n : ℕ) : Nat.card (SymmetricGroup (Fin n)) = n.factorial := by
  rw [Nat.card_perm, Nat.card_fin]

section Order

variable {G : Type*} [Group G]

/-- **Proposition (Laws of exponents).** For an element `g` and integers `m` and `n`,
`g^m g^n = g^(m+n)`, `(g^m)^n = g^(mn)` and `(g^n)⁻¹ = g^(-n)`. If `gh = hg`, then
`(gh)^n = g^n h^n`. -/
@[book "prop:grp-exponent-laws"]
theorem exponent_laws (g h : G) (m n : ℤ) :
    g ^ m * g ^ n = g ^ (m + n) ∧ (g ^ m) ^ n = g ^ (m * n) ∧ (g ^ n)⁻¹ = g ^ (-n) ∧
      (g * h = h * g → (g * h) ^ n = g ^ n * h ^ n) :=
  ⟨(zpow_add g m n).symm, (zpow_mul g m n).symm, (zpow_neg g n).symm,
    fun hgh => Commute.mul_zpow hgh n⟩

/-- **Definition (Order of an element).** If `g^n = e` for some `n ≥ 1`, the order of `g` is the
smallest such `n`. If there is no such `n`, then `g` has infinite order. In Mathlib it is
`orderOf g`, which is `0` for an element of infinite order. -/
@[book "def:grp-order-of-element"]
noncomputable abbrev ord (g : G) : ℕ :=
  orderOf g

/-- An element has finite order, `IsOfFinOrder g`, exactly when its order is positive. -/
theorem ord_pos_iff (g : G) : 0 < ord g ↔ IsOfFinOrder g :=
  orderOf_pos_iff

/-- **Proposition (Powers that equal the identity).** Let `g` have order `n`. Then `g^k = e`
exactly when `n` divides `k`, and `g^a = g^b` exactly when `a ≡ b (mod n)`. -/
@[book "prop:grp-order-divides"]
theorem order_divides (g : G) (k a b : ℤ) :
    (g ^ k = 1 ↔ (orderOf g : ℤ) ∣ k) ∧ (g ^ a = g ^ b ↔ a ≡ b [ZMOD orderOf g]) :=
  ⟨orderOf_dvd_iff_zpow_eq_one.symm, zpow_eq_zpow_iff_modEq⟩

/-- **Proposition (Elements of finite groups).** In a finite group every element has finite
order, and the order is at most `|G|`. -/
@[book "prop:grp-finite-order"]
theorem finite_order [Finite G] (g : G) : IsOfFinOrder g ∧ orderOf g ≤ Nat.card G :=
  ⟨isOfFinOrder_of_finite g, orderOf_le_card⟩

/-- The order of a power `g^k` with `k` a natural number: if `g` has finite order `n`, then
`ord(g^k) = n / gcd(n, k)`, and `g^k` has order `n` exactly when `gcd(n, k) = 1`. -/
theorem order_of_power {g : G} (hg : IsOfFinOrder g) (k : ℕ) :
    orderOf (g ^ k) = orderOf g / Nat.gcd (orderOf g) k ∧
      (orderOf (g ^ k) = orderOf g ↔ Nat.Coprime (orderOf g) k) := by
  have h := hg.orderOf_pow g k
  refine ⟨h, ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have hpos := hg.orderOf_pos
    rw [h] at hk
    have hd : Nat.gcd (orderOf g) k ∣ orderOf g := Nat.gcd_dvd_left _ _
    have hdpos : 0 < Nat.gcd (orderOf g) k := Nat.gcd_pos_of_pos_left _ hpos
    have := Nat.div_mul_cancel hd
    rw [hk] at this
    exact (Nat.eq_of_mul_eq_mul_left hpos (by rw [this, mul_one])).symm
  · rw [h, hk.gcd_eq_one, Nat.div_one]

/-- **Proposition (The order of a power).** Let `g` have finite order `n`, and let `k` be an
integer. Then `ord(g^k) = n / gcd(n, k)`, and `g^k` has order `n` exactly when
`gcd(n, k) = 1`. Here `gcd(n, k)` is the gcd of `n` and `|k|`. -/
@[book "prop:grp-order-of-power"]
theorem order_of_zpower {g : G} (hg : IsOfFinOrder g) (k : ℤ) :
    orderOf (g ^ k) = orderOf g / Nat.gcd (orderOf g) k.natAbs ∧
      (orderOf (g ^ k) = orderOf g ↔ Nat.Coprime (orderOf g) k.natAbs) := by
  rw [← orderOf_pow_natAbs]
  exact order_of_power hg k.natAbs

end Order

/-- **Proposition (The order of a permutation).** Let `σ` be a product of disjoint cycles of the
lengths `l₁, ..., lₘ`. Then `ord(σ) = lcm(l₁, ..., lₘ)`. The lengths are the cycle type
`σ.cycleType` of Mathlib. -/
@[book "prop:grp-permutation-order"]
theorem permutation_order {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    orderOf σ = σ.cycleType.lcm :=
  (Perm.lcm_cycleType σ).symm

/-- **Definition (Isomorphism of groups).** An isomorphism from `G` to `H` is a bijection
`φ : G → H` with `φ(ab) = φ(a) φ(b)` for all `a` and `b`. In Mathlib it is `G ≃* H`. -/
@[book "def:grp-isomorphism"]
abbrev Isomorphism (G H : Type*) [Group G] [Group H] : Type _ :=
  G ≃* H

section Iso

variable {G H : Type*} [Group G] [Group H]

/-- **Proposition (Identity, inverses and powers).** Let `φ : G → H` be an isomorphism. Then
`φ(e) = e`, `φ(g⁻¹) = φ(g)⁻¹` and `φ(gⁿ) = φ(g)ⁿ` for all integers `n`, and the inverse map
`φ⁻¹ : H → G` is an isomorphism. -/
@[book "prop:grp-isomorphism-basics"]
theorem isomorphism_basics (φ : Isomorphism G H) :
    φ 1 = 1 ∧ (∀ g : G, φ g⁻¹ = (φ g)⁻¹) ∧ (∀ (g : G) (n : ℤ), φ (g ^ n) = φ g ^ n) ∧
      ∀ h : H, φ (φ.symm h) = h :=
  ⟨map_one φ, map_inv φ, map_zpow φ, φ.apply_symm_apply⟩

/-- **Proposition (Invariants of isomorphism).** Let `G ≅ H`. Then `|G| = |H|`, `G` is abelian
exactly when `H` is abelian, and for each `n` the groups have the same number of elements of
order `n`. -/
@[book "prop:grp-isomorphism-invariants"]
theorem isomorphism_invariants (φ : Isomorphism G H) (n : ℕ) :
    Nat.card G = Nat.card H ∧ (IsAbelian G ↔ IsAbelian H) ∧
      Nat.card {g : G // orderOf g = n} = Nat.card {h : H // orderOf h = n} := by
  refine ⟨Nat.card_congr φ.toEquiv, ⟨fun hG a b => ?_, fun hH a b => ?_⟩, ?_⟩
  · apply φ.symm.injective
    rw [map_mul, map_mul, hG]
  · apply φ.injective
    rw [map_mul, map_mul, hH]
  · exact Nat.card_congr (φ.toEquiv.subtypeEquiv fun g => by
      rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.orderOf_eq])

end Iso

end Math3.A3
