/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Wilson
import Math3.Core

/-!
# T1 Chapter 1: The Integers Modulo n

The statements of Chapter 1 of T1 Elementary Number Theory. The ring `ℤ/nℤ` is Mathlib's
`ZMod n`, its group of units is `(ZMod n)ˣ`, and the integer `a` has the class `(a : ZMod n)`.
The condition `gcd(a, n) = 1` for integers is `IsCoprime a n`.

These statements are not stated here: `prop:zn-zero-divisor-gcd`, `prop:zn-reduced-scale`,
`thm:zn-linear-congruence`, `prop:zn-root-count`, `prop:zn-crt-general`,
`prop:zn-fermat-factor`, Hensel lifting `thm:zn-hensel` and `prop:zn-power-cost`.
-/

namespace Math3.T1

open Polynomial
open scoped Nat

/-! ### Residue systems -/

/-- A set `s` of integers is a complete residue system modulo `n` if it contains exactly one
integer from each residue class modulo `n`. -/
@[book "def:zn-complete-system"]
def IsCompleteSystemBook (n : ℕ) (s : Set ℤ) : Prop :=
  Set.BijOn (fun r : ℤ => (r : ZMod n)) s Set.univ

/-- Let `s` be a complete residue system modulo `n`, let `gcd(a, n) = 1`, and let `b` be an
integer. Then `{a r + b : r ∈ s}` is a complete residue system modulo `n`. -/
@[book "prop:zn-shift-scale"]
theorem isCompleteSystem_shift_scale {n : ℕ} {s : Set ℤ} (hs : IsCompleteSystemBook n s)
    {a : ℤ} (ha : IsCoprime a n) (b : ℤ) :
    IsCompleteSystemBook n ((fun r => a * r + b) '' s) := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_intCast_iff_isCoprime a n).2 ha.symm
  have key : ∀ r : ℤ, ((a * r + b : ℤ) : ZMod n) = u * r + b := fun r => by
    rw [hu]
    push_cast
    ring
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ h
    have h' : (u : ZMod n) * r + b = u * r' + b := by simpa only [key] using h
    exact congrArg (fun r => a * r + b)
      (hs.2.1 hr hr' ((Units.mul_right_inj u).1 (add_right_cancel h')))
  · intro y _
    obtain ⟨r, hr, hry⟩ := hs.2.2 (Set.mem_univ ((↑u⁻¹ : ZMod n) * (y - b)))
    have hry' : (r : ZMod n) = ↑u⁻¹ * (y - b) := hry
    exact ⟨_, ⟨r, hr, rfl⟩, by
      change ((a * r + b : ℤ) : ZMod n) = y
      rw [key, hry', Units.mul_inv_cancel_left, sub_add_cancel]⟩

/-! ### The ring `ℤ/nℤ`, zero divisors and units -/

/-- The integers modulo `n`, the residue classes modulo `n` with their sum and product.

In Lean: Mathlib's `ZMod n`. -/
@[book "def:zn-ring"]
abbrev ZModBook (n : ℕ) : Type :=
  ZMod n

/-- A class `a ≠ 0` of `ℤ/nℤ` is a zero divisor if `ab = 0` for some class `b ≠ 0`. -/
@[book "def:zn-zero-divisor"]
def IsZeroDivisorBook {n : ℕ} (a : ZMod n) : Prop :=
  a ≠ 0 ∧ ∃ b, b ≠ 0 ∧ a * b = 0

/-- A class `a` of `ℤ/nℤ` is a unit if `ab = 1` for some class `b`.

In Lean: Mathlib's `IsUnit a`. -/
@[book "def:zn-unit"]
abbrev IsUnitModBook {n : ℕ} (a : ZMod n) : Prop :=
  IsUnit a

/-- A class `a` is a unit modulo `n` if and only if `gcd(a, n) = 1`. -/
@[book "prop:zn-unit-iff-coprime"]
theorem isUnit_iff_coprime (a n : ℕ) : IsUnit (a : ZMod n) ↔ a.Coprime n :=
  ZMod.isUnit_iff_coprime a n

/-- Each nonzero class of `ℤ/nℤ` is a unit or a zero divisor, and not both. -/
@[book "prop:zn-unit-iff-coprime"]
theorem isUnit_or_isZeroDivisor {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    (IsUnit a ∨ IsZeroDivisorBook a) ∧ ¬(IsUnit a ∧ IsZeroDivisorBook a) := by
  refine ⟨?_, ?_⟩
  · by_contra h
    obtain ⟨hu, hz⟩ := not_or.1 h
    have hinj : Function.Injective (fun b : ZMod n => a * b) := by
      intro b c hbc
      by_contra hne
      exact hz ⟨ha, b - c, sub_ne_zero.2 hne, by simp only at hbc; rw [mul_sub, hbc, sub_self]⟩
    obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.1 hinj) 1
    exact hu (isUnit_iff_exists_inv.2 ⟨b, hb⟩)
  · rintro ⟨hu, -, b, hb, hab⟩
    exact hb (hu.mul_right_eq_zero.1 hab)

/-- The group `(ℤ/nℤ)ˣ` has `φ(n)` elements. -/
@[book "prop:zn-unit-iff-coprime"]
theorem card_units (n : ℕ) [NeZero n] : Fintype.card (ZMod n)ˣ = φ n :=
  ZMod.card_units_eq_totient n

/-- If `a` and `b` are units modulo `n`, then so are `ab` and `a⁻¹`, with
`(ab)⁻¹ = a⁻¹ b⁻¹` and `(a⁻¹)⁻¹ = a`. -/
@[book "prop:zn-units-closed"]
theorem units_mul_inv {n : ℕ} (u v : (ZMod n)ˣ) : (u * v)⁻¹ = u⁻¹ * v⁻¹ ∧ u⁻¹⁻¹ = u :=
  ⟨mul_inv u v, inv_inv u⟩

/-- A set `s` of integers is a reduced residue system modulo `n` if it contains exactly one
integer from each class that is a unit modulo `n`. -/
@[book "def:zn-reduced-system"]
def IsReducedSystemBook (n : ℕ) (s : Set ℤ) : Prop :=
  Set.BijOn (fun r : ℤ => (r : ZMod n)) s {x | IsUnit x}

/-! ### Congruences -/

/-- The solutions of the linear congruence `ax ≡ b (mod n)`: the classes `x` of `ℤ/nℤ` with
`ax = b`. -/
@[book "def:zn-linear-congruence"]
def linearSolutionsBook (n : ℕ) (a b : ℤ) : Set (ZMod n) :=
  {x | (a : ZMod n) * x = b}

/-- The Chinese remainder map: for `gcd(m, n) = 1` the map `ρ` from `ℤ/mnℤ` to
`ℤ/mℤ × ℤ/nℤ` is a bijection that keeps sums, products and `1`. A class `x` is a unit modulo
`mn` if and only if both entries of `ρ(x)` are units.

In Lean: `ρ` is a ring isomorphism, Mathlib's `ZMod.chineseRemainder`. -/
@[book "thm:zn-crt-map"]
theorem crt_map {m n : ℕ} (h : m.Coprime n) :
    ∃ ρ : ZMod (m * n) ≃+* ZMod m × ZMod n, (∀ x : ℤ, ρ x = ((x : ZMod m), (x : ZMod n))) ∧
      ∀ x, IsUnit x ↔ IsUnit (ρ x).1 ∧ IsUnit (ρ x).2 :=
  ⟨ZMod.chineseRemainder h, fun x => by ext <;> simp, fun x => by
    rw [← Prod.isUnit_iff, isUnit_map_iff]⟩

/-- The roots modulo `n` of the polynomial congruence `f(x) ≡ 0 (mod n)`. -/
@[book "def:zn-polynomial-congruence"]
def rootsModBook (n : ℕ) (f : ℤ[X]) : Set (ZMod n) :=
  {x | (f.map (Int.castRingHom (ZMod n))).eval x = 0}

/-- Lagrange's theorem: if `f` has degree `d` modulo the prime `p`, then `f(x) ≡ 0 (mod p)` has
at most `d` roots modulo `p`. -/
@[book "thm:zn-lagrange"]
theorem lagrange {p : ℕ} [Fact p.Prime] (f : ℤ[X]) (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    (rootsModBook p f).ncard ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := by
  have : rootsModBook p f = ↑(f.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    ext x
    simp [rootsModBook, Polynomial.mem_roots hf]
  rw [this, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

/-- Wilson's theorem: an integer `n ≥ 2` is prime if and only if `(n - 1)! ≡ -1 (mod n)`. -/
@[book "thm:zn-wilson"]
theorem wilson {n : ℕ} (hn : 2 ≤ n) : n.Prime ↔ ((n - 1)! : ZMod n) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one (by omega)

end Math3.T1
