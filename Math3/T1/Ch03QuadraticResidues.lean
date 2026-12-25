/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimesCongruentOne
import Math3.T1.Ch02PrimitiveRoots

/-!
# T1 Chapter 3: Quadratic Residues

The statements of Chapter 3 of T1 Elementary Number Theory. The Legendre symbol `(a/p)` is
Mathlib's `legendreSym p a`. For an odd prime `p` the exponent `(p - 1)/2` is `p / 2`.

These statements are not stated here: `prop:qres-half`, `prop:qres-even-index`, the
Tonelli-Shanks algorithm `thm:qres-tonelli-shanks`, `prop:qres-mod-2k`, `prop:qres-mod-n-count`,
`prop:qres-quadratic-sum`, `prop:qres-circle-count` and `prop:qres-least-nonresidue`.
-/

namespace Math3.T1

open Finset

/-! ### Residues and the Legendre symbol -/

/-- Let `p ∤ a`. Then `a` is a quadratic residue modulo `p` if `x² ≡ a (mod p)` has a
solution. -/
@[book "def:qres-residue"]
def IsQuadResidueBook (p : ℕ) (a : ℤ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p)

/-- Let `p ∤ a`. Then `a` is a quadratic nonresidue modulo `p` if `x² ≡ a (mod p)` has no
solution. -/
@[book "def:qres-residue"]
def IsQuadNonresidueBook (p : ℕ) (a : ℤ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ¬ IsSquare (a : ZMod p)

/-- The Legendre symbol `(a/p)`: 1 for a residue, -1 for a nonresidue and 0 if `p ∣ a`.

In Lean: Mathlib's `legendreSym p a`. -/
@[book "def:qres-legendre"]
abbrev legendreBook (p : ℕ) [Fact p.Prime] (a : ℤ) : ℤ :=
  legendreSym p a

/-- Euler's criterion: `(a/p) ≡ a^((p-1)/2) (mod p)`. -/
@[book "thm:qres-euler-criterion"]
theorem euler_criterion (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2) :=
  legendreSym.eq_pow p a

/-- Let `p` be an odd prime. The Legendre symbol is multiplicative: `(ab/p) = (a/p)(b/p)`.
Also `(a/p) = (b/p)` when `a ≡ b (mod p)`, and the sum of `(a/p)` over `a = 0, 1, …, p - 1`
is `0`. -/
@[book "prop:qres-multiplicative"]
theorem legendre_rules (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℤ) :
    legendreSym p (a * b) = legendreSym p a * legendreSym p b ∧
      (a ≡ b [ZMOD p] → legendreSym p a = legendreSym p b) ∧
      ∑ x ∈ range p, legendreSym p x = 0 := by
  refine ⟨legendreSym.mul p a b, fun h => ?_, ?_⟩
  · rw [legendreSym.mod p a, legendreSym.mod p b, show a % p = b % p from h]
  · have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    rw [← quadraticChar_sum_zero hc]
    refine Finset.sum_nbij' (fun a => (a : ZMod p)) (fun x => x.val) (by simp)
      (by simp [ZMod.val_lt]) (fun a ha => ZMod.val_cast_of_lt (Finset.mem_range.1 ha))
      (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => by simp [legendreSym])

/-- There are infinitely many primes `p ≡ 1 (mod 4)`. -/
@[book "prop:qres-primes-4k1"]
theorem infinite_primes_one_mod_four : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]}.Infinite :=
  Nat.infinite_setOfPred_prime_modEq_one (by norm_num)

/-- Gauss's lemma: `(a/p) = (-1)^μ`, where `μ` is the number of the multiples
`a, 2a, ..., ha` that are greater than `p/2` modulo `p`. -/
@[book "thm:qres-gauss-lemma"]
theorem gauss_lemma {p : ℕ} [Fact p.Prime] {a : ℤ} (hp : p ≠ 2) (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = (-1) ^ #{x ∈ Ico 1 (p / 2).succ | p / 2 < (a * x.cast : ZMod p).val} :=
  ZMod.gauss_lemma hp ha

/-- The supplementary laws: `-1` is a residue modulo the odd prime `p` exactly when
`p ≡ 1 (mod 4)`, and `2` is a residue exactly when `p ≡ ±1 (mod 8)`.

In Lean: the statements on the squares `-1` and `2` in `ZMod p`.

Partial: The formulas with the powers `(-1)^((p-1)/2)` and `(-1)^((p^2-1)/8)` are left out. -/
@[book "thm:qres-supplements"]
theorem supplements {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3) ∧ (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7) :=
  ⟨ZMod.exists_sq_eq_neg_one_iff, ZMod.exists_sq_eq_two_iff hp⟩

/-- Let `p ≡ 3 (mod 4)` and let `a` be a quadratic residue modulo `p`. Then `x = a^((p+1)/4)`
has `x² ≡ a (mod p)`. -/
@[book "prop:qres-root-3-mod-4"]
theorem sqrt_three_mod_four {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {a : ZMod p} (ha : a ≠ 0)
    (hsq : IsSquare a) : (a ^ ((p + 1) / 4)) ^ 2 = a := by
  have h := (ZMod.euler_criterion p ha).1 hsq
  have e : (p + 1) / 4 * 2 = p / 2 + 1 := by omega
  rw [← pow_mul, e, pow_succ, h, one_mul]

end Math3.T1
