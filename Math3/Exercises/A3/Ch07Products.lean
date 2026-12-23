/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.A3.Ch07Products

/-!
# A3 Groups, Chapter 7: exercises

The Lean form of some exercises of Chapter 7 of A3 Groups. Each exercise is a `def` of type
`Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill in.
The solutions are in `Math3.Solutions.A3.Ch07Products`.
-/

namespace Math3.Exercises.A3

open Math3.A3

/-- **Exercise (orders in products).** Show that `Z/2 × Z/4` is not cyclic and that `Z/4 × Z/9` is
cyclic.

Partial: This is task 2. Tasks 1 and 3 are not proved in Lean. -/
@[book "exr:sdp-orders"]
def SdpOrders : Prop :=
  ¬IsAddCyclic (ZMod 2 × ZMod 4) ∧ IsAddCyclic (ZMod 4 × ZMod 9)

/-- Replace `sorry` by your proof. -/
theorem sdpOrders : SdpOrders := by
  sorry

/-- **Exercise (a normal Sylow subgroup).** Let `P` be a normal Sylow `p`-subgroup of a finite
group `G` with `[G : P] = q^b` for a prime `q ≠ p`. Show that every Sylow `q`-subgroup of `G`
is a complement of `P`. -/
@[book "exr:sdp-normal-sylow"]
def SdpNormalSylow : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
    ∀ (P : Sylow p G), (P : Subgroup G).Normal → ∀ b : ℕ, (P : Subgroup G).index = q ^ b →
      ∀ Q : Sylow q G, Subgroup.IsComplement' (P : Subgroup G) Q

/-- Replace `sorry` by your proof. -/
theorem sdpNormalSylow : SdpNormalSylow := by
  sorry

/-- **Exercise (coprime orders split).** Let `G` be an abelian group of order `mn` with
`gcd(m, n) = 1`. Show that only `e` has both `g^m = e` and `g^n = e`, and that every `g` is a
product `hk` with `h^m = e` and `k^n = e`.

Partial: This is the content of tasks 1 and 2. Task 3, the orders of `H` and `K`, is not proved in
Lean. -/
@[book "exr:sdp-coprime-split"]
def SdpCoprimeSplit : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (m n : ℕ), m.Coprime n → Nat.card G = m * n →
    (∀ g : G, g ^ m = 1 → g ^ n = 1 → g = 1) ∧
      ∀ g : G, ∃ h k : G, h ^ m = 1 ∧ k ^ n = 1 ∧ g = h * k

/-- Replace `sorry` by your proof. -/
theorem sdpCoprimeSplit : SdpCoprimeSplit := by
  sorry

end Math3.Exercises.A3
