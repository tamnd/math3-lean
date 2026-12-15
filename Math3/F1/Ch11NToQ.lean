/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.F1.Ch03Proofs
import Math3.F1.Ch06Relations

/-!
# F1 Chapter 11: From ℕ to ℚ

This module states and proves the results of Chapter 11 of the volume F1.

* `IsPeanoSystem P z s` says that a type `P` with a start `z` and a step `s` satisfies the three
  Peano axioms. The natural numbers with `0` and `Nat.succ` form one.
* The recursion theorem is proved in any Peano system, by the intersection of the closed sets of
  pairs, as in the book. Its function `nqRec` defines the addition `nqAdd`, the multiplication
  `nqMul` and the order `nqLe` of a Peano system, and their rules are proved by induction from
  the axioms alone. On `ℕ` they are Lean's `+`, `*` and `≤`.
* The integers are the classes `IntPairs` of pairs of natural numbers of Chapter 6. This module
  adds the negative `nqIntNeg`, the product `nqIntMul` and the order `nqIntLe`, and proves the
  rules of `ℤ` through the value map `nqIntVal : IntPairs → ℤ`, which is a bijection.
* The rationals are the classes `NqRatPairs` of pairs `(a, b)` of integers with `b ≠ 0`, with the
  sum and the product of fractions. The value map `nqRatVal : NqRatPairs → ℚ` is a bijection onto
  Mathlib's `ℚ`, which stores each rational number in lowest terms.
* Long division of `p` by `q` gives the remainders `nqRem p q` and the digits `nqDigit p q`, and
  the digits repeat with a block of at most `q - 1` digits.
* The set `{q ∈ ℚ : q² < 2}` is bounded above and has no least upper bound in `ℚ`.
* `MyNat` is the copy of the natural numbers of the last section of the chapter, with the
  addition and the multiplication of the book and the first rules about them.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

/-! ### Peano systems -/

/-- A Peano system is a set `P` with an element `z ∈ P` and a function `s : P → P` such that:

1. `s` is injective;
2. `z` is not a value of `s`: `s(n) ≠ z` for each `n ∈ P`;
3. if a set `S ⊆ P` contains `z`, and contains `s(n)` whenever it contains `n`, then `S = P`.

We call `z` the start and `s` the successor function of the system. Property 3 is the induction
axiom.

In Lean: `P` is a type, and `S = P` reads `S = Set.univ`. -/
@[book "def:peano-system"]
def IsPeanoSystem (P : Type*) (z : P) (s : P → P) : Prop :=
  Function.Injective s ∧ (∀ n, s n ≠ z) ∧
    ∀ S : Set P, z ∈ S → (∀ n ∈ S, s n ∈ S) → S = Set.univ

/-- The natural numbers with the start `0` and the step `n ↦ n + 1` form a Peano system. -/
theorem isPeanoSystem_nat : IsPeanoSystem ℕ 0 Nat.succ := by
  refine ⟨Nat.succ_injective, Nat.succ_ne_zero, fun S h0 hs => ?_⟩
  ext n
  simp only [Set.mem_univ, iff_true]
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

variable {P : Type*} {z : P} {s : P → P}

/-- The principle of induction in a Peano system: a property of `z` that passes from `n` to
`s(n)` holds for each element. -/
theorem IsPeanoSystem.induction (hP : IsPeanoSystem P z s) {motive : P → Prop}
    (zero : motive z) (succ : ∀ n, motive n → motive (s n)) (n : P) : motive n := by
  have h : n ∈ {n | motive n} := hP.2.2 {n | motive n} zero succ ▸ Set.mem_univ n
  exact h

/-- Each number other than 0 is a successor. For each `n ∈ ℕ`, either `n = 0` or `n = s(m)` for
some `m ∈ ℕ`.

In Lean: `(P, z, s)` is any Peano system. -/
@[book "lem:nq-zero-or-successor"]
theorem nq_zero_or_successor (hP : IsPeanoSystem P z s) (n : P) : n = z ∨ ∃ m, n = s m := by
  induction n using hP.induction with
  | zero => exact Or.inl rfl
  | succ k _ => exact Or.inr ⟨k, rfl⟩

/-! ### The recursion theorem -/

/-- The intersection of all the closed sets of pairs: a set `R ⊆ P × X` is closed when
`(z, a) ∈ R`, and `(n, x) ∈ R` gives `(s(n), g(x)) ∈ R`. -/
def nqRecGraph {X : Type*} (z : P) (s : P → P) (a : X) (g : X → X) : Set (P × X) :=
  {p | ∀ R : Set (P × X), (z, a) ∈ R → (∀ n x, (n, x) ∈ R → (s n, g x) ∈ R) → p ∈ R}

/-- The recursion theorem. Let `(ℕ, 0, s)` be a Peano system. Let `X` be a set, let `a ∈ X`, and
let `g : X → X` be a function. Then there is exactly one function `f : ℕ → X` such that
`f(0) = a` and `f(s(n)) = g(f(n))` for each `n ∈ ℕ`.

In Lean: `(P, z, s)` is any Peano system and `X` is a type. -/
@[book "thm:recursion-theorem"]
theorem nq_recursion_theorem (hP : IsPeanoSystem P z s) {X : Type*} (a : X) (g : X → X) :
    ∃! f : P → X, f z = a ∧ ∀ n, f (s n) = g (f n) := by
  let F := nqRecGraph z s a g
  have hF0 : (z, a) ∈ F := fun _ h0 _ => h0
  have hFs : ∀ n x, (n, x) ∈ F → (s n, g x) ∈ F :=
    fun n x h R h0 hs => hs n x (h R h0 hs)
  -- `F` lies in each closed set, so a closed set `F \ {p}` with `p ∈ F` is impossible
  have hcut : ∀ p ∈ F, (z, a) ∈ F \ {p} →
      (∀ n x, (n, x) ∈ F \ {p} → (s n, g x) ∈ F \ {p}) → False :=
    fun p hp h0 hs => (hp _ h0 hs).2 (Set.mem_singleton p)
  have key : ∀ n, ∃! x, (n, x) ∈ F := by
    intro n
    induction n using hP.induction with
    | zero =>
      refine ⟨a, hF0, fun b hb => ?_⟩
      by_contra hba
      refine hcut (z, b) hb ⟨hF0, fun h => hba ?_⟩ fun n x hnx => ⟨hFs n x hnx.1, fun h => ?_⟩
      · exact (Prod.mk.inj (Set.mem_singleton_iff.1 h)).2.symm
      · exact hP.2.1 n (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1
    | succ n ih =>
      obtain ⟨x, hx, hxu⟩ := ih
      refine ⟨g x, hFs n x hx, fun y hy => ?_⟩
      by_contra hyx
      refine hcut (s n, y) hy ⟨hF0, fun h => ?_⟩ fun m w hmw => ⟨hFs m w hmw.1, fun h => ?_⟩
      · exact hP.2.1 n (Prod.mk.inj (Set.mem_singleton_iff.1 h)).1.symm
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
        obtain rfl : m = n := hP.1 h1
        exact hyx (by rw [← h2, hxu w hmw.1])
  have key' : ∀ n, ∃ x, (n, x) ∈ F ∧ ∀ y, (n, y) ∈ F → y = x := key
  choose f hf hfu using key'
  refine ⟨f, ⟨(hfu z a hF0).symm, fun n => (hfu (s n) _ (hFs n (f n) (hf n))).symm⟩, ?_⟩
  rintro f' ⟨h0, hs⟩
  funext n
  induction n using hP.induction with
  | zero => rw [h0]; exact hfu z a hF0
  | succ n ih => rw [hs, ih]; exact hfu (s n) _ (hFs n (f n) (hf n))

/-- The function that the recursion theorem gives: `f(z) = a` and `f(s(n)) = g(f(n))`. -/
noncomputable def nqRec (hP : IsPeanoSystem P z s) {X : Type*} (a : X) (g : X → X) : P → X :=
  Classical.choose (nq_recursion_theorem hP a g).exists

theorem nqRec_zero (hP : IsPeanoSystem P z s) {X : Type*} (a : X) (g : X → X) :
    nqRec hP a g z = a :=
  (Classical.choose_spec (nq_recursion_theorem hP a g).exists).1

theorem nqRec_succ (hP : IsPeanoSystem P z s) {X : Type*} (a : X) (g : X → X) (n : P) :
    nqRec hP a g (s n) = g (nqRec hP a g n) :=
  (Classical.choose_spec (nq_recursion_theorem hP a g).exists).2 n

/-! ### Addition -/

/-- The sum `m + n` in a Peano system: the recursion theorem with `a = m` and `g = s` gives
`m + 0 = m` and `m + s(n) = s(m + n)`. -/
noncomputable def nqAdd (hP : IsPeanoSystem P z s) (m n : P) : P :=
  nqRec hP m s n

theorem nqAdd_zero (hP : IsPeanoSystem P z s) (m : P) : nqAdd hP m z = m :=
  nqRec_zero hP m s

theorem nqAdd_succ (hP : IsPeanoSystem P z s) (m n : P) :
    nqAdd hP m (s n) = s (nqAdd hP m n) :=
  nqRec_succ hP m s n

/-- Zero and successor on the left. For all `m, n ∈ ℕ`:

1. `0 + n = n`;
2. `s(m) + n = s(m + n)`. -/
@[book "lem:nq-add-left"]
theorem nq_add_left (hP : IsPeanoSystem P z s) :
    (∀ n, nqAdd hP z n = n) ∧ ∀ m n, nqAdd hP (s m) n = s (nqAdd hP m n) := by
  refine ⟨fun n => ?_, fun m n => ?_⟩
  · induction n using hP.induction with
    | zero => exact nqAdd_zero hP z
    | succ k ih => rw [nqAdd_succ, ih]
  · induction n using hP.induction with
    | zero => rw [nqAdd_zero, nqAdd_zero]
    | succ k ih => rw [nqAdd_succ hP (s m) k, ih, nqAdd_succ hP m k]

/-- Addition is commutative. For all `m, n ∈ ℕ`, `m + n = n + m`. -/
@[book "prop:nat-add-comm"]
theorem nq_add_comm (hP : IsPeanoSystem P z s) (m n : P) : nqAdd hP m n = nqAdd hP n m := by
  induction n using hP.induction with
  | zero => rw [nqAdd_zero, (nq_add_left hP).1]
  | succ k ih => rw [nqAdd_succ hP m k, ih, (nq_add_left hP).2]

/-- Addition is associative: `(k + m) + n = k + (m + n)`. -/
theorem nqAdd_assoc (hP : IsPeanoSystem P z s) (k m n : P) :
    nqAdd hP (nqAdd hP k m) n = nqAdd hP k (nqAdd hP m n) := by
  induction n using hP.induction with
  | zero => rw [nqAdd_zero, nqAdd_zero]
  | succ j ih => rw [nqAdd_succ, nqAdd_succ, nqAdd_succ, ih]

/-- Cancellation. For all `k, m, n ∈ ℕ`:

1. if `k + m = k + n`, then `m = n`;
2. if `m + n = 0`, then `m = 0` and `n = 0`. -/
@[book "prop:nq-add-cancel"]
theorem nq_add_cancel (hP : IsPeanoSystem P z s) :
    (∀ k m n, nqAdd hP k m = nqAdd hP k n → m = n) ∧
      ∀ m n, nqAdd hP m n = z → m = z ∧ n = z := by
  refine ⟨fun k m n => ?_, fun m n h => ?_⟩
  · induction k using hP.induction with
    | zero =>
      intro h
      rwa [(nq_add_left hP).1, (nq_add_left hP).1] at h
    | succ k ih =>
      intro h
      rw [(nq_add_left hP).2, (nq_add_left hP).2] at h
      exact ih (hP.1 h)
  · rcases nq_zero_or_successor hP n with rfl | ⟨j, rfl⟩
    · rw [nqAdd_zero] at h
      exact ⟨h, rfl⟩
    · rw [nqAdd_succ] at h
      exact absurd h (hP.2.1 _)

/-! ### Multiplication -/

/-- The product `m · n` in a Peano system: the recursion theorem with `a = 0` and
`g(x) = x + m` gives `m · 0 = 0` and `m · s(n) = m · n + m`. -/
noncomputable def nqMul (hP : IsPeanoSystem P z s) (m n : P) : P :=
  nqRec hP z (fun x => nqAdd hP x m) n

theorem nqMul_zero (hP : IsPeanoSystem P z s) (m : P) : nqMul hP m z = z :=
  nqRec_zero hP z _

theorem nqMul_succ (hP : IsPeanoSystem P z s) (m n : P) :
    nqMul hP m (s n) = nqAdd hP (nqMul hP m n) m :=
  nqRec_succ hP z _ n

theorem nqMul_zero_left (hP : IsPeanoSystem P z s) (n : P) : nqMul hP z n = z := by
  induction n using hP.induction with
  | zero => exact nqMul_zero hP z
  | succ k ih => rw [nqMul_succ, ih, nqAdd_zero]

theorem nqMul_succ_left (hP : IsPeanoSystem P z s) (m n : P) :
    nqMul hP (s m) n = nqAdd hP (nqMul hP m n) n := by
  induction n using hP.induction with
  | zero => rw [nqMul_zero, nqMul_zero, nqAdd_zero]
  | succ k ih =>
    rw [nqMul_succ hP (s m) k, ih, nqMul_succ hP m k, nqAdd_succ hP _ m, nqAdd_succ hP _ k,
      nqAdd_assoc hP _ k m, nqAdd_assoc hP _ m k, nq_add_comm hP k m]

theorem nqMul_add (hP : IsPeanoSystem P z s) (k m n : P) :
    nqMul hP k (nqAdd hP m n) = nqAdd hP (nqMul hP k m) (nqMul hP k n) := by
  induction n using hP.induction with
  | zero => rw [nqAdd_zero, nqMul_zero, nqAdd_zero]
  | succ j ih =>
    rw [nqAdd_succ hP m j, nqMul_succ hP k (nqAdd hP m j), ih, nqMul_succ hP k j, nqAdd_assoc]

theorem nqMul_comm (hP : IsPeanoSystem P z s) (m n : P) : nqMul hP m n = nqMul hP n m := by
  induction n using hP.induction with
  | zero => rw [nqMul_zero, nqMul_zero_left]
  | succ k ih => rw [nqMul_succ hP m k, ih, nqMul_succ_left hP k m]

/-- The rules of multiplication. For all `k, m, n ∈ ℕ`:

1. `0 · n = 0`, `s(m) · n = mn + n`, and `1 · n = n`;
2. `k(m + n) = km + kn`;
3. `mn = nm`;
4. `(km)n = k(mn)`;
5. if `mn = 0`, then `m = 0` or `n = 0`.

In Lean: `1` is `s z`. -/
@[book "prop:nq-mul-rules"]
theorem nq_mul_rules (hP : IsPeanoSystem P z s) :
    ((∀ n, nqMul hP z n = z) ∧ (∀ m n, nqMul hP (s m) n = nqAdd hP (nqMul hP m n) n) ∧
        ∀ n, nqMul hP (s z) n = n) ∧
      (∀ k m n, nqMul hP k (nqAdd hP m n) = nqAdd hP (nqMul hP k m) (nqMul hP k n)) ∧
      (∀ m n, nqMul hP m n = nqMul hP n m) ∧
      (∀ k m n, nqMul hP (nqMul hP k m) n = nqMul hP k (nqMul hP m n)) ∧
      ∀ m n, nqMul hP m n = z → m = z ∨ n = z := by
  refine ⟨⟨nqMul_zero_left hP, nqMul_succ_left hP, fun n => ?_⟩, nqMul_add hP, nqMul_comm hP,
    fun k m n => ?_, fun m n h => ?_⟩
  · rw [nqMul_succ_left, nqMul_zero_left, (nq_add_left hP).1]
  · induction n using hP.induction with
    | zero => rw [nqMul_zero, nqMul_zero, nqMul_zero]
    | succ j ih => rw [nqMul_succ hP (nqMul hP k m) j, nqMul_succ hP m j, ih, nqMul_add]
  · rcases nq_zero_or_successor hP m with rfl | ⟨a, rfl⟩
    · exact Or.inl rfl
    rcases nq_zero_or_successor hP n with rfl | ⟨b, rfl⟩
    · exact Or.inr rfl
    rw [nqMul_succ, nqAdd_succ] at h
    exact absurd h (hP.2.1 _)

/-! ### Order -/

/-- The order on `ℕ`. For `m, n ∈ ℕ`, `m ≤ n` means that `n = m + k` for some `k ∈ ℕ`. -/
@[book "def:nq-nat-order"]
def nqLe (hP : IsPeanoSystem P z s) (m n : P) : Prop :=
  ∃ k, n = nqAdd hP m k

/-- We write `m < n` when `m ≤ n` and `m ≠ n`. -/
@[book "def:nq-nat-order"]
def nqLt (hP : IsPeanoSystem P z s) (m n : P) : Prop :=
  nqLe hP m n ∧ m ≠ n

/-- `ℕ` is totally ordered. The relation `≤` is a total order on `ℕ`. For all `k, m, n ∈ ℕ`:

1. `m < n` if and only if `s(m) ≤ n`;
2. if `m ≤ n`, then `m + k ≤ n + k` and `mk ≤ nk`. -/
@[book "prop:nq-nat-order"]
theorem nq_nat_order (hP : IsPeanoSystem P z s) :
    RelTotalOrder (nqLe hP) ∧ (∀ m n, nqLt hP m n ↔ nqLe hP (s m) n) ∧
      ∀ k m n, nqLe hP m n →
        nqLe hP (nqAdd hP m k) (nqAdd hP n k) ∧ nqLe hP (nqMul hP m k) (nqMul hP n k) := by
  have hcan := nq_add_cancel hP
  refine ⟨⟨⟨fun m => ⟨z, (nqAdd_zero hP m).symm⟩, ?_, ?_⟩, fun m n => ?_⟩, fun m n => ?_, ?_⟩
  · rintro m n ⟨k, hk⟩ ⟨l, hl⟩
    have h1 : nqAdd hP m (nqAdd hP k l) = nqAdd hP m z := by
      rw [← nqAdd_assoc, ← hk, ← hl, nqAdd_zero]
    rw [hk, (hcan.2 k l (hcan.1 _ _ _ h1)).1, nqAdd_zero]
  · rintro m n p ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨nqAdd hP k l, by rw [hl, hk, nqAdd_assoc]⟩
  · induction n using hP.induction with
    | zero => exact Or.inr ⟨m, ((nq_add_left hP).1 m).symm⟩
    | succ n ih =>
      rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨s k, by rw [nqAdd_succ, hk]⟩
      · rcases nq_zero_or_successor hP k with hk0 | ⟨j, rfl⟩
        · rw [hk0] at hk
          exact Or.inl ⟨s z, by rw [nqAdd_succ, nqAdd_zero, hk, nqAdd_zero]⟩
        · exact Or.inr ⟨j, by rw [hk, nqAdd_succ, (nq_add_left hP).2]⟩
  · constructor
    · rintro ⟨⟨k, hk⟩, hne⟩
      rcases nq_zero_or_successor hP k with rfl | ⟨j, rfl⟩
      · exact absurd (hk.trans (nqAdd_zero hP m)).symm hne
      · exact ⟨j, by rw [hk, nqAdd_succ, (nq_add_left hP).2]⟩
    · rintro ⟨j, hj⟩
      refine ⟨⟨s j, by rw [hj, nqAdd_succ, (nq_add_left hP).2]⟩, fun h => ?_⟩
      have h1 : nqAdd hP m z = nqAdd hP m (s j) := by
        rw [nqAdd_zero, nqAdd_succ, ← (nq_add_left hP).2, ← hj, h]
      exact hP.2.1 j (hcan.1 _ _ _ h1).symm
  · rintro k m n ⟨j, hj⟩
    refine ⟨⟨j, ?_⟩, ⟨nqMul hP j k, ?_⟩⟩
    · rw [hj, nqAdd_assoc hP m j k, nq_add_comm hP j k, ← nqAdd_assoc]
    · rw [hj, nqMul_comm hP (nqAdd hP m j) k, nqMul_add, nqMul_comm hP k m, nqMul_comm hP k j]

/-- On `ℕ` the sum of the Peano system is Lean's sum. -/
theorem nqAdd_nat (m n : ℕ) : nqAdd isPeanoSystem_nat m n = m + n := by
  induction n with
  | zero => exact nqAdd_zero isPeanoSystem_nat m
  | succ k ih => exact (nqAdd_succ isPeanoSystem_nat m k).trans (congrArg Nat.succ ih)

/-- On `ℕ` the product of the Peano system is Lean's product. -/
theorem nqMul_nat (m n : ℕ) : nqMul isPeanoSystem_nat m n = m * n := by
  induction n with
  | zero => exact nqMul_zero isPeanoSystem_nat m
  | succ k ih => exact (nqMul_succ isPeanoSystem_nat m k).trans (by rw [nqAdd_nat, ih]; ring)

/-- On `ℕ` the order of the Peano system is Lean's order. -/
theorem nqLe_nat_iff (m n : ℕ) : nqLe isPeanoSystem_nat m n ↔ m ≤ n := by
  constructor
  · rintro ⟨k, hk⟩
    rw [hk, nqAdd_nat]
    omega
  · intro h
    exact ⟨n - m, by rw [nqAdd_nat]; omega⟩

/-! ### The integers as a quotient -/

/-- The integer that a class of pairs stands for: `a - b` for a representative `(a, b)`. -/
noncomputable def nqIntVal (x : IntPairs) : ℤ :=
  ((relRep x).1 : ℤ) - (relRep x).2

theorem nqIntVal_mk (p : ℕ × ℕ) : nqIntVal (relQuotientMap intPairRel p) = (p.1 : ℤ) - p.2 :=
  (intPairRel_iff _ _).1
    ((relQuotientMap_eq_iff intPairRel_equivalence).1 (relQuotientMap_relRep _))

theorem nqIntVal_class (a b : ℕ) : nqIntVal (intPairClass a b) = (a : ℤ) - b :=
  nqIntVal_mk (a, b)

theorem nqInt_eq_iff {x y : IntPairs} : x = y ↔ nqIntVal x = nqIntVal y := by
  refine ⟨congrArg nqIntVal, fun h => ?_⟩
  rw [← relQuotientMap_relRep x, ← relQuotientMap_relRep y,
    relQuotientMap_eq_iff intPairRel_equivalence, intPairRel_iff]
  exact h

theorem nqIntVal_injective : Function.Injective nqIntVal :=
  fun _ _ h => nqInt_eq_iff.2 h

theorem nqIntVal_surjective : Function.Surjective nqIntVal := by
  intro n
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact ⟨intPairClass m 0, by rw [nqIntVal_class]; simp⟩
  · exact ⟨intPairClass 0 m, by rw [nqIntVal_class]; simp⟩

/-- The integers as classes of pairs are in bijection with Mathlib's `ℤ`. -/
noncomputable def nqIntPairsEquiv : IntPairs ≃ ℤ :=
  Equiv.ofBijective nqIntVal ⟨nqIntVal_injective, nqIntVal_surjective⟩

/-- The negative `-[(a, b)] = [(b, a)]`, applied to a chosen representative. -/
noncomputable def nqIntNeg (x : IntPairs) : IntPairs :=
  intPairClass (relRep x).2 (relRep x).1

/-- The product `[(a, b)] · [(c, d)] = [(ac + bd, ad + bc)]`, applied to chosen
representatives. -/
noncomputable def nqIntMul (x y : IntPairs) : IntPairs :=
  intPairClass ((relRep x).1 * (relRep y).1 + (relRep x).2 * (relRep y).2)
    ((relRep x).1 * (relRep y).2 + (relRep x).2 * (relRep y).1)

/-- The order: `[(a, b)] ≤ [(c, d)]` means `a + d ≤ b + c`, for chosen representatives. -/
def nqIntLe (x y : IntPairs) : Prop :=
  (relRep x).1 + (relRep y).2 ≤ (relRep x).2 + (relRep y).1

theorem nqIntVal_add (x y : IntPairs) : nqIntVal (intPairAdd x y) = nqIntVal x + nqIntVal y := by
  unfold intPairAdd
  rw [nqIntVal_mk]
  unfold nqIntVal
  push_cast
  ring

theorem nqIntVal_neg (x : IntPairs) : nqIntVal (nqIntNeg x) = -nqIntVal x := by
  unfold nqIntNeg
  rw [nqIntVal_class]
  unfold nqIntVal
  ring

theorem nqIntVal_mul (x y : IntPairs) : nqIntVal (nqIntMul x y) = nqIntVal x * nqIntVal y := by
  unfold nqIntMul
  rw [nqIntVal_class]
  unfold nqIntVal
  push_cast
  ring

theorem nqIntLe_iff (x y : IntPairs) : nqIntLe x y ↔ nqIntVal x ≤ nqIntVal y := by
  unfold nqIntLe nqIntVal
  omega

/-- Multiplication of integers is well defined. If `(a, b) ∼ (a', b')` and `(c, d) ∼ (c', d')`,
then `(ac + bd, ad + bc) ∼ (a'c' + b'd', a'd' + b'c')`. -/
@[book "prop:nq-int-mul"]
theorem nq_int_mul_well_defined {a b a' b' c d c' d' : ℕ} (h1 : intPairRel (a, b) (a', b'))
    (h2 : intPairRel (c, d) (c', d')) :
    intPairRel (a * c + b * d, a * d + b * c) (a' * c' + b' * d', a' * d' + b' * c') := by
  unfold intPairRel at *
  dsimp only at *
  zify at h1 h2 ⊢
  linear_combination ((c : ℤ) - d) * h1 + ((a' : ℤ) - b') * h2

theorem nqIntMul_class (a b c d : ℕ) :
    nqIntMul (intPairClass a b) (intPairClass c d) =
      intPairClass (a * c + b * d) (a * d + b * c) := by
  rw [nqInt_eq_iff, nqIntVal_mul, nqIntVal_class, nqIntVal_class, nqIntVal_class]
  push_cast
  ring

/-- A relation that is `≤` read through an injective map into a linear order is a total
order. -/
theorem nqRelTotalOrder_of_iff {α β : Type*} [LinearOrder β] {r : α → α → Prop} {f : α → β}
    (hf : Function.Injective f) (hr : ∀ x y, r x y ↔ f x ≤ f y) : RelTotalOrder r :=
  ⟨⟨fun x => (hr x x).2 le_rfl,
      fun x y h1 h2 => hf (le_antisymm ((hr x y).1 h1) ((hr y x).1 h2)),
      fun x y w h1 h2 => (hr x w).2 (le_trans ((hr x y).1 h1) ((hr y w).1 h2))⟩,
    fun x y => (le_total (f x) (f y)).imp (hr x y).2 (hr y x).2⟩

/-- The rules of `ℤ`. Let `0 = [(0, 0)]` and `1 = [(1, 0)]`. For all integers `x, y, w`:

1. `x + y = y + x`, `(x + y) + w = x + (y + w)`, `x + 0 = x`, and `x + (-x) = 0`;
2. `xy = yx`, `(xy)w = x(yw)`, `x · 1 = x`, and `x(y + w) = xy + xw`;
3. `0 ≠ 1`, and if `xy = 0`, then `x = 0` or `y = 0`;
4. `≤` is a total order; if `x ≤ y`, then `x + w ≤ y + w`; and if `0 ≤ x` and `0 ≤ y`, then
   `0 ≤ xy`;
5. the map `ℕ → ℤ`, `m ↦ [(m, 0)]`, is injective, and it keeps sums, products and the order.

In Lean: `ℤ` is `IntPairs` of Chapter 6, with the sum `intPairAdd`, the negative `nqIntNeg`, the
product `nqIntMul` and the order `nqIntLe`. -/
@[book "prop:nq-int-rules"]
theorem nq_int_rules :
    (∀ x y w : IntPairs, intPairAdd x y = intPairAdd y x ∧
        intPairAdd (intPairAdd x y) w = intPairAdd x (intPairAdd y w) ∧
        intPairAdd x (intPairClass 0 0) = x ∧ intPairAdd x (nqIntNeg x) = intPairClass 0 0) ∧
      (∀ x y w : IntPairs, nqIntMul x y = nqIntMul y x ∧
        nqIntMul (nqIntMul x y) w = nqIntMul x (nqIntMul y w) ∧
        nqIntMul x (intPairClass 1 0) = x ∧
        nqIntMul x (intPairAdd y w) = intPairAdd (nqIntMul x y) (nqIntMul x w)) ∧
      (intPairClass 0 0 ≠ intPairClass 1 0 ∧
        ∀ x y, nqIntMul x y = intPairClass 0 0 → x = intPairClass 0 0 ∨ y = intPairClass 0 0) ∧
      (RelTotalOrder nqIntLe ∧
        (∀ x y w, nqIntLe x y → nqIntLe (intPairAdd x w) (intPairAdd y w)) ∧
        ∀ x y, nqIntLe (intPairClass 0 0) x → nqIntLe (intPairClass 0 0) y →
          nqIntLe (intPairClass 0 0) (nqIntMul x y)) ∧
      (Function.Injective (fun m : ℕ => intPairClass m 0) ∧
        (∀ m n : ℕ, intPairAdd (intPairClass m 0) (intPairClass n 0) = intPairClass (m + n) 0) ∧
        (∀ m n : ℕ, nqIntMul (intPairClass m 0) (intPairClass n 0) = intPairClass (m * n) 0) ∧
        ∀ m n : ℕ, nqIntLe (intPairClass m 0) (intPairClass n 0) ↔ m ≤ n) := by
  refine ⟨fun x y w => ⟨?_, ?_, ?_, ?_⟩, fun x y w => ⟨?_, ?_, ?_, ?_⟩, ⟨?_, fun x y h => ?_⟩,
    ⟨nqRelTotalOrder_of_iff nqIntVal_injective nqIntLe_iff, fun x y w h => ?_,
      fun x y hx hy => ?_⟩, ⟨fun m n h => ?_, fun m n => ?_, fun m n => ?_, fun m n => ?_⟩⟩
  all_goals
    simp only [nqInt_eq_iff, nqIntLe_iff, nqIntVal_add, nqIntVal_neg, nqIntVal_mul,
      nqIntVal_class, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_mul, sub_zero,
      Ne] at *
  all_goals
    first
    | ring1
    | exact mul_eq_zero.1 h
    | exact mul_nonneg hx hy
    | exact_mod_cast h
    | exact Nat.cast_le
    | linarith

/-! ### The rationals as a quotient -/

/-- On `ℤ × ℤ*`, where `ℤ*` is the set of the integers other than `0`, let `(a, b) ∼ (c, d)`
mean `ad = bc`. -/
@[book "def:rat-pair"]
def nqRatRel (p q : ℤ × {b : ℤ // b ≠ 0}) : Prop :=
  p.1 * q.2 = p.2 * q.1

/-- The rational numbers are the elements of the quotient set `ℚ = (ℤ × ℤ*)/∼`. -/
@[book "def:rat-pair"]
abbrev NqRatPairs : Set (Set (ℤ × {b : ℤ // b ≠ 0})) :=
  relQuotient nqRatRel

/-- The class `a/b` of the pair `(a, b)`. -/
def nqRatClass (a b : ℤ) (hb : b ≠ 0) : NqRatPairs :=
  relQuotientMap nqRatRel (a, ⟨b, hb⟩)

/-- The fraction `a / b` in Mathlib's `ℚ` of a pair `(a, b)`. -/
def nqRatPairVal (p : ℤ × {b : ℤ // b ≠ 0}) : ℚ :=
  (p.1 : ℚ) / ((p.2 : ℤ) : ℚ)

theorem nqRatRel_iff (p q : ℤ × {b : ℤ // b ≠ 0}) :
    nqRatRel p q ↔ nqRatPairVal p = nqRatPairVal q := by
  have hb : ((p.2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast p.2.2
  have hd : ((q.2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast q.2.2
  unfold nqRatPairVal nqRatRel
  rw [div_eq_div_iff hb hd, mul_comm (q.1 : ℚ)]
  norm_cast

/-- The relation `∼` on `ℤ × ℤ*` is an equivalence relation. -/
theorem nqRatRel_equivalence : RelEquivalence nqRatRel :=
  ⟨fun p => (nqRatRel_iff p p).2 rfl,
    fun p q h => (nqRatRel_iff q p).2 ((nqRatRel_iff p q).1 h).symm,
    fun p q w h1 h2 => (nqRatRel_iff p w).2 (((nqRatRel_iff p q).1 h1).trans
      ((nqRatRel_iff q w).1 h2))⟩

/-- The sum of pairs, `(a, b) + (c, d) = (ad + bc, bd)`. -/
def nqRatPairAdd (p q : ℤ × {b : ℤ // b ≠ 0}) : ℤ × {b : ℤ // b ≠ 0} :=
  (p.1 * q.2 + p.2 * q.1, ⟨p.2 * q.2, mul_ne_zero p.2.2 q.2.2⟩)

/-- The product of pairs, `(a, b) · (c, d) = (ac, bd)`. -/
def nqRatPairMul (p q : ℤ × {b : ℤ // b ≠ 0}) : ℤ × {b : ℤ // b ≠ 0} :=
  (p.1 * q.1, ⟨p.2 * q.2, mul_ne_zero p.2.2 q.2.2⟩)

/-- The negative of a pair, `-(a, b) = (-a, b)`. -/
def nqRatPairNeg (p : ℤ × {b : ℤ // b ≠ 0}) : ℤ × {b : ℤ // b ≠ 0} :=
  (-p.1, p.2)

theorem nqRatPairVal_add (p q : ℤ × {b : ℤ // b ≠ 0}) :
    nqRatPairVal (nqRatPairAdd p q) = nqRatPairVal p + nqRatPairVal q := by
  have hb : ((p.2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast p.2.2
  have hd : ((q.2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast q.2.2
  simp only [nqRatPairVal, nqRatPairAdd]
  rw [div_add_div _ _ hb hd, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul]

theorem nqRatPairVal_mul (p q : ℤ × {b : ℤ // b ≠ 0}) :
    nqRatPairVal (nqRatPairMul p q) = nqRatPairVal p * nqRatPairVal q := by
  simp only [nqRatPairVal, nqRatPairMul]
  rw [div_mul_div_comm, Int.cast_mul, Int.cast_mul]

theorem nqRatPairVal_neg (p : ℤ × {b : ℤ // b ≠ 0}) :
    nqRatPairVal (nqRatPairNeg p) = -nqRatPairVal p := by
  simp only [nqRatPairVal, nqRatPairNeg]
  rw [Int.cast_neg, neg_div]

/-- The sum of two classes, by the rule `a/b + c/d = (ad + bc)/(bd)` applied to chosen
representatives. -/
noncomputable def nqRatAdd (x y : NqRatPairs) : NqRatPairs :=
  relQuotientMap nqRatRel (nqRatPairAdd (relRep x) (relRep y))

/-- The product of two classes, by the rule `a/b · c/d = (ac)/(bd)` applied to chosen
representatives. -/
noncomputable def nqRatMul (x y : NqRatPairs) : NqRatPairs :=
  relQuotientMap nqRatRel (nqRatPairMul (relRep x) (relRep y))

/-- The negative of a class, `-(a/b) = (-a)/b`, applied to a chosen representative. -/
noncomputable def nqRatNeg (x : NqRatPairs) : NqRatPairs :=
  relQuotientMap nqRatRel (nqRatPairNeg (relRep x))

/-- The rational number `0 = 0/1`. -/
def nqRatZero : NqRatPairs :=
  nqRatClass 0 1 one_ne_zero

/-- The rational number `1 = 1/1`. -/
def nqRatOne : NqRatPairs :=
  nqRatClass 1 1 one_ne_zero

/-- The value in Mathlib's `ℚ` of a class: `a / b` for a representative `(a, b)`. -/
noncomputable def nqRatVal (x : NqRatPairs) : ℚ :=
  nqRatPairVal (relRep x)

theorem nqRatVal_mk (p : ℤ × {b : ℤ // b ≠ 0}) :
    nqRatVal (relQuotientMap nqRatRel p) = nqRatPairVal p :=
  (nqRatRel_iff _ _).1
    ((relQuotientMap_eq_iff nqRatRel_equivalence).1 (relQuotientMap_relRep _))

theorem nqRatVal_class (a b : ℤ) (hb : b ≠ 0) : nqRatVal (nqRatClass a b hb) = (a : ℚ) / b :=
  nqRatVal_mk _

theorem nqRat_eq_iff {x y : NqRatPairs} : x = y ↔ nqRatVal x = nqRatVal y := by
  refine ⟨congrArg nqRatVal, fun h => ?_⟩
  rw [← relQuotientMap_relRep x, ← relQuotientMap_relRep y,
    relQuotientMap_eq_iff nqRatRel_equivalence, nqRatRel_iff]
  exact h

theorem nqRatVal_add (x y : NqRatPairs) : nqRatVal (nqRatAdd x y) = nqRatVal x + nqRatVal y :=
  (nqRatVal_mk _).trans (nqRatPairVal_add _ _)

theorem nqRatVal_mul (x y : NqRatPairs) : nqRatVal (nqRatMul x y) = nqRatVal x * nqRatVal y :=
  (nqRatVal_mk _).trans (nqRatPairVal_mul _ _)

theorem nqRatVal_neg (x : NqRatPairs) : nqRatVal (nqRatNeg x) = -nqRatVal x :=
  (nqRatVal_mk _).trans (nqRatPairVal_neg _)

theorem nqRatVal_zero : nqRatVal nqRatZero = 0 := by
  rw [nqRatZero, nqRatVal_class]
  simp

theorem nqRatVal_one : nqRatVal nqRatOne = 1 := by
  rw [nqRatOne, nqRatVal_class]
  simp

theorem nqRatVal_injective : Function.Injective nqRatVal :=
  fun _ _ h => nqRat_eq_iff.2 h

theorem nqRatVal_surjective : Function.Surjective nqRatVal := by
  intro q
  refine ⟨nqRatClass q.num q.den (by exact_mod_cast q.den_nz), ?_⟩
  rw [nqRatVal_class, Int.cast_natCast, Rat.num_div_den]

/-- The rationals as classes of pairs are in bijection with Mathlib's `ℚ`. -/
noncomputable def nqRatPairsEquiv : NqRatPairs ≃ ℚ :=
  Equiv.ofBijective nqRatVal ⟨nqRatVal_injective, nqRatVal_surjective⟩

/-- The field operations on `ℚ`.

1. The addition `a/b + c/d = (ad + bc)/(bd)` and the multiplication `a/b · c/d = (ac)/(bd)` are
   well defined.
2. With `0 = 0/1` and `1 = 1/1`, the rules 1, 2 and 3 of the rules of `ℤ` hold in `ℚ`.
3. Each `x ∈ ℚ` with `x ≠ 0` has an inverse `x⁻¹`, with `x · x⁻¹ = 1`: if `x = a/b`, then
   `a ≠ 0` and `x⁻¹ = b/a`.
4. The map `ℤ → ℚ`, `a ↦ a/1`, is injective and keeps sums and products.

In Lean: part 1 says that related pairs give related sums and products. The operations on
classes apply the rules to chosen representatives. -/
@[book "prop:rat-pair-field-ops"]
theorem nq_rat_field_ops :
    (∀ p p' q q' : ℤ × {b : ℤ // b ≠ 0}, nqRatRel p p' → nqRatRel q q' →
        nqRatRel (nqRatPairAdd p q) (nqRatPairAdd p' q') ∧
          nqRatRel (nqRatPairMul p q) (nqRatPairMul p' q')) ∧
      ((∀ x y w : NqRatPairs, nqRatAdd x y = nqRatAdd y x ∧
          nqRatAdd (nqRatAdd x y) w = nqRatAdd x (nqRatAdd y w) ∧
          nqRatAdd x nqRatZero = x ∧ nqRatAdd x (nqRatNeg x) = nqRatZero) ∧
        (∀ x y w : NqRatPairs, nqRatMul x y = nqRatMul y x ∧
          nqRatMul (nqRatMul x y) w = nqRatMul x (nqRatMul y w) ∧
          nqRatMul x nqRatOne = x ∧
          nqRatMul x (nqRatAdd y w) = nqRatAdd (nqRatMul x y) (nqRatMul x w)) ∧
        (nqRatZero ≠ nqRatOne ∧
          ∀ x y, nqRatMul x y = nqRatZero → x = nqRatZero ∨ y = nqRatZero)) ∧
      (∀ (a b : ℤ) (hb : b ≠ 0), nqRatClass a b hb ≠ nqRatZero →
        ∃ ha : a ≠ 0, nqRatMul (nqRatClass a b hb) (nqRatClass b a ha) = nqRatOne) ∧
      (Function.Injective (fun a : ℤ => nqRatClass a 1 one_ne_zero) ∧
        (∀ a a' : ℤ, nqRatAdd (nqRatClass a 1 one_ne_zero) (nqRatClass a' 1 one_ne_zero) =
          nqRatClass (a + a') 1 one_ne_zero) ∧
        ∀ a a' : ℤ, nqRatMul (nqRatClass a 1 one_ne_zero) (nqRatClass a' 1 one_ne_zero) =
          nqRatClass (a * a') 1 one_ne_zero) := by
  have hinv : ∀ (a b : ℤ) (hb : b ≠ 0), nqRatClass a b hb ≠ nqRatZero →
      ∃ ha : a ≠ 0, nqRatMul (nqRatClass a b hb) (nqRatClass b a ha) = nqRatOne := by
    intro a b hb hx
    have ha : a ≠ 0 := by
      rintro rfl
      exact hx (by rw [nqRat_eq_iff, nqRatVal_class, nqRatVal_zero]; simp)
    refine ⟨ha, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [nqRat_eq_iff, nqRatVal_mul, nqRatVal_class, nqRatVal_class, nqRatVal_one,
      div_mul_div_comm, mul_comm (a : ℚ), div_self (mul_ne_zero hb' ha')]
  refine ⟨fun p p' q q' hp hq => ⟨?_, ?_⟩, ⟨fun x y w => ⟨?_, ?_, ?_, ?_⟩,
    fun x y w => ⟨?_, ?_, ?_, ?_⟩, ⟨?_, fun x y h => ?_⟩⟩, hinv,
      ⟨fun a a' h => ?_, fun a a' => ?_, fun a a' => ?_⟩⟩
  all_goals
    simp only [nqRatRel_iff, nqRatPairVal_add, nqRatPairVal_mul, nqRat_eq_iff, nqRatVal_add,
      nqRatVal_mul, nqRatVal_neg, nqRatVal_zero, nqRatVal_one, nqRatVal_class, Int.cast_add,
      Int.cast_mul, Int.cast_one, div_one, Ne] at *
  all_goals
    first
    | ring1
    | rw [hp, hq]
    | exact mul_eq_zero.1 h
    | exact_mod_cast h
    | norm_num

/-- Lowest terms. Each rational number has exactly one pair `(a, b)` with `b > 0` and
`gcd(a, b) = 1`.

In Lean: the pair lies in the class `x`. The proof uses Mathlib's `ℚ`, which stores each
rational number in lowest terms. -/
@[book "prop:nq-lowest-terms"]
theorem nq_lowest_terms (x : NqRatPairs) :
    ∃! p : ℤ × {b : ℤ // b ≠ 0}, 0 < (p.2 : ℤ) ∧ Int.gcd p.1 p.2 = 1 ∧ p ∈ (x : Set _) := by
  have hmem : ∀ p : ℤ × {b : ℤ // b ≠ 0}, p ∈ (x : Set _) ↔ nqRatPairVal p = nqRatVal x := by
    intro p
    obtain ⟨S, a, rfl⟩ := x
    change nqRatRel p a ↔ _ = nqRatVal (relQuotientMap nqRatRel a)
    rw [nqRatVal_mk, nqRatRel_iff]
  set q := nqRatVal x
  have hden : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨(q.num, ⟨q.den, by exact_mod_cast q.den_nz⟩), ⟨hden, ?_, ?_⟩, ?_⟩
  · exact q.reduced
  · rw [hmem]
    change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
    rw [Int.cast_natCast, Rat.num_div_den]
  · rintro ⟨a, b, hb⟩ ⟨hb0, hg, hp⟩
    change 0 < b at hb0
    change Int.gcd a b = 1 at hg
    rw [hmem] at hp
    change (a : ℚ) / (b : ℚ) = q at hp
    have hq : (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q := by
      rw [Int.cast_natCast, Rat.num_div_den]
    obtain ⟨h1, h2⟩ := Rat.div_int_inj hb0 (by exact_mod_cast q.den_pos) hg q.reduced
      (hp.trans hq.symm)
    subst h1 h2
    rfl

/-! ### Decimal expansions -/

/-- The remainders of the long division of `p` by `q`: `r 0 = p` and `r (i + 1) = 10 r i mod q`. -/
def nqRem (p q : ℕ) : ℕ → ℕ
  | 0 => p
  | i + 1 => 10 * nqRem p q i % q

/-- The digit at the place `i + 1` after the point, in the long division of `p` by `q`: the
quotient `10 r i div q` of the remainder `r i`. -/
def nqDigit (p q i : ℕ) : ℕ :=
  10 * nqRem p q i / q

theorem nqRem_lt {p q : ℕ} (hpq : p < q) (i : ℕ) : nqRem p q i < q := by
  cases i with
  | zero => exact hpq
  | succ i => exact Nat.mod_lt _ (by omega)

theorem nqRem_periodic {p q i l : ℕ} (h : nqRem p q (i + l) = nqRem p q i) :
    ∀ n, i ≤ n → nqRem p q (n + l) = nqRem p q n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [show n + 1 + l = (n + l) + 1 by omega]
    simp only [nqRem, ih]

theorem nqRem_zero_stays {p q k : ℕ} (h : nqRem p q k = 0) :
    ∀ n, k ≤ n → nqRem p q n = 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => simp only [nqRem, ih, Nat.mul_zero, Nat.zero_mod]

theorem nqRem_add_mul {p q i l : ℕ} (h : nqRem p q (i + l) = nqRem p q i) (m : ℕ) :
    nqRem p q (i + m * l) = nqRem p q i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + (m + 1) * l = (i + m * l) + l by ring,
      nqRem_periodic h _ (Nat.le_add_right i _), ih]

/-- Decimals of fractions repeat. Let `p, q` be integers with `0 ≤ p < q`. The decimal expansion
of `p/q` by long division repeats: after at most `q` digits, a block of at most `q - 1` digits
repeats for ever. The block is `0` if the expansion stops.

In Lean: `p` and `q` are natural numbers. The block has `l` digits and starts at the place `i + 1`,
with `i + l ≤ q`. If some remainder is `0`, the block is the single digit `0`; otherwise
`l ≤ q - 1`. -/
@[book "prop:nq-decimal-repeats"]
theorem nq_decimal_repeats {p q : ℕ} (hpq : p < q) :
    ∃ i l, 0 < l ∧ i + l ≤ q ∧ (∀ n, i ≤ n → nqDigit p q (n + l) = nqDigit p q n) ∧
      ((∃ k, nqRem p q k = 0) → l = 1 ∧ ∀ n, i ≤ n → nqDigit p q n = 0) ∧
      ((∀ k, nqRem p q k ≠ 0) → l ≤ q - 1) := by
  by_cases hstop : ∃ k, nqRem p q k = 0
  · -- two of the remainders `r 0, …, r q` are equal
    obtain ⟨x, hx, y, hy, hxy, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (q + 1)) (t := Finset.range q)
      (by rw [Finset.card_range, Finset.card_range]; omega) (f := nqRem p q)
      (fun n _ => by simpa using nqRem_lt hpq n)
    rw [Finset.mem_range] at hx hy
    obtain ⟨i, j, hij, hjq, hr⟩ : ∃ i j, i < j ∧ j ≤ q ∧ nqRem p q (i + (j - i)) = nqRem p q i := by
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, by omega, by rw [show x + (y - x) = y by omega, he]⟩
      · exact ⟨y, x, h, by omega, by rw [show y + (x - y) = x by omega, he]⟩
    obtain ⟨k, hk⟩ := hstop
    have hi : nqRem p q i = 0 := by
      rw [← nqRem_add_mul hr k]
      exact nqRem_zero_stays hk _
        (le_trans (Nat.le_mul_of_pos_right k (by omega)) (Nat.le_add_left _ _))
    have hz := nqRem_zero_stays hi
    refine ⟨i, 1, Nat.one_pos, by omega, fun n hn => ?_, fun _ => ⟨rfl, fun n hn => ?_⟩,
      fun h => absurd hi (h i)⟩
    · simp only [nqDigit, hz n hn, hz (n + 1) (by omega)]
    · simp only [nqDigit, hz n hn, Nat.mul_zero, Nat.zero_div]
  · -- no remainder is `0`, so two of the remainders `r 0, …, r (q - 1)` are equal
    push Not at hstop
    obtain ⟨x, hx, y, hy, hxy, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range q) (t := Finset.range (q - 1))
      (by rw [Finset.card_range, Finset.card_range]; omega)
      (f := fun n => nqRem p q n - 1)
      (fun n _ => by
        have h1 := nqRem_lt hpq n
        have h2 := hstop n
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
    rw [Finset.mem_range] at hx hy
    have he' : nqRem p q x = nqRem p q y := by
      have h1 := hstop x
      have h2 := hstop y
      have he2 : nqRem p q x - 1 = nqRem p q y - 1 := he
      omega
    obtain ⟨i, j, hij, hjq, hr⟩ :
        ∃ i j, i < j ∧ j ≤ q - 1 ∧ nqRem p q (i + (j - i)) = nqRem p q i := by
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, by omega, by rw [show x + (y - x) = y by omega, he']⟩
      · exact ⟨y, x, h, by omega, by rw [show y + (x - y) = x by omega, he']⟩
    refine ⟨i, j - i, by omega, by omega, fun n hn => ?_, fun ⟨k, hk⟩ => absurd hk (hstop k),
      fun _ => by omega⟩
    simp only [nqDigit, nqRem_periodic hr n hn]

/-! ### The gaps in ℚ -/

/-- The set `A = {q ∈ ℚ : q² < 2}`. -/
def nqSqLtTwo : Set ℚ :=
  {q | q ^ 2 < 2}

/-- No rational number has the square `2`, by the theorem of Chapter 3. -/
theorem nq_rat_sq_ne_two (b : ℚ) : b ^ 2 ≠ 2 := by
  intro h
  refine no_rational_square_two.1 ⟨(b : ℝ), ⟨b.num, b.den, by exact_mod_cast b.den_nz, ?_⟩, ?_⟩
  · rw [Rat.cast_def, Int.cast_natCast]
  · exact_mod_cast h

/-- The rationals with square less than 2.

1. The set `A` is not empty, and it is bounded above in `ℚ`.
2. The set `A` has no greatest element.
3. The set of the upper bounds of `A` in `ℚ` has no least element.

So `A` has no least upper bound in `ℚ`. -/
@[book "prop:rationals-gap"]
theorem nq_rationals_gap :
    (nqSqLtTwo.Nonempty ∧ BddAbove nqSqLtTwo) ∧ (∀ q ∈ nqSqLtTwo, ∃ p ∈ nqSqLtTwo, q < p) ∧
      (¬∃ b, IsLeast (upperBounds nqSqLtTwo) b) ∧ ¬∃ b, IsLUB nqSqLtTwo b := by
  have h1A : (1 : ℚ) ∈ nqSqLtTwo := show (1 : ℚ) ^ 2 < 2 by norm_num
  -- part 2: no greatest element
  have hmax : ∀ q ∈ nqSqLtTwo, ∃ p ∈ nqSqLtTwo, q < p := by
    intro q hq
    change q ^ 2 < 2 at hq
    rcases le_or_gt q 0 with hq0 | hq0
    · exact ⟨1, h1A, by linarith⟩
    refine ⟨4 * q / (q ^ 2 + 2), ?_, ?_⟩
    · change (4 * q / (q ^ 2 + 2)) ^ 2 < 2
      rw [div_pow, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr hq)]
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos hq0 (sub_pos.mpr hq)]
  -- part 3: no least upper bound
  have hlub : ¬∃ b, IsLeast (upperBounds nqSqLtTwo) b := by
    rintro ⟨b, hub, hleast⟩
    have hb1 : 1 ≤ b := hub h1A
    have hb : 0 < b := by linarith
    rcases lt_or_gt_of_ne (nq_rat_sq_ne_two b) with h | h
    · obtain ⟨p, hp, hbp⟩ := hmax b h
      exact absurd (hub hp) (not_le.mpr hbp)
    · have hc0 : 0 < (b ^ 2 + 2) / (2 * b) := by positivity
      have hc2 : 2 < ((b ^ 2 + 2) / (2 * b)) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (by positivity)]
        nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h)]
      have hc : (b ^ 2 + 2) / (2 * b) ∈ upperBounds nqSqLtTwo := by
        intro q hq
        change q ^ 2 < 2 at hq
        by_contra hqc
        push Not at hqc
        nlinarith [mul_lt_mul'' hqc hqc hc0.le hc0.le]
      have hbc := hleast hc
      rw [le_div_iff₀ (by positivity)] at hbc
      nlinarith
  refine ⟨⟨⟨0, show (0 : ℚ) ^ 2 < 2 by norm_num⟩, ⟨2, fun q hq => ?_⟩⟩, hmax, hlub, hlub⟩
  change q ^ 2 < 2 at hq
  by_contra h
  push Not at h
  nlinarith

/-! ### Number systems in Lean -/

/-- A copy of the natural numbers: its elements are `zero` and `succ n` for each element `n`. -/
inductive MyNat where
  | zero : MyNat
  | succ (n : MyNat) : MyNat
  deriving Repr

namespace MyNat

/-- Addition on `MyNat`, by the two rules `m + 0 = m` and `m + s(n) = s(m + n)`. -/
def add : MyNat → MyNat → MyNat
  | m, zero => m
  | m, succ n => succ (add m n)

/-- The usual natural number of an element of `MyNat`. -/
def toNat : MyNat → ℕ
  | zero => 0
  | succ n => toNat n + 1

theorem add_zero (m : MyNat) : add m zero = m := rfl

theorem add_succ (m n : MyNat) : add m (succ n) = succ (add m n) := rfl

theorem zero_add (n : MyNat) : add zero n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [add_succ, ih]

theorem succ_add (m n : MyNat) : add (succ m) n = succ (add m n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [add_succ, ih, add_succ]

theorem add_comm (m n : MyNat) : add m n = add n m := by
  induction n with
  | zero => rw [add_zero, zero_add]
  | succ k ih => rw [add_succ, succ_add, ih]

/-- Multiplication on `MyNat`, by the two rules `m · 0 = 0` and `m · s(n) = m · n + m`. -/
def mul : MyNat → MyNat → MyNat
  | _, zero => zero
  | m, succ n => add (mul m n) m

theorem zero_mul (n : MyNat) : mul zero n = zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change add (mul zero k) zero = zero
    rw [ih]
    rfl

end MyNat

/-- The type `MyNat` with the start `zero` and the step `succ` is a Peano system. -/
theorem myNat_isPeanoSystem : IsPeanoSystem MyNat MyNat.zero MyNat.succ := by
  refine ⟨fun _ _ h => MyNat.succ.inj h, fun _ h => MyNat.noConfusion h, fun S h0 hs => ?_⟩
  ext n
  simp only [Set.mem_univ, iff_true]
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

/-- On `MyNat` the sum of the Peano system is `MyNat.add`. -/
theorem nqAdd_myNat (m n : MyNat) : nqAdd myNat_isPeanoSystem m n = MyNat.add m n := by
  induction n with
  | zero => exact nqAdd_zero myNat_isPeanoSystem m
  | succ k ih => rw [nqAdd_succ, ih, MyNat.add_succ]

end Math3.F1
