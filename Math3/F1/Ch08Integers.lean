/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Math3.F1.Ch03Proofs

/-!
# F1 Chapter 8: The integers

This module states and proves the results of Chapter 8 of the volume F1.

* `IntArithRules R` lists the five rules of arithmetic of the book. Each commutative ring with
  `0 ≠ 1` obeys them, `ℤ` among them, and the first consequences (`a 0 = 0`, the unique negative,
  minus times minus) follow from the five rules alone.
* `IntPositive a` says that `a` is one of the natural numbers `1, 2, 3, ...`, and `intLt`,
  `intLe` are the order of the book. They agree with `0 < a`, `<` and `≤` of Mathlib, and obey
  the rules 6 to 8.
* `IntDivides a b` is divisibility, which is Mathlib's `a ∣ b`. The rules of divisibility, the
  division algorithm (with `a / b` and `a % b` as quotient and remainder) and the test
  `b ∣ a ↔ a % b = 0` follow.
* `intGcd a b` is the largest common divisor (and `0` for `0` and `0`), and `intLcm a b` the
  least positive common multiple (and `0` when `a` or `b` is `0`). They equal Mathlib's
  `Int.gcd` and `Int.lcm`, and the rest of the module works with these.
* `euclidAlg a b` runs Euclid's algorithm and counts the divisions, and `extEuclid a b` runs the
  extended algorithm. Both are correct. Bézout's identity, the solvable linear equations, the
  coprime lemmas and `gcd(a, b) lcm(a, b) = ab` follow.
* `IsBaseRep b n d` says that the list `d = [d₀, d₁, ..., d_k]` holds the digits of `n` in base
  `b`. For `b ≥ 2` and `n ≥ 1` the only such list is Mathlib's `Nat.digits b n`, and `toBase b n`
  computes it by repeated division.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

/-! ### The rules of arithmetic -/

/-- The integers are the numbers `..., -2, -1, 0, 1, 2, ...`. For all `a, b, c` the sum and the
product are integers, and these rules hold:

1. `a + b = b + a` and `ab = ba`;
2. `(a + b) + c = a + (b + c)` and `(ab)c = a(bc)`;
3. `a(b + c) = ab + ac`;
4. `a + 0 = a` and `a 1 = a`, and `0 ≠ 1`;
5. there is `-a` with `a + (-a) = 0`.

In Lean: `IntArithRules R` lists the five rules for a type `R` with `+`, `·`, `0`, `1` and `-`;
the integers are Mathlib's `ℤ`, which obeys them (`intArithRules_int`). -/
@[book "def:integers"]
def IntArithRules (R : Type*) [Add R] [Mul R] [Zero R] [One R] [Neg R] : Prop :=
  (∀ a b : R, a + b = b + a ∧ a * b = b * a) ∧
  (∀ a b c : R, a + b + c = a + (b + c) ∧ a * b * c = a * (b * c)) ∧
  (∀ a b c : R, a * (b + c) = a * b + a * c) ∧
  ((∀ a : R, a + 0 = a ∧ a * 1 = a) ∧ (0 : R) ≠ 1) ∧
  ∀ a : R, a + -a = 0

/-- Each commutative ring with `0 ≠ 1` obeys the five rules. -/
theorem intArithRules_of_commRing (R : Type*) [CommRing R] [Nontrivial R] :
    IntArithRules R :=
  ⟨fun a b => ⟨add_comm a b, mul_comm a b⟩, fun a b c => ⟨add_assoc a b c, mul_assoc a b c⟩,
    fun a b c => mul_add a b c, ⟨fun a => ⟨add_zero a, mul_one a⟩, zero_ne_one⟩,
    fun a => add_neg_cancel a⟩

/-- The integers of Mathlib obey the five rules. -/
theorem intArithRules_int : IntArithRules ℤ :=
  intArithRules_of_commRing ℤ

/-- The first consequences follow from the five rules alone, for each `R` that obeys them. -/
theorem IntArithRules.consequences {R : Type*} [Add R] [Mul R] [Zero R] [One R] [Neg R]
    (h : IntArithRules R) (a b : R) :
    a * 0 = 0 ∧ (∀ x, a + x = 0 → x = -a) ∧ ((-1) * a = -a ∧ -(-a) = a) ∧
      (-a) * (-b) = a * b := by
  obtain ⟨hc, has, hd, ⟨hid, -⟩, hn⟩ := h
  -- `0 + x = x` and `x + y = 0 → y = -x`, for each `x`
  have zero_add' : ∀ x : R, 0 + x = x := fun x => ((hc 0 x).1.trans (hid x).1)
  have neg_unique : ∀ x y : R, x + y = 0 → y = -x := by
    intro x y hxy
    calc y = y + 0 := ((hid y).1).symm
      _ = y + (x + -x) := by rw [hn x]
      _ = y + x + -x := ((has y x (-x)).1).symm
      _ = x + y + -x := by rw [(hc y x).1]
      _ = -x := by rw [hxy, zero_add']
  -- `x 0 = 0`, for each `x`
  have mul_zero' : ∀ x : R, x * 0 = 0 := by
    intro x
    calc x * 0 = x * 0 + 0 := ((hid _).1).symm
      _ = x * 0 + (x * 0 + -(x * 0)) := by rw [hn]
      _ = x * 0 + x * 0 + -(x * 0) := ((has _ _ _).1).symm
      _ = x * (0 + 0) + -(x * 0) := by rw [hd]
      _ = x * 0 + -(x * 0) := by rw [(hid 0).1]
      _ = 0 := hn _
  -- `-(-x) = x`, for each `x`
  have neg_neg' : ∀ x : R, -(-x) = x := fun x =>
    (neg_unique (-x) x (by rw [(hc (-x) x).1, hn x])).symm
  -- `(-x) y = -(x y)`, for all `x` and `y`
  have neg_mul' : ∀ x y : R, (-x) * y = -(x * y) := by
    intro x y
    refine neg_unique (x * y) ((-x) * y) ?_
    rw [(hc x y).2, (hc (-x) y).2, ← hd, hn, mul_zero']
  refine ⟨mul_zero' a, neg_unique a, ⟨?_, neg_neg' a⟩, ?_⟩
  · rw [neg_mul', (hc 1 a).2, (hid a).2]
  · rw [neg_mul', (hc a (-b)).2, neg_mul', (hc b a).2, neg_neg']

/-- For all integers `a` and `b`:

1. `a · 0 = 0`;
2. the negative is unique: if `a + x = 0`, then `x = -a`;
3. `(-1) a = -a` and `-(-a) = a`;
4. `(-a)(-b) = ab`.

In Lean: the proof uses only the five rules, through `IntArithRules.consequences`. -/
@[book "prop:int-arith-rules"]
theorem int_arith_rules (a b : ℤ) :
    a * 0 = 0 ∧ (∀ x, a + x = 0 → x = -a) ∧ ((-1) * a = -a ∧ -(-a) = a) ∧
      (-a) * (-b) = a * b :=
  intArithRules_int.consequences a b

/-! ### The rules of order -/

/-- The positive integers are the natural numbers `1, 2, 3, ...`. -/
@[book "def:int-order"]
def IntPositive (a : ℤ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ a = n

/-- We write `a < b` when `b - a` is positive. -/
@[book "def:int-order"]
def intLt (a b : ℤ) : Prop :=
  IntPositive (b - a)

/-- We write `a ≤ b` when `a < b` or `a = b`. -/
@[book "def:int-order"]
def intLe (a b : ℤ) : Prop :=
  intLt a b ∨ a = b

/-- The positive integers of the book are the integers `a` with `0 < a`. -/
theorem intPositive_iff (a : ℤ) : IntPositive a ↔ 0 < a := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · intro h
    exact ⟨a.toNat, by omega, by omega⟩

/-- The order of the book is Mathlib's `<` on `ℤ`. -/
theorem intLt_iff (a b : ℤ) : intLt a b ↔ a < b := by
  rw [intLt, intPositive_iff]
  omega

/-- The order of the book is Mathlib's `≤` on `ℤ`. -/
theorem intLe_iff (a b : ℤ) : intLe a b ↔ a ≤ b := by
  rw [intLe, intLt_iff]
  omega

/-- The rules 6 to 8: the sum and the product of two positive integers are positive; for each
integer `a` exactly one of `a` positive, `a = 0`, `-a` positive holds; and each nonempty set of
natural numbers has a least element. -/
theorem int_order_rules :
    (∀ a b : ℤ, IntPositive a → IntPositive b → IntPositive (a + b) ∧ IntPositive (a * b)) ∧
    (∀ a : ℤ, (IntPositive a ∨ a = 0 ∨ IntPositive (-a)) ∧ ¬(IntPositive a ∧ a = 0) ∧
      ¬(IntPositive a ∧ IntPositive (-a)) ∧ ¬(a = 0 ∧ IntPositive (-a))) ∧
    ∀ S : Set ℕ, S.Nonempty → ∃ m ∈ S, ∀ n ∈ S, m ≤ n := by
  simp only [intPositive_iff]
  refine ⟨fun a b ha hb => ⟨by omega, mul_pos ha hb⟩, fun a => by omega, fun S hS => ?_⟩
  exact ⟨sInf S, Nat.sInf_mem hS, fun n hn => Nat.sInf_le hn⟩

/-- For all integers `a`, `b` and `c`:

1. if `a < b` and `b < c`, then `a < c`;
2. if `a < b`, then `a + c < b + c`;
3. if `a < b` and `c > 0`, then `ac < bc`;
4. if `a < b` and `c < 0`, then `ac > bc`;
5. if `a ≠ 0`, then `a² > 0`; in particular `1 = 1² > 0`. -/
@[book "prop:int-order-rules"]
theorem int_order_rules_ineq (a b c : ℤ) :
    (a < b → b < c → a < c) ∧ (a < b → a + c < b + c) ∧ (a < b → 0 < c → a * c < b * c) ∧
      (a < b → c < 0 → a * c > b * c) ∧ (a ≠ 0 → a ^ 2 > 0) ∧ (0 : ℤ) < 1 := by
  refine ⟨lt_trans, fun h => by omega, fun h hc => mul_lt_mul_of_pos_right h hc,
    fun h hc => mul_lt_mul_of_neg_right h hc, fun ha => ?_, one_pos⟩
  exact lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))

/-- Let `a` and `b` be integers.

1. If `ab = 0`, then `a = 0` or `b = 0`.
2. If `ab = ac` and `a ≠ 0`, then `b = c`. -/
@[book "prop:int-no-zero-divisors"]
theorem int_no_zero_divisors (a b c : ℤ) :
    (a * b = 0 → a = 0 ∨ b = 0) ∧ (a * b = a * c → a ≠ 0 → b = c) :=
  ⟨fun h => mul_eq_zero.1 h, fun h ha => mul_left_cancel₀ ha h⟩

/-! ### Divisibility -/

/-- Let `a` and `b` be integers. We say that `a` divides `b`, and write `a ∣ b`, if there is an
integer `k` with `b = ak`. Then `a` is a divisor of `b`, and `b` is a multiple of `a`. -/
@[book "def:divides"]
def IntDivides (a b : ℤ) : Prop :=
  ∃ k : ℤ, b = a * k

/-- Divisibility of the book is Mathlib's `a ∣ b`, with the same definition. From here on the
module writes `a ∣ b`. -/
theorem intDivides_iff (a b : ℤ) : IntDivides a b ↔ a ∣ b :=
  Iff.rfl

/-- The even integers of Chapter 3 are the multiples of `2`. -/
theorem int_isEven_iff_two_dvd (n : ℤ) : IsEven n ↔ 2 ∣ n :=
  Iff.rfl

/-- For all integers `a`, `b`, `c`, `x` and `y`:

1. `a ∣ a`;
2. if `a ∣ b` and `b ∣ c`, then `a ∣ c`;
3. if `a ∣ b` and `a ∣ c`, then `a ∣ bx + cy`;
4. if `a ∣ b` and `b ≠ 0`, then `|a| ≤ |b|`;
5. if `a ∣ b` and `b ∣ a`, then `a = b` or `a = -b`. -/
@[book "prop:divides-rules"]
theorem int_divides_rules (a b c x y : ℤ) :
    a ∣ a ∧ (a ∣ b → b ∣ c → a ∣ c) ∧ (a ∣ b → a ∣ c → a ∣ b * x + c * y) ∧
      (a ∣ b → b ≠ 0 → |a| ≤ |b|) ∧ (a ∣ b → b ∣ a → a = b ∨ a = -b) := by
  refine ⟨dvd_refl a, dvd_trans, fun hb hc => ?_, fun h hb => ?_, fun h1 h2 => ?_⟩
  · exact dvd_add (dvd_mul_of_dvd_left hb x) (dvd_mul_of_dvd_left hc y)
  · obtain ⟨k, rfl⟩ := h
    have hk : k ≠ 0 := right_ne_zero_of_mul hb
    have hk1 : 1 ≤ |k| := Int.one_le_abs hk
    rw [abs_mul]
    nlinarith [abs_nonneg a]
  · exact Int.natAbs_eq_natAbs_iff.1 (Int.natAbs_eq_of_dvd_dvd h1 h2)

/-! ### The division algorithm -/

/-- Let `a` and `b` be integers with `b > 0`. There are unique integers `q` and `r` with
`a = qb + r` and `0 ≤ r < b`.

In Lean: the pair `(q, r)` is unique, and it is `(a / b, a % b)`, Mathlib's quotient and
remainder (`int_division_algorithm_eq`). -/
@[book "thm:division-algorithm"]
theorem int_division_algorithm (a b : ℤ) (hb : 0 < b) :
    ∃! p : ℤ × ℤ, a = p.1 * b + p.2 ∧ 0 ≤ p.2 ∧ p.2 < b := by
  refine ⟨(a / b, a % b), ⟨?_, Int.emod_nonneg a hb.ne', Int.emod_lt_of_pos a hb⟩, ?_⟩
  · linear_combination -(Int.mul_ediv_add_emod a b)
  · rintro ⟨q, r⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨hq, hr⟩ :=
      (Int.ediv_emod_unique (a := a) (q := q) hb).2 ⟨by linear_combination -h1, h2, h3⟩
    rw [hq, hr]

/-- The quotient and the remainder of the division algorithm are `a / b` and `a % b`. -/
theorem int_division_algorithm_eq {a b q r : ℤ} (hb : 0 < b) (h : a = q * b + r) (hr : 0 ≤ r)
    (hrb : r < b) : q = a / b ∧ r = a % b := by
  obtain ⟨hq, hr'⟩ :=
    (Int.ediv_emod_unique (a := a) (q := q) hb).2 ⟨by linear_combination -h, hr, hrb⟩
  exact ⟨hq.symm, hr'.symm⟩

/-- Let `b > 0`. Then `b ∣ a` if and only if `a mod b = 0`.

In Lean: `a mod b` is `a % b`. -/
@[book "cor:div-remainder-zero"]
theorem int_dvd_iff_emod_eq_zero (a b : ℤ) (_hb : 0 < b) : b ∣ a ↔ a % b = 0 :=
  Int.dvd_iff_emod_eq_zero

/-! ### The greatest common divisor -/

/-- An integer `d` with `d ∣ a` and `d ∣ b` is a common divisor of `a` and `b`. -/
@[book "def:gcd"]
def IntCommonDivisor (d a b : ℤ) : Prop :=
  d ∣ a ∧ d ∣ b

/-- If `a` and `b` are not both `0`, the greatest common divisor `gcd(a, b)` is the largest of
their common divisors. We also set `gcd(0, 0) = 0`. -/
@[book "def:gcd"]
noncomputable def intGcd (a b : ℤ) : ℤ :=
  if a = 0 ∧ b = 0 then 0 else sSup {d | IntCommonDivisor d a b}

/-- When `a` and `b` are not both `0`, Mathlib's `Int.gcd a b` is the largest common divisor. -/
theorem int_isGreatest_gcd {a b : ℤ} (h : ¬(a = 0 ∧ b = 0)) :
    IsGreatest {d | IntCommonDivisor d a b} (Int.gcd a b : ℤ) := by
  have hpos : 0 < Int.gcd a b := Int.gcd_pos_iff.2 (by tauto)
  refine ⟨⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩, fun d ⟨hda, hdb⟩ => ?_⟩
  exact Int.le_of_dvd (by exact_mod_cast hpos) (Int.dvd_coe_gcd hda hdb)

/-- The greatest common divisor of the book is Mathlib's `Int.gcd`. From here on the module
writes `Int.gcd a b`. -/
theorem intGcd_eq_gcd (a b : ℤ) : intGcd a b = Int.gcd a b := by
  rw [intGcd]
  split_ifs with h
  · rw [h.1, h.2, Int.gcd_zero_left, Int.natAbs_zero, Nat.cast_zero]
  · exact (int_isGreatest_gcd h).csSup_eq

/-- Two pairs with the same common divisors have the same `Int.gcd`. -/
theorem int_gcd_eq_of_commonDivisor {a b c e : ℤ}
    (h : ∀ d, IntCommonDivisor d a b ↔ IntCommonDivisor d c e) : Int.gcd a b = Int.gcd c e := by
  have h1 := (h (Int.gcd a b)).1 ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩
  have h2 := (h (Int.gcd c e)).2 ⟨Int.gcd_dvd_left c e, Int.gcd_dvd_right c e⟩
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h1.1 h1.2))
    (Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h2.1 h2.2))

/-- Let `a`, `b`, `q` and `r` be integers with `a = qb + r`. Then `a` and `b` have the same
common divisors as `b` and `r`. In particular `gcd(a, b) = gcd(b, r)`. -/
@[book "lem:gcd-step"]
theorem int_gcd_step {a b q r : ℤ} (h : a = q * b + r) :
    (∀ d, IntCommonDivisor d a b ↔ IntCommonDivisor d b r) ∧ Int.gcd a b = Int.gcd b r := by
  have hd : ∀ d, IntCommonDivisor d a b ↔ IntCommonDivisor d b r := by
    intro d
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨hb, ?_⟩
      have hr : r = a - q * b := by linear_combination -h
      rw [hr]
      exact dvd_sub ha (dvd_mul_of_dvd_right hb q)
    · rintro ⟨hb, hr⟩
      refine ⟨?_, hb⟩
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_right hb q) hr
  exact ⟨hd, int_gcd_eq_of_commonDivisor hd⟩

/-- Euclid's algorithm: given `a, b ∈ ℕ`, while `b ≠ 0` set `(a, b) = (b, a mod b)`, and return
`a`.

In Lean: `euclidAlg a b` returns the pair of the answer and the number of divisions. -/
@[book "alg:euclid"]
def euclidAlg (a b : ℕ) : ℕ × ℕ :=
  if h : b = 0 then (a, 0) else ((euclidAlg b (a % b)).1, (euclidAlg b (a % b)).2 + 1)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

/-- Let `a, b ∈ ℕ`. Euclid's algorithm stops after at most `b` divisions, and it returns
`gcd(a, b)`.

In Lean: that the algorithm stops is the `termination_by` clause of `euclidAlg`; the theorem
bounds the number of divisions and gives the answer. -/
@[book "thm:euclid-algorithm"]
theorem euclid_algorithm (a b : ℕ) : (euclidAlg a b).2 ≤ b ∧ (euclidAlg a b).1 = Nat.gcd a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [euclidAlg]
    split_ifs with h
    · subst h
      simp
    · have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero h)
      obtain ⟨h1, h2⟩ := ih (a % b) hlt b
      refine ⟨by omega, ?_⟩
      rw [h2, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- One round of Euclid's algorithm: the pair `(a, b)` becomes `(b, a mod b)`. -/
def euclidStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, p.1 % p.2)

/-- Let `a ≥ b ≥ 1`. Then `a mod b < a / 2`. So, in Euclid's algorithm, the first number of the
pair after two more rounds is less than half of what it is now.

In Lean: `a mod b < a / 2` is written `2 (a % b) < a`, and the rounds are `euclidStep`. -/
@[book "prop:div-euclid-halving"]
theorem euclid_halving (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) :
    2 * (a % b) < a ∧ 2 * (euclidStep (euclidStep (a, b))).1 < a := by
  have key : 2 * (a % b) < a := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a (by omega : 0 < b)
    rcases Nat.lt_or_ge a (2 * b) with h | h
    · have hq : a / b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      have hq1 : 0 < a / b := Nat.div_pos hab (by omega)
      have hq2 : a / b = 1 := by omega
      rw [hq2] at h1
      omega
    · generalize a % b = r at *
      omega
  exact ⟨key, key⟩

/-! ### Bézout's identity -/

/-- Let `a` and `b` be integers, not both `0`. There are integers `x` and `y` with
`ax + by = gcd(a, b)`. Moreover, `gcd(a, b)` is the least positive integer of the form `ax + by`
with `x, y ∈ ℤ`. -/
@[book "thm:bezout"]
theorem int_bezout (a b : ℤ) (h : ¬(a = 0 ∧ b = 0)) :
    (∃ x y : ℤ, a * x + b * y = Int.gcd a b) ∧
      IsLeast {n : ℤ | 0 < n ∧ ∃ x y : ℤ, n = a * x + b * y} (Int.gcd a b : ℤ) := by
  have hpos : 0 < Int.gcd a b := Int.gcd_pos_iff.2 (by tauto)
  have hb : a * Int.gcdA a b + b * Int.gcdB a b = Int.gcd a b := (Int.gcd_eq_gcd_ab a b).symm
  refine ⟨⟨_, _, hb⟩, ⟨by exact_mod_cast hpos, _, _, hb.symm⟩, ?_⟩
  rintro n ⟨hn, x, y, rfl⟩
  refine Int.le_of_dvd hn (dvd_add ?_ ?_)
  · exact dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x
  · exact dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y

/-- Each common divisor of `a` and `b` divides `gcd(a, b)`. -/
@[book "cor:div-divides-gcd"]
theorem int_dvd_gcd_of_commonDivisor {a b d : ℤ} (h : IntCommonDivisor d a b) :
    d ∣ (Int.gcd a b : ℤ) :=
  Int.dvd_coe_gcd h.1 h.2

/-- One round of the extended algorithm. The state `(r₀, x₀, y₀)`, `(r₁, x₁, y₁)` becomes
`(r₁, x₁, y₁)`, `(r₀ - q r₁, x₀ - q x₁, y₀ - q y₁)` with `q` the quotient of `r₀` by `r₁`, until
`r₁ = 0`; then the algorithm returns `(r₀, x₀, y₀)`. -/
@[book "alg:extended-euclid"]
def extEuclidLoop (r₀ : ℕ) (x₀ y₀ : ℤ) (r₁ : ℕ) (x₁ y₁ : ℤ) : ℕ × ℤ × ℤ :=
  if r₁ = 0 then (r₀, x₀, y₀) else
    extEuclidLoop r₁ x₁ y₁ (r₀ % r₁) (x₀ - (r₀ / r₁ : ℕ) * x₁) (y₀ - (r₀ / r₁ : ℕ) * y₁)
termination_by r₁
decreasing_by exact Nat.mod_lt r₀ (by omega)

/-- The extended Euclidean algorithm: given `a, b ∈ ℕ`, start with `(r₀, x₀, y₀) = (a, 1, 0)` and
`(r₁, x₁, y₁) = (b, 0, 1)`, and run the loop. -/
@[book "alg:extended-euclid"]
def extEuclid (a b : ℕ) : ℕ × ℤ × ℤ :=
  extEuclidLoop a 1 0 b 0 1

/-- The loop invariant `r₀ = a x₀ + b y₀` and `r₁ = a x₁ + b y₁` holds to the end, and the loop
returns `gcd(r₀, r₁)`. -/
theorem extEuclidLoop_spec (a b : ℕ) (r₁ : ℕ) :
    ∀ (r₀ : ℕ) (x₀ y₀ x₁ y₁ : ℤ), (r₀ : ℤ) = a * x₀ + b * y₀ → (r₁ : ℤ) = a * x₁ + b * y₁ →
      (extEuclidLoop r₀ x₀ y₀ r₁ x₁ y₁).1 = Nat.gcd r₀ r₁ ∧
      ((extEuclidLoop r₀ x₀ y₀ r₁ x₁ y₁).1 : ℤ) =
        a * (extEuclidLoop r₀ x₀ y₀ r₁ x₁ y₁).2.1 + b * (extEuclidLoop r₀ x₀ y₀ r₁ x₁ y₁).2.2 := by
  induction r₁ using Nat.strong_induction_on with
  | _ r₁ ih =>
    intro r₀ x₀ y₀ x₁ y₁ h₀ h₁
    rw [extEuclidLoop]
    split_ifs with h
    · subst h
      exact ⟨(Nat.gcd_zero_right r₀).symm, h₀⟩
    · have hlt := Nat.mod_lt r₀ (Nat.pos_of_ne_zero h)
      have hmod : ((r₀ % r₁ : ℕ) : ℤ) = r₀ - ((r₀ / r₁ : ℕ) : ℤ) * r₁ := by
        have := Nat.mod_add_div r₀ r₁
        have hc : ((r₀ % r₁ : ℕ) : ℤ) + (r₁ : ℤ) * ((r₀ / r₁ : ℕ) : ℤ) = r₀ := by
          exact_mod_cast this
        linear_combination hc
      obtain ⟨hg, hl⟩ := ih (r₀ % r₁) hlt r₁ x₁ y₁ (x₀ - ((r₀ / r₁ : ℕ) : ℤ) * x₁)
        (y₀ - ((r₀ / r₁ : ℕ) : ℤ) * y₁) h₁
        (by rw [hmod]; linear_combination h₀ - ((r₀ / r₁ : ℕ) : ℤ) * h₁)
      refine ⟨?_, hl⟩
      rw [hg, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The extended algorithm returns `gcd(a, b)` and Bézout coefficients `x`, `y` with
`gcd(a, b) = ax + by`. -/
@[book "alg:extended-euclid"]
theorem extEuclid_spec (a b : ℕ) :
    (extEuclid a b).1 = Nat.gcd a b ∧
      ((extEuclid a b).1 : ℤ) = a * (extEuclid a b).2.1 + b * (extEuclid a b).2.2 :=
  extEuclidLoop_spec a b b a 1 0 0 1 (by ring) (by ring)

/-- Let `a` and `b` be integers, not both `0`, and let `c` be an integer. The equation
`ax + by = c` has a solution in integers `x` and `y` if and only if `gcd(a, b) ∣ c`. -/
@[book "prop:div-linear-solvable"]
theorem int_linear_solvable (a b c : ℤ) (h : ¬(a = 0 ∧ b = 0)) :
    (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
  · rintro ⟨k, rfl⟩
    obtain ⟨⟨x₀, y₀, hxy⟩, -⟩ := int_bezout a b h
    exact ⟨k * x₀, k * y₀, by rw [← hxy]; ring⟩

/-! ### Coprime integers -/

/-- Two integers `a` and `b` are coprime, or relatively prime, if `gcd(a, b) = 1`. -/
@[book "def:coprime"]
def IntCoprime (a b : ℤ) : Prop :=
  Int.gcd a b = 1

/-- Coprime integers in the sense of the book are Mathlib's `IsCoprime`, which asks for `x` and
`y` with `ax + by = 1`. -/
theorem intCoprime_iff (a b : ℤ) : IntCoprime a b ↔ IsCoprime a b :=
  Int.isCoprime_iff_gcd_eq_one.symm

/-- Let `a`, `b` and `c` be integers with `a ∣ bc` and `gcd(a, b) = 1`. Then `a ∣ c`. -/
@[book "lem:div-coprime-divides"]
theorem int_coprime_dvd {a b c : ℤ} (h : a ∣ b * c) (hab : Int.gcd a b = 1) : a ∣ c := by
  have hb : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hab, Nat.cast_one]
  have hc : c = a * (c * Int.gcdA a b) + b * c * Int.gcdB a b := by
    linear_combination -c * hb
  rw [hc]
  exact dvd_add (dvd_mul_right a _) (dvd_mul_of_dvd_left h _)

/-- If `a ∣ c`, `b ∣ c` and `gcd(a, b) = 1`, then `ab ∣ c`. -/
@[book "cor:div-coprime-product"]
theorem int_coprime_mul_dvd {a b c : ℤ} (ha : a ∣ c) (hb : b ∣ c) (hab : Int.gcd a b = 1) :
    a * b ∣ c := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := int_coprime_dvd hb (by rw [Int.gcd_comm, hab])
  exact ⟨l, by ring⟩

/-! ### The least common multiple -/

/-- An integer `m` with `a ∣ m` and `b ∣ m` is a common multiple of `a` and `b`. -/
@[book "def:lcm"]
def IntCommonMultiple (m a b : ℤ) : Prop :=
  a ∣ m ∧ b ∣ m

/-- If `a` and `b` are both nonzero, the least common multiple `lcm(a, b)` is the least positive
common multiple. We also set `lcm(a, 0) = lcm(0, b) = 0`. -/
@[book "def:lcm"]
noncomputable def intLcm (a b : ℤ) : ℤ :=
  if a = 0 ∨ b = 0 then 0 else sInf {m | 0 < m ∧ IntCommonMultiple m a b}

/-- When `a` and `b` are nonzero, Mathlib's `Int.lcm a b` is the least positive common
multiple. -/
theorem int_isLeast_lcm {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsLeast {m | 0 < m ∧ IntCommonMultiple m a b} (Int.lcm a b : ℤ) := by
  have hpos : 0 < Int.lcm a b := Nat.lcm_pos (Int.natAbs_pos.2 ha) (Int.natAbs_pos.2 hb)
  refine ⟨⟨by exact_mod_cast hpos, Int.dvd_lcm_left a b, Int.dvd_lcm_right a b⟩, ?_⟩
  rintro m ⟨hm, ham, hbm⟩
  exact Int.le_of_dvd hm (Int.coe_lcm_dvd ham hbm)

/-- The least common multiple of the book is Mathlib's `Int.lcm`. From here on the module
writes `Int.lcm a b`. -/
theorem intLcm_eq_lcm (a b : ℤ) : intLcm a b = Int.lcm a b := by
  rw [intLcm]
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [Int.lcm_zero_left, Nat.cast_zero]
    · rw [Int.lcm_zero_right, Nat.cast_zero]
  · obtain ⟨ha, hb⟩ := not_or.1 h
    exact (int_isLeast_lcm ha hb).csInf_eq

/-- Each common multiple of `a` and `b` is a multiple of `lcm(a, b)`. -/
@[book "prop:div-lcm-divides"]
theorem int_lcm_dvd_of_commonMultiple {a b m : ℤ} (h : IntCommonMultiple m a b) :
    (Int.lcm a b : ℤ) ∣ m :=
  Int.coe_lcm_dvd h.1 h.2

/-- For positive integers `a` and `b`, `gcd(a, b) · lcm(a, b) = ab`. -/
@[book "prop:gcd-times-lcm"]
theorem int_gcd_mul_lcm {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (Int.gcd a b : ℤ) * Int.lcm a b = a * b := by
  rw [← Nat.cast_mul, Int.gcd_mul_lcm, Nat.cast_mul, Int.natAbs_of_nonneg ha.le,
    Int.natAbs_of_nonneg hb.le]

/-! ### Representation in base b -/

/-- Let `b ≥ 2` and `n ≥ 1`. A base representation of `n` in base `b` is an equation
`n = d_k b^k + ... + d_1 b + d_0` with integers `d_i`, the digits, such that `0 ≤ d_i < b` for
each `i` and `d_k ≠ 0`.

In Lean: the digits are the list `d = [d₀, d₁, ..., d_k]` of natural numbers, from the last digit
to the first, as in Mathlib's `Nat.digits`. -/
@[book "def:base-representation"]
def IsBaseRep (b n : ℕ) (d : List ℕ) : Prop :=
  d ≠ [] ∧ (∀ x ∈ d, x < b) ∧ (∀ h : d ≠ [], d.getLast h ≠ 0) ∧
    n = (d.mapIdx fun i x => x * b ^ i).sum

/-- For `b ≥ 2` and `n ≥ 1`, a list is a representation of `n` in base `b` exactly when it is
Mathlib's `Nat.digits b n`. -/
theorem isBaseRep_iff_eq_digits {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (d : List ℕ) :
    IsBaseRep b n d ↔ d = Nat.digits b n := by
  constructor
  · rintro ⟨-, hlt, hlast, rfl⟩
    rw [← Nat.ofDigits_eq_sum_mapIdx, Nat.digits_ofDigits b hb d hlt hlast]
  · rintro rfl
    refine ⟨Nat.digits_ne_nil_iff_ne_zero.2 (by omega), fun x hx => Nat.digits_lt_base hb hx,
      fun _ => Nat.getLast_digit_ne_zero b (by omega), ?_⟩
    rw [← Nat.ofDigits_eq_sum_mapIdx, Nat.ofDigits_digits]

/-- Let `b ≥ 2`. Each integer `n ≥ 1` has exactly one base representation in base `b`. -/
@[book "prop:base-representation-unique"]
theorem base_representation_unique {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ∃! d : List ℕ, IsBaseRep b n d :=
  ⟨Nat.digits b n, (isBaseRep_iff_eq_digits hb hn _).2 rfl,
    fun d hd => (isBaseRep_iff_eq_digits hb hn d).1 hd⟩

/-- Digits in base `b`: set `d₀ = n mod b` and replace `n` with the quotient of `n` by `b`; while
`n ≠ 0`, take the next digit in the same way.

In Lean: `toBase b n` returns the digits from `d₀` to `d_k`; it stops when `n < b`, where the last
digit is `n` itself. For `b ≤ 1` it returns `[n]`. -/
@[book "alg:to-base"]
def toBase (b n : ℕ) : List ℕ :=
  if n < b ∨ b ≤ 1 then [n] else n % b :: toBase b (n / b)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- For `b ≥ 2` and `n ≥ 1`, the algorithm returns the base representation of `n`. -/
@[book "alg:to-base"]
theorem toBase_eq_digits {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    toBase b n = Nat.digits b n ∧ IsBaseRep b n (toBase b n) := by
  have key : toBase b n = Nat.digits b n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [toBase]
      split_ifs with h
      · rw [Nat.digits_of_lt b n (by omega) (by omega)]
      · have hlt : n / b < n := Nat.div_lt_self (by omega) (by omega)
        have hq : 1 ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < n), ih (n / b) hlt hq]
  exact ⟨key, (isBaseRep_iff_eq_digits hb hn _).2 key⟩

end Math3.F1
