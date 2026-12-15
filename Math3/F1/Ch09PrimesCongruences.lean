/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Math3.F1.Ch06Relations

/-!
# F1 Chapter 9: Primes and congruences

This module states and proves the results of Chapter 9 of the volume F1.

* A prime in the sense of the book is `PcPrime p`, and a composite number is `PcComposite n`.
  `PcPrime` is Mathlib's `Nat.Prime`, and the later results use `Nat.Prime` directly.
* Trial division, Euclid's lemma and its form for long products, Euclid's theorem on the
  infinitely many primes, and the long gaps between primes. The sieve of Eratosthenes is the
  function `pcSieve`, and `mem_pcSieve` shows that it returns the primes up to `n`.
* The fundamental theorem of arithmetic: each `n ≥ 2` has exactly one sorted list of primes with
  product `n`. The divisors of `n` are the products `∏ pᵢ ^ bᵢ` with `bᵢ ≤ aᵢ`, written with
  Mathlib's `Nat.factorization`.
* Congruence `PcModEq n a b` means `n ∣ a - b`. It is Mathlib's `Int.ModEq`, an equivalence
  relation in the sense of Chapter 6, and its classes are the residue classes `pcResidueClass`.
* Inverses modulo `n`, cancellation, Fermat's little theorem, Euler's phi function `pcPhi`
  (Mathlib's `Nat.totient`) and Euler's theorem. Square and multiply is `pcModPow`.
* The Chinese remainder theorem for two and for many moduli, the product rule for `φ`, and the
  correctness of RSA.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F1

/-! ### Primes -/

/-- A natural number `p` is prime if `p ≥ 2` and the only positive divisors of `p` are 1 and
`p`. -/
@[book "def:prime"]
def PcPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ d, 0 < d → d ∣ p → d = 1 ∨ d = p

/-- A natural number `n ≥ 2` that is not prime is composite. -/
@[book "def:prime"]
def PcComposite (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬PcPrime n

/-- The primes of the book are Mathlib's `Nat.Prime`. -/
theorem pcPrime_iff (p : ℕ) : PcPrime p ↔ p.Prime := by
  constructor
  · rintro ⟨h2, h⟩
    exact Nat.prime_def.2 ⟨h2, fun m hm => h m (Nat.pos_of_dvd_of_pos hm (by omega)) hm⟩
  · intro hp
    exact ⟨hp.two_le, fun d _ hd => hp.eq_one_or_self_of_dvd d hd⟩

/-- A number `n` is composite exactly when `n = ab` with `1 < a < n` and `1 < b < n`. -/
theorem pcComposite_iff (n : ℕ) :
    PcComposite n ↔ ∃ a b, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ n = a * b := by
  rw [PcComposite, pcPrime_iff]
  constructor
  · rintro ⟨h2, hn⟩
    have ha := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hlt := (Nat.not_prime_iff_minFac_lt h2).1 hn
    obtain ⟨b, hb⟩ := Nat.minFac_dvd n
    refine ⟨n.minFac, b, by omega, hlt, ?_, ?_, hb⟩
    · by_contra h
      interval_cases b <;> omega
    · nlinarith
  · rintro ⟨a, b, ha1, han, hb1, hbn, rfl⟩
    refine ⟨by nlinarith, fun hp => ?_⟩
    rcases hp.eq_one_or_self_of_dvd a (dvd_mul_right a b) with h | h <;> omega

/-- If `n ≥ 2` is composite, then `n` has a prime divisor `p` with `p² ≤ n`. -/
@[book "prop:pc-trial-division"]
theorem pc_trial_division {n : ℕ} (h : PcComposite n) : ∃ p, p.Prime ∧ p ∣ n ∧ p ^ 2 ≤ n := by
  obtain ⟨h2, hn⟩ := h
  rw [pcPrime_iff] at hn
  exact ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n,
    Nat.minFac_sq_le_self (by omega) hn⟩

/-! ### The sieve of Eratosthenes -/

/-- One round of the sieve: if `p` is not crossed out, then cross out `p², p² + p, ...` up to
`n`, that is, the multiples `m` of `p` with `p² ≤ m ≤ n`. -/
def pcSieveRound (n : ℕ) (crossed : Finset ℕ) (p : ℕ) : Finset ℕ :=
  if p ∈ crossed then crossed else crossed ∪ (Finset.Icc (p * p) n).filter (p ∣ ·)

/-- The numbers that are crossed out after the rounds `p = 2, ..., P - 1`. -/
def pcSieveCrossed (n : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | P + 1 => if 2 ≤ P then pcSieveRound n (pcSieveCrossed n P) P else pcSieveCrossed n P

/-- The sieve of Eratosthenes. Given `n ≥ 2`, write the numbers `2, 3, ..., n`, none of them
crossed out. For `p = 2, 3, ..., n`: if `p` is not crossed out, then `p` is prime; cross out
`p², p² + p, p² + 2p, ...` up to `n`. Return the numbers that are not crossed out. -/
@[book "alg:sieve"]
def pcSieve (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (· ∉ pcSieveCrossed n (n + 1))

/-- After the rounds `p = 2, ..., P - 1`, the crossed out numbers are the composite numbers up to
`n` whose least prime factor is less than `P`. -/
theorem mem_pcSieveCrossed (n P m : ℕ) :
    m ∈ pcSieveCrossed n P ↔ (2 ≤ m ∧ m ≤ n) ∧ ¬m.Prime ∧ m.minFac < P := by
  induction P generalizing m with
  | zero => simp [pcSieveCrossed]
  | succ P ih =>
    rw [pcSieveCrossed]
    split_ifs with hP
    · rw [pcSieveRound]
      split_ifs with hc
      · rw [ih] at hc ⊢
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          rcases (by omega : m.minFac < P ∨ m.minFac = P) with h | h
          · exact h
          · exact absurd (h ▸ Nat.minFac_prime (by omega)) hc.2.1
      · rw [ih] at hc
        rw [Finset.mem_union, ih, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨h1, h2, by omega⟩
          · have hPp : P.Prime := by
              by_contra hnp
              exact hc ⟨⟨hP, by nlinarith⟩, hnp, (Nat.not_prime_iff_minFac_lt hP).1 hnp⟩
            refine ⟨⟨by nlinarith, h2⟩, fun hm => ?_, ?_⟩
            · rcases hm.eq_one_or_self_of_dvd P h3 with h | h
              · omega
              · nlinarith
            · have := Nat.minFac_le_of_dvd hP h3
              omega
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rcases (by omega : m.minFac < P ∨ m.minFac = P) with h | h
          · exact Or.inl ⟨⟨h1, h2⟩, h3, h⟩
          · refine Or.inr ⟨⟨?_, h2⟩, h ▸ Nat.minFac_dvd m⟩
            have := Nat.minFac_sq_le_self (by omega) h3
            rw [h] at this
            nlinarith
    · rw [ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        have := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
        omega

/-- The sieve is correct: it returns exactly the primes `p` with `2 ≤ p ≤ n`. -/
@[book "alg:sieve"]
theorem mem_pcSieve (n m : ℕ) : m ∈ pcSieve n ↔ (2 ≤ m ∧ m ≤ n) ∧ m.Prime := by
  rw [pcSieve, Finset.mem_filter, Finset.mem_Icc, mem_pcSieveCrossed]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hp
    exact h2 ⟨h1, hp, by have := Nat.minFac_le (by omega : 0 < m); omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h.2.1 h2⟩

/-! ### Euclid's lemma -/

/-- **Euclid's lemma.** Let `p` be a prime, and let `a` and `b` be integers. If `p ∣ ab`, then
`p ∣ a` or `p ∣ b`. -/
@[book "thm:euclid-lemma"]
theorem pc_euclid_lemma {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
  (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

/-- Let `p` be a prime. If `p ∣ a₁ a₂ ⋯ aₖ`, then `p ∣ aᵢ` for some `i`. In particular, if `p`
divides a product of primes `q₁ q₂ ⋯ qₖ`, then `p = qᵢ` for some `i`.

In Lean: the factors are a list. -/
@[book "cor:pc-euclid-many"]
theorem pc_euclid_many {p : ℕ} (hp : p.Prime) :
    (∀ l : List ℤ, (p : ℤ) ∣ l.prod → ∃ a ∈ l, (p : ℤ) ∣ a) ∧
    ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → p ∣ l.prod → p ∈ l := by
  refine ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | nil =>
      intro h
      rw [List.prod_nil] at h
      have := Int.eq_one_of_dvd_one (by positivity) h
      have := hp.one_lt
      omega
    | cons a l ih =>
      intro h
      rw [List.prod_cons] at h
      rcases pc_euclid_lemma hp h with h | h
      · exact ⟨a, by simp, h⟩
      · obtain ⟨b, hb, hb'⟩ := ih h
        exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
  · induction l with
    | nil =>
      intro _ h
      rw [List.prod_nil, Nat.dvd_one] at h
      exact absurd h hp.one_lt.ne'
    | cons q l ih =>
      intro hl h
      rw [List.prod_cons] at h
      rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hp (hl q (by simp))).1 h]
        simp
      · exact List.mem_cons_of_mem _ (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h)

/-! ### There are infinitely many primes -/

/-- **Euclid's theorem.** There are infinitely many primes. More precisely, for each finite list
`p₁, ..., pₖ` of primes there is a prime that is not on the list. -/
@[book "thm:infinitely-many-primes"]
theorem pc_infinitely_many_primes :
    {p : ℕ | p.Prime}.Infinite ∧ ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → ∃ q, q.Prime ∧ q ∉ l := by
  have key : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → ∃ q, q.Prime ∧ q ∉ l := by
    intro l hl
    have hpos : 0 < l.prod := List.prod_pos fun p hp => (hl p hp).pos
    have hq : (l.prod + 1).minFac.Prime := Nat.minFac_prime (by omega)
    refine ⟨(l.prod + 1).minFac, hq, fun hql => ?_⟩
    have h1 : (l.prod + 1).minFac ∣ l.prod := List.dvd_prod hql
    have h2 := (Nat.dvd_add_right h1).1 (Nat.minFac_dvd _)
    exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
  refine ⟨fun hfin => ?_, key⟩
  obtain ⟨q, hq, hql⟩ := key hfin.toFinset.toList fun p hp => by simpa using hp
  exact hql (by simpa using hq)

/-- For each `n ≥ 2`, the `n - 1` consecutive numbers `n! + 2, n! + 3, ..., n! + n` are all
composite.

In Lean: `2 ≤ k ≤ n` already gives `n ≥ 2`, so the statement has no separate hypothesis on `n`. -/
@[book "prop:pc-prime-gaps"]
theorem pc_prime_gaps (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    PcComposite (n.factorial + k) := by
  have hf := Nat.factorial_pos n
  refine ⟨by omega, fun hp => ?_⟩
  rw [pcPrime_iff] at hp
  have hd : k ∣ n.factorial + k := (Nat.dvd_add_right (Nat.dvd_factorial (by omega) hkn)).2 dvd_rfl
  rcases hp.eq_one_or_self_of_dvd k hd with h | h <;> omega

/-! ### The fundamental theorem of arithmetic -/

/-- **The fundamental theorem of arithmetic.** Each natural number `n ≥ 2` has exactly one prime
factorization. That is, `n = p₁ ⋯ pₖ` for primes `p₁ ≤ ⋯ ≤ pₖ`, and if also `n = q₁ ⋯ qₗ` for
primes `q₁ ≤ ⋯ ≤ qₗ`, then `k = l` and `pᵢ = qᵢ` for each `i`.

In Lean: a prime factorization is a sorted list of primes, and "exactly one" is `∃!`. -/
@[book "thm:fundamental-theorem-arithmetic"]
theorem pc_fundamental_theorem_arithmetic (n : ℕ) (hn : 2 ≤ n) :
    ∃! l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.SortedLE ∧ l.prod = n := by
  refine ⟨n.primeFactorsList, ⟨fun p hp => Nat.prime_of_mem_primeFactorsList hp,
    Nat.primeFactorsList_sorted n, Nat.prod_primeFactorsList (by omega)⟩, ?_⟩
  rintro l ⟨hl, hs, hprod⟩
  exact (Nat.primeFactorsList_unique hprod hl).eq_of_sortedLE hs (Nat.primeFactorsList_sorted n)

/-- Let `n = p₁^a₁ ⋯ pᵣ^aᵣ`. A positive integer `d` divides `n` if and only if
`d = p₁^b₁ ⋯ pᵣ^bᵣ` with `0 ≤ bᵢ ≤ aᵢ` for each `i`.

In Lean: `n ≠ 0`, and its factorization is `n.factorization`, the function that sends each `pᵢ`
to `aᵢ` and every other number to 0. The exponents `bᵢ` are a function `b ≤ n.factorization`, and
`b.prod (· ^ ·)` is the product of the `pᵢ ^ bᵢ`. -/
@[book "prop:pc-divisors"]
theorem pc_divisors {n : ℕ} (hn : n ≠ 0) {d : ℕ} (hd : 0 < d) :
    d ∣ n ↔ ∃ b : ℕ →₀ ℕ, b ≤ n.factorization ∧ d = b.prod (· ^ ·) :=
  Nat.dvd_iff_exists_le_factorization hd.ne' hn

/-! ### Congruences -/

/-- Let `n ≥ 1`. Two integers `a` and `b` are congruent modulo `n` if `n ∣ a - b`. We write
`a ≡ b (mod n)`.

In Lean: the definition makes sense for each integer `n`; the results add `n ≥ 1` where the book
uses it. -/
@[book "def:congruence"]
def PcModEq (n a b : ℤ) : Prop :=
  n ∣ a - b

/-- The congruence of the book is Mathlib's `Int.ModEq`, written `a ≡ b [ZMOD n]`. -/
theorem pcModEq_iff (n a b : ℤ) : PcModEq n a b ↔ a ≡ b [ZMOD n] := by
  rw [PcModEq, Int.modEq_iff_dvd, dvd_sub_comm]

/-- Congruence modulo a natural number `n` is equality in `ZMod n`. -/
theorem pcModEq_iff_zmod (n : ℕ) (a b : ℤ) : PcModEq n a b ↔ (a : ZMod n) = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, PcModEq, dvd_sub_comm]

theorem PcModEq.refl (n a : ℤ) : PcModEq n a a := by
  simp [PcModEq]

theorem PcModEq.symm {n a b : ℤ} (h : PcModEq n a b) : PcModEq n b a :=
  dvd_sub_comm.1 h

theorem PcModEq.trans {n a b c : ℤ} (h1 : PcModEq n a b) (h2 : PcModEq n b c) :
    PcModEq n a c := by
  simpa [PcModEq] using dvd_add h1 h2

/-- A congruence modulo `n` holds modulo each divisor of `n`. -/
theorem PcModEq.of_dvd {d n a b : ℤ} (hd : d ∣ n) (h : PcModEq n a b) : PcModEq d a b :=
  dvd_trans hd h

/-- Congruence modulo `n` is an equivalence relation in the sense of Chapter 6. -/
theorem pcModEq_relEquivalence (n : ℤ) : RelEquivalence (PcModEq n) := by
  rw [relEquivalence_iff]
  exact ⟨fun a => PcModEq.refl n a, PcModEq.symm, PcModEq.trans⟩

/-- Let `n ≥ 1`. Then `a ≡ b (mod n)` if and only if `a mod n = b mod n`. In particular, each
integer is congruent to exactly one of `0, 1, ..., n - 1`, namely its remainder. -/
@[book "prop:pc-same-remainder"]
theorem pc_same_remainder {n : ℤ} (hn : 1 ≤ n) :
    (∀ a b : ℤ, PcModEq n a b ↔ a % n = b % n) ∧
    ∀ a : ℤ, ∃! r : ℤ, (0 ≤ r ∧ r < n) ∧ PcModEq n a r := by
  have h1 : ∀ a b : ℤ, PcModEq n a b ↔ a % n = b % n := fun a b => pcModEq_iff n a b
  refine ⟨h1, fun a => ⟨a % n, ⟨⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by omega)⟩,
    ?_⟩, ?_⟩⟩
  · rw [h1, Int.emod_emod]
  · rintro r ⟨⟨hr0, hrn⟩, hr⟩
    rw [h1, Int.emod_eq_of_lt hr0 hrn] at hr
    exact hr.symm

/-- Let `n ≥ 1`. The residue class of an integer `a` modulo `n` is the set
`[a] = {b ∈ ℤ : b ≡ a (mod n)} = {..., a - 2n, a - n, a, a + n, a + 2n, ...}`.

In Lean: it is the class `relClass` of Chapter 6 for the relation `PcModEq n`. -/
@[book "def:residue-class"]
def pcResidueClass (n a : ℤ) : Set ℤ :=
  relClass (PcModEq n) a

theorem pcResidueClass_eq (n a : ℤ) : pcResidueClass n a = {b | b ≡ a [ZMOD n]} := by
  ext b
  exact pcModEq_iff n b a

/-- The residue class of `a` holds the numbers `a + kn` with `k ∈ ℤ`. -/
theorem mem_pcResidueClass_iff (n a b : ℤ) : b ∈ pcResidueClass n a ↔ ∃ k : ℤ, b = a + k * n := by
  change n ∣ b - a ↔ _
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Let `a ≡ a' (mod n)` and `b ≡ b' (mod n)`. Then
1. `a + b ≡ a' + b' (mod n)`;
2. `ab ≡ a'b' (mod n)`;
3. `aᵏ ≡ a'ᵏ (mod n)` for each `k ∈ ℕ`. -/
@[book "prop:pc-congruence-arithmetic"]
theorem pc_congruence_arithmetic {n a a' b b' : ℤ} (ha : PcModEq n a a') (hb : PcModEq n b b') :
    PcModEq n (a + b) (a' + b') ∧ PcModEq n (a * b) (a' * b') ∧
      ∀ k : ℕ, PcModEq n (a ^ k) (a' ^ k) := by
  have hmul : ∀ {x x' y y' : ℤ}, PcModEq n x x' → PcModEq n y y' →
      PcModEq n (x * y) (x' * y') := by
    rintro x x' y y' ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨x * t + s * y', by linear_combination x * ht + y' * hs⟩
  obtain ⟨s, hs⟩ := id ha
  obtain ⟨t, ht⟩ := id hb
  refine ⟨⟨s + t, by linear_combination hs + ht⟩, hmul ha hb, fun k => ?_⟩
  induction k with
  | zero => simp [PcModEq]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hmul ih ha

/-! ### Inverses, Fermat and Euler -/

/-- Let `n ≥ 2`. An integer `x` is an inverse of `a` modulo `n` if `ax ≡ 1 (mod n)`. We call
such an `x` a modular inverse of `a`. -/
@[book "def:pc-inverse"]
def PcIsInverse (n a x : ℤ) : Prop :=
  PcModEq n (a * x) 1

/-- An inverse modulo `n` is an inverse in `ZMod n`. -/
theorem pcIsInverse_iff (n : ℕ) (a x : ℤ) : PcIsInverse n a x ↔ (a : ZMod n) * x = 1 := by
  rw [PcIsInverse, pcModEq_iff_zmod, Int.cast_mul, Int.cast_one]

/-- Let `n ≥ 2`. An integer `a` has an inverse modulo `n` if and only if `gcd(a, n) = 1`. The
inverse is unique modulo `n`: if `ax ≡ 1` and `ay ≡ 1`, then `x ≡ y (mod n)`.

In Lean: the proof does not use `n ≥ 2`, so the statement holds for every integer `n`. -/
@[book "prop:inverse-mod-n"]
theorem pc_inverse_mod_n (n a : ℤ) :
    ((∃ x, PcIsInverse n a x) ↔ Int.gcd a n = 1) ∧
      ∀ x y, PcIsInverse n a x → PcIsInverse n a y → PcModEq n x y := by
  refine ⟨?_, ?_⟩
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    constructor
    · rintro ⟨x, k, hk⟩
      exact ⟨x, -k, by linear_combination hk⟩
    · rintro ⟨u, v, huv⟩
      exact ⟨u, -v, by linear_combination huv⟩
  · rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨y * k - x * l, by linear_combination y * hk - x * hl⟩

/-- If `gcd(a, n) = 1` and `ab ≡ ac (mod n)`, then `b ≡ c (mod n)`. -/
@[book "cor:pc-cancel"]
theorem pc_cancel {n a b c : ℤ} (h : Int.gcd a n = 1) (hbc : PcModEq n (a * b) (a * c)) :
    PcModEq n b c := by
  have hco : IsCoprime n a := (Int.isCoprime_iff_gcd_eq_one.2 h).symm
  exact hco.dvd_of_dvd_mul_left (by rw [mul_sub]; exact hbc)

/-- **Fermat's little theorem.** Let `p` be a prime, and let `a` be an integer with `p ∤ a`. Then
`a^(p-1) ≡ 1 (mod p)`. -/
@[book "thm:fermat-little"]
theorem pc_fermat_little {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬(p : ℤ) ∣ a) :
    PcModEq p (a ^ (p - 1)) 1 := by
  have := Fact.mk hp
  have h0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [pcModEq_iff_zmod, Int.cast_pow, Int.cast_one]
  exact ZMod.pow_card_sub_one_eq_one h0

/-- The form of Fermat's theorem that holds for every integer `m`: `m^(1 + k(p - 1)) ≡ m (mod p)`.
For `k = 1` it is `mᵖ ≡ m (mod p)`. -/
theorem pc_pow_one_add_mul_modEq {p : ℕ} (hp : p.Prime) (m : ℤ) (k : ℕ) :
    PcModEq p (m ^ (1 + k * (p - 1))) m := by
  have := Fact.mk hp
  rw [pcModEq_iff_zmod, Int.cast_pow]
  by_cases h : (m : ZMod p) = 0
  · rw [h, zero_pow (by omega)]
  · rw [pow_add, pow_one, mul_comm k, pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow, mul_one]

/-- For `n ≥ 1`, let `φ(n)` be the number of integers `k` with `1 ≤ k ≤ n` and `gcd(k, n) = 1`.
This is Euler's phi function. -/
@[book "def:euler-phi"]
def pcPhi (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = 1).card

/-- The phi function of the book is Mathlib's `Nat.totient`. -/
theorem pcPhi_eq_totient (n : ℕ) : pcPhi n = n.totient := by
  have h : Finset.Ico 1 (1 + n) = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [pcPhi, ← Nat.filter_coprime_Ico_eq_totient n 1, h]
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [Nat.Coprime, Nat.gcd_comm]

/-- **Euler's theorem.** Let `n ≥ 2` and `gcd(a, n) = 1`. Then `a^φ(n) ≡ 1 (mod n)`.

In Lean: the statement holds for every natural number `n`, so it has no hypothesis `n ≥ 2`. -/
@[book "prop:euler-theorem"]
theorem pc_euler_theorem {n : ℕ} {a : ℤ} (ha : Int.gcd a n = 1) :
    PcModEq n (a ^ pcPhi n) 1 := by
  have hco : IsCoprime a n := Int.isCoprime_iff_gcd_eq_one.2 ha
  have := congrArg Units.val (ZMod.pow_totient (ZMod.unitOfIsCoprime a hco))
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, Units.val_one] at this
  rw [pcModEq_iff_zmod, pcPhi_eq_totient, Int.cast_pow, Int.cast_one]
  exact this

/-- The loop of square and multiply: while `k > 0`, if `k` is odd, replace `r` with `rs mod n`;
replace `s` with `s² mod n` and `k` with `⌊k/2⌋`. Return `r`. -/
def pcModPowLoop (n r s k : ℕ) : ℕ :=
  if k = 0 then r else
    pcModPowLoop n (if k % 2 = 1 then r * s % n else r) (s ^ 2 % n) (k / 2)
termination_by k
decreasing_by omega

/-- Square and multiply. Given integers `a ≥ 0`, `k ≥ 0` and `n ≥ 2`, let `r = 1` and
`s = a mod n`. While `k > 0`: if `k` is odd, replace `r` with `rs mod n`; replace `s` with
`s² mod n`, and `k` with `⌊k/2⌋`. Return `r`, which is `aᵏ mod n`. -/
@[book "alg:modpow"]
def pcModPow (a k n : ℕ) : ℕ :=
  pcModPowLoop n 1 (a % n) k

/-- The loop keeps `r · sᵏ mod n` the same. -/
theorem pcModPowLoop_eq (n k : ℕ) : ∀ r s, r < n → pcModPowLoop n r s k = r * s ^ k % n := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s hr
    rw [pcModPowLoop]
    split_ifs with h0 h1
    · subst h0
      rw [pow_zero, mul_one, Nat.mod_eq_of_lt hr]
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      rw [(by omega : (2 * j + 1) / 2 = j), ih j (by omega) _ _ (Nat.mod_lt _ (by omega))]
      rw [(by ring : r * s ^ (2 * j + 1) = r * s * (s ^ 2) ^ j)]
      exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      rw [(by omega : 2 * j / 2 = j), ih j (by omega) r _ hr]
      rw [(by ring : r * s ^ (2 * j) = r * (s ^ 2) ^ j)]
      exact (Nat.ModEq.refl r).mul ((Nat.mod_modEq _ _).pow _)

/-- Square and multiply is correct: for `n ≥ 2` it returns `aᵏ mod n`. -/
@[book "alg:modpow"]
theorem pcModPow_eq {n : ℕ} (hn : 2 ≤ n) (a k : ℕ) : pcModPow a k n = a ^ k % n := by
  rw [pcModPow, pcModPowLoop_eq n k 1 _ (by omega), one_mul]
  exact (Nat.mod_modEq a n).pow k

/-! ### The Chinese remainder theorem -/

/-- If `m` and `n` are coprime and `x ≡ y` modulo both, then `x ≡ y (mod mn)`. -/
theorem PcModEq.mul_of_isCoprime {m n x y : ℤ} (h : IsCoprime m n) (hm : PcModEq m x y)
    (hn : PcModEq n x y) : PcModEq (m * n) x y :=
  h.mul_dvd hm hn

/-- The construction of the book: with `um + vn = 1`, the number `x = a · vn + b · um` solves
`x ≡ a (mod m)` and `x ≡ b (mod n)`. -/
theorem pc_crt_exists {m n : ℤ} (h : IsCoprime m n) (a b : ℤ) :
    ∃ x, PcModEq m x a ∧ PcModEq n x b := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨a * (v * n) + b * (u * m), ⟨u * (b - a), by linear_combination a * huv⟩,
    ⟨v * (a - b), by linear_combination b * huv⟩⟩

/-- **The Chinese remainder theorem.** Let `m, n ≥ 1` with `gcd(m, n) = 1`, and let `a` and `b` be
integers. Then there is an integer `x` with `x ≡ a (mod m)` and `x ≡ b (mod n)`. If `x'` is
another such integer, then `x' ≡ x (mod mn)`. So there is exactly one solution `x` with
`0 ≤ x < mn`. -/
@[book "thm:chinese-remainder"]
theorem pc_chinese_remainder {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Int.gcd m n = 1)
    (a b : ℤ) :
    (∃ x, PcModEq m x a ∧ PcModEq n x b) ∧
    (∀ x x', PcModEq m x a → PcModEq n x b → PcModEq m x' a → PcModEq n x' b →
      PcModEq (m * n) x' x) ∧
    ∃! x, (0 ≤ x ∧ x < m * n) ∧ PcModEq m x a ∧ PcModEq n x b := by
  have hco : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.2 h
  have huniq : ∀ x x', PcModEq m x a → PcModEq n x b → PcModEq m x' a → PcModEq n x' b →
      PcModEq (m * n) x' x := fun x x' h1 h2 h3 h4 =>
    hco.mul_dvd (h3.trans h1.symm) (h4.trans h2.symm)
  obtain ⟨x, hx1, hx2⟩ := pc_crt_exists hco a b
  refine ⟨⟨x, hx1, hx2⟩, huniq, ?_⟩
  have hmn : 0 < m * n := mul_pos (by omega) (by omega)
  have hmod : PcModEq (m * n) (x % (m * n)) x := (pcModEq_iff _ _ _).2 (Int.mod_modEq x _)
  refine ⟨x % (m * n), ⟨⟨Int.emod_nonneg _ hmn.ne', Int.emod_lt_of_pos _ hmn⟩,
    (hmod.of_dvd (dvd_mul_right m n)).trans hx1, (hmod.of_dvd (dvd_mul_left n m)).trans hx2⟩, ?_⟩
  rintro y ⟨⟨hy0, hy1⟩, hy2, hy3⟩
  have hyx : y % (m * n) = x % (m * n) := (pcModEq_iff _ _ _).1 (huniq x y hx1 hx2 hy2 hy3)
  rw [← hyx, Int.emod_eq_of_lt hy0 hy1]

/-- Let `n₁, ..., nₖ ≥ 1` be pairwise coprime, which means that `gcd(nᵢ, nⱼ) = 1` for `i ≠ j`.
Then for any integers `a₁, ..., aₖ` the congruences `x ≡ aᵢ (mod nᵢ)` have a common solution, and
it is unique modulo `n₁ n₂ ⋯ nₖ`.

In Lean: the moduli and the right sides are functions on `Fin k`. -/
@[book "cor:pc-crt-many"]
theorem pc_crt_many {k : ℕ} (ns : Fin k → ℤ) (hns : ∀ i, 1 ≤ ns i)
    (hco : Pairwise fun i j => Int.gcd (ns i) (ns j) = 1) (as : Fin k → ℤ) :
    (∃ x, ∀ i, PcModEq (ns i) x (as i)) ∧
    ∀ x y, (∀ i, PcModEq (ns i) x (as i)) → (∀ i, PcModEq (ns i) y (as i)) →
      PcModEq (∏ i, ns i) x y := by
  refine ⟨?_, fun x y hx hy => ?_⟩
  · induction k with
    | zero => exact ⟨0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih (fun i => ns i.succ) (fun i => hns _)
        (fun i j hij => hco ((Fin.succ_injective _).ne hij)) (fun i => as i.succ)
      have hcop : IsCoprime (ns 0) (∏ i : Fin k, ns i.succ) :=
        IsCoprime.prod_right fun i _ =>
          Int.isCoprime_iff_gcd_eq_one.2 (hco (Fin.succ_ne_zero i).symm)
      obtain ⟨x, hx0, hxN⟩ := pc_crt_exists hcop (as 0) y
      refine ⟨x, fun i => ?_⟩
      refine Fin.cases hx0 (fun j => ?_) i
      exact (hxN.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).trans (hy j)
  · exact Fintype.prod_dvd_of_coprime
      (fun i j hij => Int.isCoprime_iff_gcd_eq_one.2 (hco hij)) fun i => (hx i).trans (hy i).symm

/-- If `gcd(m, n) = 1`, then `φ(mn) = φ(m) φ(n)`. -/
@[book "prop:pc-phi-multiplicative"]
theorem pc_phi_multiplicative {m n : ℕ} (h : Nat.gcd m n = 1) :
    pcPhi (m * n) = pcPhi m * pcPhi n := by
  rw [pcPhi_eq_totient, pcPhi_eq_totient, pcPhi_eq_totient]
  exact Nat.totient_mul h

/-! ### RSA -/

/-- Let `p ≠ q` be primes, `n = pq`, and `ed ≡ 1 (mod (p - 1)(q - 1))` with `e, d ≥ 1`. Then
`m^(ed) ≡ m (mod n)` for each integer `m`. -/
@[book "prop:pc-rsa-correct"]
theorem pc_rsa_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {e d : ℕ}
    (he : 1 ≤ e) (hd : 1 ≤ d) (hed : PcModEq (((p : ℤ) - 1) * ((q : ℤ) - 1)) ((e * d : ℕ) : ℤ) 1)
    (m : ℤ) : PcModEq ((p : ℤ) * q) (m ^ (e * d)) m := by
  obtain ⟨k, hk⟩ := hed
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpos : 0 < ((p : ℤ) - 1) * ((q : ℤ) - 1) := mul_pos (by omega) (by omega)
  have hed1 : 1 ≤ e * d := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hk0 : 0 ≤ k := by
    refine (mul_nonneg_iff_of_pos_left hpos).1 ?_
    rw [← hk]
    have : (1 : ℤ) ≤ ((e * d : ℕ) : ℤ) := by exact_mod_cast hed1
    linarith
  lift k to ℕ using hk0
  have hexp : ((e * d : ℕ) : ℤ) = ((1 + k * (q - 1) * (p - 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)] at hk ⊢
    linear_combination hk
  have hexp' : e * d = 1 + k * (q - 1) * (p - 1) := by exact_mod_cast hexp
  have h1 : PcModEq p (m ^ (e * d)) m := by
    rw [hexp']
    exact pc_pow_one_add_mul_modEq hp m _
  have h2 : PcModEq q (m ^ (e * d)) m := by
    rw [hexp', (by ring : k * (q - 1) * (p - 1) = k * (p - 1) * (q - 1))]
    exact pc_pow_one_add_mul_modEq hq m _
  have hco : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hpq)
  exact PcModEq.mul_of_isCoprime hco h1 h2

end Math3.F1
