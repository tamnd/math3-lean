/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.ModelTheory.Encoding
import Math3.Core

/-!
# F2 Chapter 11: the incompleteness theorems

This module ties the arithmetic tools of Chapter 11 of the volume F2 to Lean.

* Codes of finite sequences as products of prime powers, and Gödel numbers of strings.
* The coding is injective.
* Gödel's `β` function and the `β` lemma.

The diagonal lemma, Tarski's theorem and the incompleteness theorems need a proof system and
the representability theorem, which Mathlib does not have, so they are not tied here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F2

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Codes of sequences -/

/-- The code of a sequence whose first entry goes to the prime with index `j`: the product of
the powers `p_{j+i}^{aᵢ + 1}`, where `p₀ = 2, p₁ = 3, …` are the primes. -/
noncomputable def incCodeFrom : List ℕ → ℕ → ℕ
  | [], _ => 1
  | a :: l, j => Nat.nth Nat.Prime j ^ (a + 1) * incCodeFrom l (j + 1)

/-- The code `⟨a₁, …, a_k⟩ = p₁^{a₁+1} ⋯ p_k^{a_k+1}` of a finite sequence, with `⟨⟩ = 1`. -/
noncomputable def incSeqCode (l : List ℕ) : ℕ :=
  incCodeFrom l 0

theorem incCodeFrom_ne_zero (l : List ℕ) (j : ℕ) : incCodeFrom l j ≠ 0 := by
  induction l generalizing j with
  | nil =>
    rw [incCodeFrom]
    exact one_ne_zero
  | cons a l ih =>
    rw [incCodeFrom]
    exact mul_ne_zero (pow_ne_zero _ (Nat.prime_nth_prime j).ne_zero) (ih (j + 1))

theorem nth_prime_injective : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

/-- A prime with an index below `j` does not divide the code from `j`. -/
theorem incCodeFrom_factorization_lt (l : List ℕ) {j k : ℕ} (hk : k < j) :
    (incCodeFrom l j).factorization (Nat.nth Nat.Prime k) = 0 := by
  induction l generalizing j with
  | nil => rw [incCodeFrom, Nat.factorization_one, Finsupp.zero_apply]
  | cons a l ih =>
    have hne : Nat.nth Nat.Prime k ≠ Nat.nth Nat.Prime j :=
      fun h => hk.ne (nth_prime_injective h)
    rw [incCodeFrom, Nat.factorization_mul (pow_ne_zero _ (Nat.prime_nth_prime j).ne_zero)
      (incCodeFrom_ne_zero l (j + 1)), Finsupp.add_apply,
      (Nat.prime_nth_prime j).factorization_pow, Finsupp.single_eq_of_ne hne, ih (by omega)]

/-- The exponent of the prime with index `j + i` in the code from `j` is `aᵢ + 1`, or `0` past
the end of the sequence. -/
theorem incCodeFrom_factorization (l : List ℕ) (j i : ℕ) :
    (incCodeFrom l j).factorization (Nat.nth Nat.Prime (j + i)) =
      (l.map (· + 1)).getD i 0 := by
  induction l generalizing j i with
  | nil => simp [incCodeFrom]
  | cons a l ih =>
    rw [incCodeFrom, Nat.factorization_mul (pow_ne_zero _ (Nat.prime_nth_prime j).ne_zero)
      (incCodeFrom_ne_zero l (j + 1)), Finsupp.add_apply,
      (Nat.prime_nth_prime j).factorization_pow]
    rcases i with _ | i
    · simp only [Nat.add_zero, Finsupp.single_eq_same]
      rw [incCodeFrom_factorization_lt l (Nat.lt_succ_self j)]
      simp
    · have hne : Nat.nth Nat.Prime (j + (i + 1)) ≠ Nat.nth Nat.Prime j := fun h => by
        have := nth_prime_injective h
        omega
      have e : j + (i + 1) = j + 1 + i := by omega
      rw [Finsupp.single_eq_of_ne hne, e, ih]
      simp

/-- Two lists of numbers are equal when the lists of their successors agree at each index,
with `0` past the end. -/
theorem inc_list_eq_of_getD : ∀ {l m : List ℕ},
    (∀ i, (l.map (· + 1)).getD i 0 = (m.map (· + 1)).getD i 0) → l = m
  | [], [], _ => rfl
  | [], b :: m, h => absurd (h 0) (by simp)
  | a :: l, [], h => absurd (h 0) (by simp)
  | a :: l, b :: m, h => by
    have h0 : a = b := by simpa using h 0
    have hl : l = m := inc_list_eq_of_getD fun i => by simpa using h (i + 1)
    rw [h0, hl]

/-- **Definition (Gödel number).** The code of a finite sequence `(a₁, …, a_k)` is
`⟨a₁, …, a_k⟩ = p₁^{a₁+1} p₂^{a₂+1} ⋯ p_k^{a_k+1}`, and `⟨⟩ = 1`. Each symbol `s` gets a number
`#s`. The Gödel number of a string `s₁ ⋯ s_k` of symbols is `⟨#s₁, …, #s_k⟩`.

In Lean: the numbering `#` of the symbols is a parameter `num`, and a string is a list of
symbols. The code of a sequence is `incSeqCode`. -/
@[book "def:inc-godel-number"]
noncomputable def incGodelNumber {S : Type u} (num : S → ℕ) (s : List S) : ℕ :=
  incSeqCode (s.map num)

/-- **Proposition (The coding is injective).** If `⟨a₁, …, a_k⟩ = ⟨b₁, …, b_m⟩`, then `k = m`
and `aᵢ = bᵢ` for each `i`. Different strings have different Gödel numbers. In particular
different terms have different Gödel numbers.

In Lean: the first part says that `incSeqCode` is injective on lists. The exponent of the `i`-th
prime in the code is `aᵢ + 1`, read off with `Nat.factorization`. For the second part the numbering
of the symbols is injective. For terms, Mathlib's `Term.listEncode` writes a term as a string of
symbols, and `Term.listEncode_injective` says that it is injective.

Partial: Part 2, which says which numbers are codes of a sequence, is left out. -/
@[book "prop:inc-coding-injective"]
theorem inc_coding_injective :
    Function.Injective incSeqCode ∧
    (∀ {S : Type u} (num : S → ℕ), Function.Injective num →
      Function.Injective (incGodelNumber num)) ∧
    ∀ {L : Language.{u, v}} {α : Type w} (num : α ⊕ (Σ i, L.Functions i) → ℕ),
      Function.Injective num →
      Function.Injective fun t : L.Term α => incGodelNumber num t.listEncode := by
  have h1 : Function.Injective incSeqCode := by
    intro l m h
    refine inc_list_eq_of_getD fun i => ?_
    rw [← incCodeFrom_factorization l 0 i, ← incCodeFrom_factorization m 0 i]
    exact congrArg (fun n => n.factorization (Nat.nth Nat.Prime (0 + i))) h
  have h2 : ∀ {S : Type u} (num : S → ℕ), Function.Injective num →
      Function.Injective (incGodelNumber num) :=
    fun _ hnum => h1.comp (List.map_injective_iff.2 hnum)
  refine ⟨h1, h2, fun num hnum => ?_⟩
  exact (h1.comp (List.map_injective_iff.2 hnum)).comp Term.listEncode_injective

/-! ### Gödel's β function -/

/-- **Definition (Gödel's β function).** `β(c, d, i)` is the remainder of `c` divided by
`1 + (i + 1) d`.

In Lean: Mathlib's `Nat.beta` is the same function of one paired code `n = ⟨c, d⟩`, as
`Nat.beta n i = c % ((i + 1) * d + 1)`. -/
@[book "def:inc-beta"]
def incBeta (c d i : ℕ) : ℕ :=
  c % (1 + (i + 1) * d)

/-- **Theorem (The β lemma).** For each finite sequence `a₀, a₁, …, a_k` of natural numbers
there are `c, d ∈ ℕ` with `β(c, d, i) = aᵢ` for each `i ≤ k`.

In Lean: the sequence is a map `a : ℕ → ℕ` read up to `k`. The numbers `c` and `d` are the two
halves of Mathlib's `Nat.unbeta` of the list, and `Nat.beta_unbeta_coe` gives the values. -/
@[book "thm:inc-beta"]
theorem inc_beta (k : ℕ) (a : ℕ → ℕ) : ∃ c d : ℕ, ∀ i ≤ k, incBeta c d i = a i := by
  refine ⟨(Nat.unbeta (List.ofFn fun i : Fin (k + 1) => a i)).unpair.1,
    (Nat.unbeta (List.ofFn fun i : Fin (k + 1) => a i)).unpair.2, fun i hi => ?_⟩
  have hlen : i < (List.ofFn fun i : Fin (k + 1) => a i).length := by
    rw [List.length_ofFn]
    omega
  have h := Nat.beta_unbeta_coe (List.ofFn fun i : Fin (k + 1) => a i) ⟨i, hlen⟩
  have h2 : (List.ofFn fun i : Fin (k + 1) => a i)[i]'hlen = a i := by
    rw [List.getElem_ofFn]
  rw [incBeta, Nat.add_comm 1]
  exact h.trans h2

end Math3.F2
