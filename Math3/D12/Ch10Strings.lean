/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.GetD
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Math3.Core

/-!
# D12 Chapter 10: string matching

This module states and proves results of Chapter 10 of the volume D12.

* Fingerprints of words, and the bound on false matches of the method of Rabin and Karp.
* Borders, the chain of borders, and the prefix function.
* Periods, periods and borders, and the theorem of Fine and Wilf from Mathlib.
* Suffix arrays and the lcp array.

Not stated here: the naive matcher on a random text, the expected number of false matches,
the linear time of the prefix function, the matcher of Knuth, Morris and Pratt, the doubling
of prefix lengths, the search in a suffix array, the algorithm of Kasai, and the count of
distinct factors.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D12

open Finset
open scoped List

/-! ### Fingerprints -/

/-- Let `q` be a prime larger than every letter, and let `b ∈ {0, ..., q - 1}`. The
**fingerprint** of a word `x = x_0 ⋯ x_{m-1}` is
`h_b(x) = (∑_{j=0}^{m-1} x_j b^{m-1-j}) mod q`.

In Lean: the letters are natural numbers. -/
@[book "def:str-fingerprint"]
def strFingerprint (q b : ℕ) (x : List ℕ) : ℕ :=
  (∑ j ∈ range x.length, x.getD j 0 * b ^ (x.length - 1 - j)) % q

open Polynomial in
/-- Let `q` be a prime larger than every letter, and let `b` be uniform on `{0, ..., q - 1}`.

1. For two different words `x` and `y` of length `m`, the probability that
   `h_b(x) = h_b(y)` is at most `(m - 1)/q`.
2. The expected number of false matches of the algorithm of Rabin and Karp is at most
   `(n - m + 1)(m - 1)/q`, and its expected number of comparisons is at most
   `m k + (n - m + 1)(m - 1)m/q`, where `k` is the number of occurrences.

In Lean: part 1, as a count. At most `m - 1` of the `q` values of `b` give `h_b(x) = h_b(y)`.

Partial: Part 2, on the expected number of false matches, is left out. -/
@[book "thm:str-rabin-karp"]
theorem str_rabin_karp {q : ℕ} [Fact q.Prime] {x y : List ℕ} (hlen : x.length = y.length)
    (hx : ∀ a ∈ x, a < q) (hy : ∀ a ∈ y, a < q) (hne : x ≠ y) :
    #((range q).filter fun b => strFingerprint q b x = strFingerprint q b y) ≤
      x.length - 1 := by
  set m := x.length
  let c : ℕ → ZMod q := fun j => (x.getD j 0 : ZMod q) - (y.getD j 0 : ZMod q)
  let P : (ZMod q)[X] := ∑ j ∈ range m, C (c j) * X ^ (m - 1 - j)
  -- a position where the words differ
  obtain ⟨j₀, hj₀, hdiff⟩ : ∃ j < m, x.getD j 0 ≠ y.getD j 0 := by
    by_contra hall
    push Not at hall
    apply hne
    apply List.ext_getElem hlen
    intro j h1 h2
    have := hall j h1
    rwa [List.getD_eq_getElem (hn := h1), List.getD_eq_getElem (hn := h2)] at this
  have hc₀ : c j₀ ≠ 0 := by
    intro h
    apply hdiff
    have h' : ((x.getD j₀ 0 : ℕ) : ZMod q) = (y.getD j₀ 0 : ℕ) := sub_eq_zero.1 h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    have hxq : x.getD j₀ 0 < q := by
      rw [List.getD_eq_getElem (hn := hj₀)]
      exact hx _ (List.getElem_mem _)
    have hyq : y.getD j₀ 0 < q := by
      rw [List.getD_eq_getElem (hn := hlen ▸ hj₀)]
      exact hy _ (List.getElem_mem _)
    rwa [Nat.mod_eq_of_lt hxq, Nat.mod_eq_of_lt hyq] at h'
  have hcoeff : P.coeff (m - 1 - j₀) = c j₀ := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_range.2 hj₀)]
    · simp
    · intro j hj hne'
      have hj' := Finset.mem_range.1 hj
      have : m - 1 - j₀ ≠ m - 1 - j := by omega
      simp [this]
  have hP : P ≠ 0 := by
    intro h
    apply hc₀
    rw [← hcoeff, h, coeff_zero]
  have hdeg : P.natDegree ≤ m - 1 :=
    natDegree_sum_le_of_forall_le (s := range m) _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have heval : ∀ b : ℕ, ((∑ j ∈ range m, x.getD j 0 * b ^ (m - 1 - j) : ℕ) : ZMod q) =
      ((∑ j ∈ range m, y.getD j 0 * b ^ (m - 1 - j) : ℕ) : ZMod q) →
      P.eval (b : ZMod q) = 0 := by
    intro b hb
    push_cast at hb
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c, sub_mul,
      Finset.sum_sub_distrib]
    rw [hb, sub_self]
  calc #((range q).filter fun b => strFingerprint q b x = strFingerprint q b y)
      ≤ #P.roots.toFinset := by
        apply Finset.card_le_card_of_injOn (fun b : ℕ => (b : ZMod q))
        · intro b hb
          obtain ⟨-, hfb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
          apply heval
          unfold strFingerprint at hfb
          rw [← hlen] at hfb
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 hfb
        · intro a ha b hb hab
          have ha' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
          have hb' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
          have := (ZMod.natCast_eq_natCast_iff' a b q).1 hab
          rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ m - 1 := hdeg

/-! ### Borders and the prefix function -/

section Borders

variable {α : Type*}

/-- A **border** of a word `w` is a word that is a proper prefix of `w` and also a suffix
of `w`. -/
@[book "def:str-border"]
def StrIsBorder (u w : List α) : Prop := u <+: w ∧ u <:+ w ∧ u.length < w.length

instance [DecidableEq α] (u w : List α) : Decidable (StrIsBorder u w) := by
  unfold StrIsBorder
  infer_instance

variable [DecidableEq α]

/-- The length of the longest border of `w`, or `0` if `w` is empty. -/
def strBorderLen (w : List α) : ℕ :=
  Nat.findGreatest (fun k => StrIsBorder (w.take k) w) w.length

/-- The longest border `β(w)` of a word `w`; it is `ε` when `w` is empty. -/
def strLongestBorder (w : List α) : List α := w.take (strBorderLen w)

theorem strLongestBorder_isBorder {w : List α} (hw : w ≠ []) :
    StrIsBorder (strLongestBorder w) w := by
  have h0 : StrIsBorder (w.take 0) w := by
    refine ⟨by simp, by simp, ?_⟩
    simpa [List.length_pos_iff] using hw
  exact Nat.findGreatest_spec (P := fun k => StrIsBorder (w.take k) w) (Nat.zero_le _) h0

theorem strLongestBorder_nil : strLongestBorder ([] : List α) = [] := by
  simp [strLongestBorder]

theorem str_border_le {u w : List α} (h : StrIsBorder u w) : u.length ≤ strBorderLen w := by
  have hu : u = w.take u.length := List.prefix_iff_eq_take.1 h.1
  apply Nat.le_findGreatest h.2.2.le
  rw [← hu]
  exact h

/-- The borders of a nonempty word `w` are `β(w)` and the borders of `β(w)`. -/
theorem str_border_step {u w : List α} (hw : w ≠ []) :
    StrIsBorder u w ↔ u = strLongestBorder w ∨ StrIsBorder u (strLongestBorder w) := by
  have hb := strLongestBorder_isBorder hw
  constructor
  · intro h
    have hle := str_border_le h
    have hbl : (strLongestBorder w).length = strBorderLen w := by
      rw [strLongestBorder, List.length_take]
      have := hb.2.2
      rw [strLongestBorder, List.length_take] at this
      omega
    rcases hle.lt_or_eq with hlt | heq
    · right
      refine ⟨List.prefix_of_prefix_length_le h.1 hb.1 (by omega),
        List.suffix_of_suffix_length_le h.2.1 hb.2.1 (by omega), by omega⟩
    · left
      rw [List.prefix_iff_eq_take.1 h.1, heq]
      rfl
  · rintro (rfl | h)
    · exact hb
    · exact ⟨h.1.trans hb.1, h.2.1.trans hb.2.1, h.2.2.trans hb.2.2⟩

/-- For a nonempty word `w` let `β(w)` be its longest border. The borders of `w` are exactly
the words `β(w)`, `β(β(w))`, ..., down to `ε`.

In Lean: `u` is a border of a nonempty word `w` exactly when `u = β^i(w)` for some `i ≥ 1`. -/
@[book "prop:str-border-chain"]
theorem str_border_chain (w : List α) (hw : w ≠ []) (u : List α) :
    StrIsBorder u w ↔ ∃ i, 1 ≤ i ∧ u = strLongestBorder^[i] w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w u with
  | _ n ih =>
    have hb := strLongestBorder_isBorder hw
    have hlt : (strLongestBorder w).length < n := hn ▸ hb.2.2
    rw [str_border_step hw]
    constructor
    · rintro (rfl | h)
      · exact ⟨1, le_rfl, rfl⟩
      · have hne : strLongestBorder w ≠ [] := by
          intro h0
          have := h.2.2
          rw [h0, List.length_nil] at this
          omega
        obtain ⟨i, hi, rfl⟩ := (ih _ hlt (strLongestBorder w) hne u rfl).1 h
        exact ⟨i + 1, by omega, by rw [Function.iterate_succ_apply]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      rcases j.eq_zero_or_pos with rfl | hj
      · left
        rfl
      · by_cases hne : strLongestBorder w = []
        · have hnil : ∀ k, strLongestBorder^[k] ([] : List α) = [] := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply, strLongestBorder_nil, ihk]
          left
          rw [hne, hnil j]
        · right
          exact (ih _ hlt (strLongestBorder w) hne _ rfl).2 ⟨j, hj, rfl⟩

/-- The **prefix function** of a pattern `p` of length `m` is the function `π` on
`{1, ..., m}` such that `π(q)` is the length of the longest border of the prefix `p[0:q]`. -/
@[book "def:str-prefix-function"]
def strPrefixFn (p : List α) (q : ℕ) : ℕ := strBorderLen (p.take q)

end Borders

/-! ### Periods -/

section Periods

variable {α : Type*}

/-- Let `w` be a word of length `n`, and let `p ≥ 1`. Then `p` is a **period** of `w` if
`w_i = w_{i+p}` for all `i` with `0 ≤ i < n - p`. -/
@[book "def:str-period"]
def StrIsPeriod (w : List α) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∀ i < w.length - p, w[i]? = w[i + p]?

theorem strIsPeriod_iff (w : List α) (p : ℕ) :
    StrIsPeriod w p ↔ 1 ≤ p ∧ w.HasPeriod p := by
  rw [List.hasPeriod_iff_getElem?]
  rfl

/-- Let `w` be a word of length `n`, and let `1 ≤ p ≤ n`. Then `p` is a period of `w` exactly
when `w[p:]` is a border of `w`, that is, when `w` has a border of length `n - p`. So the
periods of `w` up to `n` are the numbers `n - k` for `k ∈ π^*(n)`, where `π` is the prefix
function of `w`, and the least period is `n - π(n)`.

In Lean: the first sentence.

Partial: The second sentence, on the list of all periods from the prefix function and the least
period, is left out. -/
@[book "prop:str-period-border"]
theorem str_period_border (w : List α) (p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ w.length) :
    StrIsPeriod w p ↔ StrIsBorder (w.drop p) w := by
  have hsuf : w.drop p <:+ w := List.drop_suffix p w
  have hlen : (w.drop p).length < w.length := by
    rw [List.length_drop]
    omega
  unfold StrIsPeriod StrIsBorder
  simp only [hp, true_and, hsuf, hlen, and_true]
  rw [List.prefix_iff_eq_take, List.length_drop]
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, List.getElem?_take]
    by_cases hi : i < w.length - p
    · simp only [hi, ↓reduceIte]
      rw [h i hi, add_comm]
    · simp only [hi, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)
  · intro h i hi
    have := congrArg (·[i]?) h
    simp only [List.getElem?_drop, List.getElem?_take, hi, ↓reduceIte] at this
    rw [← this, add_comm]

/-- Let `w` be a word of length `n` with the periods `p` and `q`. If
`n ≥ p + q - gcd(p, q)`, then `gcd(p, q)` is a period of `w`.

In Lean: from Mathlib's `List.HasPeriod.gcd`. -/
@[book "thm:str-fine-wilf"]
theorem str_fine_wilf {w : List α} {p q : ℕ} (hp : StrIsPeriod w p) (hq : StrIsPeriod w q)
    (hn : p + q - p.gcd q ≤ w.length) : StrIsPeriod w (p.gcd q) := by
  rw [strIsPeriod_iff] at hp hq ⊢
  exact ⟨Nat.gcd_pos_of_pos_left _ hp.1, List.HasPeriod.gcd hp.2 hq.2 hn⟩

end Periods

/-! ### Suffix arrays -/

section SuffixArrays

variable {α : Type*}

/-- Let `s` be a word of length `n`. The **suffix array** of `s` is the permutation `sa` of
`{0, ..., n - 1}` such that `s[sa[0]:] < s[sa[1]:] < ... < s[sa[n-1]:]`. Its inverse is the
rank: `rank[i] = r` when `sa[r] = i`.

In Lean: the order of words is the lexicographic order of lists, and the rank is `sa.symm`. -/
@[book "def:str-suffix-array"]
def StrIsSuffixArray [LT α] (s : List α) (sa : Fin s.length ≃ Fin s.length) : Prop :=
  ∀ r r' : Fin s.length, r < r' → s.drop (sa r) < s.drop (sa r')

/-- The length of the longest common prefix of two words. -/
def strLcp [DecidableEq α] : List α → List α → ℕ
  | a :: u, b :: v => if a = b then strLcp u v + 1 else 0
  | _, _ => 0

/-- Let `sa` be the suffix array of a word `s` of length `n`. The **lcp array** of `s` is
given by `lcp[0] = 0` and `lcp[i] = lcp(s[sa[i-1]:], s[sa[i]:])` for `1 ≤ i < n`. -/
@[book "def:str-lcp"]
def strLcpArray [DecidableEq α] (s : List α) (sa : Fin s.length ≃ Fin s.length) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i < s.length then
    strLcp (s.drop (sa ⟨i - 1, by omega⟩)) (s.drop (sa ⟨i, h.2⟩))
  else 0

end SuffixArrays

end Math3.D12
