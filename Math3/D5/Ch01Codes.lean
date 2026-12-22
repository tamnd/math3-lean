/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# D5 Chapter 1: codes and the channel

This module states and proves results of Chapter 1 of the volume D5.

* The Hamming distance on the words `Fin n → A` is a metric, and over an additive group it is
  the weight of the difference. The weight is `hammingNorm` of Mathlib.
* The Hamming ball, the number of words in it, and the loop of the book that computes this
  number.
* Block codes, the minimum distance, the rate and the relative distance, nearest codeword
  decoding with the scan of the book, and the counts of errors and erasures that a code with a
  given minimum distance detects or corrects.
* The binary symmetric and erasure channels by their transition weights, and the fact that on
  the binary symmetric channel with `p < 1/2` maximum likelihood decoding is nearest codeword
  decoding.
* The binary and `q`-ary entropy functions and the shape of `h_q` on `[0, 1 - 1/q]`.

Not stated here: the algorithm that simulates the binary symmetric channel, the error
probability of the repetition code under majority decoding, the estimates of the volume of a
Hamming ball by the entropy function, the coding theorem of Shannon for the binary symmetric
channel, and its converse.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset

section Distance

variable {A : Type*} [DecidableEq A] {n : ℕ}

/-- **The Hamming distance is a metric.** For all words `x, y, z ∈ A^n`:

1. `d(x, y) ≥ 0`, and `d(x, y) = 0` exactly when `x = y`;
2. `d(x, y) = d(y, x)`;
3. `d(x, z) ≤ d(x, y) + d(y, z)`.

The distance `d` is `hammingDist` of Mathlib. -/
@[book "prop:chan-metric"]
theorem chan_metric_book (x y z : Fin n → A) :
    (0 ≤ hammingDist x y ∧ (hammingDist x y = 0 ↔ x = y)) ∧
      hammingDist x y = hammingDist y x ∧
      hammingDist x z ≤ hammingDist x y + hammingDist y z :=
  ⟨⟨hammingDist_nonneg, hammingDist_eq_zero⟩, hammingDist_comm x y, hammingDist_triangle x y z⟩

/-- **Hamming weight.** Let `F` be a field. The Hamming weight `wt(x)` of a vector `x ∈ F^n` is
the number of its nonzero coordinates: `wt(x) = |{i : x_i ≠ 0}|`.

In Lean: `F` may be any type with a zero; the weight is `hammingNorm` of Mathlib. -/
@[book "def:chan-weight"]
abbrev wtBook {F : Type*} [Zero F] [DecidableEq F] (x : Fin n → F) : ℕ :=
  hammingNorm x

/-- **Distance is the weight of the difference.** Let `F` be a field and `x, y ∈ F^n`. Then
`d(x, y) = wt(x - y)`. In particular `d(x + z, y + z) = d(x, y)` for every `z ∈ F^n`.

In Lean: `F` may be any additive commutative group. -/
@[book "prop:chan-weight-distance"]
theorem chan_weight_distance_book {F : Type*} [AddCommGroup F] [DecidableEq F]
    (x y z : Fin n → F) :
    hammingDist x y = wtBook (x - y) ∧ hammingDist (x + z) (y + z) = hammingDist x y := by
  have h : ∀ u v : Fin n → F, hammingDist u v = hammingNorm (u - v) := by
    intro u v
    unfold hammingDist hammingNorm
    congr 1
    exact filter_congr fun i _ => by rw [Pi.sub_apply, sub_ne_zero]
  refine ⟨h x y, ?_⟩
  rw [h, h, add_sub_add_right_eq_sub]

end Distance

section Ball

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- **Hamming ball.** Let `x ∈ A^n` and let `r ≥ 0` be an integer. The Hamming ball of radius
`r` around `x` is `B(x, r) = {y ∈ A^n : d(x, y) ≤ r}`. -/
@[book "def:chan-ball"]
def ballBook (x : Fin n → A) (r : ℕ) : Finset (Fin n → A) :=
  univ.filter fun y => hammingDist x y ≤ r

/-- The words that differ from `x` exactly on the positions of `S`: at each position of `S`
there are `q - 1` letters to choose, and elsewhere one. -/
theorem card_diffSet_eq_book (x : Fin n → A) (S : Finset (Fin n)) :
    #(univ.filter fun y : Fin n → A => (univ.filter fun i => x i ≠ y i) = S) =
      (Fintype.card A - 1) ^ #S := by
  have h : (univ.filter fun y : Fin n → A => (univ.filter fun i => x i ≠ y i) = S) =
      Fintype.piFinset (fun i => if i ∈ S then univ.erase (x i) else {x i}) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases h : x i = y i
      · simp [h]
      · simp [h, Ne.symm h]
    · intro hy
      ext i
      have := hy i
      simp only [mem_filter, mem_univ, true_and]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, mem_erase, mem_univ, and_true] at this
        exact ⟨fun _ => hi, fun _ => Ne.symm this⟩
      · simp only [hi, ↓reduceIte, mem_singleton] at this
        simp [hi, this]
  have hc : ∀ i, #(if i ∈ S then univ.erase (x i) else ({x i} : Finset A)) =
      if i ∈ S then Fintype.card A - 1 else 1 := by
    intro i
    split_ifs <;> simp [card_erase_of_mem]
  rw [h, Fintype.card_piFinset]
  simp_rw [hc]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The number of words at distance exactly `i` from `x` is `C(n, i) (q - 1)^i`. -/
theorem card_sphere_book (x : Fin n → A) (i : ℕ) :
    #(univ.filter fun y : Fin n → A => hammingDist x y = i) =
      n.choose i * (Fintype.card A - 1) ^ i := by
  rw [card_eq_sum_card_fiberwise (f := fun y : Fin n → A => univ.filter fun j => x j ≠ y j)
    (t := powersetCard i univ)]
  · rw [sum_congr rfl (g := fun _ => (Fintype.card A - 1) ^ i)]
    · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    · intro S hS
      rw [mem_powersetCard] at hS
      rw [filter_filter, ← hS.2, ← card_diffSet_eq_book x S]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        unfold hammingDist
        rw [h]
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_powersetCard] at hy ⊢
    exact ⟨subset_univ _, hy⟩

/-- The state of the loop of the book after `i` rounds: the sum `v` so far and the next term
`t`. -/
def ballStepBook (n q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 => ((ballStepBook n q i).1 + (ballStepBook n q i).2,
      (ballStepBook n q i).2 * (n - i) * (q - 1) / (i + 1))

/-- **The volume of a Hamming ball.**

1. let `v = 0` and `t = 1`
2. for `i = 0, 1, …, r`
3. | let `v ← v + t`
4. | let `t ← t (n - i)(q - 1)/(i + 1)`
5. return `v`

In Lean: the loop is `ballStepBook`, and the division in step 4 is the division of natural
numbers, which is exact here (`ballVolumeBook_eq`). -/
@[book "alg:chan-ball"]
def ballVolumeBook (n r q : ℕ) : ℕ :=
  (ballStepBook n q (r + 1)).1

theorem ballStepBook_eq (n q i : ℕ) :
    ballStepBook n q i =
      (∑ j ∈ range i, n.choose j * (q - 1) ^ j, n.choose i * (q - 1) ^ i) := by
  induction i with
  | zero => simp [ballStepBook]
  | succ i ih =>
    rw [ballStepBook, ih]
    refine Prod.ext ?_ ?_
    · rw [sum_range_succ]
    · have h := Nat.choose_succ_right_eq n i
      have e : n.choose i * (q - 1) ^ i * (n - i) * (q - 1) =
          n.choose (i + 1) * (q - 1) ^ (i + 1) * (i + 1) := by
        rw [pow_succ, show n.choose (i + 1) * ((q - 1) ^ i * (q - 1)) * (i + 1) =
          n.choose (i + 1) * (i + 1) * ((q - 1) ^ i * (q - 1)) by ring, h]
        ring
      change n.choose i * (q - 1) ^ i * (n - i) * (q - 1) / (i + 1) = _
      rw [e]
      exact Nat.mul_div_cancel _ (Nat.succ_pos i)

/-- The loop of the book returns `V_q(n, r) = ∑_{i ≤ r} C(n, i) (q - 1)^i`. -/
theorem ballVolumeBook_eq (n r q : ℕ) :
    ballVolumeBook n r q = ∑ i ∈ range (r + 1), n.choose i * (q - 1) ^ i := by
  rw [ballVolumeBook, ballStepBook_eq]

/-- **The volume of a Hamming ball.** Let `A` be an alphabet with `q` letters, `x ∈ A^n` and
`0 ≤ r ≤ n`. The number of words at distance exactly `i` from `x` is `C(n, i) (q - 1)^i`, so
`|B(x, r)| = V_q(n, r) = ∑_{i=0}^{r} C(n, i) (q - 1)^i`.

In Lean: the count holds for every `r`; the last part also says that the loop of the book
(`ballVolumeBook`) returns this number. -/
@[book "thm:chan-ball-volume"]
theorem chan_ball_volume_book (x : Fin n → A) (r : ℕ) :
    (∀ i, #(univ.filter fun y : Fin n → A => hammingDist x y = i) =
      n.choose i * (Fintype.card A - 1) ^ i) ∧
      #(ballBook x r) = ∑ i ∈ range (r + 1), n.choose i * (Fintype.card A - 1) ^ i ∧
      #(ballBook x r) = ballVolumeBook n r (Fintype.card A) := by
  have hb : #(ballBook x r) = ∑ i ∈ range (r + 1), n.choose i * (Fintype.card A - 1) ^ i := by
    rw [ballBook, card_eq_sum_card_fiberwise (f := hammingDist x) (t := range (r + 1))]
    · refine sum_congr rfl fun i hi => ?_
      rw [← card_sphere_book x i, filter_filter]
      rw [mem_range] at hi
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by omega, h⟩
    · intro y hy
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_range] at hy ⊢
      omega
  exact ⟨card_sphere_book x, hb, by rw [hb, ballVolumeBook_eq]⟩

end Ball

section Codes

variable {A : Type*} [DecidableEq A] {n : ℕ}

/-- **Block code.** Let `A` be an alphabet with `q ≥ 2` letters and let `n ≥ 1`. A block code of
length `n` over `A` is a nonempty subset `C ⊆ A^n`. Its elements are the codewords. We call `C`
binary when `q = 2` and a `q`-ary code in general.

In Lean: the conditions `q ≥ 2` and `n ≥ 1` are not part of the type. Most statements below
take a code as a `Finset` of words. -/
@[book "def:chan-block-code"]
abbrev BlockCodeBook (A : Type*) (n : ℕ) : Type _ :=
  {C : Finset (Fin n → A) // C.Nonempty}

/-- **Minimum distance.** The minimum distance of a code `C` with at least two codewords is
`d(C) = min {d(c, c') : c, c' ∈ C, c ≠ c'}`. A code of length `n` with `M` codewords and minimum
distance `d` over `q` letters is an `(n, M, d)_q` code, or an `(n, M, d)` code when `q = 2`.

In Lean: the minimum is an infimum of natural numbers, so it is `0` for a code with fewer than
two codewords. The notation `(n, M, d)_q` is not defined. -/
@[book "def:chan-min-distance"]
noncomputable def minDistBook (C : Finset (Fin n → A)) : ℕ :=
  sInf {d | ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ hammingDist c c' = d}

theorem minDistBook_le {C : Finset (Fin n → A)} {c c' : Fin n → A} (hc : c ∈ C) (hc' : c' ∈ C)
    (h : c ≠ c') : minDistBook C ≤ hammingDist c c' :=
  Nat.sInf_le ⟨c, hc, c', hc', h, rfl⟩

/-- **Rate and relative distance.** The rate of a code `C` of length `n` with `M` codewords over
`q` letters is `R = (log_q M)/n`. -/
@[book "def:chan-rate"]
noncomputable def rateBook [Fintype A] (C : Finset (Fin n → A)) : ℝ :=
  Real.logb (Fintype.card A) #C / n

/-- **Rate and relative distance.** The relative distance of a code `C` of length `n` is
`δ = d(C)/n`. -/
@[book "def:chan-rate"]
noncomputable def relDistBook (C : Finset (Fin n → A)) : ℝ :=
  minDistBook C / n

/-- **Nearest codeword decoding.** Let `C ⊆ A^n` be a code. Nearest codeword decoding maps a
received word `y ∈ A^n` to a codeword `c ∈ C` with `d(y, c)` as small as possible. When
codewords tie, the decoder may report a failure or pick one by a fixed rule.

In Lean: the predicate that `c` is a nearest codeword to `y`. The rule for ties belongs to the
decoder, as in `nearestScanBook`. -/
@[book "def:chan-nearest"]
def IsNearestBook (C : Finset (Fin n → A)) (y c : Fin n → A) : Prop :=
  c ∈ C ∧ ∀ c' ∈ C, hammingDist y c ≤ hammingDist y c'

/-- **Nearest codeword decoding by search.**

1. let `b ←` none and `best ← ∞`
2. for each codeword `c_i` of `C`, in order
3. | compute `e = d(c_i, y)`
4. | if `e < best`, let `b ← i`, `best ← e` and mark `b` unique
5. | else if `e = best`, mark `b` not unique
6. return `b` and its mark

In Lean: the codewords are a list, scanned by recursion from its end. A codeword that ties
with the best one found so far takes its place and the mark becomes not unique, so the result
is the first nearest codeword of the list with the mark of the book. The result is the
codeword itself, its distance and the mark, not an index; `none` is the empty list. -/
@[book "alg:chan-nearest"]
def nearestScanBook (y : Fin n → A) : List (Fin n → A) → Option ((Fin n → A) × ℕ × Bool)
  | [] => none
  | c :: cs =>
    match nearestScanBook y cs with
    | none => some (c, hammingDist c y, true)
    | some (b, e, u) =>
      if hammingDist c y < e then some (c, hammingDist c y, true)
      else if hammingDist c y = e then some (c, e, false)
      else some (b, e, u)

/-- The scan returns a nearest codeword of the list, its distance, and the mark `true` exactly
when no other codeword of the list is as near. -/
theorem nearestScanBook_spec (y : Fin n → A) (l : List (Fin n → A)) (hl : l.Nodup) :
    (nearestScanBook y l = none ↔ l = []) ∧
      ∀ b e u, nearestScanBook y l = some (b, e, u) →
        b ∈ l ∧ e = hammingDist b y ∧ (∀ c ∈ l, e ≤ hammingDist c y) ∧
          (u = true ↔ ∀ c ∈ l, hammingDist c y = e → c = b) := by
  induction l with
  | nil => simp [nearestScanBook]
  | cons c cs ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ih1, ih2⟩ := ih hl.2
    have hne : nearestScanBook y (c :: cs) ≠ none := by
      simp only [nearestScanBook]
      split
      · simp
      · split_ifs <;> simp
    refine ⟨⟨fun h => absurd h hne, fun h => by simp at h⟩, ?_⟩
    intro b e u h
    simp only [nearestScanBook] at h
    split at h
    · rename_i hn
      have hcs : cs = [] := ih1.1 hn
      subst hcs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · rename_i b0 e0 u0 hs
      obtain ⟨hb0, he0, hmin, hu0⟩ := ih2 b0 e0 u0 hs
      split_ifs at h with hlt heq
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨List.mem_cons_self, rfl, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.1 hc' with rfl | hc'
          · exact le_rfl
          · exact (hlt.trans_le (hmin c' hc')).le
        · simp only [true_iff]
          intro c' hc' hd
          rcases List.mem_cons.1 hc' with rfl | hc'
          · rfl
          · have := hmin c' hc'
            omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨List.mem_cons_self, heq.symm, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.1 hc' with rfl | hc'
          · exact heq.ge
          · exact heq ▸ hmin c' hc'
        · simp only [Bool.false_eq_true, false_iff, not_forall]
          refine ⟨b0, List.mem_cons_of_mem _ hb0, he0.symm, ?_⟩
          rintro rfl
          exact hl.1 hb0
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨List.mem_cons_of_mem _ hb0, he0, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.1 hc' with rfl | hc'
          · omega
          · exact hmin c' hc'
        · rw [hu0]
          constructor
          · intro H c' hc' hd
            rcases List.mem_cons.1 hc' with rfl | hc'
            · exact absurd hd heq
            · exact H c' hc' hd
          · intro H c' hc' hd
            exact H c' (List.mem_cons_of_mem _ hc') hd

/-- **Detection and correction.** Let `C` be a code with minimum distance `d`.

1. If `d ≥ s + 1`, then `C` detects `s` errors.
2. If `d ≥ 2t + 1`, then nearest codeword decoding corrects `t` errors.

The book says that `C` detects `s` errors if a codeword changed in at least 1 and at most `s`
positions is never a codeword, and that nearest codeword decoding corrects `t` errors if,
whenever `d(y, c) ≤ t` for some `c ∈ C`, the codeword `c` is the only nearest codeword to `y`.
-/
@[book "thm:chan-correct-detect"]
theorem chan_correct_detect_book (C : Finset (Fin n → A)) :
    (∀ s, s + 1 ≤ minDistBook C → ∀ c ∈ C, ∀ y,
      1 ≤ hammingDist c y → hammingDist c y ≤ s → y ∉ C) ∧
    (∀ t, 2 * t + 1 ≤ minDistBook C → ∀ c ∈ C, ∀ y, hammingDist y c ≤ t →
      IsNearestBook C y c ∧ ∀ c', IsNearestBook C y c' → c' = c) := by
  refine ⟨fun s hs c hc y h1 h2 hy => ?_, fun t ht c hc y hy => ?_⟩
  · have hne : c ≠ y := hammingDist_pos.1 h1
    have := minDistBook_le hc hy hne
    omega
  · have key : ∀ c' ∈ C, c' ≠ c → hammingDist y c < hammingDist y c' := by
      intro c' hc' hne
      have h1 := minDistBook_le hc hc' hne.symm
      have h2 := hammingDist_triangle c y c'
      rw [hammingDist_comm c y] at h2
      omega
    refine ⟨⟨hc, fun c' hc' => ?_⟩, fun c' hc' => ?_⟩
    · by_cases h : c' = c
      · rw [h]
      · exact (key c' hc' h).le
    · by_contra hne
      have := key c' hc'.1 hne
      have := hc'.2 c hc
      omega

/-- The number of positions of `S` where `u` and `v` differ. -/
def hammingDistOnBook (S : Finset (Fin n)) (u v : Fin n → A) : ℕ :=
  #(S.filter fun i => u i ≠ v i)

theorem hammingDistOnBook_comm (S : Finset (Fin n)) (u v : Fin n → A) :
    hammingDistOnBook S u v = hammingDistOnBook S v u := by
  unfold hammingDistOnBook
  congr 1
  exact filter_congr fun _ _ => ne_comm

theorem hammingDistOnBook_triangle (S : Finset (Fin n)) (u v w : Fin n → A) :
    hammingDistOnBook S u w ≤ hammingDistOnBook S u v + hammingDistOnBook S v w := by
  unfold hammingDistOnBook
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hi
  rw [mem_union, mem_filter, mem_filter]
  by_cases h : u i = v i
  · exact Or.inr ⟨hi.1, h ▸ hi.2⟩
  · exact Or.inl ⟨hi.1, h⟩

theorem hammingDist_le_on_book (E : Finset (Fin n)) (u v : Fin n → A) :
    hammingDist u v ≤ hammingDistOnBook Eᶜ u v + #E := by
  unfold hammingDist hammingDistOnBook
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ E)
  rw [mem_filter] at hi
  by_cases hE : i ∈ E
  · exact mem_union_right _ hE
  · exact mem_union_left _ (mem_filter.2 ⟨mem_compl.2 hE, hi.2⟩)

/-- **Errors and erasures.** Let `C` have minimum distance `d`. Suppose a codeword `c` is sent,
`e` of its positions are erased, and at most `t` of the other positions are wrong, where
`2t + e ≤ d - 1`. Then `c` is the only codeword nearest to `y` on the positions that are not
erased. In particular `C` corrects `e` erasures when `d ≥ e + 1`.

In Lean: the erased positions are a set `E` with `e` elements, and the received word `y` is a
word of `A^n` whose letters on `E` are ignored. Correcting `e` erasures is stated as: two
codewords that agree off `E` are equal. -/
@[book "prop:chan-erasures"]
theorem chan_erasures_book (C : Finset (Fin n → A)) (E : Finset (Fin n)) :
    (∀ t, 2 * t + #E + 1 ≤ minDistBook C → ∀ c ∈ C, ∀ y, hammingDistOnBook Eᶜ y c ≤ t →
      ∀ c' ∈ C, c' ≠ c → hammingDistOnBook Eᶜ y c < hammingDistOnBook Eᶜ y c') ∧
    (#E + 1 ≤ minDistBook C → ∀ c ∈ C, ∀ c' ∈ C, (∀ i ∉ E, c i = c' i) → c = c') := by
  refine ⟨fun t ht c hc y hy c' hc' hne => ?_, fun hd c hc c' hc' hag => ?_⟩
  · have h1 := minDistBook_le hc hc' hne.symm
    have h2 := hammingDist_le_on_book E c c'
    have h3 := hammingDistOnBook_triangle Eᶜ c y c'
    rw [hammingDistOnBook_comm Eᶜ c y] at h3
    omega
  · by_contra hne
    have h1 := minDistBook_le hc hc' hne
    have h2 := hammingDist_le_on_book E c c'
    have h3 : hammingDistOnBook Eᶜ c c' = 0 := by
      rw [hammingDistOnBook, card_eq_zero, filter_eq_empty_iff]
      intro i hi h
      exact h (hag i (mem_compl.1 hi))
    omega

end Codes

section Channel

variable {n : ℕ}

/-- **Binary symmetric and erasure channels.** Let `0 ≤ p ≤ 1`. The binary symmetric channel
with crossover probability `p` takes a word `x ∈ {0, 1}^n` and returns `y = x + z`. The noise
`z ∈ F_2^n` is drawn from the product of `n` copies of the space `{0, 1}` in which 1 has the
weight `p` and 0 has the weight `1 - p`.

In Lean: the channel is given by its transition weight `P(y | x)`, the weight of the noise
`z = y - x` in the product: a factor `1 - p` where `y_i = x_i` and `p` where they differ. The
product probability space itself is not built. -/
@[book "def:chan-bsc"]
noncomputable def bscProbBook (p : ℝ) (x y : Fin n → ZMod 2) : ℝ :=
  ∏ i, if y i = x i then 1 - p else p

/-- **Binary symmetric and erasure channels.** The binary erasure channel with erasure
probability `p` replaces each bit of `x` by `?` with probability `p`, independently.

In Lean: the channel is given by its transition weight `P(y | x)`; the output letter `none`
is `?`. The product probability space itself is not built. -/
@[book "def:chan-bsc"]
noncomputable def becProbBook (p : ℝ) (x : Fin n → ZMod 2) (y : Fin n → Option (ZMod 2)) :
    ℝ :=
  ∏ i, if y i = none then p else if y i = some (x i) then 1 - p else 0

theorem bscProbBook_eq (p : ℝ) (x y : Fin n → ZMod 2) :
    bscProbBook p x y = p ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y) := by
  have h1 : #(univ.filter fun i => ¬ y i = x i) = hammingDist x y := by
    unfold hammingDist
    congr 1
    exact filter_congr fun _ _ => ne_comm
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => y i = x i)
  rw [card_univ, Fintype.card_fin, h1] at h2
  rw [bscProbBook, prod_ite, prod_const, prod_const, h1, mul_comm,
    show #(univ.filter fun i => y i = x i) = n - hammingDist x y by omega]

/-- **Maximum likelihood is nearest codeword.** On the binary symmetric channel with
`0 < p < 1/2`, a codeword maximizes `P(y | c)` exactly when it minimizes `d(y, c)`. So maximum
likelihood decoding is nearest codeword decoding. -/
@[book "prop:chan-ml-nearest"]
theorem chan_ml_nearest_book (p : ℝ) (hp0 : 0 < p) (hp : p < 1 / 2)
    (C : Finset (Fin n → ZMod 2)) (y c : Fin n → ZMod 2) (hc : c ∈ C) :
    (∀ c' ∈ C, bscProbBook p c' y ≤ bscProbBook p c y) ↔ IsNearestBook C y c := by
  have hq : 0 < 1 - p := by linarith
  have hr0 : 0 < p / (1 - p) := div_pos hp0 hq
  have hr1 : p / (1 - p) < 1 := (div_lt_one hq).2 (by linarith)
  have hf : StrictAnti fun d : ℕ => (1 - p) ^ n * (p / (1 - p)) ^ d := fun a b hab =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hr0 hr1 hab) (pow_pos hq n)
  have he : ∀ a : Fin n → ZMod 2,
      bscProbBook p a y = (1 - p) ^ n * (p / (1 - p)) ^ hammingDist a y := by
    intro a
    have hle : hammingDist a y ≤ n := by
      simpa using hammingDist_le_card_fintype (x := a) (y := y)
    have hs : (1 - p) ^ n = (1 - p) ^ hammingDist a y * (1 - p) ^ (n - hammingDist a y) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [bscProbBook_eq, div_pow, hs]
    field_simp
  have key : ∀ a, bscProbBook p a y ≤ bscProbBook p c y ↔
      hammingDist y c ≤ hammingDist y a := by
    intro a
    rw [he, he, hammingDist_comm y c, hammingDist_comm y a]
    exact hf.le_iff_ge
  simp only [IsNearestBook, key]
  exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩

end Channel

section Entropy

/-- **Entropy functions.** The binary entropy function is
`h(x) = -x log_2 x - (1 - x) log_2 (1 - x)` for `0 ≤ x ≤ 1`, with `0 log_2 0 = 0`.

In Lean: the formula is taken for every real `x`. `Real.logb` is `0` at `0`, which gives the
convention `0 log_2 0 = 0`. -/
@[book "def:chan-entropy"]
noncomputable def binEntropyBook (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- **Entropy functions.** For an integer `q ≥ 2`, the `q`-ary entropy function is
`h_q(x) = x log_q (q - 1) - x log_q x - (1 - x) log_q (1 - x)` for `0 ≤ x ≤ 1`.

In Lean: the formula is taken for every natural `q` and every real `x`. -/
@[book "def:chan-entropy"]
noncomputable def qEntropyBook (q : ℕ) (x : ℝ) : ℝ :=
  x * Real.logb q ((q : ℝ) - 1) - x * Real.logb q x - (1 - x) * Real.logb q (1 - x)

/-- `h_q` is the entropy `Real.qaryEntropy` of Mathlib, which uses the natural logarithm,
divided by `log q`. -/
theorem qEntropyBook_eq (q : ℕ) (x : ℝ) :
    qEntropyBook q x = Real.qaryEntropy q x / Real.log q := by
  simp only [qEntropyBook, Real.qaryEntropy, Real.binEntropy, Real.logb, Real.log_inv]
  push_cast
  ring

/-- **The shape of `h_q`.** The function `h_q` is continuous on `[0, 1]`, with `h_q(0) = 0` and
`h_q(1 - 1/q) = 1`. It is strictly increasing on `[0, 1 - 1/q]`, so it maps this interval one to
one onto `[0, 1]`.

In Lean: `q ≥ 2` is a hypothesis, as in the definition of `h_q`. -/
@[book "prop:chan-entropy-increasing"]
theorem chan_entropy_increasing_book (q : ℕ) (hq : 2 ≤ q) :
    ContinuousOn (qEntropyBook q) (Set.Icc 0 1) ∧ qEntropyBook q 0 = 0 ∧
      qEntropyBook q (1 - 1 / (q : ℝ)) = 1 ∧
      StrictMonoOn (qEntropyBook q) (Set.Icc 0 (1 - 1 / (q : ℝ))) ∧
      Set.BijOn (qEntropyBook q) (Set.Icc 0 (1 - 1 / (q : ℝ))) (Set.Icc 0 1) := by
  have hq1 : (1 : ℝ) < q := Nat.one_lt_cast.2 (by omega)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hqm : (q : ℝ) - 1 ≠ 0 := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq1
  have hfun : qEntropyBook q = fun x => Real.qaryEntropy q x / Real.log q :=
    funext (qEntropyBook_eq q)
  have hcont : Continuous (qEntropyBook q) := by
    rw [hfun]
    exact Real.qaryEntropy_continuous.div_const _
  have h0 : qEntropyBook q 0 = 0 := by
    rw [qEntropyBook_eq, Real.qaryEntropy_zero, zero_div]
  have hv : qEntropyBook q (1 - 1 / (q : ℝ)) = 1 := by
    have e1 : (1 : ℝ) - (1 - 1 / q) = 1 / q := by ring
    have e2 : (1 : ℝ) - 1 / q = (q - 1) / q := by field_simp
    rw [qEntropyBook, e1, e2, Real.logb_div hqm hq0, Real.logb_div one_ne_zero hq0,
      Real.logb_self_eq_one hq1, Real.logb_one]
    linear_combination div_self hq0
  have hmono : StrictMonoOn (qEntropyBook q) (Set.Icc 0 (1 - 1 / (q : ℝ))) := by
    rw [hfun]
    exact fun a ha b hb hab =>
      div_lt_div_of_pos_right (Real.qaryEntropy_strictMonoOn hq ha hb hab) hlog
  have h01 : (0 : ℝ) ≤ 1 - 1 / q := by
    have : (1 : ℝ) / q ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hq1.le
    linarith
  refine ⟨hcont.continuousOn, h0, hv, hmono, ⟨fun x hx => ?_, hmono.injOn, ?_⟩⟩
  · have hm := hmono.monotoneOn
    exact ⟨h0 ▸ hm (Set.left_mem_Icc.2 h01) hx hx.1,
      hv ▸ hm hx (Set.right_mem_Icc.2 h01) hx.2⟩
  · have := intermediate_value_Icc h01 hcont.continuousOn
    rwa [h0, hv] at this

end Entropy

end Math3.D5
