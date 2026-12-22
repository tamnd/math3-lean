/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Math3.D5.Ch01Codes
import Math3.D5.Ch02LinearCodes

/-!
# D5 Chapter 4: bounds on codes

This module states and proves results of Chapter 4 of the volume D5.

* `A_q(n, d)`, the largest number of words of length `n` over `q` letters with all distances at
  least `d`.
* The Singleton, Hamming, Plotkin and Gilbert-Varshamov bounds on `A_q(n, d)`, the Singleton
  bound `k + d ≤ n + 1` for linear codes, and maximum distance separable codes.
* The greedy binary code, the curves of the bounds for long codes, and asymptotically good
  families of codes.

Not stated here: the changes of length that relate `A_q(n, d)` for neighbouring `n` and `d`,
the columns of a generator or check matrix of an MDS code, the dual of an MDS code, the binary
MDS codes, Ball's theorem on the length of MDS codes, the Plotkin bound for distance half the
length and for long codes, Varshamov's bound with its algorithm on the columns of a check
matrix, random linear codes, the bounds for long codes with the bound of Elias and Bassalygo
and the bound of McEliece, Rodemich, Rumsey and Welch, the fact that random linear codes are
good, and the fact that the Hamming codes are not good.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset

section Size

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Any two different words of `C` have distance at least `d`. -/
def DistAtLeastBook (C : Finset (Fin n → A)) (d : ℕ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d ≤ hammingDist c c'

variable (A) in
/-- **The largest size of a code.** Let `q ≥ 2` and `1 ≤ d ≤ n`, and let `Q` be an alphabet with
`q` letters. Then `A_q(n, d)` is the largest number of words in a set `C ⊆ Qⁿ` in which any two
different words have distance at least `d`.

In Lean: the alphabet `Q` is a finite type `A` with `q = |A|`, and the conditions on `q` and
`d` are not needed for the definition. -/
@[book "def:cbd-aqnd"]
noncomputable def maxCodeSizeBook (n d : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin n → A))).filter fun C => DistAtLeastBook C d).sup card

theorem card_le_maxCodeSizeBook {C : Finset (Fin n → A)} {d : ℕ} (hC : DistAtLeastBook C d) :
    #C ≤ maxCodeSizeBook A n d := by
  classical
  unfold maxCodeSizeBook
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, hC⟩)

variable (A) in
theorem exists_card_eq_maxCodeSizeBook (n d : ℕ) :
    ∃ C : Finset (Fin n → A), DistAtLeastBook C d ∧ #C = maxCodeSizeBook A n d := by
  classical
  have hne : ((univ : Finset (Finset (Fin n → A))).filter
      fun C => DistAtLeastBook C d).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun c hc => absurd hc (notMem_empty c)⟩⟩
  obtain ⟨C, hC, hsup⟩ := exists_mem_eq_sup _ hne card
  refine ⟨C, (mem_filter.1 hC).2, ?_⟩
  unfold maxCodeSizeBook
  convert hsup.symm

/-- **Singleton bound.** For `1 ≤ d ≤ n` and `q ≥ 2`, `A_q(n, d) ≤ q ^ (n - d + 1)`.

In Lean: the bound holds for every alphabet. The consequence `k + d ≤ n + 1` for linear codes
is `singleton_linear_book`. -/
@[book "thm:cbd-singleton"]
theorem singleton_bound_book {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    maxCodeSizeBook A n d ≤ Fintype.card A ^ (n - d + 1) := by
  obtain ⟨C, hC, hcard⟩ := exists_card_eq_maxCodeSizeBook A n d
  rw [← hcard]
  have hle : n - d + 1 ≤ n := by omega
  let f : (Fin n → A) → (Fin (n - d + 1) → A) := fun c i => c (Fin.castLE hle i)
  have hinj : Set.InjOn f C := by
    intro c hc c' hc' hcc
    by_contra hne
    have h1 := hC c hc c' hc' hne
    have h2 : hammingDist c c' ≤ d - 1 := by
      calc hammingDist c c' = #{i | c i ≠ c' i} := rfl
        _ ≤ #{i : Fin n | n - d + 1 ≤ i.val} := by
          refine card_le_card fun i hi => ?_
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          by_contra hlt
          exact hi (congrFun hcc ⟨i.val, by omega⟩)
        _ ≤ #(Ico (n - d + 1) n) := by
          refine card_le_card_of_injOn (fun i => i.val) ?_ fun i _ j _ h => Fin.ext h
          intro i hi
          simp only [coe_filter, mem_univ, true_and] at hi
          simp only [coe_Ico, Set.mem_Ico]
          exact ⟨hi, i.isLt⟩
        _ = d - 1 := by rw [Nat.card_Ico]; omega
    omega
  calc #C ≤ #(univ : Finset (Fin (n - d + 1) → A)) :=
        card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) hinj
    _ = Fintype.card A ^ (n - d + 1) := by simp

/-- **MDS code.** An `(n, M, d)_q` code with `M = q ^ (n - d + 1)` is a maximum distance
separable code, or MDS code.

In Lean: `d` is the minimum distance `minDistBook C`. That a linear code with `k ≥ 1` is MDS
exactly when `d = n - k + 1` is `isMDSBook_codeWordsBook_iff`. -/
@[book "def:cbd-mds"]
def IsMDSBook (C : Finset (Fin n → A)) : Prop :=
  #C = Fintype.card A ^ (n - minDistBook C + 1)

/-- **Hamming bound.** Let `1 ≤ d ≤ n` and `t = ⌊(d - 1)/2⌋`. Then
`A_q(n, d) V_q(n, t) ≤ qⁿ`. This is the Hamming bound, or sphere packing bound.

In Lean: `V_q(n, t)` is `ballVolumeBook n t q` of Chapter 1, and `d ≤ n` is not needed. -/
@[book "thm:cbd-hamming"]
theorem hamming_bound_book {d : ℕ} (hd : 1 ≤ d) :
    maxCodeSizeBook A n d * ballVolumeBook n ((d - 1) / 2) (Fintype.card A) ≤
      Fintype.card A ^ n := by
  obtain ⟨C, hC, hcard⟩ := exists_card_eq_maxCodeSizeBook A n d
  set t := (d - 1) / 2
  have hdisj : (C : Set (Fin n → A)).PairwiseDisjoint fun c => ballBook c t := by
    intro c hc c' hc' hne
    refine disjoint_left.2 fun y hy hy' => ?_
    simp only [ballBook, mem_filter, mem_univ, true_and] at hy hy'
    have h1 := hC c hc c' hc' hne
    have h2 := hammingDist_triangle c y c'
    rw [hammingDist_comm y c'] at h2
    omega
  have hball : ∀ c : Fin n → A, #(ballBook c t) = ballVolumeBook n t (Fintype.card A) :=
    fun c => (chan_ball_volume_book c t).2.2
  calc maxCodeSizeBook A n d * ballVolumeBook n t (Fintype.card A)
      = #(C.biUnion fun c => ballBook c t) := by
        rw [card_biUnion hdisj, sum_congr rfl fun c _ => hball c, sum_const, smul_eq_mul, hcard]
    _ ≤ #(univ : Finset (Fin n → A)) := card_le_card (subset_univ _)
    _ = Fintype.card A ^ n := by simp

/-- **Plotkin bound.** Let `C` be a set of `M ≥ 1` words of length `n` over an alphabet with `q`
letters. Suppose that any two different words of `C` have distance at least `d`, and that
`d > θ n`, where `θ = 1 - 1/q`. Then `M ≤ ⌊d / (d - θ n)⌋`. -/
@[book "thm:cbd-plotkin"]
theorem plotkin_bound_book {C : Finset (Fin n → A)} (hne : C.Nonempty) {d : ℕ}
    (hC : DistAtLeastBook C d)
    (hd : (1 - 1 / (Fintype.card A : ℝ)) * n < d) :
    #C ≤ ⌊(d : ℝ) / (d - (1 - 1 / (Fintype.card A : ℝ)) * n)⌋₊ := by
  set θ : ℝ := 1 - 1 / (Fintype.card A : ℝ) with hθ
  set M : ℝ := (#C : ℝ) with hM
  -- the distance as a sum over the coordinates
  have hdist : ∀ x y : Fin n → A,
      (hammingDist x y : ℝ) = ∑ i, if x i ≠ y i then (1 : ℝ) else 0 := by
    intro x y
    exact natCast_card_filter _ _
  -- the count in one coordinate
  have hcoord : ∀ i : Fin n,
      ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then (1 : ℝ) else 0) ≤ θ * M ^ 2 := by
    intro i
    obtain ⟨x₀, hx₀⟩ := hne
    have hq : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x₀ i⟩)
    set m : A → ℝ := fun a => (#{x ∈ C | x i = a} : ℝ) with hm
    have hsum : ∑ a, m a = M := by
      rw [hM, card_eq_sum_card_fiberwise (f := fun x : Fin n → A => x i) (t := univ)
        (by intro x _; exact mem_coe.2 (mem_univ _))]
      push_cast
      rfl
    have heq : ∑ x ∈ C, ∑ y ∈ C, (if x i = y i then (1 : ℝ) else 0) = ∑ a, m a ^ 2 := by
      have h1 : ∀ x ∈ C, ∑ y ∈ C, (if x i = y i then (1 : ℝ) else 0) = m (x i) := by
        intro x _
        rw [hm]
        simp only
        rw [natCast_card_filter]
        exact sum_congr rfl fun y _ => by simp only [eq_comm]
      rw [sum_congr rfl h1, ← sum_fiberwise_of_maps_to (g := fun x : Fin n → A => x i)
        (t := univ) (by intro x _; exact mem_univ _)]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul, sq]
    have hsplit : ∀ x y : Fin n → A, (if x i ≠ y i then (1 : ℝ) else 0) =
        1 - if x i = y i then (1 : ℝ) else 0 := by
      intro x y
      by_cases h : x i = y i <;> simp [h]
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := m)
    rw [hsum, card_univ] at hcs
    simp_rw [hsplit, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, heq, ← hM]
    rw [hθ, sub_mul, one_mul, sq M]
    have : M * M / (Fintype.card A : ℝ) ≤ ∑ a, m a ^ 2 := by
      rw [div_le_iff₀ hq, ← sq]
      linarith
    rw [one_div, mul_comm _ (M * M), ← div_eq_mul_inv]
    linarith
  -- double counting
  have hupper : ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) ≤ n * (θ * M ^ 2) := by
    simp_rw [hdist]
    have e : ∀ x ∈ C, ∑ y ∈ C, ∑ i : Fin n, (if x i ≠ y i then (1 : ℝ) else 0) =
        ∑ i : Fin n, ∑ y ∈ C, (if x i ≠ y i then (1 : ℝ) else 0) := fun x _ => sum_comm
    rw [sum_congr rfl e, sum_comm]
    refine (sum_le_sum fun i _ => hcoord i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlower : M * (M - 1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) := by
    have h1 : ∀ x ∈ C, (M - 1) * d ≤ ∑ y ∈ C, (hammingDist x y : ℝ) := by
      intro x hx
      rw [← sum_erase_add C _ hx, hammingDist_self, Nat.cast_zero, add_zero]
      calc (M - 1) * d = ∑ _y ∈ C.erase x, (d : ℝ) := by
            rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, hM,
              Nat.cast_sub (card_pos.2 ⟨x, hx⟩), Nat.cast_one]
        _ ≤ ∑ y ∈ C.erase x, (hammingDist x y : ℝ) := by
            refine sum_le_sum fun y hy => ?_
            obtain ⟨hyx, hy⟩ := mem_erase.1 hy
            exact_mod_cast hC x hx y hy (Ne.symm hyx)
    calc M * (M - 1) * d = ∑ _x ∈ C, (M - 1) * (d : ℝ) := by
          rw [sum_const, nsmul_eq_mul, ← hM, mul_assoc]
      _ ≤ _ := sum_le_sum h1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (card_pos.2 hne)
  have hgap : (0 : ℝ) < d - θ * n := by linarith
  have h3 : (M - 1) * d ≤ θ * n * M := by nlinarith
  apply Nat.le_floor
  rw [← hM, le_div_iff₀ hgap]
  linarith

/-- **Gilbert-Varshamov bound.** For `1 ≤ d ≤ n` and `q ≥ 2`, `A_q(n, d) ≥ qⁿ / V_q(n, d - 1)`.

In Lean: the bound is stated without division, as `qⁿ ≤ A_q(n, d) V_q(n, d - 1)`, and
`V_q(n, d - 1)` is `ballVolumeBook n (d - 1) q` of Chapter 1. The conditions on `d`, `n` and
`q` are not needed. -/
@[book "thm:cbd-gv"]
theorem gv_bound_book (d : ℕ) :
    Fintype.card A ^ n ≤ maxCodeSizeBook A n d * ballVolumeBook n (d - 1) (Fintype.card A) := by
  obtain ⟨C, hC, hcard⟩ := exists_card_eq_maxCodeSizeBook A n d
  have hcover : ∀ y : Fin n → A, ∃ c ∈ C, hammingDist c y ≤ d - 1 := by
    intro y
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    have hy : y ∉ C := fun hy => by simpa using hno y hy
    have hins : DistAtLeastBook (insert y C) d := by
      intro c hc c' hc' hne
      rw [mem_insert] at hc hc'
      rcases hc with h1 | h1 <;> rcases hc' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · subst h1
        rw [hammingDist_comm]
        have := hno c' h2
        omega
      · subst h2
        have := hno c h1
        omega
      · exact hC c h1 c' h2 hne
    have := card_le_maxCodeSizeBook hins
    rw [card_insert_of_notMem hy, hcard] at this
    omega
  have hsub : (univ : Finset (Fin n → A)) ⊆ C.biUnion fun c => ballBook c (d - 1) := by
    intro y _
    obtain ⟨c, hc, hcy⟩ := hcover y
    exact mem_biUnion.2 ⟨c, hc, by simp [ballBook, hcy]⟩
  calc Fintype.card A ^ n = #(univ : Finset (Fin n → A)) := by simp
    _ ≤ #(C.biUnion fun c => ballBook c (d - 1)) := card_le_card hsub
    _ ≤ ∑ c ∈ C, #(ballBook c (d - 1)) := card_biUnion_le
    _ = maxCodeSizeBook A n d * ballVolumeBook n (d - 1) (Fintype.card A) := by
        rw [sum_congr rfl fun c _ => (chan_ball_volume_book c (d - 1)).2.2, sum_const,
          smul_eq_mul, hcard]

end Size

section Linear

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [DecidableEq F] in
/-- A linear code over `F` of dimension `k` has `qᵏ` words. -/
theorem card_codeWordsBook (C : Submodule F (Fin n → F)) :
    #(codeWordsBook C) = Fintype.card F ^ Module.finrank F C := by
  classical
  rw [← Module.card_eq_pow_finrank (K := F) (V := C)]
  convert (Fintype.card_of_subtype (codeWordsBook C) fun x => mem_codeWordsBook).symm

/-- A linear code of dimension `k ≥ 1` has minimum distance `d` with `1 ≤ d ≤ n`, and any two
different words have distance at least `d`. -/
theorem minDistBook_codeWordsBook (C : Submodule F (Fin n → F))
    (hk : 1 ≤ Module.finrank F C) :
    1 ≤ minDistBook (codeWordsBook C) ∧ minDistBook (codeWordsBook C) ≤ n ∧
      DistAtLeastBook (codeWordsBook C) (minDistBook (codeWordsBook C)) := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < Module.finrank F C)
  have h0 : (0 : Fin n → F) ∈ codeWordsBook C := mem_codeWordsBook.2 C.zero_mem
  have hv' : (v : Fin n → F) ∈ codeWordsBook C := mem_codeWordsBook.2 v.2
  have hne : (0 : Fin n → F) ≠ v := fun h => hv (Subtype.ext h.symm)
  have hle := minDistBook_le h0 hv' hne
  refine ⟨?_, ?_, fun c hc c' hc' h => minDistBook_le hc hc' h⟩
  · have hmem := Nat.sInf_mem (s := {d | ∃ c ∈ codeWordsBook C, ∃ c' ∈ codeWordsBook C,
      c ≠ c' ∧ hammingDist c c' = d}) ⟨_, 0, h0, v, hv', hne, rfl⟩
    obtain ⟨c, -, c', -, hcc, hd⟩ := hmem
    rw [minDistBook, ← hd]
    exact hammingDist_pos.2 hcc
  · exact hle.trans (hammingDist_le_card_fintype.trans (Fintype.card_fin n).le)

/-- **Singleton bound, for linear codes.** Every `[n, k, d]_q` code with `k ≥ 1` has
`k + d ≤ n + 1`.

In Lean: the code is a subspace `C` of `Fⁿ` with `k = dim C ≥ 1`, and `d` is
`minDistBook` of its words. -/
@[book "thm:cbd-singleton"]
theorem singleton_linear_book (C : Submodule F (Fin n → F)) (hk : 1 ≤ Module.finrank F C) :
    Module.finrank F C + minDistBook (codeWordsBook C) ≤ n + 1 := by
  obtain ⟨hd1, hdn, hdist⟩ := minDistBook_codeWordsBook C hk
  have h := (card_le_maxCodeSizeBook hdist).trans (singleton_bound_book hd1 hdn)
  rw [card_codeWordsBook] at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  by_contra hlt
  have := pow_lt_pow_right₀ hq (by omega : n - minDistBook (codeWordsBook C) + 1 <
    Module.finrank F C)
  omega

/-- A linear `[n, k, d]_q` code with `k ≥ 1` is MDS exactly when `d = n - k + 1`. -/
theorem isMDSBook_codeWordsBook_iff (C : Submodule F (Fin n → F))
    (hk : 1 ≤ Module.finrank F C) :
    IsMDSBook (codeWordsBook C) ↔ minDistBook (codeWordsBook C) = n - Module.finrank F C + 1 := by
  obtain ⟨hd1, hdn, -⟩ := minDistBook_codeWordsBook C hk
  have hS := singleton_linear_book C hk
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [IsMDSBook, card_codeWordsBook]
  constructor
  · intro h
    have := Nat.pow_right_injective hq h
    omega
  · intro h
    congr 1
    omega

end Linear

section Greedy

/-- The binary word of length `n` that writes `x` in base two, with bit `i` at position `i`. -/
def wordOfNatBook (n x : ℕ) : Fin n → ZMod 2 := fun i => if x.testBit i.val then 1 else 0

/-- One step of the greedy code: keep `x` when it has distance at least `d` from all kept
words. -/
def lexicodeStepBook (n d : ℕ) (C : List (Fin n → ZMod 2)) (x : ℕ) :
    List (Fin n → ZMod 2) :=
  if C.all fun c => decide (d ≤ hammingDist (wordOfNatBook n x) c) then
    C ++ [wordOfNatBook n x]
  else C

/-- **Greedy code.** Input: `n ≥ 1` and `1 ≤ d ≤ n`. Output: a binary code of length `n` with
all distances at least `d`. Let `C` be the empty list. For `x = 0, 1, …, 2ⁿ - 1`, read as words
of length `n` in base two: if `d(x, c) ≥ d` for all `c` in `C`, add `x` to `C`. Return `C`. -/
@[book "alg:cbd-lexicode"]
def lexicodeBook (n d : ℕ) : List (Fin n → ZMod 2) :=
  (List.range (2 ^ n)).foldl (lexicodeStepBook n d) []

theorem pairwise_foldl_lexicodeStepBook (n d : ℕ) (l : List ℕ) :
    ∀ C : List (Fin n → ZMod 2), C.Pairwise (fun c c' => d ≤ hammingDist c c') →
      (l.foldl (lexicodeStepBook n d) C).Pairwise fun c c' => d ≤ hammingDist c c' := by
  induction l with
  | nil => exact fun C hC => hC
  | cons x l ih =>
    intro C hC
    apply ih
    unfold lexicodeStepBook
    split_ifs with h
    · rw [List.pairwise_append]
      refine ⟨hC, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      have := (List.all_eq_true.1 h) a ha
      rw [hammingDist_comm]
      simpa using this
    · exact hC

/-- The greedy code has all distances at least `d`: any two words at different places of the
list have distance at least `d`. -/
@[book "alg:cbd-lexicode"]
theorem lexicodeBook_spec (n d : ℕ) :
    (lexicodeBook n d).Pairwise fun c c' => d ≤ hammingDist c c' :=
  pairwise_foldl_lexicodeStepBook n d _ [] List.Pairwise.nil

end Greedy

section Asymptotic

/-- The values that `boundCurvesBook` returns: the lower bound and the upper bounds for
`α_q(δ)`. The last one is present only for `q = 2`. -/
structure BoundCurvesBook where
  /-- The Gilbert-Varshamov lower bound `1 - h_q(δ)`. -/
  gv : ℝ
  /-- The Singleton bound `1 - δ`. -/
  singleton : ℝ
  /-- The Hamming bound `1 - h_q(δ/2)`. -/
  hamming : ℝ
  /-- The Plotkin bound `1 - δ/θ`. -/
  plotkin : ℝ
  /-- The Elias-Bassalygo bound `1 - h_q(θ - √(θ (θ - δ)))`. -/
  elias : ℝ
  /-- For `q = 2`, the bound `h(1/2 - √(δ (1 - δ)))` of McEliece, Rodemich, Rumsey and
  Welch. -/
  mrrw : Option ℝ

/-- **The curves of the bounds.** Input: `q ≥ 2` and `0 < δ < θ`. Output: the lower bound and
the upper bounds for `α_q(δ)`. Compute `h_q(x)`, with the value 0 for the terms `0 log_q 0`.
Return `1 - h_q(δ)` as the lower bound. Return `1 - δ`, `1 - h_q(δ/2)`, `1 - δ/θ`,
`1 - h_q(θ - √(θ (θ - δ)))` and, for `q = 2`, `h(1/2 - √(δ (1 - δ)))` as upper bounds.

In Lean: `h_q` is `qEntropyBook q` and `h` is `binEntropyBook` of Chapter 1, where
`Real.logb` gives `0 log_q 0 = 0`. The conditions on `q` and `δ` are not checked. -/
@[book "alg:cbd-curves"]
noncomputable def boundCurvesBook (q : ℕ) (δ : ℝ) : BoundCurvesBook :=
  let θ : ℝ := 1 - 1 / (q : ℝ)
  { gv := 1 - qEntropyBook q δ
    singleton := 1 - δ
    hamming := 1 - qEntropyBook q (δ / 2)
    plotkin := 1 - δ / θ
    elias := 1 - qEntropyBook q (θ - Real.sqrt (θ * (θ - δ)))
    mrrw := if q = 2 then some (binEntropyBook (1 / 2 - Real.sqrt (δ * (1 - δ)))) else none }

/-- **Asymptotically good family.** Let `C_1, C_2, …` be codes over one fixed alphabet, whose
lengths tend to infinity. They form an asymptotically good family of codes if there are numbers
`R_0 > 0` and `δ_0 > 0` such that every `C_i` has rate at least `R_0` and relative distance at
least `δ_0`.

In Lean: the family is indexed by `ℕ`, `C i` has length `len i`, and the condition that the
lengths tend to infinity is part of the definition. -/
@[book "def:cbd-asymptotically-good"]
def IsAsymptoticallyGoodBook {A : Type*} [Fintype A] [DecidableEq A] (len : ℕ → ℕ)
    (C : ∀ i, Finset (Fin (len i) → A)) : Prop :=
  Filter.Tendsto len Filter.atTop Filter.atTop ∧
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i, R₀ ≤ rateBook (C i) ∧ δ₀ ≤ relDistBook (C i)

end Asymptotic

end Math3.D5
