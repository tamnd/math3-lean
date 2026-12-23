/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.D5.Ch02LinearCodes

/-!
# D5 Chapter 3: Hamming and Golay codes

This module states and proves results of Chapter 3 of the volume D5.

* Perfect codes.
* Hamming codes by their check matrices, and the decoding of one error by the syndrome.
* Extended, punctured and shortened codes; the weights and the minimum distance of an extended
  binary code; simplex codes.
* The binary Golay codes `G_24` and `G_23` from the matrix `B` of squares modulo 11, the
  algorithm that writes the rows of the generator matrix, and the self-duality of `G_24` with all
  weights divisible by 4.
* The ternary Golay codes `G_12` and `G_11` from the matrix `S` of signs modulo 5, and the
  self-duality of `G_12` with all weights divisible by 3.
* The minimum distances of `G_24`, `G_23`, `G_12` and `G_11`: `G_24` has no word of weight 4, and
  `G_23` and `G_11` are perfect.

Not stated here: that Hamming codes are perfect and the decoding algorithm written as a list of
steps, the rules that relate the dimension and the minimum distance of modified codes, the
weights of simplex codes, the computation of the weight distributions, and the classification of
the perfect codes.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset Matrix Module

section Perfect

variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- **Perfect code.** Let `A` be an alphabet with `q` letters and let `0 ≤ t ≤ n`. A block code
`C ⊆ A^n` is a perfect code with radius `t` when every word of `A^n` lies in the ball `B(c, t)`
of exactly one codeword `c`.

In Lean: the code is a `Finset` of words and the bound `t ≤ n` is not required. -/
@[book "def:hgol-perfect"]
def IsPerfectBook (C : Finset (Fin n → A)) (t : ℕ) : Prop :=
  ∀ y : Fin n → A, ∃! c, c ∈ C ∧ y ∈ ballBook c t

end Perfect

variable {F : Type*} [Field F]

section Hamming

variable {r n : ℕ}

/-- **Hamming code.** Let `r ≥ 2`, and let `H` be an `r × n` matrix whose columns are one vector
from each class of proportional nonzero vectors of `F_q^r`, with `n = (q^r - 1)/(q - 1)`.

In Lean: the predicate on `H`. Its columns are nonzero, no column is a multiple of another
column, and every nonzero vector of `F^r` is a multiple of a column. The field may be any field;
the value of `n` and the bound `r ≥ 2` are not part of the predicate. -/
@[book "def:hgol-hamming"]
def IsHammingMatrixBook (H : Matrix (Fin r) (Fin n) F) : Prop :=
  (∀ j, H.col j ≠ 0) ∧ (∀ j j' (a : F), H.col j = a • H.col j' → j = j') ∧
    ∀ v : Fin r → F, v ≠ 0 → ∃ j, ∃ a : F, v = a • H.col j

/-- **Hamming code.** The code `{x ∈ F_q^n : H xᵀ = 0}` is the Hamming code `Ham(r, q)` of
redundancy `r` over `F_q`.

In Lean: the kernel of any matrix `H`; it is a Hamming code when `IsHammingMatrixBook H`. -/
@[book "def:hgol-hamming"]
def hammingCodeBook (H : Matrix (Fin r) (Fin n) F) : Submodule F (Fin n → F) :=
  LinearMap.ker H.mulVecLin

theorem mem_hammingCodeBook {H : Matrix (Fin r) (Fin n) F} {x : Fin n → F} :
    x ∈ hammingCodeBook H ↔ H *ᵥ x = 0 := by
  rw [hammingCodeBook, LinearMap.mem_ker, mulVecLin_apply]

theorem hammingNorm_single_le_book [DecidableEq F] (j : Fin n) (a : F) :
    hammingNorm (Pi.single j a : Fin n → F) ≤ 1 := by
  unfold hammingNorm
  calc #(univ.filter fun i => (Pi.single j a : Fin n → F) i ≠ 0)
      ≤ #({j} : Finset (Fin n)) := by
        refine card_le_card fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and] at hi
        rw [mem_singleton]
        by_contra h
        exact hi (by simp [h])
    _ = 1 := card_singleton j

theorem eq_single_of_hammingNorm_le_one_book [DecidableEq F] (v : Fin n → F)
    (hv : hammingNorm v ≤ 1) (hv0 : v ≠ 0) : ∃ j, v = Pi.single j (v j) := by
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.2 hv0
  unfold hammingNorm at hv hpos
  obtain ⟨j, hj⟩ := card_eq_one.1 (show #(univ.filter fun i => v i ≠ 0) = 1 by omega)
  refine ⟨j, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Pi.single_eq_of_ne hij]
    by_contra h
    have : i ∈ univ.filter fun i => v i ≠ 0 := by simp [h]
    rw [hj, mem_singleton] at this
    exact hij this

/-- **Decoding a Hamming code.** Let `H` be the check matrix of `Ham(r, q)` with the columns
`h_1, …, h_n`. Let `y ∈ F_q^n` have the syndrome `s = H yᵀ`.

1. If `s = 0`, then `y` is a codeword.
2. If `s ≠ 0`, then there is exactly one position `j` and one `a ∈ F_q` with `a ≠ 0` and
   `s = a h_j`. The word `y - a e_j` is the only codeword at distance at most 1 from `y`.

In Lean: the second part is split in two. The pair `(j, a)` is unique, and for this pair the
word `y - a e_j` is a codeword at distance at most 1 from `y` and the only such codeword. -/
@[book "prop:hgol-hamming-decode"]
theorem hgol_hamming_decode_book [DecidableEq F] (H : Matrix (Fin r) (Fin n) F)
    (hH : IsHammingMatrixBook H) (y : Fin n → F) :
    (H *ᵥ y = 0 → y ∈ hammingCodeBook H) ∧
      (H *ᵥ y ≠ 0 → ∃! p : Fin n × F, p.2 ≠ 0 ∧ H *ᵥ y = p.2 • H.col p.1) ∧
      ∀ j a, a ≠ 0 → H *ᵥ y = a • H.col j →
        y - Pi.single j a ∈ hammingCodeBook H ∧ hammingDist y (y - Pi.single j a) ≤ 1 ∧
          ∀ c ∈ hammingCodeBook H, hammingDist y c ≤ 1 → c = y - Pi.single j a := by
  have huniq : ∀ j j' (a a' : F), a ≠ 0 → a' ≠ 0 → a • H.col j = a' • H.col j' →
      j = j' ∧ a = a' := by
    intro j j' a a' ha _ h
    have hjj : j = j' := hH.2.1 j j' (a⁻¹ * a') (by
      rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul])
    subst hjj
    refine ⟨rfl, ?_⟩
    have h0 : (a - a') • H.col j = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 (hH.1 j)
  have hsingle : ∀ j (a : F), H *ᵥ Pi.single j a = a • H.col j := by
    intro j a
    funext i
    simp [mulVec, dotProduct_single, Matrix.col, mul_comm]
  refine ⟨fun h => mem_hammingCodeBook.2 h, fun hs0 => ?_, fun j a ha hs => ?_⟩
  · obtain ⟨j, a, hs⟩ := hH.2.2 _ hs0
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hs
      exact hs0 hs
    refine ⟨(j, a), ⟨ha, hs⟩, ?_⟩
    rintro ⟨j', a'⟩ ⟨ha', hs'⟩
    obtain ⟨h1, h2⟩ := huniq j' j a' a ha' ha (hs'.symm.trans hs)
    rw [h1, h2]
  · refine ⟨?_, ?_, fun c hc hd => ?_⟩
    · rw [mem_hammingCodeBook, mulVec_sub, hsingle, ← hs, sub_self]
    · rw [hammingDist_eq_hammingNorm_sub_book, sub_sub_cancel]
      exact hammingNorm_single_le_book j a
    · have hv : H *ᵥ (y - c) = a • H.col j := by
        rw [mulVec_sub, mem_hammingCodeBook.1 hc, sub_zero, hs]
      have hv0 : y - c ≠ 0 := by
        intro h
        rw [h, mulVec_zero] at hv
        exact (smul_eq_zero.1 hv.symm).elim ha (hH.1 j)
      rw [hammingDist_eq_hammingNorm_sub_book] at hd
      obtain ⟨j', hj'⟩ := eq_single_of_hammingNorm_le_one_book (y - c) hd hv0
      have hvj : (y - c) j' ≠ 0 := fun h => hv0 (by rw [hj', h, Pi.single_zero])
      obtain ⟨rfl, h2⟩ := huniq j' j _ a hvj ha (by rw [← hsingle, ← hj', hv])
      rw [h2] at hj'
      rw [← hj', sub_sub_cancel]

end Hamming

section Modify

variable {n : ℕ}

/-- **Extended code.** The extended code of a linear code `C ⊆ F_q^n` is the code of length
`n + 1`, `Ĉ = {(c_1, …, c_n, c_{n+1}) : c ∈ C, c_1 + … + c_n + c_{n+1} = 0}`.

In Lean: a word `x` of length `n + 1` lies in `Ĉ` when its first `n` letters form a word of `C`
and the sum of all its letters is `0`. -/
@[book "def:hgol-extended"]
def extendBook (C : Submodule F (Fin n → F)) : Submodule F (Fin (n + 1) → F) where
  carrier := {x | (fun i => x (Fin.castSucc i)) ∈ C ∧ ∑ i, x i = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨C.add_mem hx1 hy1, by simp only [Pi.add_apply, sum_add_distrib, hx2, hy2, add_zero]⟩
  zero_mem' := ⟨C.zero_mem, by simp⟩
  smul_mem' := by
    rintro a x ⟨hx1, hx2⟩
    exact ⟨C.smul_mem a hx1, by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hx2,
      mul_zero]⟩

theorem mem_extendBook {C : Submodule F (Fin n → F)} {x : Fin (n + 1) → F} :
    x ∈ extendBook C ↔ (fun i => x (Fin.castSucc i)) ∈ C ∧ ∑ i, x i = 0 :=
  Iff.rfl

/-- **Punctured code.** Let `n ≥ 2` and `1 ≤ i ≤ n`. The punctured code of `C` at position `i`
consists of the codewords of `C` with the letter at position `i` deleted.

In Lean: `C` is a linear code of length `n + 1`, and the punctured code is the image of `C`
under the linear map that deletes the letter at `i`. -/
@[book "def:hgol-punctured"]
def punctureBook (C : Submodule F (Fin (n + 1) → F)) (i : Fin (n + 1)) :
    Submodule F (Fin n → F) :=
  C.map (LinearMap.funLeft F F i.succAbove)

/-- **Shortened code.** Let `n ≥ 2` and `1 ≤ i ≤ n`. The shortened code of `C` at position `i`
consists of the codewords `c ∈ C` with `c_i = 0`, with the letter at position `i` deleted.

In Lean: `C` is a linear code of length `n + 1`. -/
@[book "def:hgol-shortened"]
def shortenBook (C : Submodule F (Fin (n + 1) → F)) (i : Fin (n + 1)) :
    Submodule F (Fin n → F) :=
  (C ⊓ LinearMap.ker (LinearMap.proj i)).map (LinearMap.funLeft F F i.succAbove)

theorem zmod_two_add_eq_zero_book : ∀ a b : ZMod 2, a + b = 0 → a = b := by
  decide

theorem zmod_two_add_self_book : ∀ a : ZMod 2, a + a = 0 := by
  decide

theorem sum_eq_hammingNorm_zmod_two_book {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    ∑ i, x i = (hammingNorm x : ZMod 2) := by
  unfold hammingNorm
  rw [natCast_card_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases zmod_two_cases_book (x i) with h | h <;> simp [h]

theorem hammingNorm_castSucc_book [DecidableEq F] (x : Fin (n + 1) → F) :
    hammingNorm x =
      hammingNorm (fun i => x (Fin.castSucc i)) + if x (Fin.last n) ≠ 0 then 1 else 0 := by
  unfold hammingNorm
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]

theorem ite_natCast_zmod_two_book (w : ℕ) :
    (if (w : ZMod 2) ≠ 0 then 1 else 0) = w % 2 := by
  split_ifs with h
  · rw [ne_eq, ZMod.natCast_eq_zero_iff] at h
    omega
  · rw [not_not, ZMod.natCast_eq_zero_iff] at h
    omega

theorem sInf_image_mono_book (f : ℕ → ℕ) (hf : Monotone f) (hf0 : f 0 = 0) (W : Set ℕ) :
    sInf (f '' W) = f (sInf W) := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [hf0]
  · apply le_antisymm
    · exact Nat.sInf_le ⟨_, Nat.sInf_mem hW, rfl⟩
    · obtain ⟨w, hw, hfw⟩ := Nat.sInf_mem (hW.image f)
      rw [← hfw]
      exact hf (Nat.sInf_le hw)

/-- **Extending a binary code.** Let `C` be a binary `[n, k, d]` code with `k ≥ 1`. All weights
of `Ĉ` are even. If `d` is odd, then `d̂ = d + 1`. If `d` is even, then `d̂ = d`.

In Lean: the bound `k ≥ 1` is not needed. For `C = {0}` both minimum distances are `0` by the
convention of `minDistBook`. -/
@[book "prop:hgol-extend-odd"]
theorem hgol_extend_odd_book (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∀ x ∈ extendBook C, Even (hammingNorm x)) ∧
      (Odd (minDistBook (codeWordsBook C)) →
        minDistBook (codeWordsBook (extendBook C)) = minDistBook (codeWordsBook C) + 1) ∧
      (Even (minDistBook (codeWordsBook C)) →
        minDistBook (codeWordsBook (extendBook C)) = minDistBook (codeWordsBook C)) := by
  have heven : ∀ x ∈ extendBook C, Even (hammingNorm x) := by
    intro x hx
    rw [Nat.even_iff, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff,
      ← sum_eq_hammingNorm_zmod_two_book]
    exact hx.2
  have hw : ∀ x ∈ extendBook C,
      hammingNorm x = hammingNorm (fun i => x (Fin.castSucc i)) +
        hammingNorm (fun i => x (Fin.castSucc i)) % 2 := by
    intro x hx
    have hl : x (Fin.last n) = ∑ i, x (Fin.castSucc i) := by
      have h := hx.2
      rw [Fin.sum_univ_castSucc, add_comm] at h
      exact zmod_two_add_eq_zero_book _ _ h
    rw [hammingNorm_castSucc_book, hl, sum_eq_hammingNorm_zmod_two_book,
      ite_natCast_zmod_two_book]
  let f : ℕ → ℕ := fun w => w + w % 2
  have hset : {w | ∃ x ∈ extendBook C, x ≠ 0 ∧ hammingNorm x = w} =
      f '' {w | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hx0, rfl⟩
      refine ⟨_, ⟨_, hx.1, fun h => hx0 ?_, rfl⟩, (hw x hx).symm⟩
      have hl : x (Fin.last n) = 0 := by
        have h2 := hx.2
        rw [Fin.sum_univ_castSucc] at h2
        have h3 : ∑ i, x (Fin.castSucc i) = 0 := by
          rw [show (fun i => x (Fin.castSucc i)) = 0 from h] at *
          simp
        rwa [h3, zero_add] at h2
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hl
      · exact congrFun h j
    · rintro ⟨_, ⟨c, hc, hc0, rfl⟩, rfl⟩
      let x : Fin (n + 1) → ZMod 2 := Fin.snoc c (∑ i, c i)
      have hxc : (fun i => x (Fin.castSucc i)) = c := by
        funext i
        simp [x]
      have hx : x ∈ extendBook C := by
        refine ⟨by rw [hxc]; exact hc, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
        exact zmod_two_add_self_book _
      refine ⟨x, hx, fun h => hc0 ?_, ?_⟩
      · rw [← hxc, h]
        rfl
      · rw [hw x hx, hxc]
  have hmin : minDistBook (codeWordsBook (extendBook C)) =
      f (minDistBook (codeWordsBook C)) := by
    rw [lcod_min_weight_book, lcod_min_weight_book, hset]
    exact sInf_image_mono_book f (fun a b h => by simp only [f]; omega) rfl _
  refine ⟨heven, fun hd => ?_, fun hd => ?_⟩
  · rw [hmin]
    simp only [f]
    rw [Nat.odd_iff] at hd
    omega
  · rw [hmin]
    simp only [f]
    rw [Nat.even_iff] at hd
    omega

/-- **Simplex code.** Let `r ≥ 2`. The simplex code of dimension `r` over `F_q` is the dual code
of `Ham(r, q)`.

In Lean: the dual of the kernel of `H`; it is a simplex code when `IsHammingMatrixBook H`. -/
@[book "def:hgol-simplex"]
def simplexBook {r : ℕ} (H : Matrix (Fin r) (Fin n) F) : Submodule F (Fin n → F) :=
  dualBook (hammingCodeBook H)

end Modify

section SelfDual

variable {ι : Type*}

theorem linearIndependent_of_unit_cols_book {k : ℕ} (G : Matrix (Fin k) ι F) (e : Fin k → ι)
    (he : ∀ i i', G i (e i') = if i = i' then 1 else 0) : LinearIndependent F G.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg (e i)
  simpa [Finset.sum_apply, Matrix.row, he] using this

theorem isSelfDual_span_book [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι F)
    (hli : LinearIndependent F G.row) (hGG : G * Gᵀ = 0) (hcard : Fintype.card ι = 2 * k) :
    IsSelfDualBook (Submodule.span F (Set.range G.row)) ∧
      finrank F (Submodule.span F (Set.range G.row)) = k := by
  set C := Submodule.span F (Set.range G.row)
  have hG : IsGeneratorBook G C := ⟨hli, rfl⟩
  have hk : finrank F C = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hcheck := isCheckBook_dual_of_isGeneratorBook hG
  have hle : C ≤ dualBook C := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, hcheck.2.2]
    funext l
    have := congrFun (congrFun hGG l) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.row] using this
  refine ⟨Submodule.eq_of_le_of_finrank_eq hle ?_, hk⟩
  have := finrank_add_finrank_dualBook C
  omega

end SelfDual

section Golay

/-- The set `D = {0} ∪ Q = {0, 1, 3, 4, 5, 9}` of the squares modulo 11. -/
def golayDBook : Finset (ZMod 11) := {0, 1, 3, 4, 5, 9}

/-- **Binary Golay codes.** Let `B` be the `12 × 12` matrix over `F_2` with rows and columns
numbered `0, …, 11` and the entries

* `b_00 = 0`, and `b_0j = b_i0 = 1` for `i, j ≥ 1`;
* `b_ij = 1` for `i, j ≥ 1` exactly when `j - i` modulo 11 lies in `D`.

Here `D = {0} ∪ Q` and `Q = {1, 3, 4, 5, 9}` is the set of the nonzero squares modulo 11. -/
@[book "def:hgol-golay"]
def golayBBook : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 0
    else if i = 0 ∨ j = 0 then 1
    else if ((j : ℕ) : ZMod 11) - ((i : ℕ) : ZMod 11) ∈ golayDBook then 1 else 0

/-- The generator matrix `[I_12 | B]`, with the positions `0, …, 23`. -/
def golayGenBook : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : (j : ℕ) < 12 then (if (j : ℕ) = i then 1 else 0)
    else golayBBook i ⟨j - 12, by have := j.isLt; omega⟩

/-- **Binary Golay codes.** The extended Golay code `G_24` is the binary code with the generator
matrix `[I_12 | B]`.

In Lean: the span of the rows of `golayGenBook`. The rows are linearly independent, as shown in
`hgol_golay_self_dual_book`. -/
@[book "def:hgol-golay"]
def golay24Book : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range golayGenBook.row)

/-- **Binary Golay codes.** The binary Golay code `G_23` is `G_24` punctured at position 24.

In Lean: the positions are numbered from `0`, so position 24 is `Fin.last 23`. -/
@[book "def:hgol-golay"]
def golay23Book : Submodule (ZMod 2) (Fin 23 → ZMod 2) :=
  punctureBook golay24Book (Fin.last 23)

/-- The marks of step 1: `a` is marked when `a = x^2` modulo 11 for some `x = 0, …, 10`. -/
def golaySquareMarkBook (a : ZMod 11) : Bool :=
  (List.range 11).any fun x => ((x : ZMod 11) ^ 2 == a)

/-- **Generator matrix of the extended Golay code.** Output: the rows `g_0, …, g_11` of
`[I_12 | B]`.

1. mark the residues `x^2` modulo 11 for `x = 0, …, 10`
2. for `i = 0, …, 11`
3. | let `g_i` be the unit word with a 1 at position `i + 1`
4. | for `j = 0, …, 11`
5. | | if exactly one of `i`, `j` is 0, put a 1 at position `13 + j` of `g_i`
6. | | if `i, j ≥ 1` and `j - i` modulo 11 is marked, put a 1 at position `13 + j` of `g_i`

In Lean: the positions are numbered from `0`, so the positions `i + 1` and `13 + j` of the book
are `i` and `12 + j`. The value is the row `g_i`; `golayRowsBook_eq` shows that these are the
rows of `golayGenBook`. -/
@[book "alg:hgol-golay"]
def golayRowsBook (i : Fin 12) : Fin 24 → ZMod 2 :=
  (List.finRange 12).foldl
    (fun (g : Fin 24 → ZMod 2) (j : Fin 12) =>
      if ((i : ℕ) = 0 ∧ (j : ℕ) ≠ 0) ∨ ((i : ℕ) ≠ 0 ∧ (j : ℕ) = 0) ∨
          ((i : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 0 ∧
            golaySquareMarkBook (((j : ℕ) : ZMod 11) - ((i : ℕ) : ZMod 11)) = true)
      then Function.update g ⟨12 + j, by have := j.isLt; omega⟩ 1 else g)
    (Pi.single ⟨i, by have := i.isLt; omega⟩ 1)

theorem golayRowsBook_eq : Matrix.of golayRowsBook = golayGenBook := by
  decide +kernel

/-- **The extended Golay code is self-dual.**

1. For each `a ≢ 0` modulo 11 there are exactly 3 pairs `(x, y) ∈ D × D` with `x - y ≡ a`.
2. `B Bᵀ = I_12` over `F_2`.
3. `G_24` is a self-dual `[24, 12]` code, and all its weights are divisible by 4.

In Lean: part 3 states that the rows of `[I_12 | B]` are linearly independent, that `G_24` is
self-dual of dimension 12, and that every codeword has weight divisible by 4. -/
@[book "prop:hgol-golay-self-dual"]
theorem hgol_golay_self_dual_book :
    (∀ a : ZMod 11, a ≠ 0 →
      #((golayDBook ×ˢ golayDBook).filter fun p => p.1 - p.2 = a) = 3) ∧
      golayBBook * golayBBookᵀ = 1 ∧
      (LinearIndependent (ZMod 2) golayGenBook.row ∧ IsSelfDualBook golay24Book ∧
        finrank (ZMod 2) golay24Book = 12 ∧ ∀ c ∈ golay24Book, 4 ∣ hammingNorm c) := by
  have hli : LinearIndependent (ZMod 2) golayGenBook.row :=
    linearIndependent_of_unit_cols_book golayGenBook (Fin.castAdd 12) (by decide +kernel)
  have hGG : golayGenBook * golayGenBookᵀ = 0 := by decide +kernel
  have hsd := isSelfDual_span_book golayGenBook hli hGG (by simp)
  have hrow : ∀ i, 4 ∣ hammingNorm (golayGenBook i) := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, hli, hsd.1, hsd.2, ?_⟩
  exact (lcod_even_weights_book golay24Book hsd.1.le).2 golayGenBook ⟨hli, rfl⟩ hrow

/-- The signs `χ(0) = 0`, `χ(1) = χ(4) = 1` and `χ(2) = χ(3) = -1` of the residues modulo 5,
with values in `F_3`. -/
def ternaryChiBook (a : ZMod 5) : ZMod 3 :=
  if a = 0 then 0 else if a = 1 ∨ a = 4 then 1 else -1

/-- **Ternary Golay codes.** The matrix `S` is the `6 × 6` matrix over `F_3` with rows and
columns numbered `0, …, 5`, with `s_00 = 0`, `s_0j = s_i0 = 1` and `s_ij = χ(j - i)` for
`i, j ≥ 1`. -/
@[book "def:hgol-ternary-golay"]
def ternarySBook : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 0
    else if i = 0 ∨ j = 0 then 1
    else ternaryChiBook (((j : ℕ) : ZMod 5) - ((i : ℕ) : ZMod 5))

/-- The generator matrix `[I_6 | S]`, with the positions `0, …, 11`. -/
def ternaryGenBook : Matrix (Fin 6) (Fin 12) (ZMod 3) :=
  Matrix.of fun i j =>
    if h : (j : ℕ) < 6 then (if (j : ℕ) = i then 1 else 0)
    else ternarySBook i ⟨j - 6, by have := j.isLt; omega⟩

/-- **Ternary Golay codes.** The extended ternary Golay code `G_12` is the code over `F_3` with
the generator matrix `[I_6 | S]`.

In Lean: the span of the rows of `ternaryGenBook`. -/
@[book "def:hgol-ternary-golay"]
def golay12Book : Submodule (ZMod 3) (Fin 12 → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range ternaryGenBook.row)

/-- **Ternary Golay codes.** The ternary Golay code `G_11` is `G_12` punctured at position 12.

In Lean: the positions are numbered from `0`, so position 12 is `Fin.last 11`. -/
@[book "def:hgol-ternary-golay"]
def golay11Book : Submodule (ZMod 3) (Fin 11 → ZMod 3) :=
  punctureBook golay12Book (Fin.last 11)

theorem zmod_three_sq_book : ∀ a : ZMod 3, (if a ≠ 0 then (1 : ZMod 3) else 0) = a * a := by
  decide

theorem natCast_hammingNorm_zmod_three_book {ι : Type*} [Fintype ι] (x : ι → ZMod 3) :
    (hammingNorm x : ZMod 3) = x ⬝ᵥ x := by
  unfold hammingNorm
  rw [natCast_card_filter, dotProduct]
  exact sum_congr rfl fun i _ => zmod_three_sq_book (x i)

/-- **The extended ternary Golay code is self-dual.** The matrix `S` is symmetric, and
`S Sᵀ = -I_6` over `F_3`. The code `G_12` is a self-dual `[12, 6]_3` code, and all its weights
are divisible by 3.

In Lean: the statement also records that the rows of `[I_6 | S]` are linearly independent. -/
@[book "prop:hgol-ternary-self-dual"]
theorem hgol_ternary_self_dual_book :
    ternarySBookᵀ = ternarySBook ∧ ternarySBook * ternarySBookᵀ = -1 ∧
      LinearIndependent (ZMod 3) ternaryGenBook.row ∧ IsSelfDualBook golay12Book ∧
      finrank (ZMod 3) golay12Book = 6 ∧ ∀ c ∈ golay12Book, 3 ∣ hammingNorm c := by
  have hli : LinearIndependent (ZMod 3) ternaryGenBook.row :=
    linearIndependent_of_unit_cols_book ternaryGenBook (Fin.castAdd 6) (by decide +kernel)
  have hGG : ternaryGenBook * ternaryGenBookᵀ = 0 := by decide +kernel
  have hsd := isSelfDual_span_book ternaryGenBook hli hGG (by simp)
  refine ⟨by decide +kernel, by decide +kernel, hli, hsd.1, hsd.2, fun c hc => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, natCast_hammingNorm_zmod_three_book]
  exact hsd.1.le hc c hc

end Golay

section GolayWeights

/-- The binary word of length `n` whose letter at position `i` is the bit `i` of the number
`x`. -/
def bitWordBook (n x : ℕ) : Fin n → ZMod 2 := fun i => if x.testBit i then 1 else 0

theorem bitWordBook_zero (n : ℕ) : bitWordBook n 0 = 0 := by
  ext i
  simp [bitWordBook]

theorem bitWordBook_xor (n x y : ℕ) :
    bitWordBook n (x ^^^ y) = bitWordBook n x + bitWordBook n y := by
  ext i
  simp only [bitWordBook, Nat.testBit_xor, Pi.add_apply]
  cases x.testBit i <;> cases y.testBit i <;> decide

/-- The number of ones among the lowest `n` bits of `x`. -/
def bitWeightBook : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + bitWeightBook n (x / 2)

theorem hammingNorm_bitWordBook (n x : ℕ) :
    hammingNorm (bitWordBook n x) = bitWeightBook n x := by
  induction n generalizing x with
  | zero => simp [hammingNorm, bitWeightBook]
  | succ n ih =>
    rw [bitWeightBook, ← ih]
    unfold hammingNorm
    rw [card_filter, card_filter, Fin.sum_univ_succ]
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [bitWordBook, Nat.testBit_zero, h]
    · refine sum_congr rfl fun i _ => ?_
      simp [bitWordBook, Nat.testBit_succ]

/-- The sum of `g` over the numbers `a ^^^ s`, where `s` runs through the sums without carry of
the sublists of a list. -/
def xorSumBook (g : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], a => g a
  | r :: l, a => xorSumBook g l a + xorSumBook g l (a ^^^ r)

theorem sum_xorSumBook (n : ℕ) (g : (Fin n → ZMod 2) → ℕ) (l : List ℕ) (a : ℕ) :
    ∑ u : Fin l.length → ZMod 2, g (bitWordBook n a + ∑ i, u i • bitWordBook n (l.get i)) =
      xorSumBook (fun x => g (bitWordBook n x)) l a := by
  induction l generalizing a with
  | nil =>
    change ∑ u : Fin 0 → ZMod 2, _ = _
    simp [xorSumBook]
  | cons r l ih =>
    have h (G : (Fin (l.length + 1) → ZMod 2) → ℕ) :
        ∑ u, G u = ∑ c : ZMod 2, ∑ v : Fin l.length → ZMod 2, G (Fin.cons c v) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 2) _ _ fun _ => rfl).symm
    have h2 (f : ZMod 2 → ℕ) : ∑ c, f c = f 0 + f 1 := Fin.sum_univ_two f
    refine (h _).trans ?_
    rw [h2, xorSumBook, ← ih a, ← ih (a ^^^ r)]
    congr 1
    · refine sum_congr rfl fun v _ => ?_
      congr 2
      refine (Fin.sum_univ_succ _).trans ?_
      simp
    · refine sum_congr rfl fun v _ => ?_
      rw [bitWordBook_xor, add_assoc]
      congr 2
      refine (Fin.sum_univ_succ _).trans ?_
      simp

/-- The codewords of the span of linearly independent rows are counted by the coefficients. -/
theorem card_filter_codeWords_span_book [Fintype F] {k n : ℕ}
    (G : Fin k → Fin n → F) (hG : LinearIndependent F G) (P : (Fin n → F) → Prop)
    [DecidablePred P] :
    #((codeWordsBook (Submodule.span F (Set.range G))).filter P) =
      ∑ u : Fin k → F, if P (∑ i, u i • G i) then 1 else 0 := by
  classical
  rw [← card_filter]
  symm
  refine card_bij (fun u _ => ∑ i, u i • G i) ?_ ?_ ?_
  · intro u hu
    rw [mem_filter] at hu ⊢
    exact ⟨mem_codeWordsBook.2 (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), hu.2⟩
  · intro u _ v _ h
    exact hG.fintypeLinearCombination_injective h
  · intro c hc
    rw [mem_filter, mem_codeWordsBook, Submodule.mem_span_range_iff_exists_fun] at hc
    obtain ⟨⟨u, rfl⟩, hP⟩ := hc
    exact ⟨u, by simpa using hP, rfl⟩

/-- The rows of `[I_12 | B]` as numbers in base 2, with the position `0` as the lowest bit. -/
def golayNumBook : List ℕ :=
  [16769025, 4681730, 9359364, 1945608, 3887120, 7770144, 15536192, 14299264, 11825408, 6877696,
    13751296, 10729472]

theorem golayGenBook_eq_bitWord (i : Fin 12) :
    golayGenBook i = bitWordBook 24 (golayNumBook.get i) := by
  have h : golayGenBook = Matrix.of fun i : Fin 12 => bitWordBook 24 (golayNumBook.get i) := by
    decide +kernel
  exact congrFun h i

theorem linearIndependent_golayGenBook : LinearIndependent (ZMod 2) golayGenBook.row :=
  hgol_golay_self_dual_book.2.2.1

/-- The number of the codewords of `G_24` with a property of the weight, as a computation with
the numbers `golayNumBook`. -/
theorem card_golay24_filter_book (P : ℕ → Prop) [DecidablePred P] :
    #((codeWordsBook golay24Book).filter fun c => P (hammingNorm c)) =
      xorSumBook (fun x => if P (bitWeightBook 24 x) then 1 else 0) golayNumBook 0 := by
  have h := card_filter_codeWords_span_book golayGenBook.row linearIndependent_golayGenBook
    fun c => P (hammingNorm c)
  have h2 := sum_xorSumBook 24 (fun c => if P (hammingNorm c) then 1 else 0) golayNumBook 0
  simp only [hammingNorm_bitWordBook, bitWordBook_zero, zero_add] at h2
  rw [← h2]
  refine h.trans (sum_congr rfl fun u _ => ?_)
  have e : ∑ i, u i • golayGenBook.row i =
      ∑ i : Fin 12, u i • bitWordBook 24 (golayNumBook.get i) :=
    sum_congr rfl fun i _ => congrArg (u i • ·) (golayGenBook_eq_bitWord i)
  rw [e]
  rfl

/-- The numbers of the codewords of `G_24` of weight 8, 12, 16 and 24. -/
theorem golay24_counts_book :
    #((codeWordsBook golay24Book).filter fun c => hammingNorm c = 8) = 759 ∧
      #((codeWordsBook golay24Book).filter fun c => hammingNorm c = 12) = 2576 ∧
      #((codeWordsBook golay24Book).filter fun c => hammingNorm c = 16) = 759 ∧
      #((codeWordsBook golay24Book).filter fun c => hammingNorm c = 24) = 1 :=
  ⟨(card_golay24_filter_book (· = 8)).trans (by decide +kernel),
    (card_golay24_filter_book (· = 12)).trans (by decide +kernel),
    (card_golay24_filter_book (· = 16)).trans (by decide +kernel),
    (card_golay24_filter_book (· = 24)).trans (by decide +kernel)⟩

theorem not_of_card_filter_book [Fintype F] [DecidableEq F] {n : ℕ} {C : Submodule F (Fin n → F)}
    {P : ℕ → Prop} [DecidablePred P]
    (h : #((codeWordsBook C).filter fun c => P (hammingNorm c)) = 0) {c : Fin n → F}
    (hc : c ∈ C) : ¬P (hammingNorm c) := by
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact h (mem_codeWordsBook.2 hc)

/-- A property that no codeword of `G_24` has by its weight, as a computation. -/
theorem golay24_forall_book (P : ℕ → Prop) [DecidablePred P]
    (h0 : xorSumBook (fun x => if P (bitWeightBook 24 x) then 1 else 0) golayNumBook 0 = 0)
    {c : Fin 24 → ZMod 2} (hc : c ∈ golay24Book) : ¬P (hammingNorm c) := by
  exact not_of_card_filter_book ((card_golay24_filter_book P).trans h0) hc

/-- The weights of the codewords of `G_24`, by a computation with all 4096 codewords. -/
theorem golay24_weights_book {c : Fin 24 → ZMod 2} (hc : c ∈ golay24Book) :
    hammingNorm c = 0 ∨ hammingNorm c = 8 ∨ hammingNorm c = 12 ∨ hammingNorm c = 16 ∨
      hammingNorm c = 24 := by
  exact not_not.1 (golay24_forall_book
    (fun w => ¬(w = 0 ∨ w = 8 ∨ w = 12 ∨ w = 16 ∨ w = 24)) (by decide +kernel) hc)

/-- **No word of weight 4.** The code `G_24` has no codeword of weight 4. -/
@[book "prop:hgol-no-weight-4"]
theorem hgol_no_weight_four_book : ∀ c ∈ golay24Book, hammingNorm c ≠ 4 := by
  intro c hc h
  have := golay24_weights_book hc
  omega

theorem le_minDistBook_codeWords_book [Fintype F] [DecidableEq F] {n d : ℕ}
    {C : Submodule F (Fin n → F)} (h : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) {c : Fin n → F}
    (hc : c ∈ C) (hw : hammingNorm c = d) (hd : 0 < d) : minDistBook (codeWordsBook C) = d := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hammingNorm_zero] at hw
    omega
  refine le_antisymm ?_ (le_csInf ⟨_, c, mem_codeWordsBook.2 hc, 0,
    mem_codeWordsBook.2 C.zero_mem, hc0, rfl⟩ ?_)
  · refine (minDistBook_le (mem_codeWordsBook.2 hc) (mem_codeWordsBook.2 C.zero_mem) hc0).trans ?_
    rw [hammingDist_zero_right, hw]
  · rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    rw [mem_codeWordsBook] at hx hy
    rw [hammingDist_eq_hammingNorm_sub_book]
    exact h _ (C.sub_mem hx hy) (sub_ne_zero.2 hxy)

theorem eight_le_golay24_book {c : Fin 24 → ZMod 2} (hc : c ∈ golay24Book) (h0 : c ≠ 0) :
    8 ≤ hammingNorm c := by
  have := golay24_weights_book hc
  have := hammingNorm_pos_iff.2 h0
  omega

/-- **The extended Golay code.** `G_24` is a self-dual `[24, 12, 8]` code, and its weights are
among `0, 8, 12, 16, 24`.

In Lean: the minimum distance is the minimum distance of the set of the codewords. -/
@[book "thm:hgol-golay24"]
theorem hgol_golay24_book :
    IsSelfDualBook golay24Book ∧ finrank (ZMod 2) golay24Book = 12 ∧
      minDistBook (codeWordsBook golay24Book) = 8 ∧
      ∀ c ∈ golay24Book, hammingNorm c ∈ ({0, 8, 12, 16, 24} : Finset ℕ) := by
  refine ⟨hgol_golay_self_dual_book.2.2.2.1, hgol_golay_self_dual_book.2.2.2.2.1,
    le_minDistBook_codeWords_book (fun c hc h => eight_le_golay24_book hc h)
      (Submodule.subset_span ⟨11, rfl⟩) (by decide +kernel) (by norm_num), fun c hc => ?_⟩
  simpa using golay24_weights_book hc

/-- Balls that are disjoint and have together as many words as `A^n` form a perfect code. -/
theorem isPerfectBook_of_card {A : Type*} [Fintype A] [DecidableEq A] {n t : ℕ}
    {C : Finset (Fin n → A)} (hd : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * t < hammingDist c c')
    (hcard : #C * ∑ i ∈ range (t + 1), n.choose i * (Fintype.card A - 1) ^ i =
      Fintype.card (Fin n → A)) : IsPerfectBook C t := by
  have hdis : (C : Set (Fin n → A)).PairwiseDisjoint (ballBook · t) := by
    intro c hc c' hc' hne
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    simp only [ballBook, mem_filter, mem_univ, true_and] at hy hy'
    have h1 := hd c hc c' hc' hne
    have h2 := hammingDist_triangle_right c c' y
    omega
  have hU : C.biUnion (ballBook · t) = univ := by
    rw [← card_eq_iff_eq_univ, card_biUnion hdis, ← hcard]
    rw [sum_congr rfl fun c _ => (chan_ball_volume_book c t).2.1, sum_const, smul_eq_mul]
  intro y
  have hy : y ∈ C.biUnion (ballBook · t) := by
    rw [hU]
    exact mem_univ y
  obtain ⟨c, hc, hyc⟩ := mem_biUnion.1 hy
  refine ⟨c, ⟨hc, hyc⟩, fun c' ⟨hc', hyc'⟩ => ?_⟩
  by_contra hne
  exact disjoint_left.1 (hdis hc' hc hne) hyc' hyc

theorem hammingNorm_le_puncture_book [DecidableEq F] {n : ℕ} (x : Fin (n + 1) → F) :
    hammingNorm x ≤ hammingNorm (fun i => x ((Fin.last n).succAbove i)) + 1 := by
  rw [hammingNorm_castSucc_book x]
  simp only [Fin.succAbove_last]
  split_ifs <;> omega

/-- The puncturing map at the last position is injective on a code whose nonzero words have
weight at least 2. -/
theorem finrank_punctureBook_last [DecidableEq F] {n : ℕ} {C : Submodule F (Fin (n + 1) → F)}
    (h : ∀ c ∈ C, c ≠ 0 → 2 ≤ hammingNorm c) :
    finrank F (punctureBook C (Fin.last n)) = finrank F C := by
  rw [punctureBook, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 ?_)
  rintro ⟨x, hx⟩ h0
  have h1 : (fun i => x ((Fin.last n).succAbove i)) = 0 := h0
  have h2 := hammingNorm_le_puncture_book x
  rw [h1, hammingNorm_zero] at h2
  by_contra hne
  have := h x hx fun e => hne (Subtype.ext e)
  omega

/-- A punctured word has the weight of the word or one less. -/
theorem puncture_facts_book [DecidableEq F] {n d : ℕ} {C : Submodule F (Fin (n + 1) → F)}
    (h : ∀ c ∈ C, c ≠ 0 → d + 1 ≤ hammingNorm c) :
    ∀ c ∈ punctureBook C (Fin.last n), c ≠ 0 → d ≤ hammingNorm c := by
  rintro _ ⟨x, hx, rfl⟩ hne
  have h1 : d + 1 ≤ hammingNorm x := h x hx (by rintro rfl; exact hne (map_zero _))
  have h2 := hammingNorm_le_puncture_book x
  have h3 : hammingNorm (LinearMap.funLeft F F (Fin.last n).succAbove x) =
    hammingNorm fun i => x ((Fin.last n).succAbove i) := rfl
  omega

theorem card_codeWords_pow_book [Fintype F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    #(codeWordsBook C) = Fintype.card F ^ finrank F C := by
  classical
  rw [← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card,
    Fintype.card_subtype, codeWordsBook]

/-- A linear code whose words have the weights of a perfect code. -/
theorem isPerfect_codeWords_book [Fintype F] [DecidableEq F] {n t : ℕ}
    {C : Submodule F (Fin n → F)} (h : ∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c)
    (hcard : Fintype.card F ^ finrank F C *
      ∑ i ∈ range (t + 1), n.choose i * (Fintype.card F - 1) ^ i = Fintype.card F ^ n) :
    IsPerfectBook (codeWordsBook C) t := by
  refine isPerfectBook_of_card (fun c hc c' hc' hne => ?_) ?_
  · rw [mem_codeWordsBook] at hc hc'
    rw [hammingDist_eq_hammingNorm_sub_book]
    exact h _ (C.sub_mem hc hc') (sub_ne_zero.2 hne)
  · rw [card_codeWords_pow_book, hcard, Fintype.card_fun, Fintype.card_fin]

/-- **The binary Golay code is perfect.** `G_23` is a `[23, 12, 7]` code, and it is perfect with
radius 3. -/
@[book "thm:hgol-golay23-perfect"]
theorem hgol_golay23_perfect_book :
    finrank (ZMod 2) golay23Book = 12 ∧ minDistBook (codeWordsBook golay23Book) = 7 ∧
      IsPerfectBook (codeWordsBook golay23Book) 3 := by
  have h7 : ∀ c ∈ golay23Book, c ≠ 0 → 7 ≤ hammingNorm c :=
    puncture_facts_book fun c hc h => eight_le_golay24_book hc h
  have hk : finrank (ZMod 2) golay23Book = 12 :=
    (finrank_punctureBook_last fun c hc h => (by norm_num : 2 ≤ 8).trans
      (eight_le_golay24_book hc h)).trans hgol_golay_self_dual_book.2.2.2.2.1
  refine ⟨hk, le_minDistBook_codeWords_book h7
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨11, rfl⟩)) (by decide +kernel)
    (by norm_num), isPerfect_codeWords_book h7 ?_⟩
  rw [hk, ZMod.card]
  decide +kernel

end GolayWeights

section TernaryWeights

/-- The word over `F_3` whose letters are the entries of a list, with zeros after its end. -/
def triWordBook (n : ℕ) (l : List ℕ) : Fin n → ZMod 3 := fun i => ((l.getD i 0 : ℕ) : ZMod 3)

/-- The sum of two lists by entries, without a reduction modulo 3. -/
def addListBook : List ℕ → List ℕ → List ℕ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addListBook l m

theorem getD_addListBook (l m : List ℕ) (i : ℕ) :
    (addListBook l m).getD i 0 = l.getD i 0 + m.getD i 0 := by
  induction l generalizing m i with
  | nil => simp [addListBook]
  | cons a l ih =>
    cases m with
    | nil => simp [addListBook]
    | cons b m =>
      cases i with
      | zero => simp [addListBook]
      | succ i => simpa [addListBook] using ih m i

theorem triWordBook_add (n : ℕ) (l m : List ℕ) :
    triWordBook n (addListBook l m) = triWordBook n l + triWordBook n m := by
  ext1 i
  simp only [triWordBook, getD_addListBook, Nat.cast_add, Pi.add_apply]

/-- The number of the first `n` entries of a list that are not divisible by 3. -/
def triWeightBook : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, a :: l => (if a % 3 = 0 then 0 else 1) + triWeightBook n l

theorem hammingNorm_triWordBook (n : ℕ) (l : List ℕ) :
    hammingNorm (triWordBook n l) = triWeightBook n l := by
  induction n generalizing l with
  | zero => simp [hammingNorm, triWeightBook]
  | succ n ih =>
    cases l with
    | nil => simp [hammingNorm, triWeightBook, triWordBook]
    | cons a l =>
      rw [triWeightBook, ← ih]
      unfold hammingNorm
      rw [card_filter, card_filter, Fin.sum_univ_succ]
      congr 1
      have h : (a : ZMod 3) = 0 ↔ a % 3 = 0 := by
        rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      by_cases h0 : a % 3 = 0
      · simp [triWordBook, h.2 h0, h0]
      · simp [triWordBook, mt h.1 h0, h0]

/-- The sum of `g` over the combinations of a list of rows with the coefficients 0, 1 and 2,
with a start value. -/
def triSumBook (g : List ℕ → ℕ) : List (List ℕ) → List ℕ → ℕ
  | [], a => g a
  | r :: l, a => triSumBook g l a + triSumBook g l (addListBook a r) +
      triSumBook g l (addListBook (addListBook a r) r)

theorem sum_triSumBook (n : ℕ) (g : (Fin n → ZMod 3) → ℕ) (l : List (List ℕ)) (a : List ℕ) :
    ∑ u : Fin l.length → ZMod 3, g (triWordBook n a + ∑ i, u i • triWordBook n (l.get i)) =
      triSumBook (fun x => g (triWordBook n x)) l a := by
  induction l generalizing a with
  | nil =>
    change ∑ u : Fin 0 → ZMod 3, _ = _
    simp [triSumBook]
  | cons r l ih =>
    have h (G : (Fin (l.length + 1) → ZMod 3) → ℕ) :
        ∑ u, G u = ∑ c : ZMod 3, ∑ v : Fin l.length → ZMod 3, G (Fin.cons c v) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => ZMod 3) _ _ fun _ => rfl).symm
    have h2 (f : ZMod 3 → ℕ) : ∑ c, f c = f 0 + f 1 + f 2 := Fin.sum_univ_three f
    refine (h _).trans ?_
    rw [h2, triSumBook, ← ih a, ← ih (addListBook a r), ← ih (addListBook (addListBook a r) r)]
    congr 1
    · congr 1
      · refine sum_congr rfl fun v _ => ?_
        congr 2
        refine (Fin.sum_univ_succ _).trans ?_
        simp
      · refine sum_congr rfl fun v _ => ?_
        rw [triWordBook_add, add_assoc]
        congr 2
        refine (Fin.sum_univ_succ _).trans ?_
        simp
    · refine sum_congr rfl fun v _ => ?_
      rw [triWordBook_add, triWordBook_add, add_assoc, add_assoc, ← add_assoc (triWordBook n r),
        ← two_smul (ZMod 3) (triWordBook n r)]
      congr 2
      refine (Fin.sum_univ_succ _).trans ?_
      simp

/-- The rows of `[I_6 | S]` as lists. -/
def ternaryListBook : List (List ℕ) :=
  [[1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 2, 1],
    [0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 2, 2], [0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2],
    [0, 0, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1], [0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 0]]

theorem ternaryGenBook_eq_triWord (i : Fin 6) :
    ternaryGenBook i = triWordBook 12 (ternaryListBook.get i) := by
  have h : ternaryGenBook =
      Matrix.of fun i : Fin 6 => triWordBook 12 (ternaryListBook.get i) := by
    decide +kernel
  exact congrFun h i

theorem linearIndependent_ternaryGenBook : LinearIndependent (ZMod 3) ternaryGenBook.row :=
  hgol_ternary_self_dual_book.2.2.1

/-- The number of the codewords of `G_12` with a property of the weight, as a computation with
the lists `ternaryListBook`. -/
theorem card_golay12_filter_book (P : ℕ → Prop) [DecidablePred P] :
    #((codeWordsBook golay12Book).filter fun c => P (hammingNorm c)) =
      triSumBook (fun x => if P (triWeightBook 12 x) then 1 else 0) ternaryListBook [] := by
  have h := card_filter_codeWords_span_book ternaryGenBook.row linearIndependent_ternaryGenBook
    fun c => P (hammingNorm c)
  have h2 := sum_triSumBook 12 (fun c => if P (hammingNorm c) then 1 else 0) ternaryListBook []
  have h0 : triWordBook 12 [] = 0 := by
    ext1 i
    simp [triWordBook]
  simp only [hammingNorm_triWordBook, h0, zero_add] at h2
  rw [← h2]
  refine h.trans (sum_congr rfl fun u _ => ?_)
  have e : ∑ i, u i • ternaryGenBook.row i =
      ∑ i : Fin 6, u i • triWordBook 12 (ternaryListBook.get i) :=
    sum_congr rfl fun i _ => congrArg (u i • ·) (ternaryGenBook_eq_triWord i)
  rw [e]
  rfl

/-- The numbers of the codewords of `G_12` of weight 6, 9 and 12. -/
theorem golay12_counts_book :
    #((codeWordsBook golay12Book).filter fun c => hammingNorm c = 6) = 264 ∧
      #((codeWordsBook golay12Book).filter fun c => hammingNorm c = 9) = 440 ∧
      #((codeWordsBook golay12Book).filter fun c => hammingNorm c = 12) = 24 :=
  ⟨(card_golay12_filter_book (· = 6)).trans (by decide +kernel),
    (card_golay12_filter_book (· = 9)).trans (by decide +kernel),
    (card_golay12_filter_book (· = 12)).trans (by decide +kernel)⟩

/-- A property that no codeword of `G_12` has by its weight, as a computation. -/
theorem golay12_forall_book (P : ℕ → Prop) [DecidablePred P]
    (h0 : triSumBook (fun x => if P (triWeightBook 12 x) then 1 else 0) ternaryListBook [] = 0)
    {c : Fin 12 → ZMod 3} (hc : c ∈ golay12Book) : ¬P (hammingNorm c) := by
  exact not_of_card_filter_book ((card_golay12_filter_book P).trans h0) hc

/-- The weights of the codewords of `G_12`. -/
theorem golay12_weights_book {c : Fin 12 → ZMod 3} (hc : c ∈ golay12Book) :
    hammingNorm c = 0 ∨ hammingNorm c = 6 ∨ hammingNorm c = 9 ∨ hammingNorm c = 12 := by
  exact not_not.1 (golay12_forall_book (fun w => ¬(w = 0 ∨ w = 6 ∨ w = 9 ∨ w = 12))
    (by decide +kernel) hc)

theorem six_le_golay12_book {c : Fin 12 → ZMod 3} (hc : c ∈ golay12Book) (h0 : c ≠ 0) :
    6 ≤ hammingNorm c := by
  have := golay12_weights_book hc
  have := hammingNorm_pos_iff.2 h0
  omega

/-- **The ternary Golay codes.** `G_12` is a `[12, 6, 6]_3` code. `G_11` is an `[11, 6, 5]_3`
code, and it is perfect with radius 2. -/
@[book "thm:hgol-ternary-perfect"]
theorem hgol_ternary_perfect_book :
    (finrank (ZMod 3) golay12Book = 6 ∧ minDistBook (codeWordsBook golay12Book) = 6) ∧
      finrank (ZMod 3) golay11Book = 6 ∧ minDistBook (codeWordsBook golay11Book) = 5 ∧
      IsPerfectBook (codeWordsBook golay11Book) 2 := by
  have h12 := hgol_ternary_self_dual_book.2.2.2.2.1
  have h5 : ∀ c ∈ golay11Book, c ≠ 0 → 5 ≤ hammingNorm c :=
    puncture_facts_book fun c hc h => six_le_golay12_book hc h
  have hk : finrank (ZMod 3) golay11Book = 6 :=
    (finrank_punctureBook_last fun c hc h => (by norm_num : 2 ≤ 6).trans
      (six_le_golay12_book hc h)).trans h12
  refine ⟨⟨h12, le_minDistBook_codeWords_book (fun c hc h => six_le_golay12_book hc h)
    (Submodule.subset_span ⟨0, rfl⟩) (by decide +kernel) (by norm_num)⟩, hk,
    le_minDistBook_codeWords_book h5
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨0, rfl⟩)) (by decide +kernel)
      (by norm_num), isPerfect_codeWords_book h5 ?_⟩
  rw [hk, ZMod.card]
  decide +kernel

end TernaryWeights

end Math3.D5
