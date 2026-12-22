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

Not stated here: that Hamming codes are perfect and the decoding algorithm written as a list of
steps, the rules that relate the dimension and the minimum distance of modified codes, the
weights of simplex codes, that `G_24` has no word of weight 4 and has the minimum distance 8,
that `G_23` and `G_11` are perfect, the computation of the weight distributions, and the
classification of the perfect codes.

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

end Math3.D5
