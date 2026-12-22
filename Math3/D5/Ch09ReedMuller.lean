/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fintype.Powerset
import Math3.D5.Ch02LinearCodes

/-!
# D5 Chapter 9: Reed-Muller codes

This module states and proves results of Chapter 9 of the volume D5.

* Every function `𝔽_2^m → 𝔽_2` is a unique reduced polynomial, and the sum of its values is the
  top coefficient.
* The Reed-Muller code `RM(r, m)`, its length and dimension, and its dual code.
* The `(u | u + v)` construction and its parameters.
* The zeros of a polynomial over `𝔽_q` (from the Schwartz-Zippel lemma in Mathlib).
* The Hadamard code, the weights of `RM(1, m)`, the Walsh-Hadamard transform, the nearest
  affine word, and local decoding with two letters.

The positions of a word of length `2^m` are the points `x : Fin m → ZMod 2`, so a word is a
function `(Fin m → ZMod 2) → ZMod 2`. A subset `S` of the variables gives the monomial
`x_S = ∏_{i ∈ S} x_i`.

Not stated here: the encoding algorithm, the recursion `RM(r, m) = (u | u + v)` and the minimum
distance `2^(m - r)`, the extended Hamming code as `RM(m - 2, m)`, the zeros of a binary
polynomial, the generalized Reed-Muller codes, the votes and the majority logic decoder with its
correctness, the fast Hadamard transform with its cost, and the capacity results.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset Matrix Module

section Polynomials

variable {m : ℕ}

/-- The monomial `x_S = ∏_{i ∈ S} x_i` as a function on `𝔽_2^m`. -/
def monoBook (S : Finset (Fin m)) (x : Fin m → ZMod 2) : ZMod 2 :=
  ∏ i ∈ S, x i

theorem monoBook_indicator (S T : Finset (Fin m)) :
    monoBook S (fun i => if i ∈ T then 1 else 0) = if S ⊆ T then 1 else 0 := by
  simp only [monoBook, prod_boole]
  by_cases h : S ⊆ T
  · rw [ite_eq_left h, ite_eq_left fun i hi => h hi]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun i hi => h' i hi]

theorem monoBook_eq_ite (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    monoBook S x = if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  rw [monoBook]
  split_ifs with h
  · exact prod_eq_one h
  · push Not at h
    obtain ⟨i, hi, hxi⟩ := h
    exact prod_eq_zero hi ((zmod_two_cases_book _).resolve_right hxi)

theorem monoBook_mul (S T : Finset (Fin m)) (x : Fin m → ZMod 2) :
    monoBook S x * monoBook T x = monoBook (S ∪ T) x := by
  rw [monoBook_eq_ite, monoBook_eq_ite, monoBook_eq_ite]
  by_cases hS : ∀ i ∈ S, x i = 1
  · by_cases hT : ∀ i ∈ T, x i = 1
    · rw [ite_eq_left hS, ite_eq_left hT, ite_eq_left, mul_one]
      intro i hi
      rcases mem_union.1 hi with h | h
      exacts [hS i h, hT i h]
    · rw [ite_eq_right hT, mul_zero, ite_eq_right]
      exact fun h => hT fun i hi => h i (mem_union_right _ hi)
  · rw [ite_eq_right hS, zero_mul, ite_eq_right]
    exact fun h => hS fun i hi => h i (mem_union_left _ hi)

/-- If `∑_S g_S x_S = 0` for all `x`, then all `g_S` are 0. -/
theorem coeffs_eq_zero_book (g : Finset (Fin m) → ZMod 2)
    (hg : ∀ x, ∑ S, g S * monoBook S x = 0) (T : Finset (Fin m)) : g T = 0 := by
  induction T using Finset.strongInduction with
  | H T ih =>
    have h := hg fun i => if i ∈ T then 1 else 0
    simp only [monoBook_indicator, mul_ite, mul_one, mul_zero] at h
    rw [← sum_filter, ← sum_erase_add _ g (show T ∈ univ.filter fun S => S ⊆ T by simp),
      sum_eq_zero fun S hS => ih S ?_, zero_add] at h
    · exact h
    · obtain ⟨hne, hS⟩ := mem_erase.1 hS
      exact Finset.ssubset_iff_subset_ne.2 ⟨(mem_filter.1 hS).2, hne⟩

theorem linearIndependent_monoBook : LinearIndependent (ZMod 2) (monoBook (m := m)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  refine coeffs_eq_zero_book g (fun x => ?_) T
  have := congrFun hg x
  simpa [Finset.sum_apply] using this

/-- **Functions on `𝔽_2^m` are polynomials.** Let `m ≥ 0`. For every function
`c : 𝔽_2^m → 𝔽_2` there are unique coefficients `a_S ∈ 𝔽_2`, one for each
`S ⊆ {1, ..., m}`, with `c(x) = ∑_S a_S x_S` for all `x ∈ 𝔽_2^m`.

In Lean: the variables are `Fin m`, and `x_S` is `monoBook S x`. -/
@[book "prop:rmc-polynomials"]
theorem rmc_polynomials_book (c : (Fin m → ZMod 2) → ZMod 2) :
    ∃! a : Finset (Fin m) → ZMod 2, ∀ x, c x = ∑ S, a S * monoBook S x := by
  have hspan : Submodule.span (ZMod 2) (Set.range (monoBook (m := m))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card linearIndependent_monoBook, Module.finrank_fintype_fun_eq_card,
      Fintype.card_finset, Fintype.card_fin]
    simp
  have hc : c ∈ Submodule.span (ZMod 2) (Set.range (monoBook (m := m))) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hc
  have ha' : ∀ x, c x = ∑ S, a S * monoBook S x := fun x => by
    rw [← ha]
    simp [Finset.sum_apply]
  refine ⟨a, ha', fun b hb => funext fun T => ?_⟩
  refine sub_eq_zero.1 (coeffs_eq_zero_book (fun S => b S - a S) (fun x => ?_) T)
  simp only [sub_mul, sum_sub_distrib, ← hb x, ← ha' x, sub_self]

theorem sum_monoBook (S : Finset (Fin m)) :
    ∑ x : Fin m → ZMod 2, monoBook S x = if S = univ then 1 else 0 := by
  have h2 : ∀ i : Fin m, ∑ t : ZMod 2, (if i ∈ S then t else 1) = if i ∈ S then 1 else 0 := by
    intro i
    split_ifs
    · decide +kernel
    · decide +kernel
  calc ∑ x : Fin m → ZMod 2, monoBook S x
      = ∑ x : Fin m → ZMod 2, ∏ i, (if i ∈ S then x i else 1) :=
        sum_congr rfl fun x _ => (Fintype.prod_ite_mem S x).symm
    _ = ∏ i : Fin m, ∑ t : ZMod 2, (if i ∈ S then t else 1) :=
        (Fintype.prod_sum fun (i : Fin m) (t : ZMod 2) => if i ∈ S then t else 1).symm
    _ = ∏ i : Fin m, (if i ∈ S then (1 : ZMod 2) else 0) := prod_congr rfl fun i _ => h2 i
    _ = if S = univ then 1 else 0 := by
      rw [Fintype.prod_boole]
      by_cases h : S = univ
      · rw [ite_eq_left (fun i => h ▸ mem_univ i), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (eq_univ_iff_forall.2 h')), ite_eq_right h]

/-- **The sum of all values.** Let `c` be the word of the reduced polynomial `∑_S a_S x_S`.
Then `∑_{x ∈ 𝔽_2^m} c(x) = a_{1, ..., m}`.

In Lean: the set `{1, ..., m}` of all variables is `univ`. -/
@[book "lem:rmc-sum"]
theorem rmc_sum_book (a : Finset (Fin m) → ZMod 2) :
    ∑ x : Fin m → ZMod 2, ∑ S, a S * monoBook S x = a univ := by
  rw [sum_comm]
  simp_rw [← mul_sum, sum_monoBook, mul_ite, mul_one, mul_zero]
  simp

end Polynomials

section RM

variable {m : ℕ}

/-- **Reed-Muller code.** Let `0 ≤ r ≤ m`. The Reed-Muller code `RM(r, m)` of order `r` is the
set of all words of length `2^m` whose reduced polynomial has degree at most `r`. We also put
`RM(-1, m) = {0}`.

In Lean: `r` is an integer, and the code is the span of the monomials `x_S` with `|S| ≤ r`.
`mem_rmBook` shows that this is the set of the words whose reduced polynomial has degree at
most `r`, and `rmBook_neg_one` shows that `RM(-1, m) = {0}`. The definition makes sense for all
`r`. -/
@[book "def:rmc-rm"]
def rmBook (r : ℤ) (m : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range fun S : {S : Finset (Fin m) // (S.card : ℤ) ≤ r} => monoBook S.1)

theorem mem_rmBook {r : ℤ} {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ rmBook r m ↔ ∃ a : Finset (Fin m) → ZMod 2,
      (∀ S, r < (S.card : ℤ) → a S = 0) ∧ ∀ x, c x = ∑ S, a S * monoBook S x := by
  constructor
  · intro hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨⟨S, hS⟩, rfl⟩ := hc
      refine ⟨fun T => if T = S then 1 else 0, fun T hT => ite_eq_right fun h => ?_, fun x => ?_⟩
      · subst h
        omega
      · simp
    | zero => exact ⟨0, fun _ _ => rfl, fun x => by simp⟩
    | add c d _ _ hc hd =>
      obtain ⟨a, ha, hac⟩ := hc
      obtain ⟨b, hb, hbd⟩ := hd
      refine ⟨a + b, fun S hS => by simp [ha S hS, hb S hS], fun x => ?_⟩
      simp [hac x, hbd x, add_mul, sum_add_distrib]
    | smul t c _ hc =>
      obtain ⟨a, ha, hac⟩ := hc
      refine ⟨t • a, fun S hS => by simp [ha S hS], fun x => ?_⟩
      simp [hac x, mul_sum, mul_assoc]
  · rintro ⟨a, ha, hac⟩
    have h : c = ∑ S, a S • monoBook S := funext fun x => by simp [hac x, Finset.sum_apply]
    rw [h]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hS : (S.card : ℤ) ≤ r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩)
    · rw [ha S (by omega), zero_smul]
      exact Submodule.zero_mem _

theorem rmBook_neg_one : rmBook (-1) m = ⊥ := by
  rw [rmBook, Submodule.span_eq_bot]
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact absurd hS (by omega)

theorem finrank_rmBook (r : ℤ) :
    finrank (ZMod 2) (rmBook r m) = #{S : Finset (Fin m) | (S.card : ℤ) ≤ r} := by
  have h := finrank_span_eq_card (R := ZMod 2)
    (b := fun S : {S : Finset (Fin m) // (S.card : ℤ) ≤ r} => monoBook S.1)
    (linearIndependent_monoBook.comp _ Subtype.val_injective)
  rw [rmBook, h, Fintype.card_subtype]

/-- **Dimension.** For `0 ≤ r ≤ m` the code `RM(r, m)` has length `2^m` and dimension
`k = ∑_{i=0}^{r} C(m, i)`.

In Lean: the length is the number of points `x : Fin m → ZMod 2`. The formula holds for all
`r ≥ 0`. -/
@[book "thm:rmc-dimension"]
theorem rmc_dimension_book (r m : ℕ) :
    Fintype.card (Fin m → ZMod 2) = 2 ^ m ∧
      finrank (ZMod 2) (rmBook r m) = ∑ i ∈ range (r + 1), m.choose i := by
  refine ⟨by simp, ?_⟩
  rw [finrank_rmBook, card_eq_sum_card_fiberwise (f := Finset.card) (t := range (r + 1))]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show m.choose i = #(powersetCard i (univ : Finset (Fin m))) by simp [card_powersetCard]]
    congr 1
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard_univ]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · intro S hS
    have hS' := (mem_filter.1 (mem_coe.1 hS)).2
    exact mem_coe.2 (mem_range.2 (by omega))

theorem mem_dualBook_span_book {ι : Type*} [Fintype ι] {s : Set (ι → ZMod 2)}
    {y : ι → ZMod 2} : y ∈ dualBook (Submodule.span (ZMod 2) s) ↔ ∀ c ∈ s, y ⬝ᵥ c = 0 := by
  rw [mem_dualBook]
  refine ⟨fun h c hc => h c (Submodule.subset_span hc), fun h c hc => ?_⟩
  induction hc using Submodule.span_induction with
  | mem c hc => exact h c hc
  | zero => exact dotProduct_zero y
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul t a _ ha => rw [dotProduct_smul, ha, smul_zero]

theorem dotProduct_monoBook (S T : Finset (Fin m)) :
    monoBook S ⬝ᵥ monoBook T = if S ∪ T = univ then 1 else 0 := by
  simp only [dotProduct, monoBook_mul]
  exact sum_monoBook (S ∪ T)

/-- **The dual is a Reed-Muller code.** For `0 ≤ r ≤ m` the dual code of `RM(r, m)` is
`RM(m - r - 1, m)`.

In Lean: the order `m - r - 1` is an integer, and it is `-1` for `r = m`. The statement holds
for all `r ≥ 0`. -/
@[book "thm:rmc-dual"]
theorem rmc_dual_book (r : ℕ) : dualBook (rmBook r m) = rmBook ((m : ℤ) - r - 1) m := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · unfold rmBook
    rw [Submodule.span_le]
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    rw [SetLike.mem_coe, mem_dualBook_span_book]
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    rw [dotProduct_monoBook, ite_eq_right]
    intro h
    have h1 := card_union_le T S
    rw [h, card_univ, Fintype.card_fin] at h1
    omega
  · have hB : #{S : Finset (Fin m) | (S.card : ℤ) ≤ (m : ℤ) - r - 1} =
        #{S : Finset (Fin m) | ¬ (S.card : ℤ) ≤ r} := by
      apply card_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
      · intro S hS
        rw [mem_coe, mem_filter] at hS ⊢
        have h1 := card_le_univ S
        rw [card_compl, Fintype.card_fin] at ⊢
        rw [Fintype.card_fin] at h1
        exact ⟨mem_univ _, by omega⟩
      · intro S hS
        rw [mem_coe, mem_filter] at hS ⊢
        have h1 := card_le_univ S
        rw [card_compl, Fintype.card_fin] at ⊢
        rw [Fintype.card_fin] at h1
        exact ⟨mem_univ _, by omega⟩
      · intro S _
        exact compl_compl S
      · intro S _
        exact compl_compl S
    have h := finrank_add_finrank_dualBook (rmBook (r : ℤ) m)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin m))))
      (fun S => (S.card : ℤ) ≤ r)
    rw [card_univ, Fintype.card_finset, Fintype.card_fin] at h2
    have h3 : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp
    rw [finrank_rmBook] at h ⊢
    rw [hB]
    omega

end RM

section UUV

variable {F : Type*} [Field F] {n : ℕ}

theorem append_add_book (u u' w w' : Fin n → F) :
    Fin.append (u + u') (w + w') = Fin.append u w + Fin.append u' w' := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply]

theorem append_smul_book (t : F) (u w : Fin n → F) :
    Fin.append (t • u) (t • w) = t • Fin.append u w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.smul_apply]

/-- The linear map `(u, v) ↦ (u, u + v)` from `C_1 × C_2` to words of length `2n`. -/
def uuvMapBook (C₁ C₂ : Submodule F (Fin n → F)) : (C₁ × C₂) →ₗ[F] (Fin (n + n) → F) where
  toFun p := Fin.append (p.1 : Fin n → F) (p.1 + p.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    rw [← append_add_book]
    congr 1
    abel
  map_smul' t p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]
    rw [← append_smul_book, smul_add]

/-- **The (u | u + v) construction.** Let `C_1` and `C_2` be linear codes of length `n` over
`𝔽_q`. The (u | u + v) construction makes from them the code of length `2n`
`{(u, u + v) : u ∈ C_1, v ∈ C_2}`.

In Lean: the field is any field `F`, the positions are `Fin (n + n)`, the word `(u, u + v)` is
`Fin.append u (u + v)`, and the code is the range of the linear map `uuvMapBook`. See
`mem_uuvBook`. -/
@[book "def:rmc-uuv"]
def uuvBook (C₁ C₂ : Submodule F (Fin n → F)) : Submodule F (Fin (n + n) → F) :=
  LinearMap.range (uuvMapBook C₁ C₂)

theorem mem_uuvBook {C₁ C₂ : Submodule F (Fin n → F)} {w : Fin (n + n) → F} :
    w ∈ uuvBook C₁ C₂ ↔ ∃ u ∈ C₁, ∃ v ∈ C₂, w = Fin.append u (u + v) := by
  rw [uuvBook, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩

theorem uuvMapBook_injective (C₁ C₂ : Submodule F (Fin n → F)) :
    Function.Injective (uuvMapBook C₁ C₂) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ h
  have hu0 : u = 0 := funext fun i => by
    have := congrFun h (Fin.castAdd n i)
    change Fin.append u (u + v) (Fin.castAdd n i) = 0 at this
    rw [Fin.append_left] at this
    exact this
  subst hu0
  have hv0 : v = 0 := funext fun i => by
    have := congrFun h (Fin.natAdd n i)
    change Fin.append (0 : Fin n → F) (0 + v) (Fin.natAdd n i) = 0 at this
    rw [Fin.append_right, zero_add] at this
    exact this
  subst hv0
  rfl

theorem hammingNorm_append_book [DecidableEq F] (u w : Fin n → F) :
    hammingNorm (Fin.append u w) = hammingNorm u + hammingNorm w := by
  simp only [hammingNorm, card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **Parameters of the (u | u + v) construction.** Let `C_1` be an `[n, k_1, d_1]_q` code and
`C_2` an `[n, k_2, d_2]_q` code with `k_1, k_2 ≥ 1`. Then the code `(u | u + v)` is a
`[2n, k_1 + k_2, min(2 d_1, d_2)]_q` code.

In Lean: the field is any finite field `F`, the conditions `k_1, k_2 ≥ 1` are `C_1 ≠ 0` and
`C_2 ≠ 0`, the length `2n` is in the type `Fin (n + n)`, and the minimum distance is
`minDistBook` of the set of codewords. -/
@[book "thm:rmc-uuv"]
theorem rmc_uuv_book [Fintype F] [DecidableEq F] (C₁ C₂ : Submodule F (Fin n → F))
    (h₁ : C₁ ≠ ⊥) (h₂ : C₂ ≠ ⊥) :
    finrank F (uuvBook C₁ C₂) = finrank F C₁ + finrank F C₂ ∧
      minDistBook (codeWordsBook (uuvBook C₁ C₂)) =
        min (2 * minDistBook (codeWordsBook C₁)) (minDistBook (codeWordsBook C₂)) := by
  refine ⟨?_, ?_⟩
  · rw [uuvBook, LinearMap.finrank_range_of_inj (uuvMapBook_injective C₁ C₂),
      Module.finrank_prod]
  rw [lcod_min_weight_book, lcod_min_weight_book, lcod_min_weight_book]
  set S₁ := {w | ∃ c ∈ C₁, c ≠ 0 ∧ hammingNorm c = w} with hS₁
  set S₂ := {w | ∃ c ∈ C₂, c ≠ 0 ∧ hammingNorm c = w} with hS₂
  set U := {w | ∃ c ∈ uuvBook C₁ C₂, c ≠ 0 ∧ hammingNorm c = w} with hU
  obtain ⟨b₁, hb₁, hb₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁
  obtain ⟨b₂, hb₂, hb₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₂
  have hne₁ : S₁.Nonempty := ⟨_, b₁, hb₁, hb₁0, rfl⟩
  have hne₂ : S₂.Nonempty := ⟨_, b₂, hb₂, hb₂0, rfl⟩
  obtain ⟨c₁, hc₁, hc₁0, hw₁⟩ := Nat.sInf_mem hne₁
  obtain ⟨c₂, hc₂, hc₂0, hw₂⟩ := Nat.sInf_mem hne₂
  have hn₁ : hammingNorm c₁ ≠ 0 := fun h => hc₁0 (hammingNorm_eq_zero.1 h)
  have hn₂ : hammingNorm c₂ ≠ 0 := fun h => hc₂0 (hammingNorm_eq_zero.1 h)
  have hmem₂ : Fin.append 0 (0 + c₂) ∈ uuvBook C₁ C₂ :=
    mem_uuvBook.2 ⟨0, C₁.zero_mem, c₂, hc₂, rfl⟩
  have hne₂' : (Fin.append 0 (0 + c₂) : Fin (n + n) → F) ≠ 0 := fun h => hn₂ (by
    have := congrArg hammingNorm h
    simp only [hammingNorm_append_book, hammingNorm_zero, zero_add] at this
    exact this)
  have hU₂ : hammingNorm (Fin.append 0 (0 + c₂) : Fin (n + n) → F) ∈ U :=
    ⟨_, hmem₂, hne₂', rfl⟩
  apply le_antisymm
  · apply le_min
    · have hmem : Fin.append c₁ (c₁ + 0) ∈ uuvBook C₁ C₂ :=
        mem_uuvBook.2 ⟨c₁, hc₁, 0, C₂.zero_mem, rfl⟩
      have hne : (Fin.append c₁ (c₁ + 0) : Fin (n + n) → F) ≠ 0 := fun h => hn₁ (by
        have := congrArg hammingNorm h
        simp only [hammingNorm_append_book, hammingNorm_zero, add_zero] at this
        omega)
      have hU₁ : hammingNorm (Fin.append c₁ (c₁ + 0) : Fin (n + n) → F) ∈ U :=
        ⟨_, hmem, hne, rfl⟩
      have := Nat.sInf_le hU₁
      rw [hammingNorm_append_book, add_zero] at this
      omega
    · have := Nat.sInf_le hU₂
      rw [hammingNorm_append_book, zero_add, hammingNorm_zero, zero_add] at this
      omega
  · apply le_csInf ⟨_, hU₂⟩
    rintro _ ⟨w, hw, hw0, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_uuvBook.1 hw
    rw [hammingNorm_append_book]
    by_cases hv0 : v = 0
    · subst hv0
      rw [add_zero]
      have hu0 : u ≠ 0 := by
        rintro rfl
        apply hw0
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
          simp only [Fin.append_left, Fin.append_right, add_zero, Pi.zero_apply]
      have hS : hammingNorm u ∈ S₁ := ⟨u, hu, hu0, rfl⟩
      have := Nat.sInf_le hS
      exact min_le_of_left_le (by omega)
    · have hS : hammingNorm v ∈ S₂ := ⟨v, hv, hv0, rfl⟩
      have := Nat.sInf_le hS
      have tri := hammingDist_triangle (u + v) 0 u
      rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm_sub_book,
        add_sub_cancel_left] at tri
      exact min_le_of_right_le (by omega)

end UUV

section Zeros

/-- **Zeros over `𝔽_q`.** Let `m ≥ 1`, and let `f ≠ 0` be a polynomial over `𝔽_q` in `m`
variables of total degree `d`. Then `f` has at most `d q^(m-1)` zeros in `𝔽_q^m`.

In Lean: the field is any finite field `F` with `q = Fintype.card F` elements. The proof uses
the Schwartz-Zippel lemma of Mathlib. -/
@[book "prop:rmc-zeros-q"]
theorem rmc_zeros_q_book {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hm : 1 ≤ m) {f : MvPolynomial (Fin m) F} (hf : f ≠ 0) :
    #{x : Fin m → F | MvPolynomial.eval x f = 0} ≤
      f.totalDegree * Fintype.card F ^ (m - 1) := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hf (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at h
  have hq : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hq _) hq] at h
  have h2 : ((#{x : Fin m → F | MvPolynomial.eval x f = 0} : ℕ) : ℚ≥0) * Fintype.card F ≤
      ((f.totalDegree * Fintype.card F ^ (m - 1) : ℕ) : ℚ≥0) * Fintype.card F := by
    calc _ ≤ (f.totalDegree : ℚ≥0) * (Fintype.card F : ℚ≥0) ^ m := h
      _ = _ := by
        rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  exact_mod_cast le_of_mul_le_mul_right h2 hq

end Zeros

section FirstOrder

variable {m : ℕ}

/-- **Hadamard code.** Let `m ≥ 1`. The Hadamard code of dimension `m` is the binary code of the
words `(a · x)_{x ∈ 𝔽_2^m}` for all `a ∈ 𝔽_2^m`.

In Lean: the definition makes sense for all `m`, and the code is a subspace. -/
@[book "def:rmc-hadamard-code"]
def hadamardBook (m : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) where
  carrier := {c | ∃ a : Fin m → ZMod 2, c = fun x => a ⬝ᵥ x}
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, funext fun x => (add_dotProduct a b x).symm⟩
  zero_mem' := ⟨0, funext fun x => (zero_dotProduct x).symm⟩
  smul_mem' := by
    rintro t _ ⟨a, rfl⟩
    exact ⟨t • a, funext fun x => (smul_dotProduct t a x).symm⟩

/-- The linear map `(a, b) ↦ (a · x + b)_x`. -/
def affMapBook (m : ℕ) :
    ((Fin m → ZMod 2) × ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) where
  toFun p x := p.1 ⬝ᵥ x + p.2
  map_add' p q := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, Pi.add_apply]
    ring
  map_smul' t p := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem affMapBook_apply (a : Fin m → ZMod 2) (b : ZMod 2) (x : Fin m → ZMod 2) :
    affMapBook m (a, b) x = a ⬝ᵥ x + b := rfl

theorem rmBook_one_eq : rmBook 1 m = LinearMap.range (affMapBook m) := by
  apply le_antisymm
  · rw [rmBook, Submodule.span_le]
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_range]
    have hS' : S.card = 0 ∨ S.card = 1 := by omega
    rcases hS' with h | h
    · rw [card_eq_zero] at h
      subst h
      exact ⟨(0, 1), funext fun x => by simp [affMapBook_apply, monoBook]⟩
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h
      exact ⟨(Pi.single i 1, 0), funext fun x => by
        simp [affMapBook_apply, monoBook, dotProduct, Pi.single_apply]⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    have h : affMapBook m (a, b) = ∑ i, a i • monoBook {i} + b • monoBook ∅ := by
      funext x
      simp [affMapBook_apply, monoBook, dotProduct, Finset.sum_apply]
    rw [h]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨⟨{i}, by simp⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨∅, by simp⟩, rfl⟩

theorem affMapBook_injective : Function.Injective (affMapBook m) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ h
  have hb : b = 0 := by simpa [affMapBook_apply] using congrFun h 0
  subst hb
  have ha : a = 0 := funext fun i => by
    simpa [affMapBook_apply, dotProduct_single] using congrFun h (Pi.single i 1)
  rw [ha]
  rfl

theorem add_add_cancel_book {ι : Type*} (x e : ι → ZMod 2) : x + e + e = x := by
  funext j
  simp only [Pi.add_apply]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem two_mul_card_ne_zero_book {ι : Type*} [Fintype ι] (f : ι → ZMod 2) (g : ι → ι)
    (hg : ∀ x, g (g x) = x) (hf : ∀ x, f (g x) = f x + 1) :
    2 * #{x | f x ≠ 0} = Fintype.card ι := by
  have key : ∀ x, (f (g x) ≠ 0 ↔ ¬ f x ≠ 0) := by
    intro x
    rw [hf]
    rcases zmod_two_cases_book (f x) with h | h <;> rw [h] <;> decide
  have h1 : #{x | f x ≠ 0} = #{x | ¬ f x ≠ 0} := by
    apply card_nbij' g g
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_univ _, fun h => (key x).1 h hx.2⟩
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_univ _, (key x).2 hx.2⟩
    · intro x _
      exact hg x
    · intro x _
      exact hg x
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun x => f x ≠ 0)
  rw [card_univ] at h2
  omega

theorem hammingNorm_affMapBook (hm : 1 ≤ m) (a : Fin m → ZMod 2) (b : ZMod 2) :
    hammingNorm (affMapBook m (a, b)) =
      if a = 0 then (if b = 0 then 0 else 2 ^ m) else 2 ^ (m - 1) := by
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl]
    have h0 : affMapBook m (0, b) = fun _ => b := funext fun x => by simp [affMapBook_apply]
    rw [h0]
    rcases zmod_two_cases_book b with rfl | rfl
    · simp [hammingNorm]
    · rw [ite_eq_right one_ne_zero]
      simp [hammingNorm]
  · rw [ite_eq_right ha]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    have hi1 : a i = 1 := (zmod_two_cases_book _).resolve_left hi
    have h := two_mul_card_ne_zero_book (affMapBook m (a, b)) (fun x => x + Pi.single i 1)
      (fun x => add_add_cancel_book x _) (fun x => by
        simp only [affMapBook_apply, dotProduct_add, dotProduct_single, hi1, mul_one]
        ring)
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    unfold hammingNorm
    omega

open Classical in
/-- **Weights of order 1.** Let `m ≥ 1`. The code `RM(1, m)` consists of the words of
`a · x + b` with `a ∈ 𝔽_2^m` and `b ∈ 𝔽_2`. It has one word of weight 0, one word of weight
`2^m`, and `2^(m+1) - 2` words of weight `2^(m-1)`.

In Lean: the words are the functions `(Fin m → ZMod 2) → ZMod 2`, and the counts are the
numbers of codewords of each weight. -/
@[book "prop:rmc-first-order-weights"]
theorem rmc_first_order_weights_book (hm : 1 ≤ m) :
    (∀ c, c ∈ rmBook 1 m ↔ ∃ (a : Fin m → ZMod 2) (b : ZMod 2), c = fun x => a ⬝ᵥ x + b) ∧
      #{c | c ∈ rmBook 1 m ∧ hammingNorm c = 0} = 1 ∧
      #{c | c ∈ rmBook 1 m ∧ hammingNorm c = 2 ^ m} = 1 ∧
      #{c | c ∈ rmBook 1 m ∧ hammingNorm c = 2 ^ (m - 1)} = 2 ^ (m + 1) - 2 := by
  have hpos : 0 < 2 ^ (m - 1) := by positivity
  have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcount : ∀ w, #{c | c ∈ rmBook 1 m ∧ hammingNorm c = w} =
      #{p : (Fin m → ZMod 2) × ZMod 2 | hammingNorm (affMapBook m p) = w} := by
    intro w
    rw [← card_image_of_injective
      {p : (Fin m → ZMod 2) × ZMod 2 | hammingNorm (affMapBook m p) = w} affMapBook_injective]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image, rmBook_one_eq, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨p, rfl⟩, hw⟩
      exact ⟨p, hw, rfl⟩
    · rintro ⟨p, hw, rfl⟩
      exact ⟨⟨p, rfl⟩, hw⟩
  refine ⟨fun c => ?_, ?_, ?_, ?_⟩
  · rw [rmBook_one_eq, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨(a, b), rfl⟩
  · rw [hcount, card_eq_one]
    refine ⟨(0, 0), ?_⟩
    ext ⟨a, b⟩
    rw [mem_filter, mem_singleton, hammingNorm_affMapBook hm]
    constructor
    · rintro ⟨-, h⟩
      by_cases ha : a = 0
      · rw [ite_eq_left ha] at h
        by_cases hb : b = 0
        · rw [ha, hb]
        · rw [ite_eq_right hb] at h
          exact absurd h (pow_pos (by norm_num) m).ne'
      · rw [ite_eq_right ha] at h
        exact absurd h (by omega)
    · intro h
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨mem_univ _, by rw [ite_eq_left rfl, ite_eq_left rfl]⟩
  · rw [hcount, card_eq_one]
    refine ⟨(0, 1), ?_⟩
    ext ⟨a, b⟩
    rw [mem_filter, mem_singleton, hammingNorm_affMapBook hm]
    constructor
    · rintro ⟨-, h⟩
      by_cases ha : a = 0
      · rw [ite_eq_left ha] at h
        by_cases hb : b = 0
        · rw [ite_eq_left hb] at h
          exact absurd h (pow_pos (by norm_num) m).ne
        · rw [ha, (zmod_two_cases_book b).resolve_left hb]
      · rw [ite_eq_right ha] at h
        exact absurd h (by omega)
    · intro h
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨mem_univ _, by rw [ite_eq_left rfl, ite_eq_right one_ne_zero]⟩
  · rw [hcount]
    have h3 : ({p : (Fin m → ZMod 2) × ZMod 2 | hammingNorm (affMapBook m p) = 2 ^ (m - 1)} :
        Finset _) = ({a : Fin m → ZMod 2 | a ≠ 0} : Finset _) ×ˢ (univ : Finset (ZMod 2)) := by
      ext ⟨a, b⟩
      rw [mem_filter, mem_product, mem_filter, hammingNorm_affMapBook hm]
      by_cases ha : a = 0
      · subst ha
        constructor
        · rintro ⟨-, h⟩
          rw [ite_eq_left rfl] at h
          split_ifs at h <;> exact absurd h (by omega)
        · rintro ⟨⟨-, h⟩, -⟩
          exact absurd rfl h
      · exact ⟨fun _ => ⟨⟨mem_univ _, ha⟩, mem_univ _⟩, fun _ => ⟨mem_univ _, ite_eq_right ha⟩⟩
    have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp
    rw [h3, card_product, filter_ne', card_erase_of_mem (mem_univ _), card_univ, card_univ,
      ZMod.card, hcard, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- **Walsh-Hadamard transform.** Let `F : 𝔽_2^m → ℝ`. The Walsh-Hadamard transform of `F` is
the function `F̂ : 𝔽_2^m → ℝ` with `F̂(a) = ∑_{x ∈ 𝔽_2^m} F(x) (-1)^(a · x)`.

In Lean: the power `(-1)^(a · x)` uses the value `0` or `1` of `a · x` in `ℕ`. -/
@[book "def:rmc-wht"]
noncomputable def whtBook (F : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2) : ℝ :=
  ∑ x, F x * (-1) ^ (a ⬝ᵥ x).val

theorem neg_one_pow_val_add_book (u v : ZMod 2) :
    (-1 : ℝ) ^ (u + v).val = (-1) ^ u.val * (-1) ^ v.val := by
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod_two_cases_book u with rfl | rfl <;> rcases zmod_two_cases_book v with rfl | rfl <;>
    (try rw [e]) <;> norm_num [v1]

theorem neg_one_pow_val_mul_book (u v : ZMod 2) :
    (-1 : ℝ) ^ u.val * (-1) ^ v.val = 1 - 2 * (if u ≠ v then 1 else 0) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod_two_cases_book u with rfl | rfl <;> rcases zmod_two_cases_book v with rfl | rfl <;>
    norm_num [v1, h01, h01.symm]

theorem hammingDist_affine_book (y : (Fin m → ZMod 2) → ZMod 2) (a : Fin m → ZMod 2)
    (b : ZMod 2) :
    (hammingDist y (fun x => a ⬝ᵥ x + b) : ℝ) =
      (2 ^ m - (-1) ^ b.val * whtBook (fun x => (-1) ^ (y x).val) a) / 2 := by
  have key : (-1 : ℝ) ^ b.val * whtBook (fun x => (-1) ^ (y x).val) a =
      2 ^ m - 2 * hammingDist y (fun x => a ⬝ᵥ x + b) := by
    rw [whtBook, mul_sum]
    have h : ∀ x, (-1 : ℝ) ^ b.val * ((-1) ^ (y x).val * (-1) ^ (a ⬝ᵥ x).val) =
        1 - 2 * (if y x ≠ a ⬝ᵥ x + b then 1 else 0) := by
      intro x
      rw [← neg_one_pow_val_mul_book, neg_one_pow_val_add_book]
      ring
    rw [sum_congr rfl fun x _ => h x, sum_sub_distrib, ← mul_sum, sum_boole]
    simp [hammingDist]
  linarith

/-- **The nearest word.** Let `y` be a binary word of length `2^m`, and let
`F(x) = (-1)^(y(x))`. The distance from `y` to the word of `a · x + b` is
`(2^m - (-1)^b F̂(a)) / 2`. So the nearest words of `RM(1, m)` are those for which `|F̂(a)|` is
largest, with `b = 0` if `F̂(a) > 0` and `b = 1` if `F̂(a) < 0`.

In Lean: the second part says that every word of `a · x + b` has distance at least
`(2^m - |F̂(a)|) / 2` from `y`, with equality for `b = 0` if `F̂(a) > 0` and for `b = 1` if
`F̂(a) < 0`. So the least distance is reached where `|F̂(a)|` is largest. -/
@[book "prop:rmc-nearest-affine"]
theorem rmc_nearest_affine_book (y : (Fin m → ZMod 2) → ZMod 2) :
    (∀ a b, (hammingDist y (fun x => a ⬝ᵥ x + b) : ℝ) =
      (2 ^ m - (-1) ^ b.val * whtBook (fun x => (-1) ^ (y x).val) a) / 2) ∧
    (∀ a b, (2 ^ m - |whtBook (fun x => (-1) ^ (y x).val) a|) / 2 ≤
      (hammingDist y (fun x => a ⬝ᵥ x + b) : ℝ)) ∧
    (∀ a, 0 < whtBook (fun x => (-1) ^ (y x).val) a →
      (hammingDist y (fun x => a ⬝ᵥ x + 0) : ℝ) =
        (2 ^ m - |whtBook (fun x => (-1) ^ (y x).val) a|) / 2) ∧
    (∀ a, whtBook (fun x => (-1) ^ (y x).val) a < 0 →
      (hammingDist y (fun x => a ⬝ᵥ x + 1) : ℝ) =
        (2 ^ m - |whtBook (fun x => (-1) ^ (y x).val) a|) / 2) := by
  refine ⟨hammingDist_affine_book y, fun a b => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [hammingDist_affine_book]
    have h := le_abs_self ((-1 : ℝ) ^ b.val * whtBook (fun x => (-1) ^ (y x).val) a)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
    linarith
  · rw [hammingDist_affine_book, abs_of_pos ha, ZMod.val_zero, pow_zero, one_mul]
  · have v1 : (1 : ZMod 2).val = 1 := rfl
    rw [hammingDist_affine_book, abs_of_neg ha, v1, pow_one, neg_one_mul]

/-- **Local decoding with two letters.** Let `m ≥ 1`, `a ∈ 𝔽_2^m` and `0 ≤ δ ≤ 1`. Let `y`
differ from the word `(a · x)_x` in at most `δ 2^m` positions. Choose `x ∈ 𝔽_2^m` uniformly.
Then `y(x) + y(x + e_i) = a_i` with probability at least `1 - 2δ`.

In Lean: the probability is the number of good points `x` divided by `2^m`, and `e_i` is
`Pi.single i 1`. The conditions `m ≥ 1` and `0 ≤ δ ≤ 1` are not needed. -/
@[book "prop:rmc-local"]
theorem rmc_local_book (y : (Fin m → ZMod 2) → ZMod 2) (a : Fin m → ZMod 2) (i : Fin m)
    (δ : ℝ) (hd : (hammingDist y (fun x => a ⬝ᵥ x) : ℝ) ≤ δ * 2 ^ m) :
    1 - 2 * δ ≤ (#{x | y x + y (x + Pi.single i 1) = a i} : ℝ) / 2 ^ m := by
  have hsub : ({x | ¬ y x + y (x + Pi.single i 1) = a i} : Finset (Fin m → ZMod 2)) ⊆
      ({x | y x ≠ a ⬝ᵥ x} : Finset (Fin m → ZMod 2)) ∪
        ({x | y x ≠ a ⬝ᵥ x} : Finset _).image (· + Pi.single i 1) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_image]
    by_contra h
    push Not at h
    have h1 : y x = a ⬝ᵥ x := by simpa using h.1
    have h2 : y (x + Pi.single i 1) = a ⬝ᵥ (x + Pi.single i 1) := by
      by_contra h3
      exact h.2 (x + Pi.single i 1) (by simpa using h3) (add_add_cancel_book x _)
    apply hx.2
    rw [h1, h2, dotProduct_add, dotProduct_single, mul_one, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  have hcard := card_le_card hsub
  have hu := card_union_le ({x | y x ≠ a ⬝ᵥ x} : Finset (Fin m → ZMod 2))
    (({x | y x ≠ a ⬝ᵥ x} : Finset _).image (· + Pi.single i 1))
  have him := card_image_le (s := ({x | y x ≠ a ⬝ᵥ x} : Finset (Fin m → ZMod 2)))
    (f := (· + Pi.single i 1))
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → ZMod 2)))
    (fun x => y x + y (x + Pi.single i 1) = a i)
  have hcu : #(univ : Finset (Fin m → ZMod 2)) = 2 ^ m := by simp
  have hB : ((#{x | y x ≠ a ⬝ᵥ x} : ℕ) : ℝ) ≤ δ * 2 ^ m := hd
  have hbad : #{x | ¬ y x + y (x + Pi.single i 1) = a i} ≤ 2 * #{x | y x ≠ a ⬝ᵥ x} := by
    omega
  have hgood : #{x | y x + y (x + Pi.single i 1) = a i} +
      #{x | ¬ y x + y (x + Pi.single i 1) = a i} = 2 ^ m := by
    omega
  have hbadR : ((#{x | ¬ y x + y (x + Pi.single i 1) = a i} : ℕ) : ℝ) ≤
      2 * #{x | y x ≠ a ⬝ᵥ x} := by
    exact_mod_cast hbad
  have hgoodR : ((#{x | y x + y (x + Pi.single i 1) = a i} : ℕ) : ℝ) +
      #{x | ¬ y x + y (x + Pi.single i 1) = a i} = 2 ^ m := by
    exact_mod_cast hgood
  rw [le_div_iff₀ (by positivity)]
  linarith

end FirstOrder

end Math3.D5
