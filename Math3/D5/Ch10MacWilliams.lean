/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.Polynomial.Pochhammer
import Math3.D5.Ch02LinearCodes
import Math3.D5.Ch03HammingGolay
import Math3.D5.Ch05FiniteFields

/-!
# D5 Chapter 10: weight enumerators and the MacWilliams identity

This module states and proves results of Chapter 10 of the volume D5.

* The weight distribution and the weight enumerator of a linear code, and the probability of an
  undetected error on the binary symmetric channel.
* Additive characters of a finite field, the characters `χ_a(x) = ω ^ Tr(a x)`, the sum of a
  character, and the sum of a character over a code.
* The Krawtchouk polynomials and their first values.
* The distance distribution of a code.
* The MacWilliams identity, the dual weight distribution by Krawtchouk polynomials, the
  nonnegative transform of a distance distribution, and the weights of the extended Golay codes.

Not stated here: the computation of the weight distribution by enumeration, the orthogonality of
the Krawtchouk polynomials and recurrence and the algorithms for their table
and for the MacWilliams transform, the weights of MDS codes, the power moments, Gleason's
theorem and the length of doubly even self-dual codes, the bound of Mallows and Sloane, and the
linear programming bound of Delsarte with its algorithm and the bound of McEliece, Rodemich,
Rumsey and Welch.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset Matrix

section Weights

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- **Weight distribution.** Let `C` be a linear code of length `n` over `𝔽_q`, and let `A_i` be
the number of codewords of Hamming weight `i`. The list `(A_0, A_1, ..., A_n)` is the weight
distribution of `C`.

In Lean: the list is the function `i ↦ A_i`, which is 0 for `i > n`. -/
@[book "def:macw-weight-distribution"]
noncomputable def weightDistBook (C : Submodule F (Fin n → F)) (i : ℕ) : ℕ :=
  ((codeWordsBook C).filter (fun c => hammingNorm c = i)).card

theorem sum_weight_book {R : Type*} [AddCommMonoid R] (C : Submodule F (Fin n → F))
    (f : ℕ → R) :
    ∑ c ∈ codeWordsBook C, f (hammingNorm c) =
      ∑ i ∈ range (n + 1), weightDistBook C i • f i := by
  have hmaps : ∀ c ∈ codeWordsBook C, hammingNorm c ∈ range (n + 1) := by
    intro c _
    have := hammingNorm_le_card_fintype (x := c)
    rw [Fintype.card_fin] at this
    exact mem_range.2 (Nat.lt_succ_of_le this)
  rw [← sum_fiberwise_of_maps_to' hmaps f]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const]
  rfl

/-- **Weight enumerator.** The weight enumerator of `C` is the polynomial
`W_C(x, y) = ∑_{c ∈ C} x ^ (n - wt(c)) y ^ wt(c) = ∑_{i = 0}^{n} A_i x ^ (n - i) y ^ i`.

In Lean: a polynomial in the two variables `x = X 0` and `y = X 1` with integer coefficients.
The second form is `weightEnumBook_eq`. -/
@[book "def:macw-weight-enumerator"]
noncomputable def weightEnumBook (C : Submodule F (Fin n → F)) : MvPolynomial (Fin 2) ℤ :=
  ∑ c ∈ codeWordsBook C,
    MvPolynomial.X 0 ^ (n - hammingNorm c) * MvPolynomial.X 1 ^ hammingNorm c

theorem weightEnumBook_eq (C : Submodule F (Fin n → F)) :
    weightEnumBook C = ∑ i ∈ range (n + 1),
      (weightDistBook C i : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 ^ (n - i) *
        MvPolynomial.X 1 ^ i := by
  rw [weightEnumBook,
    sum_weight_book C (fun i => MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i)]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, mul_assoc]

theorem weightDistBook_zero (C : Submodule F (Fin n → F)) : weightDistBook C 0 = 1 := by
  rw [weightDistBook, card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp only [mem_filter, mem_codeWordsBook, hammingNorm_eq_zero, mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ C.zero_mem, h⟩⟩

theorem sum_Icc_one_book (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range (n + 1), f i - f 0 := by
  have h : Icc 1 n = (range (n + 1)).erase 0 := by
    ext i
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  rw [h, sum_erase_eq_sub (by simp)]

/-- **The probability of an undetected error.** Let `C` be a binary linear code of length `n`.
A codeword is sent over a binary symmetric channel with crossover probability `p`. The
probability that a different codeword arrives is the same for every sent codeword, namely
`P_ud(C, p) = ∑_{i = 1}^{n} A_i p ^ i (1 - p) ^ (n - i) = W_C(1 - p, p) - (1 - p) ^ n`.

In Lean: the probability for the sent codeword `c` is the sum of `P(c' | c)` (`bscProbBook`)
over the codewords `c' ≠ c`; it equals the sum in the middle, which does not depend on `c`. -/
@[book "prop:macw-undetected"]
theorem macw_undetected_book (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (p : ℝ)
    {c : Fin n → ZMod 2} (hc : c ∈ C) :
    ∑ c' ∈ (codeWordsBook C).erase c, bscProbBook p c c' =
        ∑ i ∈ Icc 1 n, (weightDistBook C i : ℝ) * p ^ i * (1 - p) ^ (n - i) ∧
      ∑ i ∈ Icc 1 n, (weightDistBook C i : ℝ) * p ^ i * (1 - p) ^ (n - i) =
        MvPolynomial.aeval ![1 - p, p] (weightEnumBook C) - (1 - p) ^ n := by
  have h0 : (0 : Fin n → ZMod 2) ∈ codeWordsBook C := mem_codeWordsBook.2 C.zero_mem
  have hsum : ∑ c' ∈ (codeWordsBook C).erase c, bscProbBook p c c' =
      ∑ u ∈ (codeWordsBook C).erase 0, p ^ hammingNorm u * (1 - p) ^ (n - hammingNorm u) := by
    refine sum_bij' (fun c' _ => c - c') (fun u _ => c - u) ?_ ?_ ?_ ?_ ?_
    · intro c' hc'
      rw [mem_erase, mem_codeWordsBook] at hc' ⊢
      exact ⟨sub_ne_zero.2 (Ne.symm hc'.1), C.sub_mem hc hc'.2⟩
    · intro u hu
      rw [mem_erase, mem_codeWordsBook] at hu ⊢
      exact ⟨fun h => hu.1 (by simpa using h), C.sub_mem hc hu.2⟩
    · intro c' _
      exact sub_sub_cancel c c'
    · intro u _
      exact sub_sub_cancel c u
    · intro c' _
      rw [bscProbBook_eq, hammingDist_eq_hammingNorm_sub_book]
  have hfull : ∑ u ∈ codeWordsBook C, p ^ hammingNorm u * (1 - p) ^ (n - hammingNorm u) =
      ∑ i ∈ range (n + 1), (weightDistBook C i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
    rw [sum_weight_book C (fun i => p ^ i * (1 - p) ^ (n - i))]
    refine sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul, mul_assoc]
  have hmid := sum_Icc_one_book (n := n)
    (fun i => (weightDistBook C i : ℝ) * p ^ i * (1 - p) ^ (n - i))
  simp only [weightDistBook_zero, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hmid
  refine ⟨?_, ?_⟩
  · rw [hsum, sum_erase_eq_sub h0, hfull, hmid]
    simp
  · rw [hmid, weightEnumBook_eq, map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

end Weights

section Characters

/-- **Additive character.** An additive character of a finite field `𝔽_q` is a map `χ` from
`𝔽_q` to the nonzero complex numbers with `χ(a + b) = χ(a) χ(b)` for all `a, b ∈ 𝔽_q`. It is
trivial if `χ(a) = 1` for all `a`.

In Lean: Mathlib's `AddChar F ℂ`, which asks `χ(0) = 1` in place of nonzero values;
`addChar_iff_book` shows that the two conditions give the same maps. Triviality is
`IsTrivialCharBook`. -/
@[book "def:macw-character"]
abbrev AddCharBook (F : Type*) [AddMonoid F] : Type _ :=
  AddChar F ℂ

/-- A character is trivial if `χ(a) = 1` for all `a`. -/
def IsTrivialCharBook {F : Type*} [AddMonoid F] (χ : AddChar F ℂ) : Prop :=
  ∀ a, χ a = 1

theorem addChar_iff_book {F : Type*} [AddGroup F] (f : F → ℂ) :
    ((∀ a, f a ≠ 0) ∧ ∀ a b, f (a + b) = f a * f b) ↔ ∃ χ : AddChar F ℂ, ⇑χ = f := by
  constructor
  · rintro ⟨h0, hadd⟩
    have h00 : f 0 = 1 := by
      have := hadd 0 0
      rw [add_zero] at this
      exact (mul_eq_left₀ (h0 0)).1 this.symm
    exact ⟨{ toFun := f, map_zero_eq_one' := h00, map_add_eq_mul' := hadd }, rfl⟩
  · rintro ⟨χ, rfl⟩
    refine ⟨fun a h => ?_, χ.map_add_eq_mul⟩
    have := χ.map_add_eq_mul a (-a)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
    exact one_ne_zero this

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- The character `χ_a(x) = ω ^ Tr(a x)`, where `ω = e ^ (2 π i / p)` and `Tr` is the trace
from `𝔽_q` to `𝔽_p`. -/
noncomputable def traceCharBook (a : F) : AddChar F ℂ :=
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ZMod.stdAddChar.compAddMonoidHom
    ((Algebra.trace (ZMod p) F).toAddMonoidHom.comp (AddMonoidHom.mulLeft a))

/-- **All additive characters.** The maps `χ_a` with `a ∈ 𝔽_q` are `q` different additive
characters of `𝔽_q`, and there are no others. Only `χ_0` is trivial.

In Lean: `p` is the characteristic, `𝔽_q` is an algebra over `ZMod p`, and `χ_a` is
`traceCharBook p a`, the standard character of `ZMod p` after `x ↦ Tr(a x)`. That the `χ_a` are
all different and that there are no others is the statement that `a ↦ χ_a` is bijective. -/
@[book "prop:macw-characters-all"]
theorem macw_characters_all_book [Finite F] :
    Function.Bijective (traceCharBook p : F → AddChar F ℂ) ∧
      ∀ a : F, IsTrivialCharBook (traceCharBook p a) ↔ a = 0 := by
  let := Fintype.ofFinite F
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hap : ∀ a x : F,
      traceCharBook p a x = ZMod.stdAddChar (Algebra.trace (ZMod p) F (a * x)) :=
    fun a x => rfl
  have htriv : ∀ a : F, IsTrivialCharBook (traceCharBook p a) ↔ a = 0 := by
    intro a
    constructor
    · intro h
      have hzero : ∀ x : F, Algebra.trace (ZMod p) F (a * x) = 0 := by
        intro x
        apply ZMod.injective_stdAddChar
        rw [AddChar.map_zero_eq_one, ← hap]
        exact h x
      obtain ⟨b, -, hb⟩ := trace_functionals_book (ZMod p) F 0
      have h1 := hb a (fun x => by rw [LinearMap.zero_apply, hzero])
      have h2 := hb 0 (fun x => by rw [LinearMap.zero_apply, zero_mul, map_zero])
      exact h1.trans h2.symm
    · rintro rfl x
      rw [hap, zero_mul, map_zero, AddChar.map_zero_eq_one]
  have hinj : Function.Injective (traceCharBook p : F → AddChar F ℂ) := by
    intro a b hab
    have hsub : IsTrivialCharBook (traceCharBook p (a - b)) := by
      intro x
      have hx := DFunLike.congr_fun hab x
      rw [hap, hap] at hx
      rw [hap, sub_mul, map_sub, ZMod.injective_stdAddChar hx, sub_self,
        AddChar.map_zero_eq_one]
    exact sub_eq_zero.1 ((htriv _).1 hsub)
  refine ⟨(Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, AddChar.card_eq.symm⟩, htriv⟩

/-- **The sum of a character.** Let `χ` be an additive character of `𝔽_q`. Then
`∑_{x ∈ 𝔽_q} χ(x)` is `q` if `χ` is trivial, and 0 if not.

In Lean: the statement holds for every finite additive group in place of `𝔽_q`. -/
@[book "prop:macw-character-sum"]
theorem macw_character_sum_book {G : Type*} [AddGroup G] [Fintype G] (χ : AddChar G ℂ) :
    (IsTrivialCharBook χ → ∑ x, χ x = Fintype.card G) ∧
      (¬ IsTrivialCharBook χ → ∑ x, χ x = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [sum_congr rfl (fun x _ => h x)]
    simp
  · exact AddChar.sum_eq_zero_iff_ne_zero.2 (fun h0 => h (AddChar.eq_zero_iff.1 h0))

/-- **The sum over a code.** Let `C` be a linear code of length `n` over `𝔽_q`, let
`v ∈ 𝔽_q^n`, and let `χ` be a nontrivial additive character of `𝔽_q`. Then
`∑_{u ∈ C} χ(u · v)` is `|C|` if `v ∈ C^⊥`, and 0 if `v ∉ C^⊥`. -/
@[book "prop:macw-code-sum"]
theorem macw_code_sum_book {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (v : Fin n → F) (χ : AddChar F ℂ)
    (hχ : ¬ IsTrivialCharBook χ) :
    (v ∈ dualBook C → ∑ u ∈ codeWordsBook C, χ (u ⬝ᵥ v) = (codeWordsBook C).card) ∧
      (v ∉ dualBook C → ∑ u ∈ codeWordsBook C, χ (u ⬝ᵥ v) = 0) := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_codeWordsBook] at hu
    rw [dotProduct_comm, (mem_dualBook.1 hv) u hu, AddChar.map_zero_eq_one]
  · rw [mem_dualBook] at hv
    obtain ⟨u0, hu0, hne⟩ : ∃ u0 ∈ C, v ⬝ᵥ u0 ≠ 0 := by
      simpa only [not_forall, exists_prop] using hv
    obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
      simpa only [IsTrivialCharBook, not_forall] using hχ
    have hne' : u0 ⬝ᵥ v ≠ 0 := by rwa [dotProduct_comm]
    set w := (a / (u0 ⬝ᵥ v)) • u0 with hwdef
    have hw : w ∈ C := C.smul_mem _ hu0
    have hwv : w ⬝ᵥ v = a := by
      rw [hwdef, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hne']
    set S := ∑ u ∈ codeWordsBook C, χ (u ⬝ᵥ v) with hSdef
    have key : S = χ a * S := by
      calc S = ∑ u ∈ codeWordsBook C, χ ((u + w) ⬝ᵥ v) := by
            refine sum_bij' (fun u _ => u - w) (fun u _ => u + w) ?_ ?_ ?_ ?_ ?_
            · intro u hu
              rw [mem_codeWordsBook] at hu ⊢
              exact C.sub_mem hu hw
            · intro u hu
              rw [mem_codeWordsBook] at hu ⊢
              exact C.add_mem hu hw
            · intro u _
              exact sub_add_cancel u w
            · intro u _
              exact add_sub_cancel_right u w
            · intro u _
              rw [sub_add_cancel]
        _ = χ a * S := by
            rw [hSdef, mul_sum]
            refine sum_congr rfl fun u _ => ?_
            rw [add_dotProduct, hwv, AddChar.map_add_eq_mul, mul_comm]
    have h1 : (1 - χ a) * S = 0 := by
      rw [sub_mul, one_mul, ← key, sub_self]
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (sub_eq_zero.1 h).symm ha
    · exact h

end Characters

section Krawtchouk

/-- The polynomial `C(X, j) = X (X - 1) ... (X - j + 1) / j!`. -/
noncomputable def binomPolyBook (j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j.factorial : ℚ)⁻¹) * descPochhammer ℚ j

/-- **Krawtchouk polynomials.** Let `n ≥ 1`, `q ≥ 2` and `0 ≤ k ≤ n` be integers. The
Krawtchouk polynomial of degree `k` is
`K_k(X) = ∑_{j = 0}^{k} (-1) ^ j (q - 1) ^ (k - j) C(X, j) C(n - X, k - j)`,
where `C(X, j) = X (X - 1) ... (X - j + 1) / j!`.

In Lean: a polynomial with rational coefficients; the definition does not need the conditions
on `n`, `q` and `k`. -/
@[book "def:macw-krawtchouk"]
noncomputable def krawtchoukBook (n q k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (k + 1), Polynomial.C ((-1) ^ j * ((q : ℚ) - 1) ^ (k - j)) * binomPolyBook j *
    (binomPolyBook (k - j)).comp (Polynomial.C (n : ℚ) - Polynomial.X)

/-- **The first values.** We have `K_0 = 1`, `K_1(X) = (q - 1) n - q X` and
`K_k(0) = C(n, k) (q - 1) ^ k`. -/
@[book "prop:macw-k1"]
theorem macw_k1_book (n q : ℕ) :
    krawtchoukBook n q 0 = 1 ∧
      krawtchoukBook n q 1 =
        Polynomial.C (((q : ℚ) - 1) * n) - Polynomial.C (q : ℚ) * Polynomial.X ∧
      ∀ k, (krawtchoukBook n q k).eval 0 = (n.choose k : ℚ) * ((q : ℚ) - 1) ^ k := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · simp [krawtchoukBook, binomPolyBook]
  · simp [krawtchoukBook, binomPolyBook, sum_range_succ, descPochhammer_one]
    ring
  · rw [krawtchoukBook, Polynomial.eval_finsetSum, sum_eq_single 0]
    · have hk : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      simp only [binomPolyBook, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, sub_zero, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, pow_zero, one_mul,
        Nat.factorial_zero, Nat.cast_one, inv_one, descPochhammer_zero,
        Nat.sub_zero, mul_one]
      rw [inv_mul_cancel_left₀ hk, mul_comm]
    · intro j _ hj
      simp [binomPolyBook, hj]
    · intro h
      simp at h

end Krawtchouk

section Distance

/-- **Distance distribution.** Let `C` be a nonempty set of words of length `n` over an alphabet
with `q ≥ 2` letters. Its distance distribution is `(A_0, ..., A_n)`, where `A_i` is `1/|C|`
times the number of pairs `(u, u') ∈ C × C` with `d(u, u') = i`.

In Lean: the list is the function `i ↦ A_i` with rational values; the definition does not need
the conditions on `C` and `q`. -/
@[book "def:macw-distance-distribution"]
noncomputable def distDistBook {A : Type*} [DecidableEq A] {n : ℕ} (C : Finset (Fin n → A))
    (i : ℕ) : ℚ :=
  ((C ×ˢ C).filter (fun uv => hammingDist uv.1 uv.2 = i)).card / C.card

end Distance

section Transform

/-- The character sum behind the identity of MacWilliams: the sum over all words `v` of
`χ(u · v) x ^ (n - wt v) y ^ wt v`. -/
theorem sum_char_weight_book {R S : Type*} [CommRing R] [Fintype R] [DecidableEq R] [CommRing S]
    [Algebra ℂ S] {n : ℕ} {χ : AddChar R ℂ} (hχ : χ.IsPrimitive) (u : Fin n → R) (x y : S) :
    ∑ v : Fin n → R, algebraMap ℂ S (χ (u ⬝ᵥ v)) *
        (x ^ (n - hammingNorm v) * y ^ hammingNorm v) =
      (x + ((Fintype.card R : S) - 1) * y) ^ (n - hammingNorm u) * (x - y) ^ hammingNorm u := by
  have hprod : ∀ (v : Fin n → R) (a b : S), a ^ (n - hammingNorm v) * b ^ hammingNorm v =
      ∏ i, if v i = 0 then a else b := by
    intro v a b
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v i = 0)
    rw [card_univ, Fintype.card_fin] at h2
    have h1 : #(univ.filter fun i => ¬ v i = 0) = hammingNorm v := rfl
    rw [prod_ite, prod_const, prod_const, h1,
      show #(univ.filter fun i => v i = 0) = n - hammingNorm v by omega]
  have hone : ∀ c : R, ∑ a : R, algebraMap ℂ S (χ (c * a)) * (if a = 0 then x else y) =
      if c = 0 then x + ((Fintype.card R : S) - 1) * y else x - y := by
    intro c
    have hs := AddChar.sum_mulShift c hχ
    have e : ∀ a : R, algebraMap ℂ S (χ (c * a)) * (if a = 0 then x else y) =
        algebraMap ℂ S (χ (a * c)) * y + if a = 0 then x - y else 0 := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · simp [ha, mul_comm c a]
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, ← sum_mul, ← map_sum, hs]
    split_ifs
    · simp only [map_natCast, sum_ite_eq', mem_univ, ite_true]
      ring
    · simp
  rw [hprod u]
  calc _ = ∑ v : Fin n → R, ∏ i, algebraMap ℂ S (χ (u i * v i)) * (if v i = 0 then x else y) := by
        refine sum_congr rfl fun v _ => ?_
        have hs : χ (∑ i, u i * v i) = ∏ i, χ (u i * v i) :=
          map_prod χ.toMonoidHom (fun i => Multiplicative.ofAdd (u i * v i)) univ
        rw [hprod v, prod_mul_distrib, dotProduct, hs, map_prod]
    _ = ∏ i, ∑ a : R, algebraMap ℂ S (χ (u i * a)) * (if a = 0 then x else y) :=
        (Fintype.prod_sum fun (i : Fin n) (a : R) =>
          algebraMap ℂ S (χ (u i * a)) * (if a = 0 then x else y)).symm
    _ = _ := prod_congr rfl fun i _ => hone (u i)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem exists_primitive_char_book (F : Type*) [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, χ.IsPrimitive ∧ ¬ IsTrivialCharBook χ := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let := ZMod.algebra F p
  have h1 : ¬ IsTrivialCharBook (traceCharBook p (1 : F)) :=
    fun h => one_ne_zero (((macw_characters_all_book p).2 (1 : F)).1 h)
  exact ⟨_, AddChar.IsPrimitive.of_ne_one fun h => h1 fun a => by rw [h, one_apply], h1⟩

/-- The identity of MacWilliams with values in any commutative algebra over `ℂ`. -/
theorem macw_identity_aux_book {S : Type*} [CommRing S] [Algebra ℂ S]
    (C : Submodule F (Fin n → F)) (x y : S) :
    ∑ u ∈ codeWordsBook C,
        (x + ((Fintype.card F : S) - 1) * y) ^ (n - hammingNorm u) * (x - y) ^ hammingNorm u =
      (codeWordsBook C).card *
        ∑ v ∈ codeWordsBook (dualBook C), x ^ (n - hammingNorm v) * y ^ hammingNorm v := by
  classical
  obtain ⟨χ, hχ, hχ1⟩ := exists_primitive_char_book F
  have hmem : codeWordsBook (dualBook C) = univ.filter fun v => v ∈ dualBook C := by
    ext v
    rw [mem_codeWordsBook, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [sum_congr rfl fun u _ => (sum_char_weight_book hχ u x y).symm, sum_comm, hmem, sum_filter,
    mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, ← map_sum]
  have h := macw_code_sum_book C v χ hχ1
  split_ifs with hv
  · rw [h.1 hv, map_natCast]
  · rw [h.2 hv, map_zero, zero_mul, mul_zero]

/-- **MacWilliams identity.** Let `C` be a linear code of length `n` over `𝔽_q`. Then
`W_{C^⊥}(x, y) = (1 / |C|) W_C(x + (q - 1) y, x - y)`. This is the MacWilliams identity.

In Lean: the coefficients are integers, so the identity is multiplied by `|C|`. The value of a
polynomial at two polynomials is `MvPolynomial.bind₁`. -/
@[book "thm:macw-identity"]
theorem macw_identity_book (C : Submodule F (Fin n → F)) :
    ((codeWordsBook C).card : MvPolynomial (Fin 2) ℤ) * weightEnumBook (dualBook C) =
      MvPolynomial.bind₁
        ![MvPolynomial.X 0 + ((Fintype.card F : MvPolynomial (Fin 2) ℤ) - 1) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1] (weightEnumBook C) := by
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  have h := macw_identity_aux_book C (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)
    (MvPolynomial.X 1)
  simp only [weightEnumBook, map_mul, map_sum, map_pow, map_natCast, MvPolynomial.map_X,
    MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
    map_one]
  exact h.symm

theorem eval_binomPolyBook (i j : ℕ) : (binomPolyBook j).eval (i : ℚ) = i.choose j := by
  have hk : ((j.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [binomPolyBook, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀ hk]

/-- The value of a Krawtchouk polynomial at an integer `i ≤ n` is a coefficient of the
polynomial `(1 + (q - 1) z) ^ (n - i) (1 - z) ^ i`. -/
theorem eval_krawtchoukBook {n i : ℕ} (hi : i ≤ n) (q k : ℕ) :
    (krawtchoukBook n q k).eval (i : ℚ) =
      ((1 + Polynomial.C ((q : ℚ) - 1) * Polynomial.X) ^ (n - i) *
        (1 - Polynomial.X) ^ i : Polynomial ℚ).coeff k := by
  have h1 : ∀ j, ((1 - Polynomial.X) ^ i : Polynomial ℚ).coeff j = (-1) ^ j * i.choose j := by
    intro j
    have e : (1 - Polynomial.X : Polynomial ℚ) =
        (1 + Polynomial.X).comp (Polynomial.C (-1) * Polynomial.X) := by
      simp [sub_eq_add_neg]
    rw [e, ← Polynomial.pow_comp, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow,
      mul_comm]
  have h2 : ∀ j, ((1 + Polynomial.C ((q : ℚ) - 1) * Polynomial.X) ^ (n - i) :
      Polynomial ℚ).coeff j = ((q : ℚ) - 1) ^ j * (n - i).choose j := by
    intro j
    have e : (1 + Polynomial.C ((q : ℚ) - 1) * Polynomial.X : Polynomial ℚ) =
        (1 + Polynomial.X).comp (Polynomial.C ((q : ℚ) - 1) * Polynomial.X) := by simp
    rw [e, ← Polynomial.pow_comp, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow,
      mul_comm]
  rw [mul_comm, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, krawtchoukBook,
    Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [h1, h2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, eval_binomPolyBook]
  rw [← Nat.cast_sub hi, eval_binomPolyBook]
  ring

/-- **The dual weight distribution.** Let `C` be a linear code of length `n` over `𝔽_q` with
weight distribution `(A_i)`, and let `(A'_k)` be the weight distribution of `C^⊥`. Then
`A'_k = (1 / |C|) ∑_{i = 0}^{n} A_i K_k(i)` for `0 ≤ k ≤ n`. -/
@[book "thm:macw-krawtchouk"]
theorem macw_krawtchouk_book (C : Submodule F (Fin n → F)) {k : ℕ} (hk : k ≤ n) :
    (weightDistBook (dualBook C) k : ℚ) =
      1 / (codeWordsBook C).card *
        ∑ i ∈ range (n + 1),
          (weightDistBook C i : ℚ) * (krawtchoukBook n (Fintype.card F) k).eval (i : ℚ) := by
  have h := congrArg (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X])
    (macw_identity_book C)
  rw [weightEnumBook_eq, weightEnumBook_eq] at h
  simp only [map_mul, map_sum, map_pow, map_natCast, MvPolynomial.aeval_X,
    MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
    map_one, one_pow, mul_one] at h
  have hc := congrArg (fun P : Polynomial ℚ => P.coeff k) h
  have hC : ((codeWordsBook C).card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨0, mem_codeWordsBook.2 C.zero_mem⟩).ne'
  have hl : (((codeWordsBook C).card : Polynomial ℚ) * ∑ i ∈ range (n + 1),
      (weightDistBook (dualBook C) i : Polynomial ℚ) * Polynomial.X ^ i).coeff k =
      (codeWordsBook C).card * weightDistBook (dualBook C) k := by
    rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    rw [sum_eq_single_of_mem k (mem_range.2 (by omega))]
    · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro i _ hi
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (Ne.symm hi), mul_zero]
  have hr : ∀ i ∈ range (n + 1), (weightDistBook C i : ℚ) *
      (krawtchoukBook n (Fintype.card F) k).eval (i : ℚ) =
      ((weightDistBook C i : Polynomial ℚ) *
        (1 + ((Fintype.card F : Polynomial ℚ) - 1) * Polynomial.X) ^ (n - i) *
        (1 - Polynomial.X) ^ i).coeff k := by
    intro i hi
    rw [eval_krawtchoukBook (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_assoc,
      ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.C_sub, Polynomial.C_1,
      Polynomial.C_eq_natCast]
  rw [sum_congr rfl hr, ← Polynomial.finsetSum_coeff, eq_comm, one_div, inv_mul_eq_iff_eq_mul₀ hC,
    ← hl]
  exact hc.symm

/-- **The transform is nonnegative.** Let `(A_i)` be the distance distribution of a nonempty code
of length `n` over `q` letters. Then `∑_{i = 0}^{n} A_i K_k(i) ≥ 0` for `0 ≤ k ≤ n`.

In Lean: the statement holds also for the empty code, whose distance distribution is 0, and for
`k > n`. -/
@[book "prop:macw-lp-nonnegative"]
theorem macw_lp_nonnegative_book {A : Type*} [Fintype A] [DecidableEq A] (hA : 1 ≤ Fintype.card A)
    (C : Finset (Fin n → A)) (k : ℕ) :
    0 ≤ ∑ i ∈ range (n + 1),
      distDistBook C i * (krawtchoukBook n (Fintype.card A) k).eval (i : ℚ) := by
  set q := Fintype.card A with hq
  have : NeZero q := ⟨by omega⟩
  let e : A ≃ ZMod q := Fintype.equivOfCardEq (by rw [ZMod.card])
  let f : (Fin n → A) → Fin n → ZMod q := fun c i => e (c i)
  set K : ℕ → ℚ := fun i => (krawtchoukBook n q k).eval (i : ℚ)
  have hdist : ∀ u v : Fin n → A, hammingDist u v = hammingNorm (f u - f v) := by
    intro u v
    have h := hammingDist_comp (fun _ : Fin n => (e : A → ZMod q)) (x := v) (y := u)
      fun _ => e.injective
    rw [hammingDist_comm, ← h, hammingDist_eq_hammingNorm, neg_add_eq_sub]
  -- the value at a weight is a sum of characters
  have hK : ∀ w : Fin n → ZMod q, ((K (hammingNorm w) : ℚ) : ℂ) =
      ∑ v : Fin n → ZMod q with hammingNorm v = k, ZMod.stdAddChar (w ⬝ᵥ v) := by
    intro w
    have hw : hammingNorm w ≤ n := by
      simpa using hammingNorm_le_card_fintype (x := w)
    have h := congrArg (fun P : Polynomial ℂ => P.coeff k)
      (sum_char_weight_book (ZMod.isPrimitive_stdAddChar q) w (1 : Polynomial ℂ) Polynomial.X)
    simp only [Polynomial.finsetSum_coeff, one_pow, one_mul, ZMod.card] at h
    simp only [K]
    rw [eval_krawtchoukBook hw]
    have h3 : ((((1 + Polynomial.C ((q : ℚ) - 1) * Polynomial.X) ^ (n - hammingNorm w) *
        (1 - Polynomial.X) ^ hammingNorm w : Polynomial ℚ).coeff k : ℚ) : ℂ) =
        ((1 + ((q : Polynomial ℂ) - 1) * Polynomial.X) ^ (n - hammingNorm w) *
          (1 - Polynomial.X) ^ hammingNorm w).coeff k := by
      rw [← eq_ratCast (algebraMap ℚ ℂ), ← Polynomial.coeff_map]
      simp
    rw [h3, ← h, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    simp only [eq_comm (a := k), mul_ite, mul_one, mul_zero]
  -- the sum over the distances is a sum over pairs
  have hpairs : ∑ i ∈ range (n + 1), distDistBook C i * K i =
      (∑ uv ∈ C ×ˢ C, K (hammingDist uv.1 uv.2)) / C.card := by
    have hmaps : ∀ uv ∈ C ×ˢ C, hammingDist uv.1 uv.2 ∈ range (n + 1) := by
      intro uv _
      have := hammingDist_le_card_fintype (x := uv.1) (y := uv.2)
      rw [Fintype.card_fin] at this
      exact mem_range.2 (Nat.lt_succ_of_le this)
    rw [← sum_fiberwise_of_maps_to' hmaps K, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_const, nsmul_eq_mul, distDistBook]
    ring
  rw [hpairs]
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have hsq : ((∑ uv ∈ C ×ˢ C, K (hammingDist uv.1 uv.2) : ℚ) : ℂ) =
      ((∑ v : Fin n → ZMod q with hammingNorm v = k,
        ‖∑ u ∈ C, ZMod.stdAddChar (f u ⬝ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc _ = ∑ uv ∈ C ×ˢ C, ∑ v : Fin n → ZMod q with hammingNorm v = k,
          ZMod.stdAddChar ((f uv.1 - f uv.2) ⬝ᵥ v) :=
          sum_congr rfl fun uv _ => by rw [hdist, hK]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [← Complex.mul_conj', map_sum, sum_mul_sum, ← sum_product']
          refine sum_congr rfl fun uv _ => ?_
          rw [sub_dotProduct, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have h0 : (0 : ℝ) ≤ ((∑ uv ∈ C ×ˢ C, K (hammingDist uv.1 uv.2) : ℚ) : ℝ) := by
    have h1 : ((∑ uv ∈ C ×ˢ C, K (hammingDist uv.1 uv.2) : ℚ) : ℝ) =
        ∑ v : Fin n → ZMod q with hammingNorm v = k,
          ‖∑ u ∈ C, ZMod.stdAddChar (f u ⬝ᵥ v)‖ ^ 2 := by
      exact_mod_cast hsq
    rw [h1]
    exact sum_nonneg fun _ _ => by positivity
  exact_mod_cast h0

theorem weightDistBook_eq_zero {C : Submodule F (Fin n → F)} {i : ℕ}
    (h : ∀ c ∈ C, hammingNorm c ≠ i) : weightDistBook C i = 0 := by
  rw [weightDistBook, card_eq_zero, filter_eq_empty_iff]
  exact fun c hc => h c (mem_codeWordsBook.1 hc)

/-- **The weights of the extended Golay codes.** The nonzero numbers of the weight
distributions are as follows.

1. For `G_24`: `A_0 = A_24 = 1`, `A_8 = A_16 = 759` and `A_12 = 2576`.
2. For `G_12`: `A_0 = 1`, `A_6 = 264`, `A_9 = 440` and `A_12 = 24`.

In Lean: the last statement of each part says that all other numbers are 0. -/
@[book "prop:macw-golay-weights"]
theorem macw_golay_weights_book :
    (weightDistBook golay24Book 0 = 1 ∧ weightDistBook golay24Book 24 = 1 ∧
      weightDistBook golay24Book 8 = 759 ∧ weightDistBook golay24Book 16 = 759 ∧
      weightDistBook golay24Book 12 = 2576 ∧
      ∀ i ∉ ({0, 8, 12, 16, 24} : Finset ℕ), weightDistBook golay24Book i = 0) ∧
    weightDistBook golay12Book 0 = 1 ∧ weightDistBook golay12Book 6 = 264 ∧
      weightDistBook golay12Book 9 = 440 ∧ weightDistBook golay12Book 12 = 24 ∧
      ∀ i ∉ ({0, 6, 9, 12} : Finset ℕ), weightDistBook golay12Book i = 0 := by
  refine ⟨⟨weightDistBook_zero _, ?_, ?_, ?_, ?_, fun i hi => weightDistBook_eq_zero ?_⟩,
    weightDistBook_zero _, ?_, ?_, ?_, fun i hi => weightDistBook_eq_zero ?_⟩
  · exact golay24_counts_book.2.2.2
  · exact golay24_counts_book.1
  · exact golay24_counts_book.2.2.1
  · exact golay24_counts_book.2.1
  · rintro c hc rfl
    exact hi (by simpa using golay24_weights_book hc)
  · exact golay12_counts_book.1
  · exact golay12_counts_book.2.1
  · exact golay12_counts_book.2.2
  · rintro c hc rfl
    exact hi (by simpa using golay12_weights_book hc)

end Transform

end Math3.D5
