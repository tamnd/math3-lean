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

Not stated here: the computation of the weight distribution by enumeration, the MacWilliams
identity and its examples, the weights of the extended Golay codes, the dual weight distribution
by Krawtchouk polynomials, their orthogonality and recurrence and the algorithms for their table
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

end Math3.D5
