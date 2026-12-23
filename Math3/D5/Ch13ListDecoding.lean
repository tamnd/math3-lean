/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Math3.D5.Ch01Codes

/-!
# D5 Chapter 13: List decoding

This module states and proves results of Chapter 13 of the volume D5.

* The decoding radius of a decoder and list decodable codes.
* The Johnson radius `J_q(δ)` lies between `δ / 2` and `δ`.
* The weighted degree of a polynomial in two variables, and the count of monomials of small
  weighted degree.
* Many agreements of a polynomial `f` with the interpolation points give the factor `y - f(x)`.
* Hasse derivatives and the multiplicity of a polynomial at a point. Multiplicity along a curve,
  and many zeros with multiplicity give the factor `y - f(x)`.
* The degree and the radius of the Guruswami-Sudan decoder for a multiplicity.
* The count of monomials in closed form, the interpolation polynomial through `n` points, the
  choice of the parameters, and the Sudan decoder with its correctness.

A polynomial `Q(x, y)` is `Q : F[X][X]`: a polynomial in `y` whose coefficients `Q.coeff j` are
polynomials in `x`. So `Q(a, b)` is `evalEval a b Q`, and `Q(x, f(x))` is `Q.eval f`.

Not stated here: the Johnson bound and its form for Reed-Solomon codes, the Elias-Bassalygo
bound, the list decoding capacity theorem and its converse, the Guruswami-Sudan decoder with its
correctness, the linear conditions for the multiplicity and the interpolation algorithm, the
Roth-Ruckenstein algorithm, the running time, and the codes of Parvaresh and
Vardy and folded Reed-Solomon codes.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset Polynomial

section Radius

variable {A : Type*} [DecidableEq A] {n : ℕ}

/-- **Decoding radius.** Let `C ⊆ A^n` be a code. Let a decoder map each word `y ∈ A^n` to a
finite set of codewords, where the empty set is a failure. Its decoding radius is the largest
`e ≤ n` with this property: for all `c ∈ C` and all `y` with `d(y, c) ≤ e`, the answer for `y`
contains `c`.

In Lean: the decoder is a function `dec` from words to finite sets of words. The value is the
supremum of the set of good `e ≤ n`. If no `e` is good, the value is `0`
(`decRadiusBook_spec` and `le_decRadiusBook` give the largest good `e` when there is one). -/
@[book "def:ldec-radius"]
noncomputable def decRadiusBook (C : Finset (Fin n → A))
    (dec : (Fin n → A) → Finset (Fin n → A)) : ℕ :=
  sSup {e | e ≤ n ∧ ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ e → c ∈ dec y}

/-- Each good `e ≤ n` is at most the decoding radius. -/
theorem le_decRadiusBook {C : Finset (Fin n → A)} {dec : (Fin n → A) → Finset (Fin n → A)}
    {e : ℕ} (he : e ≤ n) (h : ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ e → c ∈ dec y) :
    e ≤ decRadiusBook C dec := by
  have hb : BddAbove
      {x | x ≤ n ∧ ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ x → c ∈ dec y} :=
    ⟨n, fun _ hx => hx.1⟩
  have hm : e ∈ {x | x ≤ n ∧ ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ x → c ∈ dec y} :=
    ⟨he, h⟩
  exact le_csSup hb hm

/-- If some `e ≤ n` is good, then the decoding radius is good. -/
theorem decRadiusBook_spec {C : Finset (Fin n → A)} {dec : (Fin n → A) → Finset (Fin n → A)}
    {e : ℕ} (he : e ≤ n) (h : ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ e → c ∈ dec y) :
    decRadiusBook C dec ≤ n ∧
      ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ decRadiusBook C dec → c ∈ dec y := by
  have hne : Set.Nonempty
      {x | x ≤ n ∧ ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ x → c ∈ dec y} :=
    ⟨e, he, h⟩
  have hfin : Set.Finite
      {x | x ≤ n ∧ ∀ c ∈ C, ∀ y : Fin n → A, hammingDist y c ≤ x → c ∈ dec y} :=
    (Set.finite_Iic n).subset fun _ hx => hx.1
  exact hne.csSup_mem hfin

/-- The codewords of `C` in the ball `B(y, e)`. -/
def listBallBook (C : Finset (Fin n → A)) (y : Fin n → A) (e : ℕ) : Finset (Fin n → A) :=
  C.filter fun c => hammingDist y c ≤ e

/-- **List decoding.** List decoding of a code `C` with radius `e` maps a word `y` to the list of
all codewords in the ball `B(y, e)`. Let `0 ≤ ρ ≤ 1`, and let `L ≥ 1` be an integer. A code
`C ⊆ A^n` is a `(ρ, L)`-list decodable code if `|C ∩ B(y, ⌊ρ n⌋)| ≤ L` for every `y ∈ A^n`.

In Lean: the list of list decoding is `listBallBook C y e`. The conditions `0 ≤ ρ ≤ 1` and
`L ≥ 1` are not part of the definition. -/
@[book "def:ldec-list-decodable"]
def IsListDecodableBook (C : Finset (Fin n → A)) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ y : Fin n → A, #(listBallBook C y ⌊ρ * n⌋₊) ≤ L

end Radius

section Johnson

/-- The Johnson radius `J_q(δ) = θ (1 - √(1 - δ / θ))` with `θ = 1 - 1 / q`. -/
noncomputable def johnsonBook (q δ : ℝ) : ℝ :=
  (1 - 1 / q) * (1 - Real.sqrt (1 - δ / (1 - 1 / q)))

/-- **Between half and all of the distance.** Let `0 < δ ≤ θ`. Then `δ / 2 < J_q(δ) ≤ δ`, and
`J_q(δ) = δ` only for `δ = θ`.

In Lean: `θ = 1 - 1 / q` with a real `q ≥ 2`. -/
@[book "prop:ldec-johnson-range"]
theorem ldec_johnson_range_book {q δ : ℝ} (hq : 2 ≤ q) (hδ : 0 < δ) (hδθ : δ ≤ 1 - 1 / q) :
    δ / 2 < johnsonBook q δ ∧ johnsonBook q δ ≤ δ ∧
      (johnsonBook q δ = δ ↔ δ = 1 - 1 / q) := by
  have hq1 : 1 / q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hθ : 0 < 1 - 1 / q := by linarith
  set θ := 1 - 1 / q
  set s := Real.sqrt (1 - δ / θ)
  have hpos : 0 < δ / θ := div_pos hδ hθ
  have hle : δ / θ ≤ 1 := (div_le_one hθ).2 hδθ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - δ / θ := Real.sq_sqrt (by linarith)
  have hde : δ = θ * (1 - s ^ 2) := by
    rw [hs2, sub_sub_cancel, mul_div_assoc', mul_div_cancel_left₀ _ hθ.ne']
  have hs1 : s < 1 := by nlinarith
  have hJ : johnsonBook q δ = θ * (1 - s) := rfl
  have hp : 0 < θ * (1 - s) := mul_pos hθ (by linarith)
  rw [hJ]
  refine ⟨by nlinarith [mul_pos hp (sub_pos.2 hs1)], by nlinarith [mul_nonneg hp.le hs0],
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : θ * (1 - s) * s = 0 := by
      rw [hde] at h
      linear_combination -h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 hp.ne'
    · rw [hde, h0]
      ring
  · have h0 : s ^ 2 = 0 := by rw [hs2, h, div_self hθ.ne', sub_self]
    rw [(pow_eq_zero_iff two_ne_zero).1 h0, h]
    ring

end Johnson

section Bivariate

variable {F : Type*}

/-- **Weighted degree.** Let `k ≥ 2`. The `(1, k - 1)`-weighted degree of the monomial `x^i y^j`
is `i + (k - 1) j`. The `(1, k - 1)`-weighted degree of a polynomial `Q(x, y) ≠ 0` is the largest
weighted degree of a monomial in `Q`. We write `N_k(D)` for the number of monomials of weighted
degree at most `D`.

In Lean: for each `j` with `Q.coeff j ≠ 0` the largest `i` with a monomial `x^i y^j` in `Q` is the
degree of `Q.coeff j`. The weighted degree of `0` is `0`, and `k` is any natural number. The
number `N_k(D)` is `monoCountBook k D`. -/
@[book "def:ldec-weighted-degree"]
noncomputable def wdegBook [Semiring F] (k : ℕ) (Q : F[X][X]) : ℕ :=
  Q.support.sup fun j => (Q.coeff j).natDegree + (k - 1) * j

/-- The number `N_k(D)` of the monomials `x^i y^j` with `i + (k - 1) j ≤ D`. For `k ≥ 2` each
such monomial has `i ≤ D` and `j ≤ D`. -/
def monoCountBook (k D : ℕ) : ℕ :=
  #((range (D + 1) ×ˢ range (D + 1)).filter fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ D)

/-- The monomials `x^i` with `i ≤ D` give `N_k(D) ≥ D + 1`. -/
theorem succ_le_monoCountBook (k D : ℕ) : D + 1 ≤ monoCountBook k D := by
  have h : (range (D + 1)).image (fun i => (i, 0)) ⊆
      (range (D + 1) ×ˢ range (D + 1)).filter fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ D := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    rw [mem_range] at hi
    simp only [mem_filter, mem_product, mem_range]
    omega
  have := card_le_card h
  rwa [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_range] at this

/-- The value of `Q(x, g(x))` at `a` is `Q` with `x = a` in the coefficients and `y = g(a)`. -/
theorem eval_eval_book [CommSemiring F] (Q : F[X][X]) (g : F[X]) (a : F) :
    (Q.eval g).eval a = Q.eval₂ (evalRingHom a) (g.eval a) := by
  refine Polynomial.induction_on' Q (fun p q hp hq => ?_) (fun j c => ?_)
  · rw [eval_add, eval_add, hp, hq, eval₂_add]
  · rw [eval_monomial, eval_mul, eval_pow, eval₂_monomial, coe_evalRingHom]

theorem evalEval_eq_book [CommSemiring F] (Q : F[X][X]) (a b : F) :
    evalEval a b Q = Q.eval₂ (evalRingHom a) b := by
  rw [evalEval, eval_eval_book, eval_C]

/-- If `deg f < k`, then the degree of `Q(x, f(x))` is at most the weighted degree of `Q`. -/
theorem natDegree_eval_le_wdegBook [CommSemiring F] {k : ℕ} (Q : F[X][X]) {f : F[X]}
    (hf : f.natDegree < k) : (Q.eval f).natDegree ≤ wdegBook k Q := by
  rw [eval_eq_sum]
  simp only [Polynomial.sum_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have h1 : j * f.natDegree ≤ (k - 1) * j := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right j (by omega)
  calc ((Q.coeff j) * f ^ j).natDegree ≤ (Q.coeff j).natDegree + (f ^ j).natDegree :=
        natDegree_mul_le
    _ ≤ (Q.coeff j).natDegree + (k - 1) * j :=
        Nat.add_le_add_left (natDegree_pow_le.trans h1) _
    _ ≤ wdegBook k Q := le_sup (f := fun j => (Q.coeff j).natDegree + (k - 1) * j) hj

/-- **Many agreements give a factor.** Let `k ≥ 2`, and let `Q ≠ 0` have weighted degree at most
`D` and `Q(α_i, y_i) = 0` for all `i`. If `deg f < k` and `f(α_i) = y_i` for more than `D`
indices `i`, then `y - f(x)` divides `Q(x, y)`.

In Lean: the points `α_i` are distinct (`α` is injective), as for a Reed-Solomon code. The
conditions `k ≥ 2` and `Q ≠ 0` are not used. -/
@[book "prop:ldec-divides"]
theorem ldec_divides_book [Field F] [DecidableEq F] {n k D : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) {y : Fin n → F} {Q : F[X][X]}
    (hQ : ∀ i, evalEval (α i) (y i) Q = 0) (hdeg : wdegBook k Q ≤ D) {f : F[X]}
    (hf : f.natDegree < k) (hagree : D < #(univ.filter fun i => f.eval (α i) = y i)) :
    (X - C f : F[X][X]) ∣ Q := by
  rw [dvd_iff_isRoot, IsRoot.def]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((univ.filter fun i => f.eval (α i) = y i).image α) (fun x hx => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [eval_eval_book, (mem_filter.1 hi).2, ← evalEval_eq_book]
    exact hQ i
  · rw [card_image_of_injective _ hα]
    exact (natDegree_eval_le_wdegBook Q hf).trans_lt (hdeg.trans_lt hagree)

/-- **Hasse derivative.** For `u, v ≥ 0` the `(u, v)`-th Hasse derivative of
`Q = ∑ q_{ij} x^i y^j` is
`Q^{[u,v]}(x, y) = ∑_{i ≥ u, j ≥ v} C(i, u) C(j, v) q_{ij} x^{i-u} y^{j-v}`.

In Lean: the sum runs over all monomials of `Q`. The terms with `i < u` or `j < v` are `0`, since
then the binomial coefficient is `0`.

Partial: The last sentence, that `Q^{[u,v]}(a, b)` is the coefficient of `x^u y^v` in
`Q(x + a, y + b)`, is left out. -/
@[book "def:ldec-hasse"]
noncomputable def hasseBook [Semiring F] (u v : ℕ) (Q : F[X][X]) : F[X][X] :=
  ∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
    monomial (j - v) (monomial (i - u) (((i.choose u * j.choose v : ℕ) : F) * (Q.coeff j).coeff i))

/-- The shifted polynomial `Q(x + a, y + b)`. -/
noncomputable def shiftBook [CommSemiring F] (a b : F) (Q : F[X][X]) : F[X][X] :=
  (Q.map (compRingHom (X + C a))).comp (X + C (C b))

/-- **Multiplicity at a point.** Let `Q ∈ F[x, y]` with `Q ≠ 0`. The multiplicity at a point
`(a, b) ∈ F^2` of `Q` is the least total degree `u + v` of a monomial `x^u y^v` in
`Q(x + a, y + b)`.

In Lean: `Q(x + a, y + b)` is `shiftBook a b Q`, and the coefficient of `x^u y^v` in it is
`((shiftBook a b Q).coeff v).coeff u`. For `Q = 0` the value is `0`. -/
@[book "def:ldec-multiplicity"]
noncomputable def multBook [CommSemiring F] (a b : F) (Q : F[X][X]) : ℕ :=
  sInf {d | ∃ u v, u + v = d ∧ ((shiftBook a b Q).coeff v).coeff u ≠ 0}

/-- **Multiplicity along a curve.** Let `Q ≠ 0` have multiplicity at least `r` at `(a, b)`, and
let `f ∈ F[x]` with `f(a) = b`. Then `(x - a)^r` divides `Q(x, f(x))`.

In Lean: `F` is a commutative ring, and the condition `Q ≠ 0` is not used. -/
@[book "prop:ldec-composition"]
theorem ldec_composition_book [CommRing F] {Q : F[X][X]} {a b : F} {r : ℕ}
    (hr : r ≤ multBook a b Q) {f : F[X]} (hf : f.eval a = b) :
    (X - C a) ^ r ∣ Q.eval f := by
  have hid : (compRingHom (X - C a)).comp (compRingHom (X + C a)) = RingHom.id F[X] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, coe_compRingHom_apply, coe_compRingHom_apply, comp_assoc]
    simp
  have hx : (X + C (C b) : F[X][X]).eval₂ (compRingHom (X - C a)) (f - C b) = f := by
    rw [eval₂_add, eval₂_X, eval₂_C, coe_compRingHom_apply, C_comp, sub_add_cancel]
  have key : Q.eval f = (shiftBook a b Q).eval₂ (compRingHom (X - C a)) (f - C b) := by
    rw [shiftBook, eval₂_comp, eval₂_map, hid, hx, eval₂_id]
  have hfa : X - C a ∣ f - C b := by
    rw [← hf]
    exact X_sub_C_dvd_sub_C_eval
  rw [key, eval₂_eq_sum]
  simp only [Polynomial.sum_def]
  refine dvd_sum fun v _ => ?_
  rw [coe_compRingHom_apply, comp_eq_sum_left]
  simp only [Polynomial.sum_def]
  rw [sum_mul]
  refine dvd_sum fun u hu => ?_
  have hmem : u + v ∈ {d | ∃ u v, u + v = d ∧ ((shiftBook a b Q).coeff v).coeff u ≠ 0} :=
    ⟨u, v, rfl, mem_support_iff.1 hu⟩
  have huv : r ≤ u + v := hr.trans (Nat.sInf_le hmem)
  calc (X - C a) ^ r ∣ (X - C a) ^ (u + v) := pow_dvd_pow _ huv
    _ = (X - C a) ^ u * (X - C a) ^ v := pow_add _ _ _
    _ ∣ C (((shiftBook a b Q).coeff v).coeff u) * (X - C a) ^ u * (f - C b) ^ v := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hfa v)) _

/-- **Many zeros give a factor.** Let `k ≥ 2` and `r ≥ 1`. Let `Q ∈ F_q[x, y]`, `Q ≠ 0`, have
weighted degree at most `D` and multiplicity at least `r` at each point `(α_i, y_i)`. If
`deg f < k` and `f(α_i) = y_i` for `t` indices `i` with `r t > D`, then `y - f(x)` divides
`Q(x, y)`.

In Lean: `F` is any field, the points `α_i` are distinct (`α` is injective), and `t` is the
number of all indices `i` with `f(α_i) = y_i`. The conditions `k ≥ 2`, `r ≥ 1` and `Q ≠ 0` are
not used. -/
@[book "thm:ldec-multiplicity"]
theorem ldec_multiplicity_book [Field F] [DecidableEq F] {n k D r : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) {y : Fin n → F} {Q : F[X][X]}
    (hQ : ∀ i, r ≤ multBook (α i) (y i) Q) (hdeg : wdegBook k Q ≤ D) {f : F[X]}
    (hf : f.natDegree < k) (hagree : D < r * #(univ.filter fun i => f.eval (α i) = y i)) :
    (X - C f : F[X][X]) ∣ Q := by
  set S := univ.filter fun i => f.eval (α i) = y i
  rw [dvd_iff_isRoot, IsRoot.def]
  by_contra hg
  have hdvd : (∏ i ∈ S, (X - C (α i)) ^ r) ∣ Q.eval f := by
    refine prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i hi => ?_
    · exact IsCoprime.pow (pairwise_coprime_X_sub_C hα hij)
    · exact ldec_composition_book (hQ i) (mem_filter.1 hi).2
  have h1 := Polynomial.Monic.natDegree_le_of_dvd
    (monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (α i)).pow r) hg hdvd
  rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C (α i)).pow r] at h1
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at h1
  rw [Nat.mul_comm] at h1
  exact lt_irrefl D
    (hagree.trans_le (h1.trans ((natDegree_eval_le_wdegBook Q hf).trans hdeg)))

end Bivariate

section Parameters

/-- There is a `D` with `N_k(D) > n r (r + 1) / 2`. -/
theorem exists_gsDegBook (n k r : ℕ) : ∃ D, n * r * (r + 1) / 2 < monoCountBook k D :=
  ⟨n * r * (r + 1) / 2, succ_le_monoCountBook k _⟩

/-- **Degree and radius for a multiplicity.**

1. input: `n` and `k` with `2 ≤ k ≤ n`, and a multiplicity `r ≥ 1`
2. `D ← 0`; while `N_k(D) ≤ n r (r + 1) / 2`: `D ← D + 1`
3. `t ← ⌊D / r⌋ + 1`, the least integer with `r t > D`
4. output: `D`, `t` and the radius `n - t`

In Lean: the output is the triple `(D, t, n - t)`. The loop of step 2 is `Nat.find`: the least `D`
with `N_k(D) > n r (r + 1) / 2`. The conditions on the input are not used.
`gsParamsBook_spec` gives the properties of the output. -/
@[book "alg:ldec-parameters"]
def gsParamsBook (n k r : ℕ) : ℕ × ℕ × ℕ :=
  (Nat.find (exists_gsDegBook n k r), Nat.find (exists_gsDegBook n k r) / r + 1,
    n - (Nat.find (exists_gsDegBook n k r) / r + 1))

/-- The output `(D, t, e)` of `gsParamsBook`: `D` is the least degree with
`N_k(D) > n r (r + 1) / 2`, `t` is the least integer with `r t > D`, and `e = n - t`. -/
theorem gsParamsBook_spec (n k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    n * r * (r + 1) / 2 < monoCountBook k (gsParamsBook n k r).1 ∧
    (∀ D < (gsParamsBook n k r).1, monoCountBook k D ≤ n * r * (r + 1) / 2) ∧
    (gsParamsBook n k r).1 < r * (gsParamsBook n k r).2.1 ∧
    r * ((gsParamsBook n k r).2.1 - 1) ≤ (gsParamsBook n k r).1 ∧
    (gsParamsBook n k r).2.2 = n - (gsParamsBook n k r).2.1 := by
  refine ⟨Nat.find_spec (exists_gsDegBook n k r),
    fun D hD => not_lt.1 (Nat.find_min (exists_gsDegBook n k r) hD),
    Nat.lt_mul_div_succ _ hr, ?_, rfl⟩
  simp only [gsParamsBook, Nat.add_sub_cancel]
  exact Nat.mul_div_le _ _

end Parameters

section Interpolation

/-- The number `N_k(D)` as a sum over the degree in `y`. -/
theorem monoCountBook_eq_sum {k : ℕ} (hk : 2 ≤ k) (D : ℕ) :
    monoCountBook k D = ∑ j ∈ range (D / (k - 1) + 1), (D + 1 - (k - 1) * j) := by
  have hd : 0 < k - 1 := by omega
  have h1 : monoCountBook k D = ∑ j ∈ range (D + 1), (D + 1 - (k - 1) * j) := by
    rw [monoCountBook, card_filter, sum_product_right]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_filter]
    have : (range (D + 1)).filter (fun i => i + (k - 1) * j ≤ D) =
        range (D + 1 - (k - 1) * j) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [this, card_range]
  rw [h1]
  symm
  refine sum_subset (range_subset_range.2 (Nat.succ_le_succ (Nat.div_le_self _ _))) ?_
  intro j _ hj
  rw [mem_range, not_lt] at hj
  have h2 : D < (k - 1) * j := by
    have := Nat.lt_mul_div_succ D hd
    exact this.trans_le (Nat.mul_le_mul_left _ hj)
  omega

theorem monoCountBook_formula {k : ℕ} (hk : 2 ≤ k) (D : ℕ) :
    (monoCountBook k D : ℚ) = ((D / (k - 1) : ℕ) + 1) * (D + 1) -
      ((k : ℚ) - 1) * (D / (k - 1) : ℕ) * ((D / (k - 1) : ℕ) + 1) / 2 := by
  have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsum : ∀ m : ℕ, ∑ j ∈ range (m + 1), ((D : ℚ) + 1 - ((k : ℚ) - 1) * j) =
      (m + 1) * (D + 1) - ((k : ℚ) - 1) * m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [monoCountBook_eq_sum hk, ← hsum, Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have h2 : (k - 1) * j ≤ D := by
    calc (k - 1) * j ≤ (k - 1) * (D / (k - 1)) :=
          Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (mem_range.1 hj))
      _ ≤ D := Nat.mul_div_le _ _
  rw [Nat.cast_sub (by omega), Nat.cast_mul, hk1]
  push_cast
  ring

theorem lt_monoCountBook {k : ℕ} (hk : 2 ≤ k) (D : ℕ) :
    ((D : ℚ) + 1) ^ 2 / (2 * ((k : ℚ) - 1)) < monoCountBook k D := by
  have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [monoCountBook_formula hk]
  have h1 : (k - 1) * (D / (k - 1)) ≤ D := Nat.mul_div_le _ _
  have h2 : D + 1 ≤ (k - 1) * (D / (k - 1) + 1) := Nat.lt_mul_div_succ D (by omega)
  generalize D / (k - 1) = l at h1 h2 ⊢
  have h1' : ((k : ℚ) - 1) * l ≤ D := by
    rw [← hk1]
    exact_mod_cast h1
  have h2' : (D : ℚ) + 1 ≤ ((k : ℚ) - 1) * (l + 1) := by
    rw [← hk1]
    exact_mod_cast h2
  have hd : (0 : ℚ) < (k : ℚ) - 1 := by
    rw [← hk1]
    exact_mod_cast (by omega : 0 < k - 1)
  have hl : (0 : ℚ) ≤ l := Nat.cast_nonneg l
  generalize (k : ℚ) - 1 = d at *
  generalize (D : ℚ) = E at *
  rw [div_lt_iff₀ (by positivity)]
  have hu : (d * (l + 1) - (E + 1)) ^ 2 < d ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have h3 : 0 ≤ d ^ 2 * (l : ℚ) := by positivity
  nlinarith

/-- **Interpolation in two variables.** Let `k ≥ 2` and `D ≥ 0`, and put `ℓ = ⌊D / (k - 1)⌋`.

1. We have `N_k(D) = (ℓ + 1)(D + 1) - (k - 1) ℓ (ℓ + 1) / 2 > (D + 1)² / (2 (k - 1))`.
2. If `N_k(D) > n`, then for every `y ∈ 𝔽_q^n` there is a polynomial `Q ≠ 0` of weighted degree
   at most `D` with `Q(α_i, y_i) = 0` for `1 ≤ i ≤ n`.

In Lean: part 1 is a statement on rational numbers, and part 2 holds over any field. -/
@[book "prop:ldec-interpolation"]
theorem ldec_interpolation_book {k : ℕ} (hk : 2 ≤ k) (D : ℕ) :
    ((monoCountBook k D : ℚ) = ((D / (k - 1) : ℕ) + 1) * (D + 1) -
        ((k : ℚ) - 1) * (D / (k - 1) : ℕ) * ((D / (k - 1) : ℕ) + 1) / 2 ∧
      ((D : ℚ) + 1) ^ 2 / (2 * ((k : ℚ) - 1)) < monoCountBook k D) ∧
    ∀ {F : Type*} [Field F] {n : ℕ} (α y : Fin n → F), n < monoCountBook k D →
      ∃ Q : F[X][X], Q ≠ 0 ∧ wdegBook k Q ≤ D ∧ ∀ i, evalEval (α i) (y i) Q = 0 := by
  classical
  refine ⟨⟨monoCountBook_formula hk D, lt_monoCountBook hk D⟩, fun {F} _ {n} α y hn => ?_⟩
  set T := (range (D + 1) ×ˢ range (D + 1)).filter fun p : ℕ × ℕ => p.1 + (k - 1) * p.2 ≤ D
    with hT
  have hdep : ¬ LinearIndependent F
      fun (p : T) (i : Fin n) => α i ^ p.1.1 * y i ^ p.1.2 := by
    intro h
    have h1 := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at h1
    exact absurd hn (not_lt.2 h1)
  obtain ⟨g, hg, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set g' : ℕ × ℕ → F := fun p => if h : p ∈ T then g ⟨p, h⟩ else 0 with hg'
  have hgg : ∀ p : T, g' p.1 = g p := fun p => by simp [hg']
  set Q : F[X][X] := ∑ p ∈ T, monomial p.2 (monomial p.1 (g' p)) with hQ
  have hcoeff : ∀ i j, (Q.coeff j).coeff i = g' (i, j) := by
    intro i j
    rw [hQ, finsetSum_coeff, finsetSum_coeff]
    have h1 : ∀ p ∈ T, ((monomial p.2 (monomial p.1 (g' p)) : F[X][X]).coeff j).coeff i =
        if p = (i, j) then g' p else 0 := by
      rintro ⟨a, b⟩ _
      rw [coeff_monomial]
      by_cases hb : b = j
      · by_cases ha : a = i
        · simp [ha, hb]
        · simp [ha, hb, coeff_monomial]
      · simp [hb]
    rw [sum_congr rfl h1, sum_ite_eq' T (i, j)]
    split_ifs with h2
    · rfl
    · simp [hg', h2]
  refine ⟨Q, fun h0 => ?_, ?_, fun i => ?_⟩
  · apply hp₀
    rw [← hgg, show p₀.1 = (p₀.1.1, p₀.1.2) from rfl, ← hcoeff, h0]
    simp
  · refine Finset.sup_le fun j hj => ?_
    have h1 : (Q.coeff j).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (mem_support_iff.1 hj)
    rw [leadingCoeff, hcoeff] at h1
    have h2 : ((Q.coeff j).natDegree, j) ∈ T := by
      by_contra h3
      exact h1 (by simp [hg', h3])
    exact (mem_filter.1 h2).2
  · have h1 := congrFun hg i
    rw [hQ, evalEval_eq_book, eval₂_finsetSum, ← sum_coe_sort T]
    simp only [eval₂_monomial, coe_evalRingHom, eval_monomial, hgg]
    simpa [Finset.sum_apply, mul_assoc] using h1

/-- **A multiplicity that is large enough.** Let `2 ≤ k ≤ n`, and let `t ≤ n` be a positive
integer with `t² > n (k - 1)`. Put `r = ⌈n (k - 1) / (t² - n (k - 1))⌉` and `D = r t - 1`. Then
`1 ≤ r ≤ n (k - 1)` and `N_k(D) > n r (r + 1) / 2`.

In Lean: `r` is a natural number, the ceiling of a rational number. The conditions `t ≤ n` and
`t > 0` are not used. -/
@[book "prop:ldec-parameters"]
theorem ldec_parameters_book {n k t r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (ht : n * (k - 1) < t ^ 2)
    (hr : r = ⌈((n * (k - 1) : ℕ) : ℚ) / ((t : ℚ) ^ 2 - (n * (k - 1) : ℕ))⌉₊) :
    1 ≤ r ∧ r ≤ n * (k - 1) ∧ (n * r * (r + 1) : ℚ) / 2 < monoCountBook k (r * t - 1) := by
  have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ha : 0 < n * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hd : (0 : ℚ) < (k : ℚ) - 1 := by
    rw [← hk1]
    exact_mod_cast (by omega : 0 < k - 1)
  have hb : (1 : ℚ) ≤ (t : ℚ) ^ 2 - (n * (k - 1) : ℕ) := by
    have : ((n * (k - 1) + 1 : ℕ) : ℚ) ≤ ((t ^ 2 : ℕ) : ℚ) := by exact_mod_cast ht
    push_cast at this ⊢
    linarith
  have ha' : (0 : ℚ) < (n * (k - 1) : ℕ) := by exact_mod_cast ha
  have h1 : 1 ≤ r := by
    rw [hr]
    exact Nat.ceil_pos.2 (div_pos ha' (by linarith))
  have ht0 : 0 < t := by
    by_contra h0
    rw [show t = 0 by omega] at ht
    simp at ht
  refine ⟨h1, ?_, ?_⟩
  · rw [hr]
    exact Nat.ceil_le.2 (div_le_self ha'.le hb)
  · have h2 : ((n * (k - 1) : ℕ) : ℚ) ≤ r * ((t : ℚ) ^ 2 - (n * (k - 1) : ℕ)) := by
      rw [← div_le_iff₀ (by linarith), hr]
      exact Nat.le_ceil _
    refine lt_of_le_of_lt ?_ (lt_monoCountBook hk (r * t - 1))
    have h3 : ((r * t - 1 : ℕ) : ℚ) + 1 = r * t := by
      have : r * t - 1 + 1 = r * t := Nat.sub_add_cancel (Nat.mul_pos h1 ht0)
      exact_mod_cast this
    rw [h3, div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [Nat.cast_mul, hk1] at h2
    have hr0 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_le_mul_of_nonneg_left h2 hr0]

end Interpolation

section Sudan

theorem exists_sudanDegBook (n k : ℕ) : ∃ D, n < monoCountBook k D :=
  ⟨n, succ_le_monoCountBook k n⟩

/-- The least `D` with `N_k(D) > n`. -/
def sudanDegBook (n k : ℕ) : ℕ := Nat.find (exists_sudanDegBook n k)

variable {F : Type*} [Field F] [DecidableEq F]

/-- Step 3 of Sudan's algorithm: a polynomial `Q ≠ 0` of weighted degree at most `D` that is `0`
at all points `(α_i, y_i)`. For `k < 2` the value is `1`. -/
noncomputable def sudanPolyBook {n : ℕ} (α : Fin n → F) (k : ℕ) (y : Fin n → F) : F[X][X] :=
  if hk : 2 ≤ k then
    ((ldec_interpolation_book hk (sudanDegBook n k)).2 α y
      (Nat.find_spec (exists_sudanDegBook n k))).choose
  else 1

omit [DecidableEq F] in
theorem sudanPolyBook_spec {n k : ℕ} (hk : 2 ≤ k) (α y : Fin n → F) :
    sudanPolyBook α k y ≠ 0 ∧ wdegBook k (sudanPolyBook α k y) ≤ sudanDegBook n k ∧
      ∀ i, evalEval (α i) (y i) (sudanPolyBook α k y) = 0 := by
  rw [sudanPolyBook, dite_eq_left hk]
  exact ((ldec_interpolation_book hk (sudanDegBook n k)).2 α y
    (Nat.find_spec (exists_sudanDegBook n k))).choose_spec

/-- **Sudan's algorithm.** Let `2 ≤ k ≤ n`, and let `D` be the least number with `N_k(D) > n`.
Sudan's algorithm for `RS_q[n, k]` is this algorithm.

1. input: distinct points `α_1, ..., α_n`, a dimension `k ≥ 2` and a word `y`
2. `D ←` the least number with `N_k(D) > n`
3. find `Q ≠ 0` of weighted degree at most `D` with `Q(α_i, y_i) = 0` for all `i`, by Gaussian
   elimination
4. find all `f` with `deg f < k` such that `y - f(x)` divides `Q`
5. output: those `f` with `f(α_i) = y_i` for at least `D + 1` indices `i`

In Lean: `D` is `sudanDegBook n k`. The polynomial `Q` of step 3 is a choice from the existence
theorem `ldec_interpolation_book`, not the result of a Gaussian elimination. The `f` of step 4 are
the roots of `Q` in `F[x]`, as a polynomial in `y`. -/
@[book "def:ldec-sudan"]
noncomputable def sudanBook {n : ℕ} (α : Fin n → F) (k : ℕ) (y : Fin n → F) : Finset F[X] :=
  haveI := Classical.decEq F[X]
  (sudanPolyBook α k y).roots.toFinset.filter fun f =>
    f.natDegree < k ∧ sudanDegBook n k + 1 ≤ #(univ.filter fun i => f.eval (α i) = y i)

/-- If `2 ≤ k ≤ n`, then the degree `D` of Sudan's algorithm is less than `n`. -/
theorem sudanDegBook_lt {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) : sudanDegBook n k < n := by
  have h : n < monoCountBook k (n - 1) := by
    rw [monoCountBook_eq_sum hk]
    have h1 : 1 ≤ (n - 1) / (k - 1) := (Nat.one_le_div_iff (by omega)).2 (by omega)
    have h2 : range 2 ⊆ range ((n - 1) / (k - 1) + 1) := range_subset_range.2 (by omega)
    have h3 := sum_le_sum_of_subset (f := fun j => n - 1 + 1 - (k - 1) * j) h2
    rw [sum_range_succ, sum_range_one] at h3
    simp only [mul_zero, mul_one] at h3
    omega
  have := Nat.find_min' (exists_sudanDegBook n k) h
  rw [sudanDegBook]
  omega

/-- **Theorem (Sudan).** Let `2 ≤ k ≤ n`, and let `D` be the least number with `N_k(D) > n`. For
every `y`, Sudan's algorithm returns exactly the polynomials `f` of degree less than `k` with
`f(α_i) ≠ y_i` for at most `n - D - 1` indices `i`. There are at most `D / (k - 1)` of them. The
radius satisfies `n - D - 1 ≥ n - ⌈√(2 n (k - 1))⌉`.

In Lean: `D < n` (`sudanDegBook_lt`), so the subtraction `n - D - 1` of natural numbers is exact.
The last inequality is a statement on integers. -/
@[book "thm:ldec-sudan"]
theorem ldec_sudan_book {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {α : Fin n → F}
    (hα : Function.Injective α) (y : Fin n → F) :
    (∀ f : F[X], f ∈ sudanBook α k y ↔
      f.natDegree < k ∧ #(univ.filter fun i => f.eval (α i) ≠ y i) ≤ n - sudanDegBook n k - 1) ∧
    #(sudanBook α k y) ≤ sudanDegBook n k / (k - 1) ∧
    (n : ℤ) - ⌈Real.sqrt (2 * n * ((k : ℝ) - 1))⌉ ≤ n - sudanDegBook n k - 1 := by
  classical
  obtain ⟨hQ0, hQdeg, hQ⟩ := sudanPolyBook_spec hk α y
  have hDn := sudanDegBook_lt hk hkn
  refine ⟨fun f => ?_, ?_, ?_⟩
  · have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => f.eval (α i) = y i)
    rw [card_univ, Fintype.card_fin] at hcard
    simp only [sudanBook, mem_filter, Multiset.mem_toFinset, mem_roots hQ0]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, by simp only [ne_eq]; omega⟩
    · rintro ⟨h1, h2⟩
      simp only [ne_eq] at h2
      have h3 : sudanDegBook n k + 1 ≤ #(univ.filter fun i => f.eval (α i) = y i) := by omega
      exact ⟨dvd_iff_isRoot.1 (ldec_divides_book hα hQ hQdeg h1 h3), h1, h3⟩
  · rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : #(sudanBook α k y) ≤ (sudanPolyBook α k y).natDegree := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      exact (@Multiset.toFinset_card_le _ (Classical.decEq F[X]) _).trans (card_roots' _)
    have h2 : (k - 1) * (sudanPolyBook α k y).natDegree ≤ wdegBook k (sudanPolyBook α k y) := by
      refine le_trans (Nat.le_add_left _ _) (le_sup (f := fun j =>
        ((sudanPolyBook α k y).coeff j).natDegree + (k - 1) * j) ?_)
      exact natDegree_mem_support_of_ne_zero hQ0
    calc #(sudanBook α k y) * (k - 1) ≤ (sudanPolyBook α k y).natDegree * (k - 1) :=
          Nat.mul_le_mul_right _ h1
      _ = (k - 1) * (sudanPolyBook α k y).natDegree := Nat.mul_comm _ _
      _ ≤ _ := h2.trans hQdeg
  · set s := Real.sqrt (2 * n * ((k : ℝ) - 1)) with hs
    have hkR : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = 2 * n * ((k : ℝ) - 1) := Real.sq_sqrt (by positivity)
    have hm0 : 0 < ⌈s⌉₊ := Nat.ceil_pos.2 hs0
    have hsm : s ≤ ⌈s⌉₊ := Nat.le_ceil s
    have h : n < monoCountBook k (⌈s⌉₊ - 1) := by
      have h1 := lt_monoCountBook hk (⌈s⌉₊ - 1)
      have h2 : ((⌈s⌉₊ - 1 : ℕ) : ℚ) + 1 = ⌈s⌉₊ := by
        exact_mod_cast Nat.sub_add_cancel hm0
      rw [h2] at h1
      have h1R : ((⌈s⌉₊ : ℝ)) ^ 2 / (2 * ((k : ℝ) - 1)) < monoCountBook k (⌈s⌉₊ - 1) := by
        exact_mod_cast h1
      have h3 : (n : ℝ) ≤ ((⌈s⌉₊ : ℝ)) ^ 2 / (2 * ((k : ℝ) - 1)) := by
        rw [le_div_iff₀ (by positivity)]
        calc (n : ℝ) * (2 * ((k : ℝ) - 1)) = s ^ 2 := by rw [hs2]; ring
          _ ≤ _ := pow_le_pow_left₀ hs0.le hsm 2
      exact_mod_cast h3.trans_lt h1R
    have h4 : sudanDegBook n k ≤ ⌈s⌉₊ - 1 := Nat.find_min' (exists_sudanDegBook n k) h
    have h5 : ((⌈s⌉₊ : ℕ) : ℤ) = ⌈s⌉ := Int.natCast_ceil_eq_ceil hs0.le
    rw [← h5]
    omega

end Sudan

end Math3.D5
