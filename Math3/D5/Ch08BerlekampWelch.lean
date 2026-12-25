/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Math3.D5.Ch01Codes

/-!
# D5 Chapter 8: Decoding Reed-Solomon codes

This module states the decoders of Chapter 8 of the handbook D5. A Reed-Solomon codeword is
the list of values `f (α i)` of a polynomial `f` with `deg f < k` at distinct points `α i`.

* Bounded distance decoding (`IsBDDBook`), with the fact that a decoder exists when
  `2t + 1 ≤ d` (`exists_isBDDBook`).
* The system of Berlekamp and Welch (`IsWelchSolBook`), the existence of a solution
  (`welch_solvable_book`), the theorem that every solution gives `N = f E` (`welch_book`),
  the description of the solutions by the error positions (`welch_locator_book`) and the
  decoder (`welchDecodeBook`, `welchDecodeBook_spec`).
* The error locator and evaluator (`errLocatorBook`, `errEvaluatorBook`), the key equation
  (`IsKeyEqSolBook`), Forney's formula (`forney_book`) and the correction by Chien search
  and Forney's formula (`forneyBook`, with the correction step `forneyStepBook`).
* Linear complexity of a finite sequence (`linComplexityBook`).
* Errors and erasures (`erasures_book`, `erasureDecodeBook`).

Not stated here: the theorem that the key equation holds (thm:bwd-key-equation), the
Peterson-Gorenstein-Zierler theorem and decoder (thm:bwd-pgz, alg:bwd-pgz), the decoder of
Sugiyama and its uniqueness and correctness (prop:bwd-sugiyama-unique, thm:bwd-sugiyama,
alg:bwd-sugiyama), the theory of the Berlekamp-Massey algorithm (prop:bwd-massey-length,
prop:bwd-lc-determined, alg:bwd-massey, thm:bwd-massey) and the BCH decoder
(prop:bwd-bch-decode).

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Polynomial Finset

section BDD

variable {A : Type*} [DecidableEq A] {n : ℕ}

/-- Let `C` be a code with minimum distance `d`, and let `t ≥ 0` with `2t + 1 ≤ d`. Bounded
distance decoding with the radius `t` maps a word `y` to the codeword at distance at most `t`
from `y` if there is one. Otherwise it reports a failure. The largest possible radius,
`⌊(d - 1)/2⌋`, is the unique decoding radius of `C`.

In Lean: a decoder is a map `dec` to `Option`, with `none` for a failure. The predicate says
that `2t + 1 ≤ d` and that `dec` has the two properties of the definition. -/
@[book "def:bwd-bounded-distance"]
def IsBDDBook (C : Finset (Fin n → A)) (t : ℕ) (dec : (Fin n → A) → Option (Fin n → A)) :
    Prop :=
  2 * t + 1 ≤ minDistBook C ∧
    ∀ y, (∀ c ∈ C, hammingDist y c ≤ t → dec y = some c) ∧
      ((∀ c ∈ C, t < hammingDist y c) → dec y = none)

/-- A bounded distance decoder with the radius `t` exists when `2t + 1 ≤ d`: there is at most
one codeword at distance at most `t` from a word. -/
theorem exists_isBDDBook {C : Finset (Fin n → A)} {t : ℕ} (h : 2 * t + 1 ≤ minDistBook C) :
    ∃ dec, IsBDDBook C t dec := by
  classical
  refine ⟨fun y => if hy : ∃ c ∈ C, hammingDist y c ≤ t then some hy.choose else none, h,
    fun y => ⟨fun c hc hyc => ?_, fun hy => ?_⟩⟩
  · have hex : ∃ c ∈ C, hammingDist y c ≤ t := ⟨c, hc, hyc⟩
    simp only [dite_eq_left hex, Option.some.injEq]
    by_contra hne
    have h1 := minDistBook_le hex.choose_spec.1 hc hne
    have h2 : hammingDist hex.choose c ≤ hammingDist y hex.choose + hammingDist y c := by
      have := hammingDist_triangle hex.choose y c
      rwa [hammingDist_comm hex.choose y] at this
    have h3 := hex.choose_spec.2
    omega
  · have hne : ¬ ∃ c ∈ C, hammingDist y c ≤ t :=
      fun ⟨c, hc, hle⟩ => absurd (hy c hc) (not_lt.mpr hle)
    simp only [dite_eq_right hne]

end BDD

section Welch

variable {F : Type*} [Field F] {n : ℕ}

/-- The system of Berlekamp and Welch (eq:bwd-welch) for the points `α i`, the word `y`, the
dimension `k` and the radius `t`: `N(α_i) = y_i E(α_i)` for `1 ≤ i ≤ n`, where `E` is monic
of degree `t` and `deg N < t + k`. -/
def IsWelchSolBook (α y : Fin n → F) (k t : ℕ) (E N : F[X]) : Prop :=
  E.Monic ∧ E.natDegree = t ∧ N.degree < ↑(t + k) ∧ ∀ i, N.eval (α i) = y i * E.eval (α i)

/-- Each pair `(E₁ ∏_{i ∈ I} (x - α_i), f E₁ ∏_{i ∈ I} (x - α_i))` with `E₁` monic of degree
`t - w` solves the system, where `I` is the set of the `w ≤ t` wrong positions. -/
theorem welch_sol_of_dvd_book (α y : Fin n → F) {f : F[X]} {k t : ℕ} (hf : f.degree < k)
    {I : Finset (Fin n)} (hI : ∀ i, i ∈ I ↔ y i ≠ f.eval (α i)) (hw : #I ≤ t) {E₁ : F[X]}
    (hE₁ : E₁.Monic) (hd : E₁.natDegree = t - #I) :
    IsWelchSolBook α y k t (E₁ * ∏ i ∈ I, (X - C (α i)))
      (f * (E₁ * ∏ i ∈ I, (X - C (α i)))) := by
  have hP : (∏ i ∈ I, (X - C (α i))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
  have hPd : (∏ i ∈ I, (X - C (α i))).natDegree = #I := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)]
    simp
  have hE : (E₁ * ∏ i ∈ I, (X - C (α i))).Monic := hE₁.mul hP
  have hEd : (E₁ * ∏ i ∈ I, (X - C (α i))).natDegree = t := by
    rw [hE₁.natDegree_mul hP, hPd, hd]
    omega
  refine ⟨hE, hEd, ?_, fun i => ?_⟩
  · by_cases hf0 : f = 0
    · simp [hf0]
    · have hfd : f.natDegree < k := (natDegree_lt_iff_degree_lt hf0).mpr hf
      rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hf0 hE.ne_zero),
        natDegree_mul hf0 hE.ne_zero, hEd]
      omega
  · by_cases hi : i ∈ I
    · have h0 : (∏ j ∈ I, (X - C (α j))).eval (α i) = 0 := by
        rw [eval_prod]
        exact prod_eq_zero hi (by simp)
      simp [eval_mul, h0]
    · have hyi : y i = f.eval (α i) := by
        by_contra h
        exact hi ((hI i).mpr h)
      rw [eval_mul, hyi]

/-- If `w ≤ t`, the system eq:bwd-welch has a solution.

In Lean: `I` is the set of the wrong positions, the indices `i` with `y i ≠ f (α i)`. The book
takes `E = x^(t - w) ∏_{i ∈ I} (x - α_i)` and `N = f E`; this is `welch_sol_of_dvd_book`
with `E₁ = X ^ (t - w)`. -/
@[book "prop:bwd-welch-solvable"]
theorem welch_solvable_book (α y : Fin n → F) {f : F[X]} {k t : ℕ} (hf : f.degree < k)
    {I : Finset (Fin n)} (hI : ∀ i, i ∈ I ↔ y i ≠ f.eval (α i)) (hw : #I ≤ t) :
    ∃ E N, IsWelchSolBook α y k t E N :=
  ⟨_, _, welch_sol_of_dvd_book α y hf hI hw (monic_X_pow (t - #I)) (natDegree_X_pow _)⟩

/-- Let `1 ≤ k ≤ n` and `t = ⌊(n - k)/2⌋`. Let `deg f < k`, and suppose that `y_i ≠ f(α_i)`
for at most `t` indices `i`. Then every solution `(E, N)` of eq:bwd-welch satisfies `N = fE`.
So `f = N/E`.

In Lean: the points are distinct (`α` is injective), and `I` is the set of the wrong
positions. The hypothesis `1 ≤ k` is not needed for the proof. -/
@[book "thm:bwd-welch"]
theorem welch_book (α y : Fin n → F) (hα : Function.Injective α) {f : F[X]} {k : ℕ}
    (hkn : k ≤ n) (hf : f.degree < k) {I : Finset (Fin n)}
    (hI : ∀ i, i ∈ I ↔ y i ≠ f.eval (α i)) (hw : #I ≤ (n - k) / 2) {E N : F[X]}
    (hEN : IsWelchSolBook α y k ((n - k) / 2) E N) : N = f * E := by
  classical
  obtain ⟨hE, hEd, hN, hev⟩ := hEN
  have hfE : (f * E).degree < ↑((n - k) / 2 + k) := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hfd : f.natDegree < k := (natDegree_lt_iff_degree_lt hf0).mpr hf
      rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hf0 hE.ne_zero),
        natDegree_mul hf0 hE.ne_zero, hEd]
      omega
  have hP : (N - f * E).degree < ↑((n - k) / 2 + k) :=
    (degree_sub_le _ _).trans_lt (max_lt hN hfE)
  have hcard : #(Iᶜ.image α) = n - #I := by
    rw [card_image_of_injective _ hα, card_compl, Fintype.card_fin]
  by_contra hne
  have hP0 : N - f * E ≠ 0 := sub_ne_zero.mpr hne
  apply hP0
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (Iᶜ.image α) ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hyi : y i = f.eval (α i) := by
      by_contra h
      exact (mem_compl.mp hi) ((hI i).mpr h)
    rw [eval_sub, eval_mul, hev i, hyi, sub_self]
  · rw [hcard, natDegree_lt_iff_degree_lt hP0]
    refine hP.trans_le ?_
    exact_mod_cast (by omega : (n - k) / 2 + k ≤ n - #I)

/-- Let `w ≤ t`, and let `I` be the set of the wrong positions. The solutions of eq:bwd-welch
are the pairs `(E, fE)` with `E = E₁ ∏_{i ∈ I} (x - α_i)`, `E₁` monic of degree `t - w`. So `E`
is zero at every wrong point, and there are `q^(t-w)` solutions.

In Lean: the setting of `welch_book`, with `t = ⌊(n - k)/2⌋`.

Partial: That there are `q^(t-w)` solutions is left out. -/
@[book "prop:bwd-welch-locator"]
theorem welch_locator_book (α y : Fin n → F) (hα : Function.Injective α) {f : F[X]} {k : ℕ}
    (hkn : k ≤ n) (hf : f.degree < k) {I : Finset (Fin n)}
    (hI : ∀ i, i ∈ I ↔ y i ≠ f.eval (α i)) (hw : #I ≤ (n - k) / 2) (E N : F[X]) :
    IsWelchSolBook α y k ((n - k) / 2) E N ↔
      N = f * E ∧ ∃ E₁ : F[X], E₁.Monic ∧ E₁.natDegree = (n - k) / 2 - #I ∧
        E = E₁ * ∏ i ∈ I, (X - C (α i)) := by
  constructor
  · intro hEN
    have hN := welch_book α y hα hkn hf hI hw hEN
    obtain ⟨hE, hEd, -, hev⟩ := hEN
    have hzero : ∀ i ∈ I, E.eval (α i) = 0 := by
      intro i hi
      have h1 := hev i
      rw [hN, eval_mul] at h1
      have h2 : (y i - f.eval (α i)) * E.eval (α i) = 0 := by
        rw [sub_mul, ← h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ((hI i).mp hi))
    have hdvd : ∏ i ∈ I, (X - C (α i)) ∣ E :=
      Finset.prod_dvd_of_coprime (fun i _ j _ hij => pairwise_coprime_X_sub_C hα hij)
        fun i hi => dvd_iff_isRoot.mpr (hzero i hi)
    obtain ⟨E₁, hE₁⟩ := hdvd
    rw [mul_comm (∏ i ∈ I, (X - C (α i))) E₁] at hE₁
    have hP : (∏ i ∈ I, (X - C (α i))).Monic :=
      monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
    have hm : E₁.Monic := hP.of_mul_monic_right (by rw [← hE₁]; exact hE)
    refine ⟨hN, E₁, hm, ?_, hE₁⟩
    have hd := hm.natDegree_mul hP
    rw [← hE₁, hEd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)] at hd
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at hd
    omega
  · rintro ⟨rfl, E₁, hE₁, hd, rfl⟩
    exact welch_sol_of_dvd_book α y hf hI hw hE₁ hd

open Classical in
/-- Algorithm (Berlekamp and Welch).
1. input: distinct points `α_1, ..., α_n`, a dimension `k ≥ 1` and a word `y`
2. `t ← ⌊(n - k)/2⌋`
3. solve eq:bwd-welch by Gaussian elimination; if there is no solution, report a failure
4. divide `N` by `E`; if the remainder is not 0 or `deg(N/E) ≥ k`, report a failure
5. `c ←` the values of `N/E`; if `d(y, c) > t`, report a failure
6. output: `N/E` and `c`

In Lean: the result is an `Option`, with `none` for a failure. Step 3 takes some solution by
choice, in place of Gaussian elimination; the book allows any solution. -/
@[book "alg:bwd-welch"]
noncomputable def welchDecodeBook [DecidableEq F] (α y : Fin n → F) (k : ℕ) :
    Option (F[X] × (Fin n → F)) :=
  if h : ∃ EN : F[X] × F[X], IsWelchSolBook α y k ((n - k) / 2) EN.1 EN.2 then
    if h.choose.2 %ₘ h.choose.1 = 0 ∧ (h.choose.2 /ₘ h.choose.1).degree < k ∧
        hammingDist y (fun i => (h.choose.2 /ₘ h.choose.1).eval (α i)) ≤ (n - k) / 2 then
      some (h.choose.2 /ₘ h.choose.1, fun i => (h.choose.2 /ₘ h.choose.1).eval (α i))
    else none
  else none

/-- The output of alg:bwd-welch: if `deg f < k` and the word `y` has distance at most
`t = ⌊(n - k)/2⌋` from the codeword of `f`, the algorithm returns `f` and its codeword. -/
@[book "alg:bwd-welch"]
theorem welchDecodeBook_spec [DecidableEq F] (α y : Fin n → F) (hα : Function.Injective α)
    {f : F[X]} {k : ℕ} (hkn : k ≤ n) (hf : f.degree < k)
    (hw : hammingDist y (fun i => f.eval (α i)) ≤ (n - k) / 2) :
    welchDecodeBook α y k = some (f, fun i => f.eval (α i)) := by
  have hI : ∀ i, i ∈ univ.filter (fun i => y i ≠ f.eval (α i)) ↔ y i ≠ f.eval (α i) := by
    simp
  have hw' : #(univ.filter fun i => y i ≠ f.eval (α i)) ≤ (n - k) / 2 := hw
  have hex : ∃ EN : F[X] × F[X], IsWelchSolBook α y k ((n - k) / 2) EN.1 EN.2 := by
    obtain ⟨E, N, h⟩ := welch_solvable_book α y hf hI hw'
    exact ⟨(E, N), h⟩
  have hsol := hex.choose_spec
  have hN := welch_book α y hα hkn hf hI hw' hsol
  have hq : hex.choose.2 /ₘ hex.choose.1 = f := by
    rw [hN, mul_comm, mul_divByMonic_cancel_left _ hsol.1]
  have hr : hex.choose.2 %ₘ hex.choose.1 = 0 := by
    rw [hN]
    exact (modByMonic_eq_zero_iff_dvd hsol.1).mpr (dvd_mul_left _ _)
  rw [welchDecodeBook, dite_eq_left hex, hq, hr, ite_eq_left ⟨rfl, hf, hw⟩]

end Welch

section Forney

variable {F : Type*} [Field F] {n : ℕ}

/-- The error locator polynomial of `e` is `Λ(x) = ∏_{l=1}^{w} (1 - X_l x) = 1 + Λ_1 x + ... +
Λ_w x^w`.

In Lean: the error positions form a finset `E`, and the location of the position `i` is
`a i`; in the book `a i = α^i`. -/
@[book "def:bwd-error-locator"]
noncomputable def errLocatorBook (a : Fin n → F) (E : Finset (Fin n)) : F[X] :=
  ∏ i ∈ E, (1 - C (a i) * X)

/-- The error evaluator polynomial of `e` is `Ω(x) = ∑_{l=1}^{w} Y_l X_l ∏_{m ≠ l} (1 - X_m x)`.

In Lean: as in `errLocatorBook`, with the error value `Y_l = e i` at the position `i ∈ E`. -/
@[book "def:bwd-error-evaluator"]
noncomputable def errEvaluatorBook (a e : Fin n → F) (E : Finset (Fin n)) : F[X] :=
  ∑ i ∈ E, C (e i * a i) * ∏ j ∈ E.erase i, (1 - C (a j) * X)

/-- The syndrome polynomial `S(x) = S_1 + S_2 x + ... + S_{2t} x^{2t - 1}` of a word `y`, with
`S_j = y(α^j) = ∑_i y_i α^(i j)`. -/
noncomputable def syndromePolyBook (α : F) (y : Fin n → F) (t : ℕ) : F[X] :=
  ∑ j ∈ range (2 * t), C (∑ i : Fin n, y i * α ^ ((i : ℕ) * (j + 1))) * X ^ j

/-- The key equation for `S` asks for polynomials `A ≠ 0` and `B` over `F_q` with
`A(x) S(x) ≡ B(x) (mod x^{2t})`, `deg A ≤ t`, `deg B < t`.

In Lean: the predicate says that `(A, B)` is a solution; the book takes for `S` the syndrome
polynomial `syndromePolyBook`. -/
@[book "def:bwd-key-equation"]
def IsKeyEqSolBook (S : F[X]) (t : ℕ) (A B : F[X]) : Prop :=
  A ≠ 0 ∧ X ^ (2 * t) ∣ A * S - B ∧ A.natDegree ≤ t ∧ B.degree < t

/-- (Forney's formula) Let `w ≥ 1`. For `1 ≤ l ≤ w`,
`Y_l = - Ω(X_l^{-1}) / Λ'(X_l^{-1})`.

In Lean: `l` runs through the finset `E` of the error positions, so `E` is not empty. The
locations `a i` for `i ∈ E` are distinct and not 0. -/
@[book "thm:bwd-forney"]
theorem forney_book (a e : Fin n → F) (E : Finset (Fin n)) (ha : ∀ i ∈ E, a i ≠ 0)
    (hinj : Set.InjOn a E) {l : Fin n} (hl : l ∈ E) :
    e l = -(errEvaluatorBook a e E).eval (a l)⁻¹ /
      (derivative (errLocatorBook a E)).eval (a l)⁻¹ := by
  have hal := ha l hl
  have hfac : ∀ j (z : F), (1 - C (a j) * X).eval z = 1 - a j * z := fun j z => by simp
  have hzero : (1 - C (a l) * X).eval (a l)⁻¹ = 0 := by
    rw [hfac, mul_inv_cancel₀ hal, sub_self]
  have hzero' : ∀ i ∈ E, i ≠ l →
      (∏ j ∈ E.erase i, (1 - C (a j) * X)).eval (a l)⁻¹ = 0 := by
    intro i _ hil
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hil, hl⟩) hzero
  have hP0 : (∏ j ∈ E.erase l, (1 - C (a j) * X)).eval (a l)⁻¹ ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro j hj
    rw [hfac, sub_ne_zero, ne_comm, Ne, mul_inv_eq_one₀ hal]
    exact fun h => (mem_erase.mp hj).1 (hinj (mem_erase.mp hj).2 hl h)
  have hΩ : (errEvaluatorBook a e E).eval (a l)⁻¹ =
      e l * a l * (∏ j ∈ E.erase l, (1 - C (a j) * X)).eval (a l)⁻¹ := by
    rw [errEvaluatorBook, eval_finsetSum,
      sum_eq_single l (fun i hi hil => by rw [eval_mul, hzero' i hi hil, mul_zero])
        (fun h => absurd hl h), eval_mul, eval_C]
  have hΛ : (derivative (errLocatorBook a E)).eval (a l)⁻¹ =
      -(a l) * (∏ j ∈ E.erase l, (1 - C (a j) * X)).eval (a l)⁻¹ := by
    rw [errLocatorBook, derivative_prod_finset, eval_finsetSum,
      sum_eq_single l (fun i hi hil => by rw [eval_mul, hzero' i hi hil, zero_mul])
        (fun h => absurd hl h), eval_mul, derivative_sub, derivative_one, derivative_C_mul_X]
    simp only [eval_sub, eval_zero, eval_C]
    ring
  rw [hΩ, hΛ, neg_mul, neg_div_neg_eq, mul_div_mul_right _ _ hP0, mul_div_cancel_right₀ _ hal]

/-- The correction of alg:bwd-forney: for `i = 0, ..., n - 1`, if `Λ(α^{-i}) = 0`, subtract
`-Ω(α^{-i}) / Λ'(α^{-i})` from `y_i`. -/
noncomputable def forneyStepBook [DecidableEq F] (α : F) (y : Fin n → F) (Λ Ω : F[X]) :
    Fin n → F := fun i =>
  if Λ.eval (α ^ (i : ℕ))⁻¹ = 0 then
    y i - -Ω.eval (α ^ (i : ℕ))⁻¹ / (derivative Λ).eval (α ^ (i : ℕ))⁻¹
  else y i

open Classical in
/-- Algorithm (Correction by Chien search and Forney's formula).
1. input: `y` and polynomials `Λ`, `Ω`, right up to a common constant factor
2. if `Λ(0) = 0` or `deg Λ > t`: report a failure
3. for `i = 0, ..., n - 1`: if `Λ(α^{-i}) = 0`, subtract `-Ω(α^{-i})/Λ'(α^{-i})` from `y_i`
4. if fewer than `deg Λ` zeros were found, or if some `Λ'(α^{-i})` was 0: report a failure
5. compute the `n - k` syndromes of the new word; if one is not 0, report a failure
6. output the new word

In Lean: the result is an `Option`, with `none` for a failure; step 3 is `forneyStepBook`,
and the syndromes of step 5 are `z(α^j) = ∑_i z_i α^(i j)` for `1 ≤ j ≤ n - k`. -/
@[book "alg:bwd-forney"]
noncomputable def forneyBook [DecidableEq F] (α : F) (k t : ℕ) (y : Fin n → F) (Λ Ω : F[X]) :
    Option (Fin n → F) :=
  if Λ.eval 0 = 0 ∨ t < Λ.natDegree ∨
      #(univ.filter fun i : Fin n => Λ.eval (α ^ (i : ℕ))⁻¹ = 0) < Λ.natDegree ∨
      (∃ i : Fin n, Λ.eval (α ^ (i : ℕ))⁻¹ = 0 ∧ (derivative Λ).eval (α ^ (i : ℕ))⁻¹ = 0) ∨
      (∃ j ∈ Icc 1 (n - k), ∑ i : Fin n, forneyStepBook α y Λ Ω i * α ^ ((i : ℕ) * j) ≠ 0)
  then none
  else some (forneyStepBook α y Λ Ω)

/-- The correction step of alg:bwd-forney is right: if `α` has the order `n`, the word
`y = c + e` has its errors in the positions of `E`, and `Λ` and `Ω` are the error locator and
the error evaluator of `e`, the step returns `c`. -/
@[book "alg:bwd-forney"]
theorem forneyStepBook_spec [DecidableEq F] {α : F} (hα : orderOf α = n) (c e : Fin n → F)
    (E : Finset (Fin n)) (he : ∀ i ∉ E, e i = 0) :
    forneyStepBook α (c + e) (errLocatorBook (fun i => α ^ (i : ℕ)) E)
      (errEvaluatorBook (fun i => α ^ (i : ℕ)) e E) = c := by
  funext i
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h1 := pow_orderOf_eq_one (0 : F)
    rw [hα, zero_pow (Fin.pos i).ne'] at h1
    exact zero_ne_one h1
  have hfin : IsOfFinOrder α := orderOf_pos_iff.mp (by rw [hα]; exact i.pos)
  have hinj : ∀ j j' : Fin n, α ^ (j : ℕ) = α ^ (j' : ℕ) → j = j' := by
    intro j j' h
    rw [hfin.pow_inj_mod, hα, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at h
    exact Fin.ext h
  have hroot : (errLocatorBook (fun i => α ^ (i : ℕ)) E).eval (α ^ (i : ℕ))⁻¹ = 0 ↔ i ∈ E := by
    rw [errLocatorBook, eval_prod, prod_eq_zero_iff]
    constructor
    · rintro ⟨j, hj, h⟩
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at h
      rw [eq_comm, mul_inv_eq_one₀ (pow_ne_zero _ hα0)] at h
      rwa [← hinj j i h]
    · intro hi
      refine ⟨i, hi, ?_⟩
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [mul_inv_cancel₀ (pow_ne_zero _ hα0), sub_self]
  unfold forneyStepBook
  by_cases hi : i ∈ E
  · rw [ite_eq_left (hroot.mpr hi), ← forney_book (fun i => α ^ (i : ℕ)) e E
      (fun _ _ => pow_ne_zero _ hα0) (fun j _ j' _ h => hinj j j' h) hi, Pi.add_apply,
      add_sub_cancel_right]
  · rw [ite_eq_right (fun h => hi (hroot.mp h)), Pi.add_apply, he i hi, add_zero]

end Forney

section Complexity

variable {F : Type*} [Field F]

/-- The register of length `L` with the connection polynomial
`C(x) = 1 + c_1 x + ... + c_L x^L` generates the sequence `s_0, ..., s_{M-1}` if
`s_j + c_1 s_{j-1} + ... + c_L s_{j-L} = 0` for `L ≤ j < M`.

In Lean: the coefficient `c_{i+1}` is `c i` for `i : Fin L`. -/
def IsLFSRBook {M : ℕ} (s : Fin M → F) (L : ℕ) (c : Fin L → F) : Prop :=
  ∀ j : Fin M, L ≤ (j : ℕ) →
    s j + ∑ i : Fin L, c i * s ⟨(j : ℕ) - ((i : ℕ) + 1), lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      = 0

/-- The linear complexity of a finite sequence `s_0, ..., s_{M-1}` is the least `L ≥ 0` such
that a register of length `L` generates it.

In Lean: the infimum of the set of such `L`; the set contains `M`
(`linComplexityBook_spec`). -/
@[book "def:bwd-linear-complexity"]
noncomputable def linComplexityBook {M : ℕ} (s : Fin M → F) : ℕ :=
  sInf {L | ∃ c : Fin L → F, IsLFSRBook s L c}

/-- A register of length `linComplexityBook s` generates `s`, no shorter register does, and
`linComplexityBook s ≤ M`. -/
theorem linComplexityBook_spec {M : ℕ} (s : Fin M → F) :
    (∃ c, IsLFSRBook s (linComplexityBook s) c) ∧ linComplexityBook s ≤ M ∧
      ∀ L, (∃ c : Fin L → F, IsLFSRBook s L c) → linComplexityBook s ≤ L := by
  have hM : M ∈ {L | ∃ c : Fin L → F, IsLFSRBook s L c} :=
    ⟨0, fun j hj => absurd j.isLt (not_lt.mpr hj)⟩
  exact ⟨Nat.sInf_mem ⟨M, hM⟩, Nat.sInf_le hM, fun L hL => Nat.sInf_le hL⟩

end Complexity

section Erasures

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}

/-- (Errors and erasures) Let a codeword of `RS_q[n, k]` be sent, let `s` letters be erased,
and let `e` of the other letters be wrong. If `2e + s ≤ n - k`, then alg:bwd-welch, applied to
the `n - s` letters that are left and their points, returns the message.

In Lean: the codeword is the list of values of `f` with `deg f < k` at distinct points `α i`,
`S` is the set of the erased positions, and the letters that are left are numbered by
`Sᶜ.equivFin`. The hypothesis `2e + s + k ≤ n` is `2e + s ≤ n - k` together with `k ≤ n`. -/
@[book "prop:bwd-erasures"]
theorem erasures_book (α : Fin n → F) (hα : Function.Injective α) {f : F[X]} {k : ℕ}
    (hf : f.degree < k) (S : Finset (Fin n)) (y : Fin n → F) {e : ℕ}
    (he : #(Sᶜ.filter fun i => y i ≠ f.eval (α i)) ≤ e) (hes : 2 * e + #S + k ≤ n) :
    welchDecodeBook (fun j => α (Sᶜ.equivFin.symm j)) (fun j => y (Sᶜ.equivFin.symm j)) k =
      some (f, fun j => f.eval (α (Sᶜ.equivFin.symm j))) := by
  have hcS : #Sᶜ = n - #S := by rw [card_compl, Fintype.card_fin]
  refine welchDecodeBook_spec _ _
    (hα.comp (Subtype.val_injective.comp Sᶜ.equivFin.symm.injective)) (by omega) hf ?_
  calc hammingDist (fun j => y (Sᶜ.equivFin.symm j)) (fun j => f.eval (α (Sᶜ.equivFin.symm j)))
      ≤ #(Sᶜ.filter fun i => y i ≠ f.eval (α i)) := by
        unfold hammingDist
        refine card_le_card_of_injOn (fun j => (Sᶜ.equivFin.symm j : Fin n)) ?_ ?_
        · intro j hj
          rw [mem_coe, mem_filter] at hj ⊢
          exact ⟨(Sᶜ.equivFin.symm j).2, hj.2⟩
        · intro j _ j' _ h
          exact Sᶜ.equivFin.symm.injective (Subtype.ext h)
    _ ≤ (#Sᶜ - k) / 2 := by omega

/-- Algorithm (Errors and erasures).
1. input: points, `k`, a word `y` and the set of the erased positions
2. delete the erased positions from the points and from `y`; if fewer than `k` letters are
   left, report a failure
3. run alg:bwd-welch on the rest, and compute the `n` values of the polynomial that it returns

In Lean: the result is an `Option`, with `none` for a failure; it holds the polynomial and its
`n` values. -/
@[book "alg:bwd-erasures"]
noncomputable def erasureDecodeBook (α y : Fin n → F) (k : ℕ) (S : Finset (Fin n)) :
    Option (F[X] × (Fin n → F)) :=
  if #Sᶜ < k then none
  else (welchDecodeBook (fun j => α (Sᶜ.equivFin.symm j)) (fun j => y (Sᶜ.equivFin.symm j))
    k).map fun p => (p.1, fun i => p.1.eval (α i))

/-- The output of alg:bwd-erasures in the setting of prop:bwd-erasures is the message `f` and
its codeword. -/
@[book "alg:bwd-erasures"]
theorem erasureDecodeBook_spec (α : Fin n → F) (hα : Function.Injective α) {f : F[X]}
    {k : ℕ} (hf : f.degree < k) (S : Finset (Fin n)) (y : Fin n → F) {e : ℕ}
    (he : #(Sᶜ.filter fun i => y i ≠ f.eval (α i)) ≤ e) (hes : 2 * e + #S + k ≤ n) :
    erasureDecodeBook α y k S = some (f, fun i => f.eval (α i)) := by
  have hk : ¬ #Sᶜ < k := by
    rw [card_compl, Fintype.card_fin]
    omega
  rw [erasureDecodeBook, ite_eq_right hk, erasures_book α hα hf S y he hes]
  rfl

end Erasures

end Math3.D5
