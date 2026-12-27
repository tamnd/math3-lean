/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz
import Math3.T1.Ch06SumsOfSquares

/-!
# T1 Chapter 7: Continued Fractions

The statements of Chapter 7 of T1 Elementary Number Theory. The expansion of a real number `x`
is Mathlib's `GenContFract.of x`, a generalized continued fraction whose partial numerators are
all `1`. Its `n`-th numerator `p_n`, denominator `q_n` and convergent `p_n / q_n` are
`(GenContFract.of x).nums n`, `.dens n` and `.convs n`. Mathlib also has the convergents as
rational numbers, `Real.convergent x n`, and `Real.convs_eq_convergent` shows that the two agree.
Mathlib counts from `0`, so its `nums n` and `dens n` are the `p_n` and `q_n` of the book.

These statements are not stated here: the part of `prop:cfr-rational-finite` on the two
expansions, the second identity of `prop:cfr-determinant` and the gcd, `prop:cfr-alternating`,
`thm:cfr-best-approximation`, the part of `prop:cfr-hurwitz` on the golden ratio,
`prop:cfr-euler-periodic`, `prop:cfr-sqrt-algorithm`, Lagrange's theorem
`thm:cfr-lagrange-periodic`, Galois's theorem `prop:cfr-galois` and the Gauss-Kuzmin law
`prop:cfr-gauss-kuzmin`.
-/

namespace Math3.T1

open GenContFract

/-! ### Expansions and convergents -/

/-- The value of the continued fraction `[a₀; a₁, …, aₙ]`, by recursion on `n`:
`[a₀] = a₀` and `[a₀; a₁, …, aₙ] = a₀ + 1 / [a₁; …, aₙ]`. The list holds `a₁, …, aₙ`. -/
@[book "def:cfr-continued-fraction"]
noncomputable def cfValueBook : ℝ → List ℝ → ℝ
  | a, [] => a
  | a, b :: l => a + (cfValueBook b l)⁻¹

/-- The partial quotient `a_k` of `x`, or `none` when the expansion has stopped before `k`.

In Lean: the integer parts in Mathlib's `GenContFract.IntFractPair.stream`, which holds the pairs
`(a_k, x_k - a_k)`. -/
@[book "def:cfr-partial-quotient"]
noncomputable def partialQuotientBook (x : ℝ) (k : ℕ) : Option ℤ :=
  (IntFractPair.stream x k).map IntFractPair.b

/-- **Proposition (finite expansions are the rationals).** The expansion of a real number `x`
stops if and only if `x` is rational.

In Lean: Mathlib's `GenContFract.terminates_iff_rat`.

Partial: The claim that a rational number has exactly two expansions as a finite simple
continued fraction, and the form `[a₀; a₁, …, aₙ - 1, 1]` of the second one, are left out. -/
@[book "prop:cfr-rational-finite"]
theorem terminates_iff_rational (x : ℝ) : (GenContFract.of x).Terminates ↔ ∃ q : ℚ, x = q :=
  terminates_iff_rat x

/-- The `n`-th convergent `c_n = [a₀; a₁, …, aₙ]` of `x`, as a rational number.

In Lean: Mathlib's `Real.convergent`. -/
@[book "def:cfr-convergent"]
noncomputable abbrev convergentBook (x : ℝ) (n : ℕ) : ℚ :=
  x.convergent n

/-- The recurrence for the numerators: `p_n = a_n p_{n-1} + p_{n-2}`.

In Lean: Mathlib's `GenContFract.nums_recurrence`, for a generalized continued fraction with the
partial numerator `gp.a` (which is `1` for an expansion) and the partial denominator `gp.b`. -/
theorem nums_recurrence_book {K : Type*} [DivisionRing K] {g : GenContFract K} {n : ℕ}
    {gp : Pair K} {p₀ p₁ : K} (hs : g.s.get? (n + 1) = some gp) (h₀ : g.nums n = p₀)
    (h₁ : g.nums (n + 1) = p₁) : g.nums (n + 2) = gp.b * p₁ + gp.a * p₀ :=
  nums_recurrence hs h₀ h₁

/-- The recurrence for the denominators: `q_n = a_n q_{n-1} + q_{n-2}`.

In Lean: Mathlib's `GenContFract.dens_recurrence`. -/
theorem dens_recurrence_book {K : Type*} [DivisionRing K] {g : GenContFract K} {n : ℕ}
    {gp : Pair K} {q₀ q₁ : K} (hs : g.s.get? (n + 1) = some gp) (h₀ : g.dens n = q₀)
    (h₁ : g.dens (n + 1) = q₁) : g.dens (n + 2) = gp.b * q₁ + gp.a * q₀ :=
  dens_recurrence hs h₀ h₁

/-- The numerators of `thm:cfr-recurrence`, shifted by two: `cfNumBook a (n + 2)` is `p_n`, and
the values at `0` and `1` are `p_{-2} = 0` and `p_{-1} = 1`. -/
noncomputable def cfNumBook (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => a n * cfNumBook a (n + 1) + cfNumBook a n

/-- The denominators of `thm:cfr-recurrence`, shifted by two: `cfDenBook a (n + 2)` is `q_n`,
and the values at `0` and `1` are `q_{-2} = 1` and `q_{-1} = 0`. -/
noncomputable def cfDenBook (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => a n * cfDenBook a (n + 1) + cfDenBook a n

/-- The continued fraction `[a₀; a₁, …, a_{n-1}, t]` whose last entry is `t`. For `n = 0` it is
`[t] = t`. -/
noncomputable def cfLastBook (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t => cfValueBook (a 0) (List.ofFn (fun i : Fin n => a (i + 1)) ++ [t])

/-- `[b; …, u, t] = [b; …, u + 1 / t]`. -/
theorem cfValueBook_append_pair (b u t : ℝ) (l : List ℝ) :
    cfValueBook b (l ++ [u, t]) = cfValueBook b (l ++ [u + t⁻¹]) := by
  induction l generalizing b with
  | nil => simp [cfValueBook]
  | cons c l ih => simp only [List.cons_append, cfValueBook, ih]

/-- `[a₀; …, a_n, t] = [a₀; …, a_{n-1}, a_n + 1 / t]`. -/
theorem cfLastBook_succ (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    cfLastBook a (n + 1) t = cfLastBook a n (a n + t⁻¹) := by
  cases n with
  | zero => simp [cfLastBook, cfValueBook]
  | succ m =>
    simp only [cfLastBook]
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc]
    simp only [Fin.val_castSucc, Fin.val_last, List.cons_append, List.nil_append]
    exact cfValueBook_append_pair _ _ _ _

theorem cfLastBook_eq (a : ℕ → ℝ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    ∀ t : ℝ, (n = 0 ∨ 0 < t) → cfLastBook a n t =
      (t * cfNumBook a (n + 1) + cfNumBook a n) / (t * cfDenBook a (n + 1) + cfDenBook a n) := by
  induction n with
  | zero => intro t _; simp [cfLastBook, cfNumBook, cfDenBook]
  | succ n ih =>
    intro t ht
    have ht0 : 0 < t := ht.resolve_left (Nat.succ_ne_zero n)
    have h' : n = 0 ∨ 0 < a n + t⁻¹ := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact Or.inl h
      · have := ha n h
        have := inv_pos.mpr ht0
        exact Or.inr (by linarith)
    rw [cfLastBook_succ, ih _ h']
    rw [show cfNumBook a (n + 1 + 1) = a n * cfNumBook a (n + 1) + cfNumBook a n from rfl,
      show cfDenBook a (n + 1 + 1) = a n * cfDenBook a (n + 1) + cfDenBook a n from rfl]
    refine (mul_div_mul_left _ _ ht0.ne').symm.trans ?_
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    congr 1
    · linear_combination cfNumBook a (n + 1) * hti
    · linear_combination cfDenBook a (n + 1) * hti

/-- **Theorem (the recurrence for the convergents).** Let `a₀, a₁, …` be reals with `a_i ≥ 1`
for `i ≥ 1`, and let `p_n` and `q_n` be given by `p_n = a_n p_{n-1} + p_{n-2}` and
`q_n = a_n q_{n-1} + q_{n-2}` from `p_{-2} = 0`, `p_{-1} = 1`, `q_{-2} = 1` and `q_{-1} = 0`.
Then `[a₀; a₁, …, a_{n-1}, t] = (t p_{n-1} + p_{n-2}) / (t q_{n-1} + q_{n-2})` for every real
`t ≥ 1`, and `[a₀; a₁, …, aₙ] = p_n / q_n`.

In Lean: `p_n` and `q_n` are `cfNumBook a (n + 2)` and `cfDenBook a (n + 2)`, and
`[a₀; a₁, …, a_{n-1}, t]` is `cfLastBook a n t`. -/
@[book "thm:cfr-recurrence"]
theorem cfr_recurrence (a : ℕ → ℝ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    (∀ t : ℝ, 1 ≤ t → cfLastBook a n t =
      (t * cfNumBook a (n + 1) + cfNumBook a n) / (t * cfDenBook a (n + 1) + cfDenBook a n)) ∧
    cfValueBook (a 0) (List.ofFn fun i : Fin n => a (i + 1)) =
      cfNumBook a (n + 2) / cfDenBook a (n + 2) := by
  refine ⟨fun t ht => cfLastBook_eq a ha n t (Or.inr (by linarith)), ?_⟩
  have hlast : cfValueBook (a 0) (List.ofFn fun i : Fin n => a (i + 1)) = cfLastBook a n (a n) := by
    cases n with
    | zero => simp [cfLastBook, cfValueBook]
    | succ m =>
      simp only [cfLastBook]
      rw [List.ofFn_succ', List.concat_eq_append]
      simp only [Fin.val_castSucc, Fin.val_last]
  have h : n = 0 ∨ 0 < a n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith [ha n h])
  rw [hlast, cfLastBook_eq a ha n (a n) h]
  rfl

/-- **Proposition (the determinant identity).** `p_n q_{n+1} - q_n p_{n+1} = (-1)^(n+1)` while
the expansion goes on at `n`.

In Lean: Mathlib's `SimpContFract.determinant`.

Partial: The second identity `p_n q_{n-2} - p_{n-2} q_n = (-1)^n a_n`, the claim
`gcd(p_n, q_n) = 1` for integer `a_n`, and the formula for `p_n / q_n - p_{n-1} / q_{n-1}` are
left out. -/
@[book "prop:cfr-determinant"]
theorem determinant_book (x : ℝ) {n : ℕ} (h : ¬ (GenContFract.of x).TerminatedAt n) :
    (GenContFract.of x).nums n * (GenContFract.of x).dens (n + 1) -
      (GenContFract.of x).dens n * (GenContFract.of x).nums (n + 1) = (-1) ^ (n + 1) :=
  (SimpContFract.of x).determinant h

/-- An upper bound for the error of a convergent: `|x - p_n / q_n| ≤ 1 / (q_n q_{n+1})` while
the expansion goes on at `n`.

In Lean: Mathlib's `GenContFract.abs_sub_convs_le`. -/
theorem abs_sub_convs_le_book (x : ℝ) {n : ℕ} (h : ¬ (GenContFract.of x).TerminatedAt n) :
    |x - (GenContFract.of x).convs n| ≤
      1 / ((GenContFract.of x).dens n * (GenContFract.of x).dens (n + 1)) :=
  abs_sub_convs_le h

/-- The complete quotients of `x`: `x_0 = x` and `x_{n+1} = 1 / (x_n - ⌊x_n⌋)`, so that
`x = [a₀; a₁, …, a_n, x_{n+1}]`. -/
noncomputable def cfCompleteBook (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (Int.fract (cfCompleteBook x n))⁻¹

theorem irrational_cfCompleteBook {x : ℝ} (hx : Irrational x) :
    ∀ n, Irrational (cfCompleteBook x n)
  | 0 => hx
  | n + 1 => by
    change Irrational (Int.fract (cfCompleteBook x n))⁻¹
    rw [← Int.self_sub_floor]
    exact ((irrational_cfCompleteBook hx n).sub_intCast _).inv

theorem fract_cfCompleteBook_ne_zero {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Int.fract (cfCompleteBook x n) ≠ 0 := by
  rw [← Int.self_sub_floor]
  exact ((irrational_cfCompleteBook hx n).sub_intCast _).ne_zero

theorem stream_cfCompleteBook {x : ℝ} (hx : Irrational x) :
    ∀ n, IntFractPair.stream x n = some (IntFractPair.of (cfCompleteBook x n))
  | 0 => IntFractPair.stream_zero x
  | n + 1 => IntFractPair.stream_succ_of_some (stream_cfCompleteBook hx n)
      (fract_cfCompleteBook_ne_zero hx n)

/-- **Theorem (the error of a convergent).** For irrational `x` and `n ≥ 0`,
`x - p_n / q_n = (-1)^n / (q_n (x_{n+1} q_n + q_{n-1}))`, and
`1 / (q_n (q_n + q_{n+1})) < |x - p_n / q_n| < 1 / (q_n q_{n+1}) ≤ 1 / q_n^2`.

In Lean: `q n` is `q_n`, `e` is `x - p_n / q_n`, `x_{n+1}` is `cfCompleteBook x (n + 1)`, and
`q_{-1} = 0` is the case `n = 0` of the `if`. -/
@[book "thm:cfr-error"]
theorem cfr_error {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let q := (GenContFract.of x).dens
    let e := x - (GenContFract.of x).convs n
    e = (-1) ^ n / (q n * (cfCompleteBook x (n + 1) * q n + if n = 0 then 0 else q (n - 1))) ∧
      1 / (q n * (q n + q (n + 1))) < |e| ∧ |e| < 1 / (q n * q (n + 1)) ∧
      1 / (q n * q (n + 1)) ≤ 1 / q n ^ 2 := by
  dsimp only
  set g := GenContFract.of x with hg
  have hs := stream_cfCompleteBook hx
  set a := cfCompleteBook x (n + 1) with ha_def
  have hP : (g.contsAux n).b = if n = 0 then 0 else g.dens (n - 1) := by
    cases n with
    | zero => simp [hg, zeroth_contAux_eq_one_zero]
    | succ m => simp only [Nat.succ_ne_zero, ite_false]; rfl
  have hE : x - g.convs n = (-1) ^ n / (g.dens n * (a * g.dens n + (g.contsAux n).b)) := by
    have := sub_convs_eq (hs n)
    dsimp only at this
    split_ifs at this with h0
    · exact absurd h0 (fract_cfCompleteBook_ne_zero hx n)
    · exact this
  have hsn : g.s.get? n = some ⟨1, ((IntFractPair.of a).b : ℝ)⟩ :=
    get?_of_eq_some_of_succ_get?_intFractPair_stream (hs (n + 1))
  have hrec : g.dens (n + 1) = (⌊a⌋ : ℝ) * g.dens n + (g.contsAux n).b := by
    have h1 := contsAux_recurrence hsn rfl rfl
    change (g.contsAux (n + 2)).b = _
    rw [h1]
    change ((IntFractPair.of a).b : ℝ) * (g.contsAux (n + 1)).b + 1 * (g.contsAux n).b = _
    rw [one_mul]
    rfl
  have hnt : ∀ m, ¬ g.TerminatedAt m := by
    intro m h
    have := get?_of_eq_some_of_succ_get?_intFractPair_stream (hs (m + 1))
    simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt, hg, this] at h
  have hQ : 0 < g.dens n := by
    have h1 : ((Nat.fib (n + 1) : ℕ) : ℝ) ≤ g.dens n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact succ_nth_fib_le_of_nth_den (Or.inl h)
      · exact succ_nth_fib_le_of_nth_den (Or.inr (hnt _))
    have h2 : (0 : ℝ) < (Nat.fib (n + 1) : ℕ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr n.succ_pos)
    linarith
  have hP0 : 0 ≤ (g.contsAux n).b := zero_le_of_contsAux_b
  have hairr : Irrational a := irrational_cfCompleteBook hx (n + 1)
  have hlo : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (hairr.ne_int ⌊a⌋).symm
  have hhi : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
  have hone : (1 : ℝ) ≤ ⌊a⌋ := by
    have := IntFractPair.one_le_succ_nth_stream_b (hs (n + 1))
    exact_mod_cast this
  set Q := g.dens n
  set Q1 := g.dens (n + 1)
  set P := (g.contsAux n).b
  have hD1 : Q1 < a * Q + P := by rw [hrec]; nlinarith
  have hD2 : a * Q + P < Q + Q1 := by rw [hrec]; nlinarith
  have hQQ1 : Q ≤ Q1 := by rw [hrec]; nlinarith
  have hQ1 : 0 < Q1 := by linarith
  have hDpos : 0 < Q * (a * Q + P) := mul_pos hQ (by linarith)
  have habs : |x - g.convs n| = 1 / (Q * (a * Q + P)) := by
    rw [hE, abs_div, abs_neg_one_pow, abs_of_pos hDpos]
  refine ⟨by rw [hE, hP], ?_, ?_, ?_⟩
  · rw [habs]
    exact one_div_lt_one_div_of_lt hDpos (mul_lt_mul_of_pos_left hD2 hQ)
  · rw [habs]
    exact one_div_lt_one_div_of_lt (mul_pos hQ hQ1) (mul_lt_mul_of_pos_left hD1 hQ)
  · refine one_div_le_one_div_of_le (pow_pos hQ 2) ?_
    nlinarith

/-! ### Approximation -/

/-- A fraction `p / q` with `q ≥ 1` is a best approximation of `x` if `|q' x - p'| > |q x - p|`
for every other fraction `p' / q'` with `1 ≤ q' ≤ q`. -/
@[book "def:cfr-best-approximation"]
def IsBestApproxBook (x : ℝ) (p q : ℤ) : Prop :=
  1 ≤ q ∧ ∀ p' q' : ℤ, 1 ≤ q' → q' ≤ q → (p' : ℚ) / q' ≠ (p : ℚ) / q →
    |(q : ℝ) * x - p| < |(q' : ℝ) * x - p'|

/-- **Proposition (Dirichlet's approximation theorem).** For each `N ≥ 1` there are integers `p`
and `q` with `1 ≤ q ≤ N` and `|q x - p| ≤ 1 / (N + 1)`.

In Lean: Mathlib's `Real.exists_int_int_abs_mul_sub_le`, with the bound `1 / (N + 1) < 1 / N`
and for every real `x`. -/
@[book "prop:cfr-dirichlet"]
theorem dirichlet_approx (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ p q : ℤ, 0 < q ∧ q ≤ N ∧ |(q : ℝ) * x - p| ≤ 1 / (N + 1) :=
  Real.exists_int_int_abs_mul_sub_le x hN

/-- **Proposition (Dirichlet, second part).** An irrational `x` has infinitely many fractions
`p / q` with `|x - p / q| < 1 / q^2`.

In Lean: Mathlib's `Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`. -/
@[book "prop:cfr-dirichlet"]
theorem infinite_good_approx {x : ℝ} (hx : Irrational x) :
    {q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ 2}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx

/-- **Theorem (Legendre's criterion).** If `|x - q| < 1 / (2 d^2)` for a fraction `q` with the
denominator `d`, then `q` is a convergent of `x`.

In Lean: Mathlib's `Real.exists_rat_eq_convergent`, which also holds for rational `x`. -/
@[book "thm:cfr-legendre-criterion"]
theorem legendre_criterion {x : ℝ} {q : ℚ} (h : |x - q| < 1 / (2 * (q.den : ℝ) ^ 2)) :
    ∃ n, q = convergentBook x n :=
  Real.exists_rat_eq_convergent h

/-- **Proposition (Hurwitz's theorem).** An irrational `x` has infinitely many fractions `p / q`
with `|x - p / q| < 1 / (√5 q^2)`.

In Lean: Mathlib's `Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational`.

Partial: That for the golden ratio `φ` no larger constant can take the place of `√5` is left out. -/
@[book "prop:cfr-hurwitz"]
theorem hurwitz {x : ℝ} (hx : Irrational x) :
    {q : ℚ | |x - q| < 1 / (√5 * (q.den : ℝ) ^ 2)}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hx

/-! ### Quadratic irrationals -/

/-- A quadratic irrational is an irrational real number `x` with `A x^2 + B x + C = 0` for some
integers `A`, `B` and `C`, not all `0`. -/
@[book "def:cfr-quadratic-irrational"]
def IsQuadIrrationalBook (x : ℝ) : Prop :=
  Irrational x ∧ ∃ A B C : ℤ, (A, B, C) ≠ (0, 0, 0) ∧ A * x ^ 2 + B * x + C = 0

end Math3.T1
