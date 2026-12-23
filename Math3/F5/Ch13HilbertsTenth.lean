/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Dioph
import Mathlib.Tactic.Ring
import Math3.Core

/-!
# F5 Chapter 13: Hilbert's tenth problem

The statements of Chapter 13 of F5 Computability. A subset of `ℕ^n` is a `Set (Fin n → ℕ)`. A
Diophantine set is Mathlib's `Dioph`, and the Pell sequences are Mathlib's `Pell.xn` and
`Pell.yn`, for `a > 1`. The subtraction in `x * x - (a * a - 1) * y * y = 1` is the truncated
subtraction of `ℕ`, which does not change the equation, since its value is `1`.

These statements are not stated here: `thm:mrdp-ce`, `thm:mrdp-mrdp`, `thm:mrdp-tenth`,
`prop:mrdp-primes`, `prop:mrdp-binomial`, `thm:mrdp-bounded`, `cor:mrdp-bounded` and
`prop:mrdp-register`. They have a reason in the handbook. Part 3 of `prop:mrdp-closure`, the first
relation of `thm:mrdp-exponential` and its last sentence are not stated either.
-/

namespace Math3.F5

/-! ### Diophantine sets -/

/-- A Diophantine set `S ⊆ ℕ^n`: there is a polynomial `p` with integer coefficients in the
parameters `a` and some unknowns such that `a ∈ S` exactly when `p(a, x) = 0` for some values `x`
of the unknowns. This is Mathlib's `Dioph`, in which the unknowns are indexed by any type. -/
@[book "def:mrdp-diophantine"]
def MrdpDiophantine {n : ℕ} (S : Set (Fin n → ℕ)) : Prop := Dioph S

/-- A polynomial with finitely many unknowns gives a Diophantine set. -/
theorem mrdp_diophantine_of_fin {n k : ℕ} {S : Set (Fin n → ℕ)} (p : Poly (Fin n ⊕ Fin k))
    (h : ∀ a, a ∈ S ↔ ∃ x : Fin k → ℕ, p (Sum.elim a x) = 0) : MrdpDiophantine S :=
  ⟨Fin k, p, h⟩

/-- Part 1 of the closure properties: intersections. -/
@[book "prop:mrdp-closure"]
theorem mrdp_closure_inter {n : ℕ} {R S : Set (Fin n → ℕ)} (hR : MrdpDiophantine R)
    (hS : MrdpDiophantine S) : MrdpDiophantine (R ∩ S) :=
  Dioph.inter hR hS

/-- Part 1 of the closure properties: unions. -/
@[book "prop:mrdp-closure"]
theorem mrdp_closure_union {n : ℕ} {R S : Set (Fin n → ℕ)} (hR : MrdpDiophantine R)
    (hS : MrdpDiophantine S) : MrdpDiophantine (R ∪ S) :=
  Dioph.union hR hS

/-- Part 2 of the closure properties: the projection `{a : (a, y) ∈ R for some y}`. -/
@[book "prop:mrdp-closure"]
theorem mrdp_closure_proj {n : ℕ} {R : Set (Fin (n + 1) → ℕ)} (hR : MrdpDiophantine R) :
    MrdpDiophantine {a : Fin n → ℕ | ∃ y, Fin.snoc (α := fun _ => ℕ) a y ∈ R} := by
  have h1 := Dioph.reindex_dioph (S := R) (Option (Fin n))
    (fun i => Fin.lastCases (motive := fun _ => Option (Fin n)) none some i) hR
  have key : ∀ (a : Fin n → ℕ) (y : ℕ),
      (Option.elim' y a ∘ fun i => Fin.lastCases (motive := fun _ => Option (Fin n)) none some i)
        = Fin.snoc (α := fun _ => ℕ) a y := by
    intro a y
    funext i
    induction i using Fin.lastCases <;> simp
  exact (Dioph.ex1_dioph h1).ext fun a =>
    exists_congr fun y => iff_of_eq (congrArg (· ∈ R) (key a y))

/-! ### The Pell equation -/

/-- The Pell sequence `x_n(a)`, for `a ≥ 2`. -/
@[book "def:mrdp-pell-sequence"]
def mrdpX {a : ℕ} (a1 : 1 < a) (n : ℕ) : ℕ := Pell.xn a1 n

/-- The Pell sequence `y_n(a)`, for `a ≥ 2`. -/
@[book "def:mrdp-pell-sequence"]
def mrdpY {a : ℕ} (a1 : 1 < a) (n : ℕ) : ℕ := Pell.yn a1 n

/-- `x_n(a) + y_n(a) √d = (a + √d)^n` in `ℤ√d`, with `d = a² - 1`. -/
theorem mrdp_pell_pow {a : ℕ} (a1 : 1 < a) (n : ℕ) :
    (⟨mrdpX a1 n, mrdpY a1 n⟩ : Zsqrtd ((a * a - 1 : ℕ) : ℤ)) = ⟨a, 1⟩ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext <;> simp [mrdpX, mrdpY]
  | succ n ih =>
    rw [pow_succ, ← ih]
    exact Pell.pellZd_succ a1 n

/-- The solutions in `ℕ` of `x² - (a² - 1) y² = 1` are exactly the pairs `(x_n(a), y_n(a))`. -/
@[book "thm:mrdp-pell-solutions"]
theorem mrdp_pell_solutions {a : ℕ} (a1 : 1 < a) (x y : ℕ) :
    x * x - (a * a - 1) * y * y = 1 ↔ ∃ n, x = mrdpX a1 n ∧ y = mrdpY a1 n :=
  ⟨Pell.eq_pell a1, by rintro ⟨n, rfl, rfl⟩; exact Pell.pell_eq a1 n⟩

/-- Part 1 of the congruences: `y_n ≡ n (mod a - 1)` and `y_n ≡ n (mod 2)`. -/
@[book "prop:mrdp-congruences"]
theorem mrdp_congr_yn {a : ℕ} (a1 : 1 < a) (n : ℕ) :
    mrdpY a1 n ≡ n [MOD a - 1] ∧ mrdpY a1 n ≡ n [MOD 2] :=
  ⟨Pell.yn_modEq_a_sub_one a1 n, Pell.yn_modEq_two a1 n⟩

/-- Part 2 of the congruences: if `a ≡ b (mod c)`, then `x_n(a) ≡ x_n(b)` and
`y_n(a) ≡ y_n(b) (mod c)`. -/
@[book "prop:mrdp-congruences"]
theorem mrdp_congr_base {a b c : ℕ} (a1 : 1 < a) (b1 : 1 < b) (h : a ≡ b [MOD c]) (n : ℕ) :
    mrdpX a1 n ≡ mrdpX b1 n [MOD c] ∧ mrdpY a1 n ≡ mrdpY b1 n [MOD c] :=
  Pell.xy_modEq_of_modEq a1 b1 h n

/-- Part 3 of the congruences: `x_n - y_n (a - m) ≡ m^n (mod 2am - m² - 1)`, in `ℤ`. It holds for
every `m`, not only for `1 ≤ m ≤ a`. -/
@[book "prop:mrdp-congruences"]
theorem mrdp_congr_pow {a : ℕ} (a1 : 1 < a) (m n : ℕ) :
    Int.ModEq (2 * a * m - m * m - 1 : ℤ) ((mrdpX a1 n : ℤ) - mrdpY a1 n * (a - m))
      ((m : ℤ) ^ n) := by
  have h := Pell.x_sub_y_dvd_pow a1 m n
  rw [Int.modEq_iff_dvd]
  convert h using 1
  simp only [Pell.xz, Pell.yz, mrdpX, mrdpY, Nat.cast_pow]
  ring

/-- Part 4 of the congruences: `y_n ∣ y_t` exactly when `n ∣ t`. -/
@[book "prop:mrdp-congruences"]
theorem mrdp_congr_dvd {a : ℕ} (a1 : 1 < a) (n t : ℕ) :
    mrdpY a1 n ∣ mrdpY a1 t ↔ n ∣ t :=
  Pell.y_dvd_iff a1 n t

/-- Part 4 of the congruences: `y_n² ∣ y_t` implies `y_n ∣ t`. -/
@[book "prop:mrdp-congruences"]
theorem mrdp_congr_sq_dvd {a : ℕ} (a1 : 1 < a) {n t : ℕ}
    (h : mrdpY a1 n * mrdpY a1 n ∣ mrdpY a1 t) : mrdpY a1 n ∣ t :=
  Pell.dvd_of_ysq_dvd a1 h

/-- Part 5 of the congruences, with `x_{2n + j} ≡ -x_j` written as `x_{2n + j} + x_j ≡ 0`:
`x_{2n + j} + x_j ≡ 0` and `x_{4n + j} ≡ x_j (mod x_n)`, and for `j ≤ 2n` also
`x_{2n - j} + x_j ≡ 0` and `x_{4n - j} ≡ x_j (mod x_n)`. -/
@[book "prop:mrdp-congruences"]
theorem mrdp_congr_period {a : ℕ} (a1 : 1 < a) (n j : ℕ) :
    mrdpX a1 (2 * n + j) + mrdpX a1 j ≡ 0 [MOD mrdpX a1 n] ∧
      mrdpX a1 (4 * n + j) ≡ mrdpX a1 j [MOD mrdpX a1 n] ∧
      (j ≤ 2 * n → mrdpX a1 (2 * n - j) + mrdpX a1 j ≡ 0 [MOD mrdpX a1 n] ∧
        mrdpX a1 (4 * n - j) ≡ mrdpX a1 j [MOD mrdpX a1 n]) :=
  ⟨Pell.xn_modEq_x2n_add a1 n j, Pell.xn_modEq_x4n_add a1 n j,
    fun h => ⟨Pell.xn_modEq_x2n_sub a1 h, Pell.xn_modEq_x4n_sub a1 h⟩⟩

/-- The step-down lemma: if `0 < i ≤ n`, `j < 4n` and `x_i ≡ x_j (mod x_n)`, then `j = i` or
`j = 4n - i`. -/
@[book "prop:mrdp-step-down"]
theorem mrdp_step_down {a : ℕ} (a1 : 1 < a) {i j n : ℕ} (hi : 0 < i) (hin : i ≤ n)
    (hj : j < 4 * n) (h : mrdpX a1 i ≡ mrdpX a1 j [MOD mrdpX a1 n]) : j = i ∨ j = 4 * n - i :=
  (Pell.eq_of_xn_modEq' a1 hi hin hj.le h.symm).imp id fun h => by omega

/-! ### Exponential Diophantine relations -/

/-- Expressions built from variables and constants in `ℕ` by `+`, `·` and `u^v`. -/
@[book "def:mrdp-exponential-diophantine"]
inductive MrdpExpr (α : Type) : Type
  | var : α → MrdpExpr α
  | const : ℕ → MrdpExpr α
  | add : MrdpExpr α → MrdpExpr α → MrdpExpr α
  | mul : MrdpExpr α → MrdpExpr α → MrdpExpr α
  | pow : MrdpExpr α → MrdpExpr α → MrdpExpr α

/-- The value of an expression at values `v` of the variables. -/
@[book "def:mrdp-exponential-diophantine"]
def MrdpExpr.eval {α : Type} (v : α → ℕ) : MrdpExpr α → ℕ
  | .var i => v i
  | .const c => c
  | .add e f => e.eval v + f.eval v
  | .mul e f => e.eval v * f.eval v
  | .pow e f => e.eval v ^ f.eval v

/-- An exponential Diophantine relation: `R(a) ⟺ ∃ x₁ ⋯ ∃ x_k, E(a, x) = F(a, x)` for two
expressions `E` and `F` in the parameters `a` and the unknowns `x`. -/
@[book "def:mrdp-exponential-diophantine"]
def MrdpExpDiophantine {n : ℕ} (R : Set (Fin n → ℕ)) : Prop :=
  ∃ (k : ℕ) (E F : MrdpExpr (Fin n ⊕ Fin k)),
    ∀ a, a ∈ R ↔ ∃ x : Fin k → ℕ, E.eval (Sum.elim a x) = F.eval (Sum.elim a x)

/-- The relation `m = n^k` is Diophantine. -/
@[book "thm:mrdp-exponential"]
theorem mrdp_pow_dioph : MrdpDiophantine {v : Fin 3 → ℕ | v 0 = v 1 ^ v 2} :=
  Dioph.eq_dioph (Dioph.proj_dioph 0)
    (Dioph.pow_dioph (Dioph.proj_dioph 1) (Dioph.proj_dioph 2))

end Math3.F5
