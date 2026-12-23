/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# P4 Chapter 3: Harmonic functions and drift

This module states and proves results of Chapter 3 of the volume P4.

* Harmonic and superharmonic functions of a chain on a set `D`.
* The minimal nonnegative solution of the system `u = φ` on `A`, `u = c + Pu` off `A`, as the
  least fixed point of a monotone map.
* The elimination for the hitting probabilities of a chain on `{0, …, N}`.
* The drift `PV - V` of a function, and the drift of a finite list of moves.
* The bound of Foster's criterion on the minimal solution with the cost `1`.

Not stated here: the supermartingale `f(X_n)` and all the recurrence and transience criteria
that rest on it (the recurrence by a superharmonic function, Liouville's theorem, the criteria
for transience and recurrence, the walk on `ℤ^d`, the birth and death chains, the queue, the
converse of Foster's criterion, the comparison theorem and the geometric ergodic theorem). The
path form of the minimal solution as a mean cost is not stated either.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open scoped ENNReal

section Harmonic

variable {S : Type*}

/-- **Definition (harmonic function of a chain).** Let `D ⊆ S`. A function `f : S → ℝ` is
harmonic on `D` if `∑_y P(x, y) |f(y)| < ∞` and `Pf(x) = f(x)` for each `x ∈ D`. If `D = S`,
then `f` is a harmonic function of the chain with the matrix `P`.

In Lean: `P` is a real matrix, the condition `∑_y P(x, y) |f(y)| < ∞` is `Summable`, and
`Pf(x)` is the sum `∑' y, P x y * f y`. The case `D = S` is `Set.univ`. -/
@[book "def:drift-harmonic"]
def IsHarmonicOnBook (P : S → S → ℝ) (D : Set S) (f : S → ℝ) : Prop :=
  ∀ x ∈ D, Summable (fun y ↦ P x y * |f y|) ∧ ∑' y, P x y * f y = f x

/-- **Definition (superharmonic function of a chain).** Let `D ⊆ S`. A function `f : S → ℝ` is
superharmonic on `D` if `∑_y P(x, y) |f(y)| < ∞` and `Pf(x) ≤ f(x)` for each `x ∈ D`. If
`D = S`, then `f` is a superharmonic function of the chain with the matrix `P`.

In Lean: as for `IsHarmonicOnBook`, with `≤` in place of `=`. A harmonic function is
superharmonic (`IsHarmonicOnBook.isSuperharmonicOn`). -/
@[book "def:drift-superharmonic"]
def IsSuperharmonicOnBook (P : S → S → ℝ) (D : Set S) (f : S → ℝ) : Prop :=
  ∀ x ∈ D, Summable (fun y ↦ P x y * |f y|) ∧ ∑' y, P x y * f y ≤ f x

theorem IsHarmonicOnBook.isSuperharmonicOn {P : S → S → ℝ} {D : Set S} {f : S → ℝ}
    (h : IsHarmonicOnBook P D f) : IsSuperharmonicOnBook P D f :=
  fun x hx ↦ ⟨(h x hx).1, (h x hx).2.le⟩

end Harmonic

section Minimal

variable {S : Type*}

open scoped Classical in
/-- The map `w ↦ (φ on A, c + Pw off A)` on the functions `S → [0, ∞]`. It is monotone. -/
noncomputable def costOpBook (P : S → S → ℝ≥0∞) (A : Set S) (c φ : S → ℝ≥0∞) :
    (S → ℝ≥0∞) →o (S → ℝ≥0∞) where
  toFun w x := if x ∈ A then φ x else c x + ∑' y, P x y * w y
  monotone' w w' h x := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact add_le_add le_rfl (tsum_le_tsum fun y ↦ mul_le_mul' le_rfl (h y))

open scoped Classical in
theorem costOpBook_apply (P : S → S → ℝ≥0∞) (A : Set S) (c φ w : S → ℝ≥0∞) (x : S) :
    costOpBook P A c φ w x = if x ∈ A then φ x else c x + ∑' y, P x y * w y :=
  rfl

/-- The least solution `u` of `u = φ` on `A` and `u = c + Pu` off `A`. -/
noncomputable def minimalSolutionBook (P : S → S → ℝ≥0∞) (A : Set S) (c φ : S → ℝ≥0∞) :
    S → ℝ≥0∞ :=
  OrderHom.lfp (costOpBook P A c φ)

/-- **Theorem (the minimal nonnegative solution).** Let `A ⊆ S`, `c : S \ A → [0, ∞)` and
`φ : A → [0, ∞)`. The function `u` of the mean cost satisfies `u = φ` on `A` and `u = c + Pu`
on `S \ A`. If `w : S → [0, ∞]` satisfies `w ≥ φ` on `A` and `w ≥ c + Pw` on `S \ A`, then
`w ≥ u` on `S`.

In Lean: partial. Here `u` is `minimalSolutionBook`, the least fixed point of `costOpBook` in
the complete lattice `S → [0, ∞]`. It solves the system, and it lies below each
supersolution `w`. That it is the mean cost `E_x[∑_{k < τ_A} c(X_k) + φ(X_{τ_A})]` is not
stated. The functions `c` and `φ` are given on all of `S`, and only their values off `A` and on
`A` count. -/
@[book "thm:drift-minimal-solution"]
theorem minimal_solution_book (P : S → S → ℝ≥0∞) (A : Set S) (c φ : S → ℝ≥0∞) :
    (∀ x ∈ A, minimalSolutionBook P A c φ x = φ x) ∧
      (∀ x ∉ A, minimalSolutionBook P A c φ x =
        c x + ∑' y, P x y * minimalSolutionBook P A c φ y) ∧
      ∀ w : S → ℝ≥0∞, (∀ x ∈ A, φ x ≤ w x) → (∀ x ∉ A, c x + ∑' y, P x y * w y ≤ w x) →
        minimalSolutionBook P A c φ ≤ w := by
  have hfix : costOpBook P A c φ (minimalSolutionBook P A c φ) = minimalSolutionBook P A c φ :=
    OrderHom.map_lfp (costOpBook P A c φ)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun w hA hc ↦ OrderHom.lfp_le _ ?_⟩
  · have := congrFun hfix x
    rw [costOpBook_apply, ite_eq_left hx] at this
    exact this.symm
  · have := congrFun hfix x
    rw [costOpBook_apply, ite_eq_right hx] at this
    exact this.symm
  · rw [Pi.le_def]
    intro x
    rw [costOpBook_apply]
    split_ifs with hx
    · exact hA x hx
    · exact hc x hx

/-- **Theorem (Foster's criterion).** Let `F ⊆ S` be finite and nonempty, `V : S → [0, ∞)` and
`ε > 0`, and suppose that `PV(x) ≤ V(x) - ε` for `x ∉ F` and `PV(x) < ∞` for `x ∈ F`. Then
`E_x[τ_F] ≤ V(x) / ε` for each `x ∈ S`. If `P` is irreducible, then it is positive recurrent.

In Lean: partial. The mean time `E_x[τ_F]` is the minimal solution with `A = F`, `φ = 0` and
`c = 1` (`thm:drift-minimal-solution`), and the bound is proved for this minimal solution: the
function `V / ε` is a supersolution. The bound needs only the condition off `F`, written
`PV(x) + ε ≤ V(x)`. The identity with `E_x[τ_F]` and the positive recurrence are not stated. -/
@[book "thm:drift-foster"]
theorem foster_book (P : S → S → ℝ≥0∞) (F : Set S) (V : S → ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hε' : ε ≠ ⊤) (hV : ∀ x ∉ F, ∑' y, P x y * V y + ε ≤ V x) (x : S) :
    minimalSolutionBook P F 1 0 x ≤ V x / ε := by
  refine (minimal_solution_book P F 1 0).2.2 (fun y ↦ V y / ε) (fun _ _ ↦ by simp)
    (fun z hz ↦ ?_) x
  simp only [Pi.one_apply, div_eq_mul_inv]
  have h1 : ∑' y, P z y * (V y * ε⁻¹) = (∑' y, P z y * V y) * ε⁻¹ := by
    rw [← ENNReal.tsum_mul_right]
    simp only [mul_assoc]
  rw [h1]
  have h2 := mul_le_mul' (hV z hz) (le_refl ε⁻¹)
  rw [add_mul, ENNReal.mul_inv_cancel hε hε', add_comm] at h2
  exact h2

end Minimal

section Elimination

/-- The coefficients `a_x` and `b_x` of the elimination, with `h_x = a_x h_{x+1} + b_x`:
`a_0 = 0`, `b_0 = 1`, and for `x ≥ 1` with `p = up(x)`, `q = 1 - p`,
`a_x = p / (1 - q a_{x-1})` and `b_x = q b_{x-1} / (1 - q a_{x-1})`. -/
noncomputable def hitCoeffBook (up : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | x + 1 =>
    (up (x + 1) / (1 - (1 - up (x + 1)) * (hitCoeffBook up x).1),
      (1 - up (x + 1)) * (hitCoeffBook up x).2 / (1 - (1 - up (x + 1)) * (hitCoeffBook up x).1))

/-- The values `h_x`, from `h_N = 0` down to `h_0`, by `h_x = a_x h_{x+1} + b_x`. -/
noncomputable def hitZeroBook (up : ℕ → ℝ) (N x : ℕ) : ℝ :=
  if _hx : x < N then (hitCoeffBook up x).1 * hitZeroBook up N (x + 1) + (hitCoeffBook up x).2
  else 0
termination_by N - x
decreasing_by omega

theorem hitZeroBook_of_lt (up : ℕ → ℝ) {N x : ℕ} (hx : x < N) :
    hitZeroBook up N x =
      (hitCoeffBook up x).1 * hitZeroBook up N (x + 1) + (hitCoeffBook up x).2 := by
  rw [hitZeroBook, dite_eq_left hx]

theorem hitZeroBook_self (up : ℕ → ℝ) (N : ℕ) : hitZeroBook up N N = 0 := by
  rw [hitZeroBook, dite_eq_right (lt_irrefl N)]

theorem hitCoeffBook_fst_mem {up : ℕ → ℝ} (hup : ∀ x, 1 ≤ x → 0 < up x ∧ up x < 1) (x : ℕ) :
    0 ≤ (hitCoeffBook up x).1 ∧ (hitCoeffBook up x).1 < 1 := by
  induction x with
  | zero => simp [hitCoeffBook]
  | succ x ih =>
    obtain ⟨hp0, hp1⟩ := hup (x + 1) (by omega)
    have hd : up (x + 1) < 1 - (1 - up (x + 1)) * (hitCoeffBook up x).1 := by
      nlinarith [ih.2]
    simp only [hitCoeffBook]
    exact ⟨div_nonneg hp0.le (by linarith), (div_lt_one (by linarith)).mpr hd⟩

/-- **Algorithm (hitting probabilities on a truncated state space).** `HitZero` returns
`h[x] = P_x(τ_0 < τ_N)` for `x = 0, …, N`, for a chain on `{0, 1, 2, …}` that steps from
`x ≥ 1` up with the probability `up(x)` and down with the probability `1 - up(x)`,
`0 < up(x) < 1`. It solves `h[0] = 1`, `h[N] = 0` and `h[x] = up(x) h[x+1] + (1 - up(x)) h[x-1]`
by elimination. The probability to hit `0` from `x` lies between `h[x]` and
`h[x] + (1 - h[x]) ψ(N)`.

In Lean: partial. `hitCoeffBook` and `hitZeroBook` are the two loops of the program, and the
result solves the system: `h[0] = 1`, `h[N] = 0`, and the equation at each `x` with
`1 ≤ x < N`. The bounds on the probability to hit `0` are not stated. -/
@[book "alg:drift-hitting"]
theorem hit_zero_book {up : ℕ → ℝ} (hup : ∀ x, 1 ≤ x → 0 < up x ∧ up x < 1) {N : ℕ}
    (hN : 1 ≤ N) :
    hitZeroBook up N 0 = 1 ∧ hitZeroBook up N N = 0 ∧
      ∀ x, 1 ≤ x → x < N → hitZeroBook up N x =
        up x * hitZeroBook up N (x + 1) + (1 - up x) * hitZeroBook up N (x - 1) := by
  refine ⟨?_, hitZeroBook_self up N, fun x hx1 hxN ↦ ?_⟩
  · rw [hitZeroBook_of_lt up (by omega : 0 < N)]
    simp [hitCoeffBook]
  · obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega]
    have e1 := hitZeroBook_of_lt up hxN
    have e0 := hitZeroBook_of_lt up (by omega : m < N)
    simp only [hitCoeffBook] at e1
    obtain ⟨ha0, ha1⟩ := hitCoeffBook_fst_mem hup m
    obtain ⟨hp0, hp1⟩ := hup (m + 1) (by omega)
    have hd : 0 < 1 - (1 - up (m + 1)) * (hitCoeffBook up m).1 := by nlinarith
    have key : (1 - (1 - up (m + 1)) * (hitCoeffBook up m).1) * hitZeroBook up N (m + 1) =
        up (m + 1) * hitZeroBook up N (m + 1 + 1) +
          (1 - up (m + 1)) * (hitCoeffBook up m).2 := by
      rw [e1]
      have hd' := hd.ne'
      field_simp
    rw [e0]
    linear_combination key

end Elimination

section Drift

variable {S : Type*}

/-- **Definition (drift of a function).** Let `V : S → [0, ∞)` and `x ∈ S` with `PV(x) < ∞`.
The drift of `V` at `x` is `PV(x) - V(x) = E_x[V(X_1) - V(X_0)]`.

In Lean: `PV(x) = ∑' y, P x y * V y` in `[0, ∞]`, and the drift is the real number
`PV(x) - V(x)`, which is right when `PV(x) < ∞`. -/
@[book "def:drift-drift"]
noncomputable def driftBook (P : S → S → ℝ≥0∞) (V : S → NNReal) (x : S) : ℝ :=
  (∑' y, P x y * (V y : ℝ≥0∞)).toReal - V x

/-- **Algorithm (the drift of a test function).** `Drift` returns the drift `PV(x) - V(x)`, the
sum of `P(x, y) (V(y) - V(x))` over the moves `y` from `x`. The function `row` lists the moves
from each state.

In Lean: a move is a pair of the next state and its probability. The spec
`driftCheckBook_eq` shows that when the probabilities of the moves from `x` add up to `1`, the
result is `∑ P(x, y) V(y) - V(x)`. -/
@[book "alg:drift-check"]
def driftCheckBook (row : S → List (S × ℝ)) (V : S → ℝ) (x : S) : ℝ :=
  ((row x).map fun m ↦ m.2 * (V m.1 - V x)).sum

theorem sum_map_mul_sub (l : List (S × ℝ)) (V : S → ℝ) (v : ℝ) :
    (l.map fun m ↦ m.2 * (V m.1 - v)).sum =
      (l.map fun m ↦ m.2 * V m.1).sum - (l.map Prod.snd).sum * v := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem driftCheckBook_eq (row : S → List (S × ℝ)) (V : S → ℝ) (x : S)
    (h : ((row x).map Prod.snd).sum = 1) :
    driftCheckBook row V x = ((row x).map fun m ↦ m.2 * V m.1).sum - V x := by
  rw [driftCheckBook, sum_map_mul_sub, h, one_mul]

end Drift

end Math3.P4
