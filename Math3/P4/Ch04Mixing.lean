/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Process.Stopping
import Math3.Core

/-!
# P4 Chapter 4: Mixing times

This module states and proves results of Chapter 4 of the volume P4, for a chain on a finite
set `S` with a real transition matrix `P`.

* The total variation distance `d(t)` of the rows of `P^t` to a law `π`, and the list
  `d(0), …, d(T)`.
* The mixing time `t_mix(ε)`, and the fact that `d(t)` does not grow with `t`.
* Lazy chains and the lazy version `(P + I) / 2` of a matrix.
* Strong stationary times and the separation distance.
* The symmetrized matrix of a reversible chain, its spectral gap, its absolute spectral gap and
  the relaxation time.
* The flow `Q(A, B)`, the ratio `Φ(A)`, the conductance `Φ_*`, the conductance by search
  and the bottleneck bound.
* The bound `d(t) ≤ s(t)` and the coupling inequality `‖law X - law Y‖_TV ≤ P(X ≠ Y)`.
* The riffle shuffle for a word of bits, the exact distance after `k` riffle shuffles, and
  the lemma on the inverse of a shuffle.

Not stated here: the two inequalities `d(t) ≤ d̄(t) ≤ 2 d(t)` and the submultiplicative bound
of `d̄`, the coupling of a chain and the coupling time, the walks on the cycle and on the
hypercube, the bound of `s(t)` by a strong stationary time, the top to random shuffle, the
strong stationary time of the inverse riffle shuffle, the theorem of Bayer and Diaconis, the
place of the eigenvalues, the spectral bounds of the mixing time, the eigenvalues of the two
walks and Cheeger's inequality. The algorithm for the spectral gap is not given either.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open Finset MeasureTheory

section Distance

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- The total variation distance `‖μ - ν‖_TV = ½ ∑_x |μ(x) - ν(x)|` of two laws on a finite
set. -/
noncomputable def tvBook (μ ν : S → ℝ) : ℝ := (∑ x, |μ x - ν x|) / 2

/-- The distance `d(t) = max_x ‖P^t(x, ·) - π‖_TV` of the chain at the time `t`. -/
noncomputable def distanceBook (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  ⨆ x, tvBook ((P ^ t) x) π

/-- **Algorithm (the distance by powers of the matrix).** The function multiplies `P^t` by `P`
in each step and takes the row that is farthest from `π`. For a chain with `N` states one step
costs `N^3` multiplications, so it serves for some hundred states.

In Lean: the list `d(0), …, d(T)` of the distances `distanceBook`, with the total variation
distance `tvBook`. This is a partial tie: the step by step product of the matrices and its cost
are not given, only the values that the function returns. -/
@[book "alg:mixt-tv"]
noncomputable def distanceListBook (P : Matrix S S ℝ) (π : S → ℝ) (T : ℕ) : List ℝ :=
  (List.range (T + 1)).map (distanceBook P π)

theorem length_distanceListBook (P : Matrix S S ℝ) (π : S → ℝ) (T : ℕ) :
    (distanceListBook P π T).length = T + 1 := by
  simp [distanceListBook]

variable {P : Matrix S S ℝ} {π : S → ℝ}

/-- One step of the chain does not move a row farther from `π` than the rows it mixes. -/
theorem tvBook_row_succ_le (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1) (t : ℕ)
    (x : S) : tvBook ((P ^ (t + 1)) x) π ≤ ∑ z, P x z * tvBook ((P ^ t) z) π := by
  unfold tvBook
  have h : ∀ y, (P ^ (t + 1)) x y - π y = ∑ z, P x z * ((P ^ t) z y - π y) := by
    intro y
    rw [pow_succ', Matrix.mul_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul]
  calc (∑ y, |(P ^ (t + 1)) x y - π y|) / 2
      = (∑ y, |∑ z, P x z * ((P ^ t) z y - π y)|) / 2 := by simp_rw [h]
    _ ≤ (∑ y, ∑ z, P x z * |(P ^ t) z y - π y|) / 2 := by
        gcongr with y
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp_rw [abs_mul, abs_of_nonneg (hP0 _ _)]
    _ = ∑ z, P x z * ((∑ y, |(P ^ t) z y - π y|) / 2) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [mul_div_assoc', Finset.mul_sum]

/-- **Proposition (two distances).** For all `s, t ≥ 0`: 1. `d(t) ≤ d̄(t) ≤ 2 d(t)`;
2. `d̄(s + t) ≤ d̄(s) d̄(t)`; 3. `d(t + 1) ≤ d(t)` and `d(s + t) ≤ d(s) d̄(t)`.

In Lean: `P` is a stochastic matrix (nonnegative entries, rows of sum `1`) on a nonempty finite
set, `π` is any function, and `d` is `distanceBook`. This is a partial tie: only the first claim
of part 3, `d(t + 1) ≤ d(t)`, is proved, in the form that `d` is antitone. The distance `d̄` and
parts 1 and 2 are not stated. -/
@[book "prop:mixt-submultiplicative"]
theorem distance_antitone_book [Nonempty S] (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) : Antitone (distanceBook P π) := by
  refine antitone_nat_of_succ_le fun t ↦ ciSup_le fun x ↦ ?_
  refine (tvBook_row_succ_le hP0 hP1 t x).trans ?_
  have hle : ∀ z, tvBook ((P ^ t) z) π ≤ distanceBook P π t := fun z ↦
    le_ciSup (Set.finite_range fun y ↦ tvBook ((P ^ t) y) π).bddAbove z
  calc ∑ z, P x z * tvBook ((P ^ t) z) π ≤ ∑ z, P x z * distanceBook P π t :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hle z) (hP0 x z)
    _ = distanceBook P π t := by rw [← Finset.sum_mul, hP1, one_mul]

/-- **Definition (mixing time).** Let `0 < ε < 1`. The mixing time of the chain at the level `ε`
is `t_mix(ε) = min {t ≥ 0 : d(t) ≤ ε}`.

In Lean: the least `t : ℕ` with `distanceBook P π t ≤ ε`, as `sInf` of a set of natural
numbers. The bound `0 < ε < 1` is not needed for the definition. If no such `t` exists, the
value is `0`. -/
@[book "def:mixt-mixing-time"]
noncomputable def mixingTimeBook (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t | distanceBook P π t ≤ ε}

theorem mixingTimeBook_le {ε : ℝ} {t : ℕ} (h : distanceBook P π t ≤ ε) :
    mixingTimeBook P π ε ≤ t :=
  Nat.sInf_le h

theorem distance_mixingTimeBook_le {ε : ℝ} (h : ∃ t, distanceBook P π t ≤ ε) :
    distanceBook P π (mixingTimeBook P π ε) ≤ ε :=
  Nat.sInf_mem (s := {t | distanceBook P π t ≤ ε}) h

/-- After the mixing time the distance stays at most `ε`. -/
theorem distance_le_of_mixingTimeBook_le [Nonempty S] (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) {ε : ℝ} (h : ∃ t, distanceBook P π t ≤ ε) {t : ℕ}
    (ht : mixingTimeBook P π ε ≤ t) : distanceBook P π t ≤ ε :=
  (distance_antitone_book hP0 hP1 ht).trans (distance_mixingTimeBook_le h)

/-- **Definition (separation distance).** The separation distance of the chain at the time `t`
is `s(t) = max_{x, y ∈ S} (1 - P^t(x, y) / π(y))`.

In Lean: the maximum is the supremum `⨆ x, ⨆ y` over the finite set `S`. -/
@[book "def:mixt-separation"]
noncomputable def separationBook (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  ⨆ x, ⨆ y, (1 - (P ^ t) x y / π y)

/-- The rows of `P^t` sum to `1` when the rows of `P` do. -/
theorem sum_pow_row_book (hP1 : ∀ x, ∑ y, P x y = 1) (t : ℕ) (x : S) :
    ∑ y, (P ^ t) x y = 1 := by
  induction t generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one, hP1]

omit [DecidableEq S] in
/-- The total variation distance to a positive law `q` is at most `max_y (1 - p(y) / q(y))`. -/
theorem tvBook_le_separation [Nonempty S] {p q : S → ℝ} (hq : ∀ y, 0 < q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) : tvBook p q ≤ ⨆ y, (1 - p y / q y) := by
  set s := ⨆ y, (1 - p y / q y) with hs
  have hle : ∀ y, 1 - p y / q y ≤ s := fun y ↦
    le_ciSup (Set.finite_range fun z ↦ 1 - p z / q z).bddAbove y
  have hs0 : 0 ≤ s := by
    by_contra h
    rw [not_le] at h
    have hlt : ∀ y, q y < p y := fun y ↦ by
      have := (hle y).trans_lt h
      rwa [sub_neg, one_lt_div (hq y)] at this
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y (_ : y ∈ univ) ↦ hlt y
    linarith
  have hy : ∀ y, |p y - q y| = 2 * max (q y - p y) 0 + (p y - q y) := by
    intro y
    rcases le_total (p y) (q y) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  have hm : ∀ y, max (q y - p y) 0 ≤ q y * s := by
    intro y
    refine max_le ?_ (mul_nonneg (hq y).le hs0)
    have h1 := mul_le_mul_of_nonneg_left (hle y) (hq y).le
    have h2 : q y * (p y / q y) = p y := by
      have := (hq y).ne'
      field_simp
    rw [mul_sub, mul_one, h2] at h1
    exact h1
  unfold tvBook
  simp_rw [hy]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1, ← Finset.mul_sum]
  have h3 := Finset.sum_le_sum fun y (_ : y ∈ univ) ↦ hm y
  rw [← Finset.sum_mul, hq1, one_mul] at h3
  linarith

/-- **Theorem (bound by a strong stationary time).** Suppose that for each start `x` there is a
strong stationary time `τ_x`. Then for each `t ≥ 0`, `d(t) ≤ s(t) ≤ max_{x ∈ S} P_x(τ_x > t)`.

In Lean: partial. Only the first inequality `d(t) ≤ s(t)` is proved, for a matrix `P` whose rows
sum to `1` and a positive law `π`, with `d` the distance `distanceBook` and `s` the separation
distance `separationBook`. The bound of `s(t)` by the strong stationary times is not stated. -/
@[book "thm:mixt-sst-bound"]
theorem distance_le_separation_book [Nonempty S] (hP1 : ∀ x, ∑ y, P x y = 1)
    (hπ : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1) (t : ℕ) :
    distanceBook P π t ≤ separationBook P π t := by
  unfold distanceBook separationBook
  exact ciSup_mono (Set.finite_range _).bddAbove fun x ↦
    tvBook_le_separation hπ (sum_pow_row_book hP1 t x) hπ1

omit [DecidableEq S] in
/-- The total variation distance is at least the mass that `p` lacks on a set `B`. -/
theorem sum_sub_le_tvBook {p q : S → ℝ} (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1)
    (B : Finset S) : ∑ y ∈ B, (q y - p y) ≤ tvBook p q := by
  classical
  unfold tvBook
  have e : ∑ y ∈ B, (q y - p y) + ∑ y ∈ Bᶜ, (q y - p y) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hq1, hp1, sub_self]
  have hB : ∑ y ∈ B, (q y - p y) ≤ ∑ y ∈ B, |p y - q y| :=
    Finset.sum_le_sum fun y _ ↦ by
      rw [abs_sub_comm]
      exact le_abs_self _
  have hBc : -∑ y ∈ Bᶜ, (q y - p y) ≤ ∑ y ∈ Bᶜ, |p y - q y| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun y _ ↦ by
      rw [neg_sub]
      exact le_abs_self _
  have e2 : ∑ y, |p y - q y| = ∑ y ∈ B, |p y - q y| + ∑ y ∈ Bᶜ, |p y - q y| :=
    (Finset.sum_add_sum_compl B _).symm
  rw [e2]
  linarith

omit [DecidableEq S] in
/-- **Theorem (the coupling bound).** Suppose that for each pair `x, y` of states there is a
coupling of the chain from `x` and `y`. Then `d(t) ≤ d̄(t) ≤ max_{x, y ∈ S} P(T_{x,y} > t)`.

In Lean: partial. The coupling inequality behind the bound is proved: for two random elements
`X` and `Y` of the finite set `S` on one space with a finite measure `μ`, the total variation
distance of their laws is at most `μ(X ≠ Y)`. The laws are the vectors `x ↦ μ(X = x)` and
`x ↦ μ(Y = x)` in `ℝ`. The coupling of the chain, the distance `d̄` and the coupling time
`T_{x,y}` are not stated. -/
@[book "thm:mixt-coupling-bound"]
theorem coupling_book {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → S}
    (hX : Measurable X) (hY : Measurable Y) :
    tvBook (fun x ↦ μ.real (X ⁻¹' {x})) (fun x ↦ μ.real (Y ⁻¹' {x})) ≤
      μ.real {ω | X ω ≠ Y ω} := by
  set D := {ω | X ω ≠ Y ω} with hD
  have hDm : MeasurableSet D := (measurableSet_eq_fun hX hY).compl
  have hs : ∀ x, X ⁻¹' {x} \ D = Y ⁻¹' {x} \ D := by
    intro x
    ext ω
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff, hD, Set.mem_ofPred_eq,
      ne_eq, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.symm.trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2.trans h1, h2⟩
  have hx : ∀ x, |μ.real (X ⁻¹' {x}) - μ.real (Y ⁻¹' {x})| ≤
      μ.real (X ⁻¹' {x} ∩ D) + μ.real (Y ⁻¹' {x} ∩ D) := by
    intro x
    rw [← measureReal_sdiff_add_inter (s := X ⁻¹' {x}) hDm,
      ← measureReal_sdiff_add_inter (s := Y ⁻¹' {x}) hDm, hs x]
    have h1 : 0 ≤ μ.real (X ⁻¹' {x} ∩ D) := measureReal_nonneg
    have h2 : 0 ≤ μ.real (Y ⁻¹' {x} ∩ D) := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∀ Z : Ω → S, Measurable Z → ∑ x, μ.real (Z ⁻¹' {x} ∩ D) = μ.real D := by
    intro Z hZ
    calc ∑ x, μ.real (Z ⁻¹' {x} ∩ D) = ∑ x, (μ.restrict D).real (Z ⁻¹' {x}) :=
          Finset.sum_congr rfl fun x _ ↦
            (measureReal_restrict_apply (hZ (measurableSet_singleton x))).symm
      _ = (μ.restrict D).real (Z ⁻¹' ((Finset.univ : Finset S) : Set S)) :=
          sum_measureReal_preimage_singleton _ fun y _ ↦ hZ (measurableSet_singleton y)
      _ = μ.real D := by
          rw [Finset.coe_univ, Set.preimage_univ, measureReal_restrict_apply MeasurableSet.univ,
            Set.univ_inter]
  unfold tvBook
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ univ) ↦ hx x
  rw [Finset.sum_add_distrib, hsum X hX, hsum Y hY] at h3
  linarith

end Distance

section Lazy

variable {S : Type*} [DecidableEq S]

/-- **Definition (lazy chain).** A chain is a lazy chain if `P(x, x) ≥ ½` for each state `x`.
The lazy version of a transition matrix `P` is `½ (P + I)`.

In Lean: `IsLazyBook P` says `1/2 ≤ P x x` for each `x`, and `lazyBook P` is the lazy version.
The lazy version of a matrix with nonnegative entries is lazy (`lazyBook_isLazy`). -/
@[book "def:mixt-lazy"]
def IsLazyBook (P : Matrix S S ℝ) : Prop := ∀ x, 1 / 2 ≤ P x x

/-- The lazy version `½ (P + I)` of a matrix. -/
noncomputable def lazyBook (P : Matrix S S ℝ) : Matrix S S ℝ := (1 / 2 : ℝ) • (P + 1)

theorem lazyBook_isLazy {P : Matrix S S ℝ} (hP0 : ∀ x y, 0 ≤ P x y) :
    IsLazyBook (lazyBook P) := by
  intro x
  simp only [lazyBook, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
  linarith [hP0 x x]

end Lazy

section StrongStationary

variable {S Ω : Type*} {m : MeasurableSpace Ω}

/-- **Definition (strong stationary time).** Let `(X_t)` be a chain with respect to `(𝓕_t)`
from the start `x`. A stopping time `τ` for `(𝓕_t)` is a strong stationary time if
`P_x(τ < ∞) = 1` and `P_x(τ = t, X_t = y) = P_x(τ = t) π(y)` for all `t ≥ 0` and `y ∈ S`.

In Lean: `μ` is the law `P_x`, the process `X` and the filtration `𝓕` are given, `τ` takes
values in `WithTop ℕ`, and `π` takes values in `ℝ≥0∞`. That `X` is a chain from `x` is not part
of the definition. -/
@[book "def:mixt-sst"]
def IsStrongStationaryTimeBook (μ : Measure Ω) (𝓕 : Filtration ℕ m) (X : ℕ → Ω → S)
    (π : S → ENNReal) (τ : Ω → WithTop ℕ) : Prop :=
  IsStoppingTime 𝓕 τ ∧ μ {ω | τ ω < ⊤} = 1 ∧
    ∀ (t : ℕ) (y : S), μ {ω | τ ω = t ∧ X t ω = y} = μ {ω | τ ω = t} * π y

end StrongStationary

section Spectral

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The symmetrized matrix `A(x, y) = √π(x) P(x, y) / √π(y)` of a chain. -/
noncomputable def symmBook (P : Matrix S S ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ √(π x) * P x y / √(π y)

omit [Fintype S] [DecidableEq S] in
/-- If `P` is reversible with respect to a positive `π`, the symmetrized matrix is symmetric. -/
theorem symmBook_isHermitian {P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (hrev : ∀ x y, π x * P x y = π y * P y x) : (symmBook P π).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y ↦ ?_
  simp only [symmBook, Matrix.of_apply, star_trivial]
  have hx := Real.sqrt_pos.2 (hπ x)
  have hy := Real.sqrt_pos.2 (hπ y)
  rw [div_eq_div_iff hx.ne' hy.ne', mul_right_comm, Real.mul_self_sqrt (hπ y).le,
    mul_right_comm, Real.mul_self_sqrt (hπ x).le, hrev]

variable {P : Matrix S S ℝ} {π : S → ℝ}

/-- **Definition (spectral gap of a chain).** Let `P` be irreducible and reversible. Its
spectral gap is `γ = 1 - λ₂`. Its absolute spectral gap is `γ_* = 1 - λ_*`, with
`λ_* = max {|λ_j| : 2 ≤ j ≤ N}`.

In Lean: the eigenvalues `λ₁ ≥ λ₂ ≥ … ≥ λ_N` are those of the symmetrized matrix `symmBook P π`,
which is symmetric when `P` is reversible (`symmBook_isHermitian`). They are
`hA.eigenvalues₀`, indexed from `0`, so `λ₂` is the entry at `1`. The gap needs at least two
states. The absolute spectral gap is `absSpectralGapBook`. -/
@[book "def:mixt-spectral-gap"]
noncomputable def spectralGapBook (hA : (symmBook P π).IsHermitian)
    (h2 : 1 < Fintype.card S) : ℝ :=
  1 - hA.eigenvalues₀ ⟨1, h2⟩

/-- The absolute spectral gap `γ_* = 1 - max {|λ_j| : 2 ≤ j ≤ N}`. -/
noncomputable def absSpectralGapBook (hA : (symmBook P π).IsHermitian) : ℝ :=
  1 - ⨆ j : {j : Fin (Fintype.card S) // 1 ≤ j.val}, |hA.eigenvalues₀ j|

/-- The eigenvalues are in the order `λ₁ ≥ λ₂ ≥ … ≥ λ_N`. -/
theorem eigenvalues₀_antitone_book (hA : (symmBook P π).IsHermitian) :
    Antitone hA.eigenvalues₀ :=
  hA.eigenvalues₀_antitone

/-- **Definition (relaxation time).** The relaxation time of an irreducible, aperiodic and
reversible chain is `t_rel = 1 / γ_*`.

In Lean: `1 / absSpectralGapBook hA`, with the eigenvalues of the symmetrized matrix. -/
@[book "def:mixt-relaxation-time"]
noncomputable def relaxationTimeBook (hA : (symmBook P π).IsHermitian) : ℝ :=
  1 / absSpectralGapBook hA

end Spectral

section Conductance

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The flow `Q(A, B) = ∑_{x ∈ A} ∑_{y ∈ B} π(x) P(x, y)` from `A` to `B`. -/
noncomputable def flowBook (P : Matrix S S ℝ) (π : S → ℝ) (A B : Finset S) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, π x * P x y

/-- The ratio `Φ(A) = Q(A, Aᶜ) / π(A)`. -/
noncomputable def ratioBook (P : Matrix S S ℝ) (π : S → ℝ) (A : Finset S) : ℝ :=
  flowBook P π A Aᶜ / ∑ x ∈ A, π x

/-- **Definition (conductance of a chain).** Let `P` be irreducible with the stationary law `π`.
For `A, B ⊆ S` let `Q(A, B) = ∑_{x ∈ A} ∑_{y ∈ B} π(x) P(x, y)` be the flow from `A` to `B`,
and for `A ≠ ∅` let `Φ(A) = Q(A, Aᶜ) / π(A)`. The conductance of a chain is
`Φ_* = min {Φ(A) : A ⊆ S, 0 < π(A) ≤ ½}`.

In Lean: `Q` is `flowBook` and `Φ` is `ratioBook`. The minimum is the infimum over the finite
type of the sets `A` with `0 < π(A) ≤ 1/2`; it is at most each `Φ(A)` (`conductanceBook_le`).
The definition does not need that `P` is irreducible or that `π` is stationary. -/
@[book "def:mixt-conductance"]
noncomputable def conductanceBook (P : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  ⨅ A : {A : Finset S // 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2}, ratioBook P π A

theorem conductanceBook_le {P : Matrix S S ℝ} {π : S → ℝ} {A : Finset S}
    (h0 : 0 < ∑ x ∈ A, π x) (h1 : ∑ x ∈ A, π x ≤ 1 / 2) :
    conductanceBook P π ≤ ratioBook P π A :=
  ciInf_le (f := fun B : {B : Finset S // 0 < ∑ x ∈ B, π x ∧ ∑ x ∈ B, π x ≤ 1 / 2} ↦
    ratioBook P π B) (Set.finite_range _).bddBelow ⟨A, h0, h1⟩

/-- **Algorithm (the conductance by search).** The function tries all sets of states, each
given by the bits of a number. The work doubles with each further state, so this serves for
about 20 states.

In Lean: partial. The minimum of `Φ(A) = Q(A, Aᶜ) / π(A)` over the finite set of all sets `A`
with `0 < π(A) ≤ ½`, as `Finset.inf'` over a filter of all the sets, when there is such a set.
It is equal to the conductance `conductanceBook` (`conductanceSearchBook_eq`). The bits of a
number that give a set, the tolerance of the program and the set that it returns are not
given. -/
@[book "alg:mixt-conductance"]
noncomputable def conductanceSearchBook (P : Matrix S S ℝ) (π : S → ℝ)
    (h : (univ.filter fun A : Finset S ↦ 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2).Nonempty) :
    ℝ :=
  (univ.filter fun A : Finset S ↦ 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2).inf' h
    (ratioBook P π)

theorem conductanceSearchBook_eq (P : Matrix S S ℝ) (π : S → ℝ)
    (h : (univ.filter fun A : Finset S ↦ 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2).Nonempty) :
    conductanceSearchBook P π h = conductanceBook P π := by
  have hmem : ∀ B : Finset S, B ∈ (univ.filter fun A : Finset S ↦
      0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2) ↔ 0 < ∑ x ∈ B, π x ∧ ∑ x ∈ B, π x ≤ 1 / 2 :=
    fun B ↦ by simp
  obtain ⟨A, hA⟩ := id h
  have hA' := (hmem A).1 hA
  have : Nonempty {A : Finset S // 0 < ∑ x ∈ A, π x ∧ ∑ x ∈ A, π x ≤ 1 / 2} := ⟨⟨A, hA'⟩⟩
  unfold conductanceSearchBook conductanceBook
  refine le_antisymm
    (le_ciInf fun B ↦ Finset.inf'_le _ ((hmem B).2 B.2)) ?_
  exact Finset.le_inf' _ _ fun B hB ↦ conductanceBook_le ((hmem B).1 hB).1 ((hmem B).1 hB).2

end Conductance

section Bottleneck

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}

/-- The powers of a matrix with entries `≥ 0` have entries `≥ 0`. -/
theorem matrix_pow_nonneg_book (hP0 : ∀ x y, 0 ≤ P x y) (t : ℕ) (x y : S) :
    0 ≤ (P ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (hP0 z y)

/-- A stationary law `π` of `P` is a stationary law of each power `P^t`. -/
theorem sum_mul_pow_book (hst : ∀ y, ∑ x, π x * P x y = π y) (t : ℕ) (y : S) :
    ∑ x, π x * (P ^ t) x y = π y := by
  induction t generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, ih, hst]

/-- The first part of the bottleneck bound: `d(t) ≥ ½ - t Φ(A)`. -/
theorem half_sub_le_distance_book (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (hst : ∀ y, ∑ x, π x * P x y = π y) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    {A : Finset S} (hA0 : 0 < ∑ x ∈ A, π x) (hA1 : ∑ x ∈ A, π x ≤ 1 / 2) (t : ℕ) :
    1 / 2 - t * ratioBook P π A ≤ distanceBook P π t := by
  set ν : ℕ → S → ℝ := fun t y ↦ ∑ x ∈ A, π x * (P ^ t) x y with hν
  have hν0 : ∀ t y, 0 ≤ ν t y := fun t y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ0 x) (matrix_pow_nonneg_book hP0 t x y)
  have hνπ : ∀ t y, ν t y ≤ π y := by
    intro t y
    calc ν t y ≤ ∑ x, π x * (P ^ t) x y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ ↦
            mul_nonneg (hπ0 x) (matrix_pow_nonneg_book hP0 t x y)
      _ = π y := sum_mul_pow_book hst t y
  have hstep : ∀ t y, ν (t + 1) y = ∑ z, ν t z * P z y := by
    intro t y
    simp only [hν, pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hsum0 : ∑ y ∈ Aᶜ, ν 0 y = 0 := by
    simp only [hν]
    refine Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    have hxy : x ≠ y := fun h ↦ (Finset.mem_compl.1 hy) (h ▸ hx)
    simp [hxy]
  have hrow : ∀ z, 0 ≤ ∑ y ∈ Aᶜ, P z y := fun z ↦ Finset.sum_nonneg fun y _ ↦ hP0 z y
  have hrow1 : ∀ z, ∑ y ∈ Aᶜ, P z y ≤ 1 := fun z ↦ by
    rw [← hP1 z]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦ hP0 z y
  have hstep2 : ∀ t, ∑ y ∈ Aᶜ, ν (t + 1) y ≤ ∑ y ∈ Aᶜ, ν t y + flowBook P π A Aᶜ := by
    intro t
    have e1 : ∑ y ∈ Aᶜ, ν (t + 1) y = ∑ z, ν t z * ∑ y ∈ Aᶜ, P z y := by
      simp only [hstep, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e1, ← Finset.sum_add_sum_compl A (fun z ↦ ν t z * ∑ y ∈ Aᶜ, P z y)]
    have h1 : ∑ z ∈ A, ν t z * ∑ y ∈ Aᶜ, P z y ≤ flowBook P π A Aᶜ := by
      unfold flowBook
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (hνπ t z) (hrow z)
    have h2 : ∑ z ∈ Aᶜ, ν t z * ∑ y ∈ Aᶜ, P z y ≤ ∑ z ∈ Aᶜ, ν t z :=
      Finset.sum_le_sum fun z _ ↦ mul_le_of_le_one_right (hν0 t z) (hrow1 z)
    linarith
  have hbound : ∀ t : ℕ, ∑ y ∈ Aᶜ, ν t y ≤ t * flowBook P π A Aᶜ := by
    intro t
    induction t with
    | zero => simp [hsum0]
    | succ t ih =>
      have := hstep2 t
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  have hd : ∀ x, tvBook ((P ^ t) x) π ≤ distanceBook P π t := fun x ↦
    le_ciSup (f := fun x ↦ tvBook ((P ^ t) x) π) (Set.finite_range _).bddAbove x
  have hx : ∀ x ∈ A, ∑ y ∈ Aᶜ, (π y - (P ^ t) x y) ≤ distanceBook P π t := fun x _ ↦
    (sum_sub_le_tvBook (sum_pow_row_book hP1 t x) hπ1 Aᶜ).trans (hd x)
  have hw : ∑ x ∈ A, π x * ∑ y ∈ Aᶜ, (π y - (P ^ t) x y) ≤
      (∑ x ∈ A, π x) * distanceBook P π t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx' ↦ mul_le_mul_of_nonneg_left (hx x hx') (hπ0 x)
  have e3 : ∑ y ∈ Aᶜ, ν t y = ∑ x ∈ A, π x * ∑ y ∈ Aᶜ, (P ^ t) x y := by
    simp only [hν, Finset.mul_sum]
    exact Finset.sum_comm
  have he : ∑ x ∈ A, π x * ∑ y ∈ Aᶜ, (π y - (P ^ t) x y) =
      (∑ x ∈ A, π x) * ∑ y ∈ Aᶜ, π y - ∑ y ∈ Aᶜ, ν t y := by
    rw [e3, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_sub_distrib, mul_sub]
  have hc : ∑ x ∈ A, π x + ∑ x ∈ Aᶜ, π x = 1 := by rw [Finset.sum_add_sum_compl, hπ1]
  have hAc : ∑ x ∈ Aᶜ, π x = 1 - ∑ x ∈ A, π x := by linarith
  rw [hAc] at he
  have hF : ratioBook P π A * ∑ x ∈ A, π x = flowBook P π A Aᶜ := by
    unfold ratioBook
    exact div_mul_cancel₀ _ hA0.ne'
  have hb := hbound t
  rw [← hF] at hb
  have hq : 0 ≤ (∑ x ∈ A, π x) * (1 / 2 - ∑ x ∈ A, π x) := mul_nonneg hA0.le (by linarith)
  by_contra hlt
  rw [not_le] at hlt
  have hm := mul_lt_mul_of_pos_left hlt hA0
  nlinarith [hw, he, hb, hq, hm]

/-- **Proposition (the bottleneck bound).** Let `P` be irreducible, reversible or not. For each
`A` with `0 < π(A) ≤ ½` and each `t ≥ 0` we have `d(t) ≥ ½ - t Φ(A)`. So
`t_mix(¼) ≥ 1 / (4 Φ(A))`, and in particular `t_mix(¼) ≥ 1 / (4 Φ_*)`.

In Lean: partial. The matrix `P` has entries `≥ 0` and rows that sum to `1`, and `π` is a
stationary law of `P`; irreducibility is not needed. Part 1 is `d(t) ≥ ½ - t Φ(A)` with the
ratio `Φ(A)` of `ratioBook`. Part 2 is the bound `t_mix(¼) Φ(A) ≥ ¼` (the form without the
division), when some `d(t)` is at most `¼`. The step to `Φ_*` is not stated. -/
@[book "prop:mixt-bottleneck"]
theorem bottleneck_book (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (hst : ∀ y, ∑ x, π x * P x y = π y) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    {A : Finset S} (hA0 : 0 < ∑ x ∈ A, π x) (hA1 : ∑ x ∈ A, π x ≤ 1 / 2) :
    (∀ t : ℕ, 1 / 2 - t * ratioBook P π A ≤ distanceBook P π t) ∧
      ((∃ t, distanceBook P π t ≤ 1 / 4) →
        1 / 4 ≤ (mixingTimeBook P π (1 / 4) : ℝ) * ratioBook P π A) := by
  have h1 := half_sub_le_distance_book hP0 hP1 hst hπ0 hπ1 hA0 hA1
  refine ⟨h1, fun h ↦ ?_⟩
  have h2 := distance_mixingTimeBook_le h
  have h3 := h1 (mixingTimeBook P π (1 / 4))
  linarith

end Bottleneck

section Riffle

variable {n : ℕ}

/-- The number of places `j < i` with the bit `c`. -/
def riffleCountBook (b : Fin n → Bool) (c : Bool) (i : Fin n) : ℕ :=
  #(univ.filter fun j ↦ j < i ∧ b j = c)

/-- The number `M` of places with the bit `0`, here the bit `false`. -/
def riffleCutBook (b : Fin n → Bool) : ℕ := #(univ.filter fun j ↦ b j = false)

/-- The place in the old deck of the card that goes to the place `i` of the new deck. -/
def riffleIndexBook (b : Fin n → Bool) (i : Fin n) : ℕ :=
  bif b i then riffleCutBook b + riffleCountBook b true i else riffleCountBook b false i

theorem riffleCountBook_lt {b : Fin n → Bool} {c : Bool} {i i' : Fin n} (hi : i < i')
    (hc : b i = c) : riffleCountBook b c i < riffleCountBook b c i' := by
  unfold riffleCountBook
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨i, ?_, ?_⟩)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.trans hi, hj.2⟩
  · simp [hi, hc]
  · simp

theorem riffleCountBook_lt_card {b : Fin n → Bool} {c : Bool} {i : Fin n} (hc : b i = c) :
    riffleCountBook b c i < #(univ.filter fun j ↦ b j = c) := by
  unfold riffleCountBook
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨i, ?_, ?_⟩)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · simp [hc]
  · simp

theorem riffleCut_add_book (b : Fin n → Bool) :
    riffleCutBook b + #(univ.filter fun j ↦ b j = true) = n := by
  simpa [riffleCutBook] using
    Finset.card_filter_add_card_filter_not (s := univ) (fun j ↦ b j = false)

theorem riffleIndexBook_lt (b : Fin n → Bool) (i : Fin n) : riffleIndexBook b i < n := by
  have h := riffleCut_add_book b
  unfold riffleIndexBook
  cases hb : b i
  · have := riffleCountBook_lt_card hb
    simp only [Bool.cond_false]
    unfold riffleCutBook at h
    omega
  · have := riffleCountBook_lt_card hb
    simp only [Bool.cond_true]
    omega

theorem riffleIndexBook_ne (b : Fin n → Bool) {i i' : Fin n} (hi : i < i') :
    riffleIndexBook b i ≠ riffleIndexBook b i' := by
  unfold riffleIndexBook
  cases hb : b i <;> cases hb' : b i'
  · have := riffleCountBook_lt hi hb
    simp only [Bool.cond_false]
    omega
  · have := riffleCountBook_lt_card hb
    simp only [Bool.cond_false, Bool.cond_true]
    unfold riffleCutBook
    omega
  · have := riffleCountBook_lt_card hb'
    simp only [Bool.cond_false, Bool.cond_true]
    unfold riffleCutBook
    omega
  · have := riffleCountBook_lt hi hb
    simp only [Bool.cond_true]
    omega

theorem riffleIndexBook_injective (b : Fin n → Bool) :
    Function.Injective (riffleIndexBook b) := by
  intro i i' h
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (riffleIndexBook_ne b hlt)
  · exact heq
  · exact absurd h.symm (riffleIndexBook_ne b hgt)

/-- **Definition (riffle shuffle).** A riffle shuffle of `n` cards gives each place of the new
deck a fair bit, independently. If `M` of the bits are `0`, the top `M` cards of the old deck
are the first packet. They go to the places with the bit `0`, and the other `n - M` cards go to
the places with the bit `1`. Inside each packet the order does not change.

In Lean: partial. For each word `b` of `n` bits (the bit `0` is `false`), `riffleBook b` is the
permutation that sends the place `i` of the new deck to the place in the old deck of the card
that goes there (`riffleBook_apply`): the place `#{j < i : b j = 0}` if `b i = 0`, and the
place `M + #{j < i : b j = 1}` if `b i = 1`. The law of the fair bits, and so the law of the
random permutation, is not stated. -/
@[book "def:mixt-riffle"]
noncomputable def riffleBook (b : Fin n → Bool) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ ⟨riffleIndexBook b i, riffleIndexBook_lt b i⟩)
    (Finite.injective_iff_bijective.1 fun _ _ h ↦
      riffleIndexBook_injective b (congrArg Fin.val h))

theorem riffleBook_apply (b : Fin n → Bool) (i : Fin n) :
    (riffleBook b i : ℕ) = riffleIndexBook b i :=
  rfl

end Riffle

section RiffleDistance

/-- `eulerianBook m r` is the number of orders of `m` cards with exactly `r` rising
sequences. -/
def eulerianBook : ℕ → ℕ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | _ + 1, 0 => 0
  | m + 1, r + 1 => (m + 1 - r) * eulerianBook m r + (r + 1) * eulerianBook m (r + 1)

/-- **Algorithm (the exact distance after `k` riffle shuffles).** The sum has only `n` terms.
Its terms are products of huge and tiny numbers, so the program uses exact fractions, and it
rounds only the final result.

In Lean: partial. `riffleTVBook n k` is the value that the program returns, in exact fractions:
`½ ∑_{r=1}^{n} A(n, r) |C(2^k + n - r, n) / 2^{nk} - 1 / n!|`, with the numbers `A(n, r)` of
`eulerianBook`. The fact that this value is the distance after `k` riffle shuffles is the
theorem of Bayer and Diaconis, and it is not stated. Two values are checked:
`eulerianBook_four_two` and `riffleTVBook_two_one`. -/
@[book "alg:mixt-riffle"]
def riffleTVBook (n k : ℕ) : ℚ :=
  (1 / 2) * ((List.range n).map fun i ↦ (eulerianBook n (i + 1) : ℚ) *
    |(((2 ^ k + n - (i + 1)).choose n : ℕ) : ℚ) / 2 ^ (n * k) - 1 / n.factorial|).sum

theorem eulerianBook_four_two : eulerianBook 4 2 = 11 := by decide

theorem riffleTVBook_two_one : riffleTVBook 2 1 = 1 / 4 := by decide +kernel

end RiffleDistance

section Inverse

variable {G : Type*} [Fintype G] [Group G]

/-- **Lemma (a shuffle and its inverse).** Let `g_1, g_2, …` be independent random permutations
with the same law. Then for each `t` the products `g_1 g_2 ⋯ g_t` and
`g_1⁻¹ g_2⁻¹ ⋯ g_t⁻¹` have the same total variation distance to the uniform law on the
permutations, and the same separation distance.

In Lean: partial. For a finite group `G` (for example `Equiv.Perm (Fin n)`), a law `μ` on `G`
and the constant `u` of the uniform law, the law `g ↦ μ(g⁻¹)` of the inverse has the same total
variation distance `tvBook` to the uniform law as `μ`, and the same separation distance
`max_g (1 - μ(g) / u)`. The step that the law of `g_1⁻¹ ⋯ g_t⁻¹` is the law of the inverse of a
product with the law of `g_1 ⋯ g_t` is not stated. -/
@[book "lem:mixt-inverse"]
theorem tvBook_inv_book (μ : G → ℝ) (u : ℝ) :
    tvBook (fun g ↦ μ g⁻¹) (fun _ ↦ u) = tvBook μ (fun _ ↦ u) ∧
      (⨆ g, (1 - μ g⁻¹ / u)) = ⨆ g, (1 - μ g / u) := by
  constructor
  · unfold tvBook
    congr 1
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ rfl
  · exact (Equiv.inv G).iSup_comp (g := fun g ↦ 1 - μ g / u)

end Inverse

end Math3.P4
