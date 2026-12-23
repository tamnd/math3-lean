/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Cadlag
import Math3.Core

/-!
# P4 Chapter 12: Martingales in continuous time

This module states the results of Chapter 12 of the handbook volume P4 that Lean and Mathlib
can state and prove now:

* The crossing probability and the exit loop of the program `Exit`.
* Right-continuous filtrations and the usual conditions.
* Stopping times in continuous time and their past.
* The dyadic approximation of a stopping time from above.
* Martingales, submartingales and supermartingales in continuous time.
* Càdlàg paths.
* The first passage on a grid of the program `Passage`.
* The last zero on a grid of the program `LastZero`.

Not stated here: the hitting times of open and closed sets, the inequalities of Doob, the
convergence of martingales, the càdlàg modification, the optional stopping theorem, the stopping
time without a bound, the exit of Brownian motion with drift, the strong Markov property, the
zero set without isolated points, the reflection principle, the law of the maximum and the end
value, the laws of the passage times, the arcsine law for the last zero, the formula of Dynkin,
and the recurrence and transience of Brownian motion.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P4

open MeasureTheory Filter Topology
open scoped NNReal

section Grid

/-- The first index `k` with `1 ≤ k ≤ n` for which `p k` holds, and `0` if there is none. -/
def firstBook (p : ℕ → Prop) [DecidablePred p] : ℕ → ℕ
  | 0 => 0
  | n + 1 => if firstBook p n = 0 then (if p (n + 1) then n + 1 else 0) else firstBook p n

variable (p : ℕ → Prop) [DecidablePred p]

theorem firstBook_eq_zero_iff (n : ℕ) :
    firstBook p n = 0 ↔ ∀ j, 1 ≤ j → j ≤ n → ¬p j := by
  induction n with
  | zero => exact ⟨fun _ j h1 h2 ↦ by omega, fun _ ↦ rfl⟩
  | succ n ih =>
    simp only [firstBook]
    split_ifs with h0 hp
    · exact ⟨False.elim,
        fun hall ↦ absurd hp (hall (n + 1) (by omega) le_rfl)⟩
    · refine ⟨fun _ j h1 h2 ↦ ?_, fun _ ↦ rfl⟩
      rcases Nat.lt_or_eq_of_le h2 with h | rfl
      · exact ih.1 h0 j h1 (by omega)
      · exact hp
    · exact ⟨fun h ↦ absurd h h0, fun hall ↦ absurd (ih.2 fun j h1 h2 ↦ hall j h1 (by omega)) h0⟩

theorem firstBook_spec {n : ℕ} (h : firstBook p n ≠ 0) :
    1 ≤ firstBook p n ∧ firstBook p n ≤ n ∧ p (firstBook p n) ∧
      ∀ j, 1 ≤ j → j < firstBook p n → ¬p j := by
  induction n with
  | zero => exact absurd rfl h
  | succ n ih =>
    simp only [firstBook] at h ⊢
    split_ifs at h ⊢ with h0 hp
    · exact ⟨by omega, le_rfl, hp, fun j h1 h2 ↦ (firstBook_eq_zero_iff p n).1 h0 j h1 (by omega)⟩
    · exact absurd rfl h
    · obtain ⟨h1, h2, h3, h4⟩ := ih h0
      exact ⟨h1, by omega, h3, h4⟩

end Grid

section Exit

/-- The probability `e^{-2(a - x)(a - y)/h}` that a Brownian bridge from `x` to `y` over a
step of the length `h` reaches the level `a`. -/
noncomputable def crossProbBook (x y a h : ℝ) : ℝ :=
  Real.exp (-(2 * (a - x) * (a - y) / h))

theorem crossProbBook_pos (x y a h : ℝ) : 0 < crossProbBook x y a h :=
  Real.exp_pos _

theorem crossProbBook_le_one {x y a h : ℝ} (hx : x ≤ a) (hy : y ≤ a) (hh : 0 < h) :
    crossProbBook x y a h ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (sub_nonneg.2 hx)) (sub_nonneg.2 hy)) hh.le))

theorem crossProbBook_self (y a h : ℝ) : crossProbBook a y a h = 1 := by
  simp [crossProbBook]

/-- The test at the end of step `k` of the program `Exit`: the path leaves at the top `a`. Here
`w k` is the value at the end of step `k` and `cu k` is the result of `Crosses` for the top. -/
def exitTopBook (a b : ℝ) (w : ℕ → ℝ) (cu : ℕ → Bool) (k : ℕ) : Prop :=
  a ≤ w k ∨ (-b < w k ∧ cu k = true)

/-- The test at the end of step `k` of the program `Exit`: the path leaves at the bottom `-b`.
Here `cd k` is the result of `Crosses` for the bottom. -/
def exitBottomBook (b : ℝ) (w : ℕ → ℝ) (cd : ℕ → Bool) (k : ℕ) : Prop :=
  w k ≤ -b ∨ cd k = true

/-- The step at which the program `Exit` stops, if it stops within `n` steps, and `0` if not. -/
noncomputable def exitBook (a b : ℝ) (w : ℕ → ℝ) (cu cd : ℕ → Bool) (n : ℕ) : ℕ :=
  open Classical in
  firstBook (fun k ↦ exitTopBook a b w cu k ∨ exitBottomBook b w cd k) n

/-- **Algorithm (exit from an interval).** Given the values `x, y < a` at the ends of a step of
the length `h`, the path reaches `a` on the way with the probability `e^{-2(a - x)(a - y)/h}`.
The program `Exit` follows the path in steps of the length `h` until it leaves `(-b, a)`, and
uses this probability in the test `Crosses`.

In Lean: `crossProbBook x y a h` is the probability `e^{-2(a - x)(a - y)/h}`. It is in `(0, 1]`
for `x, y ≤ a` and `h > 0`, and it is `1` for `x = a`. The values at the ends of the steps are
`w`, and the results of `Crosses` are `cu` and `cd`. If the loop stops within `n` steps, then
`exitBook` is the first step `k` at which the test of the top or of the bottom holds, and the
side is the top exactly if the test of the top holds at `k`. If the loop does not stop within
`n` steps, then `exitBook` is `0`. This is partial: the bridge formula for the crossing
probability is not proved, and the loop is cut after `n` steps. -/
@[book "alg:ctm-exit"]
theorem ctm_exit_book (a b h : ℝ) (hh : 0 < h) (w : ℕ → ℝ) (cu cd : ℕ → Bool) (n : ℕ) :
    (∀ x y, x ≤ a → y ≤ a → 0 < crossProbBook x y a h ∧ crossProbBook x y a h ≤ 1) ∧
    (∀ y, crossProbBook a y a h = 1) ∧
    (exitBook a b w cu cd n = 0 ↔
      ∀ j, 1 ≤ j → j ≤ n → ¬(exitTopBook a b w cu j ∨ exitBottomBook b w cd j)) ∧
    (exitBook a b w cu cd n ≠ 0 →
      exitBook a b w cu cd n ≤ n ∧
      (exitTopBook a b w cu (exitBook a b w cu cd n) ∨
        exitBottomBook b w cd (exitBook a b w cu cd n)) ∧
      ∀ j, 1 ≤ j → j < exitBook a b w cu cd n →
        ¬(exitTopBook a b w cu j ∨ exitBottomBook b w cd j)) := by
  classical
  refine ⟨fun x y hx hy ↦ ⟨crossProbBook_pos x y a h, crossProbBook_le_one hx hy hh⟩,
    fun y ↦ crossProbBook_self y a h, ?_, fun hne ↦ ?_⟩
  · unfold exitBook
    convert firstBook_eq_zero_iff (fun k ↦ exitTopBook a b w cu k ∨ exitBottomBook b w cd k) n
  · unfold exitBook at hne ⊢
    obtain ⟨-, h2, h3, h4⟩ :=
      firstBook_spec (fun k ↦ exitTopBook a b w cu k ∨ exitBottomBook b w cd k) (n := n)
        (by convert hne)
    refine ⟨by convert h2, by convert h3, fun j hj1 hj2 ↦ by convert h4 j hj1 (by convert hj2)⟩

end Exit

section Filtrations

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- **Definition (right-continuous filtration).** Put `F_{t+} = ⋂_{s > t} F_s`. The filtration
is a right-continuous filtration if `F_{t+} = F_t` for all `t ≥ 0`.

In Lean: the time is in `ℝ≥0` and the intersection is the infimum of the sigma-algebras
`F_s` for `s > t`. The lemma `isRightContinuousBook_iff` shows that this is the class
`Filtration.IsRightContinuous` of Mathlib. -/
@[book "def:ctm-right-continuous"]
def IsRightContinuousBook (F : Filtration ℝ≥0 m) : Prop :=
  ∀ t : ℝ≥0, ⨅ s > t, F s = F t

theorem isRightContinuousBook_iff (F : Filtration ℝ≥0 m) :
    IsRightContinuousBook F ↔ F.IsRightContinuous := by
  constructor
  · intro h
    exact ⟨(Filtration.ext (funext fun t ↦
      (Filtration.rightCont_eq_of_neBot_nhdsGT F t).trans (h t))).le⟩
  · intro h t
    have e : F.rightCont t = F t := by rw [Filtration.IsRightContinuous.eq (𝓕 := F)]
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT] at e
    exact e

/-- **Definition (usual conditions).** Let `F` be complete. The filtration satisfies the usual
conditions if it is right-continuous and `F_0` contains every subset of every event of
probability `0`.

In Lean: the measure `μ` is complete, the filtration is right-continuous in the sense of
`IsRightContinuousBook`, and every subset of a measurable set of measure `0` is measurable for
`F_0`. -/
@[book "def:ctm-usual-conditions"]
def UsualConditionsBook (μ : Measure Ω) (F : Filtration ℝ≥0 m) : Prop :=
  μ.IsComplete ∧ IsRightContinuousBook F ∧
    ∀ A N : Set Ω, MeasurableSet N → μ N = 0 → A ⊆ N → MeasurableSet[F 0] A

theorem UsualConditionsBook.isRightContinuous {μ : Measure Ω} {F : Filtration ℝ≥0 m}
    (h : UsualConditionsBook μ F) : F.IsRightContinuous :=
  (isRightContinuousBook_iff F).1 h.2.1

/-- The past `F_τ` of a time `τ`: the sets `A` of the sigma-algebra `m` with
`A ∩ {τ ≤ t} ∈ F_t` for all `t`. -/
def pastBook (F : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) : Set (Set Ω) :=
  {A | MeasurableSet A ∧ ∀ t : ℝ≥0, MeasurableSet[F t] (A ∩ {ω | τ ω ≤ t})}

/-- The past `F_{τ+}` of a time `τ` in the filtration `F_{t+}`. -/
noncomputable def pastRightBook (F : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) : Set (Set Ω) :=
  pastBook F.rightCont τ

/-- **Definition (stopping time in continuous time).** A map `τ : Ω → [0, ∞]` is a stopping time
for `(F_t)` if `{τ ≤ t} ∈ F_t` for all `t ≥ 0`. Its past `F_τ` is the sigma-algebra of the
`A ∈ F` with `A ∩ {τ ≤ t} ∈ F_t` for all `t ≥ 0`. For a stopping time `τ` of `(F_{t+})`, its
past in this larger filtration is written `F_{τ+}`.

In Lean: `τ` takes values in `WithTop ℝ≥0`, and the stopping time is `IsStoppingTime` of
Mathlib. The past is `pastBook`, and `pastRightBook` is the past in `F.rightCont`. The sets of
the past of Mathlib, `IsStoppingTime.measurableSpace`, are in `pastBook`. -/
@[book "def:ctm-stopping-time"]
def IsStoppingTimeBook (F : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[F t] {ω | τ ω ≤ t}

theorem isStoppingTimeBook_iff (F : Filtration ℝ≥0 m) (τ : Ω → WithTop ℝ≥0) :
    IsStoppingTimeBook F τ ↔ IsStoppingTime F τ :=
  Iff.rfl

theorem mem_pastBook_of_measurableSet {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    A ∈ pastBook F τ :=
  ⟨iSup_le (fun t ↦ F.le t) _ hA.1, hA.2⟩

end Filtrations

section Dyadic

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The dyadic point above `x`: `τ_n = 2^{-n} (⌊2^n x⌋ + 1)`. -/
noncomputable def dyadicUpBook (n : ℕ) (x : ℝ≥0) : ℝ≥0 :=
  (⌊x * 2 ^ n⌋₊ + 1) / 2 ^ n

/-- The dyadic time `τ_n` of a time `τ`, with `τ_n = ∞` on `{τ = ∞}`. -/
noncomputable def dyadicBook (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  (τ ω).map (dyadicUpBook n)

theorem lt_dyadicUpBook (n : ℕ) (x : ℝ≥0) : x < dyadicUpBook n x := by
  rw [dyadicUpBook, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

theorem dyadicUpBook_le (n : ℕ) (x : ℝ≥0) : dyadicUpBook n x ≤ x + (2 ^ n)⁻¹ := by
  rw [dyadicUpBook, add_div, one_div]
  have hx : (0 : ℝ≥0) ≤ x * 2 ^ n := zero_le
  have h1 : (⌊x * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n ≤ x := (div_le_iff₀ (by positivity)).2 (Nat.floor_le hx)
  gcongr

theorem dyadicUpBook_succ_le (n : ℕ) (x : ℝ≥0) : dyadicUpBook (n + 1) x ≤ dyadicUpBook n x := by
  have hA : ⌊x * 2 ^ (n + 1)⌋₊ + 1 ≤ 2 * ⌊x * 2 ^ n⌋₊ + 2 := by
    have h : ⌊x * 2 ^ (n + 1)⌋₊ < 2 * ⌊x * 2 ^ n⌋₊ + 2 := by
      rw [Nat.floor_lt (show (0 : ℝ≥0) ≤ x * 2 ^ (n + 1) from zero_le)]
      calc x * 2 ^ (n + 1) = 2 * (x * 2 ^ n) := by ring
        _ < 2 * (⌊x * 2 ^ n⌋₊ + 1) := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) two_pos
        _ = ((2 * ⌊x * 2 ^ n⌋₊ + 2 : ℕ) : ℝ≥0) := by push_cast; ring
    omega
  have hA' : (⌊x * 2 ^ (n + 1)⌋₊ : ℝ≥0) + 1 ≤ 2 * ⌊x * 2 ^ n⌋₊ + 2 := by exact_mod_cast hA
  rw [dyadicUpBook, dyadicUpBook, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((⌊x * 2 ^ (n + 1)⌋₊ : ℝ≥0) + 1) * 2 ^ n ≤ (2 * ⌊x * 2 ^ n⌋₊ + 2) * 2 ^ n := by
        gcongr
    _ = (⌊x * 2 ^ n⌋₊ + 1) * 2 ^ (n + 1) := by ring

theorem dyadicUpBook_le_iff (n : ℕ) (x t : ℝ≥0) :
    dyadicUpBook n x ≤ t ↔ x < ⌊t * 2 ^ n⌋₊ / 2 ^ n := by
  have h : (0 : ℝ≥0) < 2 ^ n := by positivity
  have hx : (0 : ℝ≥0) ≤ x * 2 ^ n := zero_le
  have ht : (0 : ℝ≥0) ≤ t * 2 ^ n := zero_le
  rw [dyadicUpBook, div_le_iff₀ h, lt_div_iff₀ h, ← Nat.floor_lt hx, Nat.lt_iff_add_one_le,
    Nat.le_floor_iff ht, Nat.cast_add_one]

theorem rightCont_le_book (F : Filtration ℝ≥0 m) {s q : ℝ≥0} (h : s < q) :
    F.rightCont s ≤ F q := by
  rw [Filtration.rightCont_eq_of_neBot_nhdsGT]
  exact iInf₂_le q h

theorem measurableSet_lt_book {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F.rightCont τ) (q : ℝ≥0) :
    MeasurableSet[F q] {ω | τ ω < q} := by
  have hset : {ω | τ ω < (q : WithTop ℝ≥0)} = ⋃ r : ℚ, ⋃ (_ : Real.toNNReal r < q),
      {ω | τ ω ≤ (Real.toNNReal r : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hω
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hω.ne_top
      rw [← hx, WithTop.coe_lt_coe] at hω
      obtain ⟨r, -, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn x q).1 hω
      exact ⟨r, h2, by rw [← hx]; exact WithTop.coe_le_coe.2 h1.le⟩
    · rintro ⟨r, hr, h⟩
      exact h.trans_lt (WithTop.coe_lt_coe.2 hr)
  rw [hset]
  exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun hr ↦
    rightCont_le_book F hr _ (hτ _)

theorem tendsto_dyadicUpBook (x : ℝ≥0) :
    Tendsto (fun n ↦ dyadicUpBook n x) atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0) ^ n)⁻¹) atTop (𝓝 0) := by
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (inv_lt_one_of_one_lt₀ one_lt_two)
  have hup : Tendsto (fun n : ℕ ↦ x + ((2 : ℝ≥0) ^ n)⁻¹) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n ↦ (lt_dyadicUpBook n x).le) (fun n ↦ dyadicUpBook_le n x)

/-- **Lemma (approximation from above).** Let `τ` be a stopping time for `(F_{t+})`. Let
`τ_n = 2^{-n} (⌊2^n τ⌋ + 1)` on `{τ < ∞}` and `τ_n = ∞` elsewhere. Then `τ_n` is a stopping
time for `(F_t)`, and `τ < τ_n ≤ τ + 2^{-n}` if `τ < ∞`. The times `τ_n` decrease to `τ`, and
`⋂_n F_{τ_n} = F_{τ+}`.

In Lean: `τ` is a stopping time for `F.rightCont`, and `τ_n` is `dyadicBook n τ`. It is a
stopping time for `F`, it is `∞` on `{τ = ∞}`, and on `{τ = x}` it is `dyadicUpBook n x` with
`x < τ_n ≤ x + 2^{-n}`. The values `dyadicUpBook n x` decrease in `n` and tend to `x`. This is
partial: the equality `⋂_n F_{τ_n} = F_{τ+}` is not stated. -/
@[book "lem:ctm-dyadic"]
theorem ctm_dyadic_book {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime F.rightCont τ) :
    (∀ n, IsStoppingTime F (dyadicBook n τ)) ∧
    (∀ n ω, τ ω = ⊤ → dyadicBook n τ ω = ⊤) ∧
    (∀ n ω (x : ℝ≥0), τ ω = x → dyadicBook n τ ω = dyadicUpBook n x ∧
      x < dyadicUpBook n x ∧ dyadicUpBook n x ≤ x + (2 ^ n)⁻¹) ∧
    (∀ x, Antitone fun n ↦ dyadicUpBook n x) ∧
    (∀ x, Tendsto (fun n ↦ dyadicUpBook n x) atTop (𝓝 x)) := by
  refine ⟨fun n t ↦ ?_, fun n ω h ↦ by simp [dyadicBook, h],
    fun n ω x h ↦ ⟨(congrArg (WithTop.map (dyadicUpBook n)) h).trans rfl,
      lt_dyadicUpBook n x, dyadicUpBook_le n x⟩,
    fun x ↦ antitone_nat_of_succ_le fun n ↦ dyadicUpBook_succ_le n x, tendsto_dyadicUpBook⟩
  have hq : (⌊t * 2 ^ n⌋₊ / 2 ^ n : ℝ≥0) ≤ t :=
    (div_le_iff₀ (by positivity)).2 (Nat.floor_le zero_le)
  have hset : {ω | dyadicBook n τ ω ≤ t} =
      {ω | τ ω < ((⌊t * 2 ^ n⌋₊ / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dyadicBook]
    rcases eq_or_ne (τ ω) ⊤ with h | h
    · simp only [h, WithTop.map_top]
      exact iff_of_false (fun h' ↦ WithTop.coe_ne_top (top_le_iff.1 h')) not_top_lt
    · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 h
      rw [← hx, WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      exact dyadicUpBook_le_iff n x t
  rw [hset]
  exact F.mono hq _ (measurableSet_lt_book hτ _)

end Dyadic

section Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- **Definition (martingale in continuous time).** An adapted process `(M_t)_{t ≥ 0}` of
integrable variables is a martingale in continuous time if `E[M_t | F_s] = M_s` almost surely
for all `s < t`. With `≥` in the place of `=` it is a submartingale, and with `≤` a
supermartingale.

In Lean: the time is in `ℝ≥0`, adapted means strongly adapted, and the submartingale and the
supermartingale are `IsSubmartingaleCtBook` and `IsSupermartingaleCtBook`. For a finite measure
the lemmas `isMartingaleCtBook_iff`, `isSubmartingaleCtBook_iff` and
`isSupermartingaleCtBook_iff` show that these are `Martingale`, `Submartingale` and
`Supermartingale` of Mathlib. -/
@[book "def:ctm-martingale"]
def IsMartingaleCtBook (F : Filtration ℝ≥0 m) (μ : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted F M ∧ (∀ t, Integrable (M t) μ) ∧ ∀ s t, s < t → μ[M t | F s] =ᵐ[μ] M s

/-- A submartingale in continuous time: `M_s ≤ E[M_t | F_s]` for `s < t`. -/
def IsSubmartingaleCtBook (F : Filtration ℝ≥0 m) (μ : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted F M ∧ (∀ t, Integrable (M t) μ) ∧ ∀ s t, s < t → M s ≤ᵐ[μ] μ[M t | F s]

/-- A supermartingale in continuous time: `E[M_t | F_s] ≤ M_s` for `s < t`. -/
def IsSupermartingaleCtBook (F : Filtration ℝ≥0 m) (μ : Measure Ω) (M : ℝ≥0 → Ω → ℝ) :
    Prop :=
  StronglyAdapted F M ∧ (∀ t, Integrable (M t) μ) ∧ ∀ s t, s < t → μ[M t | F s] ≤ᵐ[μ] M s

variable {F : Filtration ℝ≥0 m} {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℝ≥0 → Ω → ℝ}

theorem condExp_self_book (ha : StronglyAdapted F M) (hi : ∀ t, Integrable (M t) μ)
    (s : ℝ≥0) : μ[M s | F s] = M s :=
  condExp_of_stronglyMeasurable (F.le s) (ha s) (hi s)

theorem isMartingaleCtBook_iff : IsMartingaleCtBook F μ M ↔ Martingale M F μ := by
  constructor
  · rintro ⟨ha, hi, hc⟩
    refine ⟨ha, fun s t hst ↦ ?_⟩
    rcases hst.lt_or_eq with h | rfl
    · exact hc s t h
    · exact Eventually.of_forall fun ω ↦ congrFun (condExp_self_book ha hi s) ω
  · intro h
    exact ⟨h.1, h.integrable, fun s t hst ↦ h.2 s t hst.le⟩

theorem isSubmartingaleCtBook_iff : IsSubmartingaleCtBook F μ M ↔ Submartingale M F μ := by
  constructor
  · rintro ⟨ha, hi, hc⟩
    refine ⟨ha, fun s t hst ↦ ?_, hi⟩
    rcases hst.lt_or_eq with h | rfl
    · exact hc s t h
    · exact Eventually.of_forall fun ω ↦ (congrFun (condExp_self_book ha hi s) ω).ge
  · intro h
    exact ⟨h.1, h.integrable, fun s t hst ↦ h.2.1 s t hst.le⟩

theorem isSupermartingaleCtBook_iff :
    IsSupermartingaleCtBook F μ M ↔ Supermartingale M F μ := by
  constructor
  · rintro ⟨ha, hi, hc⟩
    refine ⟨ha, fun s t hst ↦ ?_, hi⟩
    rcases hst.lt_or_eq with h | rfl
    · exact hc s t h
    · exact Eventually.of_forall fun ω ↦ (congrFun (condExp_self_book ha hi s) ω).le
  · intro h
    exact ⟨h.1, h.integrable, fun s t hst ↦ h.2.1 s t hst.le⟩

end Martingale

section Cadlag

/-- **Definition (càdlàg path).** A function on `[0, ∞)` is a càdlàg path if it is
right-continuous at each `t ≥ 0` and has a finite limit from the left at each `t > 0`.

In Lean: the function is on `ℝ≥0` with values in `ℝ`, and right-continuous is
`IsRightContinuous` of Mathlib. The lemma `isCadlagBook_iff` shows that this is `IsCadlag` of
Mathlib, and `Continuous.isCadlagBook` shows that a continuous path is càdlàg. -/
@[book "def:ctm-cadlag"]
def IsCadlagBook (f : ℝ≥0 → ℝ) : Prop :=
  IsRightContinuous f ∧ ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)

theorem isCadlagBook_iff (f : ℝ≥0 → ℝ) : IsCadlagBook f ↔ IsCadlag f := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht
    · refine ⟨0, ?_⟩
      have he : Set.Iio (0 : ℝ≥0) = ∅ := by
        ext x
        simp
      rw [he, nhdsWithin_empty]
      exact tendsto_bot
    · exact h2 t (pos_iff_ne_zero.2 ht)
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun t _ ↦ h2 t⟩

theorem Continuous.isCadlagBook {f : ℝ≥0 → ℝ} (hf : Continuous f) : IsCadlagBook f :=
  (isCadlagBook_iff f).2 hf.isCadlag

end Cadlag

section Passage

/-- The program `Passage`: the first step `k ≤ n` at whose end the path `w` is at least `a`, or
for which `bridge` holds and the test `Crosses` gives `c k`, and `0` if there is none. -/
noncomputable def passageBook (a : ℝ) (w : ℕ → ℝ) (c : ℕ → Bool) (bridge : Bool) (n : ℕ) : ℕ :=
  open Classical in
  firstBook (fun k ↦ a ≤ w k ∨ (bridge = true ∧ c k = true)) n

/-- **Algorithm (first passage on a grid).** The program `Passage` returns the first `k ≤ n` for
which a Brownian path reaches the level `a > 0` in the step from `(k-1)h` to `kh`, and `0` if
there is none. With `bridge = false` it looks only at the times of the grid.

In Lean: `w k` is the value at `kh` and `c k` is the result of `Crosses` in step `k`. The value
`passageBook a w c bridge n` is `0` exactly if no step `1 ≤ k ≤ n` hits. If it is not `0`, then
it is a step `k ≤ n` that hits, and no earlier step hits. -/
@[book "alg:ctm-passage"]
theorem ctm_passage_book (a : ℝ) (w : ℕ → ℝ) (c : ℕ → Bool) (bridge : Bool) (n : ℕ) :
    (passageBook a w c bridge n = 0 ↔
      ∀ j, 1 ≤ j → j ≤ n → ¬(a ≤ w j ∨ (bridge = true ∧ c j = true))) ∧
    (passageBook a w c bridge n ≠ 0 →
      passageBook a w c bridge n ≤ n ∧
      (a ≤ w (passageBook a w c bridge n) ∨
        (bridge = true ∧ c (passageBook a w c bridge n) = true)) ∧
      ∀ j, 1 ≤ j → j < passageBook a w c bridge n →
        ¬(a ≤ w j ∨ (bridge = true ∧ c j = true))) := by
  classical
  refine ⟨?_, fun hne ↦ ?_⟩
  · unfold passageBook
    convert firstBook_eq_zero_iff (fun k ↦ a ≤ w k ∨ (bridge = true ∧ c k = true)) n
  · unfold passageBook at hne ⊢
    obtain ⟨-, h2, h3, h4⟩ :=
      firstBook_spec (fun k ↦ a ≤ w k ∨ (bridge = true ∧ c k = true)) (n := n)
        (by convert hne)
    refine ⟨by convert h2, by convert h3, fun j hj1 hj2 ↦ by convert h4 j hj1 (by convert hj2)⟩

end Passage

section LastZero

/-- The test of step `k` of the program `LastZero`: the ends of the step have opposite signs or
a zero, or the test `Crosses` gives `c k`. -/
def zeroStepBook (w : ℕ → ℝ) (c : ℕ → Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ (w (k - 1) * w k ≤ 0 ∨ c k = true)

/-- The program `LastZero`: the last step `k ≤ n` that passes the test, and `0` if there is
none. -/
noncomputable def lastZeroBook (w : ℕ → ℝ) (c : ℕ → Bool) (n : ℕ) : ℕ :=
  open Classical in
  Nat.findGreatest (zeroStepBook w c) n

/-- **Algorithm (the last zero).** Between two values of the same sign the path has a zero with
the probability of the bridge. So the step with the last zero has its exact law. The program
`LastZero` cuts `[0, 1]` into `n` steps and returns the number `k` of the last step in which a
Brownian path has a zero.

In Lean: `w k` is the value at `k/n` and `c k` is the result of `Crosses` with the values
`-|w (k-1)|` and `-|w k|` and the level `0`. Its probability is `e^{-2|x||y|/h}`. The value
`lastZeroBook w c n` is `0` exactly if no step `1 ≤ k ≤ n` passes the test. If it is not `0`,
then it is a step `k ≤ n` that passes the test, and no later step `≤ n` passes it. This is
partial: the claim that the result has the exact law of the step with the last zero is not
proved. -/
@[book "alg:ctm-last-zero"]
theorem ctm_last_zero_book (w : ℕ → ℝ) (c : ℕ → Bool) (n : ℕ) :
    (∀ x y h : ℝ, crossProbBook (-|x|) (-|y|) 0 h = Real.exp (-(2 * |x| * |y| / h))) ∧
    (lastZeroBook w c n = 0 ↔ ∀ j, 1 ≤ j → j ≤ n → ¬zeroStepBook w c j) ∧
    (lastZeroBook w c n ≠ 0 →
      lastZeroBook w c n ≤ n ∧ zeroStepBook w c (lastZeroBook w c n) ∧
      ∀ j, lastZeroBook w c n < j → j ≤ n → ¬zeroStepBook w c j) := by
  classical
  refine ⟨fun x y h ↦ by simp only [crossProbBook, zero_sub, neg_neg], ?_, fun hne ↦ ?_⟩
  · unfold lastZeroBook
    constructor
    · intro h j hj1 hj2
      exact ((Nat.findGreatest_eq_zero_iff (P := zeroStepBook w c)).1 (by convert h)) (by omega) hj2
    · intro h
      convert (Nat.findGreatest_eq_zero_iff (P := zeroStepBook w c)).2 fun j hj1 hj2 ↦ h j hj1 hj2
  · unfold lastZeroBook at hne ⊢
    refine ⟨by convert Nat.findGreatest_le (P := zeroStepBook w c) n,
      by convert Nat.findGreatest_of_ne_zero (P := zeroStepBook w c) rfl (by convert hne),
      fun j hj1 hj2 ↦ ?_⟩
    exact Nat.findGreatest_is_greatest (P := zeroStepBook w c) (by convert hj1) hj2

end LastZero

end Math3.P4
