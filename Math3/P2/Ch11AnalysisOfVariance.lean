/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Math3.P2.Ch02SamplingLaws

/-!
# P2 Chapter 11: the analysis of variance

This module states and proves results of Chapter 11 of the volume P2.

* The one-way model, the group means and the grand mean.
* The sums of squares and the decomposition `SST = SSB + SSW`.
* Mean squares and the `F` statistic, and `F = T²` for two groups.
* Contrasts and their estimates.
* The two-way model, interactions, and the randomized block design.

Not stated here: the law of the `F` statistic, the expected mean squares, the interval for a
contrast, the split of `SSB` by orthogonal contrasts, the intervals of Tukey and Scheffé, the
two-way decomposition, the paired `t` test as a block analysis, and the `F` test of nested
models.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P2

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-! ### The one-way layout -/

section OneWay

variable {k : ℕ} {m : Fin k → ℕ}

/-- The **one-way analysis of variance** model is `Y_ij = μ + α_i + ε_ij` for `i = 1, ..., k`
and `j = 1, ..., n_i`, where the errors `ε_ij` are independent `N(0, σ²)`, and the parameters
satisfy the side condition `∑ n_i α_i = 0`. The number `α_i` is the **treatment effect** of
group `i`, and `μ_i = μ + α_i` is the mean of group `i`.

In Lean: `m i` is the size `n_i` of group `i`, and the groups and the units are indexed from
`0`. -/
@[book "def:anova-one-way-model"]
structure AnovaOneWay {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : Fin k → ℕ)
    (Y : Ω → (i : Fin k) → Fin (m i) → ℝ) (μ : ℝ) (α : Fin k → ℝ) (σ2 : ℝ≥0) : Prop where
  pos : 0 < σ2
  indep : iIndepFun (fun (t : (i : Fin k) × Fin (m i)) ω => Y ω t.1 t.2 - μ - α t.1) P
  law : ∀ i j, P.map (fun ω => Y ω i j - μ - α i) = gaussianReal 0 σ2
  side : ∑ i, (m i : ℝ) * α i = 0

/-- The mean `μ_i = μ + α_i` of group `i`. -/
@[book "def:anova-one-way-model"]
def anovaMean (μ : ℝ) (α : Fin k → ℝ) (i : Fin k) : ℝ :=
  μ + α i

/-- The number of units `N = n_1 + ... + n_k`. -/
def anovaN (m : Fin k → ℕ) : ℕ :=
  ∑ i, m i

/-- The mean `Ȳ_i·` of group `i`. -/
def anovaGroupMean (y : (i : Fin k) → Fin (m i) → ℝ) (i : Fin k) : ℝ :=
  (∑ j, y i j) / m i

/-- The grand mean `Ȳ··` of all the units. -/
def anovaGrandMean (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  (∑ i, ∑ j, y i j) / anovaN m

/-- The total sum of squares `SST = ∑_{i,j} (Y_ij - Ȳ··)²`. -/
@[book "def:anova-sums-of-squares"]
def anovaSst (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  ∑ i, ∑ j, (y i j - anovaGrandMean y) ^ 2

/-- The between-group sum of squares `SSB = ∑_i n_i (Ȳ_i· - Ȳ··)²`. -/
@[book "def:anova-sums-of-squares"]
def anovaSsb (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  ∑ i, (m i : ℝ) * (anovaGroupMean y i - anovaGrandMean y) ^ 2

/-- For the data of a one-way layout, the total, between-group and within-group sums of
squares are `SST = ∑_{i,j} (Y_ij - Ȳ··)²`, `SSB = ∑_i n_i (Ȳ_i· - Ȳ··)²` and
`SSW = ∑_{i,j} (Y_ij - Ȳ_i·)²`. -/
@[book "def:anova-sums-of-squares"]
def anovaSsw (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  ∑ i, ∑ j, (y i j - anovaGroupMean y i) ^ 2

/-- The deviations from a group mean add up to 0. -/
theorem anova_dev_sum (y : (i : Fin k) → Fin (m i) → ℝ) (i : Fin k) :
    ∑ j, (y i j - anovaGroupMean y i) = 0 := by
  rcases Nat.eq_zero_or_pos (m i) with h0 | hpos
  · have : IsEmpty (Fin (m i)) := by
      rw [h0]
      infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  · have hm : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    have e : (m i : ℝ) * ((∑ j, y i j) / m i) = ∑ j, y i j := by
      field_simp
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, anovaGroupMean, e,
      sub_self]

/-- For any numbers `y_ij`, `SST = SSB + SSW`. -/
@[book "thm:anova-decomposition"]
theorem anova_decomposition (y : (i : Fin k) → Fin (m i) → ℝ) :
    anovaSst y = anovaSsb y + anovaSsw y := by
  have h : ∀ i, ∑ j, (y i j - anovaGrandMean y) ^ 2 =
      (m i : ℝ) * (anovaGroupMean y i - anovaGrandMean y) ^ 2 +
        ∑ j, (y i j - anovaGroupMean y i) ^ 2 := by
    intro i
    have e : ∀ j, (y i j - anovaGrandMean y) ^ 2 = (y i j - anovaGroupMean y i) ^ 2 +
        2 * (anovaGroupMean y i - anovaGrandMean y) * (y i j - anovaGroupMean y i) +
        (anovaGroupMean y i - anovaGrandMean y) ^ 2 := fun j => by ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib, ← mul_sum,
      anova_dev_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [anovaSst, anovaSsb, anovaSsw, sum_congr rfl fun i _ => h i, sum_add_distrib]

/-- The mean square between groups `MSB = SSB / (k - 1)`. -/
@[book "def:anova-mean-square"]
def anovaMsb (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  anovaSsb y / ((k : ℝ) - 1)

/-- The mean square within groups `MSW = SSW / (N - k)`. -/
@[book "def:anova-mean-square"]
def anovaMsw (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  anovaSsw y / ((anovaN m : ℝ) - k)

/-- The **mean square** between groups is `MSB = SSB / (k - 1)`, and the mean square within
groups is `MSW = SSW / (N - k)`. The `F` statistic is `F = MSB / MSW`. -/
@[book "def:anova-mean-square"]
def anovaF (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  anovaMsb y / anovaMsw y

end OneWay

/-- For `k = 2`, `F = T²`, where `T` is the pooled two-sample `t` statistic. The `F` test and
the two-sided `t` test give the same p-value.

In Lean: the first sentence, with `T = (Ȳ_1· - Ȳ_2·) / (s_p √(1/n_1 + 1/n_2))` and the pooled
variance `s_p² = MSW`, for nonempty groups. The second sentence is not stated. -/
@[book "prop:anova-f-two-groups"]
theorem anova_f_two_groups {m : Fin 2 → ℕ} (y : (i : Fin 2) → Fin (m i) → ℝ) (h0 : 0 < m 0)
    (h1 : 0 < m 1) :
    anovaF y = ((anovaGroupMean y 0 - anovaGroupMean y 1) /
      (√(anovaMsw y) * √(1 / (m 0 : ℝ) + 1 / m 1))) ^ 2 := by
  have hm0 : (m 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have hm1 : (m 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h1.ne'
  have hr0 : (1 : ℝ) ≤ m 0 := Nat.one_le_cast.2 h0
  have hr1 : (1 : ℝ) ≤ m 1 := Nat.one_le_cast.2 h1
  have hs : (m 0 : ℝ) + m 1 ≠ 0 := by linarith
  have hN : (anovaN m : ℝ) = m 0 + m 1 := by
    rw [anovaN, Nat.cast_sum, Fin.sum_univ_two]
  have hw : 0 ≤ anovaMsw y := by
    refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _) ?_
    rw [hN]
    push_cast
    linarith
  have hc : 0 ≤ 1 / (m 0 : ℝ) + 1 / m 1 := by positivity
  have e0 : ∑ j, y 0 j = (m 0 : ℝ) * anovaGroupMean y 0 := by
    rw [anovaGroupMean]
    field_simp
  have e1 : ∑ j, y 1 j = (m 1 : ℝ) * anovaGroupMean y 1 := by
    rw [anovaGroupMean]
    field_simp
  have hSSB : anovaSsb y =
      (anovaGroupMean y 0 - anovaGroupMean y 1) ^ 2 / (1 / (m 0 : ℝ) + 1 / m 1) := by
    rw [anovaSsb, anovaGrandMean]
    simp only [Fin.sum_univ_two]
    rw [e0, e1, hN]
    generalize anovaGroupMean y 0 = a
    generalize anovaGroupMean y 1 = b
    field_simp
    ring
  rw [div_pow, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hc, anovaF, anovaMsb, hSSB]
  have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h21, div_one, div_div, mul_comm (1 / (m 0 : ℝ) + 1 / m 1)]

/-! ### Contrasts -/

section Contrast

variable {k : ℕ} {m : Fin k → ℕ}

/-- The condition `∑ c_i = 0` on the weights of a contrast. -/
@[book "def:anova-contrast"]
def AnovaIsContrast (c : Fin k → ℝ) : Prop :=
  ∑ i, c i = 0

/-- A **contrast** of the group means is `ψ = ∑ c_i μ_i` with `∑ c_i = 0`. -/
@[book "def:anova-contrast"]
def anovaContrast (c μ : Fin k → ℝ) : ℝ :=
  ∑ i, c i * μ i

/-- A contrast of the group means is `ψ = ∑ c_i μ_i` with `∑ c_i = 0`. Its estimate is
`ψ̂ = ∑ c_i Ȳ_i·`. -/
@[book "def:anova-contrast"]
def anovaContrastEst (c : Fin k → ℝ) (y : (i : Fin k) → Fin (m i) → ℝ) : ℝ :=
  ∑ i, c i * anovaGroupMean y i

end Contrast

/-! ### Two factors and blocks -/

/-- Factor `A` has `a` levels and factor `B` has `b` levels. Cell `(i, j)` holds `n` units, with
the responses `Y_ijl = μ + α_i + β_j + γ_ij + ε_ijl` for `l = 1, ..., n`, where the `ε_ijl` are
independent `N(0, σ²)` and `∑_i α_i = ∑_j β_j = 0`, `∑_i γ_ij = 0` for each `j`,
`∑_j γ_ij = 0` for each `i`. The analysis of this model is **two-way analysis of variance**.
A design with the same number of units in every cell is **balanced**.

In Lean: the model of a balanced design, with `n` units in each cell. -/
@[book "def:anova-two-way-model"]
structure AnovaTwoWay {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {a b n : ℕ}
    (Y : Ω → Fin a → Fin b → Fin n → ℝ) (μ : ℝ) (α : Fin a → ℝ) (β : Fin b → ℝ)
    (γ : Fin a → Fin b → ℝ) (σ2 : ℝ≥0) : Prop where
  pos : 0 < σ2
  indep : iIndepFun
    (fun (t : Fin a × Fin b × Fin n) ω =>
      Y ω t.1 t.2.1 t.2.2 - (μ + α t.1 + β t.2.1 + γ t.1 t.2.1)) P
  law : ∀ i j l, P.map (fun ω => Y ω i j l - (μ + α i + β j + γ i j)) = gaussianReal 0 σ2
  sum_α : ∑ i, α i = 0
  sum_β : ∑ j, β j = 0
  sum_γ_left : ∀ j, ∑ i, γ i j = 0
  sum_γ_right : ∀ i, ∑ j, γ i j = 0

/-- The **interaction** of the cell `(i, j)` is `γ_ij = μ_ij - μ̄_i· - μ̄_·j + μ̄_··`, where a
dot is a mean over that index. -/
@[book "def:anova-interaction"]
def anovaInteraction {a b : ℕ} (μ : Fin a → Fin b → ℝ) (i : Fin a) (j : Fin b) : ℝ :=
  μ i j - (∑ j', μ i j') / b - (∑ i', μ i' j) / a + (∑ i', ∑ j', μ i' j') / (a * b)

/-- The interaction of the cell `(i, j)` is `γ_ij = μ_ij - μ̄_i· - μ̄_·j + μ̄_··`. The factors
interact when some `γ_ij ≠ 0`. -/
@[book "def:anova-interaction"]
def AnovaInteract {a b : ℕ} (μ : Fin a → Fin b → ℝ) : Prop :=
  ∃ i j, anovaInteraction μ i j ≠ 0

/-- In a **randomized block design** the units are split into `b` blocks of `k` similar units.
Each of the `k` treatments goes to one unit of each block, by a random order within the block.
The model is `Y_ij = μ + τ_i + β_j + ε_ij` with `∑ τ_i = ∑ β_j = 0`, with independent
`ε_ij ∼ N(0, σ²)`, for the treatment `i` in the block `j`.

In Lean: the model. The random order within the blocks is not modeled. -/
@[book "def:anova-block-design"]
structure AnovaBlock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {k b : ℕ}
    (Y : Ω → Fin k → Fin b → ℝ) (μ : ℝ) (τ : Fin k → ℝ) (β : Fin b → ℝ) (σ2 : ℝ≥0) : Prop where
  pos : 0 < σ2
  indep : iIndepFun (fun (t : Fin k × Fin b) ω => Y ω t.1 t.2 - (μ + τ t.1 + β t.2)) P
  law : ∀ i j, P.map (fun ω => Y ω i j - (μ + τ i + β j)) = gaussianReal 0 σ2
  sum_τ : ∑ i, τ i = 0
  sum_β : ∑ j, β j = 0

end

end Math3.P2
