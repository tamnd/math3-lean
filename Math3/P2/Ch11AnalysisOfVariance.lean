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
import Math3.P2.Ch10LeastSquaresRegression

/-!
# P2 Chapter 11: the analysis of variance

This module states and proves results of Chapter 11 of the volume P2.

* The one-way model, the group means and the grand mean.
* The sums of squares and the decomposition `SST = SSB + SSW`.
* Mean squares and the `F` statistic, and `F = T²` for two groups.
* Contrasts and their estimates.
* The two-way model, interactions, and the randomized block design.
* The law of the `F` statistic, and the expected mean squares.
* The interval for a contrast, the split of `SSB` by orthogonal contrasts, and the intervals of
  Scheffé.
* The `F` test of nested models.
* The two-way decomposition, and the paired `t` test as a block analysis.

Not stated here: the intervals of Tukey.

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
variance `s_p² = MSW`, for nonempty groups.

Partial: That the `F` test and the two-sided `t` test give the same p-value is left out. -/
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

/-! ### Projections for the one-way layout -/

section OneWayLaws

open Matrix

variable {k : ℕ} {m : Fin k → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A common factor of the two sums of squares cancels in a ratio of mean squares. -/
theorem anova_ratio {s : ℝ} (hs : s ≠ 0) (x y c d : ℝ) :
    s * x / c / (s * y / d) = x / c / (y / d) := by
  rw [mul_div_assoc s x, mul_div_assoc s y, mul_div_mul_left _ _ hs]

/-- Two matrices with the same products `A z` are equal. -/
theorem sdist_mat_ext {ι κ : Type*} [Fintype ι] {A B : Matrix κ ι ℝ}
    (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := by
  classical
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  simpa using h1

/-- The data of a one-way layout as a vector, read group by group. -/
def anovaCurry (z : (i : Fin k) × Fin (m i) → ℝ) : (i : Fin k) → Fin (m i) → ℝ :=
  fun i j => z ⟨i, j⟩

/-- The matrix that takes the data to the group means. -/
def anovaG (m : Fin k → ℕ) : Matrix (Fin k) ((i : Fin k) × Fin (m i)) ℝ :=
  Matrix.of fun i t => if i = t.1 then (m i : ℝ)⁻¹ else 0

/-- The projection onto the vectors that are constant on each group. -/
def anovaPT (m : Fin k → ℕ) : Matrix ((i : Fin k) × Fin (m i)) ((i : Fin k) × Fin (m i)) ℝ :=
  (anovaG m).submatrix Sigma.fst id

/-- The projection onto the constant vectors. -/
def anovaP0 (m : Fin k → ℕ) : Matrix ((i : Fin k) × Fin (m i)) ((i : Fin k) × Fin (m i)) ℝ :=
  Matrix.of fun _ _ => (anovaN m : ℝ)⁻¹

theorem anovaG_mulVec (z : (i : Fin k) × Fin (m i) → ℝ) :
    anovaG m *ᵥ z = anovaGroupMean (anovaCurry z) := by
  funext i
  simp only [mulVec, dotProduct, anovaG, of_apply, Fintype.sum_sigma, ite_mul, zero_mul]
  rw [sum_eq_single i (fun b _ hb => sum_eq_zero fun j _ => ite_eq_right (Ne.symm hb))
    fun h => absurd (mem_univ i) h]
  simp only [ite_true, ← mul_sum]
  rw [anovaGroupMean, div_eq_inv_mul]
  rfl

theorem anovaPT_mulVec (z : (i : Fin k) × Fin (m i) → ℝ) :
    anovaPT m *ᵥ z = fun s => anovaGroupMean (anovaCurry z) s.1 := by
  rw [← anovaG_mulVec]
  rfl

theorem anovaP0_mulVec (z : (i : Fin k) × Fin (m i) → ℝ) :
    anovaP0 m *ᵥ z = fun _ => anovaGrandMean (anovaCurry z) := by
  funext s
  simp only [mulVec, dotProduct, anovaP0, of_apply, Fintype.sum_sigma, ← mul_sum]
  rw [anovaGrandMean, div_eq_inv_mul]
  rfl

theorem anova_group_const (hm : ∀ i, 0 < m i) (a : Fin k → ℝ) (i : Fin k) :
    anovaGroupMean (m := m) (fun i _ => a i) i = a i := by
  have h : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm i).ne'
  rw [anovaGroupMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ h]

theorem anova_grand_eq (hm : ∀ i, 0 < m i) (y : (i : Fin k) → Fin (m i) → ℝ) :
    anovaGrandMean y = (∑ i, (m i : ℝ) * anovaGroupMean y i) / anovaN m := by
  rw [anovaGrandMean]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [anovaGroupMean, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hm i).ne')]

theorem anova_grand_const (hN : 0 < anovaN m) (g : ℝ) :
    anovaGrandMean (m := m) (fun _ _ => g) = g := by
  have h : (anovaN m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [anovaGrandMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  rw [div_eq_iff h, mul_comm, anovaN, Nat.cast_sum]

theorem anovaPT_transpose : (anovaPT m)ᵀ = anovaPT m := by
  ext s t
  simp only [anovaPT, anovaG, transpose_apply, submatrix_apply, of_apply, id]
  by_cases h : s.1 = t.1
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem anovaP0_transpose : (anovaP0 m)ᵀ = anovaP0 m := rfl

theorem anovaPT_mul_self (hm : ∀ i, 0 < m i) : anovaPT m * anovaPT m = anovaPT m :=
  sdist_mat_ext fun z => by
    rw [← mulVec_mulVec, anovaPT_mulVec, anovaPT_mulVec]
    funext s
    exact anova_group_const hm _ s.1

theorem anovaP0_mul_self (hN : 0 < anovaN m) : anovaP0 m * anovaP0 m = anovaP0 m :=
  sdist_mat_ext fun z => by
    rw [← mulVec_mulVec, anovaP0_mulVec, anovaP0_mulVec]
    funext s
    exact anova_grand_const hN _

theorem anovaPT_mul_P0 (hm : ∀ i, 0 < m i) : anovaPT m * anovaP0 m = anovaP0 m :=
  sdist_mat_ext fun z => by
    rw [← mulVec_mulVec, anovaP0_mulVec, anovaPT_mulVec]
    funext s
    exact anova_group_const hm (fun _ => _) s.1

theorem anovaP0_mul_PT (hm : ∀ i, 0 < m i) : anovaP0 m * anovaPT m = anovaP0 m := by
  have h := congrArg transpose (anovaPT_mul_P0 hm)
  rwa [transpose_mul, anovaP0_transpose, anovaPT_transpose] at h

theorem anovaPT_trace (hm : ∀ i, 0 < m i) : (anovaPT m).trace = k := by
  simp only [Matrix.trace, diag_apply, anovaPT, anovaG, submatrix_apply, of_apply, id, ite_true,
    Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_congr rfl fun i _ => mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hm i).ne'), sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem anova_card : Fintype.card ((i : Fin k) × Fin (m i)) = anovaN m := by
  simp [anovaN]

theorem anovaP0_trace (hN : 0 < anovaN m) : (anovaP0 m).trace = 1 := by
  simp only [Matrix.trace, diag_apply, anovaP0, of_apply, sum_const, card_univ, nsmul_eq_mul]
  rw [anova_card, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne')]

theorem anovaW_transpose : (1 - anovaPT m)ᵀ = 1 - anovaPT m := by
  rw [transpose_sub, transpose_one, anovaPT_transpose]

theorem anovaW_mul_self (hm : ∀ i, 0 < m i) :
    (1 - anovaPT m) * (1 - anovaPT m) = 1 - anovaPT m := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, anovaPT_mul_self hm,
    sub_self, sub_zero]

theorem anovaW_trace (hm : ∀ i, 0 < m i) (hk : k ≤ anovaN m) :
    (1 - anovaPT m).trace = (anovaN m - k : ℕ) := by
  rw [trace_sub, trace_one, anova_card, anovaPT_trace hm, Nat.cast_sub hk]

theorem anovaB_transpose : (anovaPT m - anovaP0 m)ᵀ = anovaPT m - anovaP0 m := by
  rw [transpose_sub, anovaPT_transpose, anovaP0_transpose]

theorem anovaB_mul_self (hm : ∀ i, 0 < m i) (hN : 0 < anovaN m) :
    (anovaPT m - anovaP0 m) * (anovaPT m - anovaP0 m) = anovaPT m - anovaP0 m := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, anovaPT_mul_self hm, anovaPT_mul_P0 hm,
    anovaP0_mul_PT hm, anovaP0_mul_self hN, sub_self, sub_zero]

theorem anovaB_trace (hm : ∀ i, 0 < m i) (hN : 0 < anovaN m) (hk : 0 < k) :
    (anovaPT m - anovaP0 m).trace = (k - 1 : ℕ) := by
  rw [trace_sub, anovaPT_trace hm, anovaP0_trace hN, Nat.cast_sub hk, Nat.cast_one]

theorem anovaB_mul_W (hm : ∀ i, 0 < m i) :
    (anovaPT m - anovaP0 m) * (1 - anovaPT m) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, anovaPT_mul_self hm, anovaP0_mul_PT hm,
    sub_self]

/-! ### The sums of squares of `a_i + s z_ij` -/

theorem anova_group_affine (hm : ∀ i, 0 < m i) {y : (i : Fin k) → Fin (m i) → ℝ}
    {z : (i : Fin k) × Fin (m i) → ℝ} {a : Fin k → ℝ} {s : ℝ}
    (h : ∀ i j, y i j = a i + s * z ⟨i, j⟩) (i : Fin k) :
    anovaGroupMean y i = a i + s * anovaGroupMean (anovaCurry z) i := by
  have h0 : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm i).ne'
  rw [anovaGroupMean, anovaGroupMean, sum_congr rfl fun j _ => h i j, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, add_div, mul_div_cancel_left₀ _ h0,
    mul_div_assoc]
  rfl

theorem anova_grand_affine (hm : ∀ i, 0 < m i) (hN : 0 < anovaN m)
    {y : (i : Fin k) → Fin (m i) → ℝ} {z : (i : Fin k) × Fin (m i) → ℝ} {g s : ℝ}
    (h : ∀ i j, y i j = g + s * z ⟨i, j⟩) :
    anovaGrandMean y = g + s * anovaGrandMean (anovaCurry z) := by
  have h0 : (anovaN m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : ∑ i, (m i : ℝ) = anovaN m := by rw [anovaN, Nat.cast_sum]
  rw [anova_grand_eq hm, anova_grand_eq hm,
    sum_congr rfl fun i _ => by rw [anova_group_affine hm h i]]
  simp only [mul_add, sum_add_distrib, ← sum_mul, h1]
  rw [add_div, mul_div_cancel_left₀ _ h0, mul_div_assoc', mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by ring

theorem anova_ssw_err (hm : ∀ i, 0 < m i) {y : (i : Fin k) → Fin (m i) → ℝ}
    {z : (i : Fin k) × Fin (m i) → ℝ} {a : Fin k → ℝ} {s : ℝ}
    (h : ∀ i j, y i j = a i + s * z ⟨i, j⟩) :
    anovaSsw y = s ^ 2 * (z ⬝ᵥ ((1 - anovaPT m) *ᵥ z)) := by
  rw [sdist_quad_eq anovaW_transpose (anovaW_mul_self hm), sub_mulVec, one_mulVec,
    anovaPT_mulVec, anovaSsw, dotProduct, Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [anova_group_affine hm h, h, Pi.sub_apply]
  ring

theorem anova_ssb_quad (hm : ∀ i, 0 < m i) (hN : 0 < anovaN m)
    (z : (i : Fin k) × Fin (m i) → ℝ) :
    z ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ z) = anovaSsb (anovaCurry z) := by
  rw [sdist_quad_eq anovaB_transpose (anovaB_mul_self hm hN), sub_mulVec, anovaPT_mulVec,
    anovaP0_mulVec, anovaSsb, dotProduct, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem anova_ssb_err (hm : ∀ i, 0 < m i) (hN : 0 < anovaN m)
    {y : (i : Fin k) → Fin (m i) → ℝ} {z : (i : Fin k) × Fin (m i) → ℝ} {g s : ℝ}
    (h : ∀ i j, y i j = g + s * z ⟨i, j⟩) :
    anovaSsb y = s ^ 2 * (z ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ z)) := by
  rw [anova_ssb_quad hm hN, anovaSsb, anovaSsb, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [anova_group_affine hm h, anova_grand_affine hm hN h]
  ring

/-- The standard errors of the one-way model. -/
theorem AnovaOneWay.std {Y : Ω → (i : Fin k) → Fin (m i) → ℝ} {μ : ℝ} {α : Fin k → ℝ}
    {σ2 : ℝ≥0} (h : AnovaOneWay P m Y μ α σ2) :
    ∃ Z : Ω → (i : Fin k) × Fin (m i) → ℝ, SdistStd P Z ∧
      ∀ ω i j, Y ω i j = μ + α i + √(σ2 : ℝ) * Z ω ⟨i, j⟩ := by
  have hσ : NNReal.sqrt σ2 ≠ 0 := by
    rw [Ne, NNReal.sqrt_eq_zero]
    exact h.pos.ne'
  have hs : √(σ2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 h.pos)).ne'
  have hl : ∀ t : (i : Fin k) × Fin (m i), P.map (fun ω => Y ω t.1 t.2 - μ - α t.1) =
      gaussianReal 0 (NNReal.sqrt σ2 ^ 2) := fun t => by
    rw [NNReal.sq_sqrt, h.law]
  refine ⟨_, sdist_std_of_iIndep (m := fun _ => 0) h.indep
    (fun t => sdist_aemeas_of_law h.pos.ne' (h.law t.1 t.2)) hσ hl, fun ω i j => ?_⟩
  have h1 : ((NNReal.sqrt σ2 : ℝ≥0) : ℝ) = √(σ2 : ℝ) := Real.coe_sqrt
  rw [h1, sub_zero, mul_div_cancel₀ _ hs]
  ring

/-- `s² = MSW` for the one-way model with the standard errors `z`. -/
theorem anova_msw_err (hm : ∀ i, 0 < m i) (hk : k < anovaN m)
    {y : (i : Fin k) → Fin (m i) → ℝ} {z : (i : Fin k) × Fin (m i) → ℝ} {a : Fin k → ℝ} {s : ℝ}
    (h : ∀ i j, y i j = a i + s * z ⟨i, j⟩) :
    anovaMsw y = s ^ 2 * (z ⬝ᵥ ((1 - anovaPT m) *ᵥ z) / (anovaN m - k : ℕ)) := by
  rw [anovaMsw, anova_ssw_err hm h, Nat.cast_sub hk.le, mul_div_assoc]

/-- Assume the one-way model with `1 < k < N`. Then

1. `SSW / σ² ∼ χ²(N - k)`, and `SSW` is independent of the group means `Ȳ_1·, ..., Ȳ_k·`;
2. under `H_0`, `SSB / σ² ∼ χ²(k - 1)` and `F ∼ F(k - 1, N - k)`.

In Lean: each group has at least one unit. The hypothesis `H_0` of equal means is `α_i = 0` for
all `i`. -/
@[book "thm:anova-f-null"]
theorem anova_f_null {Y : Ω → (i : Fin k) → Fin (m i) → ℝ} {μ : ℝ} {α : Fin k → ℝ} {σ2 : ℝ≥0}
    (h : AnovaOneWay P m Y μ α σ2) (hm : ∀ i, 0 < m i) (hk : 1 < k) (hN : k < anovaN m) :
    (P.map (fun ω => anovaSsw (Y ω) / σ2) = sdistChiSq (anovaN m - k) ∧
      IndepFun (fun ω => anovaSsw (Y ω)) (fun ω => anovaGroupMean (Y ω)) P) ∧
    ((∀ i, α i = 0) → P.map (fun ω => anovaSsb (Y ω) / σ2) = sdistChiSq (k - 1) ∧
      P.map (fun ω => anovaF (Y ω)) = sdistF (k - 1) (anovaN m - k)) := by
  obtain ⟨Z, hZ, hY⟩ := h.std
  have hN0 : 0 < anovaN m := by omega
  have h2 : (0 : ℝ) < σ2 := NNReal.coe_pos.2 h.pos
  have hsq : √(σ2 : ℝ) ^ 2 = σ2 := Real.sq_sqrt h2.le
  have hW : ∀ ω, anovaSsw (Y ω) = σ2 * (Z ω ⬝ᵥ ((1 - anovaPT m) *ᵥ Z ω)) := fun ω => by
    rw [anova_ssw_err hm (hY ω), hsq]
  refine ⟨⟨?_, ?_⟩, fun h0 => ?_⟩
  · rw [← hZ.quad_law anovaW_transpose (anovaW_mul_self hm) (anovaW_trace hm hN.le)]
    congr 1
    funext ω
    rw [hW, mul_div_cancel_left₀ _ h2.ne']
  · have h3 : (1 - anovaPT m) * (anovaG m)ᵀ = 0 := by
      have h4 : anovaG m * (1 - anovaPT m) = 0 := sdist_mat_ext fun z => by
        rw [Matrix.mul_sub, Matrix.mul_one, sub_mulVec, ← mulVec_mulVec, anovaPT_mulVec,
          anovaG_mulVec, anovaG_mulVec, zero_mulVec]
        funext i
        have h5 := anova_group_const hm (anovaGroupMean (anovaCurry z)) i
        exact sub_eq_zero.2 h5.symm
      have h5 := congrArg transpose h4
      rwa [transpose_mul, anovaW_transpose, transpose_zero] at h5
    have h4 := (hZ.indep h3).comp (φ := fun v => (σ2 : ℝ) * (v ⬝ᵥ v))
      (ψ := fun g i => μ + α i + √(σ2 : ℝ) * g i) (by unfold dotProduct; fun_prop)
      (by fun_prop)
    have e1 : (fun v => (σ2 : ℝ) * (v ⬝ᵥ v)) ∘ (fun ω => (1 - anovaPT m) *ᵥ Z ω) =
        fun ω => anovaSsw (Y ω) := funext fun ω => by
      rw [Function.comp_apply, hW, sdist_quad_eq anovaW_transpose (anovaW_mul_self hm)]
    have e2 : (fun g i => μ + α i + √(σ2 : ℝ) * g i) ∘ (fun ω => anovaG m *ᵥ Z ω) =
        fun ω => anovaGroupMean (Y ω) := funext fun ω => funext fun i => by
      rw [Function.comp_apply, anova_group_affine hm (hY ω), anovaG_mulVec]
    rwa [e1, e2] at h4
  · have hB : ∀ ω, anovaSsb (Y ω) = σ2 * (Z ω ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ Z ω)) := fun ω => by
      rw [anova_ssb_err hm hN0 (g := μ) (fun i j => by rw [hY ω i j, h0 i, add_zero]), hsq]
    constructor
    · rw [← hZ.quad_law anovaB_transpose (anovaB_mul_self hm hN0)
        (anovaB_trace hm hN0 (by omega))]
      congr 1
      funext ω
      rw [hB, mul_div_cancel_left₀ _ h2.ne']
    · rw [← hZ.f_law anovaB_transpose (anovaB_mul_self hm hN0) anovaW_transpose
        (anovaW_mul_self hm) (anovaB_mul_W hm) (anovaB_trace hm hN0 (by omega))
        (anovaW_trace hm hN.le)]
      congr 1
      funext ω
      rw [anovaF, anovaMsb, anovaMsw, hB, hW, Nat.cast_sub hN.le, Nat.cast_sub hk.le,
        Nat.cast_one, anova_ratio h2.ne']

/-! ### Contrasts -/

/-- The vector of a linear function of the group means. -/
def anovaVec (m : Fin k → ℕ) (c : Fin k → ℝ) : (i : Fin k) × Fin (m i) → ℝ :=
  fun t => c t.1 / m t.1

theorem anovaVec_dot (c : Fin k → ℝ) (z : (i : Fin k) × Fin (m i) → ℝ) :
    anovaVec m c ⬝ᵥ z = ∑ i, c i * anovaGroupMean (anovaCurry z) i := by
  rw [dotProduct, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [anovaGroupMean, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [anovaVec, div_mul_eq_mul_div]
  rfl

theorem anovaVec_dot_vec (hm : ∀ i, 0 < m i) (c d : Fin k → ℝ) :
    anovaVec m c ⬝ᵥ anovaVec m d = ∑ i, c i * d i / m i := by
  rw [anovaVec_dot]
  refine sum_congr rfl fun i _ => ?_
  have h := anova_group_const hm (fun i => d i / m i) i
  have h1 : anovaGroupMean (anovaCurry (anovaVec m d)) i = d i / m i := h
  rw [h1, mul_div_assoc]

theorem anovaW_vec (hm : ∀ i, 0 < m i) (c : Fin k → ℝ) :
    (1 - anovaPT m) *ᵥ anovaVec m c = 0 := by
  rw [sub_mulVec, one_mulVec, anovaPT_mulVec]
  funext t
  have h := anova_group_const hm (fun i => c i / m i) t.1
  exact sub_eq_zero.2 h.symm

theorem anova_contrast_err (hm : ∀ i, 0 < m i) {y : (i : Fin k) → Fin (m i) → ℝ}
    {z : (i : Fin k) × Fin (m i) → ℝ} {μ : ℝ} {α : Fin k → ℝ} {s : ℝ}
    (h : ∀ i j, y i j = μ + α i + s * z ⟨i, j⟩) (c : Fin k → ℝ) :
    anovaContrastEst c y - anovaContrast c (anovaMean μ α) = s * (anovaVec m c ⬝ᵥ z) := by
  rw [anovaContrastEst, anovaContrast, anovaVec_dot, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [anova_group_affine (a := fun i => μ + α i) hm h, anovaMean]
  ring

/-- Under the one-way model, with `s² = MSW`,
`T = (ψ̂ - ψ) / (s √(∑_i c_i²/n_i)) ∼ t(N - k)`, and
`ψ̂ ± t_{N-k, α/2} s √(∑_i c_i²/n_i)` is a confidence interval for `ψ` of level `1 - α`.

In Lean: `k < N`, each group has at least one unit, and `c ≠ 0`. The sum of the `c_i` does not
have to be `0`. The number `t` satisfies `P(T > t) = a/2` for `T ∼ t(N - k)`, and `a` is the
level `α` of the book. -/
@[book "prop:anova-contrast-interval"]
theorem anova_contrast_interval {Y : Ω → (i : Fin k) → Fin (m i) → ℝ} {μ : ℝ} {α : Fin k → ℝ}
    {σ2 : ℝ≥0} (h : AnovaOneWay P m Y μ α σ2) (hm : ∀ i, 0 < m i) (hN : k < anovaN m)
    {c : Fin k → ℝ} (hc : c ≠ 0) :
    P.map (fun ω => (anovaContrastEst c (Y ω) - anovaContrast c (anovaMean μ α)) /
      (√(anovaMsw (Y ω)) * √(∑ i, c i ^ 2 / m i))) = sdistT (anovaN m - k) ∧
    ∀ t a : ℝ, a < 1 → (sdistT (anovaN m - k)).real (Set.Ioi t) = a / 2 →
      P.real {ω | anovaContrast c (anovaMean μ α) ∈ Set.Icc
        (anovaContrastEst c (Y ω) - t * √(anovaMsw (Y ω)) * √(∑ i, c i ^ 2 / m i))
        (anovaContrastEst c (Y ω) + t * √(anovaMsw (Y ω)) * √(∑ i, c i ^ 2 / m i))} =
          1 - a := by
  obtain ⟨Z, hZ, hY⟩ := h.std
  have hs : 0 < √(σ2 : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 h.pos)
  have hq : 0 < ∑ i, c i ^ 2 / m i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    refine sum_pos' (fun i _ => by positivity) ⟨i, mem_univ i, ?_⟩
    have h1 : (0 : ℝ) < m i := Nat.cast_pos.2 (hm i)
    exact div_pos ((sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hi)) h1
  have hs1 := Real.sqrt_pos.2 hq
  have hc2 : anovaVec m c ⬝ᵥ anovaVec m c = √(∑ i, c i ^ 2 / m i) ^ 2 := by
    rw [Real.sq_sqrt hq.le, anovaVec_dot_vec hm]
    exact sum_congr rfl fun i _ => by rw [sq]
  have hM : ∀ ω, √(anovaMsw (Y ω)) =
      √(σ2 : ℝ) * √(Z ω ⬝ᵥ ((1 - anovaPT m) *ᵥ Z ω) / (anovaN m - k : ℕ)) := fun ω => by
    rw [anova_msw_err hm hN (hY ω), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  constructor
  · refine Eq.trans ?_ (hZ.t_law anovaW_transpose (anovaW_mul_self hm) (anovaW_trace hm hN.le)
      (anovaW_vec hm c) hs1 hc2)
    congr 1
    funext ω
    rw [anova_contrast_err hm (hY ω), hM, mul_assoc, mul_div_mul_left _ _ hs.ne', div_div,
      mul_comm (√(∑ i, c i ^ 2 / (m i : ℝ)))]
  · intro t a ha ht
    rw [← hZ.t_cover anovaW_transpose (anovaW_mul_self hm) (Nat.sub_pos_of_lt hN)
      (anovaW_trace hm hN.le) (anovaW_vec hm c) hs1 hc2 ha ht]
    congr 1
    ext ω
    have h1 := anova_contrast_err hm (hY ω) c
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    rw [hM]
    set S := √(Z ω ⬝ᵥ ((1 - anovaPT m) *ᵥ Z ω) / (anovaN m - k : ℕ))
    set D := anovaVec m c ⬝ᵥ Z ω
    set q := √(∑ i, c i ^ 2 / (m i : ℝ))
    have e : t * (√(σ2 : ℝ) * S) * q = √(σ2 : ℝ) * (t * q * S) := by ring
    rw [e, abs_le]
    constructor
    · rintro ⟨h3, h4⟩
      constructor
      · exact le_of_mul_le_mul_left (by linarith) hs
      · exact le_of_mul_le_mul_left (by linarith) hs
    · rintro ⟨h3, h4⟩
      have h5 := mul_le_mul_of_nonneg_left h3 hs.le
      have h6 := mul_le_mul_of_nonneg_left h4 hs.le
      constructor <;> linarith

/-- Under the normal model:

1. the estimates of two orthogonal contrasts are independent;
2. if `c^(1), ..., c^(k-1)` are pairwise orthogonal contrasts, then `SSB = ∑_l SS_l`, with
   `SS_l = ψ̂_l² / ∑_i (c^(l)_i)²/n_i`.

In Lean: part 1. The contrasts `c` and `d` are orthogonal when `∑_i c_i d_i / n_i = 0`. -/
@[book "prop:anova-orthogonal-contrasts"]
theorem anova_orthogonal_contrasts_indep {Y : Ω → (i : Fin k) → Fin (m i) → ℝ} {μ : ℝ}
    {α : Fin k → ℝ} {σ2 : ℝ≥0} (h : AnovaOneWay P m Y μ α σ2) (hm : ∀ i, 0 < m i)
    {c d : Fin k → ℝ} (hcd : ∑ i, c i * d i / m i = 0) :
    IndepFun (fun ω => anovaContrastEst c (Y ω)) (fun ω => anovaContrastEst d (Y ω)) P := by
  obtain ⟨Z, hZ, hY⟩ := h.std
  have h1 : (Matrix.of fun _ : Fin 1 => anovaVec m c) *
      (Matrix.of fun _ : Fin 1 => anovaVec m d)ᵀ = 0 := by
    ext i j
    exact (anovaVec_dot_vec hm c d).trans hcd
  have h2 := (hZ.indep h1).comp
    (φ := fun v : Fin 1 → ℝ => anovaContrast c (anovaMean μ α) + √(σ2 : ℝ) * v 0)
    (ψ := fun v : Fin 1 → ℝ => anovaContrast d (anovaMean μ α) + √(σ2 : ℝ) * v 0)
    (by fun_prop) (by fun_prop)
  have e : ∀ c : Fin k → ℝ, (fun ω => anovaContrastEst c (Y ω)) =
      (fun v : Fin 1 → ℝ => anovaContrast c (anovaMean μ α) + √(σ2 : ℝ) * v 0) ∘
        fun ω => (Matrix.of fun _ : Fin 1 => anovaVec m c) *ᵥ Z ω := fun c => funext fun ω => by
    have h3 := anova_contrast_err hm (hY ω) c
    exact (sub_eq_iff_eq_add'.1 h3)
  rw [e c, e d]
  exact h2

/-- Under the normal model:

1. the estimates of two orthogonal contrasts are independent;
2. if `c^(1), ..., c^(k-1)` are pairwise orthogonal contrasts, then `SSB = ∑_l SS_l`, with
   `SS_l = ψ̂_l² / ∑_i (c^(l)_i)²/n_i`.

In Lean: part 2, for `k + 1` groups, each with at least one unit, and `k` contrasts that are
not `0`. The equation holds for all data. -/
@[book "prop:anova-orthogonal-contrasts"]
theorem anova_orthogonal_contrasts_ssb {m : Fin (k + 1) → ℕ} (hm : ∀ i, 0 < m i)
    {c : Fin k → Fin (k + 1) → ℝ} (hc : ∀ l, AnovaIsContrast (c l)) (hc0 : ∀ l, c l ≠ 0)
    (ho : ∀ l l', l ≠ l' → ∑ i, c l i * c l' i / m i = 0)
    (y : (i : Fin (k + 1)) → Fin (m i) → ℝ) :
    anovaSsb y = ∑ l, anovaContrastEst (c l) y ^ 2 / ∑ i, c l i ^ 2 / m i := by
  have hm' : ∀ i, (0 : ℝ) < m i := fun i => Nat.cast_pos.2 (hm i)
  have hN : (0 : ℝ) < anovaN m := by
    rw [anovaN, Nat.cast_sum]
    exact sum_pos (fun i _ => hm' i) univ_nonempty
  have hNs : ∑ i, (m i : ℝ) = anovaN m := by rw [anovaN, Nat.cast_sum]
  set q : Fin k → ℝ := fun l => ∑ i, c l i ^ 2 / m i with hq
  have hq0 : ∀ l, 0 < q l := fun l => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hc0 l)
    refine sum_pos' (fun i _ => by positivity) ⟨i, mem_univ i, ?_⟩
    exact div_pos ((sq_nonneg _).lt_of_ne' (pow_ne_zero 2 hi)) (hm' i)
  have hr : ∀ i, √(m i : ℝ) * √(m i : ℝ) = m i := fun i => Real.mul_self_sqrt (hm' i).le
  have hr0 : ∀ i, √(m i : ℝ) ≠ 0 := fun i => (Real.sqrt_pos.2 (hm' i)).ne'
  -- the orthogonal matrix of the unit vectors
  set V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of (Fin.cons
    (fun i => √(m i : ℝ) / √(anovaN m : ℝ)) fun l i => c l i / √(m i : ℝ) / √(q l)) with hV
  have hV0 : ∀ i, V 0 i = √(m i : ℝ) / √(anovaN m : ℝ) := fun i => rfl
  have hVs : ∀ l i, V l.succ i = c l i / √(m i : ℝ) / √(q l) := fun l i => rfl
  have h1 : V * Vᵀ = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [transpose_apply]
    refine Fin.cases ?_ (fun l => ?_) a <;> refine Fin.cases ?_ (fun l' => ?_) b
    · simp only [hV0, Matrix.one_apply_eq, div_mul_div_comm, hr, Real.mul_self_sqrt hN.le]
      rw [← sum_div, hNs, div_self hN.ne']
    · simp only [hV0, hVs]
      rw [Matrix.one_apply_ne (Fin.succ_ne_zero l').symm]
      have h2 : ∀ i, √(m i : ℝ) / √(anovaN m : ℝ) * (c l' i / √(m i : ℝ) / √(q l')) =
          c l' i * (√(anovaN m : ℝ) * √(q l'))⁻¹ := fun i => by
        have := hr0 i
        field_simp
      rw [sum_congr rfl fun i _ => h2 i, ← sum_mul, hc l', zero_mul]
    · simp only [hV0, hVs]
      rw [Matrix.one_apply_ne (Fin.succ_ne_zero l)]
      have h2 : ∀ i, c l i / √(m i : ℝ) / √(q l) * (√(m i : ℝ) / √(anovaN m : ℝ)) =
          c l i * (√(anovaN m : ℝ) * √(q l))⁻¹ := fun i => by
        have := hr0 i
        field_simp
      rw [sum_congr rfl fun i _ => h2 i, ← sum_mul, hc l, zero_mul]
    · simp only [hVs]
      have h2 : ∀ i, c l i / √(m i : ℝ) / √(q l) * (c l' i / √(m i : ℝ) / √(q l')) =
          c l i * c l' i / m i * (√(q l) * √(q l'))⁻¹ := fun i => by
        rw [div_mul_div_comm, div_mul_div_comm, hr, div_eq_mul_inv]
      rw [sum_congr rfl fun i _ => h2 i, ← sum_mul]
      by_cases hl : l = l'
      · subst hl
        rw [Matrix.one_apply_eq, Real.mul_self_sqrt (hq0 l).le]
        have h3 : ∑ i, c l i * c l i / (m i : ℝ) = q l :=
          sum_congr rfl fun i _ => by rw [sq]
        rw [h3, mul_inv_cancel₀ (hq0 l).ne']
      · rw [ho l l' hl, zero_mul, Matrix.one_apply_ne fun h => hl (Fin.succ_injective _ h)]
  have h2 : Vᵀ * V = 1 := mul_eq_one_comm.1 h1
  -- the vector of the scaled deviations
  set g := anovaGrandMean y
  set x : Fin (k + 1) → ℝ := fun i => √(m i : ℝ) * (anovaGroupMean y i - g) with hx
  have h3 : (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
  have h4 : x ⬝ᵥ x = anovaSsb y := by
    rw [dotProduct, anovaSsb]
    refine sum_congr rfl fun i _ => ?_
    rw [hx, ← hr i]
    ring
  have h5 : (V *ᵥ x) 0 = 0 := by
    rw [mulVec, dotProduct]
    have h6 : ∀ i, V 0 i * x i = ((m i : ℝ) * anovaGroupMean y i - m i * g) *
        (√(anovaN m : ℝ))⁻¹ := fun i => by
      rw [hV0, hx, div_eq_mul_inv]
      linear_combination (anovaGroupMean y i - g) * (√(anovaN m : ℝ))⁻¹ * hr i
    rw [sum_congr rfl fun i _ => h6 i, ← sum_mul, sum_sub_distrib, ← sum_mul, hNs]
    have h7 : g = (∑ i, (m i : ℝ) * anovaGroupMean y i) / anovaN m := anova_grand_eq hm y
    rw [h7, mul_div_cancel₀ _ hN.ne', sub_self, zero_mul]
  have h6 : ∀ l : Fin k, (V *ᵥ x) l.succ = anovaContrastEst (c l) y / √(q l) := fun l => by
    rw [mulVec, dotProduct]
    have h7 : ∀ i, V l.succ i * x i = (c l i * anovaGroupMean y i - c l i * g) *
        (√(q l))⁻¹ := fun i => by
      have := hr0 i
      rw [hVs, hx]
      field_simp
    rw [sum_congr rfl fun i _ => h7 i, ← sum_mul, sum_sub_distrib, ← sum_mul, hc l, zero_mul,
      sub_zero, div_eq_mul_inv]
    rfl
  rw [← h4, ← h3, dotProduct, Fin.sum_univ_succ, h5, mul_zero, zero_add]
  refine sum_congr rfl fun l _ => ?_
  rw [h6, div_mul_div_comm, Real.mul_self_sqrt (hq0 l).le, sq]

/-! ### Scheffé's intervals -/

/-- Scheffé's bound for the numbers `D_i`. -/
theorem anova_scheffe_iff (hm : ∀ i, 0 < m i) (D : Fin k → ℝ) {g B : ℝ} (hB : 0 ≤ B)
    (hg : ∑ i, (m i : ℝ) * (D i - g) = 0) :
    (∀ c : Fin k → ℝ, ∑ i, c i = 0 → |∑ i, c i * D i| ≤ B * √(∑ i, c i ^ 2 / m i)) ↔
      ∑ i, (m i : ℝ) * (D i - g) ^ 2 ≤ B ^ 2 := by
  have hm' : ∀ i, (0 : ℝ) < m i := fun i => Nat.cast_pos.2 (hm i)
  set Q := ∑ i, (m i : ℝ) * (D i - g) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => mul_nonneg (hm' i).le (sq_nonneg _)
  have h0 : ∀ c : Fin k → ℝ, ∑ i, c i = 0 → ∑ i, c i * D i = ∑ i, c i * (D i - g) := by
    intro c hc
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hc, zero_mul, sub_zero]
  constructor
  · intro h
    have h1 := h (fun i => m i * (D i - g)) hg
    rw [h0 _ hg] at h1
    have h2 : ∑ i, (m i : ℝ) * (D i - g) * (D i - g) = Q :=
      sum_congr rfl fun i _ => by ring
    have h3 : ∑ i, ((m i : ℝ) * (D i - g)) ^ 2 / m i = Q := sum_congr rfl fun i _ => by
      have := (hm' i).ne'
      field_simp
    rw [h2, h3, abs_of_nonneg hQ0] at h1
    rcases hQ0.eq_or_lt with h4 | h4
    · rw [← h4]
      positivity
    · have h5 := Real.sqrt_pos.2 h4
      have h6 : √Q * √Q = Q := Real.mul_self_sqrt hQ0
      have h7 : √Q ≤ B := le_of_mul_le_mul_right (by rw [h6]; exact h1) h5
      rw [← h6, sq]
      exact mul_self_le_mul_self h5.le h7
  · intro h c hc
    rw [h0 c hc]
    have hc0 : 0 ≤ ∑ i, c i ^ 2 / (m i : ℝ) := sum_nonneg fun i _ => by positivity
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hB (Real.sqrt_nonneg _))
    have h1 := sum_mul_sq_le_sq_mul_sq univ (fun i => c i / √(m i : ℝ))
      fun i => √(m i : ℝ) * (D i - g)
    have h2 : ∑ i, c i / √(m i : ℝ) * (√(m i : ℝ) * (D i - g)) = ∑ i, c i * (D i - g) :=
      sum_congr rfl fun i _ => by
        have := (Real.sqrt_pos.2 (hm' i)).ne'
        field_simp
    have h3 : ∑ i, (c i / √(m i : ℝ)) ^ 2 = ∑ i, c i ^ 2 / (m i : ℝ) :=
      sum_congr rfl fun i _ => by rw [div_pow, Real.sq_sqrt (hm' i).le]
    have h4 : ∑ i, (√(m i : ℝ) * (D i - g)) ^ 2 = Q :=
      sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hm' i).le]
    rw [h2, h3, h4] at h1
    rw [mul_pow, Real.sq_sqrt hc0, mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left h hc0)

/-- Under the normal model, with `s² = MSW` and `S² = (k - 1) F_{k-1, N-k, α}`,
`P(|ψ̂_c - ψ_c| ≤ S s √(∑_i c_i²/n_i) for every contrast c) = 1 - α`.

In Lean: `1 < k < N`, each group has at least one unit, `f ≥ 0` is the point `F_{k-1, N-k, a}`,
so `P(F ≤ f) = 1 - a`, and `a` is the level `α` of the book. -/
@[book "thm:anova-scheffe"]
theorem anova_scheffe {Y : Ω → (i : Fin k) → Fin (m i) → ℝ} {μ : ℝ} {α : Fin k → ℝ} {σ2 : ℝ≥0}
    (h : AnovaOneWay P m Y μ α σ2) (hm : ∀ i, 0 < m i) (hk : 1 < k) (hN : k < anovaN m)
    {f a : ℝ} (hf0 : 0 ≤ f) (hf : (sdistF (k - 1) (anovaN m - k)).real (Set.Iic f) = 1 - a) :
    P.real {ω | ∀ c, AnovaIsContrast c →
      |anovaContrastEst c (Y ω) - anovaContrast c (anovaMean μ α)| ≤
        √((k - 1 : ℕ) * f) * √(anovaMsw (Y ω)) * √(∑ i, c i ^ 2 / m i)} = 1 - a := by
  obtain ⟨Z, hZ, hY⟩ := h.std
  have hN0 : 0 < anovaN m := by omega
  have hs : 0 < √(σ2 : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 h.pos)
  have hk1 : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.2 (by omega)
  have hNk : (0 : ℝ) < (anovaN m - k : ℕ) := Nat.cast_pos.2 (by omega)
  have hm1 : AEMeasurable (fun ω => Z ω ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ Z ω) / (k - 1 : ℕ) /
      (Z ω ⬝ᵥ ((1 - anovaPT m) *ᵥ Z ω) / (anovaN m - k : ℕ))) P :=
    ((hZ.quad_aemeas _).div_const _).div ((hZ.quad_aemeas _).div_const _)
  rw [← hf, ← hZ.f_law anovaB_transpose (anovaB_mul_self hm hN0) anovaW_transpose
    (anovaW_mul_self hm) (anovaB_mul_W hm) (anovaB_trace hm hN0 (by omega))
    (anovaW_trace hm hN.le), measureReal_def (Measure.map _ _),
    Measure.map_apply_of_aemeasurable hm1 measurableSet_Iic, ← measureReal_def]
  refine measureReal_congr ?_
  filter_upwards [hZ.quad_pos anovaW_transpose (anovaW_mul_self hm) (Nat.sub_pos_of_lt hN)
    (anovaW_trace hm hN.le)] with ω hω
  change (∀ c, AnovaIsContrast c → _) ↔ _ / _ / (_ / _) ≤ f
  set D : Fin k → ℝ := anovaGroupMean (anovaCurry (Z ω))
  set W := Z ω ⬝ᵥ ((1 - anovaPT m) *ᵥ Z ω)
  have hW : 0 < W / (anovaN m - k : ℕ) := div_pos hω hNk
  have hg : ∑ i, (m i : ℝ) * (D i - anovaGrandMean (anovaCurry (Z ω))) = 0 := by
    have h1 : ∑ i, (m i : ℝ) = anovaN m := by rw [anovaN, Nat.cast_sum]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1]
    rw [anova_grand_eq hm, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN0.ne'), sub_self]
  have h1 := anova_scheffe_iff hm D
    (B := √((k - 1 : ℕ) * f) * √(W / (anovaN m - k : ℕ))) (by positivity) hg
  have h2 : ∑ i, (m i : ℝ) * (D i - anovaGrandMean (anovaCurry (Z ω))) ^ 2 =
      Z ω ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ Z ω) := (anova_ssb_quad hm hN0 (Z ω)).symm
  rw [h2, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW.le] at h1
  rw [div_le_iff₀ hW, div_le_iff₀ hk1]
  have h3 : f * (W / (anovaN m - k : ℕ)) * (k - 1 : ℕ) =
      (k - 1 : ℕ) * f * (W / (anovaN m - k : ℕ)) := by ring
  rw [h3, ← h1]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  rw [anova_contrast_err hm (hY ω), anova_msw_err hm hN (hY ω), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hs.le, abs_mul, abs_of_pos hs, anovaVec_dot]
  have h4 : √((k - 1 : ℕ) * f) * (√(σ2 : ℝ) * √(W / (anovaN m - k : ℕ))) *
      √(∑ i, c i ^ 2 / (m i : ℝ)) = √(σ2 : ℝ) * (√((k - 1 : ℕ) * f) *
        √(W / (anovaN m - k : ℕ)) * √(∑ i, c i ^ 2 / (m i : ℝ))) := by ring
  rw [h4, mul_le_mul_iff_right₀ hs]

end OneWayLaws

/-! ### Expected mean squares -/

section Moments

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]
  {e : Ω → ι → ℝ} {s : ℝ}

/-- For uncorrelated errors of mean 0 and variance `s`, `E eᵀAe = s tr A`. -/
theorem anova_quad_integral [DecidableEq ι] (h2 : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (hc : ∀ i j, ∫ ω, e ω i * e ω j ∂P = if i = j then s else 0) (A : Matrix ι ι ℝ) :
    Integrable (fun ω => e ω ⬝ᵥ (A *ᵥ e ω)) P ∧
      ∫ ω, e ω ⬝ᵥ (A *ᵥ e ω) ∂P = s * A.trace := by
  have hx : ∀ ω, e ω ⬝ᵥ (A *ᵥ e ω) = ∑ i, ∑ j, A i j * (e ω i * e ω j) := fun ω => by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hi : ∀ i j, Integrable (fun ω => A i j * (e ω i * e ω j)) P := fun i j =>
    ((h2 i).integrable_mul (h2 j)).const_mul _
  simp only [hx]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,
    sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j]
  simp only [integral_const_mul, hc, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [Matrix.trace, mul_sum]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- For errors of mean 0, `E cᵀe = 0`. -/
theorem anova_dot_integral [IsFiniteMeasure P] (h2 : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) (c : ι → ℝ) :
    Integrable (fun ω => c ⬝ᵥ e ω) P ∧ ∫ ω, c ⬝ᵥ e ω ∂P = 0 := by
  have hi : ∀ i, Integrable (fun ω => c i * e ω i) P := fun i =>
    ((h2 i).integrable one_le_two).const_mul _
  simp only [dotProduct]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul, h0, mul_zero, sum_const_zero]

end Moments

open Matrix in
/-- Assume `Y_ij = μ + α_i + ε_ij` with `∑_i n_i α_i = 0` and uncorrelated errors of mean 0 and
variance `σ²`. Then `E[MSW] = σ²` and `E[MSB] = σ² + (1/(k - 1)) ∑_i n_i α_i²`.

In Lean: `1 < k < N`, each group has at least one unit, and the errors have finite second
moments. -/
@[book "thm:anova-expected-mean-squares"]
theorem anova_expected_mean_squares {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {m : Fin k → ℕ} {Y : Ω → (i : Fin k) → Fin (m i) → ℝ} {μ : ℝ}
    {α : Fin k → ℝ} {σ2 : ℝ} (hm : ∀ i, 0 < m i) (hk : 1 < k) (hN : k < anovaN m)
    (side : ∑ i, (m i : ℝ) * α i = 0)
    (h2 : ∀ t : (i : Fin k) × Fin (m i), MemLp (fun ω => Y ω t.1 t.2 - μ - α t.1) 2 P)
    (h0 : ∀ t : (i : Fin k) × Fin (m i), ∫ ω, (Y ω t.1 t.2 - μ - α t.1) ∂P = 0)
    (hc : ∀ t t' : (i : Fin k) × Fin (m i),
      ∫ ω, (Y ω t.1 t.2 - μ - α t.1) * (Y ω t'.1 t'.2 - μ - α t'.1) ∂P =
        if t = t' then σ2 else 0) :
    ∫ ω, anovaMsw (Y ω) ∂P = σ2 ∧
      ∫ ω, anovaMsb (Y ω) ∂P = σ2 + 1 / ((k : ℝ) - 1) * ∑ i, (m i : ℝ) * α i ^ 2 := by
  set e : Ω → (i : Fin k) × Fin (m i) → ℝ := fun ω t => Y ω t.1 t.2 - μ - α t.1 with he
  have hN0 : 0 < anovaN m := by omega
  have hNr : (0 : ℝ) < anovaN m := Nat.cast_pos.2 hN0
  have hNk : (0 : ℝ) < (anovaN m : ℝ) - k := sub_pos.2 (Nat.cast_lt.2 hN)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.2 (Nat.one_lt_cast.2 hk)
  have hY : ∀ ω i j, Y ω i j = μ + α i + 1 * e ω ⟨i, j⟩ := fun ω i j => by
    simp only [he]
    ring
  have hW : Integrable (fun ω => e ω ⬝ᵥ ((1 - anovaPT m) *ᵥ e ω)) P ∧
      ∫ ω, e ω ⬝ᵥ ((1 - anovaPT m) *ᵥ e ω) ∂P = σ2 * (1 - anovaPT m).trace :=
    anova_quad_integral h2 hc _
  have hB : Integrable (fun ω => e ω ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ e ω)) P ∧
      ∫ ω, e ω ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ e ω) ∂P = σ2 * (anovaPT m - anovaP0 m).trace :=
    anova_quad_integral h2 hc _
  have hD : Integrable (fun ω => anovaVec m (fun i => m i * α i) ⬝ᵥ e ω) P ∧
      ∫ ω, anovaVec m (fun i => m i * α i) ⬝ᵥ e ω ∂P = 0 :=
    anova_dot_integral h2 h0 _
  constructor
  · have h3 : ∀ ω, anovaMsw (Y ω) = e ω ⬝ᵥ ((1 - anovaPT m) *ᵥ e ω) / ((anovaN m : ℝ) - k) :=
      fun ω => by rw [anovaMsw, anova_ssw_err hm (hY ω), one_pow, one_mul]
    simp only [h3]
    rw [integral_div, hW.2, anovaW_trace hm hN.le, Nat.cast_sub hN.le,
      mul_div_cancel_right₀ _ hNk.ne']
  · have h3 : ∀ ω, anovaSsb (Y ω) = ∑ i, (m i : ℝ) * α i ^ 2 +
        2 * (anovaVec m (fun i => m i * α i) ⬝ᵥ e ω) +
          e ω ⬝ᵥ ((anovaPT m - anovaP0 m) *ᵥ e ω) := fun ω => by
      have h4 : anovaGrandMean (Y ω) = μ + anovaGrandMean (anovaCurry (e ω)) := by
        have h5 : ∑ i, (m i : ℝ) = anovaN m := by rw [anovaN, Nat.cast_sum]
        rw [anova_grand_eq hm, anova_grand_eq hm,
          sum_congr rfl fun i _ => by rw [anova_group_affine hm (hY ω) i, one_mul]]
        simp only [mul_add, sum_add_distrib, ← sum_mul, h5, side, add_zero]
        rw [add_div, mul_div_cancel_left₀ _ hNr.ne']
      rw [anova_ssb_quad hm hN0, anovaVec_dot, anovaSsb, anovaSsb, mul_sum, ← sum_add_distrib]
      have h6 : ∑ i, (m i : ℝ) * α i * anovaGrandMean (anovaCurry (e ω)) = 0 := by
        rw [← sum_mul, side, zero_mul]
      rw [← add_zero (∑ i, _), ← mul_zero (2 : ℝ), ← h6, mul_sum, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [anova_group_affine hm (hY ω) i, h4]
      ring
    simp only [anovaMsb, h3]
    have i1 : Integrable (fun _ : Ω => ∑ i, (m i : ℝ) * α i ^ 2) P := integrable_const _
    have i2 : Integrable (fun ω => 2 * (anovaVec m (fun i => m i * α i) ⬝ᵥ e ω)) P :=
      hD.1.const_mul 2
    have i3 : Integrable (fun ω => ∑ i, (m i : ℝ) * α i ^ 2 +
        2 * (anovaVec m (fun i => m i * α i) ⬝ᵥ e ω)) P := i1.add i2
    rw [integral_div, integral_add i3 hB.1, integral_add i1 i2, integral_const_mul, hD.2, hB.2,
      anovaB_trace hm hN0 (by omega), Nat.cast_sub hk.le, Nat.cast_one, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]
    field_simp
    ring

/-! ### Shifted projections -/

section Shift

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- For a projection `A` with `A m = 0`, the quadratic form of `m + s z` is `s² zᵀAz`. -/
theorem anova_quad_shift {A : Matrix ι ι ℝ} (hs : Aᵀ = A) (hi : A * A = A) {m : ι → ℝ}
    (hm : A *ᵥ m = 0) (s : ℝ) (z : ι → ℝ) :
    (m + s • z) ⬝ᵥ (A *ᵥ (m + s • z)) = s ^ 2 * (z ⬝ᵥ (A *ᵥ z)) := by
  rw [sdist_quad_eq hs hi, sdist_quad_eq hs hi, mulVec_add, hm, zero_add, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The `F` law for the vector `m + s Z` and two projections that vanish on `m`. -/
theorem anova_f_shift {Z : Ω → ι → ℝ} (hZ : SdistStd P Z) {A B : Matrix ι ι ℝ} (hsA : Aᵀ = A)
    (hiA : A * A = A) (hsB : Bᵀ = B) (hiB : B * B = B) (hAB : A * B = 0) {a b : ℕ}
    (ha : A.trace = a) (hb : B.trace = b) {Y : Ω → ι → ℝ} {m : ι → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hY : ∀ ω, Y ω = m + s • Z ω) (hA : A *ᵥ m = 0) (hB : B *ᵥ m = 0) :
    P.map (fun ω => Y ω ⬝ᵥ (A *ᵥ Y ω) / a / (Y ω ⬝ᵥ (B *ᵥ Y ω) / b)) = sdistF a b := by
  rw [← hZ.f_law hsA hiA hsB hiB hAB ha hb]
  congr 1
  funext ω
  rw [hY, anova_quad_shift hsA hiA hA, anova_quad_shift hsB hiB hB,
    anova_ratio (pow_ne_zero 2 hs)]

end Shift

/-! ### Nested models -/

section Nested

open Matrix

variable {N : ℕ}

/-- The residual sum of squares of the least squares fit of `y` in the subspace `V`, the least
value of `‖y - v‖²` for `v ∈ V`. -/
def anovaRss (V : Submodule ℝ (Fin N → ℝ)) (y : Fin N → ℝ) : ℝ :=
  sInf ((fun v => (y - v) ⬝ᵥ (y - v)) '' (V : Set (Fin N → ℝ)))

/-- Each subspace has a projection matrix. -/
theorem anova_proj (V : Submodule ℝ (Fin N → ℝ)) : ∃ A : Matrix (Fin N) (Fin N) ℝ, Aᵀ = A ∧
    A * A = A ∧ A.trace = Module.finrank ℝ V ∧ (∀ z, A *ᵥ z ∈ V) ∧ ∀ v ∈ V, A *ᵥ v = v := by
  let b := Module.finBasis ℝ V
  set X : Matrix (Fin N) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun i j => (b j : Fin N → ℝ) i with hXd
  have hX : ∀ c, X *ᵥ c = ((∑ j, c j • b j : V) : Fin N → ℝ) := fun c => by
    funext i
    rw [Submodule.coe_sum, Finset.sum_apply, mulVec, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hr : X.rank = Module.finrank ℝ V := by
    have h1 : LinearIndependent ℝ (Xᵀ).row :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    rw [← rank_transpose, h1.rank_matrix, Fintype.card_fin]
  have hu := ols_isUnit hr
  refine ⟨olsHat X, ols_hat_transpose, ols_hat_mul_self hu, ols_hat_trace hu, fun z => ?_,
    fun v hv => ?_⟩
  · rw [← ols_fitted_eq, olsFitted, hX]
    exact Subtype.property _
  · have h1 : X *ᵥ (b.repr ⟨v, hv⟩) = v := by
      rw [hX, b.sum_repr]
    rw [← h1, mulVec_mulVec, ols_hat_mul_X hu]

theorem anova_rss_eq {V : Submodule ℝ (Fin N → ℝ)} {A : Matrix (Fin N) (Fin N) ℝ} (hs : Aᵀ = A)
    (hi : A * A = A) (hV : ∀ z, A *ᵥ z ∈ V) (hv : ∀ v ∈ V, A *ᵥ v = v) (y : Fin N → ℝ) :
    anovaRss V y = y ⬝ᵥ ((1 - A) *ᵥ y) := by
  have hs' : (1 - A)ᵀ = 1 - A := by rw [transpose_sub, transpose_one, hs]
  have hi' : (1 - A) * (1 - A) = 1 - A := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  have h1 : ∀ v ∈ V, (y - v) ⬝ᵥ (y - v) =
      y ⬝ᵥ ((1 - A) *ᵥ y) + (A *ᵥ (y - v)) ⬝ᵥ (A *ᵥ (y - v)) := fun v h => by
    have h2 : (1 - A) *ᵥ (y - v) = (1 - A) *ᵥ y := by
      rw [mulVec_sub, sub_mulVec _ _ v, one_mulVec, hv v h, sub_self, sub_zero]
    rw [sdist_quad_eq hs' hi' y, ← h2, ← sdist_quad_eq hs' hi', ← sdist_quad_eq hs hi,
      ← dotProduct_add, ← add_mulVec, sub_add_cancel, one_mulVec]
  refine IsLeast.csInf_eq ⟨⟨A *ᵥ y, hV y, ?_⟩, ?_⟩
  · change (y - A *ᵥ y) ⬝ᵥ (y - A *ᵥ y) = _
    rw [h1 _ (hV y), mulVec_sub, mulVec_mulVec, hi, sub_self, dotProduct_zero, add_zero]
  · rintro _ ⟨v, h, rfl⟩
    change _ ≤ (y - v) ⬝ᵥ (y - v)
    rw [h1 v h]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_self_nonneg _)

/-- Let `Y ∼ N(μ, σ² I_N)`, and let `V_0 ⊂ V_1` be subspaces of `ℝ^N` of dimensions
`p_0 < p_1 < N`. Let `RSS_0` and `RSS_1` be the residual sums of squares of the least squares fits
in `V_0` and `V_1`. If `μ ∈ V_0`, then
`F = ((RSS_0 - RSS_1)/(p_1 - p_0)) / (RSS_1/(N - p_1)) ∼ F(p_1 - p_0, N - p_1)`.

In Lean: `RSS_V` is the least value of `‖Y - v‖²` for `v ∈ V`, and `σ² > 0`. -/
@[book "prop:anova-nested-models"]
theorem anova_nested_models {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Fin N → ℝ}
    {μ : Fin N → ℝ} {σ2 : ℝ} (hσ : 0 < σ2)
    (hY : SdistIsMvn P Y μ (σ2 • (1 : Matrix (Fin N) (Fin N) ℝ)))
    {V₀ V₁ : Submodule ℝ (Fin N → ℝ)} (hV : V₀ ≤ V₁)
    (h01 : Module.finrank ℝ V₀ < Module.finrank ℝ V₁) (h1N : Module.finrank ℝ V₁ < N)
    (hμ : μ ∈ V₀) :
    P.map (fun ω => (anovaRss V₀ (Y ω) - anovaRss V₁ (Y ω)) /
        (Module.finrank ℝ V₁ - Module.finrank ℝ V₀ : ℕ) /
        (anovaRss V₁ (Y ω) / (N - Module.finrank ℝ V₁ : ℕ))) =
      sdistF (Module.finrank ℝ V₁ - Module.finrank ℝ V₀) (N - Module.finrank ℝ V₁) := by
  obtain ⟨Z, hZ, hYZ⟩ := sdist_mvn_iso hσ hY
  obtain ⟨A, hAs, hAi, hAt, hAV, hAv⟩ := anova_proj V₀
  obtain ⟨B, hBs, hBi, hBt, hBV, hBv⟩ := anova_proj V₁
  have hBA : B * A = A := sdist_mat_ext fun z => by
    rw [← mulVec_mulVec, hBv _ (hV (hAV z))]
  have hAB : A * B = A := by
    have h := congrArg transpose hBA
    rwa [transpose_mul, hAs, hBs] at h
  have h1 : ∀ y, anovaRss V₀ y - anovaRss V₁ y = y ⬝ᵥ ((B - A) *ᵥ y) := fun y => by
    rw [anova_rss_eq hAs hAi hAV hAv, anova_rss_eq hBs hBi hBV hBv, ← dotProduct_sub,
      ← sub_mulVec, sub_sub_sub_cancel_left]
  simp only [h1]
  simp only [anova_rss_eq hBs hBi hBV hBv]
  refine anova_f_shift hZ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Real.sqrt_pos.2 hσ).ne' hYZ ?_ ?_
  · rw [transpose_sub, hAs, hBs]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBi, hBA, hAB, hAi, sub_self, sub_zero]
  · rw [transpose_sub, transpose_one, hBs]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hBi, sub_self, sub_zero]
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hBi, hAB, sub_self]
  · rw [trace_sub, hAt, hBt, Nat.cast_sub h01.le]
  · rw [trace_sub, trace_one, Fintype.card_fin, hBt, Nat.cast_sub h1N.le]
  · rw [sub_mulVec, hAv μ hμ, hBv μ (hV hμ), sub_self]
  · rw [sub_mulVec, one_mulVec, hBv μ (hV hμ), sub_self]

end Nested

/-! ### The two-way decomposition -/

section TwoWay

open Matrix
open scoped Kronecker

variable {a b n : ℕ}

/-- The cell mean `Ȳ_ij·`. -/
def anovaCellMean (y : Fin a → Fin b → Fin n → ℝ) (i : Fin a) (j : Fin b) : ℝ :=
  (∑ l, y i j l) / n

/-- The row mean `Ȳ_i··`. -/
def anovaRowMean (y : Fin a → Fin b → Fin n → ℝ) (i : Fin a) : ℝ :=
  (∑ j, ∑ l, y i j l) / (b * n)

/-- The column mean `Ȳ_·j·`. -/
def anovaColMean (y : Fin a → Fin b → Fin n → ℝ) (j : Fin b) : ℝ :=
  (∑ i, ∑ l, y i j l) / (a * n)

/-- The mean `Ȳ` of all the units of a two-way layout. -/
def anovaTwoMean (y : Fin a → Fin b → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ l, y i j l) / (a * b * n)

/-- The sum of squares `SSA = b n ∑_i (Ȳ_i·· - Ȳ)²`. -/
def anovaSsA (y : Fin a → Fin b → Fin n → ℝ) : ℝ :=
  b * n * ∑ i, (anovaRowMean y i - anovaTwoMean y) ^ 2

/-- The sum of squares `SSB = a n ∑_j (Ȳ_·j· - Ȳ)²`. -/
def anovaSsB (y : Fin a → Fin b → Fin n → ℝ) : ℝ :=
  a * n * ∑ j, (anovaColMean y j - anovaTwoMean y) ^ 2

/-- The sum of squares `SSAB = n ∑_{i,j} (Ȳ_ij· - Ȳ_i·· - Ȳ_·j· + Ȳ)²`. -/
def anovaSsAB (y : Fin a → Fin b → Fin n → ℝ) : ℝ :=
  n * ∑ i, ∑ j, (anovaCellMean y i j - anovaRowMean y i - anovaColMean y j + anovaTwoMean y) ^ 2

/-- The sum of squares `SSE = ∑_{i,j,l} (Y_ijl - Ȳ_ij·)²`. -/
def anovaSsE (y : Fin a → Fin b → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, (y i j l - anovaCellMean y i j) ^ 2

/-- The total sum of squares `SST = ∑_{i,j,l} (Y_ijl - Ȳ)²`. -/
def anovaSsT (y : Fin a → Fin b → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, (y i j l - anovaTwoMean y) ^ 2

/-- The matrix that replaces each entry of a vector by the mean of the entries. -/
def anovaJ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (n : ℝ)⁻¹

theorem anovaJ_transpose : (anovaJ n)ᵀ = anovaJ n := rfl

theorem anovaJ_sum (x : Fin n) (f : Fin n → ℝ) : ∑ x', anovaJ n x x' * f x' = (∑ x', f x') / n := by
  simp only [anovaJ, of_apply, ← mul_sum]
  exact inv_mul_eq_div _ _

theorem anovaJ_mul_self (hn : 0 < n) : anovaJ n * anovaJ n = anovaJ n := by
  ext x y
  rw [Matrix.mul_apply, anovaJ_sum]
  simp only [anovaJ, of_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')

theorem anovaJ_trace (hn : 0 < n) : (anovaJ n).trace = 1 := by
  simp only [Matrix.trace, diag_apply, anovaJ, of_apply, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')

/-- The matrix `I - J` that takes a vector to its deviations from the mean. -/
def anovaI (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1 - anovaJ n

theorem anovaI_transpose : (anovaI n)ᵀ = anovaI n := by
  rw [anovaI, transpose_sub, transpose_one, anovaJ_transpose]

theorem anovaI_sum (x : Fin n) (f : Fin n → ℝ) :
    ∑ x', anovaI n x x' * f x' = f x - (∑ x', f x') / n := by
  simp only [anovaI, Matrix.sub_apply, sub_mul, sum_sub_distrib, anovaJ_sum, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem anovaOne_sum (x : Fin n) (f : Fin n → ℝ) :
    ∑ x', (1 : Matrix (Fin n) (Fin n) ℝ) x x' * f x' = f x := by
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem anovaI_mul_self (hn : 0 < n) : anovaI n * anovaI n = anovaI n := by
  rw [anovaI, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, anovaJ_mul_self hn,
    sub_self, sub_zero]

theorem anovaJ_mul_I (hn : 0 < n) : anovaJ n * anovaI n = 0 := by
  rw [anovaI, Matrix.mul_sub, Matrix.mul_one, anovaJ_mul_self hn, sub_self]

theorem anovaI_trace (hn : 0 < n) : (anovaI n).trace = (n - 1 : ℕ) := by
  rw [anovaI, trace_sub, trace_one, Fintype.card_fin, anovaJ_trace hn, Nat.cast_sub hn,
    Nat.cast_one]

/-- The operator that acts by `A`, `B` and `C` on the three indices. -/
def anovaK (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin a × Fin b × Fin n) (Fin a × Fin b × Fin n) ℝ :=
  A ⊗ₖ (B ⊗ₖ C)

theorem anovaK_mulVec (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin a × Fin b × Fin n → ℝ) (t : Fin a × Fin b × Fin n) :
    (anovaK A B C *ᵥ z) t =
      ∑ i, A t.1 i * ∑ j, B t.2.1 j * ∑ l, C t.2.2 l * z (i, j, l) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, anovaK, kroneckerMap_apply, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem anovaK_mul (A A' : Matrix (Fin a) (Fin a) ℝ) (B B' : Matrix (Fin b) (Fin b) ℝ)
    (C C' : Matrix (Fin n) (Fin n) ℝ) :
    anovaK A B C * anovaK A' B' C' = anovaK (A * A') (B * B') (C * C') := by
  rw [anovaK, anovaK, anovaK, mul_kronecker_mul, mul_kronecker_mul]

theorem anovaK_transpose {A : Matrix (Fin a) (Fin a) ℝ} {B : Matrix (Fin b) (Fin b) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) (hC : Cᵀ = C) :
    (anovaK A B C)ᵀ = anovaK A B C := by
  ext s t
  simp only [anovaK, transpose_apply, kroneckerMap_apply]
  rw [← transpose_apply A, ← transpose_apply B, ← transpose_apply C, hA, hB, hC]

theorem anovaK_trace (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    (anovaK A B C).trace = A.trace * (B.trace * C.trace) := by
  rw [anovaK, trace_kronecker, trace_kronecker]

/-- The data of a two-way layout as a vector. -/
def anovaTwoVec (y : Fin a → Fin b → Fin n → ℝ) : Fin a × Fin b × Fin n → ℝ :=
  fun t => y t.1 t.2.1 t.2.2

theorem anova_row_eq (y : Fin a → Fin b → Fin n → ℝ) (i : Fin a) :
    (∑ j, (∑ l, y i j l) / (n : ℝ)) / b = anovaRowMean y i := by
  rw [anovaRowMean, ← sum_div, div_div, mul_comm (n : ℝ)]

theorem anova_col_eq (y : Fin a → Fin b → Fin n → ℝ) (j : Fin b) :
    (∑ i, (∑ l, y i j l) / (n : ℝ)) / a = anovaColMean y j := by
  rw [anovaColMean, ← sum_div, div_div, mul_comm (n : ℝ)]

theorem anova_two_eq (y : Fin a → Fin b → Fin n → ℝ) :
    (∑ i, anovaRowMean y i) / a = anovaTwoMean y := by
  simp only [anovaRowMean, anovaTwoMean, ← sum_div]
  rw [div_div]
  congr 1
  ring

theorem anova_sum_split (f : Fin a × Fin b × Fin n → ℝ) :
    ∑ t, f t = ∑ i, ∑ j, ∑ l, f (i, j, l) := by
  simp only [Fintype.sum_prod_type]

variable (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
include ha hb hn

theorem anova_ssa_quad (y : Fin a → Fin b → Fin n → ℝ) : anovaSsA y =
    anovaTwoVec y ⬝ᵥ (anovaK (anovaI a) (anovaJ b) (anovaJ n) *ᵥ anovaTwoVec y) := by
  rw [sdist_quad_eq (anovaK_transpose anovaI_transpose anovaJ_transpose anovaJ_transpose)
    (by rw [anovaK_mul, anovaI_mul_self ha, anovaJ_mul_self hb, anovaJ_mul_self hn]), dotProduct,
    anova_sum_split]
  simp only [anovaK_mulVec, anovaI_sum, anovaJ_sum, anovaTwoVec, anova_row_eq, anova_two_eq,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [anovaSsA, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem anova_ssb_two_quad (y : Fin a → Fin b → Fin n → ℝ) : anovaSsB y =
    anovaTwoVec y ⬝ᵥ (anovaK (anovaJ a) (anovaI b) (anovaJ n) *ᵥ anovaTwoVec y) := by
  rw [sdist_quad_eq (anovaK_transpose anovaJ_transpose anovaI_transpose anovaJ_transpose)
    (by rw [anovaK_mul, anovaJ_mul_self ha, anovaI_mul_self hb, anovaJ_mul_self hn]), dotProduct,
    anova_sum_split]
  simp only [anovaK_mulVec, anovaI_sum, anovaJ_sum, anovaTwoVec, anova_row_eq, sum_sub_distrib,
    sub_div, anova_col_eq, anova_two_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [anovaSsB, ← mul_sum]
  simp only [sq]
  ring

theorem anova_ssab_quad (y : Fin a → Fin b → Fin n → ℝ) : anovaSsAB y =
    anovaTwoVec y ⬝ᵥ (anovaK (anovaI a) (anovaI b) (anovaJ n) *ᵥ anovaTwoVec y) := by
  rw [sdist_quad_eq (anovaK_transpose anovaI_transpose anovaI_transpose anovaJ_transpose)
    (by rw [anovaK_mul, anovaI_mul_self ha, anovaI_mul_self hb, anovaJ_mul_self hn]), dotProduct,
    anova_sum_split]
  simp only [anovaK_mulVec, anovaI_sum, anovaJ_sum, anovaTwoVec, anova_row_eq, sum_sub_distrib,
    sub_div, anova_col_eq, anova_two_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [anovaSsAB, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [anovaCellMean]
  ring

omit ha hb in
theorem anova_sse_quad (y : Fin a → Fin b → Fin n → ℝ) : anovaSsE y =
    anovaTwoVec y ⬝ᵥ (anovaK (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ)
      (anovaI n) *ᵥ anovaTwoVec y) := by
  rw [sdist_quad_eq (anovaK_transpose transpose_one transpose_one anovaI_transpose)
    (by rw [anovaK_mul, Matrix.one_mul, Matrix.one_mul, anovaI_mul_self hn]), dotProduct,
    anova_sum_split]
  simp only [anovaK_mulVec, anovaI_sum, anovaOne_sum, anovaTwoVec]
  rw [anovaSsE]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by
    rw [anovaCellMean, sq]

theorem anova_sst_quad (y : Fin a → Fin b → Fin n → ℝ) : anovaSsT y =
    anovaTwoVec y ⬝ᵥ ((1 - anovaK (anovaJ a) (anovaJ b) (anovaJ n)) *ᵥ anovaTwoVec y) := by
  have h1 := anovaK_transpose (anovaJ_transpose (n := a)) (anovaJ_transpose (n := b))
    (anovaJ_transpose (n := n))
  have h2 : anovaK (anovaJ a) (anovaJ b) (anovaJ n) * anovaK (anovaJ a) (anovaJ b) (anovaJ n) =
      anovaK (anovaJ a) (anovaJ b) (anovaJ n) := by
    rw [anovaK_mul, anovaJ_mul_self ha, anovaJ_mul_self hb, anovaJ_mul_self hn]
  rw [sdist_quad_eq (by rw [transpose_sub, transpose_one, h1])
    (by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h2, sub_self,
      sub_zero]), dotProduct, anova_sum_split]
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, anovaK_mulVec, anovaJ_sum, anovaTwoVec,
    anova_row_eq, anova_two_eq]
  rw [anovaSsT]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => sq _

/-- In a balanced design, `SST = SSA + SSB + SSAB + SSE`. If all the `α_i` are 0, then
`(SSA/(a - 1)) / (SSE/(ab(n - 1))) ∼ F(a - 1, ab(n - 1))`. The same holds for `B` with `b - 1`
and for the interaction with `(a - 1)(b - 1)` degrees of freedom.

In Lean: the first sentence, for all data with at least one unit in each cell. -/
@[book "thm:anova-two-way-decomposition"]
theorem anova_two_way_decomposition (y : Fin a → Fin b → Fin n → ℝ) :
    anovaSsT y = anovaSsA y + anovaSsB y + anovaSsAB y + anovaSsE y := by
  rw [anova_sst_quad ha hb hn, anova_ssa_quad ha hb hn, anova_ssb_two_quad ha hb hn,
    anova_ssab_quad ha hb hn, anova_sse_quad hn]
  simp only [← dotProduct_add, ← add_mulVec]
  congr 2
  have h1 : (1 : Matrix (Fin a × Fin b × Fin n) (Fin a × Fin b × Fin n) ℝ) = anovaK 1 1 1 := by
    rw [anovaK, one_kronecker_one, one_kronecker_one]
  rw [h1]
  ext s t
  simp only [anovaK, anovaI, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
  ring

/-- In a balanced design, `SST = SSA + SSB + SSAB + SSE`. If all the `α_i` are 0, then
`(SSA/(a - 1)) / (SSE/(ab(n - 1))) ∼ F(a - 1, ab(n - 1))`. The same holds for `B` with `b - 1`
and for the interaction with `(a - 1)(b - 1)` degrees of freedom.

In Lean: the three laws, with at least one unit in each cell. -/
@[book "thm:anova-two-way-decomposition"]
theorem anova_two_way_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Fin a → Fin b → Fin n → ℝ} {μ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ}
    {γ : Fin a → Fin b → ℝ} {σ2 : ℝ≥0} (h : AnovaTwoWay P Y μ α β γ σ2) :
    ((∀ i, α i = 0) → P.map (fun ω => anovaSsA (Y ω) / (a - 1 : ℕ) /
      (anovaSsE (Y ω) / (a * b * (n - 1) : ℕ))) = sdistF (a - 1) (a * b * (n - 1))) ∧
    ((∀ j, β j = 0) → P.map (fun ω => anovaSsB (Y ω) / (b - 1 : ℕ) /
      (anovaSsE (Y ω) / (a * b * (n - 1) : ℕ))) = sdistF (b - 1) (a * b * (n - 1))) ∧
    ((∀ i j, γ i j = 0) → P.map (fun ω => anovaSsAB (Y ω) / ((a - 1) * (b - 1) : ℕ) /
      (anovaSsE (Y ω) / (a * b * (n - 1) : ℕ))) =
        sdistF ((a - 1) * (b - 1)) (a * b * (n - 1))) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set M : Fin a → Fin b → ℝ := fun i j => μ + α i + β j + γ i j with hM
  have hσ : NNReal.sqrt σ2 ≠ 0 := by
    rw [Ne, NNReal.sqrt_eq_zero]
    exact h.pos.ne'
  have hs : √(σ2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 h.pos)).ne'
  have hZ := sdist_std_of_iIndep (m := fun _ => 0) h.indep
    (fun t => sdist_aemeas_of_law h.pos.ne' (h.law t.1 t.2.1 t.2.2)) hσ
    (fun t => by rw [NNReal.sq_sqrt, h.law])
  have hY : ∀ ω, anovaTwoVec (Y ω) = anovaTwoVec (fun i j (_ : Fin n) => M i j) +
      √(σ2 : ℝ) • fun t : Fin a × Fin b × Fin n =>
        (Y ω t.1 t.2.1 t.2.2 - (μ + α t.1 + β t.2.1 + γ t.1 t.2.1) - 0) /
          ((NNReal.sqrt σ2 : ℝ≥0) : ℝ) := fun ω => by
    funext t
    have h1 : ((NNReal.sqrt σ2 : ℝ≥0) : ℝ) = √(σ2 : ℝ) := Real.coe_sqrt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, sub_zero, anovaTwoVec]
    rw [mul_div_cancel₀ _ hs]
    ring
  -- the means of the cells
  have hmean : ∀ {q : ℕ}, (q : ℝ) ≠ 0 → ∀ x : ℝ, (∑ _i : Fin q, x) / (q : ℝ) = x := by
    intro q hq x
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hq]
  have hr : ∀ i, (∑ j, M i j) / (b : ℝ) = μ + α i := fun i => by
    simp only [hM, sum_add_distrib, h.sum_β, h.sum_γ_right, add_zero]
    rw [add_div, hmean hb0, hmean hb0]
  have hcol : ∀ j, (∑ i, (β j + γ i j)) / (a : ℝ) = β j := fun j => by
    rw [sum_add_distrib, h.sum_γ_left, add_zero, hmean ha0]
  have hd : ∀ i j, M i j - (μ + α i) = β j + γ i j := fun i j => by
    simp only [hM]
    ring
  have hE : anovaK (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) (anovaI n) *ᵥ
      anovaTwoVec (fun i j (_ : Fin n) => M i j) = 0 := by
    funext t
    simp only [anovaK_mulVec, anovaI_sum, anovaOne_sum, anovaTwoVec, hmean hn0, sub_self,
      Pi.zero_apply]
  have tE : (anovaK (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ)
      (anovaI n)).trace = (a * b * (n - 1) : ℕ) := by
    rw [anovaK_trace, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, anovaI_trace hn]
    push_cast
    ring
  have sE := anovaK_transpose (transpose_one (n := Fin a) (α := ℝ))
    (transpose_one (n := Fin b) (α := ℝ)) (anovaI_transpose (n := n))
  have iE : anovaK (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) (anovaI n) *
      anovaK 1 1 (anovaI n) = anovaK 1 1 (anovaI n) := by
    rw [anovaK_mul, Matrix.one_mul, Matrix.one_mul, anovaI_mul_self hn]
  have oE : ∀ (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ),
      anovaK A B (anovaJ n) * anovaK 1 1 (anovaI n) = 0 := fun A B => by
    rw [anovaK_mul, anovaJ_mul_I hn, anovaK, kronecker_zero, kronecker_zero]
  simp only [anova_ssa_quad ha hb hn, anova_ssb_two_quad ha hb hn, anova_ssab_quad ha hb hn,
    anova_sse_quad hn]
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · refine anova_f_shift hZ
      (anovaK_transpose anovaI_transpose anovaJ_transpose anovaJ_transpose) ?_ sE iE (oE _ _) ?_
      tE hs hY ?_ hE
    · rw [anovaK_mul, anovaI_mul_self ha, anovaJ_mul_self hb, anovaJ_mul_self hn]
    · rw [anovaK_trace, anovaI_trace ha, anovaJ_trace hb, anovaJ_trace hn, mul_one, mul_one]
    · funext t
      simp only [anovaK_mulVec, anovaI_sum, anovaJ_sum, anovaTwoVec, hmean hn0, hr, h0, add_zero,
        hmean ha0, sub_self, Pi.zero_apply]
  · refine anova_f_shift hZ
      (anovaK_transpose anovaJ_transpose anovaI_transpose anovaJ_transpose) ?_ sE iE (oE _ _) ?_
      tE hs hY ?_ hE
    · rw [anovaK_mul, anovaJ_mul_self ha, anovaI_mul_self hb, anovaJ_mul_self hn]
    · rw [anovaK_trace, anovaJ_trace ha, anovaI_trace hb, anovaJ_trace hn, mul_one, one_mul]
    · have hc0 : ∀ j, (∑ i, (β j + γ i j)) / (a : ℝ) = 0 := fun j => (hcol j).trans (h0 j)
      funext t
      simp only [anovaK_mulVec, anovaI_sum, anovaJ_sum, anovaTwoVec, hmean hn0, hr, hd, hc0,
        Pi.zero_apply]
  · refine anova_f_shift hZ
      (anovaK_transpose anovaI_transpose anovaI_transpose anovaJ_transpose) ?_ sE iE (oE _ _) ?_
      tE hs hY ?_ hE
    · rw [anovaK_mul, anovaI_mul_self ha, anovaI_mul_self hb, anovaJ_mul_self hn]
    · rw [anovaK_trace, anovaI_trace ha, anovaI_trace hb, anovaJ_trace hn, mul_one, Nat.cast_mul]
    · funext t
      simp only [anovaK_mulVec, anovaI_sum, anovaJ_sum, anovaTwoVec, hmean hn0, hr, hd, h0,
        add_zero, hmean ha0, sub_self, Pi.zero_apply]

end TwoWay

/-! ### Pairs as blocks -/

section Blocks

variable {k b : ℕ}

/-- The sum of squares of the treatments of a block design,
`SS_tr = b ∑_i (Ȳ_i· - Ȳ)²`. -/
def anovaBlockSsTr (y : Fin k → Fin b → ℝ) : ℝ :=
  b * ∑ i, ((∑ j, y i j) / b - (∑ i', ∑ j, y i' j) / (k * b)) ^ 2

/-- The error sum of squares of a block design,
`SSE = ∑_{i,j} (Y_ij - Ȳ_i· - Ȳ_·j + Ȳ)²`. -/
def anovaBlockSse (y : Fin k → Fin b → ℝ) : ℝ :=
  ∑ i, ∑ j, (y i j - (∑ j', y i j') / b - (∑ i', y i' j) / k +
    (∑ i', ∑ j', y i' j') / (k * b)) ^ 2

/-- The `F` statistic of a block design,
`F = (SS_tr/(k - 1)) / (SSE/((k - 1)(b - 1)))`. -/
def anovaBlockF (y : Fin k → Fin b → ℝ) : ℝ :=
  anovaBlockSsTr y / ((k : ℝ) - 1) / (anovaBlockSse y / (((k : ℝ) - 1) * ((b : ℝ) - 1)))

/-- For `k = 2` treatments in `b` blocks, let `d_j = Y_1j - Y_2j`, with mean `d̄` and variance
`s_d²`. Then the block `F` statistic is the square of the paired `t` statistic:
`F = (d̄ / (s_d/√b))²`.

In Lean: `b ≥ 2`. -/
@[book "prop:anova-paired-as-block"]
theorem anova_paired_as_block (hb : 2 ≤ b) (y : Fin 2 → Fin b → ℝ) :
    anovaBlockF y = (descMean (fun j => y 0 j - y 1 j) /
      (descSampleSd (fun j => y 0 j - y 1 j) / √(b : ℝ))) ^ 2 := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := sub_pos.2 (Nat.one_lt_cast.2 (by omega))
  set d : Fin b → ℝ := fun j => y 0 j - y 1 j with hd
  have hm : descMean d = (∑ j, y 0 j) / b - (∑ j, y 1 j) / b := by
    rw [descMean, hd, sum_sub_distrib, sub_div]
  have hv : 0 ≤ descSampleVar d := div_nonneg (sum_nonneg fun j _ => sq_nonneg _) hb1.le
  have hvs : ∑ j, (d j - descMean d) ^ 2 = ((b : ℝ) - 1) * descSampleVar d := by
    rw [descSampleVar, mul_div_cancel₀ _ hb1.ne']
  have h1 : anovaBlockSsTr y = b * descMean d ^ 2 / 2 := by
    rw [anovaBlockSsTr, hm]
    simp only [Fin.sum_univ_two, Nat.cast_ofNat]
    field_simp
    ring
  have h2 : anovaBlockSse y = ((b : ℝ) - 1) * descSampleVar d / 2 := by
    rw [← hvs, sum_div, anovaBlockSse, Fin.sum_univ_two, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hm, hd]
    simp only [Fin.sum_univ_two, Nat.cast_ofNat]
    field_simp
    ring
  have h3 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [anovaBlockF, h1, h2, h3, descSampleSd, div_pow, div_pow, Real.sq_sqrt hv,
    Real.sq_sqrt hb0.le, div_one, one_mul]
  rcases hv.eq_or_lt with h4 | h4
  · rw [← h4]
    simp
  · field_simp

end Blocks

end

end Math3.P2
