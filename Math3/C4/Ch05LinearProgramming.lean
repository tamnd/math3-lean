/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Sion
import Math3.C4.Ch01ConvexSets
import Math3.C4.Ch04LagrangeDuality
import Math3.Core

/-!
# C4 Chapter 5: Linear programming and the simplex method

This module states and proves results of Chapter 5 of the volume C4.

* Linear programs, the transportation problem and the standard form.
* Bases, basic solutions, basic feasible solutions, reduced costs and the simplex tableau.
* The cost in terms of the nonbasic variables, the test of optimality and unboundedness.
* Degenerate basic feasible solutions and Bland's rule.
* The dual of a linear program and weak duality.
* Matrix games and the minimax theorem.

Not stated here: the link between basic feasible solutions and extreme points, finitely
generated cones and the theorem of Minkowski and Weyl, the fundamental theorem of linear
programming, the ratio test and the pivot step, the simplex method and the claims about its
runs (finiteness, the cycles of Beale, Bland's theorem, the first phase, the two phases, the
three outcomes and the examples of Klee and Minty), the duality theorem with complementary
slackness, the four cases and the shadow prices, the routine for matrix games, the dual of the
transportation problem, and the revised simplex method.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Lpsx

open Set
open scoped Matrix

section General

/-- The three kinds of linear constraints: `≤`, `≥` and `=`. -/
inductive Rel
  | le
  | ge
  | eq

/-- The constraint `u R v` for the kind `R`. -/
def Rel.Holds : Rel → ℝ → ℝ → Prop
  | .le, u, v => u ≤ v
  | .ge, u, v => v ≤ u
  | .eq, u, v => u = v

/-- **Definition (linear program).** A linear program is a problem of the form "minimize (or
maximize) `⟨c, x⟩` subject to `⟨a_i, x⟩ ≤ b_i` (`i ∈ I`), `⟨a_i, x⟩ ≥ b_i` (`i ∈ J`),
`⟨a_i, x⟩ = b_i` (`i ∈ E`)", with `x ∈ ℝ^n` and a cost vector `c ∈ ℝ^n`. The finitely many
constraints are given by the vectors `a_i ∈ ℝ^n`, the numbers `b_i` and three disjoint finite
sets `I`, `J`, `E` of indices.

In Lean: the `k` constraints are indexed by `Fin k`, and the kind of each constraint says to
which of the three sets its index belongs, so the three sets are disjoint. -/
@[book "def:lpsx-linear-program"]
structure LinearProgram (n k : ℕ) where
  /-- The cost vector. -/
  c : Fin n → ℝ
  /-- The vectors of the constraints. -/
  a : Fin k → Fin n → ℝ
  /-- The right sides of the constraints. -/
  b : Fin k → ℝ
  /-- The kind of each constraint. -/
  rel : Fin k → Rel

/-- The feasible set of a linear program. -/
@[book "def:lpsx-linear-program"]
def LinearProgram.feasible {n k : ℕ} (L : LinearProgram n k) : Set (Fin n → ℝ) :=
  {x | ∀ i, (L.rel i).Holds (L.a i ⬝ᵥ x) (L.b i)}

/-- **Definition (transportation problem).** Let `s_1, …, s_p ≥ 0` be the supplies and
`d_1, …, d_q ≥ 0` the demands, with `∑ s_i = ∑ d_j`, and let `c_ij` be the unit costs. The
transportation problem is "minimize `∑_{i,j} c_ij x_ij` subject to `∑_j x_ij = s_i`,
`∑_i x_ij = d_j` and `x ≥ 0`".

In Lean: the feasible set; the cost is `transportCost`. -/
@[book "def:lpsx-transportation"]
def transportFeasible {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    Set (Matrix (Fin p) (Fin q) ℝ) :=
  {x | (∀ i, ∑ j, x i j = s i) ∧ (∀ j, ∑ i, x i j = d j) ∧ ∀ i j, 0 ≤ x i j}

/-- The cost `∑_{i,j} c_ij x_ij` of the transportation problem. -/
@[book "def:lpsx-transportation"]
def transportCost {p q : ℕ} (c x : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * x i j

end General

section Standard

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)

/-- **Definition (standard form).** The standard form of a linear program is the problem
"minimize `⟨c, x⟩` subject to `Ax = b`, `x ≥ 0`", with an `m × n` matrix `A`, `b ∈ ℝ^m` and
`c ∈ ℝ^n`. Its feasible set is `P = {x ∈ ℝ^n : Ax = b, x ≥ 0}`. -/
@[book "def:lpsx-standard-form"]
def stdFeasible : Set (Fin n → ℝ) :=
  {x | A *ᵥ x = b ∧ ∀ j, 0 ≤ x j}

/-- An optimal point of the standard form: a feasible point of least cost. -/
@[book "def:lpsx-standard-form"]
def IsStdOptimal (x : Fin n → ℝ) : Prop :=
  x ∈ stdFeasible A b ∧ ∀ x' ∈ stdFeasible A b, c ⬝ᵥ x ≤ c ⬝ᵥ x'

/-- The value `p*` of the standard form, in `EReal`. -/
@[book "def:lpsx-standard-form"]
noncomputable def primalVal : EReal :=
  ⨅ x ∈ stdFeasible A b, ((c ⬝ᵥ x : ℝ) : EReal)

/-- **Definition (basis and basic solution), the basis.** A basis of `A` is a list `B` of `m`
column indices for which `A_B` is invertible.

In Lean: an injective map `Fin m → Fin n` whose submatrix has a unit determinant. -/
@[book "def:lpsx-basic-solution"]
structure LpBasis where
  /-- The list of the basic columns. -/
  idx : Fin m → Fin n
  /-- The basic columns are distinct. -/
  inj : Function.Injective idx
  /-- The matrix `A_B` is invertible. -/
  isUnit : IsUnit (A.submatrix id idx).det

variable {A}

/-- The matrix `A_B` of the basic columns. -/
def LpBasis.mat (B : LpBasis A) : Matrix (Fin m) (Fin m) ℝ :=
  A.submatrix id B.idx

/-- The basic part `x_B = A_B⁻¹ b` of the basic solution. -/
noncomputable def LpBasis.part (B : LpBasis A) (b : Fin m → ℝ) : Fin m → ℝ :=
  B.mat⁻¹ *ᵥ b

/-- **Definition (basis and basic solution).** The basic solution of the basis `B` is the point
`x` with `x_B = A_B⁻¹ b` and `x_j = 0` for `j ∈ N`. -/
@[book "def:lpsx-basic-solution"]
noncomputable def LpBasis.sol (B : LpBasis A) (b : Fin m → ℝ) : Fin n → ℝ :=
  Function.extend B.idx (B.part b) 0

theorem LpBasis.sol_basic (B : LpBasis A) (k : Fin m) : B.sol b (B.idx k) = B.part b k :=
  B.inj.extend_apply _ _ k

theorem LpBasis.sol_nonbasic (B : LpBasis A) {j : Fin n} (hj : ∀ k, B.idx k ≠ j) :
    B.sol b j = 0 := by
  unfold LpBasis.sol
  rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj k hk, Pi.zero_apply]

/-- A vector `w` paired with a vector that lives on the basic columns. -/
theorem LpBasis.dot_extend (B : LpBasis A) (w : Fin n → ℝ) (v : Fin m → ℝ) :
    w ⬝ᵥ Function.extend B.idx v 0 = (w ∘ B.idx) ⬝ᵥ v := by
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image B.idx)) ?_,
    Finset.sum_image B.inj.injOn]
  · simp only [Function.comp_apply, B.inj.extend_apply]
  · intro j _ hj
    rw [Function.extend_apply' _ _ _ (by simpa using hj), Pi.zero_apply, mul_zero]

theorem LpBasis.mulVec_extend (B : LpBasis A) (v : Fin m → ℝ) :
    A *ᵥ Function.extend B.idx v 0 = B.mat *ᵥ v := by
  ext i
  exact B.dot_extend (fun j => A i j) v

theorem LpBasis.mat_mul_inv (B : LpBasis A) : B.mat * B.mat⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ B.isUnit

theorem LpBasis.inv_mul_mat (B : LpBasis A) : B.mat⁻¹ * B.mat = 1 :=
  Matrix.nonsing_inv_mul _ B.isUnit

/-- The basic solution solves `Ax = b`. -/
theorem LpBasis.mulVec_sol (B : LpBasis A) : A *ᵥ B.sol b = b := by
  rw [LpBasis.sol, B.mulVec_extend, LpBasis.part, Matrix.mulVec_mulVec, B.mat_mul_inv,
    Matrix.one_mulVec]

/-- **Definition (basic feasible solution).** A basic solution with `x_B ≥ 0` is a basic
feasible solution, and then `B` is a feasible basis. -/
@[book "def:lpsx-basic-feasible"]
def LpBasis.IsFeasible (B : LpBasis A) (b : Fin m → ℝ) : Prop :=
  ∀ k, 0 ≤ B.part b k

theorem LpBasis.sol_nonneg (B : LpBasis A) (hB : B.IsFeasible b) (j : Fin n) :
    0 ≤ B.sol b j := by
  by_cases h : ∃ k, B.idx k = j
  · obtain ⟨k, rfl⟩ := h
    rw [B.sol_basic]
    exact hB k
  · rw [B.sol_nonbasic b fun k hk => h ⟨k, hk⟩]

/-- A basic feasible solution lies in the feasible set `P`. -/
theorem LpBasis.sol_mem (B : LpBasis A) (hB : B.IsFeasible b) : B.sol b ∈ stdFeasible A b :=
  ⟨B.mulVec_sol b, B.sol_nonneg b hB⟩

/-- **Definition (reduced cost), the simplex multipliers.** Let `B` be a basis, and let
`y ∈ ℝ^m` solve `A_Bᵀ y = c_B`. The numbers `y_i` are the simplex multipliers of `B`.

In Lean: `y = c_B A_B⁻¹`, as a row vector; `mult_vecMul` says that it solves the system. -/
@[book "def:lpsx-reduced-cost"]
noncomputable def LpBasis.mult (B : LpBasis A) (c : Fin n → ℝ) : Fin m → ℝ :=
  (c ∘ B.idx) ᵥ* B.mat⁻¹

theorem LpBasis.mult_vecMul (B : LpBasis A) : B.mult c ᵥ* B.mat = c ∘ B.idx := by
  rw [LpBasis.mult, Matrix.vecMul_vecMul, B.inv_mul_mat, Matrix.vecMul_one]

/-- **Definition (reduced cost).** The reduced cost of the column `j` is
`c̄_j = c_j - ⟨y, A_j⟩ = c_j - ⟨c_B, A_B⁻¹ A_j⟩`. -/
@[book "def:lpsx-reduced-cost"]
noncomputable def LpBasis.redCost (B : LpBasis A) (c : Fin n → ℝ) : Fin n → ℝ :=
  c - B.mult c ᵥ* A

/-- The reduced cost of a basic column is `0`. -/
theorem LpBasis.redCost_basic (B : LpBasis A) (k : Fin m) : B.redCost c (B.idx k) = 0 := by
  have h : (B.mult c ᵥ* A) (B.idx k) = (B.mult c ᵥ* B.mat) k := rfl
  rw [LpBasis.redCost, Pi.sub_apply, h, B.mult_vecMul, Function.comp_apply, sub_self]

/-- The reduced costs paired with a vector that lives on the basic columns give `0`. -/
theorem LpBasis.redCost_dot_extend (B : LpBasis A) (v : Fin m → ℝ) :
    B.redCost c ⬝ᵥ Function.extend B.idx v 0 = 0 := by
  rw [B.dot_extend]
  have h : B.redCost c ∘ B.idx = 0 := funext fun k => B.redCost_basic c k
  rw [h, zero_dotProduct]

theorem LpBasis.redCost_dot_sol (B : LpBasis A) : B.redCost c ⬝ᵥ B.sol b = 0 :=
  B.redCost_dot_extend c _

/-- **Proposition (the cost in terms of the nonbasic variables), with all the columns.** Let
`x` be the basic solution of `B`. For every `x'` with `Ax' = b`,
`⟨c, x'⟩ = ⟨c, x⟩ + ⟨c̄, x'⟩`. -/
@[book "prop:lpsx-cost-identity"]
theorem LpBasis.cost_eq (B : LpBasis A) {x' : Fin n → ℝ} (hx' : A *ᵥ x' = b) :
    c ⬝ᵥ x' = c ⬝ᵥ B.sol b + B.redCost c ⬝ᵥ x' := by
  have h1 : c ⬝ᵥ B.sol b = (c ∘ B.idx) ⬝ᵥ B.part b := B.dot_extend c _
  have h2 : (B.mult c ᵥ* A) ⬝ᵥ x' = (c ∘ B.idx) ⬝ᵥ B.part b := by
    rw [← Matrix.dotProduct_mulVec, hx', LpBasis.mult, LpBasis.part, Matrix.dotProduct_mulVec]
  rw [LpBasis.redCost, sub_dotProduct, h1, h2]
  ring

/-- **Proposition (the cost in terms of the nonbasic variables).** Let `x` be the basic
solution of `B`. For every `x'` with `Ax' = b`, `⟨c, x'⟩ = ⟨c, x⟩ + ∑_{j ∈ N} c̄_j x'_j`. -/
@[book "prop:lpsx-cost-identity"]
theorem LpBasis.cost_identity (B : LpBasis A) {x' : Fin n → ℝ} (hx' : A *ᵥ x' = b) :
    c ⬝ᵥ x' = c ⬝ᵥ B.sol b +
      ∑ j ∈ Finset.univ.filter (fun j => ∀ k, B.idx k ≠ j), B.redCost c j * x' j := by
  rw [B.cost_eq b c hx']
  congr 1
  rw [dotProduct]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_).symm
  have hj' : ∃ k, B.idx k = j := by simpa using hj
  obtain ⟨k, rfl⟩ := hj'
  rw [B.redCost_basic, zero_mul]

/-- **Proposition (test of optimality).** If `x` is the basic feasible solution of `B` and
`c̄_j ≥ 0` for all `j`, then `x` is optimal. -/
@[book "prop:lpsx-optimality-test"]
theorem LpBasis.optimal_of_redCost_nonneg (B : LpBasis A) (hB : B.IsFeasible b)
    (hc : ∀ j, 0 ≤ B.redCost c j) : IsStdOptimal A b c (B.sol b) := by
  refine ⟨B.sol_mem b hB, fun x' hx' => ?_⟩
  rw [B.cost_eq b c hx'.1, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hx'.2 j)

/-- The direction `d = A_B⁻¹ A_s` of the column `s`. -/
noncomputable def LpBasis.dir (B : LpBasis A) (s : Fin n) : Fin m → ℝ :=
  B.mat⁻¹ *ᵥ fun i => A i s

/-- The points `x(θ)` of the edge: `x_B(θ) = x_B - θ d`, `x_s(θ) = θ` and `x_j(θ) = 0` for the
other `j`. -/
noncomputable def LpBasis.edge (B : LpBasis A) (b : Fin m → ℝ) (s : Fin n) (θ : ℝ) :
    Fin n → ℝ :=
  B.sol b + θ • (Pi.single s 1 - Function.extend B.idx (B.dir s) 0)

theorem LpBasis.not_basic_of_redCost_neg (B : LpBasis A) {s : Fin n}
    (hs : B.redCost c s < 0) (k : Fin m) : B.idx k ≠ s := by
  rintro rfl
  rw [B.redCost_basic] at hs
  exact lt_irrefl _ hs

/-- **Proposition (unboundedness).** Let `B` be a feasible basis, let `c̄_s < 0`, and let
`d = A_B⁻¹ A_s ≤ 0`. Then the points `x(θ)` of the edge lie in `P` for all `θ ≥ 0`, and
`p* = -∞`.

In Lean: the points of the edge lie in `P`, their cost is `⟨c, x⟩ + θ c̄_s`, and the value
`p*` in `EReal` is `⊥`. -/
@[book "prop:lpsx-unbounded"]
theorem LpBasis.unbounded (B : LpBasis A) (hB : B.IsFeasible b) {s : Fin n}
    (hs : B.redCost c s < 0) (hd : ∀ k, B.dir s k ≤ 0) :
    (∀ θ, 0 ≤ θ → B.edge b s θ ∈ stdFeasible A b) ∧
      (∀ θ, c ⬝ᵥ B.edge b s θ = c ⬝ᵥ B.sol b + θ * B.redCost c s) ∧
      primalVal A b c = ⊥ := by
  have hns := B.not_basic_of_redCost_neg c hs
  have hA : ∀ θ, A *ᵥ B.edge b s θ = b := by
    intro θ
    have hcol : A *ᵥ Pi.single s 1 = fun i => A i s := by
      ext i
      exact (dotProduct_single (fun j => A i j) 1 s).trans (mul_one _)
    rw [LpBasis.edge, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, B.mulVec_sol, hcol,
      B.mulVec_extend, LpBasis.dir, Matrix.mulVec_mulVec, B.mat_mul_inv, Matrix.one_mulVec,
      sub_self, smul_zero, add_zero]
  have hcost : ∀ θ, c ⬝ᵥ B.edge b s θ = c ⬝ᵥ B.sol b + θ * B.redCost c s := by
    intro θ
    rw [B.cost_eq b c (hA θ), LpBasis.edge, dotProduct_add, dotProduct_smul, dotProduct_sub,
      B.redCost_dot_sol, B.redCost_dot_extend, dotProduct_single, mul_one, sub_zero,
      zero_add, smul_eq_mul]
  have hmem : ∀ θ, 0 ≤ θ → B.edge b s θ ∈ stdFeasible A b := by
    intro θ hθ
    refine ⟨hA θ, fun j => ?_⟩
    simp only [LpBasis.edge, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases h : ∃ k, B.idx k = j
    · obtain ⟨k, rfl⟩ := h
      rw [B.sol_basic, B.inj.extend_apply, Pi.single_eq_of_ne (hns k), zero_sub]
      nlinarith [hB k, mul_nonneg hθ (neg_nonneg.2 (hd k))]
    · have hj : ∀ k, B.idx k ≠ j := fun k hk => h ⟨k, hk⟩
      rw [B.sol_nonbasic b hj, Function.extend_apply' _ _ _ h, Pi.zero_apply, sub_zero,
        zero_add]
      refine mul_nonneg hθ ?_
      rw [Pi.single_apply]
      split_ifs <;> norm_num
  refine ⟨hmem, hcost, ?_⟩
  rw [EReal.eq_bot_iff_forall_lt]
  intro M
  unfold primalVal
  set θ := (|c ⬝ᵥ B.sol b - M| + 1) / (-B.redCost c s) with hθ
  have hpos : 0 < -B.redCost c s := neg_pos.2 hs
  have hθ0 : 0 ≤ θ := div_nonneg (by positivity) hpos.le
  refine lt_of_le_of_lt (iInf₂_le (B.edge b s θ) (hmem θ hθ0)) ?_
  rw [EReal.coe_lt_coe_iff, hcost]
  have hmul : θ * B.redCost c s = -(|c ⬝ᵥ B.sol b - M| + 1) := by
    rw [hθ, div_mul_eq_mul_div, div_eq_iff hpos.ne']
    ring
  rw [hmul]
  linarith [le_abs_self (c ⬝ᵥ B.sol b - M)]

/-- **Definition (simplex tableau).** The simplex tableau of a feasible basis `B` is the
`(m + 1) × (n + 1)` array with the blocks `A_B⁻¹ A`, `A_B⁻¹ b`, `c̄ᵀ` and `-⟨c_B, x_B⟩`. Row
`i` of the top part belongs to the basic variable `x_{B(i)}`, and its last entry is the value
of `x_{B(i)}`. The bottom row holds the reduced costs and, in its last place, minus the cost of
`x`.

In Lean: the extra row and the extra column are indexed by `Fin 1`. -/
@[book "def:lpsx-tableau"]
noncomputable def LpBasis.tableau (B : LpBasis A) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (B.mat⁻¹ * A) (Matrix.of fun i _ => B.part b i)
    (Matrix.of fun _ j => B.redCost c j) (Matrix.of fun _ _ => -((c ∘ B.idx) ⬝ᵥ B.part b))

/-- **Definition (degenerate basic feasible solution).** A basic feasible solution `x` of the
basis `B` is degenerate if `x_{B(i)} = 0` for some `i`. -/
@[book "def:lpsx-degenerate"]
def LpBasis.IsDegenerate (B : LpBasis A) (b : Fin m → ℝ) : Prop :=
  B.IsFeasible b ∧ ∃ i, B.part b i = 0

/-- **Definition (Bland's rule), the entering variable.** Bland's rule chooses the entering
variable `x_s` with the smallest index `s` among those with `c̄_s < 0`. -/
@[book "def:lpsx-bland"]
def LpBasis.IsBlandEntering (B : LpBasis A) (c : Fin n → ℝ) (s : Fin n) : Prop :=
  B.redCost c s < 0 ∧ ∀ j, B.redCost c j < 0 → s ≤ j

/-- **Definition (Bland's rule), the leaving variable.** In the ratio test Bland's rule
chooses, among the rows that attain the minimum, the row whose basic variable has the smallest
index.

In Lean: the ratio test takes the rows `i` with `d_i > 0` and the ratios `x_{B(i)} / d_i`. -/
@[book "def:lpsx-bland"]
def LpBasis.IsBlandLeaving (B : LpBasis A) (b : Fin m → ℝ) (s : Fin n) (r : Fin m) : Prop :=
  0 < B.dir s r ∧ (∀ i, 0 < B.dir s i → B.part b r / B.dir s r ≤ B.part b i / B.dir s i) ∧
    ∀ i, 0 < B.dir s i → B.part b i / B.dir s i = B.part b r / B.dir s r → B.idx r ≤ B.idx i

variable (A)

/-- **Definition (the dual of a linear program).** The dual of the standard form is the
problem "maximize `⟨b, y⟩` subject to `Aᵀ y ≤ c`, `y ∈ ℝ^m`".

In Lean: the feasible set of the dual; `(Aᵀ y)_j` is `(y ᵥ* A) j`. -/
@[book "def:lpsx-dual"]
def dualFeasible : Set (Fin m → ℝ) :=
  {y | ∀ j, (y ᵥ* A) j ≤ c j}

/-- The value `d*` of the dual, in `EReal`; it is `-∞` if the dual is infeasible. -/
@[book "def:lpsx-dual"]
noncomputable def dualVal : EReal :=
  ⨆ y ∈ dualFeasible A c, ((b ⬝ᵥ y : ℝ) : EReal)

/-- **Proposition (weak duality), the gap.** If `x` is feasible for the standard form and `y`
is feasible for the dual, then `⟨c, x⟩ - ⟨b, y⟩ = ∑_j x_j (c - Aᵀ y)_j ≥ 0`. -/
@[book "prop:lpsx-weak-duality"]
theorem weak_duality_gap {x : Fin n → ℝ} (hx : x ∈ stdFeasible A b) {y : Fin m → ℝ}
    (hy : y ∈ dualFeasible A c) :
    c ⬝ᵥ x - b ⬝ᵥ y = ∑ j, x j * (c - y ᵥ* A) j ∧ 0 ≤ ∑ j, x j * (c - y ᵥ* A) j := by
  refine ⟨?_, Finset.sum_nonneg fun j _ => mul_nonneg (hx.2 j) (sub_nonneg.2 (hy j))⟩
  have h : b ⬝ᵥ y = (y ᵥ* A) ⬝ᵥ x := by
    rw [← hx.1, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [h, ← sub_dotProduct, dotProduct_comm, dotProduct]

/-- **Proposition (weak duality).** So `d* ≤ p*`. -/
@[book "prop:lpsx-weak-duality"]
theorem dualVal_le_primalVal : dualVal A b c ≤ primalVal A b c := by
  unfold dualVal primalVal
  refine iSup₂_le fun y hy => le_iInf₂ fun x hx => ?_
  rw [EReal.coe_le_coe_iff, ← sub_nonneg, (weak_duality_gap A b c hx hy).1]
  exact (weak_duality_gap A b c hx hy).2

end Standard

section Game

/-- **Definition (matrix game), the mixed strategies.** A mixed strategy of the row player is a
vector `y ∈ Δ_m`, the probabilities of the rows, and a mixed strategy of the column player is an
`x ∈ Δ_n`. -/
@[book "def:lpsx-matrix-game"]
abbrev mixed (n : ℕ) : Set (Fin n → ℝ) :=
  Ldual.simplex n

/-- **Definition (matrix game).** An `m × n` matrix `P` defines a matrix game. The row player
chooses a row `i` and the column player a column `j`, at the same time, and the column player
pays `P_ij` to the row player. When both play mixed strategies, independently, the expected
payment is `⟨y, Px⟩`. -/
@[book "def:lpsx-matrix-game"]
def payoff {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  y ⬝ᵥ P *ᵥ x

theorem single_mem_mixed {n : ℕ} (j : Fin n) : Pi.single j (1 : ℝ) ∈ mixed n := by
  refine ⟨fun i => ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- For every real `m × n` matrix `P` there are `y* ∈ Δ_m`, `x* ∈ Δ_n` and a number `v` with
`min_j (Pᵀ y*)_j = v = max_i (P x*)_i`. Here `(Pᵀ y*)_j` is `(y* ᵥ* P) j`. -/
theorem minimax {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (P : Matrix (Fin m) (Fin n) ℝ) :
    ∃ y ∈ mixed m, ∃ x ∈ mixed n, ∃ v : ℝ,
      IsLeast (range fun j => (y ᵥ* P) j) v ∧ IsGreatest (range fun i => (P *ᵥ x) i) v := by
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn
    (f := fun (x : Fin n → ℝ) (y : Fin m → ℝ) => y ⬝ᵥ P *ᵥ x)
    (Ldual.simplex_nonempty hn) (Ldual.convex_simplex n) (Cvxs.isCompact_simplex n)
    (fun _ _ => (continuous_const.dotProduct
      (continuous_const.matrix_mulVec continuous_id)).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ => (Ldual.convexOn_dot_mulVec P y).quasiconvexOn)
    (Ldual.convex_simplex m) (Ldual.simplex_nonempty hm) (Cvxs.isCompact_simplex m)
    (fun _ _ => (continuous_id.dotProduct
      continuous_const).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => (Ldual.concaveOn_dot_mulVec P x).quasiconcaveOn)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcol : ∀ j, b ⬝ᵥ P *ᵥ a ≤ (b ᵥ* P) j := fun j => by
    have h : b ⬝ᵥ P *ᵥ a ≤ b ⬝ᵥ P *ᵥ Pi.single j 1 := hab (Pi.single j 1) (single_mem_mixed j) b hb
    have e : b ⬝ᵥ P *ᵥ Pi.single j 1 = (b ᵥ* P) j := by
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
    exact h.trans e.le
  have hrow : ∀ i, (P *ᵥ a) i ≤ b ⬝ᵥ P *ᵥ a := fun i => by
    have h : Pi.single i 1 ⬝ᵥ P *ᵥ a ≤ b ⬝ᵥ P *ᵥ a := hab a ha (Pi.single i 1) (single_mem_mixed i)
    rwa [single_dotProduct, one_mul] at h
  obtain ⟨j0, hj0⟩ := Finite.exists_min fun j => (b ᵥ* P) j
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => (P *ᵥ a) i
  have hle : b ⬝ᵥ P *ᵥ a ≤ (b ᵥ* P) j0 := hcol j0
  have hge : (b ᵥ* P) j0 ≤ b ⬝ᵥ P *ᵥ a := by
    rw [Matrix.dotProduct_mulVec]
    calc (b ᵥ* P) j0 = ∑ j, (b ᵥ* P) j0 * a j := by rw [← Finset.mul_sum, ha.2, mul_one]
      _ ≤ ∑ j, (b ᵥ* P) j * a j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hj0 j) (ha.1 j)
  have hle' : b ⬝ᵥ P *ᵥ a ≤ (P *ᵥ a) i0 := by
    calc b ⬝ᵥ P *ᵥ a = ∑ i, b i * (P *ᵥ a) i := rfl
      _ ≤ ∑ i, b i * (P *ᵥ a) i0 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi0 i) (hb.1 i)
      _ = (P *ᵥ a) i0 := by rw [← Finset.sum_mul, hb.2, one_mul]
  refine ⟨b, hb, a, ha, b ⬝ᵥ P *ᵥ a, ⟨⟨j0, le_antisymm hge hle⟩, ?_⟩,
    ⟨⟨i0, le_antisymm (hrow i0) hle'⟩, ?_⟩⟩
  · rintro _ ⟨j, rfl⟩
    exact hcol j
  · rintro _ ⟨i, rfl⟩
    exact hrow i

/-- **Theorem (minimax theorem).** For every real `m × n` matrix `P` there are `y* ∈ Δ_m`,
`x* ∈ Δ_n` and a number `v` with `min_j (Pᵀ y*)_j = v = max_i (P x*)_i`. Hence
`max_{y ∈ Δ_m} min_{x ∈ Δ_n} ⟨y, Px⟩ = v = min_{x ∈ Δ_n} max_{y ∈ Δ_m} ⟨y, Px⟩`.

In Lean: `(Pᵀ y*)_j` is `(y* ᵥ* P) j`. The second claim says that `v` is the greatest of the
minima `min_x ⟨y, Px⟩` and the least of the maxima `max_y ⟨y, Px⟩`, and that these minima and
maxima exist for `y = y*` and `x = x*`. -/
@[book "thm:lpsx-minimax"]
theorem minimax_value {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (P : Matrix (Fin m) (Fin n) ℝ) :
    ∃ y ∈ mixed m, ∃ x ∈ mixed n, ∃ v : ℝ,
      (IsLeast (range fun j => (y ᵥ* P) j) v ∧ IsGreatest (range fun i => (P *ᵥ x) i) v) ∧
      IsGreatest {w | ∃ y ∈ mixed m, IsLeast ((fun x => y ⬝ᵥ P *ᵥ x) '' mixed n) w} v ∧
      IsLeast {w | ∃ x ∈ mixed n, IsGreatest ((fun y => y ⬝ᵥ P *ᵥ x) '' mixed m) w} v := by
  obtain ⟨y, hy, x, hx, v, hv1, hv2⟩ := minimax hm hn P
  have h1 : ∀ x' ∈ mixed n, v ≤ y ⬝ᵥ P *ᵥ x' := fun x' hx' => by
    rw [Matrix.dotProduct_mulVec]
    calc v = ∑ j, v * x' j := by rw [← Finset.mul_sum, hx'.2, mul_one]
      _ ≤ ∑ j, (y ᵥ* P) j * x' j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv1.2 ⟨j, rfl⟩) (hx'.1 j)
  have h2 : ∀ y' ∈ mixed m, y' ⬝ᵥ P *ᵥ x ≤ v := fun y' hy' => by
    calc y' ⬝ᵥ P *ᵥ x = ∑ i, y' i * (P *ᵥ x) i := rfl
      _ ≤ ∑ i, y' i * v :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv2.2 ⟨i, rfl⟩) (hy'.1 i)
      _ = v := by rw [← Finset.sum_mul, hy'.2, one_mul]
  have h3 : y ⬝ᵥ P *ᵥ x = v := le_antisymm (h2 y hy) (h1 x hx)
  refine ⟨y, hy, x, hx, v, ⟨hv1, hv2⟩, ⟨⟨y, hy, ⟨x, hx, h3⟩, ?_⟩, ?_⟩,
    ⟨⟨x, hx, ⟨y, hy, h3⟩, ?_⟩, ?_⟩⟩
  · rintro _ ⟨x', hx', rfl⟩
    exact h1 x' hx'
  · rintro w ⟨y', hy', hw⟩
    exact (hw.2 ⟨x, hx, rfl⟩).trans (h2 y' hy')
  · rintro _ ⟨y', hy', rfl⟩
    exact h2 y' hy'
  · rintro w ⟨x', hx', hw⟩
    exact (h1 x' hx').trans (hw.2 ⟨y, hy, rfl⟩)

end Game

end Math3.C4.Lpsx
