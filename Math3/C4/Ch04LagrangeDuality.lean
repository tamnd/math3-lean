/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sion
import Math3.C4.Ch01ConvexSets
import Math3.C4.Ch02ConvexFunctions
import Math3.C4.Ch03OptimalityKkt
import Math3.Core

/-!
# C4 Chapter 4: Lagrange duality

This module states and proves results of Chapter 4 of the volume C4.

* The dual function, its concavity, and its form for linear programs and for problems with
  linear constraints.
* The dual problem, weak duality, the duality gap and dual points as certificates.
* The primal problem as a supremum, the minimax inequality, saddle points of the Lagrange
  function and von Neumann's minimax theorem.
* The KKT conditions and a zero gap, and two problems with a positive gap.
* The optimal value function, its convexity, the bound of sensitivity, and the support vector
  machine.

Not stated here: the algorithm that computes a dual value, the bound on the partition problem,
strong duality under Slater's condition, Fenchel duality, the dual of the support vector machine
and its support vectors, the coordinate method for the dual of the support vector machine, and
the dual of the problem of maximum entropy with its algorithm. The bound of sensitivity is
stated without the formula of the multipliers through the derivatives of the optimal value
function.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Ldual

open Set Filter Topology Kkt
open scoped RealInnerProductSpace Matrix

section General

variable {E : Type*} {m p : ℕ} (P : Problem E m p) (D : Set E)

/-- **Definition (dual function).** The dual function of the problem is
`q(λ, ν) = inf_{x ∈ D} L(x, λ, ν)` for `λ ∈ ℝ^m` and `ν ∈ ℝ^p`. It may take the value `-∞`.

In Lean: the infimum in `EReal` of the Lagrange function over the domain `D`. -/
@[book "def:ldual-dual-function"]
noncomputable def dualFn (lam : Fin m → ℝ) (nu : Fin p → ℝ) : EReal :=
  ⨅ x ∈ D, (P.lagrangian lam nu x : EReal)

theorem dualFn_le_lagrangian {lam : Fin m → ℝ} {nu : Fin p → ℝ} {x : E} (hx : x ∈ D) :
    dualFn P D lam nu ≤ P.lagrangian lam nu x :=
  iInf₂_le x hx

theorem lagrangian_combo {a b : ℝ} (hab : a + b = 1) (l1 l2 : Fin m → ℝ) (n1 n2 : Fin p → ℝ)
    (x : E) :
    P.lagrangian (a • l1 + b • l2) (a • n1 + b • n2) x =
      a * P.lagrangian l1 n1 x + b * P.lagrangian l2 n2 x := by
  have e1 : ∑ i, (a • l1 + b • l2) i * P.g i x =
      a * ∑ i, l1 i * P.g i x + b * ∑ i, l2 i * P.g i x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have e2 : ∑ j, (a • n1 + b • n2) j * P.h j x =
      a * ∑ j, n1 j * P.h j x + b * ∑ j, n2 j * P.h j x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  unfold Problem.lagrangian
  rw [e1, e2]
  linear_combination (-P.f x) * hab

/-- **Proposition (the dual function is concave).** The dual function is concave, whatever the
functions `f`, `g_i` and `h_j` are.

In Lean: the hypograph `{((λ, ν), t) : t ≤ q(λ, ν)}` is convex. -/
@[book "prop:ldual-concave"]
theorem dualFn_concave :
    Convex ℝ {z : ((Fin m → ℝ) × (Fin p → ℝ)) × ℝ | (z.2 : EReal) ≤ dualFn P D z.1.1 z.1.2} := by
  intro z1 hz1 z2 hz2 a b ha hb hab
  change (z1.2 : EReal) ≤ dualFn P D z1.1.1 z1.1.2 at hz1
  change (z2.2 : EReal) ≤ dualFn P D z2.1.1 z2.1.2 at hz2
  change ((a * z1.2 + b * z2.2 : ℝ) : EReal) ≤
    dualFn P D (a • z1.1.1 + b • z2.1.1) (a • z1.1.2 + b • z2.1.2)
  refine le_iInf₂ fun x hx => ?_
  have h1 := hz1.trans (dualFn_le_lagrangian P D hx)
  have h2 := hz2.trans (dualFn_le_lagrangian P D hx)
  rw [EReal.coe_le_coe_iff] at h1 h2 ⊢
  rw [lagrangian_combo P hab]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- The optimal value `p* = inf {f(x) : x ∈ D feasible}` of the primal problem. -/
noncomputable def primalVal : EReal :=
  ⨅ x ∈ D ∩ P.feasible, (P.f x : EReal)

/-- **Definition (dual problem).** The dual problem is "maximize `q(λ, ν)` subject to `λ ≥ 0`".
Its optimal value is `d* = sup {q(λ, ν) : λ ≥ 0}`. -/
@[book "def:ldual-dual-problem"]
noncomputable def dualVal : EReal :=
  ⨆ (lam : Fin m → ℝ) (_ : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ), dualFn P D lam nu

/-- A pair `(λ, ν)` is dual feasible if `λ ≥ 0` and `q(λ, ν) > -∞`. -/
@[book "def:ldual-dual-problem"]
def DualFeasible (lam : Fin m → ℝ) (nu : Fin p → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ⊥ < dualFn P D lam nu

/-- A pair is dual optimal if `λ ≥ 0` and it attains `d*`. -/
@[book "def:ldual-dual-problem"]
def IsDualOptimal (lam : Fin m → ℝ) (nu : Fin p → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ dualFn P D lam nu = dualVal P D

/-- A point is primal optimal if it is feasible and attains `p*`. -/
def IsPrimalOptimal (x : E) : Prop :=
  x ∈ D ∩ P.feasible ∧ (P.f x : EReal) = primalVal P D

theorem dualFn_le {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ) {x : E}
    (hx : x ∈ D ∩ P.feasible) : dualFn P D lam nu ≤ P.f x :=
  (dualFn_le_lagrangian P D hx.1).trans
    (EReal.coe_le_coe_iff.2 (P.lagrangian_le_of_feasible nu hlam hx.2))

theorem le_dualVal {lam : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ) :
    dualFn P D lam nu ≤ dualVal P D := by
  unfold dualVal
  exact le_iSup_of_le lam (le_iSup_of_le hlam (le_iSup_of_le nu le_rfl))

theorem primalVal_le {x : E} (hx : x ∈ D ∩ P.feasible) : primalVal P D ≤ P.f x :=
  iInf₂_le x hx

/-- **Theorem (weak duality).** `d* ≤ p*`. -/
@[book "thm:ldual-weak"]
theorem weak : dualVal P D ≤ primalVal P D :=
  iSup₂_le fun _ hlam => iSup_le fun nu => le_iInf₂ fun _ hx => dualFn_le P D hlam nu hx

/-- **Definition (duality gap).** The duality gap of the problem is `p* - d*`. For a feasible `x`
and a dual feasible pair `(λ, ν)`, the number `f(x) - q(λ, ν) ≥ 0` is the gap of the pair. -/
@[book "def:ldual-gap"]
noncomputable def gap : EReal :=
  primalVal P D - dualVal P D

/-- The gap `f(x) - q(λ, ν)` of a pair. -/
@[book "def:ldual-gap"]
noncomputable def pairGap (x : E) (lam : Fin m → ℝ) (nu : Fin p → ℝ) : EReal :=
  (P.f x : EReal) - dualFn P D lam nu

/-- The gap of a pair is nonnegative. -/
theorem pairGap_nonneg {x : E} (hx : x ∈ D ∩ P.feasible) {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ) : 0 ≤ pairGap P D x lam nu :=
  (EReal.sub_nonneg (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))).2
    (dualFn_le P D hlam nu hx)

/-- **Corollary (dual points as certificates).** Let `x` be feasible and `(λ, ν)` dual feasible.
Then `q(λ, ν) ≤ d* ≤ p* ≤ f(x)`, so `x` is within `f(x) - q(λ, ν)` of optimal.

In Lean: the chain of bounds and `f(x) - p* ≤ f(x) - q(λ, ν)`; only `λ ≥ 0` is needed. -/
@[book "cor:ldual-certificate"]
theorem certificate {x : E} (hx : x ∈ D ∩ P.feasible) {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ) :
    dualFn P D lam nu ≤ dualVal P D ∧ dualVal P D ≤ primalVal P D ∧ primalVal P D ≤ P.f x ∧
      (P.f x : EReal) - primalVal P D ≤ pairGap P D x lam nu :=
  ⟨le_dualVal P D hlam nu, weak P D, primalVal_le P D hx,
    EReal.sub_le_sub le_rfl ((le_dualVal P D hlam nu).trans (weak P D))⟩

/-- **Corollary (dual points as certificates), zero gap.** If the gap of the pair is `0`, then
`x` is primal optimal, `(λ, ν)` is dual optimal, and `p* = d*`. -/
@[book "cor:ldual-certificate"]
theorem certificate_zero_gap {x : E} (hx : x ∈ D ∩ P.feasible) {lam : Fin m → ℝ}
    {nu : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (h0 : (P.f x : EReal) = dualFn P D lam nu) :
    IsPrimalOptimal P D x ∧ IsDualOptimal P D lam nu ∧ primalVal P D = dualVal P D := by
  obtain ⟨h1, h2, h3, -⟩ := certificate P D hx hlam nu
  refine ⟨⟨hx, le_antisymm (h0.le.trans (h1.trans h2)) h3⟩,
    ⟨hlam, le_antisymm h1 (h2.trans (h3.trans h0.le))⟩, le_antisymm (h3.trans (h0.le.trans h1)) h2⟩

theorem lagrangian_zero (x : E) : P.lagrangian 0 0 x = P.f x := by
  simp [Problem.lagrangian]

theorem sum_add_single {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (t : ℝ) (v : Fin n → ℝ) :
    ∑ k, (w + t • Pi.single i (1 : ℝ) : Fin n → ℝ) k * v k = ∑ k, w k * v k + t * v i := by
  have h : ∑ k, (Pi.single i (1 : ℝ) : Fin n → ℝ) k * v k = 1 * v i :=
    single_dotProduct v (1 : ℝ) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, h, one_mul]

theorem smul_single_nonneg {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (k : Fin n) :
    0 ≤ (t • Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
  rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs
  · rw [mul_one]
    exact ht
  · rw [mul_zero]

theorem lagrangian_add_single_lam (lam : Fin m → ℝ) (nu : Fin p → ℝ) (i : Fin m) (t : ℝ)
    (x : E) :
    P.lagrangian (lam + t • Pi.single i 1) nu x = P.lagrangian lam nu x + t * P.g i x := by
  simp only [Problem.lagrangian, sum_add_single]
  ring

theorem lagrangian_add_single_nu (lam : Fin m → ℝ) (nu : Fin p → ℝ) (j : Fin p) (t : ℝ)
    (x : E) :
    P.lagrangian lam (nu + t • Pi.single j 1) x = P.lagrangian lam nu x + t * P.h j x := by
  simp only [Problem.lagrangian, sum_add_single]
  ring

/-- **Proposition (the primal as a supremum), feasible points.** For a feasible `x`,
`sup_{λ ≥ 0, ν} L(x, λ, ν) = f(x)`. -/
@[book "prop:ldual-sup-lagrange"]
theorem iSup_lagrangian_of_feasible {x : E} (hx : x ∈ P.feasible) :
    ⨆ (lam : Fin m → ℝ) (_ : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ), (P.lagrangian lam nu x : EReal) =
      P.f x := by
  refine le_antisymm (iSup₂_le fun _ hlam => iSup_le fun nu =>
    EReal.coe_le_coe_iff.2 (P.lagrangian_le_of_feasible nu hlam hx)) ?_
  refine le_iSup_of_le 0 (le_iSup_of_le (fun _ => le_rfl) (le_iSup_of_le 0 ?_))
  rw [lagrangian_zero]

/-- **Proposition (the primal as a supremum), points that are not feasible.** For a point `x`
that is not feasible, `sup_{λ ≥ 0, ν} L(x, λ, ν) = +∞`. -/
@[book "prop:ldual-sup-lagrange"]
theorem iSup_lagrangian_of_not_feasible {x : E} (hx : x ∉ P.feasible) :
    ⨆ (lam : Fin m → ℝ) (_ : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ), (P.lagrangian lam nu x : EReal) =
      ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  obtain ⟨c, hc, hyc⟩ : ∃ c : ℝ, 0 < c ∧ y < P.f x + c :=
    ⟨|y - P.f x| + 1, by positivity, by linarith [le_abs_self (y - P.f x)]⟩
  have hx' : ¬((∀ i, P.g i x ≤ 0) ∧ ∀ j, P.h j x = 0) := hx
  rcases not_and_or.1 hx' with h | h
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have hi : 0 < P.g i x := not_le.1 hi
    have hlam : ∀ k,
        0 ≤ ((0 : Fin m → ℝ) + (c / P.g i x) • Pi.single i (1 : ℝ) : Fin m → ℝ) k := fun k => by
      rw [Pi.add_apply]
      exact add_nonneg le_rfl (smul_single_nonneg i (div_nonneg hc.le hi.le) k)
    refine lt_of_lt_of_le ?_ (le_iSup_of_le _ (le_iSup_of_le hlam (le_iSup_of_le 0 le_rfl)))
    rw [EReal.coe_lt_coe_iff, lagrangian_add_single_lam, lagrangian_zero,
      div_mul_cancel₀ _ hi.ne']
    exact hyc
  · obtain ⟨j, hj⟩ := not_forall.1 h
    refine lt_of_lt_of_le ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun _ => le_rfl)
      (le_iSup_of_le ((0 : Fin p → ℝ) + (c / P.h j x) • Pi.single j (1 : ℝ)) le_rfl)))
    rw [EReal.coe_lt_coe_iff, lagrangian_add_single_nu, lagrangian_zero, div_mul_cancel₀ _ hj]
    exact hyc

/-- **Proposition (the primal as a supremum).** `p* = inf_{x ∈ D} sup_{λ ≥ 0, ν} L(x, λ, ν)`. -/
@[book "prop:ldual-sup-lagrange"]
theorem primalVal_eq_iInf_iSup :
    primalVal P D = ⨅ x ∈ D, ⨆ (lam : Fin m → ℝ) (_ : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ),
      (P.lagrangian lam nu x : EReal) := by
  unfold primalVal
  refine le_antisymm (le_iInf₂ fun x hx => ?_) (le_iInf₂ fun x hx => ?_)
  · by_cases hf : x ∈ P.feasible
    · rw [iSup_lagrangian_of_feasible P hf]
      exact iInf₂_le x ⟨hx, hf⟩
    · rw [iSup_lagrangian_of_not_feasible P hf]
      exact le_top
  · exact (iInf₂_le x hx.1).trans (iSup_lagrangian_of_feasible P hx.2).le

/-- **Proposition (the primal as a supremum), the dual.**
`d* = sup_{λ ≥ 0, ν} inf_{x ∈ D} L(x, λ, ν)`. -/
@[book "prop:ldual-sup-lagrange"]
theorem dualVal_eq_iSup_iInf :
    dualVal P D = ⨆ (lam : Fin m → ℝ) (_ : ∀ i, 0 ≤ lam i) (nu : Fin p → ℝ),
      ⨅ x ∈ D, (P.lagrangian lam nu x : EReal) :=
  rfl

/-- **Definition (saddle point of the Lagrange function).** A saddle point of the Lagrange
function is a triple `(x*, λ*, ν*)` with `x* ∈ D` and `λ* ≥ 0` such that
`L(x*, λ, ν) ≤ L(x*, λ*, ν*) ≤ L(x, λ*, ν*)` for all `x ∈ D`, `λ ≥ 0` and `ν`. -/
@[book "def:ldual-saddle-point"]
def IsSaddle (x : E) (lam : Fin m → ℝ) (nu : Fin p → ℝ) : Prop :=
  x ∈ D ∧ (∀ i, 0 ≤ lam i) ∧
    (∀ lam' : Fin m → ℝ, (∀ i, 0 ≤ lam' i) → ∀ nu' : Fin p → ℝ,
      P.lagrangian lam' nu' x ≤ P.lagrangian lam nu x) ∧
    ∀ y ∈ D, P.lagrangian lam nu x ≤ P.lagrangian lam nu y

theorem IsSaddle.feasible_cs {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ}
    (hs : IsSaddle P D x lam nu) : x ∈ P.feasible ∧ ∀ i, lam i * P.g i x = 0 := by
  obtain ⟨-, hlam, hup, -⟩ := hs
  have hg : ∀ i, P.g i x ≤ 0 := fun i => by
    have h := hup (lam + (1 : ℝ) • Pi.single i 1)
      (fun k => by
        rw [Pi.add_apply]
        exact add_nonneg (hlam k) (smul_single_nonneg i zero_le_one k)) nu
    rw [lagrangian_add_single_lam] at h
    linarith
  have hh : ∀ j, P.h j x = 0 := fun j => by
    have h1 := hup lam hlam (nu + (1 : ℝ) • Pi.single j 1)
    have h2 := hup lam hlam (nu + (-1 : ℝ) • Pi.single j 1)
    rw [lagrangian_add_single_nu] at h1 h2
    linarith
  have hnp : ∀ i ∈ Finset.univ, lam i * P.g i x ≤ 0 := fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hlam i) (hg i)
  have hsum : ∑ i, lam i * P.g i x = 0 := by
    have h0 := hup 0 (fun _ => le_rfl) nu
    have h3 : ∑ i, lam i * P.g i x ≤ 0 := Finset.sum_nonpos hnp
    have h4 : P.lagrangian 0 nu x = P.lagrangian lam nu x - ∑ i, lam i * P.g i x := by
      simp only [Problem.lagrangian, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      ring
    linarith
  exact ⟨⟨hg, hh⟩, fun i => (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum i (Finset.mem_univ i)⟩

/-- **Theorem (saddle points and zero gap).** A triple `(x*, λ*, ν*)` is a saddle point of the
Lagrange function if and only if `x*` is primal optimal, `(λ*, ν*)` is dual optimal, and
`p* = d*`. -/
@[book "thm:ldual-saddle"]
theorem saddle_iff {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ} :
    IsSaddle P D x lam nu ↔
      IsPrimalOptimal P D x ∧ IsDualOptimal P D lam nu ∧ primalVal P D = dualVal P D := by
  constructor
  · intro hs
    obtain ⟨hF, hcs⟩ := hs.feasible_cs
    obtain ⟨hxD, hlam, -, hlow⟩ := hs
    have hLx : P.lagrangian lam nu x = P.f x := by
      unfold Problem.lagrangian
      rw [Finset.sum_eq_zero fun i _ => hcs i,
        Finset.sum_eq_zero fun j _ => by rw [hF.2 j, mul_zero], add_zero, add_zero]
    refine certificate_zero_gap P D ⟨hxD, hF⟩ hlam
      (le_antisymm ?_ (dualFn_le P D hlam nu ⟨hxD, hF⟩))
    refine le_iInf₂ fun y hy => ?_
    rw [EReal.coe_le_coe_iff, ← hLx]
    exact hlow y hy
  · rintro ⟨⟨hx, hfx⟩, ⟨hlam, hq⟩, he⟩
    have h0 : (P.f x : EReal) = dualFn P D lam nu := by rw [hfx, he, hq]
    have hLx : P.lagrangian lam nu x = P.f x := by
      refine le_antisymm (P.lagrangian_le_of_feasible nu hlam hx.2) ?_
      rw [← EReal.coe_le_coe_iff, h0]
      exact dualFn_le_lagrangian P D hx.1
    refine ⟨hx.1, hlam, fun lam' hlam' nu' => ?_, fun y hy => ?_⟩
    · rw [hLx]
      exact P.lagrangian_le_of_feasible nu' hlam' hx.2
    · rw [hLx, ← EReal.coe_le_coe_iff, h0]
      exact dualFn_le_lagrangian P D hy

/-- **Definition (optimal value function).** The optimal value function of the problem is
`p*(u, v) = inf {f(x) : x ∈ D, g_i(x) ≤ u_i for all i, h_j(x) = v_j for all j}`, with
`p*(u, v) = +∞` when no `x` satisfies the constraints. -/
@[book "def:ldual-value-function"]
noncomputable def valueFn (u : Fin m → ℝ) (v : Fin p → ℝ) : EReal :=
  ⨅ x ∈ {x | x ∈ D ∧ (∀ i, P.g i x ≤ u i) ∧ ∀ j, P.h j x = v j}, (P.f x : EReal)

/-- The number `p*(0, 0)` is the value `p*` of the problem. -/
theorem valueFn_zero : valueFn P D 0 0 = primalVal P D :=
  rfl

/-- The optimal value function is `+∞` where no point satisfies the constraints. -/
theorem valueFn_eq_top {u : Fin m → ℝ} {v : Fin p → ℝ}
    (h : ∀ x ∈ D, ¬((∀ i, P.g i x ≤ u i) ∧ ∀ j, P.h j x = v j)) : valueFn P D u v = ⊤ :=
  eq_top_iff.2 (le_iInf₂ fun x hx => (h x hx.1 hx.2).elim)

/-- **Theorem (sensitivity).** Let `p* = p*(0, 0)` be finite, and let `(λ*, ν*)` be a dual
optimal pair with `q(λ*, ν*) = p*`. Then for all `u` and `v`,
`p*(u, v) ≥ p* - ⟨λ*, u⟩ - ⟨ν*, v⟩`.

Partial: The second claim of the theorem, that `λ*_i` and `ν*_j` are minus the partial
derivatives of `p*` at `(0, 0)` when `p*` is differentiable there, is not proved here. -/
@[book "thm:ldual-sensitivity"]
theorem sensitivity {lam : Fin m → ℝ} {nu : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) {p0 : ℝ}
    (hp : primalVal P D = p0) (hq : dualFn P D lam nu = primalVal P D) (u : Fin m → ℝ)
    (v : Fin p → ℝ) :
    ((p0 - ∑ i, lam i * u i - ∑ j, nu j * v j : ℝ) : EReal) ≤ valueFn P D u v := by
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨hxD, hgx, hhx⟩ := hx
  have h1 : (p0 : EReal) ≤ P.lagrangian lam nu x := by
    rw [← hp, ← hq]
    exact dualFn_le_lagrangian P D hxD
  rw [EReal.coe_le_coe_iff] at h1 ⊢
  have h2 : ∑ i, lam i * P.g i x ≤ ∑ i, lam i * u i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hgx i) (hlam i)
  have h3 : ∑ j, nu j * P.h j x = ∑ j, nu j * v j :=
    Finset.sum_congr rfl fun j _ => by rw [hhx j]
  unfold Problem.lagrangian at h1
  linarith

end General

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m p : ℕ} (P : Problem E m p)

/-- **Proposition (the KKT conditions and the gap), first part.** Let `f`, `g_i` and `h_j` be
differentiable. If `x*` is primal optimal, `(λ*, ν*)` is dual optimal and `p* = d*`, then `x*`
is a KKT point with the multipliers `(λ*, ν*)`. -/
@[book "prop:ldual-kkt-gap"]
theorem kkt_of_zero_gap (hdf : Differentiable ℝ P.f) (hdg : ∀ i, Differentiable ℝ (P.g i))
    (hdh : ∀ j, Differentiable ℝ (P.h j)) {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ}
    (hx : IsPrimalOptimal P univ x) (hd : IsDualOptimal P univ lam nu)
    (he : primalVal P univ = dualVal P univ) : P.KKT x lam nu := by
  have hs := (saddle_iff P univ).2 ⟨hx, hd, he⟩
  obtain ⟨hF, hcs⟩ := hs.feasible_cs
  have hmin : IsLocalMin (P.lagrangian lam nu) x :=
    Eventually.of_forall fun y => hs.2.2.2 y (mem_univ y)
  exact ⟨hmin.hasFDerivAt_eq_zero
    (P.hasFDerivAt_lagrangian lam nu (hdf x) (fun i => hdg i x) (fun j => hdh j x)),
    hF, hs.2.1, hcs⟩

/-- **Proposition (the KKT conditions and the gap), second part.** If the problem is convex and
`x*` is a KKT point with the multipliers `(λ*, ν*)`, then `x*` is primal optimal, `(λ*, ν*)` is
dual optimal and `p* = d*`. -/
@[book "prop:ldual-kkt-gap"]
theorem zero_gap_of_kkt (hP : P.IsConvexProgram) {x : E} {lam : Fin m → ℝ} {nu : Fin p → ℝ}
    (hdf : DifferentiableAt ℝ P.f x) (hdg : ∀ i, DifferentiableAt ℝ (P.g i) x)
    (hk : P.KKT x lam nu) :
    IsPrimalOptimal P univ x ∧ IsDualOptimal P univ lam nu ∧ primalVal P univ = dualVal P univ := by
  have hx : x ∈ univ ∩ P.feasible := ⟨mem_univ x, hk.2.1⟩
  have hLx := P.lagrangian_eq_of_KKT hk
  refine certificate_zero_gap P univ hx hk.2.2.1 (le_antisymm ?_ (dualFn_le P univ hk.2.2.1 nu hx))
  refine le_iInf₂ fun y _ => ?_
  rw [EReal.coe_le_coe_iff, ← hLx]
  exact P.lagrangian_le hP hdf hdg hk.2.2.1 hk.1 y

/-- **Proposition (the optimal value function is convex).** If `f` and the `g_i` are convex and
the `h_j` are affine, then `p*` is a convex function with values in `ℝ ∪ {±∞}`: its epigraph is
convex.

In Lean: on a convex domain `D`, the set `{((u, v), t) : p*(u, v) ≤ t}` is convex. -/
@[book "prop:ldual-value-convex"]
theorem valueFn_convex (D : Set E) (hD : Convex ℝ D) (hf : ConvexOn ℝ D P.f)
    (hg : ∀ i, ConvexOn ℝ D (P.g i)) (hh : ∀ j, ∃ (a : E →L[ℝ] ℝ) (c : ℝ), ∀ x, P.h j x = a x + c) :
    Convex ℝ {z : ((Fin m → ℝ) × (Fin p → ℝ)) × ℝ | valueFn P D z.1.1 z.1.2 ≤ z.2} := by
  intro z1 hz1 z2 hz2 a b ha hb hab
  change valueFn P D z1.1.1 z1.1.2 ≤ z1.2 at hz1
  change valueFn P D z2.1.1 z2.1.2 ≤ z2.2 at hz2
  change valueFn P D (a • z1.1.1 + b • z2.1.1) (a • z1.1.2 + b • z2.1.2) ≤
    ((a * z1.2 + b * z2.2 : ℝ) : EReal)
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  induction c using EReal.rec with
  | bot => exact absurd hc (by simp)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_lt_coe_iff] at hc
    obtain ⟨ε, hε, hr⟩ : ∃ ε, 0 < ε ∧ r = a * z1.2 + b * z2.2 + ε :=
      ⟨r - (a * z1.2 + b * z2.2), by linarith, by ring⟩
    unfold valueFn at hz1 hz2 ⊢
    obtain ⟨x1, hx1⟩ := iInf_lt_iff.1
      (hz1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right z1.2 hε)))
    obtain ⟨⟨hD1, hg1, hh1⟩, hf1⟩ := iInf_lt_iff.1 hx1
    obtain ⟨x2, hx2⟩ := iInf_lt_iff.1
      (hz2.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right z2.2 hε)))
    obtain ⟨⟨hD2, hg2, hh2⟩, hf2⟩ := iInf_lt_iff.1 hx2
    rw [EReal.coe_lt_coe_iff] at hf1 hf2
    have hεab : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    refine (iInf₂_le (a • x1 + b • x2)
      ⟨hD hD1 hD2 ha hb hab, fun i => ?hgi, fun j => ?hhj⟩).trans ?hval
    case hgi =>
      have h := (hg i).2 hD1 hD2 ha hb hab
      simp only [smul_eq_mul] at h
      change _ ≤ a * z1.1.1 i + b * z2.1.1 i
      nlinarith [mul_le_mul_of_nonneg_left (hg1 i) ha, mul_le_mul_of_nonneg_left (hg2 i) hb]
    case hhj =>
      obtain ⟨A, c, hac⟩ := hh j
      have e1 := hh1 j
      have e2 := hh2 j
      rw [hac] at e1 e2
      change P.h j (a • x1 + b • x2) = a * z1.1.2 j + b * z2.1.2 j
      rw [hac, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination a * e1 + b * e2 - c * hab
    case hval =>
      rw [hr, EReal.coe_le_coe_iff]
      have h := hf.2 hD1 hD2 ha hb hab
      simp only [smul_eq_mul] at h
      nlinarith [mul_le_mul_of_nonneg_left hf1.le ha, mul_le_mul_of_nonneg_left hf2.le hb]

end Normed

section Minimax

/-- **Proposition (the minimax inequality).** Let `X` and `Y` be any sets and
`F : X × Y → ℝ`. Then `sup_{y ∈ Y} inf_{x ∈ X} F(x, y) ≤ inf_{x ∈ X} sup_{y ∈ Y} F(x, y)`.

In Lean: with the values in `EReal`. -/
@[book "prop:ldual-minimax-inequality"]
theorem minimax_inequality {X Y : Type*} (F : X → Y → ℝ) :
    ⨆ y, ⨅ x, (F x y : EReal) ≤ ⨅ x, ⨆ y, (F x y : EReal) :=
  iSup_iInf_le_iInf_iSup fun y x => (F x y : EReal)

/-- The simplex `Δ_n = {w ∈ ℝ^n : w ≥ 0, ∑ w_i = 1}`. -/
abbrev simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx1, hy1, mul_one, hab]

theorem simplex_nonempty {n : ℕ} (hn : 0 < n) : (simplex n).Nonempty :=
  ⟨fun _ => 1 / n, fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hn.ne')]⟩

theorem convexOn_dot_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    ConvexOn ℝ (simplex n) fun x => y ⬝ᵥ A *ᵥ x :=
  ⟨convex_simplex n, fun x _ z _ a b _ _ _ => le_of_eq (by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      smul_eq_mul])⟩

theorem concaveOn_dot_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ConcaveOn ℝ (simplex m) fun y => y ⬝ᵥ A *ᵥ x :=
  ⟨convex_simplex m, fun y _ z _ a b _ _ _ => le_of_eq (by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul])⟩

/-- **Theorem (von Neumann's minimax theorem).** For every real `m × n` matrix `A`,
`max_{y ∈ Δ_m} min_{x ∈ Δ_n} ⟨y, Ax⟩ = min_{x ∈ Δ_n} max_{y ∈ Δ_m} ⟨y, Ax⟩`.

In Lean: there is a number `v` that is the greatest of the minima `min_x ⟨y, Ax⟩` and the least
of the maxima `max_y ⟨y, Ax⟩`; all these minima and maxima exist. -/
@[book "thm:ldual-von-neumann"]
theorem von_neumann {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ v : ℝ, IsGreatest {w | ∃ y ∈ simplex m, IsLeast ((fun x => y ⬝ᵥ A *ᵥ x) '' simplex n) w} v ∧
      IsLeast {w | ∃ x ∈ simplex n, IsGreatest ((fun y => y ⬝ᵥ A *ᵥ x) '' simplex m) w} v := by
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn
    (f := fun (x : Fin n → ℝ) (y : Fin m → ℝ) => y ⬝ᵥ A *ᵥ x)
    (simplex_nonempty hn) (convex_simplex n) (Cvxs.isCompact_simplex n)
    (fun _ _ => (continuous_const.dotProduct
      (continuous_const.matrix_mulVec continuous_id)).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ => (convexOn_dot_mulVec A y).quasiconvexOn)
    (convex_simplex m) (simplex_nonempty hm) (Cvxs.isCompact_simplex m)
    (fun _ _ => (continuous_id.dotProduct
      continuous_const).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => (concaveOn_dot_mulVec A x).quasiconcaveOn)
  refine ⟨b ⬝ᵥ A *ᵥ a, ⟨⟨b, hb, ⟨a, ha, rfl⟩, ?_⟩, ?_⟩, ⟨⟨a, ha, ⟨b, hb, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hab x hx b hb
  · rintro w ⟨y, hy, -, hw⟩
    exact (hw ⟨a, ha, rfl⟩).trans (hab a ha y hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact hab a ha y hy
  · rintro w ⟨x, hx, -, hw⟩
    exact (hab x hx b hb).trans (hw ⟨b, hb, rfl⟩)

end Minimax

section Linear

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)

/-- The linear program "minimize `⟨c, x⟩` subject to `Ax = b` and `x ≥ 0`", with the
constraints `-x_i ≤ 0` and `(Ax)_j - b_j = 0`. -/
def lpProblem : Problem (Fin n → ℝ) n m where
  f x := c ⬝ᵥ x
  g i x := -x i
  h j x := (A *ᵥ x) j - b j

theorem lp_lagrangian (lam : Fin n → ℝ) (nu : Fin m → ℝ) (x : Fin n → ℝ) :
    (lpProblem A b c).lagrangian lam nu x = (c + Aᵀ *ᵥ nu - lam) ⬝ᵥ x - b ⬝ᵥ nu := by
  rw [sub_dotProduct, add_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    dotProduct_comm b nu]
  simp only [Problem.lagrangian, lpProblem, dotProduct, mul_neg, mul_sub, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  ring

open scoped Classical in
/-- **Proposition (the dual of a linear program).** For the linear program "minimize `⟨c, x⟩`
subject to `Ax = b` and `x ≥ 0`", with an `m × n` matrix `A`, `q(λ, ν) = -⟨b, ν⟩` if
`c + Aᵀν - λ = 0`, and `q(λ, ν) = -∞` otherwise. -/
@[book "prop:ldual-lp-dual"]
theorem lp_dualFn (lam : Fin n → ℝ) (nu : Fin m → ℝ) :
    dualFn (lpProblem A b c) univ lam nu =
      if c + Aᵀ *ᵥ nu - lam = 0 then ((-(b ⬝ᵥ nu) : ℝ) : EReal) else ⊥ := by
  unfold dualFn
  split_ifs with hz
  · simp only [iInf_univ, lp_lagrangian, hz, zero_dotProduct, zero_sub, iInf_const]
  · rw [EReal.eq_bot_iff_forall_lt]
    intro y
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
    have hk : (c + Aᵀ *ᵥ nu - lam) k ≠ 0 := hk
    refine lt_of_le_of_lt (iInf₂_le (((y - 1 + b ⬝ᵥ nu) / (c + Aᵀ *ᵥ nu - lam) k) •
      Pi.single k 1) (mem_univ _)) ?_
    rw [lp_lagrangian, EReal.coe_lt_coe_iff, dotProduct_smul, dotProduct_single, mul_one,
      smul_eq_mul, div_mul_cancel₀ _ hk]
    linarith

end Linear

section Conjugate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m p : ℕ}
  (f : F → ℝ) (a : Fin m → F) (b : Fin m → ℝ) (c : Fin p → F) (d : Fin p → ℝ)

/-- The problem "minimize `f(x)` subject to `Ax ≤ b` and `Cx = d`", with the rows `a_i` of `A`
and `c_j` of `C`. -/
def linProblem : Problem F m p where
  f := f
  g i x := ⟪a i, x⟫ - b i
  h j x := ⟪c j, x⟫ - d j

theorem lin_lagrangian (lam : Fin m → ℝ) (nu : Fin p → ℝ) (x : F) :
    (linProblem f a b c d).lagrangian lam nu x =
      -(⟪-∑ i, lam i • a i - ∑ j, nu j • c j, x⟫ - f x) - (lam ⬝ᵥ b + nu ⬝ᵥ d) := by
  simp only [Problem.lagrangian, linProblem, inner_sub_left, inner_neg_left, sum_inner,
    real_inner_smul_left, dotProduct, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Proposition (the dual function through the conjugate).** For "minimize `f(x)` subject to
`Ax ≤ b` and `Cx = d`", `q(λ, ν) = -f*(-Aᵀλ - Cᵀν) - ⟨b, λ⟩ - ⟨d, ν⟩`.

In Lean: `A` and `C` are given by their rows `a_i` and `c_j`, so `Aᵀλ = ∑ λ_i a_i`. -/
@[book "prop:ldual-conjugate-form"]
theorem lin_dualFn (lam : Fin m → ℝ) (nu : Fin p → ℝ) :
    dualFn (linProblem f a b c d) univ lam nu =
      -Cvxf.conj univ f (-∑ i, lam i • a i - ∑ j, nu j • c j) -
        ((lam ⬝ᵥ b + nu ⬝ᵥ d : ℝ) : EReal) := by
  set y := -∑ i, lam i • a i - ∑ j, nu j • c j with hy
  set K := lam ⬝ᵥ b + nu ⬝ᵥ d with hK
  have hL : ∀ x, (linProblem f a b c d).lagrangian lam nu x = -(⟪y, x⟫ - f x) - K :=
    lin_lagrangian f a b c d lam nu
  apply le_antisymm
  · rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot K)) (Or.inl (EReal.coe_ne_top K)),
      EReal.le_neg]
    unfold Cvxf.conj
    refine iSup₂_le fun x _ => ?_
    rw [EReal.le_neg]
    calc dualFn (linProblem f a b c d) univ lam nu + K
        ≤ ((linProblem f a b c d).lagrangian lam nu x : EReal) + K :=
          add_le_add (dualFn_le_lagrangian _ univ (mem_univ x)) le_rfl
      _ = (((linProblem f a b c d).lagrangian lam nu x + K : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ = ((-(⟪y, x⟫ - f x) : ℝ) : EReal) := by rw [hL x, sub_add_cancel]
      _ = -((⟪y, x⟫ - f x : ℝ) : EReal) := EReal.coe_neg _
  · refine le_iInf₂ fun x _ => ?_
    rw [hL x, EReal.coe_sub, EReal.coe_neg]
    exact EReal.sub_le_sub (EReal.neg_le_neg_iff.2
      (le_iSup₂ (f := fun x (_ : x ∈ univ) => ((⟪y, x⟫ - f x : ℝ) : EReal)) x (mem_univ x))) le_rfl

end Conjugate

section Examples

/-- The problem "minimize `(x² - 1)² - 2x` subject to `x ≤ 0`" on `ℝ`. -/
def gapEx1 : Problem ℝ 1 0 where
  f x := (x ^ 2 - 1) ^ 2 - 2 * x
  g _ x := x
  h j := j.elim0

theorem gapEx1_lagrangian (lam : Fin 1 → ℝ) (nu : Fin 0 → ℝ) (x : ℝ) :
    gapEx1.lagrangian lam nu x = (x ^ 2 - 1) ^ 2 - 2 * x + lam 0 * x := by
  simp only [Problem.lagrangian, gapEx1, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]

/-- **Proposition (two problems with a positive gap), first problem.** The problem
"minimize `(x² - 1)² - 2x` subject to `x ≤ 0`" on `ℝ` has `p* = 1` and `d* = 0`. -/
@[book "prop:ldual-positive-gap"]
theorem gapEx1_values : primalVal gapEx1 univ = 1 ∧ dualVal gapEx1 univ = 0 := by
  constructor
  · apply le_antisymm
    · have h0 : (0 : ℝ) ∈ univ ∩ gapEx1.feasible := ⟨mem_univ _, fun _ => le_rfl, fun j => j.elim0⟩
      refine (primalVal_le gapEx1 univ h0).trans ?_
      norm_num [gapEx1]
    · refine le_iInf₂ fun x hx => ?_
      have hx0 : x ≤ 0 := hx.2.1 0
      rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      change 1 ≤ (x ^ 2 - 1) ^ 2 - 2 * x
      nlinarith [sq_nonneg (x * (x + 1)), mul_nonneg (neg_nonneg.2 hx0) (sq_nonneg (x + 3 / 4))]
  · apply le_antisymm
    · refine iSup₂_le fun lam _ => iSup_le fun nu => ?_
      by_cases h : lam 0 ≤ 2
      · refine (dualFn_le_lagrangian gapEx1 univ (mem_univ (1 : ℝ))).trans ?_
        rw [gapEx1_lagrangian, EReal.coe_nonpos]
        nlinarith
      · refine (dualFn_le_lagrangian gapEx1 univ (mem_univ (-1 : ℝ))).trans ?_
        rw [gapEx1_lagrangian, EReal.coe_nonpos]
        nlinarith [not_le.1 h]
    · refine le_iSup_of_le (fun _ => 2) (le_iSup_of_le (fun _ => zero_le_two)
        (le_iSup_of_le 0 ?_))
      unfold dualFn
      refine le_iInf₂ fun x _ => ?_
      rw [EReal.coe_nonneg]
      simp only [gapEx1_lagrangian]
      nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- The domain `D = {(x, y) : y > 0}` of the second problem. -/
def gapEx2Dom : Set (ℝ × ℝ) :=
  {z | 0 < z.2}

/-- The problem "minimize `e^{-x}` subject to `x² / y ≤ 0`". -/
noncomputable def gapEx2 : Problem (ℝ × ℝ) 1 0 where
  f z := Real.exp (-z.1)
  g _ z := z.1 ^ 2 / z.2
  h j := j.elim0

theorem gapEx2_lagrangian (lam : Fin 1 → ℝ) (nu : Fin 0 → ℝ) (z : ℝ × ℝ) :
    gapEx2.lagrangian lam nu z = Real.exp (-z.1) + lam 0 * (z.1 ^ 2 / z.2) := by
  simp only [Problem.lagrangian, gapEx2, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]

theorem gapEx2_dualFn_le (lam : Fin 1 → ℝ) (hlam : 0 ≤ lam 0) (nu : Fin 0 → ℝ) :
    dualFn gapEx2 gapEx2Dom lam nu ≤ 0 := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  induction a using EReal.rec with
  | bot => exact absurd ha (by simp)
  | top => exact le_top
  | coe r =>
    have hr : 0 < r := EReal.coe_pos.1 ha
    have h1 : 0 ≤ (1 + lam 0) / r := div_nonneg (by linarith) hr.le
    obtain ⟨t, ht⟩ : ∃ t, t = (1 + lam 0) / r + 1 := ⟨_, rfl⟩
    have htpos : 0 < t := by linarith
    have key : 1 + lam 0 ≤ r * t := by
      rw [ht, mul_add, mul_div_cancel₀ _ hr.ne', mul_one]
      linarith
    have hexp : Real.exp (-t) ≤ 1 / t := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le htpos (by linarith [Real.add_one_le_exp t])
    have e : t ^ 2 / t ^ 3 = 1 / t := by
      have ht0 : t ≠ 0 := htpos.ne'
      field_simp
    have h3 : (1 + lam 0) / t ≤ r := by
      rw [div_le_iff₀ htpos]
      linarith
    have h4 : Real.exp (-t) + lam 0 * (1 / t) ≤ (1 + lam 0) / t := by
      rw [add_div, mul_one_div]
      linarith
    have hmem : (t, t ^ 3) ∈ gapEx2Dom := pow_pos htpos 3
    refine (dualFn_le_lagrangian gapEx2 gapEx2Dom hmem).trans ?_
    rw [gapEx2_lagrangian, EReal.coe_le_coe_iff]
    simp only
    rw [e]
    linarith

/-- **Proposition (two problems with a positive gap), second problem.** The problem
"minimize `e^{-x}` subject to `x² / y ≤ 0`" on `D = {(x, y) : y > 0}` is convex and has `p* = 1`
and `d* = 0`. -/
@[book "prop:ldual-positive-gap"]
theorem gapEx2_values :
    (Convex ℝ gapEx2Dom ∧ ConvexOn ℝ gapEx2Dom gapEx2.f ∧ ∀ i, ConvexOn ℝ gapEx2Dom (gapEx2.g i)) ∧
      primalVal gapEx2 gapEx2Dom = 1 ∧ dualVal gapEx2 gapEx2Dom = 0 := by
  have hD : Convex ℝ gapEx2Dom := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.2 := hx
    have hy' : 0 < y.2 := hy
    change 0 < a * x.2 + b * y.2
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_mul, one_mul, zero_add]
      exact hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
  refine ⟨⟨hD, ⟨hD, fun x _ y _ a b ha hb hab => ?_⟩, fun i => ?_⟩, ?_, ?_⟩
  · calc gapEx2.f (a • x + b • y) = Real.exp (a • -x.1 + b • -y.1) := by
          change Real.exp (-(a • x + b • y).1) = _
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          congr 1
          ring
      _ ≤ a • Real.exp (-x.1) + b • Real.exp (-y.1) :=
          convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  · have h := Cvxf.perspective (E := ℝ) (even_two.convexOn_pow (𝕜 := ℝ))
    have hset : (univ ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) = gapEx2Dom := by
      ext z
      simp [gapEx2Dom]
    rw [hset] at h
    refine h.congr fun z hz => ?_
    have hz2 : 0 < z.2 := hz
    have hz' : z.2 ≠ 0 := hz2.ne'
    change z.2 * (z.2⁻¹ • z.1) ^ 2 = z.1 ^ 2 / z.2
    rw [smul_eq_mul]
    field_simp
  · apply le_antisymm
    · have h01 : ((0 : ℝ), (1 : ℝ)) ∈ gapEx2Dom ∩ gapEx2.feasible :=
        ⟨show (0 : ℝ) < 1 from one_pos, fun _ => by simp [gapEx2], fun j => j.elim0⟩
      refine (primalVal_le gapEx2 gapEx2Dom h01).trans ?_
      simp [gapEx2]
    · refine le_iInf₂ fun z hz => ?_
      have hz1 : 0 < z.2 := hz.1
      have h1 : z.1 ^ 2 / z.2 ≤ 0 := hz.2.1 0
      have h2 : z.1 ^ 2 ≤ 0 := by rwa [div_le_iff₀ hz1, zero_mul] at h1
      have h3 : z.1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _))
      rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      change 1 ≤ Real.exp (-z.1)
      rw [h3, neg_zero, Real.exp_zero]
  · apply le_antisymm
    · exact iSup₂_le fun lam hlam => iSup_le fun nu => gapEx2_dualFn_le lam (hlam 0) nu
    · refine le_iSup_of_le 0 (le_iSup_of_le (fun _ => le_rfl) (le_iSup_of_le 0 ?_))
      unfold dualFn
      refine le_iInf₂ fun z _ => ?_
      rw [EReal.coe_nonneg, gapEx2_lagrangian, Pi.zero_apply, zero_mul, add_zero]
      positivity

end Examples

section SVM

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {N : ℕ}

/-- **Definition (support vector machine).** The support vector machine with the hard margin for
the labelled points `(a_k, y_k)` is the problem "minimize `‖w‖² / 2` subject to
`y_k (⟨w, a_k⟩ + β) ≥ 1` for `k = 1, ..., N`", in the variables `w` and `β ∈ ℝ`.

In Lean: a problem on `F × ℝ` with the constraints `1 - y_k (⟨w, a_k⟩ + β) ≤ 0`. -/
@[book "def:ldual-svm"]
noncomputable def svm (pts : Fin N → F) (lbl : Fin N → ℝ) : Problem (F × ℝ) N 0 where
  f z := ‖z.1‖ ^ 2 / 2
  g k z := 1 - lbl k * (⟪z.1, pts k⟫ + z.2)
  h j := j.elim0

/-- A new point `a` gets the label `sign(⟨w, a⟩ + β)`. -/
@[book "def:ldual-svm"]
noncomputable def svmLabel (w : F) (β : ℝ) (a : F) : ℝ :=
  Real.sign (⟪w, a⟫ + β)

end SVM

/-- **Exercise (weak duality in Lean).** For `f, g : ℝ → ℝ`, `λ ≥ 0` and `x` with
`g(x) ≤ 0`, `inf_y (f(y) + λ g(y)) ≤ f(x)`. -/
theorem weak_duality_real (f g : ℝ → ℝ) (lam x : ℝ) (hlam : 0 ≤ lam) (hx : g x ≤ 0)
    (hb : BddBelow (Set.range fun y => f y + lam * g y)) : ⨅ y, (f y + lam * g y) ≤ f x :=
  (ciInf_le hb x).trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hlam hx])

end Math3.C4.Ldual
