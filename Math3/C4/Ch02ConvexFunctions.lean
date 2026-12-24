/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Module
import Math3.Core

/-!
# C4 Chapter 2: Convex functions

This module states and proves results of Chapter 2 of the volume C4.

* Extended-valued convex functions, indicator functions, epigraphs and sublevel sets.
* Log-sum-exp and its convexity.
* Sums, affine substitution, suprema, partial minimization, the perspective and composition.
* The conditions of the first order, monotone derivatives, and minimizers of convex functions.
* Strong convexity, L-smooth functions, the quadratic lower bound and the descent lemma.
* Continuity on the interior of the domain.
* Subgradients, the subdifferential of a differentiable function, optimality by subgradients,
  the convex conjugate and equality in the Fenchel-Young inequality.
* Quasiconvex and log-concave functions.

Not stated here: the test with the Hessian and the bounds on the Hessian, cocoercive gradients,
the existence of subgradients, the rules of calculus for subdifferentials and the theorem on the
biconjugate. Of `prop:cvxf-log-sum-exp` only the convexity is stated, and of
`thm:cvxf-continuity` only the continuity.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Cvxf

open Set Filter Topology
open scoped RealInnerProductSpace

section Extended

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The domain `dom f = {x : f(x) < ∞}` of an extended-valued function. -/
@[book "def:cvxf-extended"]
def dom (f : E → WithTop ℝ) : Set E :=
  {x | f x ≠ ⊤}

/-- The real values of an extended-valued function (with the value `0` off the domain). -/
def realPart (f : E → WithTop ℝ) (x : E) : ℝ :=
  WithTop.untopD 0 (f x)

/-- **Definition (extended-valued convex function).** A function
`f : ℝ^n → ℝ ∪ {+∞}` is convex when the inequality of convexity holds for all `x, y ∈ ℝ^n`.
Its domain is the set `dom f = {x : f(x) < ∞}`. The function is proper when its domain is not
empty.

In Lean: with the conventions on `+∞`, the inequality for all `x, y` says that `dom f` is convex
and that `f` is convex on `dom f`. -/
@[book "def:cvxf-extended"]
def ExtConvex (f : E → WithTop ℝ) : Prop :=
  ConvexOn ℝ (dom f) (realPart f)

/-- A proper function has a nonempty domain. -/
@[book "def:cvxf-extended"]
def ExtProper (f : E → WithTop ℝ) : Prop :=
  (dom f).Nonempty

open scoped Classical in
/-- **Definition (indicator function of a set).** The indicator function of a set
`C ⊆ ℝ^n` is `ι_C(x) = 0` for `x ∈ C` and `ι_C(x) = +∞` for `x ∉ C`. -/
@[book "def:cvxf-indicator"]
noncomputable def indicatorFn (C : Set E) (x : E) : WithTop ℝ :=
  if x ∈ C then 0 else ⊤

/-- **Definition (epigraph).** The epigraph of `f : ℝ^n → ℝ ∪ {+∞}` is the set
`epi f = {(x, s) ∈ ℝ^n × ℝ : f(x) ≤ s}`. -/
@[book "def:cvxf-epigraph"]
def epi (f : E → WithTop ℝ) : Set (E × ℝ) :=
  {p | f p.1 ≤ (p.2 : WithTop ℝ)}

omit [AddCommGroup E] [Module ℝ E] in
theorem mem_epi (f : E → WithTop ℝ) (p : E × ℝ) :
    p ∈ epi f ↔ p.1 ∈ dom f ∧ realPart f p.1 ≤ p.2 := by
  change f p.1 ≤ (p.2 : WithTop ℝ) ↔ f p.1 ≠ ⊤ ∧ WithTop.untopD 0 (f p.1) ≤ p.2
  cases f p.1 with
  | top => simp
  | coe a => simp

/-- **Proposition (a function is convex exactly when its epigraph is).** A function
`f : ℝ^n → ℝ ∪ {+∞}` is convex if and only if `epi f` is a convex subset of `ℝ^(n+1)`. -/
@[book "prop:cvxf-epigraph-convex"]
theorem extConvex_iff_convex_epi (f : E → WithTop ℝ) : ExtConvex f ↔ Convex ℝ (epi f) := by
  have h : epi f = {p : E × ℝ | p.1 ∈ dom f ∧ realPart f p.1 ≤ p.2} := by
    ext p
    exact mem_epi f p
  rw [h]
  exact convexOn_iff_convex_epigraph

/-- **Definition (sublevel set).** The sublevel set of `f` at the level `α` is
`{x : f(x) ≤ α}`. -/
@[book "def:cvxf-sublevel-set"]
def sublevel {β : Type*} [LE β] (f : E → β) (α : β) : Set E :=
  {x | f x ≤ α}

end Extended

section LogSumExp

/-- **Definition (log-sum-exp).** The log-sum-exp function is
`lse(x) = log (e^{x_1} + ... + e^{x_n})` for `x ∈ ℝ^n`. -/
@[book "def:cvxf-log-sum-exp"]
noncomputable def lse {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.log (∑ i, Real.exp (x i))

/-- **Proposition (log-sum-exp is convex).** Let `p = p(x)` be the vector with the entries
`p_i = e^{x_i} / ∑_j e^{x_j}`. Then `∇ lse(x) = p` and `∇² lse(x) = diag(p) - p pᵀ`, and this
matrix is positive semidefinite. So `lse` is convex.

In Lean: the convexity of `lse`, proved with the weighted inequality of the arithmetic and
geometric means.

Partial: The gradient and the Hessian of `lse` are not computed here. Only the final claim,
that `lse` is convex, is proved. -/
@[book "prop:cvxf-log-sum-exp"]
theorem convexOn_lse (n : ℕ) : ConvexOn ℝ univ (lse (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lse]
  have hSx : 0 < ∑ i, Real.exp (x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hSy : 0 < ∑ i, Real.exp (y i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hSa : 0 < (∑ i, Real.exp (x i)) ^ a := Real.rpow_pos_of_pos hSx a
  have hSb : 0 < (∑ i, Real.exp (y i)) ^ b := Real.rpow_pos_of_pos hSy b
  have hi : ∀ i, Real.exp ((a • x + b • y) i) ≤
      (∑ i, Real.exp (x i)) ^ a * (∑ i, Real.exp (y i)) ^ b *
        (a * (Real.exp (x i) / ∑ i, Real.exp (x i)) +
          b * (Real.exp (y i) / ∑ i, Real.exp (y i))) := by
    intro i
    have hu : 0 ≤ Real.exp (x i) / ∑ i, Real.exp (x i) := by positivity
    have hv : 0 ≤ Real.exp (y i) / ∑ i, Real.exp (y i) := by positivity
    have amgm := Real.geom_mean_le_arith_mean2_weighted ha hb hu hv hab
    rw [Real.div_rpow (Real.exp_pos _).le hSx.le, Real.div_rpow (Real.exp_pos _).le hSy.le]
      at amgm
    have e : Real.exp ((a • x + b • y) i) = Real.exp (x i) ^ a * Real.exp (y i) ^ b := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have e2 : Real.exp (x i) ^ a * Real.exp (y i) ^ b =
        (∑ i, Real.exp (x i)) ^ a * (∑ i, Real.exp (y i)) ^ b *
          (Real.exp (x i) ^ a / (∑ i, Real.exp (x i)) ^ a *
            (Real.exp (y i) ^ b / (∑ i, Real.exp (y i)) ^ b)) := by
      field_simp
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left amgm (by positivity)
  have key : ∑ i, Real.exp ((a • x + b • y) i) ≤
      (∑ i, Real.exp (x i)) ^ a * (∑ i, Real.exp (y i)) ^ b := by
    calc ∑ i, Real.exp ((a • x + b • y) i)
        ≤ ∑ i, (∑ i, Real.exp (x i)) ^ a * (∑ i, Real.exp (y i)) ^ b *
            (a * (Real.exp (x i) / ∑ i, Real.exp (x i)) +
              b * (Real.exp (y i) / ∑ i, Real.exp (y i))) := Finset.sum_le_sum fun i _ => hi i
      _ = (∑ i, Real.exp (x i)) ^ a * (∑ i, Real.exp (y i)) ^ b *
            (a * ((∑ i, Real.exp (x i)) / ∑ i, Real.exp (x i)) +
              b * ((∑ i, Real.exp (y i)) / ∑ i, Real.exp (y i))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
      _ = (∑ i, Real.exp (x i)) ^ a * (∑ i, Real.exp (y i)) ^ b := by
          rw [div_self hSx.ne', div_self hSy.ne', mul_one, mul_one, hab, mul_one]
  have hpos : 0 < ∑ i, Real.exp ((a • x + b • y) i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  calc lse (a • x + b • y) = Real.log (∑ i, Real.exp ((a • x + b • y) i)) := rfl
    _ ≤ Real.log ((∑ i, Real.exp (x i)) ^ a * (∑ i, Real.exp (y i)) ^ b) :=
        Real.log_le_log hpos key
    _ = a • lse x + b • lse y := by
        rw [Real.log_mul hSa.ne' hSb.ne', Real.log_rpow hSx, Real.log_rpow hSy]
        rfl

end LogSumExp

section Operations

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Proposition (sums and affine substitution), part 1.** If `f_1, ..., f_k` are convex and
`w_1, ..., w_k ≥ 0`, then `w_1 f_1 + ... + w_k f_k` is convex. -/
@[book "prop:cvxf-operations"]
theorem weighted_sum {ι : Type*} (t : Finset ι) {s : Set E} (hs : Convex ℝ s)
    (f : ι → E → ℝ) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x => ∑ i ∈ t, w i * f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact convexOn_const 0 hs
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((hf j (Finset.mem_insert_self j t)).smul (hw j (Finset.mem_insert_self j t))).add
      (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Proposition (sums and affine substitution), part 2.** If `f` is convex, `A` is a matrix
and `b` a vector, then `g(x) = f(Ax + b)` is convex.

In Lean: `x ↦ Ax + b` is an affine map `g`, and `f` is convex on its domain `s`; then `f ∘ g`
is convex on `g⁻¹(s)`. -/
@[book "prop:cvxf-operations"]
theorem affine_comp {F : Type*} [AddCommGroup F] [Module ℝ F] (g : E →ᵃ[ℝ] F) {s : Set F}
    {f : F → ℝ} (hf : ConvexOn ℝ s f) : ConvexOn ℝ (g ⁻¹' s) (f ∘ g) :=
  hf.comp_affineMap g

/-- **Proposition (the supremum of convex functions is convex).** Let `f_i` be convex for each
`i` in a set `I`, which may be infinite. Then `f(x) = sup_i f_i(x)` is convex.

In Lean: the values `f_i(x)` are bounded above, so that the supremum is a real number. -/
@[book "prop:cvxf-supremum"]
theorem iSup_convex {ι : Type*} [Nonempty ι] {s : Set E} (hs : Convex ℝ s) {f : ι → E → ℝ}
    (hf : ∀ i, ConvexOn ℝ s (f i)) (hb : ∀ x ∈ s, BddAbove (range fun i => f i x)) :
    ConvexOn ℝ s (fun x => ⨆ i, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb' hab => ciSup_le fun i => ?_⟩
  have h1 := le_ciSup (hb x hx) i
  have h2 := le_ciSup (hb y hy) i
  calc f i (a • x + b • y) ≤ a • f i x + b • f i y := (hf i).2 hx hy ha hb' hab
    _ ≤ a • (⨆ j, f j x) + b • (⨆ j, f j y) := by
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb')

/-- **Proposition (partial minimization).** Let `f(x, y)` be convex on `ℝ^n × ℝ^m`, and let
`g(x) = inf_y f(x, y)`. If `g(x) > -∞` for all `x`, then `g` is convex. -/
@[book "prop:cvxf-partial-min"]
theorem partial_min {F : Type*} [AddCommGroup F] [Module ℝ F] [Nonempty F] {f : E × F → ℝ}
    (hf : ConvexOn ℝ univ f) (hb : ∀ x, BddBelow (range fun y => f (x, y))) :
    ConvexOn ℝ univ (fun x => ⨅ y, f (x, y)) := by
  refine ⟨convex_univ, fun x1 _ x2 _ a b ha hb' hab => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y1, hy1⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ y, f (x1, y)) hε)
  obtain ⟨y2, hy2⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ y, f (x2, y)) hε)
  have h1 := ciInf_le (hb (a • x1 + b • x2)) (a • y1 + b • y2)
  have h2 := hf.2 (mem_univ (x1, y1)) (mem_univ (x2, y2)) ha hb' hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hy1.le ha
  have h4 := mul_le_mul_of_nonneg_left hy2.le hb'
  have h5 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- **Proposition (the perspective of a convex function).** Let `f` be convex. Then its
perspective `g(x, s) = s f(x / s)`, for `s > 0`, is convex on `ℝ^n × (0, ∞)`. -/
@[book "prop:cvxf-perspective"]
theorem perspective {f : E → ℝ} (hf : ConvexOn ℝ univ f) :
    ConvexOn ℝ (univ ×ˢ Ioi 0) (fun p : E × ℝ => p.2 * f (p.2⁻¹ • p.1)) := by
  refine ⟨convex_univ.prod (convex_Ioi 0), ?_⟩
  rintro ⟨x1, s1⟩ ⟨-, hs1⟩ ⟨x2, s2⟩ ⟨-, hs2⟩ a b ha hb hab
  change 0 < s1 at hs1
  change 0 < s2 at hs2
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  obtain ⟨s, hsdef⟩ : ∃ s, s = a * s1 + b * s2 := ⟨_, rfl⟩
  rw [← hsdef]
  have hs : 0 < s := by
    rcases eq_or_lt_of_le ha with h | h
    · have hb1 : b = 1 := by linarith
      rw [hsdef, ← h, hb1]
      linarith
    · rw [hsdef]
      have := mul_pos h hs1
      have := mul_nonneg hb hs2.le
      linarith
  have hw1 : 0 ≤ a * s1 / s := by positivity
  have hw2 : 0 ≤ b * s2 / s := by positivity
  have hw : a * s1 / s + b * s2 / s = 1 := by rw [← add_div, ← hsdef, div_self hs.ne']
  have hv : s⁻¹ • (a • x1 + b • x2) =
      (a * s1 / s) • (s1⁻¹ • x1) + (b * s2 / s) • (s2⁻¹ • x2) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · field_simp
    · field_simp
  have hc := hf.2 (mem_univ (s1⁻¹ • x1)) (mem_univ (s2⁻¹ • x2)) hw1 hw2 hw
  simp only [smul_eq_mul] at hc
  have e1 : s * (a * s1 / s) = a * s1 := by field_simp
  have e2 : s * (b * s2 / s) = b * s2 := by field_simp
  rw [hv]
  calc s * f ((a * s1 / s) • (s1⁻¹ • x1) + (b * s2 / s) • (s2⁻¹ • x2))
      ≤ s * ((a * s1 / s) * f (s1⁻¹ • x1) + (b * s2 / s) * f (s2⁻¹ • x2)) :=
        mul_le_mul_of_nonneg_left hc hs.le
    _ = (s * (a * s1 / s)) * f (s1⁻¹ • x1) + (s * (b * s2 / s)) * f (s2⁻¹ • x2) := by ring
    _ = a * (s1 * f (s1⁻¹ • x1)) + b * (s2 * f (s2⁻¹ • x2)) := by rw [e1, e2]; ring

/-- **Proposition (composition rules), part 1.** Let `g : ℝ^n → ℝ` and `h : ℝ → ℝ`, and let
`f = h ∘ g`. If `g` is convex and `h` is convex and nondecreasing, then `f` is convex. -/
@[book "prop:cvxf-composition"]
theorem comp_monotone {g : E → ℝ} {h : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    (hh : ConvexOn ℝ univ h) (hm : Monotone h) : ConvexOn ℝ univ (h ∘ g) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab =>
    (hm (hg.2 (mem_univ x) (mem_univ y) ha hb hab)).trans
      (hh.2 (mem_univ _) (mem_univ _) ha hb hab)⟩

/-- **Proposition (composition rules), part 2.** If `g` is concave and `h` is convex and
nonincreasing, then `f = h ∘ g` is convex. -/
@[book "prop:cvxf-composition"]
theorem comp_antitone {g : E → ℝ} {h : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (hh : ConvexOn ℝ univ h) (hm : Antitone h) : ConvexOn ℝ univ (h ∘ g) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab =>
    (hm (hg.2 (mem_univ x) (mem_univ y) ha hb hab)).trans
      (hh.2 (mem_univ _) (mem_univ _) ha hb hab)⟩

end Operations

section FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `t ↦ f(x + t v)`. -/
theorem hasDerivAt_dir {f : E → ℝ} {x v : E} {t : ℝ}
    (hd : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact HasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt h1

/-- A convex function lies above its tangent: `f(y) ≥ f(x) + Df(x)(y - x)`. Only the
differentiability at `x` is used. -/
theorem fderiv_le_of_convexOn {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) (hd : DifferentiableAt ℝ f x) :
    f x + fderiv ℝ f x (y - x) ≤ f y := by
  have hφ := hasDerivAt_dir (f := f) (x := x) (v := y - x) (t := 0) (by rwa [zero_smul, add_zero])
  rw [zero_smul, add_zero] at hφ
  have hlim := hφ.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • ((fun s : ℝ => f (x + s • (y - x))) (0 + t) -
      (fun s : ℝ => f (x + s • (y - x))) 0) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hc := hf.2 hx hy (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    have he : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [he] at hc
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    simp only [smul_eq_mul] at hc
    rw [inv_mul_le_iff₀ ht0]
    linarith
  have := le_of_tendsto hlim hev
  linarith

theorem combo_sub_eq_zero (x y : E) {a b : ℝ} (hab : a + b = 1) :
    a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
  obtain rfl : a = 1 - b := by linarith
  module

theorem fderiv_combo (L : E →L[ℝ] ℝ) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    a * L (x - (a • x + b • y)) + b * L (y - (a • x + b • y)) = 0 := by
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add,
    combo_sub_eq_zero x y hab, map_zero]

/-- **Theorem (condition of the first order), part 1.** The function `f` is convex if and
only if `f(y) ≥ f(x) + ⟨∇f(x), y - x⟩` for all `x, y ∈ C`.

In Lean: `⟨∇f(x), v⟩` is the derivative `fderiv ℝ f x v`, and `f` is differentiable at each
point of the convex set `C`. -/
@[book "thm:cvxf-first-order"]
theorem first_order {C : Set E} (hC : Convex ℝ C) {f : E → ℝ}
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    ConvexOn ℝ C f ↔ ∀ x ∈ C, ∀ y ∈ C, f x + fderiv ℝ f x (y - x) ≤ f y := by
  constructor
  · intro hf x hx y hy
    exact fderiv_le_of_convexOn hf hx hy (hd x hx)
  · intro h
    refine ⟨hC, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := hC hx hy ha hb hab
    have h1 := mul_le_mul_of_nonneg_left (h _ hz x hx) ha
    have h2 := mul_le_mul_of_nonneg_left (h _ hz y hy) hb
    have hD := fderiv_combo (fderiv ℝ f (a • x + b • y)) x y hab
    have hf1 : f (a • x + b • y) = a * f (a • x + b • y) + b * f (a • x + b • y) := by
      rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- **Theorem (condition of the first order), part 2.** The function `f` is strictly convex if
and only if the inequality of the first order is strict for all `x ≠ y`. -/
@[book "thm:cvxf-first-order"]
theorem first_order_strict {C : Set E} (hC : Convex ℝ C) {f : E → ℝ}
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    StrictConvexOn ℝ C f ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → f x + fderiv ℝ f x (y - x) < f y := by
  constructor
  · intro hf x hx y hy hxy
    have hm := hf.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hmC := hC hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h1 := fderiv_le_of_convexOn hf.convexOn hx hmC (hd x hx)
    have he : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - x = (1 / 2 : ℝ) • (y - x) := by module
    rw [he, map_smul, smul_eq_mul] at h1
    simp only [smul_eq_mul] at hm
    linarith
  · intro h
    refine ⟨hC, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hz := hC hx hy ha.le hb.le hab
    have ha' : a = 1 - b := by linarith
    have hzx : a • x + b • y ≠ x := by
      intro he
      have h0 : b • (y - x) = (a • x + b • y) - x := by rw [ha']; module
      rw [he, sub_self] at h0
      rcases smul_eq_zero.1 h0 with h0 | h0
      · exact hb.ne' h0
      · exact hxy (sub_eq_zero.1 h0).symm
    have hzy : a • x + b • y ≠ y := by
      intro he
      have h0 : a • (x - y) = (a • x + b • y) - y := by rw [ha']; module
      rw [he, sub_self] at h0
      rcases smul_eq_zero.1 h0 with h0 | h0
      · exact ha.ne' h0
      · exact hxy (sub_eq_zero.1 h0)
    have h1 := mul_lt_mul_of_pos_left (h _ hz x hx hzx) ha
    have h2 := mul_lt_mul_of_pos_left (h _ hz y hy hzy) hb
    have hD := fderiv_combo (fderiv ℝ f (a • x + b • y)) x y hab
    have hf1 : f (a • x + b • y) = a * f (a • x + b • y) + b * f (a • x + b • y) := by
      rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- **Proposition (convexity and monotone gradients).** The function `f` is convex if and only
if `⟨∇f(x) - ∇f(y), x - y⟩ ≥ 0` for all `x, y ∈ C`.

In Lean: `C` is open and convex and `f` is differentiable at each point of `C`. -/
@[book "prop:cvxf-monotone-gradient"]
theorem monotone_gradient {C : Set E} (hC : Convex ℝ C) {f : E → ℝ}
    (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) :
    ConvexOn ℝ C f ↔ ∀ x ∈ C, ∀ y ∈ C, 0 ≤ (fderiv ℝ f x - fderiv ℝ f y) (x - y) := by
  constructor
  · intro hf x hx y hy
    have h1 := fderiv_le_of_convexOn hf hx hy (hd x hx)
    have h2 := fderiv_le_of_convexOn hf hy hx (hd y hy)
    have e : fderiv ℝ f x (y - x) = -fderiv ℝ f x (x - y) := by rw [← map_neg, neg_sub]
    rw [sub_apply]
    linarith
  · intro hmono
    refine ⟨hC, fun x hx y hy a b ha hb hab => ?_⟩
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ C := by
      intro t ht
      have he : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [he]
      exact hC hx hy (by linarith [ht.2]) ht.1 (by ring)
    have hg : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => f (x + t • (y - x))) := by
      refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) ?_ ?_ ?_
      · intro t ht
        exact (hasDerivAt_dir (hd _ (hp t ht))).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_dir (hd _ (hp t (Ioo_subset_Icc_self ht)))).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs t ht hst
        rw [(hasDerivAt_dir (hd _ (hp s (Ioo_subset_Icc_self hs)))).deriv,
          (hasDerivAt_dir (hd _ (hp t (Ioo_subset_Icc_self ht)))).deriv]
        have hm := hmono _ (hp t (Ioo_subset_Icc_self ht)) _ (hp s (Ioo_subset_Icc_self hs))
        have he : x + t • (y - x) - (x + s • (y - x)) = (t - s) • (y - x) := by module
        rw [he, map_smul, smul_eq_mul, sub_apply] at hm
        rcases eq_or_lt_of_le hst with h | h
        · rw [h]
        · have hts : 0 < t - s := by linarith
          have := (mul_nonneg_iff_of_pos_left hts).1 hm
          linarith
    have h01 := hg.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      ha hb hab
    have he : x + (a • (0 : ℝ) + b • (1 : ℝ)) • (y - x) = a • x + b • y := by
      rw [show a = 1 - b by linarith]
      module
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h01
    rw [← he]
    simpa using h01

end FirstOrder

section Minimizers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition (local minima of convex functions are global), part 1.** Each local minimum
of a convex function is a global minimum.

In Lean: `f` is convex on its domain `s`, and `x⋆` is a local minimum of `f` on `s`. -/
@[book "prop:cvxf-minimizers"]
theorem local_min_global {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) {x : E} (hx : x ∈ s)
    (hloc : IsLocalMinOn f s x) : IsMinOn f s x :=
  IsMinOn.of_isLocalMinOn_of_convexOn hx hloc hf

/-- **Proposition (local minima of convex functions are global), part 2.** The set of the
global minimizers is convex. -/
@[book "prop:cvxf-minimizers"]
theorem convex_minimizers {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) :
    Convex ℝ {x | x ∈ s ∧ IsMinOn f s x} := by
  rintro x ⟨hx, hmx⟩ y ⟨hy, hmy⟩ a b ha hb hab
  refine ⟨hf.1 hx hy ha hb hab, isMinOn_iff.2 fun w hw => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmx w hw) ha
  have h2 := mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmy w hw) hb
  have hc := hf.2 hx hy ha hb hab
  have h3 : a * f w + b * f w = f w := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hc
  linarith

/-- **Proposition (local minima of convex functions are global), part 3.** If `f` is strictly
convex on `dom f`, it has at most one minimizer. -/
@[book "prop:cvxf-minimizers"]
theorem minimizer_unique {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) (hmx : IsMinOn f s x) (hmy : IsMinOn f s y) : x = y := by
  by_contra hxy
  have hc := hf.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hm := isMinOn_iff.1 hmx _ (hf.1 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h2 := isMinOn_iff.1 hmx y hy
  have h3 := isMinOn_iff.1 hmy x hx
  simp only [smul_eq_mul] at hc
  linarith

/-- **Proposition (local minima of convex functions are global), part 4.** If `f` is
differentiable on an open convex set `C`, then `x⋆ ∈ C` minimizes `f` on `C` exactly when
`∇f(x⋆) = 0`. -/
@[book "prop:cvxf-minimizers"]
theorem isMinOn_iff_fderiv_eq_zero {C : Set E} (hCo : IsOpen C) {f : E → ℝ}
    (hf : ConvexOn ℝ C f) (hd : ∀ x ∈ C, DifferentiableAt ℝ f x) {x : E} (hx : x ∈ C) :
    IsMinOn f C x ↔ fderiv ℝ f x = 0 := by
  constructor
  · intro h
    exact (h.isLocalMin (hCo.mem_nhds hx)).fderiv_eq_zero
  · intro h0
    refine isMinOn_iff.2 fun y hy => ?_
    have := fderiv_le_of_convexOn hf hx hy (hd x hx)
    rw [h0, zero_apply, add_zero] at this
    exact this

/-- **Theorem (convex functions are continuous).** A convex function `f` is continuous on the
interior of `dom f`. More precisely, each interior point `x` has a ball `B(x, 2r)` in the
domain on which `f ≤ M`, and `f` is Lipschitz with the constant `2 (M - f(x)) / r` on
`B(x, r)`.

In Lean: Mathlib's `ConvexOn.continuousOn_interior`.

Partial: The Lipschitz bound with the constant `2 (M - f(x)) / r` is not proved here. Only the
continuity on the interior of the domain is stated. -/
@[book "thm:cvxf-continuity"]
theorem continuousOn_interior [FiniteDimensional ℝ E] {s : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ s f) : ContinuousOn f (interior s) :=
  hf.continuousOn_interior

/-- **Definition (L-smooth function).** Let `L > 0`. The function `f` is L-smooth when its
gradient is a Lipschitz map with the constant `L`: `‖∇f(x) - ∇f(y)‖ ≤ L ‖x - y‖`.

In Lean: `f` is differentiable and its derivative `fderiv ℝ f`, the gradient as a linear form,
is Lipschitz with the constant `L` for the operator norm. -/
@[book "def:cvxf-l-smooth"]
def IsLSmooth (L : ℝ) (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖

/-- The auxiliary function of the descent lemma. -/
noncomputable def descentAux (f : E → ℝ) (L : ℝ) (x y : E) (t : ℝ) : ℝ :=
  f (x + t • (y - x)) - t * fderiv ℝ f x (y - x) - L / 2 * t ^ 2 * ‖y - x‖ ^ 2

theorem hasDerivAt_descentAux {f : E → ℝ} (hd : Differentiable ℝ f) (L : ℝ) (x y : E)
    (t : ℝ) : HasDerivAt (descentAux f L x y)
      (fderiv ℝ f (x + t • (y - x)) (y - x) - 1 * fderiv ℝ f x (y - x) -
        L / 2 * ((2 : ℕ) * t ^ (2 - 1)) * ‖y - x‖ ^ 2) t :=
  ((hasDerivAt_dir (hd _)).sub ((hasDerivAt_id' t).mul_const (fderiv ℝ f x (y - x)))).sub
    (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2))

/-- **Theorem (descent lemma).** Let `f` be L-smooth. Then for all `x, y`,
`f(y) ≤ f(x) + ⟨∇f(x), y - x⟩ + (L / 2) ‖y - x‖²`. -/
@[book "thm:cvxf-descent-lemma"]
theorem descent_lemma {f : E → ℝ} {L : ℝ} (hf : IsLSmooth L f) (x y : E) :
    f y ≤ f x + fderiv ℝ f x (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  have hanti : AntitoneOn (descentAux f L x y) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · intro t _
      exact (hasDerivAt_descentAux hf.1 L x y t).continuousAt.continuousWithinAt
    · intro t _
      exact (hasDerivAt_descentAux hf.1 L x y t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_descentAux hf.1 L x y t).deriv]
      have h1 : fderiv ℝ f (x + t • (y - x)) (y - x) - fderiv ℝ f x (y - x) ≤
          ‖fderiv ℝ f (x + t • (y - x)) - fderiv ℝ f x‖ * ‖y - x‖ := by
        rw [← sub_apply]
        exact (le_abs_self _).trans (by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _)
      have h2 := hf.2 (x + t • (y - x)) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (y - x))
      simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
      nlinarith
  have h := hanti (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    zero_le_one
  simp only [descentAux, zero_smul, add_zero, one_smul, add_sub_cancel, zero_mul, sub_zero,
    one_mul, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  linarith

end Minimizers

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Definition (strongly convex function).** Let `μ > 0`. The function `f` is strongly convex
with the modulus `μ` when `f(x) - (μ / 2) ‖x‖²` is convex. -/
@[book "def:cvxf-strongly-convex"]
def IsStronglyConvex (s : Set F) (μ : ℝ) (f : F → ℝ) : Prop :=
  ConvexOn ℝ s (fun x => f x - μ / 2 * ‖x‖ ^ 2)

/-- The definition agrees with Mathlib's `StrongConvexOn`. -/
theorem isStronglyConvex_iff (s : Set F) (μ : ℝ) (f : F → ℝ) :
    IsStronglyConvex s μ f ↔ StrongConvexOn s μ f :=
  strongConvexOn_iff_convex.symm

/-- **Proposition (the quadratic lower bound).** Let `f` be strongly convex with the modulus
`μ`. Then for all `x, y`, `f(y) ≥ f(x) + ⟨∇f(x), y - x⟩ + (μ / 2) ‖y - x‖²`. -/
@[book "prop:cvxf-strong-quadratic-bound"]
theorem strong_quadratic_bound {μ : ℝ} {f : F → ℝ} (hf : IsStronglyConvex univ μ f)
    (hd : Differentiable ℝ f) (x y : F) :
    f x + fderiv ℝ f x (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hg : ∀ z, HasFDerivAt (fun x => f x - μ / 2 * ‖x‖ ^ 2)
      (fderiv ℝ f z - (μ / 2) • (2 • innerSL ℝ z)) z := fun z =>
    (hd z).hasFDerivAt.sub ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (μ / 2))
  have h := fderiv_le_of_convexOn hf (mem_univ x) (mem_univ y) (hg x).differentiableAt
  rw [(hg x).fderiv] at h
  simp only [sub_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
  have e : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  rw [e] at h
  linarith

/-- **Definition (subgradient and subdifferential).** Let `x ∈ dom f`. A vector `g` is a
subgradient of `f` at `x` when `f(y) ≥ f(x) + ⟨g, y - x⟩` for all `y`.

In Lean: `f` is real-valued on its domain `s`, and the inequality is asked for `y ∈ s` (outside
the domain it holds with `f(y) = +∞`). -/
@[book "def:cvxf-subgradient"]
def IsSubgradient (s : Set F) (f : F → ℝ) (x g : F) : Prop :=
  ∀ y ∈ s, f x + ⟪g, y - x⟫ ≤ f y

/-- The set `∂f(x)` of all subgradients of `f` at `x` is the subdifferential of `f` at `x`. -/
@[book "def:cvxf-subgradient"]
def subdiff (s : Set F) (f : F → ℝ) (x : F) : Set F :=
  {g | IsSubgradient s f x g}

/-- **Proposition (the subgradient of a differentiable function).** Let `f` be differentiable
at an interior point `x` of `dom f`. Then `∂f(x) = {∇f(x)}`.

In Lean: `f` is convex on its domain `s`. -/
@[book "prop:cvxf-subgradient-gradient"]
theorem subdiff_eq_gradient [CompleteSpace F] {s : Set F} {f : F → ℝ} (hf : ConvexOn ℝ s f)
    {x : F} (hx : x ∈ interior s) (hd : DifferentiableAt ℝ f x) :
    subdiff s f x = {gradient f x} := by
  apply Subset.antisymm
  · intro g hg
    have hv : ∀ v : F, ⟪g, v⟫ ≤ fderiv ℝ f x v := by
      intro v
      have hφ := hasDerivAt_dir (f := f) (x := x) (v := v) (t := 0) (by rwa [zero_smul, add_zero])
      rw [zero_smul, add_zero] at hφ
      have hlim := hφ.tendsto_slope_zero_right
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ s :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) x
          (by simp)).eventually_mem (mem_interior_iff_mem_nhds.1 hx)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪g, v⟫ ≤ t⁻¹ • ((fun s : ℝ => f (x + s • v)) (0 + t) -
          (fun s : ℝ => f (x + s • v)) 0) := by
        filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hts ht
        change 0 < t at ht
        have h1 := hg (x + t • v) hts
        rw [add_sub_cancel_left, inner_smul_right] at h1
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
        rw [le_inv_mul_iff₀ ht]
        linarith
      exact ge_of_tendsto hlim hev
    have h := hv (g - gradient f x)
    rw [← InnerProductSpace.toDual_symm_apply (y := fderiv ℝ f x)] at h
    change ⟪g, g - gradient f x⟫ ≤ ⟪gradient f x, g - gradient f x⟫ at h
    have h2 : ⟪g - gradient f x, g - gradient f x⟫ ≤ 0 := by
      rw [inner_sub_left]
      linarith
    exact sub_eq_zero.1 (real_inner_self_nonpos.1 h2)
  · rintro g rfl y hy
    have h := fderiv_le_of_convexOn hf (interior_subset hx) hy hd
    rw [← InnerProductSpace.toDual_symm_apply (y := fderiv ℝ f x)] at h
    exact h

/-- **Proposition (optimality by subgradients).** A point `x*` minimizes `f` if and only if
`0 ∈ ∂f(x*)`. -/
@[book "prop:cvxf-optimality-subgradient"]
theorem isMinOn_iff_zero_mem_subdiff {s : Set F} {f : F → ℝ} {x : F} :
    IsMinOn f s x ↔ (0 : F) ∈ subdiff s f x := by
  rw [isMinOn_iff]
  change _ ↔ ∀ y ∈ s, f x + ⟪(0 : F), y - x⟫ ≤ f y
  simp only [inner_zero_left, add_zero]

/-- **Definition (convex conjugate).** Let `f` be proper. Its convex conjugate is
`f*(y) = sup_{x ∈ dom f} (⟨y, x⟩ - f(x))`.

In Lean: the supremum is taken in `EReal`, where it always exists. -/
@[book "def:cvxf-conjugate"]
noncomputable def conj (s : Set F) (f : F → ℝ) (y : F) : EReal :=
  ⨆ x ∈ s, ((⟪y, x⟫ - f x : ℝ) : EReal)

/-- **Proposition (equality in Fenchel-Young).** Let `f` be convex and proper, and let
`x ∈ dom f`. Then `f(x) + f*(y) = ⟨x, y⟩` if and only if `y ∈ ∂f(x)`. -/
@[book "prop:cvxf-fenchel-young-equality"]
theorem fenchel_young_eq {s : Set F} {f : F → ℝ} {x y : F} (hx : x ∈ s) :
    (f x : EReal) + conj s f y = (⟪x, y⟫ : ℝ) ↔ y ∈ subdiff s f x := by
  have key : conj s f y = ((⟪y, x⟫ - f x : ℝ) : EReal) ↔ y ∈ subdiff s f x := by
    constructor
    · intro h z hz
      have hle : ((⟪y, z⟫ - f z : ℝ) : EReal) ≤ conj s f y :=
        le_iSup₂ (f := fun z (_ : z ∈ s) => ((⟪y, z⟫ - f z : ℝ) : EReal)) z hz
      rw [h, EReal.coe_le_coe_iff] at hle
      rw [inner_sub_right]
      linarith
    · intro h
      apply le_antisymm
      · refine iSup₂_le fun z hz => EReal.coe_le_coe_iff.2 ?_
        have := h z hz
        rw [inner_sub_right] at this
        linarith
      · exact le_iSup₂ (f := fun z (_ : z ∈ s) => ((⟪y, z⟫ - f z : ℝ) : EReal)) x hx
  rw [← key, real_inner_comm y x]
  generalize conj s f y = c
  induction c using EReal.rec with
  | bot =>
    rw [EReal.add_bot]
    exact iff_of_false (EReal.bot_ne_coe _) (EReal.bot_ne_coe _)
  | top =>
    rw [EReal.coe_add_top]
    exact iff_of_false (EReal.top_ne_coe _) (EReal.top_ne_coe _)
  | coe c =>
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    constructor <;> intro h <;> linarith

end InnerProduct

section Quasi

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Definition (quasiconvex function).** A function `f` is quasiconvex when all its sublevel
sets `{x : f(x) ≤ α}` are convex.

In Lean: this is Mathlib's `QuasiconvexOn ℝ s f` on the domain `s`. -/
@[book "def:cvxf-quasiconvex"]
def IsQuasiconvex (s : Set E) (f : E → ℝ) : Prop :=
  ∀ α, Convex ℝ {x | x ∈ s ∧ f x ≤ α}

theorem isQuasiconvex_iff (s : Set E) (f : E → ℝ) : IsQuasiconvex s f ↔ QuasiconvexOn ℝ s f :=
  Iff.rfl

/-- **Proposition (a test for quasiconvexity).** A function `f` is quasiconvex if and only if
for all `x, y` and `0 ≤ t ≤ 1`, `f((1 - t) x + t y) ≤ max (f(x), f(y))`. -/
@[book "prop:cvxf-quasiconvex-max"]
theorem quasiconvex_iff_max (f : E → ℝ) :
    QuasiconvexOn ℝ univ f ↔ ∀ x y : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f ((1 - t) • x + t • y) ≤ max (f x) (f y) := by
  rw [quasiconvexOn_iff_le_max]
  constructor
  · rintro ⟨-, h⟩ x y t ht0 ht1
    exact h (mem_univ x) (mem_univ y) (by linarith) ht0 (by ring)
  · intro h
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := h x y b hb (by linarith)
    rwa [show 1 - b = a by linarith] at this

/-- **Definition (log-concave function).** A function `f : ℝ^n → [0, ∞)` is log-concave when
`log f` is concave, with `log 0 = -∞`. Equivalently, for all `x, y` and `0 ≤ t ≤ 1`,
`f((1 - t) x + t y) ≥ f(x)^{1 - t} f(y)^t`.

In Lean: the second form, with real powers. -/
@[book "def:cvxf-log-concave"]
def IsLogConcave (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x y : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

end Quasi

/-- **Exercise (a convex function in Lean).** The function `x ↦ x² + ‖x‖` is convex on `ℝ`. -/
theorem convexOn_sq_add_norm :
    ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2 + ‖x‖) :=
  (Even.convexOn_pow even_two).add convexOn_univ_norm

end Math3.C4.Cvxf
