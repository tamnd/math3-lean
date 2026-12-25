/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Math3.C4.Ch01ConvexSets
import Math3.C4.Ch02ConvexFunctions
import Math3.Core

/-!
# C4 Chapter 10: Proximal methods

This module states and proves results of Chapter 10 of the volume C4.

* The proximal operator, its subgradient condition, its fixed points and the indicator case.
* Soft thresholding, the proximal operator of the `ℓ_1` norm and separable sums.
* Firmly nonexpansive maps, the Moreau envelope and the Huber function.
* The proximal gradient method, the lasso, FISTA and ADMM in the scaled form.

Not stated here: the routines of the chapter (the subgradient method, ISTA, the lasso path,
FISTA and ADMM), the rate of the subgradient method, the existence of the proximal point, the
smoothness of the Moreau envelope, the Moreau decomposition, the rates of the proximal gradient
method and of FISTA, and the convergence of ADMM.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.C4.Prox

open Set
open scoped RealInnerProductSpace Matrix

section Operator

variable {F : Type*} [NormedAddCommGroup F]

/-- **Definition (proximal operator).** Let `f` be proper, convex and closed, and let `λ > 0`.
The proximal operator of `λ f` is the map
`prox_{λf}(v) = argmin_{x ∈ ℝ^n} (f(x) + ‖x - v‖² / (2λ))`, `v ∈ ℝ^n`.

In Lean: a function with the value `+∞` is a real function `f` on its domain `s`, `ℝ^n` is a
real normed space, and `IsProx s f λ v p` says that `p ∈ s` minimizes
`f(x) + ‖x - v‖² / (2λ)` over `s`. -/
@[book "def:prox-operator"]
def IsProx (s : Set F) (f : F → ℝ) (lam : ℝ) (v p : F) : Prop :=
  p ∈ s ∧ ∀ x ∈ s, f p + ‖p - v‖ ^ 2 / (2 * lam) ≤ f x + ‖x - v‖ ^ 2 / (2 * lam)

open scoped Classical in
/-- **Definition (proximal operator).** The map `prox_{λf}`.

In Lean: `prox s f λ v` is a chosen minimizer when one exists, and `v` otherwise. -/
@[book "def:prox-operator"]
noncomputable def prox (s : Set F) (f : F → ℝ) (lam : ℝ) (v : F) : F :=
  if h : ∃ p, IsProx s f lam v p then h.choose else v

theorem prox_spec {s : Set F} {f : F → ℝ} {lam : ℝ} {v : F} (h : ∃ p, IsProx s f lam v p) :
    IsProx s f lam v (prox s f lam v) := by
  rw [prox, dite_eq_left h]
  exact h.choose_spec

/-- A real number that is at most `t c` for all `t ∈ (0, 1]`, with `c ≥ 0`, is at most `0`. -/
theorem nonpos_of_le_mul {a c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ t * c) :
    a ≤ 0 := by
  by_contra ha
  have ha' := not_le.1 ha
  have hac : 0 < a + c := by linarith
  have h1 := h (a / (a + c)) (div_pos ha' hac) ((div_le_one hac).2 (by linarith))
  rw [div_mul_eq_mul_div, le_div_iff₀ hac] at h1
  nlinarith

variable [InnerProductSpace ℝ F]

/-- **Proposition (subgradient condition).** Let `f` be proper, convex and closed, and let
`λ > 0`. Then `p = prox_{λf}(v)` if and only if `(v - p) / λ ∈ ∂f(p)`.

In Lean: `f` is a convex real function on its convex domain `s`, the subdifferential is
`Cvxf.subdiff s f p`, and `p ∈ s` is part of the condition, since `∂f(p)` is defined for
`p ∈ dom f`. -/
@[book "prop:prox-characterization"]
theorem isProx_iff {s : Set F} {f : F → ℝ} (hs : Convex ℝ s) (hf : ConvexOn ℝ s f) {lam : ℝ}
    (hlam : 0 < lam) {v p : F} :
    IsProx s f lam v p ↔ p ∈ s ∧ lam⁻¹ • (v - p) ∈ Cvxf.subdiff s f p := by
  have hexp : ∀ x, ‖x - v‖ ^ 2 = ‖p - v‖ ^ 2 + 2 * ⟪x - p, p - v⟫ + ‖x - p‖ ^ 2 := by
    intro x
    rw [show x - v = (x - p) + (p - v) by abel, norm_add_sq_real]
    ring
  have hinner : ∀ x, ⟪lam⁻¹ • (v - p), x - p⟫ = -(lam⁻¹ * ⟪x - p, p - v⟫) := by
    intro x
    have hc : ⟪p - v, x - p⟫ = ⟪x - p, p - v⟫ := real_inner_comm _ _
    rw [real_inner_smul_left, ← neg_sub p v, inner_neg_left, hc]
    ring
  have h2 : (0 : ℝ) < 2 * lam := by linarith
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, ?_⟩
    intro y hy
    rw [hinner]
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
        f p - lam⁻¹ * ⟪y - p, p - v⟫ - f y ≤ t * (‖y - p‖ ^ 2 / (2 * lam)) := by
      intro t ht0 ht1
      have hz : p + t • (y - p) ∈ s := hs.add_smul_sub_mem hp hy ⟨ht0.le, ht1⟩
      have hfz : f (p + t • (y - p)) ≤ (1 - t) * f p + t * f y := by
        have e : p + t • (y - p) = (1 - t) • p + t • y := by
          simp only [sub_smul, one_smul, smul_sub]
          abel
        rw [e]
        simpa only [smul_eq_mul] using
          hf.2 hp hy (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
      have h1 := hmin _ hz
      rw [hexp (p + t • (y - p)), add_sub_cancel_left, real_inner_smul_left, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs] at h1
      have e2 : (‖p - v‖ ^ 2 + 2 * (t * ⟪y - p, p - v⟫) + t ^ 2 * ‖y - p‖ ^ 2) / (2 * lam) =
          ‖p - v‖ ^ 2 / (2 * lam) + t * (lam⁻¹ * ⟪y - p, p - v⟫) +
            t * (t * (‖y - p‖ ^ 2 / (2 * lam))) := by
        ring
      rw [e2] at h1
      have h3 : t * (f p - lam⁻¹ * ⟪y - p, p - v⟫ - f y) ≤
          t * (t * (‖y - p‖ ^ 2 / (2 * lam))) := by
        linarith
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) ht0
      linarith
    have := nonpos_of_le_mul (div_nonneg (sq_nonneg _) h2.le) key
    linarith
  · rintro ⟨hp, hg⟩
    refine ⟨hp, fun x hx => ?_⟩
    have h1 := hg x hx
    rw [hinner] at h1
    rw [hexp x]
    have e2 : (‖p - v‖ ^ 2 + 2 * ⟪x - p, p - v⟫ + ‖x - p‖ ^ 2) / (2 * lam) =
        ‖p - v‖ ^ 2 / (2 * lam) + lam⁻¹ * ⟪x - p, p - v⟫ + ‖x - p‖ ^ 2 / (2 * lam) := by
      ring
    rw [e2]
    have := div_nonneg (sq_nonneg ‖x - p‖) h2.le
    linarith

/-- **Proposition (fixed points).** Let `f` be proper, convex and closed, and let `λ > 0`. A
point `x` satisfies `x = prox_{λf}(x)` if and only if `x` minimizes `f`.

In Lean: `f` is a convex real function on its convex domain `s`, and `x` minimizes `f` when
`x ∈ s` and `IsMinOn f s x`. -/
@[book "prop:prox-fixed-points"]
theorem isProx_self_iff {s : Set F} {f : F → ℝ} (hs : Convex ℝ s) (hf : ConvexOn ℝ s f)
    {lam : ℝ} (hlam : 0 < lam) {x : F} :
    IsProx s f lam x x ↔ x ∈ s ∧ IsMinOn f s x := by
  rw [isProx_iff hs hf hlam, sub_self, smul_zero, ← Cvxf.isMinOn_iff_zero_mem_subdiff]

omit [InnerProductSpace ℝ F] in
/-- The minimizers of the indicator of `C` plus the scaled squared distance to `v` are the
nearest points of `C` to `v`. -/
theorem isProx_zero_iff {C : Set F} {lam : ℝ} (hlam : 0 < lam) {v p : F} :
    IsProx C (fun _ => 0) lam v p ↔ Cvxs.IsNearest C v p := by
  have h2 : (0 : ℝ) < 2 * lam := by linarith
  simp only [IsProx, Cvxs.IsNearest, zero_add]
  refine and_congr_right fun _ => forall₂_congr fun z _ => ?_
  rw [div_le_div_iff_of_pos_right h2, norm_sub_rev p v, norm_sub_rev z v]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- **Proposition (the proximal operator of an indicator).** For every `λ > 0`,
`prox_{λ ι_C} = P_C`, the projection onto `C`.

In Lean: `C` is nonempty, closed and convex in a real Hilbert space, the indicator `ι_C` is the
function `0` on the domain `C`, and `P_C` is `Cvxs.proj C`. -/
@[book "prop:prox-indicator-projection"]
theorem prox_zero_eq_proj [CompleteSpace F] {C : Set F} (hne : C.Nonempty) (hcl : IsClosed C)
    (hC : Convex ℝ C) {lam : ℝ} (hlam : 0 < lam) (v : F) :
    prox C (fun _ => 0) lam v = Cvxs.proj C v := by
  have h : ∃ p, IsProx C (fun _ => 0) lam v p :=
    ⟨_, (isProx_zero_iff hlam).2 (Cvxs.proj_isNearest hne hcl hC v)⟩
  exact ((Cvxs.proj_eq_iff hne hcl hC).2 ((isProx_zero_iff hlam).1 (prox_spec h))).symm

end Operator

section Soft

/-- **Definition (soft thresholding).** Let `λ > 0`. Soft thresholding at `λ` is the map
`S_λ : ℝ → ℝ` with `S_λ(v) = sign(v) max(|v| - λ, 0)`, that is `v - λ` for `v > λ`, `0` for
`|v| ≤ λ` and `v + λ` for `v < -λ`. For a vector, `S_λ` acts on each entry.

In Lean: `soft λ v` is the form by cases, and the condition `λ > 0` is a hypothesis where the
map is used. -/
@[book "def:prox-soft-thresholding"]
noncomputable def soft (lam v : ℝ) : ℝ :=
  if lam < v then v - lam else if v < -lam then v + lam else 0

/-- **Definition (soft thresholding).** For a vector, `S_λ` acts on each entry. -/
@[book "def:prox-soft-thresholding"]
noncomputable def softVec {n : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => soft lam (v i)

theorem div_helper {a b c d lam : ℝ} (hlam : 0 < lam) (h : 2 * lam * a + b ≤ 2 * lam * c + d) :
    a + b / (2 * lam) ≤ c + d / (2 * lam) := by
  have h2 : (0 : ℝ) < 2 * lam := by linarith
  have := (div_le_div_iff_of_pos_right h2).2 h
  rwa [add_div, add_div, mul_div_cancel_left₀ _ h2.ne', mul_div_cancel_left₀ _ h2.ne'] at this

/-- **Proposition (the proximal operator of the 1-norm).** For `λ > 0`, `prox_{λ |·|} = S_λ` on `ℝ`.

In Lean: `soft λ v` minimizes `|x| + (x - v)² / (2λ)` over `ℝ`. -/
@[book "prop:prox-soft-thresholding"]
theorem isProx_abs {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    IsProx univ (fun x : ℝ => |x|) lam v (soft lam v) := by
  refine ⟨mem_univ _, fun x _ => ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  apply div_helper hlam
  unfold soft
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.2 h1)]
    rcases abs_cases x with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;> rw [hx] <;>
      nlinarith [sq_nonneg (x - v + lam)]
  · have h1' := not_lt.1 h1
    rw [abs_of_neg (by linarith : v + lam < 0)]
    rcases abs_cases x with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;> rw [hx] <;>
      nlinarith [sq_nonneg (x - v - lam)]
  · have h1' := not_lt.1 h1
    have h2' := not_lt.1 h2
    rw [abs_zero]
    rcases abs_cases x with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;> rw [hx]
    · nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ lam - v), sq_nonneg x]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -x) (by linarith : (0 : ℝ) ≤ lam + v),
        sq_nonneg x]

/-- **Proposition (separable sums).** Let `f(x) = ∑_{i=1}^m f_i(x_i)` with each `f_i` proper,
convex and closed on `ℝ^{n_i}`. Then `prox_{λf}(v)` has the blocks `prox_{λf_i}(v_i)`.

In Lean: each `f_i` is a real function on its domain `s_i` in a normed space `β_i`, the whole
space is `PiLp 2 β` with the domain `{x | ∀ i, x_i ∈ s_i}`, and the claim is that the point with
the blocks `p_i = prox_{λf_i}(v_i)` is a minimizer for `λ f` at `v`. -/
@[book "prop:prox-separable"]
theorem isProx_pi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
    {s : ∀ i, Set (β i)} {f : ∀ i, β i → ℝ} {lam : ℝ} {v p : PiLp 2 β}
    (h : ∀ i, IsProx (s i) (f i) lam (v i) (p i)) :
    IsProx {x : PiLp 2 β | ∀ i, x i ∈ s i} (fun x => ∑ i, f i (x i)) lam v p := by
  refine ⟨show ∀ i, p i ∈ s i from fun i => (h i).1, fun x hx => ?_⟩
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).2 (x i) (hx i)

/-- **Proposition (the proximal operator of the 1-norm).** For `λ > 0`,
`prox_{λ|·|} = S_λ` on `ℝ`, and `prox_{λ‖·‖_1} = S_λ` on `ℝ^n`, entry by entry.

In Lean: `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and the claim is that `S_λ(v)` is the minimizer
for `λ ‖·‖_1` at `v`; the case of `ℝ` is `isProx_abs`. -/
@[book "prop:prox-soft-thresholding"]
theorem isProx_l1 {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (v : EuclideanSpace ℝ (Fin n)) :
    IsProx univ (fun x : EuclideanSpace ℝ (Fin n) => ∑ i, |x i|) lam v (softVec lam v) := by
  have h := isProx_pi (β := fun _ : Fin n => ℝ) (s := fun _ => univ) (f := fun _ x => |x|)
    (v := v) (p := softVec lam v) fun i => isProx_abs hlam (v i)
  simpa only [mem_univ, implies_true, ofPred_true] using h

end Soft

section Firm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Definition (nonexpansive and firmly nonexpansive maps).** A map `T : ℝ^n → ℝ^n` is
nonexpansive when `‖Tx - Ty‖ ≤ ‖x - y‖` for all `x, y`. It is firmly nonexpansive when
`‖Tx - Ty‖² ≤ ⟨Tx - Ty, x - y⟩` for all `x, y ∈ ℝ^n`.

In Lean: `ℝ^n` is a real inner product space. -/
@[book "def:prox-firmly-nonexpansive"]
def IsNonexpansive (T : F → F) : Prop :=
  ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖

/-- **Definition (nonexpansive and firmly nonexpansive maps).** The firmly nonexpansive maps. -/
@[book "def:prox-firmly-nonexpansive"]
def IsFirmlyNonexpansive (T : F → F) : Prop :=
  ∀ x y, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫

theorem sq_le_inner_imp {a b : F} (h : ‖a‖ ^ 2 ≤ ⟪a, b⟫) : ‖a‖ ≤ ‖b‖ := by
  have h2 := real_inner_le_norm a b
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem IsFirmlyNonexpansive.isNonexpansive {T : F → F} (h : IsFirmlyNonexpansive T) :
    IsNonexpansive T :=
  fun x y => sq_le_inner_imp (h x y)

/-- **Theorem (proximal operators are firmly nonexpansive).** Let `f` be proper, convex and
closed, and let `λ > 0`. Then `prox_{λf}` is firmly nonexpansive, and so nonexpansive.

In Lean: `f` is a convex real function on its convex domain `s`, and the two inequalities hold
for every minimizer `p` at `x` and every minimizer `q` at `y`. -/
@[book "thm:prox-firmly-nonexpansive"]
theorem isProx_firm {s : Set F} {f : F → ℝ} (hs : Convex ℝ s) (hf : ConvexOn ℝ s f) {lam : ℝ}
    (hlam : 0 < lam) {x y p q : F} (hp : IsProx s f lam x p) (hq : IsProx s f lam y q) :
    ‖p - q‖ ^ 2 ≤ ⟪p - q, x - y⟫ ∧ ‖p - q‖ ≤ ‖x - y‖ := by
  have gp := ((isProx_iff hs hf hlam).1 hp).2 q hq.1
  have gq := ((isProx_iff hs hf hlam).1 hq).2 p hp.1
  rw [real_inner_smul_left] at gp gq
  have e2 : ⟪x - p, q - p⟫ = -⟪x - p, p - q⟫ := by rw [← inner_neg_right, neg_sub]
  rw [e2] at gp
  have hl : 0 < lam⁻¹ := inv_pos.2 hlam
  have h1 : 0 ≤ ⟪x - p, p - q⟫ - ⟪y - q, p - q⟫ := by nlinarith
  have e4 : ⟪x - p, p - q⟫ - ⟪y - q, p - q⟫ = ⟪p - q, x - y⟫ - ‖p - q‖ ^ 2 := by
    rw [← inner_sub_left (x - p) (y - q) (p - q), show x - p - (y - q) = (x - y) - (p - q) by abel,
      inner_sub_left (x - y) (p - q) (p - q), real_inner_self_eq_norm_sq,
      real_inner_comm (x - y) (p - q)]
  have h : ‖p - q‖ ^ 2 ≤ ⟪p - q, x - y⟫ := by linarith
  exact ⟨h, sq_le_inner_imp h⟩

/-- When every point has a minimizer, the map `prox_{λf}` is firmly nonexpansive. -/
theorem prox_firmlyNonexpansive {s : Set F} {f : F → ℝ} (hs : Convex ℝ s) (hf : ConvexOn ℝ s f)
    {lam : ℝ} (hlam : 0 < lam) (hex : ∀ v, ∃ p, IsProx s f lam v p) :
    IsFirmlyNonexpansive (prox s f lam) ∧ IsNonexpansive (prox s f lam) := by
  have h : IsFirmlyNonexpansive (prox s f lam) := fun x y =>
    (isProx_firm hs hf hlam (prox_spec (hex x)) (prox_spec (hex y))).1
  exact ⟨h, h.isNonexpansive⟩

/-- Two minimizers at the same point are equal. -/
theorem isProx_unique {s : Set F} {f : F → ℝ} (hs : Convex ℝ s) (hf : ConvexOn ℝ s f) {lam : ℝ}
    (hlam : 0 < lam) {v p q : F} (hp : IsProx s f lam v p) (hq : IsProx s f lam v q) :
    p = q := by
  have h := (isProx_firm hs hf hlam hp hq).2
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

end Firm

section Envelope

variable {F : Type*} [NormedAddCommGroup F]

/-- **Definition (Moreau envelope).** Let `f` be proper, convex and closed, and let `λ > 0`. The
Moreau envelope of `f` with the parameter `λ` is
`M_{λf}(v) = min_x (f(x) + ‖x - v‖² / (2λ)) = f(p) + ‖p - v‖² / (2λ)` with `p = prox_{λf}(v)`.

In Lean: `f` is a real function on its domain `s`, the minimum is the infimum over `s` in
`EReal`, and `envelope_eq` gives the second form. -/
@[book "def:prox-moreau-envelope"]
noncomputable def envelope (s : Set F) (f : F → ℝ) (lam : ℝ) (v : F) : EReal :=
  ⨅ x ∈ s, ((f x + ‖x - v‖ ^ 2 / (2 * lam) : ℝ) : EReal)

theorem envelope_eq {s : Set F} {f : F → ℝ} {lam : ℝ} {v p : F} (h : IsProx s f lam v p) :
    envelope s f lam v = ((f p + ‖p - v‖ ^ 2 / (2 * lam) : ℝ) : EReal) :=
  le_antisymm (iInf₂_le p h.1) (le_iInf₂ fun x hx => EReal.coe_le_coe_iff.2 (h.2 x hx))

/-- The Huber function. -/
noncomputable def huber (lam v : ℝ) : ℝ :=
  if |v| ≤ lam then v ^ 2 / (2 * lam) else |v| - lam / 2

/-- **Proposition (the envelope of the absolute value).** For `λ > 0` the Moreau envelope of
`f(x) = |x|` is the Huber function, `v² / (2λ)` for `|v| ≤ λ` and `|v| - λ/2` for `|v| > λ`,
whose derivative is `max(-1, min(1, v/λ))`.

Partial: The formula for the derivative of the Huber function is left out. -/
@[book "prop:prox-huber"]
theorem envelope_abs {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    envelope univ (fun x : ℝ => |x|) lam v = huber lam v := by
  rw [envelope_eq (isProx_abs hlam v)]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  have h2l : (2 : ℝ) * lam ≠ 0 := (by linarith : (0 : ℝ) < 2 * lam).ne'
  have hq : lam ^ 2 / (2 * lam) = lam / 2 := by
    rw [div_eq_div_iff h2l two_ne_zero]
    ring
  unfold soft huber
  by_cases h1 : lam < v
  · have hv : ¬ |v| ≤ lam := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < v)]
      linarith
    rw [ite_eq_left h1, ite_eq_right hv, abs_of_pos (by linarith : 0 < v - lam),
      abs_of_pos (by linarith : 0 < v), show v - lam - v = -lam by ring, neg_sq, hq]
    ring
  · have h1' := not_lt.1 h1
    by_cases h2 : v < -lam
    · have hv : ¬ |v| ≤ lam := by
        rw [abs_of_neg (by linarith : v < (0 : ℝ))]
        linarith
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hv,
        abs_of_neg (by linarith : v + lam < 0), abs_of_neg (by linarith : v < 0),
        show v + lam - v = lam by ring, hq]
      ring
    · have h2' := not_lt.1 h2
      have hv : |v| ≤ lam := abs_le.2 ⟨h2', h1'⟩
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hv, abs_zero, zero_add, zero_sub, neg_sq]

end Envelope

section Methods

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Definition (proximal gradient method).** The proximal gradient method for the problem of
minimizing `F = f + g` starts at `x_0` and sets
`x_{k+1} = prox_{g/L}(x_k - (1/L) ∇f(x_k))`, `k = 0, 1, 2, …`.

In Lean: `g` is a real function on its domain `s`, the space is a real Hilbert space, and
`prox_{g/L}` is `prox s g L⁻¹`. -/
@[book "def:prox-gradient-method"]
noncomputable def proxGrad (f g : F → ℝ) (s : Set F) (L : ℝ) (x₀ : F) : ℕ → F
  | 0 => x₀
  | k + 1 => prox s g L⁻¹ (proxGrad f g s L x₀ k - L⁻¹ • gradient f (proxGrad f g s L x₀ k))

/-- **Definition (FISTA).** The numbers `t_0 = 1` and `t_{k+1} = (1 + √(1 + 4 t_k²)) / 2`. -/
@[book "def:prox-fista"]
noncomputable def fistaT : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * fistaT k ^ 2)) / 2

/-- **Definition (FISTA).** Let `F = f + g`, and let `x_0 ∈ dom g`. FISTA starts from `y_0 = x_0`
and `t_0 = 1`, and for `k = 0, 1, 2, …` sets `x_{k+1} = prox_{g/L}(y_k - (1/L) ∇f(y_k))`,
`t_{k+1} = (1 + √(1 + 4 t_k²)) / 2` and `y_{k+1} = x_{k+1} + ((t_k - 1)/t_{k+1}) (x_{k+1} - x_k)`.

In Lean: `fista f g s L x₀ k` is the pair `(x_k, y_k)`, `g` is a real function on its domain
`s`, and the numbers `t_k` are `fistaT k`. -/
@[book "def:prox-fista"]
noncomputable def fista (f g : F → ℝ) (s : Set F) (L : ℝ) (x₀ : F) : ℕ → F × F
  | 0 => (x₀, x₀)
  | k + 1 =>
    let x' := prox s g L⁻¹ ((fista f g s L x₀ k).2 - L⁻¹ • gradient f (fista f g s L x₀ k).2)
    (x', x' + ((fistaT k - 1) / fistaT (k + 1)) • (x' - (fista f g s L x₀ k).1))

end Methods

section Lasso

variable {m n : ℕ}

/-- **Definition (lasso).** Let `A` be an `m × n` matrix, `b ∈ ℝ^m` and `λ > 0`. The lasso is the
problem of minimizing `F(x) = ‖Ax - b‖² / 2 + λ ‖x‖_1`.

In Lean: `‖Ax - b‖²` is the dot product of `Ax - b` with itself, `‖x‖_1` is `∑ j, |x_j|`, and
the condition `λ > 0` is a hypothesis where the function is used. -/
@[book "def:prox-lasso"]
noncomputable def lasso (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  1 / 2 * ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) + lam * ∑ j, |x j|

theorem lasso_sub (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    lasso A b lam x - lasso A b lam 0 =
      1 / 2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) - (Aᵀ *ᵥ b) ⬝ᵥ x + lam * ∑ j, |x j| := by
  have e : b ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ b) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have e' : (A *ᵥ x) ⬝ᵥ b = (Aᵀ *ᵥ b) ⬝ᵥ x := by rw [dotProduct_comm, e]
  simp only [lasso, Matrix.mulVec_zero, zero_sub, Pi.zero_apply, abs_zero,
    Finset.sum_const_zero, mul_zero, add_zero, sub_dotProduct, dotProduct_sub, neg_dotProduct,
    dotProduct_neg, neg_neg]
  rw [e', e]
  ring

theorem le_of_forall_quad {K c lam : ℝ} (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 ≤ 1 / 2 * (t * t * K) - t * c + lam * |t|) : c ≤ lam := by
  by_contra hc
  have hd : 0 < c - lam := by linarith [not_le.1 hc]
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (c - lam) / (K + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos hd hK1
  have htd : t * (K + 1) = c - lam := by rw [ht, div_mul_cancel₀ _ hK1.ne']
  have h2 : t * t * (K + 1) = t * (c - lam) := by rw [mul_assoc, htd]
  have h1 := h t
  rw [abs_of_pos ht0] at h1
  nlinarith [mul_pos ht0 ht0, mul_nonneg (mul_nonneg ht0.le ht0.le) hK]

theorem abs_le_of_forall_quad {K c lam : ℝ} (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 ≤ 1 / 2 * (t * t * K) - t * c + lam * |t|) : |c| ≤ lam := by
  refine abs_le.2 ⟨?_, le_of_forall_quad hK h⟩
  have := le_of_forall_quad (c := -c) (lam := lam) hK fun t => by
    have h' := h (-t)
    rw [abs_neg] at h'
    linarith
  linarith

/-- **Proposition (when the lasso returns zero).** The point `x = 0` solves the lasso if and
only if `λ ≥ λ_max = ‖Aᵀ b‖_∞`.

In Lean: `λ ≥ ‖Aᵀ b‖_∞` is `|(Aᵀ b)_j| ≤ λ` for every `j`. -/
@[book "prop:prox-lasso-zero"]
theorem lasso_zero_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) :
    (∀ x, lasso A b lam 0 ≤ lasso A b lam x) ↔ ∀ j, |(Aᵀ *ᵥ b) j| ≤ lam := by
  constructor
  · intro h j
    apply abs_le_of_forall_quad (K := (A *ᵥ Pi.single j 1) ⬝ᵥ (A *ᵥ Pi.single j 1))
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    intro t
    have h1 := h (t • Pi.single j 1)
    have h2 := lasso_sub A b lam (t • Pi.single j 1)
    have e1 : ∑ i, |(t • Pi.single j (1 : ℝ)) i| = |t| := by
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
      simp
    rw [e1] at h2
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_single,
      smul_eq_mul, mul_one] at h2
    nlinarith
  · intro hc x
    have h2 := lasso_sub A b lam x
    have hq : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hl : (Aᵀ *ᵥ b) ⬝ᵥ x ≤ lam * ∑ j, |x j| := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc (Aᵀ *ᵥ b) j * x j ≤ |(Aᵀ *ᵥ b) j * x j| := le_abs_self _
        _ = |(Aᵀ *ᵥ b) j| * |x j| := abs_mul _ _
        _ ≤ lam * |x j| := mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)
    linarith

end Lasso

section ADMM

variable {E₁ E₂ H : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The augmented Lagrangian `L_ρ(x, z, y) = f(x) + g(z) + ⟨y, Ax + Bz - c⟩ + (ρ/2) ‖Ax + Bz - c‖²`
of the problem of minimizing `f(x) + g(z)` subject to `Ax + Bz = c`. -/
noncomputable def admmLag (f : E₁ → ℝ) (g : E₂ → ℝ) (A : E₁ →ₗ[ℝ] H) (B : E₂ →ₗ[ℝ] H) (c : H)
    (ρ : ℝ) (x : E₁) (z : E₂) (y : H) : ℝ :=
  f x + g z + ⟪y, A x + B z - c⟫ + ρ / 2 * ‖A x + B z - c‖ ^ 2

/-- **Definition (ADMM).** The alternating direction method of multipliers starts from `z_0`
and `y_0`, and for `k = 0, 1, 2, …` sets `x_{k+1} = argmin_x L_ρ(x, z_k, y_k)`,
`z_{k+1} = argmin_z L_ρ(x_{k+1}, z, y_k)` and `y_{k+1} = y_k + ρ (A x_{k+1} + B z_{k+1} - c)`.

In Lean: a function with the value `+∞` is given by its domain and its real values there, so
`f` and `g` are real functions on the sets `s₁` and `s₂`, and each minimum is taken over the
domain. `A` and `B` are linear maps into a real inner product space, and `IsADMMRun` says that
the sequences `x`, `z`, `y` satisfy the three updates, with any choice of the minimizers. -/
@[book "def:prox-admm"]
def IsADMMRun (s₁ : Set E₁) (s₂ : Set E₂) (f : E₁ → ℝ) (g : E₂ → ℝ) (A : E₁ →ₗ[ℝ] H)
    (B : E₂ →ₗ[ℝ] H) (c : H) (ρ : ℝ) (x : ℕ → E₁) (z : ℕ → E₂) (y : ℕ → H) : Prop :=
  ∀ k, x (k + 1) ∈ s₁ ∧ z (k + 1) ∈ s₂ ∧
    (∀ x' ∈ s₁, admmLag f g A B c ρ (x (k + 1)) (z k) (y k) ≤
      admmLag f g A B c ρ x' (z k) (y k)) ∧
    (∀ z' ∈ s₂, admmLag f g A B c ρ (x (k + 1)) (z (k + 1)) (y k) ≤
      admmLag f g A B c ρ (x (k + 1)) z' (y k)) ∧
    y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)

/-- The scaled form of ADMM with the scaled multipliers `u_k`. -/
def IsScaledADMMRun (s₁ : Set E₁) (s₂ : Set E₂) (f : E₁ → ℝ) (g : E₂ → ℝ) (A : E₁ →ₗ[ℝ] H)
    (B : E₂ →ₗ[ℝ] H) (c : H) (ρ : ℝ) (x : ℕ → E₁) (z : ℕ → E₂) (u : ℕ → H) : Prop :=
  ∀ k, x (k + 1) ∈ s₁ ∧ z (k + 1) ∈ s₂ ∧
    (∀ x' ∈ s₁, f (x (k + 1)) + ρ / 2 * ‖A (x (k + 1)) + B (z k) - c + u k‖ ^ 2 ≤
      f x' + ρ / 2 * ‖A x' + B (z k) - c + u k‖ ^ 2) ∧
    (∀ z' ∈ s₂, g (z (k + 1)) + ρ / 2 * ‖A (x (k + 1)) + B (z (k + 1)) - c + u k‖ ^ 2 ≤
      g z' + ρ / 2 * ‖A (x (k + 1)) + B z' - c + u k‖ ^ 2) ∧
    u (k + 1) = u k + (A (x (k + 1)) + B (z (k + 1)) - c)

theorem admmLag_eq {f : E₁ → ℝ} {g : E₂ → ℝ} {A : E₁ →ₗ[ℝ] H} {B : E₂ →ₗ[ℝ] H} {c : H} {ρ : ℝ}
    (hρ : ρ ≠ 0) (x : E₁) (z : E₂) (y : H) :
    admmLag f g A B c ρ x z y =
      f x + g z + ρ / 2 * ‖A x + B z - c + ρ⁻¹ • y‖ ^ 2 - ρ / 2 * ‖ρ⁻¹ • y‖ ^ 2 := by
  unfold admmLag
  have hc : ⟪y, A x + B z - c⟫ = ⟪A x + B z - c, y⟫ := real_inner_comm _ _
  have e : ρ / 2 * (2 * (ρ⁻¹ * ⟪A x + B z - c, y⟫)) = ⟪A x + B z - c, y⟫ := by
    rw [show ρ / 2 * (2 * (ρ⁻¹ * ⟪A x + B z - c, y⟫)) = ρ * ρ⁻¹ * ⟪A x + B z - c, y⟫ by ring,
      mul_inv_cancel₀ hρ, one_mul]
  rw [norm_add_sq_real, real_inner_smul_right, hc]
  linear_combination -e

/-- **Proposition (scaled form).** Put `u_k = y_k / ρ`. Then ADMM is
`x_{k+1} = argmin_x (f(x) + (ρ/2) ‖Ax + Bz_k - c + u_k‖²)`,
`z_{k+1} = argmin_z (g(z) + (ρ/2) ‖Ax_{k+1} + Bz - c + u_k‖²)` and
`u_{k+1} = u_k + A x_{k+1} + B z_{k+1} - c`.

In Lean: `ρ ≠ 0`, the domains of `f` and `g` are the sets `s₁` and `s₂`, and the two runs are
equivalent for the same sequences `x`, `z`. -/
@[book "prop:prox-scaled-admm"]
theorem isADMMRun_iff {s₁ : Set E₁} {s₂ : Set E₂} {f : E₁ → ℝ} {g : E₂ → ℝ} {A : E₁ →ₗ[ℝ] H}
    {B : E₂ →ₗ[ℝ] H} {c : H} {ρ : ℝ} (hρ : ρ ≠ 0) {x : ℕ → E₁} {z : ℕ → E₂} {y u : ℕ → H}
    (hu : ∀ k, u k = ρ⁻¹ • y k) :
    IsADMMRun s₁ s₂ f g A B c ρ x z y ↔ IsScaledADMMRun s₁ s₂ f g A B c ρ x z u := by
  refine forall_congr' fun k => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (forall_congr' fun x' => forall_congr' fun _ => ?_)
    (and_congr (forall_congr' fun z' => forall_congr' fun _ => ?_) ?_)))
  · rw [admmLag_eq hρ, admmLag_eq hρ, hu]
    constructor <;> intro h <;> linarith
  · rw [admmLag_eq hρ, admmLag_eq hρ, hu]
    constructor <;> intro h <;> linarith
  · rw [hu, hu]
    constructor
    · intro h
      rw [h, smul_add, smul_smul, inv_mul_cancel₀ hρ, one_smul]
    · intro h
      have h' := congrArg (ρ • ·) h
      simpa only [smul_add, smul_smul, mul_inv_cancel₀ hρ, one_smul] using h'

end ADMM

end Math3.C4.Prox
