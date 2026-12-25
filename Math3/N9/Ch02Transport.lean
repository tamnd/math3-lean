/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core

/-!
# N9 Chapter 2: Transport equations and the method of characteristics

The statements of Chapter 2 of N9 Partial Differential Equations. The space `ℝⁿ` is a real
normed space `E`, and a function `u(x, t)` of the place and the time is a function
`U : E × ℝ → ℝ`. For a differentiable `U` the expression `u_t + b(x) · ∇u` is the derivative of
`U` at `(x, t)` in the direction `(b(x), 1)`, that is `fderiv ℝ U (x, t) (b x, 1)`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Transport with a given velocity -/

/-- The transport equation `u_t + b(x) · ∇u = 0` with the velocity field `b`, for a
differentiable `U : E × ℝ → ℝ`: the derivative of `U` in the direction `(b(x), 1)` is zero. -/
@[book "def:pfo-transport"]
def PfoTransport (b : E → E) (U : E × ℝ → ℝ) : Prop :=
  ∀ x t, fderiv ℝ U (x, t) (b x, 1) = 0

/-- Constant velocity: `u(x, t) = g(x - bt)` solves `u_t + b · ∇u = 0` with `u(x, 0) = g(x)`, and
every differentiable solution with these initial values is this function.

In Lean: the solutions on `E × ℝ`.

Partial: The uniqueness for solutions that are given only on the half space `t ≥ 0` is left out. -/
@[book "prop:pfo-constant"]
theorem pfo_constant {b : E} {g : E → ℝ} (hg : Differentiable ℝ g) :
    PfoTransport (fun _ => b) (fun p => g (p.1 - p.2 • b)) ∧
      ∀ U : E × ℝ → ℝ, Differentiable ℝ U → PfoTransport (fun _ => b) U →
        (∀ x, U (x, 0) = g x) → ∀ x t, U (x, t) = g (x - t • b) := by
  refine ⟨fun x t => ?_, fun U hU hT h0 x t => ?_⟩
  · have hL : HasFDerivAt (fun p : E × ℝ => p.1 - p.2 • b)
        (ContinuousLinearMap.fst ℝ E ℝ - (ContinuousLinearMap.snd ℝ E ℝ).smulRight b) (x, t) :=
      hasFDerivAt_fst.sub (hasFDerivAt_snd.smul_const b)
    have hc : HasFDerivAt (fun p : E × ℝ => g (p.1 - p.2 • b)) _ (x, t) :=
      (hg _).hasFDerivAt.comp (x, t) hL
    rw [hc.fderiv]
    simp
  · set y := x - t • b
    have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (y + s • b, s)) (b, 1) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => y + s • b) b s := by
        simpa using ((hasDerivAt_id s).smul_const b).const_add y
      exact h1.prodMk (hasDerivAt_id s)
    have hφ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => U (y + s • b, s)) 0 s := fun s => by
      have h2 := (hU (y + s • b, s)).hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ => (y + s • b, s)) s (hline s)
      have h3 : fderiv ℝ U (y + s • b, s) (b, 1) = 0 := hT _ _
      rw [h3] at h2
      exact h2
    have hc := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt)
      (fun s => (hφ s).deriv) t 0
    simp only [zero_smul, add_zero] at hc
    rw [← h0 y, ← hc, sub_add_cancel]

/-- A characteristic curve of `u_t + b(x) · ∇u = 0`: a curve `t ↦ x(t)` with `x'(t) = b(x(t))`. -/
@[book "def:pfo-characteristic"]
def PfoCharacteristic (b : E → E) (x : ℝ → E) : Prop :=
  ∀ t, HasDerivAt x (b (x t)) t

/-! ### Quasilinear equations -/

/-- The characteristic system `x' = a(x, z)`, `z' = c(x, z)` of the quasilinear equation
`a(x, u) · ∇u = c(x, u)`, for the parameters `s` in a set `J`. -/
@[book "def:pfo-characteristic-system"]
def PfoCharSystem (a : E → ℝ → E) (c : E → ℝ → ℝ) (J : Set ℝ) (x : ℝ → E) (z : ℝ → ℝ) :
    Prop :=
  ∀ s ∈ J, HasDerivAt x (a (x s) (z s)) s ∧ HasDerivAt z (c (x s) (z s)) s

/-- Solutions are made of characteristics: if `u` solves `a(x, u) · ∇u = c(x, u)` on `N` and
`x(s)` solves `x' = a(x, u(x))` in `N`, then `(x(s), u(x(s)))` solves the characteristic
system. -/
@[book "lem:pfo-graph"]
theorem pfo_graph {a : E → ℝ → E} {c : E → ℝ → ℝ} {N : Set E} {J : Set ℝ} {u : E → ℝ}
    (hu : ∀ y ∈ N, DifferentiableAt ℝ u y) (heq : ∀ y ∈ N, fderiv ℝ u y (a y (u y)) = c y (u y))
    {x : ℝ → E} (hxN : ∀ s ∈ J, x s ∈ N) (hx : ∀ s ∈ J, HasDerivAt x (a (x s) (u (x s))) s) :
    PfoCharSystem a c J x (u ∘ x) := by
  intro s hs
  refine ⟨hx s hs, ?_⟩
  have h := (hu _ (hxN s hs)).hasFDerivAt.comp_hasDerivAt s (hx s hs)
  rwa [heq _ (hxN s hs)] at h

/-- The data `(γ, g)` on `ℝ^m` are noncharacteristic at `y₀` for the quasilinear equation in
`ℝ^{m+1}`: the matrix with the vectors `∂γ/∂y_1(y₀), …, ∂γ/∂y_m(y₀), a(γ(y₀), g(y₀))` is
invertible. The vectors are the rows here and the columns in the book; the determinant is the
same. -/
@[book "def:pfo-noncharacteristic"]
def PfoNoncharacteristic {m : ℕ} (a : (Fin (m + 1) → ℝ) → ℝ → (Fin (m + 1) → ℝ))
    (γ : (Fin m → ℝ) → (Fin (m + 1) → ℝ)) (g : (Fin m → ℝ) → ℝ) (y₀ : Fin m → ℝ) : Prop :=
  (Matrix.of (Fin.snoc (α := fun _ => Fin (m + 1) → ℝ)
    (fun j => fderiv ℝ γ y₀ (Pi.single j 1)) (a (γ y₀) (g y₀)))).det ≠ 0

/-! ### Breaking -/

/-- A gradient catastrophe at the time `T` of a solution `u(x, t)` on `ℝ × [0, T)`: `u` is
bounded, and `u_x` is unbounded on `ℝ × [t₀, T)` for every `t₀ < T`. -/
@[book "def:pfo-catastrophe"]
def PfoCatastrophe (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  (∃ C, ∀ x t, 0 ≤ t → t < T → |u x t| ≤ C) ∧
    ∀ t₀ < T, ¬ ∃ C, ∀ x t, t₀ ≤ t → t < T → |deriv (fun x => u x t) x| ≤ C

/-! ### Difference schemes -/

/-- The upwind scheme `U_j^{k+1} = (1 - λ) U_j^k + λ U_{j-1}^k`, `U_j^0 = g(jh)`, for
`u_t + bu_x = 0` with `b > 0`, where `λ = bτ/h` is the Courant number. -/
@[book "def:pfo-upwind"]
noncomputable def pfoUpwind (lam h : ℝ) (g : ℝ → ℝ) : ℕ → ℤ → ℝ
  | 0, j => g (j * h)
  | k + 1, j => (1 - lam) * pfoUpwind lam h g k j + lam * pfoUpwind lam h g k (j - 1)

/-- The upwind scheme with `0 ≤ λ ≤ 1` keeps the bounds `m ≤ g ≤ M` of the data, and for `λ = 1`
it is exact: `U_j^k = g((j - k)h) = u(jh, t_k)`.

In Lean: part 1 and the case `λ = 1`.

Partial: The error bound of part 2, which gives the convergence of the scheme, is left out. -/
theorem pfo_upwind {lam h m M : ℝ} {g : ℝ → ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hg : ∀ x, m ≤ g x ∧ g x ≤ M) :
    (∀ k j, m ≤ pfoUpwind lam h g k j ∧ pfoUpwind lam h g k j ≤ M) ∧
      (lam = 1 → ∀ k j, pfoUpwind lam h g k j = g ((j - k) * h)) := by
  refine ⟨fun k => ?_, fun hl k => ?_⟩
  · induction k with
    | zero => exact fun j => hg _
    | succ k ih =>
      intro j
      obtain ⟨a1, a2⟩ := ih j
      obtain ⟨b1, b2⟩ := ih (j - 1)
      simp only [pfoUpwind]
      constructor <;> nlinarith
  · subst hl
    induction k with
    | zero => intro j; simp [pfoUpwind]
    | succ k ih =>
      intro j
      simp only [pfoUpwind, ih, sub_self, zero_mul, zero_add, one_mul]
      congr 1
      push_cast
      ring

/-- The centered scheme `U_j^{k+1} = U_j^k - (λ/2)(U_{j+1}^k - U_{j-1}^k)` with the data
`U_j^0 = e^{ijθ}`. -/
noncomputable def pfoCentered (lam θ : ℝ) : ℕ → ℤ → ℂ
  | 0, j => cexp (j * θ * I)
  | k + 1, j => pfoCentered lam θ k j -
      (lam : ℂ) / 2 * (pfoCentered lam θ k (j + 1) - pfoCentered lam θ k (j - 1))

/-- The centered scheme grows: for the data `e^{ijθ}` it gives
`U_j^k = (1 - iλ sin θ)^k e^{ijθ}`, of modulus `(1 + λ² sin² θ)^{k/2}`.

In Lean: the first part.

Partial: The lower bound for the data `cos(jπ/2)` is left out. -/
@[book "prop:pfo-centered"]
theorem pfo_centered (lam θ : ℝ) (k : ℕ) (j : ℤ) :
    pfoCentered lam θ k j = (1 - I * lam * (Real.sin θ : ℂ)) ^ k * cexp (j * θ * I) ∧
      ‖pfoCentered lam θ k j‖ = √(1 + lam ^ 2 * Real.sin θ ^ 2) ^ k := by
  have hs : cexp (θ * I) - cexp (-θ * I) = 2 * I * (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  have hw : 1 - I * lam * (Real.sin θ : ℂ) = 1 - lam / 2 * (cexp (θ * I) - cexp (-θ * I)) := by
    rw [hs]
    ring
  have hE1 : ∀ j : ℤ, cexp (((j + 1 : ℤ) : ℂ) * θ * I) = cexp (j * θ * I) * cexp (θ * I) := by
    intro j
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hE2 : ∀ j : ℤ, cexp (((j - 1 : ℤ) : ℂ) * θ * I) = cexp (j * θ * I) * cexp (-θ * I) := by
    intro j
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hf : ∀ k : ℕ, ∀ j : ℤ,
      pfoCentered lam θ k j = (1 - I * lam * (Real.sin θ : ℂ)) ^ k * cexp (j * θ * I) := by
    intro k
    induction k with
    | zero => intro j; simp [pfoCentered]
    | succ k ih =>
      intro j
      rw [pfoCentered, ih, ih, ih, hE1, hE2, hw]
      ring
  refine ⟨hf k j, ?_⟩
  have hn : ‖1 - I * lam * (Real.sin θ : ℂ)‖ = √(1 + lam ^ 2 * Real.sin θ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have h1 : ‖cexp (j * θ * I)‖ = 1 := by
    have : (j : ℂ) * θ * I = ((j * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hf k j, norm_mul, norm_pow, hn, h1, mul_one]

end Math3.N9
