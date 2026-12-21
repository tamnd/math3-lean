/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Math3.N5.Ch11Entire

/-!
# N5 Chapter 12: Analytic Continuation, Gamma and Zeta

The statements of Chapter 12 of N5 Complex Analysis. The gamma function is Mathlib's
`Complex.Gamma`, Euler's integral is `Complex.GammaIntegral`, the beta function is
`Complex.betaIntegral`, and the zeta function is `riemannZeta`. In Mathlib these functions have
values at their poles as well, and the statements below exclude those points.

These statements are not stated here: continuation along a path `def:gz-continuation-path`, the
natural boundary `def:gz-natural-boundary`, the uniqueness of continuation `thm:gz-uniqueness`,
the monodromy theorem `thm:gz-monodromy`, `prop:gz-lacunary`, Hadamard's gap theorem
`thm:gz-gap`, the residues of the gamma function `prop:gz-gamma-residues`, and the Weierstrass
product of `1/Γ` in `thm:gz-gamma-product`.
-/

namespace Math3.N5

open Set Filter Topology Metric Complex Asymptotics ComplexConjugate

/-! ### Analytic continuation -/

/-- A function element `(f, D)`: an open disc `D = D(c, r)` and a holomorphic function `f` on
`D`. -/
@[book "def:gz-function-element"]
structure FunctionElementBook where
  /-- The centre of the disc. -/
  c : ℂ
  /-- The radius of the disc. -/
  r : ℝ
  /-- The function. -/
  f : ℂ → ℂ
  /-- The function is holomorphic on the disc. -/
  holo : DifferentiableOn ℂ f (ball c r)

/-- A function element `(g, E)` is a direct analytic continuation of `(f, D)` when `D ∩ E` is not
empty and `f = g` on `D ∩ E`. -/
@[book "def:gz-function-element"]
def FunctionElementBook.IsDirectContinuation (e₁ e₂ : FunctionElementBook) : Prop :=
  (ball e₁.c e₁.r ∩ ball e₂.c e₂.r).Nonempty ∧ EqOn e₁.f e₂.f (ball e₁.c e₁.r ∩ ball e₂.c e₂.r)

/-! ### The gamma function -/

/-- **Proposition (Euler's integral is holomorphic).** Euler's integral is holomorphic on the half
plane `Re z > 0`, `Γ(z + 1) = zΓ(z)` there, and `Γ(z̄)` is the conjugate of `Γ(z)`.

In Lean: Mathlib's `Complex.hasDerivAt_GammaIntegral`, `Complex.Gamma_add_one` and
`Complex.Gamma_conj`. -/
@[book "prop:gz-gamma-holomorphic"]
theorem gamma_integral_holomorphic {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ GammaIntegral z ∧ Gamma (z + 1) = z * Gamma z ∧
      Gamma (conj z) = conj (Gamma z) :=
  ⟨(hasDerivAt_GammaIntegral hz).differentiableAt,
    Gamma_add_one z (ne_of_apply_ne re (by rw [zero_re]; exact hz.ne')), Gamma_conj z⟩

/-- **Theorem (continuation of the gamma function).** The gamma function is holomorphic on
`ℂ \ {0, -1, -2, …}`, and equal to Euler's integral on the half plane `Re z > 0`.

In Lean: Mathlib's `Complex.differentiableAt_Gamma` and `Complex.Gamma_eq_integral`. -/
@[book "thm:gz-gamma-continuation"]
theorem gamma_continuation :
    (∀ z : ℂ, (∀ m : ℕ, z ≠ -m) → DifferentiableAt ℂ Gamma z) ∧
      ∀ z : ℂ, 0 < z.re → Gamma z = GammaIntegral z :=
  ⟨differentiableAt_Gamma, fun _ hz => Gamma_eq_integral hz⟩

/-- **Theorem (Gauss's limit), first part.** For `z ∉ {0, -1, -2, …}`,
`Γ(z) = lim n! n^z / (z(z + 1)⋯(z + n))`.

In Lean: Mathlib's `Complex.GammaSeq_tendsto_Gamma`, which holds for all `z`. The Weierstrass
product of `1/Γ` is not stated here. -/
@[book "thm:gz-gamma-product"]
theorem gamma_gauss_limit (z : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ z * n.factorial / ∏ j ∈ Finset.range (n + 1), (z + j))
      atTop (𝓝 (Gamma z)) :=
  GammaSeq_tendsto_Gamma z

/-- **Corollary (the gamma function has no zeros).** `Γ(z) ≠ 0` for `z ∉ {0, -1, -2, …}`.

In Lean: Mathlib's `Complex.Gamma_ne_zero`. -/
@[book "cor:gz-gamma-no-zeros"]
theorem gamma_ne_zero {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) : Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero hz

/-- **Theorem (reflection formula).** `Γ(z) Γ(1 - z) = π / sin πz`.

In Lean: Mathlib's `Complex.Gamma_mul_Gamma_one_sub`. At the integers both sides are `0` in
Lean. -/
@[book "thm:gz-reflection"]
theorem gamma_reflection (z : ℂ) : Gamma z * Gamma (1 - z) = Real.pi / sin (Real.pi * z) :=
  Gamma_mul_Gamma_one_sub z

/-- **Theorem (Legendre's duplication formula).** `Γ(z) Γ(z + 1/2) = 2^{1 - 2z} √π Γ(2z)`.

In Lean: Mathlib's `Complex.Gamma_mul_Gamma_add_half`. -/
@[book "thm:gz-duplication"]
theorem gamma_duplication (z : ℂ) :
    Gamma z * Gamma (z + 1 / 2) = Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * (Real.sqrt Real.pi) :=
  Gamma_mul_Gamma_add_half z

/-- The beta function `B(a, b) = ∫_0^1 t^{a - 1} (1 - t)^{b - 1} dt`, Mathlib's
`Complex.betaIntegral`. -/
@[book "def:gz-beta"]
noncomputable abbrev betaBook (a b : ℂ) : ℂ :=
  betaIntegral a b

/-- **Proposition (beta and gamma).** For `Re a > 0` and `Re b > 0`,
`Γ(a) Γ(b) = Γ(a + b) B(a, b)`.

In Lean: Mathlib's `Complex.Gamma_mul_Gamma_eq_betaIntegral`. -/
@[book "prop:gz-beta-gamma"]
theorem beta_gamma {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Gamma a * Gamma b = Gamma (a + b) * betaBook a b :=
  Gamma_mul_Gamma_eq_betaIntegral ha hb

/-! ### The zeta function -/

/-- The Riemann zeta function, Mathlib's `riemannZeta`. For `Re s > 1` it is `∑ 1/n^s`; see
`zetaBook_eq_tsum`. -/
@[book "def:gz-zeta"]
noncomputable abbrev zetaBook (s : ℂ) : ℂ :=
  riemannZeta s

/-- For `Re s > 1`, `ζ(s) = ∑_{n ≥ 1} 1/n^s`. In Lean the term `n = 0` is `0`. -/
theorem zetaBook_eq_tsum {s : ℂ} (hs : 1 < s.re) : zetaBook s = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_cpow hs

/-- **Theorem (Euler product).** For `Re s > 1`, `ζ(s) = ∏_p (1 - p^{-s})⁻¹`.

In Lean: Mathlib's `riemannZeta_eulerProduct_tprod`. -/
@[book "thm:gz-euler-product"]
theorem euler_product {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

/-- **Theorem (continuation of the zeta function).** `ζ` is holomorphic at each `s ≠ 1`.

In Lean: Mathlib's `differentiableAt_riemannZeta`. The book continues `ζ` to `Re s > 0`, and
Mathlib to all of `ℂ \ {1}`. -/
@[book "thm:gz-zeta-continuation"]
theorem zeta_continuation {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs

/-- The theta function `θ(t) = ∑_{n ∈ ℤ} e^{-πn²t}`, as Mathlib's `jacobiTheta` at `τ = it`. -/
@[book "def:gz-theta"]
noncomputable def thetaBook (t : ℝ) : ℂ :=
  jacobiTheta (t * I)

/-- **Proposition (transformation of theta).** For `τ` in the upper half plane,
`θ(-1/τ) = (-iτ)^{1/2} θ(τ)`. At `τ = it` this is `θ(1/t) = √t θ(t)`.

In Lean: Mathlib's `jacobiTheta_S_smul`. -/
@[book "prop:gz-theta"]
theorem theta_transform (τ : UpperHalfPlane) :
    jacobiTheta ↑(ModularGroup.S • τ) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta τ :=
  jacobiTheta_S_smul τ

/-- **Theorem (functional equation).** For `s ∉ {0, -1, -2, …}` and `s ≠ 1`,
`ζ(1 - s) = 2 (2π)^{-s} Γ(s) cos(πs/2) ζ(s)`.

In Lean: Mathlib's `riemannZeta_one_sub`. -/
@[book "thm:gz-functional-equation"]
theorem functional_equation {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) :
    riemannZeta (1 - s) =
      2 * (2 * Real.pi) ^ (-s) * Gamma s * cos (Real.pi * s / 2) * riemannZeta s :=
  riemannZeta_one_sub hs hs'

/-- **Proposition (zeta at the negative integers).** `ζ(-k) = (-1)^k B_{k+1}/(k + 1)`.

In Lean: Mathlib's `riemannZeta_neg_nat_eq_bernoulli`. -/
@[book "prop:gz-zeta-bernoulli"]
theorem zeta_neg_nat (k : ℕ) :
    riemannZeta (-k) = (-1 : ℂ) ^ k * bernoulli (k + 1) / (k + 1) :=
  riemannZeta_neg_nat_eq_bernoulli k

/-- **Theorem (no zeros on the line `Re s = 1`).** `ζ(1 + it) ≠ 0` for real `t`.

In Lean: Mathlib's `riemannZeta_ne_zero_of_one_le_re`. In Lean `ζ(1)` has a value, and it is not
`0` either. -/
@[book "thm:gz-no-zeros-line"]
theorem zeta_ne_zero_line (t : ℝ) : riemannZeta (1 + t * I) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp)

/-- **Theorem (prime number theorem).** `π(x) ~ x / log x` as `x → ∞`.

In Lean: Mathlib's `Nat.isEquivalent_primeCounting`. -/
@[book "thm:gz-prime-number"]
theorem prime_number_theorem :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x => x / Real.log x :=
  Nat.isEquivalent_primeCounting

end Math3.N5
