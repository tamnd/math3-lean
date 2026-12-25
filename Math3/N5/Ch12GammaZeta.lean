/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Meromorphic.Complex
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

These statements are not stated here: the uniqueness of continuation `thm:gz-uniqueness`, the
monodromy theorem `thm:gz-monodromy`, `prop:gz-lacunary`, Hadamard's gap theorem `thm:gz-gap`,
and the Weierstrass product of `1/Γ` in `thm:gz-gamma-product`.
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

/-- **Definition (continuation along a path).** Let `γ : [0, 1] → ℂ` be a path. An analytic
continuation along `γ` is a finite sequence of function elements `(f_0, D_0), …, (f_n, D_n)` with
points `0 = s_0 < s_1 < ⋯ < s_n = 1` such that
1. `γ([s_j, s_{j+1}]) ⊆ D_j` for `j < n`, and `γ(1) ∈ D_n`;
2. `(f_{j+1}, D_{j+1})` is a direct continuation of `(f_j, D_j)` for `j < n`.

Then `(f_n, D_n)` is obtained from `(f_0, D_0)` by continuation along `γ`.

In Lean: the path is a function `γ : ℝ → ℂ`, of which only the values on `[0, 1]` are used. Its
continuity is not a field of the structure; it is a hypothesis of the statements that use it. -/
@[book "def:gz-continuation-path"]
structure ContinuationAlongPathBook (γ : ℝ → ℂ) where
  /-- The number `n` of steps. -/
  n : ℕ
  /-- The points `s_0 < s_1 < ⋯ < s_n`. -/
  s : Fin (n + 1) → ℝ
  /-- `s_0 = 0`. -/
  s_zero : s 0 = 0
  /-- `s_n = 1`. -/
  s_last : s (Fin.last n) = 1
  /-- The points are increasing. -/
  s_strictMono : StrictMono s
  /-- The function elements `(f_0, D_0), …, (f_n, D_n)`. -/
  elem : Fin (n + 1) → FunctionElementBook
  /-- `γ([s_j, s_{j+1}]) ⊆ D_j` for `j < n`. -/
  image_subset : ∀ j : Fin n,
    γ '' Icc (s j.castSucc) (s j.succ) ⊆ ball (elem j.castSucc).c (elem j.castSucc).r
  /-- `γ(1) ∈ D_n`. -/
  last_mem : γ 1 ∈ ball (elem (Fin.last n)).c (elem (Fin.last n)).r
  /-- Each element is a direct continuation of the one before. -/
  direct : ∀ j : Fin n, (elem j.castSucc).IsDirectContinuation (elem j.succ)

/-! ### Natural boundaries -/

/-- **Definition (natural boundary), first part.** Let `D = D(c, R)`. The circle `|z - c| = R` is
the natural boundary of `f` if every point `ζ` of the circle is a singular point of `f`: there are
no disc `E` about `ζ` and holomorphic `g` on `E` with `g = f` on `E ∩ D`.

In Lean: `f` is any function, and the disc is `D(c, R)`. That `f` is the sum of a power series
at `c` of radius `R` is a hypothesis of the statements that use the definition. -/
@[book "def:gz-natural-boundary"]
def IsCircleNaturalBoundaryBook (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : Prop :=
  ∀ ζ ∈ sphere c R, ¬∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball ζ r) ∧
    EqOn g f (ball ζ r ∩ ball c R)

/-- **Definition (natural boundary), second part.** Let `f` be holomorphic on a region `U`. The
boundary of `U` is the natural boundary of `f` if no boundary point `w` has a disc `E` about it
and a holomorphic `g` on `E` that agrees with `f` on a component of `E ∩ U`.

In Lean: that `U` is a region and `f` is holomorphic on it are part of the definition. A component
of `E ∩ U` is `connectedComponentIn (E ∩ U) x` for a point `x ∈ E ∩ U`. -/
@[book "def:gz-natural-boundary"]
def IsNaturalBoundaryBook (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsConnected U ∧ DifferentiableOn ℂ f U ∧
    ∀ w ∈ frontier U, ¬∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball w r) ∧
      ∃ x ∈ ball w r ∩ U, EqOn g f (connectedComponentIn (ball w r ∩ U) x)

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

/-- `Γ(z) z (z + 1) ⋯ (z + n - 1) = Γ(z + n)` when none of the factors is `0`. -/
theorem gamma_mul_prod_range_book (z : ℂ) (n : ℕ) (hz : ∀ j < n, z + j ≠ 0) :
    Gamma z * ∏ j ∈ Finset.range n, (z + j) = Gamma (z + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih fun j hj => hz j (by omega), Nat.cast_succ,
      ← add_assoc, Gamma_add_one _ (hz n (by omega)), mul_comm]

/-- **Theorem (continuation of the gamma function).** The gamma function is holomorphic on
`ℂ \ {0, -1, -2, …}`, and equal to Euler's integral on the half plane `Re z > 0`. It satisfies
`Γ(z + 1) = z Γ(z)` on this set, and `Γ(z) = Γ(z + n + 1) / (z (z + 1) ⋯ (z + n))` for each
`n ≥ 0`.

In Lean: Mathlib's `Complex.differentiableAt_Gamma` and `Complex.Gamma_eq_integral`. The formula
for `Γ(z)` holds for each `z` in the set, so the condition `Re z > -n - 1` is not needed.

Partial: The uniqueness of the continuation is left out. -/
@[book "thm:gz-gamma-continuation"]
theorem gamma_continuation :
    (∀ z : ℂ, (∀ m : ℕ, z ≠ -m) → DifferentiableAt ℂ Gamma z) ∧
      (∀ z : ℂ, 0 < z.re → Gamma z = GammaIntegral z) ∧
      (∀ z : ℂ, (∀ m : ℕ, z ≠ -m) → Gamma (z + 1) = z * Gamma z) ∧
      ∀ (n : ℕ) (z : ℂ), (∀ m : ℕ, z ≠ -m) →
        Gamma z = Gamma (z + n + 1) / ∏ j ∈ Finset.range (n + 1), (z + j) := by
  refine ⟨differentiableAt_Gamma, fun _ hz => Gamma_eq_integral hz,
    fun z hz => Gamma_add_one z (by simpa using hz 0), fun n z hz => ?_⟩
  have hj : ∀ j < n + 1, z + j ≠ 0 := fun j _ h => hz j (eq_neg_of_add_eq_zero_left h)
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j hj' => hj j (Finset.mem_range.mp hj')),
    gamma_mul_prod_range_book z (n + 1) hj]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- `(-n)(-n + 1) ⋯ (-1) = (-1)^n n!`. -/
theorem prod_range_neg_nat_add_book (n : ℕ) :
    ∏ j ∈ Finset.range n, ((-n : ℂ) + j) = (-1) ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ']
    have h : ∀ i ∈ Finset.range n, (-((n + 1 : ℕ) : ℂ) + ((i + 1 : ℕ) : ℂ)) = -n + i := by
      intro i _
      push_cast
      ring
    rw [Finset.prod_congr rfl h, ih, Nat.factorial_succ]
    push_cast
    ring

/-- **Proposition (poles of the gamma function).** Each point `-n`, with `n ≥ 0` an integer, is a
simple pole of `Γ`, with `Res(Γ, -n) = (-1)^n / n!`. So `Γ` is a meromorphic function on `ℂ`.

In Lean: the simple pole is the order `-1` of Mathlib's `meromorphicOrderAt`, and the residue is
`residueBook` on a circle `C(-n, ρ)` with `0 < ρ < 1`. The meromorphy is Mathlib's
`Meromorphic.Gamma`. -/
@[book "prop:gz-gamma-residues"]
theorem gamma_residues (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    meromorphicOrderAt Gamma (-n) = -1 ∧
      residueBook Gamma (-n) ρ = (-1) ^ n / n.factorial ∧ Meromorphic Gamma := by
  -- `Γ` is analytic on the right half plane.
  have hGa : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ Gamma s := fun s hs =>
    DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
      (fun w hw => (differentiableAt_Gamma w fun m hm => by
        subst hm
        have hw' : 0 < (-(m : ℂ)).re := hw
        simp only [neg_re, natCast_re] at hw'
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).differentiableWithinAt)
      ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
  -- The only point `-m` in the disc `D(-n, 1)` is `-n`.
  have hfar : ∀ z ∈ ball (-n : ℂ) 1, ∀ j : ℕ, z = -j → j = n := by
    intro z hz j hzj
    subst hzj
    rw [mem_ball, dist_eq, show (-(j : ℂ)) - -n = (((n : ℝ) - j : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_eq_abs, abs_lt] at hz
    have h1 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith [hz.2])
    have h2 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith [hz.1])
    omega
  set h : ℂ → ℂ := fun z => Gamma (z + (n + 1)) / ∏ j ∈ Finset.range n, (z + j) with hhdef
  have hprod : ∏ j ∈ Finset.range n, ((-n : ℂ) + j) ≠ 0 := by
    rw [prod_range_neg_nat_add_book]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero)
  have hh : AnalyticAt ℂ h (-n) := by
    refine AnalyticAt.div ?_ (by fun_prop) hprod
    exact (hGa _ (by simp)).comp (analyticAt_id.add analyticAt_const)
  have hh0 : h (-n) = (-1) ^ n / n.factorial := by
    simp only [h]
    rw [prod_range_neg_nat_add_book, show (-(n : ℂ)) + (n + 1) = 1 by ring, Gamma_one]
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hev : ∀ᶠ z in 𝓝[≠] (-n : ℂ), Gamma z = (z - -n) ^ (-1 : ℤ) • h z := by
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (-n : ℂ) one_pos)] with z hz
    have hj : ∀ j < n + 1, z + j ≠ 0 := by
      intro j hj hzj
      have := hfar z hz.2 j (eq_neg_of_add_eq_zero_left hzj)
      subst this
      exact hz.1 (eq_neg_of_add_eq_zero_left hzj)
    have hp := gamma_mul_prod_range_book z (n + 1) hj
    rw [Finset.prod_range_succ] at hp
    push_cast at hp
    have h1 : z + n ≠ 0 := hj n (by omega)
    have h2 : ∏ j ∈ Finset.range n, (z + j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j hj' => hj j (by simp at hj'; omega)
    simp only [h, zpow_neg_one, smul_eq_mul, sub_neg_eq_add]
    rw [← hp]
    field_simp
  have hmero : MeromorphicAt Gamma (-n) := Meromorphic.Gamma _
  have hord : meromorphicOrderAt Gamma (-n) = -1 := by
    have hne : h (-n) ≠ 0 := by
      rw [hh0]
      exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero)
    have := (meromorphicOrderAt_eq_int_iff (n := -1) hmero).2 ⟨h, hh, hne, hev⟩
    simpa using this
  have hd : DifferentiableOn ℂ Gamma (ball (-n : ℂ) 1 \ {(-n : ℂ)}) := fun z hz =>
    (differentiableAt_Gamma z fun m hm => hz.2 (by
      rw [hm, hfar z hz.1 m hm]
      exact mem_singleton _)).differentiableWithinAt
  have ht := residue_simple_pole hd hmero hord hρ hρ1
  have ht2 : Tendsto (fun z => (z - -n) * Gamma z) (𝓝[≠] (-n : ℂ)) (𝓝 (h (-n))) := by
    refine (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzn
    rw [hz, zpow_neg_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hzn), one_mul]
  exact ⟨hord, (tendsto_nhds_unique ht ht2).trans hh0, Meromorphic.Gamma⟩

/-- **Theorem (Gauss's limit).** For `z ∉ {0, -1, -2, …}`,
`Γ(z) = lim n! n^z / (z(z + 1)⋯(z + n))`.

In Lean: Mathlib's `Complex.GammaSeq_tendsto_Gamma`, which holds for all `z`.

Partial: The Weierstrass product of `1/Γ`, its locally uniform convergence, and that `1/Γ` extends
to an entire function are left out. -/
theorem gamma_gauss_limit (z : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ z * n.factorial / ∏ j ∈ Finset.range (n + 1), (z + j))
      atTop (𝓝 (Gamma z)) :=
  GammaSeq_tendsto_Gamma z

/-- **Corollary (the gamma function has no zeros).** `Γ(z) ≠ 0` for `z ∉ {0, -1, -2, …}`. So
`1/Γ` is an entire function whose zeros are the simple zeros `0, -1, -2, …`.

In Lean: Mathlib's `Complex.Gamma_ne_zero`, `Complex.differentiable_one_div_Gamma` and
`Complex.Gamma_eq_zero_iff`. In Lean `1/Γ` is `fun z => (Γ z)⁻¹`, with `0⁻¹ = 0`.

Partial: The claim that the zeros of `1/Γ` are simple is left out. -/
@[book "cor:gz-gamma-no-zeros"]
theorem gamma_ne_zero {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    Gamma z ≠ 0 ∧ Differentiable ℂ (fun w : ℂ => (Gamma w)⁻¹) ∧
      ∀ w : ℂ, (Gamma w)⁻¹ = 0 ↔ ∃ m : ℕ, w = -m :=
  ⟨Complex.Gamma_ne_zero hz, differentiable_one_div_Gamma, fun w => by
    rw [inv_eq_zero, Complex.Gamma_eq_zero_iff]⟩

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

/-- **Theorem (Euler product).** For `Re s > 1`, `ζ(s) = ∏_p (1 - p^{-s})⁻¹`, and this is the
limit of the products over the primes `p ≤ N` as `N → ∞`. Moreover `ζ(s) ≠ 0` for `Re s > 1`.

In Lean: Mathlib's `riemannZeta_eulerProduct_tprod`, `riemannZeta_eulerProduct` and
`riemannZeta_ne_zero_of_one_lt_re`. The primes `p ≤ N` are `Nat.primesBelow (N + 1)`. -/
@[book "thm:gz-euler-product"]
theorem euler_product {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s ∧
      Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow (N + 1), (1 - (p : ℂ) ^ (-s))⁻¹) atTop
        (𝓝 (riemannZeta s)) ∧
      riemannZeta s ≠ 0 :=
  ⟨riemannZeta_eulerProduct_tprod hs,
    (riemannZeta_eulerProduct hs).comp (tendsto_add_atTop_nat 1),
    riemannZeta_ne_zero_of_one_lt_re hs⟩

/-- **Theorem (continuation of the zeta function).** The function `ζ(s) - 1/(s - 1)` extends to
a holomorphic function on the half plane `Re s > 0`. So `ζ` extends to a meromorphic function on
`Re s > 0` whose only pole is a simple pole at `1` with the residue `1`.

In Lean: the extension is Mathlib's `riemannZeta₀`, which is entire. Mathlib continues `ζ` to all
of `ℂ \ {1}` (`differentiableAt_riemannZeta`), and the residue is `riemannZeta_residue_one`. -/
@[book "thm:gz-zeta-continuation"]
theorem zeta_continuation :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 0 < s.re} ∧
      ∀ s, s ≠ 1 → F s = riemannZeta s - 1 / (s - 1)) ∧
      (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ riemannZeta s) ∧
      Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by
  refine ⟨⟨riemannZeta₀, differentiable_riemannZeta₀.differentiableOn, fun s hs => ?_⟩,
    fun s hs => differentiableAt_riemannZeta hs, riemannZeta_residue_one⟩
  rw [riemannZeta_eq_inv_sub_add hs, one_div]
  ring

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

/-- **Theorem (functional equation).** The function `Λ(s) = π^{-s/2} Γ(s/2) ζ(s)` extends to a
meromorphic function on `ℂ` with simple poles at `0` and `1` only, with the residues `-1` and `1`,
and `Λ(s) = Λ(1 - s)`. The zeta function extends to a meromorphic function on `ℂ` whose only pole
is the simple pole at `1`. For every `s ≠ 0, 1`,
`ζ(1 - s) = 2 (2π)^{-s} cos(πs/2) Γ(s) ζ(s)`.

In Lean: `Λ` is Mathlib's `completedRiemannZeta`, and it agrees with `π^{-s/2} Γ(s/2) ζ(s)` for
`Re s > 1`. A simple pole with a residue `r` is stated as a limit of `(s - s₀) f(s)`. The formula
for `ζ(1 - s)` is Mathlib's `riemannZeta_one_sub`.

Partial: The formula for `ζ(1 - s)` at `s = -1, -2, …` is left out. At these points `Γ(s)` has a
pole, and in Lean `Γ(s)` is `0` there. -/
@[book "thm:gz-functional-equation"]
theorem functional_equation :
    (∀ s : ℂ, 1 < s.re →
        completedRiemannZeta s = (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ completedRiemannZeta s) ∧
      Tendsto (fun s => s * completedRiemannZeta s) (𝓝[≠] 0) (𝓝 (-1)) ∧
      Tendsto (fun s => (s - 1) * completedRiemannZeta s) (𝓝[≠] 1) (𝓝 1) ∧
      (∀ s, completedRiemannZeta (1 - s) = completedRiemannZeta s) ∧
      (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ riemannZeta s) ∧
      Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) ∧
      ∀ s : ℂ, (∀ n : ℕ, s ≠ -n) → s ≠ 1 → riemannZeta (1 - s) =
        2 * (2 * Real.pi) ^ (-s) * Gamma s * cos (Real.pi * s / 2) * riemannZeta s := by
  have hmap : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun s : ℂ => 1 - s) (𝓝 0) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [sub_eq_self] using hs
  have h0 : Tendsto (fun s => s * completedRiemannZeta s) (𝓝[≠] 0) (𝓝 (-1)) := by
    refine Tendsto.congr (fun s => ?_) (completedRiemannZeta_residue_one.comp hmap).neg
    change -((1 - s - 1) * completedRiemannZeta (1 - s)) = s * completedRiemannZeta s
    rw [completedRiemannZeta_one_sub]
    ring
  refine ⟨fun s hs => ?_, fun s h0 h1 => differentiableAt_completedZeta h0 h1, h0,
    completedRiemannZeta_residue_one, completedRiemannZeta_one_sub,
    fun s hs => differentiableAt_riemannZeta hs, riemannZeta_residue_one,
    fun s hs hs' => riemannZeta_one_sub hs hs'⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  rw [riemannZeta_def_of_ne_zero hs0, ← Gammaℝ_def, mul_comm,
    div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]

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
