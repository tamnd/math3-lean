/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Math3.Core

/-!
# N9 Chapter 6: The wave equation

The statements of Chapter 6 of N9 Partial Differential Equations. The wave equation on the line
is `u_tt = c² u_xx`, with the derivatives written with `deriv`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N9

open Set Real intervalIntegral

/-- d'Alembert's function
`u(x, t) = (g(x + ct) + g(x - ct)) / 2 + (1 / 2c) ∫_{x - ct}^{x + ct} h(y) dy`. -/
noncomputable def pwvDalembert (c : ℝ) (g h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (g (x + c * t) + g (x - c * t)) / 2 + 1 / (2 * c) * ∫ y in (x - c * t)..(x + c * t), h y

private theorem pwv_hasDerivAt_add {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (a b s : ℝ) : HasDerivAt (fun s => f (a + b * s)) (f' (a + b * s) * b) s := by
  have h : HasDerivAt (fun s => a + b * s) b s := by
    have := ((hasDerivAt_id' s).const_mul b).const_add a
    convert this using 1
    ring
  exact (hf _).comp s h

private theorem pwv_hasDerivAt_sub {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (a b s : ℝ) : HasDerivAt (fun s => f (a - b * s)) (f' (a - b * s) * (-b)) s := by
  have h : HasDerivAt (fun s => a - b * s) (-b) s := by
    have := ((hasDerivAt_id' s).const_mul b).const_sub a
    convert this using 1
    ring
  exact (hf _).comp s h

private theorem pwv_hasDerivAt_add_right {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (k s : ℝ) : HasDerivAt (fun s => f (s + k)) (f' (s + k)) s := by
  exact ((hf (s + k)).comp s ((hasDerivAt_id' s).add_const k)).congr_deriv (mul_one _)

private theorem pwv_hasDerivAt_sub_right {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (k s : ℝ) : HasDerivAt (fun s => f (s - k)) (f' (s - k)) s := by
  exact ((hf (s - k)).comp s ((hasDerivAt_id' s).sub_const k)).congr_deriv (mul_one _)

/-- d'Alembert's formula: the function `u` solves `u_tt = c² u_xx` with `u(x, 0) = g(x)` and
`u_t(x, 0) = h(x)`.

In Lean: `g` has the derivatives `g'` and `g''` and `h` has the derivative `h'` at each point,
and part 1 is stated without the claim that `u` is of class `C²`; part 2, the uniqueness, and
part 3, the stability, are not stated. -/
@[book "thm:pwv-dalembert"]
theorem pwv_dalembert {c : ℝ} (hc : 0 < c) {g g' g'' h h' : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : ∀ y, HasDerivAt g' (g'' y) y)
    (hh : ∀ y, HasDerivAt h (h' y) y) :
    (∀ x t, deriv (fun t => deriv (fun t => pwvDalembert c g h x t) t) t =
        c ^ 2 * deriv (fun x => deriv (fun x => pwvDalembert c g h x t) x) x) ∧
      (∀ x, pwvDalembert c g h x 0 = g x) ∧
      ∀ x, deriv (fun t => pwvDalembert c g h x t) 0 = h x := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun y => (hh y).continuousAt
  set H : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, h z with hHdef
  have hH : ∀ y, HasDerivAt H (h y) y := fun y => (hcont.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hu : pwvDalembert c g h = fun x t =>
      (g (x + c * t) + g (x - c * t)) / 2 + 1 / (2 * c) * (H (x + c * t) - H (x - c * t)) := by
    funext x t
    simp only [pwvDalembert, hHdef]
    rw [integral_interval_sub_left (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  have hc' : c ≠ 0 := hc.ne'
  have dt : ∀ x t, HasDerivAt (fun t => pwvDalembert c g h x t)
      ((c * g' (x + c * t) - c * g' (x - c * t)) / 2 +
        1 / (2 * c) * (c * h (x + c * t) + c * h (x - c * t))) t := fun x t => by
    simp only [hu]
    have := ((pwv_hasDerivAt_add hg x c t).add (pwv_hasDerivAt_sub hg x c t)).div_const 2
      |>.add (((pwv_hasDerivAt_add hH x c t).sub (pwv_hasDerivAt_sub hH x c t)).const_mul
        (1 / (2 * c)))
    convert this using 1
    ring
  have dx : ∀ x t, HasDerivAt (fun x => pwvDalembert c g h x t)
      ((g' (x + c * t) + g' (x - c * t)) / 2 +
        1 / (2 * c) * (h (x + c * t) - h (x - c * t))) x := fun x t => by
    simp only [hu]
    have := ((pwv_hasDerivAt_add_right hg (c * t) x).add
      (pwv_hasDerivAt_sub_right hg (c * t) x)).div_const 2 |>.add
        (((pwv_hasDerivAt_add_right hH (c * t) x).sub
          (pwv_hasDerivAt_sub_right hH (c * t) x)).const_mul (1 / (2 * c)))
    exact this
  refine ⟨fun x t => ?_, fun x => ?_, fun x => ?_⟩
  · have e1 : (fun t => deriv (fun t => pwvDalembert c g h x t) t) = fun t =>
        (c * g' (x + c * t) - c * g' (x - c * t)) / 2 +
          1 / (2 * c) * (c * h (x + c * t) + c * h (x - c * t)) := by
      funext t
      exact (dt x t).deriv
    have e2 : (fun x => deriv (fun x => pwvDalembert c g h x t) x) = fun x =>
        (g' (x + c * t) + g' (x - c * t)) / 2 +
          1 / (2 * c) * (h (x + c * t) - h (x - c * t)) := by
      funext x
      exact (dx x t).deriv
    have d1 : HasDerivAt (fun t => (c * g' (x + c * t) - c * g' (x - c * t)) / 2 +
        1 / (2 * c) * (c * h (x + c * t) + c * h (x - c * t))) _ t :=
      (((pwv_hasDerivAt_add hg' x c t).const_mul c).sub
        ((pwv_hasDerivAt_sub hg' x c t).const_mul c)).div_const 2 |>.add
          ((((pwv_hasDerivAt_add hh x c t).const_mul c).add
            ((pwv_hasDerivAt_sub hh x c t).const_mul c)).const_mul (1 / (2 * c)))
    have d2 : HasDerivAt (fun s => (g' (s + c * t) + g' (s - c * t)) / 2 +
        1 / (2 * c) * (h (s + c * t) - h (s - c * t))) _ x :=
      ((pwv_hasDerivAt_add_right hg' (c * t) x).add
        (pwv_hasDerivAt_sub_right hg' (c * t) x)).div_const 2 |>.add
          (((pwv_hasDerivAt_add_right hh (c * t) x).sub
            (pwv_hasDerivAt_sub_right hh (c * t) x)).const_mul (1 / (2 * c)))
    rw [e1, e2, d1.deriv, d2.deriv]
    ring
  · simp only [pwvDalembert, mul_zero, add_zero, sub_zero, integral_same]
    ring
  · rw [(dt x 0).deriv]
    simp only [mul_zero, add_zero, sub_zero]
    rw [show (c * g' x - c * g' x) / 2 + 1 / (2 * c) * (c * h x + c * h x) = c / c * h x by ring,
      div_self hc', one_mul]

/-- The domain of dependence `[x - ct, x + ct]` of the point `(x, t)`.

In Lean: the range of influence of a set `K` is `pwvRangeOfInfluence c K`. -/
@[book "def:pwv-domains"]
def pwvDomainOfDependence (c x t : ℝ) : Set ℝ :=
  Icc (x - c * t) (x + c * t)

/-- The range of influence of a set `K` of the line `t = 0`: the points `(x, t)` with `t ≥ 0`
and `|x - y| ≤ ct` for some `y ∈ K`. -/
def pwvRangeOfInfluence (c : ℝ) (K : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ ∃ y ∈ K, |p.1 - y| ≤ c * p.2}

/-- The leapfrog scheme
`U_j^{k+1} = 2(1 - λ²) U_j^k + λ² (U_{j+1}^k + U_{j-1}^k) - U_j^{k-1}` holds for the values
`U_j^k = (-1)^{j+k} q^k` with `q = (λ + √(λ² - 1))²` when `λ > 1`.

In Lean: the values are written `(-1)^j (-1)^k q^k`; part 1, the exactness for `λ = 1`, part 2,
the bound, and the growth claims of part 3 are not stated. -/
@[book "prop:pwv-leapfrog"]
theorem pwv_leapfrog {lam : ℝ} (hl : 1 < lam) (k : ℕ) (j : ℤ) :
    let q := (lam + √(lam ^ 2 - 1)) ^ 2
    let U : ℕ → ℤ → ℝ := fun k j => (-1 : ℝ) ^ j * (-1) ^ k * q ^ k
    U (k + 2) j = 2 * (1 - lam ^ 2) * U (k + 1) j +
      lam ^ 2 * (U (k + 1) (j + 1) + U (k + 1) (j - 1)) - U k j := by
  intro q U
  have hs : √(lam ^ 2 - 1) ^ 2 = lam ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hq1 : q = 2 * lam ^ 2 - 1 + 2 * lam * √(lam ^ 2 - 1) := by
    simp only [q]
    linear_combination hs
  have hq : q ^ 2 + (2 - 4 * lam ^ 2) * q + 1 = 0 := by
    rw [hq1]
    linear_combination 4 * lam ^ 2 * hs
  simp only [U]
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  linear_combination (-1 : ℝ) ^ j * (-1) ^ k * q ^ k * hq

end Math3.N9
