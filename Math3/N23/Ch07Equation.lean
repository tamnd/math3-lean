/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch07Continuation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# N23 Chapter 7: the hypergeometric equation

The equation `z(1 - z)w'' + (c - (a + b + 1)z)w' - ab w = 0`: the solution `F(a, b; c; z)`, the
second solution `z^{1-c} F(a - c + 1, b - c + 1; 2 - c; z)`, and the dimension of the space of
solutions.
-/

namespace Math3.N23

open Filter Topology
open scoped Nat

/-- The left side `z(1 - z)w'' + (c - (a + b + 1)z)w' - ab w` of the hypergeometric equation. -/
noncomputable def hygfOde (a b c : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z - a * b * w z

/-- The function `w` is a holomorphic solution of the hypergeometric equation on `G`. -/
def IsHygfSolution (a b c : ℂ) (w : ℂ → ℂ) (G : Set ℂ) : Prop :=
  DifferentiableOn ℂ w G ∧ ∀ z ∈ G, hygfOde a b c w z = 0

namespace IsHygfSolution

variable {a b c : ℂ} {w v : ℂ → ℂ} {G : Set ℂ}

theorem mono (h : IsHygfSolution a b c w G) {H : Set ℂ} (hH : H ⊆ G) :
    IsHygfSolution a b c w H :=
  ⟨h.1.mono hH, fun z hz => h.2 z (hH hz)⟩

theorem hasDerivAt (h : IsHygfSolution a b c w G) (hG : IsOpen G) {z : ℂ} (hz : z ∈ G) :
    HasDerivAt w (deriv w z) z :=
  (h.1.differentiableAt (hG.mem_nhds hz)).hasDerivAt

theorem hasDerivAt_deriv (h : IsHygfSolution a b c w G) (hG : IsOpen G) {z : ℂ} (hz : z ∈ G) :
    HasDerivAt (deriv w) (deriv (deriv w) z) z :=
  ((h.1.deriv hG).differentiableAt (hG.mem_nhds hz)).hasDerivAt

end IsHygfSolution

theorem hygfOde_eq_of_hasDerivAt (a b c : ℂ) {w w1 : ℂ → ℂ} {w2 z : ℂ} {G : Set ℂ} (hG : IsOpen G)
    (h1 : ∀ y ∈ G, HasDerivAt w (w1 y) y) (hz : z ∈ G) (h2 : HasDerivAt w1 w2 z) :
    hygfOde a b c w z = z * (1 - z) * w2 + (c - (a + b + 1) * z) * w1 z - a * b * w z := by
  have h3 : deriv w =ᶠ[𝓝 z] w1 := by
    filter_upwards [hG.mem_nhds hz] with y hy using (h1 y hy).deriv
  rw [hygfOde, h3.deriv_eq, h2.deriv, (h1 z hz).deriv]

/-- A linear combination of solutions is a solution. -/
theorem IsHygfSolution.lin {a b c : ℂ} {w v : ℂ → ℂ} {G : Set ℂ} (h : IsHygfSolution a b c w G)
    (h' : IsHygfSolution a b c v G) (hG : IsOpen G) (α β : ℂ) :
    IsHygfSolution a b c (fun z => α * w z + β * v z) G := by
  refine ⟨(h.1.const_mul α).fun_add (h'.1.const_mul β), fun z hz => ?_⟩
  rw [hygfOde_eq_of_hasDerivAt a b c hG (w1 := fun z => α * deriv w z + β * deriv v z)
    (fun y hy => ((h.hasDerivAt hG hy).const_mul α).fun_add ((h'.hasDerivAt hG hy).const_mul β)) hz
    (((h.hasDerivAt_deriv hG hz).const_mul α).fun_add ((h'.hasDerivAt_deriv hG hz).const_mul β))]
  have e1 := h.2 z hz
  have e2 := h'.2 z hz
  rw [hygfOde] at e1 e2
  linear_combination α * e1 + β * e2

/-! ## Power series at 0 -/

/-- Two power series with the same sum near 0 have the same coefficients. -/
theorem coeff_unique {u v : ℕ → ℂ} {f : ℂ → ℂ}
    (hu : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => u n * z ^ n) (f z))
    (hv : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => v n * z ^ n) (f z)) : u = v := by
  have key : ∀ {u : ℕ → ℂ}, (∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => u n * z ^ n) (f z)) →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ u) 0 := by
    intro u h
    refine hasFPowerSeriesAt_iff.2 (h.mono fun z hz => ?_)
    rw [zero_add]
    refine hz.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  ext n
  have h1 := congrArg (fun p => p.coeff n) ((key hu).eq_formalMultilinearSeries (key hv))
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h1

theorem hasSum_taylor {f : ℂ → ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n : ℕ => iteratedDeriv n f 0 / (n ! : ℂ) * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n => ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- The power series of the left side of the equation. -/
theorem hasSum_hygfOde (a b c : ℂ) {w : ℂ → ℂ} {r : ℝ}
    (hw : DifferentiableOn ℂ w (Metric.ball 0 r)) {u : ℕ → ℂ}
    (hu : ∀ n, u n = iteratedDeriv n w 0 / (n ! : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n : ℕ => ((n + 1) * (n + c) * u (n + 1) - (n + a) * (n + b) * u n) * z ^ n)
      (hygfOde a b c w z) := by
  have hw1 := hw.deriv Metric.isOpen_ball
  have hw2 := hw1.deriv Metric.isOpen_ball
  have h0 : HasSum (fun n => u n * z ^ n) (w z) :=
    (hasSum_taylor hw hz).congr_fun fun n => by rw [hu]
  have h1 : HasSum (fun n : ℕ => ((n + 1) * u (n + 1)) * z ^ n) (deriv w z) := by
    refine (hasSum_taylor hw1 hz).congr_fun fun n => ?_
    have h3 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [hu, ← iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp
  have h2 : HasSum (fun n : ℕ => ((n + 2) * (n + 1) * u (n + 2)) * z ^ n) (deriv (deriv w) z) := by
    refine (hasSum_taylor hw2 hz).congr_fun fun n => ?_
    have h3 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h5 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    rw [hu, ← iteratedDeriv_succ', ← iteratedDeriv_succ', Nat.factorial_succ, Nat.factorial_succ,
      show (n : ℂ) + 2 = n + 1 + 1 by ring]
    push_cast
    field_simp
  have s2 := hasSum_shiftCoeff h2
  have h := (((s2.sub (hasSum_shiftCoeff s2)).add (h1.mul_left c)).sub
    ((hasSum_shiftCoeff h1).mul_left (a + b + 1))).sub (h0.mul_left (a * b))
  have hE : hygfOde a b c w z = z * deriv (deriv w) z - z * (z * deriv (deriv w) z) +
      c * deriv w z - (a + b + 1) * (z * deriv w z) - a * b * w z := by
    rw [hygfOde]
    ring
  rw [hE]
  refine h.congr_fun fun n => ?_
  rcases n with _ | _ | n
  · simp only [shiftCoeff]
    push_cast
    ring
  · simp only [shiftCoeff]
    push_cast
    ring
  · simp only [shiftCoeff]
    push_cast
    ring

/-- The recurrence for the coefficients of `F(a, b; c; z)`. -/
theorem hygfCoeff_recurrence (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    (n + 1) * (n + c) * hygfCoeff a b c (n + 1) = (n + a) * (n + b) * hygfCoeff a b c n := by
  have h1 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h3 := poch_ne_zero' hc n
  have h4 : c + n ≠ 0 := add_natCast_ne_zero_of_forall hc n
  rw [hygfCoeff, hygfCoeff, poch_succ, poch_succ, poch_succ, Nat.factorial_succ,
    add_comm (n : ℂ) c, add_comm (n : ℂ) a, add_comm (n : ℂ) b]
  push_cast
  field_simp

/-! ## The first solution -/

theorem hasSum_hygfCut (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : ‖z‖ < 1) :
    HasSum (fun n => hygfCoeff a b c n * z ^ n) (hygfCut a b c z) := by
  rw [hygfCut_eq hc hz]
  exact hasSum_hygfCoeff a b hc hz

theorem hygfCut_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) : hygfCut a b c 0 = 1 := by
  refine (hasSum_hygfCut a b hc (by simp : ‖(0 : ℂ)‖ < 1)).unique ?_
  have h := hasSum_single (f := fun n => hygfCoeff a b c n * (0 : ℂ) ^ n) 0
    (fun n hn => by rw [zero_pow hn, mul_zero])
  simpa only [hygfCoeff_zero, pow_zero, mul_one] using h

theorem ball_subset_cutPlane : Metric.ball (0 : ℂ) 1 ⊆ cutPlane := fun z hz =>
  mem_cutPlane_of_norm_lt_one (by simpa using hz)

theorem hygfCoeff_eq_iteratedDeriv (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    hygfCoeff a b c n = iteratedDeriv n (hygfCut a b c) 0 / (n ! : ℂ) := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_mem_nhds 0 one_pos
  refine congrFun (coeff_unique (f := hygfCut a b c) (u := hygfCoeff a b c)
    (v := fun n => iteratedDeriv n (hygfCut a b c) 0 / (n ! : ℂ)) (h.mono fun z hz => ?_)
    (h.mono fun z hz => ?_)) n
  · exact hasSum_hygfCut a b hc (by simpa using hz)
  · exact hasSum_taylor ((differentiableOn_hygfCut a b hc).mono ball_subset_cutPlane) hz

theorem isHygfSolution_hygfCut (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    IsHygfSolution a b c (hygfCut a b c) cutPlane := by
  have h0 := differentiableOn_hygfCut a b hc
  have h1 := h0.deriv isOpen_cutPlane
  have h2 := h1.deriv isOpen_cutPlane
  have h3 : DifferentiableOn ℂ (hygfOde a b c (hygfCut a b c)) cutPlane :=
    (((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z * (1 - z)) cutPlane).mul h2).add
      ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => c - (a + b + 1) * z) cutPlane).mul h1)).sub
      (h0.const_mul (a * b))
  refine ⟨h0, fun z hz => eqOn_cutPlane h3 (differentiableOn_const (0 : ℂ)) (fun z hz => ?_) hz⟩
  refine (hasSum_hygfOde a b c (h0.mono ball_subset_cutPlane)
    (hygfCoeff_eq_iteratedDeriv a b hc) (by simpa using hz)).unique
    (hasSum_zero.congr_fun fun n => ?_)
  rw [hygfCoeff_recurrence a b hc n, sub_self, zero_mul]

/-- A solution that is holomorphic near 0 is a constant multiple of `F(a, b; c; z)`. -/
theorem eq_const_mul_hygfCut (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) {w : ℂ → ℂ}
    (hw : AnalyticAt ℂ w 0) (h : ∀ᶠ z in 𝓝 (0 : ℂ), hygfOde a b c w z = 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), w z = w 0 * hygfCut a b c z := by
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 (hw.eventually_analyticAt.and h)
  have hd : DifferentiableOn ℂ w (Metric.ball 0 r) := fun z hz =>
    (hr1 z hz).1.differentiableAt.differentiableWithinAt
  set u : ℕ → ℂ := fun n => iteratedDeriv n w 0 / (n ! : ℂ) with hu
  have h1 : (fun n : ℕ => (n + 1) * (n + c) * u (n + 1) - (n + a) * (n + b) * u n) =
      fun _ => (0 : ℂ) := by
    have hb : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r := Metric.ball_mem_nhds 0 hr
    refine coeff_unique (f := fun _ => 0) (hb.mono fun z hz => ?_)
      (Eventually.of_forall fun z => hasSum_zero.congr_fun fun n => zero_mul _)
    have h2 := hasSum_hygfOde a b c hd (u := u) (fun n => rfl) hz
    rwa [(hr1 z hz).2] at h2
  have h3 : ∀ n, u n = u 0 * hygfCoeff a b c n := by
    intro n
    induction n with
    | zero => rw [hygfCoeff_zero, mul_one]
    | succ n ih =>
      have h4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have h5 : (n : ℂ) + c ≠ 0 := by
        rw [add_comm]
        exact add_natCast_ne_zero_of_forall hc n
      have h6 := congrFun h1 n
      have h7 := hygfCoeff_recurrence a b hc n
      refine mul_left_cancel₀ (mul_ne_zero h4 h5) ?_
      beta_reduce at h6
      rw [ih] at h6
      linear_combination h6 - u 0 * h7
  have h8 : u 0 = w 0 := by simp [hu]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr,
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz hz1
  refine (hasSum_taylor hd hz).unique
    (((hasSum_hygfCut a b hc (by simpa using hz1)).mul_left (w 0)).congr_fun fun n => ?_)
  change u n * z ^ n = _
  rw [h3, h8, mul_assoc]

/-! ## The second solution -/

/-- The set `D = ℂ ∖ ((-∞, 0] ∪ [1, ∞))`. -/
def doubleCutPlane : Set ℂ := Complex.slitPlane ∩ cutPlane

theorem isOpen_doubleCutPlane : IsOpen doubleCutPlane :=
  Complex.isOpen_slitPlane.inter isOpen_cutPlane

theorem mem_doubleCutPlane_iff {z : ℂ} :
    z ∈ doubleCutPlane ↔ ∀ x : ℝ, x ≤ 0 ∨ 1 ≤ x → z ≠ x := by
  constructor
  · rintro ⟨h1, h2⟩ x hx rfl
    rcases hx with hx | hx
    · exact absurd (Complex.ofReal_mem_slitPlane.1 h1) hx.not_gt
    · exact h2 x hx rfl
  · intro h
    refine ⟨?_, fun x hx => h x (Or.inr hx)⟩
    by_contra h1
    rw [Complex.mem_slitPlane_iff_not_le_zero, not_not, Complex.le_def] at h1
    exact h z.re (Or.inl (by simpa using h1.1)) (Complex.ext (by simp) (by simpa using h1.2))

theorem mem_doubleCutPlane_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ doubleCutPlane :=
  mem_doubleCutPlane_iff.2 fun x _ h => hz (by rw [h, Complex.ofReal_im])

theorem ofReal_mem_doubleCutPlane {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (x : ℂ) ∈ doubleCutPlane := by
  refine mem_doubleCutPlane_iff.2 fun y hy h => ?_
  have h2 : x = y := by exact_mod_cast h
  rcases hy with hy | hy <;> linarith

theorem isConnected_doubleCutPlane : IsConnected doubleCutPlane := by
  have h0 : ((1 / 2 : ℝ) : ℂ) ∈ doubleCutPlane :=
    ofReal_mem_doubleCutPlane (by norm_num) (by norm_num)
  have h1 : StarConvex ℝ ((1 / 2 : ℝ) : ℂ) cutPlane := by
    intro z hz s t hs ht hst
    have h2 := Complex.starConvex_ofReal_slitPlane (by norm_num : (0 : ℝ) < 1 / 2)
      (mem_cutPlane_iff.1 hz) hs ht hst
    rw [mem_cutPlane_iff]
    have h3 : (s : ℂ) + t = 1 := by exact_mod_cast hst
    convert h2 using 1
    simp only [Complex.real_smul]
    push_cast
    linear_combination -h3
  exact (((Complex.starConvex_ofReal_slitPlane (by norm_num : (0 : ℝ) < 1 / 2)).inter
    h1).isPathConnected h0).isConnected

/-- The second solution `z^{1-c} F(a - c + 1, b - c + 1; 2 - c; z)`. -/
noncomputable def hygfSecond (a b c z : ℂ) : ℂ :=
  z ^ (1 - c) * hygfCut (a - c + 1) (b - c + 1) (2 - c) z

theorem isHygfSolution_hygfSecond (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, 2 - c ≠ -k) :
    IsHygfSolution a b c (hygfSecond a b c) doubleCutPlane := by
  have hv := (isHygfSolution_hygfCut (a - c + 1) (b - c + 1) hc).mono
    (Set.inter_subset_right : doubleCutPlane ⊆ cutPlane)
  have hD := isOpen_doubleCutPlane
  set v := hygfCut (a - c + 1) (b - c + 1) (2 - c) with hvdef
  have hp : ∀ s : ℂ, ∀ y ∈ doubleCutPlane, HasDerivAt (fun z : ℂ => z ^ s) (s * y ^ (s - 1)) y := by
    intro s y hy
    simpa only [mul_one] using (hasDerivAt_id' y).cpow_const (c := s) hy.1
  have h1 : ∀ y ∈ doubleCutPlane, HasDerivAt (hygfSecond a b c)
      ((1 - c) * y ^ (1 - c - 1) * v y + y ^ (1 - c) * deriv v y) y := fun y hy =>
    (hp (1 - c) y hy).fun_mul (hv.hasDerivAt hD hy)
  refine ⟨fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have h2 := (((hp (1 - c - 1) z hz).const_mul (1 - c)).fun_mul (hv.hasDerivAt hD hz)).fun_add
    ((hp (1 - c) z hz).fun_mul (hv.hasDerivAt_deriv hD hz))
  rw [hygfOde_eq_of_hasDerivAt a b c hD h1 hz h2]
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz.1
  have q1 : z ^ (1 - c - 1) = z ^ (1 - c - 1 - 1) * z := by
    rw [Complex.cpow_sub (1 - c - 1) 1 hz0, Complex.cpow_one, div_mul_cancel₀ _ hz0]
  have q2 : z ^ (1 - c) = z ^ (1 - c - 1 - 1) * z * z := by
    rw [← q1, Complex.cpow_sub (1 - c) 1 hz0, Complex.cpow_one, div_mul_cancel₀ _ hz0]
  have e := hv.2 z hz
  rw [hygfOde] at e
  rw [hygfSecond, ← hvdef, q2, q1]
  linear_combination z ^ (1 - c - 1 - 1) * z * z * e

/-! ## The dimension of the space of solutions -/

/-- A solution with `w(z₀) = w'(z₀) = 0` is 0. -/
theorem IsHygfSolution.eqOn_zero {a b c : ℂ} {w : ℂ → ℂ} {G : Set ℂ}
    (h : IsHygfSolution a b c w G) (hG : IsOpen G) (hpre : IsPreconnected G) (h0 : (0 : ℂ) ∉ G)
    (h1 : (1 : ℂ) ∉ G) {z₀ : ℂ} (hz : z₀ ∈ G) (e0 : w z₀ = 0) (e1 : deriv w z₀ = 0) :
    Set.EqOn w 0 G := by
  have ha : AnalyticAt ℂ w z₀ := h.1.analyticAt (hG.mem_nhds hz)
  have ha1 := ha.deriv
  have hne : ∀ z ∈ G, z * (1 - z) ≠ 0 := fun z hz' => mul_ne_zero (fun h2 => h0 (h2 ▸ hz'))
    (sub_ne_zero.2 fun h2 => h1 (h2 ▸ hz'))
  set g1 : ℂ → ℂ := fun z => -(c - (a + b + 1) * z) / (z * (1 - z)) with hg1
  set g2 : ℂ → ℂ := fun z => a * b / (z * (1 - z)) with hg2
  have hg1a : AnalyticAt ℂ g1 z₀ :=
    AnalyticAt.fun_div (by fun_prop) (by fun_prop) (hne z₀ hz)
  have hg2a : AnalyticAt ℂ g2 z₀ :=
    AnalyticAt.fun_div (by fun_prop) (by fun_prop) (hne z₀ hz)
  have hev : deriv (deriv w) =ᶠ[𝓝 z₀] g1 * deriv w + g2 * w := by
    filter_upwards [hG.mem_nhds hz] with z hz'
    have h2 := h.2 z hz'
    rw [hygfOde] at h2
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, hg1, hg2]
    have h3 := hne z hz'
    refine mul_left_cancel₀ h3 ?_
    have h4 : z * (1 - z) * (-(c - (a + b + 1) * z) / (z * (1 - z)) * deriv w z +
        a * b / (z * (1 - z)) * w z) = -(c - (a + b + 1) * z) * deriv w z + a * b * w z := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h3, mul_div_cancel₀ _ h3]
    rw [h4]
    linear_combination h2
  have o1 : analyticOrderAt (deriv w) z₀ + 1 = analyticOrderAt w z₀ := by
    simpa [e0] using ha.analyticOrderAt_deriv_add_one
  have o2 : analyticOrderAt (deriv (deriv w)) z₀ + 1 = analyticOrderAt (deriv w) z₀ := by
    simpa [e1] using ha1.analyticOrderAt_deriv_add_one
  have o3 : analyticOrderAt (deriv w) z₀ ≤ analyticOrderAt (deriv (deriv w)) z₀ := by
    rw [analyticOrderAt_congr hev]
    refine le_trans (le_min ?_ ?_) le_analyticOrderAt_add
    · rw [analyticOrderAt_mul hg1a ha1]
      exact le_add_self
    · rw [analyticOrderAt_mul hg2a ha, ← o1]
      exact le_self_add.trans le_add_self
  have o4 : analyticOrderAt (deriv (deriv w)) z₀ = ⊤ := by
    by_contra hn
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hn
    rw [← o2, ← hn] at o3
    have h5 : n + 1 ≤ n := by exact_mod_cast o3
    lia
  have o5 : analyticOrderAt w z₀ = ⊤ := by rw [← o1, ← o2, o4, top_add, top_add]
  exact (h.1.analyticOnNhd hG).eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz
    (analyticOrderAt_eq_top.1 o5)

/-- The vector space of the holomorphic solutions of the hypergeometric equation on an open set. -/
noncomputable def hygfSolutions (a b c : ℂ) {G : Set ℂ} (hG : IsOpen G) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∃ w : ℂ → ℂ, IsHygfSolution a b c w G ∧ ∀ z : G, f z = w z}
  add_mem' := by
    rintro f g ⟨w, hw, hf⟩ ⟨v, hv, hg⟩
    exact ⟨_, hw.lin hv hG 1 1, fun z => by rw [Pi.add_apply, hf, hg, one_mul, one_mul]⟩
  zero_mem' := ⟨fun _ => 0, ⟨differentiableOn_const 0, fun z _ => by simp [hygfOde]⟩, fun _ => rfl⟩
  smul_mem' := by
    rintro α f ⟨w, hw, hf⟩
    exact ⟨_, hw.lin hw hG α 0, fun z => by
      rw [Pi.smul_apply, hf, smul_eq_mul, zero_mul, add_zero]⟩

section dimension

variable {a b c : ℂ} {G : Set ℂ} (hG : IsOpen G)

/-- A holomorphic function on the plane that represents an element of the space of solutions. -/
private noncomputable def rep (f : hygfSolutions a b c hG) : ℂ → ℂ := Classical.choose f.2

private theorem rep_sol (f : hygfSolutions a b c hG) : IsHygfSolution a b c (rep hG f) G :=
  (Classical.choose_spec f.2).1

private theorem rep_eq (f : hygfSolutions a b c hG) {z : ℂ} (hz : z ∈ G) :
    rep hG f z = f.1 ⟨z, hz⟩ :=
  ((Classical.choose_spec f.2).2 ⟨z, hz⟩).symm

private theorem deriv_rep_lin (α β : ℂ) (f g : hygfSolutions a b c hG) {z : ℂ} (hz : z ∈ G) :
    deriv (rep hG (α • f + β • g)) z = α * deriv (rep hG f) z + β * deriv (rep hG g) z := by
  have h : rep hG (α • f + β • g) =ᶠ[𝓝 z] fun y => α * rep hG f y + β * rep hG g y := by
    filter_upwards [hG.mem_nhds hz] with y hy
    rw [rep_eq hG _ hy, rep_eq hG _ hy, rep_eq hG _ hy]
    rfl
  rw [h.deriv_eq]
  exact ((((rep_sol hG f).hasDerivAt hG hz).const_mul α).fun_add
    (((rep_sol hG g).hasDerivAt hG hz).const_mul β)).deriv

/-- The map `w ↦ (w(z₀), w'(z₀))`. -/
private noncomputable def initialValues {z₀ : ℂ} (hz : z₀ ∈ G) :
    hygfSolutions a b c hG →ₗ[ℂ] ℂ × ℂ where
  toFun f := (f.1 ⟨z₀, hz⟩, deriv (rep hG f) z₀)
  map_add' f g := by
    have h := deriv_rep_lin hG 1 1 f g hz
    rw [one_smul, one_smul, one_mul, one_mul] at h
    rw [h]
    rfl
  map_smul' α f := by
    have h := deriv_rep_lin hG α 0 f f hz
    rw [zero_smul, add_zero, zero_mul, add_zero] at h
    rw [h]
    rfl

private theorem initialValues_injective (hpre : IsPreconnected G) (h0 : (0 : ℂ) ∉ G)
    (h1 : (1 : ℂ) ∉ G) {z₀ : ℂ} (hz : z₀ ∈ G) :
    Function.Injective (initialValues (a := a) (b := b) (c := c) hG hz) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h2 : f.1 ⟨z₀, hz⟩ = 0 := congrArg Prod.fst hf
  have h3 : deriv (rep hG f) z₀ = 0 := congrArg Prod.snd hf
  have h4 := (rep_sol hG f).eqOn_zero hG hpre h0 h1 hz ((rep_eq hG f hz).trans h2) h3
  refine Subtype.ext (funext fun z => ?_)
  exact (rep_eq hG f z.2).symm.trans (h4 z.2)

/-- On a connected open set without 0 and 1 the solutions have dimension at most 2. -/
theorem finrank_hygfSolutions_le (a b c : ℂ) (hG : IsOpen G) (hconn : IsConnected G)
    (h0 : (0 : ℂ) ∉ G) (h1 : (1 : ℂ) ∉ G) :
    Module.Finite ℂ (hygfSolutions a b c hG) ∧
      Module.finrank ℂ (hygfSolutions a b c hG) ≤ 2 := by
  obtain ⟨z₀, hz⟩ := hconn.nonempty
  have h := initialValues_injective (a := a) (b := b) (c := c) hG hconn.isPreconnected h0 h1 hz
  refine ⟨Module.Finite.of_injective _ h, (LinearMap.finrank_le_finrank_of_injective h).trans ?_⟩
  rw [Module.finrank_prod, Module.finrank_self]

end dimension

/-! ## The basis -/

private theorem limit_eq_zero {F V : ℂ → ℂ} {α β s P L : ℂ} {S : Set ℂ} [(𝓝[S] P).NeBot]
    (hF : ContinuousAt F P) (hV : ContinuousAt V P) (hL : Tendsto Complex.log (𝓝[S] P) (𝓝 L))
    (hS : ∀ z ∈ S, z ≠ 0 ∧ α * F z + β * (z ^ s * V z) = 0) :
    α * F P + β * (Complex.exp (L * s) * V P) = 0 := by
  have h1 : Tendsto (fun z => α * F z + β * (Complex.exp (Complex.log z * s) * V z)) (𝓝[S] P)
      (𝓝 (α * F P + β * (Complex.exp (L * s) * V P))) :=
    ((hF.tendsto.mono_left nhdsWithin_le_nhds).const_mul α).add
      ((((Complex.continuous_exp.tendsto _).comp (hL.mul_const s)).mul
        (hV.tendsto.mono_left nhdsWithin_le_nhds)).const_mul β)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← Complex.cpow_def_of_ne_zero (hS z hz).1, (hS z hz).2]

/-- The two solutions on `D` are independent if `c` is not an integer. -/
theorem hygf_independent (a b : ℂ) {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) {α β : ℂ}
    (h : ∀ z ∈ doubleCutPlane, α * hygfCut a b c z + β * hygfSecond a b c z = 0) :
    α = 0 ∧ β = 0 := by
  have hc1 : ∀ k : ℕ, c ≠ -k := fun k hk => hc (-k) (by rw [hk]; push_cast; rfl)
  have hc2 : ∀ k : ℕ, 2 - c ≠ -k := fun k hk => hc (k + 2) (by
    push_cast
    linear_combination -hk)
  set F := hygfCut a b c with hF
  set V := hygfCut (a - c + 1) (b - c + 1) (2 - c) with hV
  have cF : ∀ z ∈ cutPlane, ContinuousAt F z := fun z hz =>
    (differentiableOn_hygfCut a b hc1).continuousOn.continuousAt (isOpen_cutPlane.mem_nhds hz)
  have cV : ∀ z ∈ cutPlane, ContinuousAt V z := fun z hz =>
    (differentiableOn_hygfCut _ _ hc2).continuousOn.continuousAt (isOpen_cutPlane.mem_nhds hz)
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), F z ≠ 0 ∧ V z ≠ 0 :=
    ((cF 0 zero_mem_cutPlane).eventually_ne (by
      rw [hF, hygfCut_zero a b hc1]
      exact one_ne_zero)).and ((cV 0 zero_mem_cutPlane).eventually_ne (by
      rw [hV, hygfCut_zero _ _ hc2]
      exact one_ne_zero))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hε one_pos)
  have hrε : r < ε := hr.trans_le (min_le_left _ _)
  have hr1 : r < 1 := hr.trans_le (min_le_right _ _)
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hFr := (h2 (r : ℂ) (by rwa [mem_ball_zero_iff, hn])).1
  have hVr := (h2 (-(r : ℂ)) (by rwa [mem_ball_zero_iff, norm_neg, hn])).2
  have hPc : -(r : ℂ) ∈ cutPlane := mem_cutPlane_of_norm_lt_one (by rwa [norm_neg, hn])
  have hre : (-(r : ℂ)).re < 0 := by simpa using hr0
  have him : (-(r : ℂ)).im = 0 := by simp
  have n1 : (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_im_lt]
    exact him.le
  have n2 : (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    exact him.ge
  have key : ∀ z : ℂ, z.im ≠ 0 → z ≠ 0 ∧ α * F z + β * (z ^ (1 - c) * V z) = 0 := fun z hz =>
    ⟨fun h3 => hz (by rw [h3, Complex.zero_im]), h z (mem_doubleCutPlane_of_im_ne_zero hz)⟩
  have l1 := limit_eq_zero (S := {z : ℂ | z.im < 0}) (cF _ hPc) (cV _ hPc)
    (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him)
    fun z (hz : z.im < 0) => key z hz.ne
  have l2 := limit_eq_zero (S := {z : ℂ | 0 < z.im}) (cF _ hPc) (cV _ hPc)
    ((Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).mono_left
      (nhdsWithin_mono _ fun z (hz : 0 < z.im) => le_of_lt hz))
    fun z (hz : 0 < z.im) => key z hz.ne'
  have hβ : β = 0 := by
    by_contra hβ
    have h3 := mul_right_cancel₀ hVr (mul_left_cancel₀ hβ (add_left_cancel (l2.trans l1.symm)))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine hc (1 - n) ?_
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    refine mul_right_cancel₀ hpi ?_
    push_cast
    linear_combination -hn
  refine ⟨?_, hβ⟩
  have h4 := h r (ofReal_mem_doubleCutPlane hr0 hr1)
  rw [hβ, zero_mul, add_zero] at h4
  exact (mul_eq_zero.1 h4).resolve_right hFr

/-- **The hypergeometric equation** `z(1 - z)w'' + (c - (a + b + 1)z)w' - ab w = 0`.

1. If `c ∉ {0, -1, -2, …}`, then `F(a, b; c; z)` is a solution on `ℂ ∖ [1, ∞)`, and each solution
   that is holomorphic near 0 is a constant multiple of it.
2. If `c ∉ {2, 3, 4, …}`, then `z^{1-c} F(a - c + 1, b - c + 1; 2 - c; z)` is a solution on
   `D = ℂ ∖ ((-∞, 0] ∪ [1, ∞))`.
3. On a connected open set `G ⊆ ℂ ∖ {0, 1}` the holomorphic solutions form a vector space of
   dimension at most 2. On `D` the solutions in 1 and 2 form a basis if `c ∉ ℤ`. -/
@[book "prop:hygf-ode"]
theorem hygf_ode (a b c : ℂ) :
    ((∀ k : ℕ, c ≠ -k) → IsHygfSolution a b c (hygfCut a b c) cutPlane ∧
      ∀ w : ℂ → ℂ, AnalyticAt ℂ w 0 → (∀ᶠ z in 𝓝 (0 : ℂ), hygfOde a b c w z = 0) →
        ∃ C : ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), w z = C * hygfCut a b c z) ∧
    ((∀ k : ℕ, c ≠ k + 2) → IsHygfSolution a b c
      (fun z => z ^ (1 - c) * hygfCut (a - c + 1) (b - c + 1) (2 - c) z) doubleCutPlane) ∧
    (∀ (G : Set ℂ) (hG : IsOpen G), IsConnected G → (0 : ℂ) ∉ G → (1 : ℂ) ∉ G →
      Module.Finite ℂ (hygfSolutions a b c hG) ∧
        Module.finrank ℂ (hygfSolutions a b c hG) ≤ 2) ∧
    ((∀ k : ℤ, c ≠ k) →
      ∃ B : Module.Basis (Fin 2) ℂ (hygfSolutions a b c isOpen_doubleCutPlane),
        (∀ z, (B 0).1 z = hygfCut a b c z) ∧
          ∀ z, (B 1).1 z = (z : ℂ) ^ (1 - c) * hygfCut (a - c + 1) (b - c + 1) (2 - c) z) := by
  refine ⟨fun hc => ⟨isHygfSolution_hygfCut a b hc, fun w hw h =>
    ⟨w 0, eq_const_mul_hygfCut a b hc hw h⟩⟩, fun hc => ?_, fun G hG hconn h0 h1 =>
    finrank_hygfSolutions_le a b c hG hconn h0 h1, fun hc => ?_⟩
  · exact isHygfSolution_hygfSecond a b fun k hk => hc k (by linear_combination -hk)
  · have hc1 : ∀ k : ℕ, c ≠ -k := fun k hk => hc (-k) (by rw [hk]; push_cast; rfl)
    have hc2 : ∀ k : ℕ, 2 - c ≠ -k := fun k hk => hc (k + 2) (by
      push_cast
      linear_combination -hk)
    have h0 : (0 : ℂ) ∉ doubleCutPlane := fun h => Complex.slitPlane_ne_zero h.1 rfl
    have h1 : (1 : ℂ) ∉ doubleCutPlane := fun h => h.2 1 le_rfl Complex.ofReal_one.symm
    obtain ⟨hfin, hle⟩ := finrank_hygfSolutions_le a b c isOpen_doubleCutPlane
      isConnected_doubleCutPlane h0 h1
    let f1 : hygfSolutions a b c isOpen_doubleCutPlane := ⟨fun z => hygfCut a b c z,
      hygfCut a b c, (isHygfSolution_hygfCut a b hc1).mono Set.inter_subset_right, fun _ => rfl⟩
    let f2 : hygfSolutions a b c isOpen_doubleCutPlane := ⟨fun z => hygfSecond a b c z,
      hygfSecond a b c, isHygfSolution_hygfSecond a b hc2, fun _ => rfl⟩
    have hlin : LinearIndependent ℂ ![f1, f2] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      refine hygf_independent a b hc fun z hz => ?_
      exact congrFun (congrArg Subtype.val hst) ⟨z, hz⟩
    have hcard : Fintype.card (Fin 2) =
        Module.finrank ℂ (hygfSolutions a b c isOpen_doubleCutPlane) :=
      le_antisymm hlin.fintype_card_le_finrank (hle.trans_eq (by simp))
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hlin hcard, fun z => ?_, fun z => ?_⟩
    · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      rfl
    · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      rfl

end Math3.N23
