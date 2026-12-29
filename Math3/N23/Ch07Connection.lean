/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.N23.Ch07Equation
import Math3.N23.Ch07Pfaff
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# N23 Chapter 7: connection formulas

The hypergeometric function near 1 and near infinity. For `0 < Re(c - a - b) < 1` both coefficients
at 1 come from Gauss's theorem, applied to `F` and to its derivative. The identity theorem in `c`
gives all other parameters. The formula at infinity follows with Pfaff's transformation.
-/

namespace Math3.N23

open Filter Topology
open scoped Nat

/-- The derivative `F'(a, b; c; z) = (ab/c) F(a + 1, b + 1; c + 1; z)`. -/
theorem deriv_hygfCut (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : z ∈ cutPlane) :
    deriv (hygfCut a b c) z = a * b / c * hygfCut (a + 1) (b + 1) (c + 1) z := by
  have hd := differentiableOn_hygfCut a b hc
  have hc0 : c ≠ 0 := by simpa using hc 0
  refine eqOn_cutPlane (hd.deriv isOpen_cutPlane)
    ((differentiableOn_hygfCut (a + 1) (b + 1) (add_one_ne_neg hc)).const_mul (a * b / c))
    (fun w hw => ?_) hz
  refine (hasSum_taylor ((hd.deriv isOpen_cutPlane).mono ball_subset_cutPlane)
    (by simpa using hw)).unique
    (((hasSum_hygfCut (a + 1) (b + 1) (add_one_ne_neg hc) hw).mul_left (a * b / c)).congr_fun
      fun n => ?_)
  have h1 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n + 1) ! : ℂ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have h3 := (eq_div_iff h2).1 (hygfCoeff_eq_iteratedDeriv a b hc (n + 1))
  have h4 := poch_ne_zero' (add_one_ne_neg hc) n
  have h5 : hygfCoeff a b c (n + 1) * ((n + 1) ! : ℂ) / (n ! : ℂ) =
      a * b / c * hygfCoeff (a + 1) (b + 1) (c + 1) n := by
    have h6 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [hygfCoeff, hygfCoeff, poch_succ_left, poch_succ_left, poch_succ_left, Nat.factorial_succ]
    push_cast
    field_simp
  rw [← iteratedDeriv_succ', ← h3, h5, mul_assoc]

/-- The substitution `z → 1 - z` keeps the form of the equation. -/
theorem IsHygfSolution.comp_one_sub {a b c : ℂ} {w : ℂ → ℂ} {G : Set ℂ}
    (h : IsHygfSolution a b c w G) :
    IsHygfSolution a b (a + b - c + 1) (fun v => w (1 - v)) ((fun v => 1 - v) ⁻¹' G) := by
  refine ⟨h.1.comp (by fun_prop) fun v hv => hv, fun v hv => ?_⟩
  have e1 : deriv (fun v => w (1 - v)) = fun v => -deriv w (1 - v) := by
    ext v
    exact deriv_comp_const_sub ..
  have e2 : deriv (fun v => -deriv w (1 - v)) v = deriv (deriv w) (1 - v) := by
    have h1 : deriv (fun v => deriv w (1 - v)) v = -deriv (deriv w) (1 - v) :=
      deriv_comp_const_sub ..
    rw [deriv.fun_neg, h1, neg_neg]
  have h2 := h.2 (1 - v) hv
  rw [hygfOde] at h2
  rw [hygfOde, e1, e2]
  linear_combination h2

theorem one_sub_mem_cutPlane {v : ℂ} (hv : v ∈ Complex.slitPlane) : 1 - v ∈ cutPlane := by
  rw [mem_cutPlane_iff, sub_sub_cancel]
  exact hv

/-! ## The coefficients exist -/

private theorem connection_exists (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hδ : ∀ k : ℤ, c - a - b ≠ k) :
    ∃ A₁ A₂ : ℂ, ∀ v ∈ doubleCutPlane, hygfCut a b c (1 - v) =
      A₁ * hygfCut a b (a + b - c + 1) v +
        A₂ * (v ^ (c - a - b) * hygfCut (c - a) (c - b) (c - a - b + 1) v) := by
  have hc' : ∀ k : ℤ, a + b - c + 1 ≠ k := fun k hk => hδ (1 - k) (by
    push_cast
    linear_combination -hk)
  have hc2 : ∀ k : ℕ, c - a - b + 1 ≠ -k := fun k hk => hδ (-k - 1) (by
    push_cast
    linear_combination hk)
  obtain ⟨B, hB0, hB1⟩ := (hygf_ode a b (a + b - c + 1)).2.2.2 hc'
  let f : hygfSolutions a b (a + b - c + 1) isOpen_doubleCutPlane :=
    ⟨fun v => hygfCut a b c (1 - v), fun v => hygfCut a b c (1 - v),
      ((isHygfSolution_hygfCut a b hc).comp_one_sub).mono fun v hv => one_sub_mem_cutPlane hv.1,
      fun _ => rfl⟩
  refine ⟨B.repr f 0, B.repr f 1, fun v hv => ?_⟩
  have h1 := B.sum_repr f
  rw [Fin.sum_univ_two] at h1
  have h2 : B.repr f 0 * (B 0).1 ⟨v, hv⟩ + B.repr f 1 * (B 1).1 ⟨v, hv⟩ =
      hygfCut a b c (1 - v) := congrFun (congrArg Subtype.val h1) ⟨v, hv⟩
  rw [hB0, hB1, show 1 - (a + b - c + 1) = c - a - b by ring,
    show a - (a + b - c + 1) + 1 = c - b by ring, show b - (a + b - c + 1) + 1 = c - a by ring,
    show 2 - (a + b - c + 1) = c - a - b + 1 by ring, hygfCut_symm (c - b) (c - a) hc2 hv.2] at h2
  exact h2.symm

/-! ## Limits at 0 and 1 -/

private theorem tendsto_ofReal_zero : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  rwa [Complex.ofReal_zero] at h

private theorem tendsto_ofReal_cpow {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ s) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Complex.continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).tendsto).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [Complex.ofReal_zero, Complex.zero_cpow fun h0 => by simp [h0] at hs] at h

private theorem eventually_mem_doubleCutPlane :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) ∈ doubleCutPlane := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact ofReal_mem_doubleCutPlane ht.1 ht.2

/-- The limit of `F(a, b; c; 1 - t)` as `t → 0+` is Gauss's value. -/
theorem tendsto_hygfCut_one (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (h : 0 < (c - a - b).re) :
    Tendsto (fun t : ℝ => hygfCut a b c (1 - t)) (𝓝[>] 0)
      (𝓝 (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)))) := by
  obtain ⟨-, h2, h3⟩ := hygf_gauss a b hc h
  rw [← h3]
  have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hn : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖(1 : ℂ) - t‖ < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have h4 : Tendsto (fun t : ℝ => (1 : ℂ) - t) (𝓝[>] 0) (𝓝[Metric.closedBall (0 : ℂ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hn.mono fun t ht => by simpa using ht.le⟩
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub tendsto_ofReal_zero
  refine ((h2 1 h1).tendsto.comp h4).congr' (hn.mono fun t ht => ?_)
  exact (hygfCut_eq hc ht).symm

private theorem tendsto_hygfCut_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    Tendsto (fun t : ℝ => hygfCut a b c t) (𝓝[>] 0) (𝓝 1) := by
  have h := ((differentiableOn_hygfCut a b hc).continuousOn.continuousAt
    (isOpen_cutPlane.mem_nhds zero_mem_cutPlane)).tendsto
  rw [hygfCut_zero a b hc] at h
  exact h.comp tendsto_ofReal_zero

private theorem tendsto_deriv_hygfCut_zero (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) :
    Tendsto (fun t : ℝ => deriv (hygfCut a b c) t) (𝓝[>] 0) (𝓝 (deriv (hygfCut a b c) 0)) :=
  (((differentiableOn_hygfCut a b hc).deriv isOpen_cutPlane).continuousOn.continuousAt
    (isOpen_cutPlane.mem_nhds zero_mem_cutPlane)).tendsto.comp tendsto_ofReal_zero

/-! ## The coefficients for `0 < Re(c - a - b) < 1` -/

section strip

variable {a b c A₁ A₂ : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hδ : ∀ k : ℤ, c - a - b ≠ k)
  (h0 : 0 < (c - a - b).re)
  (h : ∀ v ∈ doubleCutPlane, hygfCut a b c (1 - v) = A₁ * hygfCut a b (a + b - c + 1) v +
    A₂ * (v ^ (c - a - b) * hygfCut (c - a) (c - b) (c - a - b + 1) v))

include hδ

private theorem ne_neg_one : ∀ k : ℕ, a + b - c + 1 ≠ -k := fun k hk => hδ (1 + k) (by
  push_cast
  linear_combination -hk)

private theorem ne_neg_two : ∀ k : ℕ, c - a - b + 1 ≠ -k := fun k hk => hδ (-k - 1) (by
  push_cast
  linear_combination hk)

include hc h0 h

private theorem connection_first : A₁ = Complex.Gamma c * Complex.Gamma (c - a - b) /
    (Complex.Gamma (c - a) * Complex.Gamma (c - b)) := by
  have h1 := ((tendsto_hygfCut_zero a b (ne_neg_one hδ)).const_mul A₁).add
    (((tendsto_ofReal_cpow h0).mul
      (tendsto_hygfCut_zero (c - a) (c - b) (ne_neg_two hδ))).const_mul A₂)
  rw [mul_one, zero_mul, mul_zero, add_zero] at h1
  exact tendsto_nhds_unique (h1.congr' (eventually_mem_doubleCutPlane.mono fun t ht =>
    (h t ht).symm)) (tendsto_hygfCut_one a b hc h0)

omit h0 in
private theorem connection_deriv {v : ℂ} (hv : v ∈ doubleCutPlane) :
    -(a * b / c) * hygfCut (c - a) (c - b) (c + 1) (1 - v) =
      A₁ * (deriv (hygfCut a b (a + b - c + 1)) v * v ^ (1 - (c - a - b))) +
        A₂ * ((c - a - b) * hygfCut (c - a) (c - b) (c - a - b + 1) v +
          v * deriv (hygfCut (c - a) (c - b) (c - a - b + 1)) v) := by
  have hv0 : v ≠ 0 := Complex.slitPlane_ne_zero hv.1
  have hv1 := one_sub_mem_cutPlane hv.1
  have hd (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (hz : z ∈ cutPlane) :
      HasDerivAt (hygfCut a b c) (deriv (hygfCut a b c) z) z :=
    ((differentiableOn_hygfCut a b hc).differentiableAt (isOpen_cutPlane.mem_nhds hz)).hasDerivAt
  have d1 : HasDerivAt (fun v => hygfCut a b c (1 - v)) (-deriv (hygfCut a b c) (1 - v)) v :=
    (hd a b hc hv1).comp_const_sub 1 v
  have hpow : HasDerivAt (fun z : ℂ => z ^ (c - a - b))
      ((c - a - b) * v ^ (c - a - b - 1)) v := by
    simpa only [mul_one] using (hasDerivAt_id' v).cpow_const (c := c - a - b) hv.1
  have d2 := ((hd a b (ne_neg_one hδ) hv.2).const_mul A₁).fun_add
    ((hpow.fun_mul (hd (c - a) (c - b) (ne_neg_two hδ) hv.2)).const_mul A₂)
  have hev : (fun v => hygfCut a b c (1 - v)) =ᶠ[𝓝 v] fun v =>
      A₁ * hygfCut a b (a + b - c + 1) v +
        A₂ * (v ^ (c - a - b) * hygfCut (c - a) (c - b) (c - a - b + 1) v) := by
    filter_upwards [isOpen_doubleCutPlane.mem_nhds hv] with y hy using h y hy
  have h1 := (d1.congr_of_eventuallyEq hev.symm).unique d2
  have h2 := (hygf_pfaff_euler (a + 1) (b + 1) (add_one_ne_neg hc) hv1).2.2
  rw [sub_sub_cancel, show c + 1 - (a + 1) - (b + 1) = c - a - b - 1 by ring,
    show c + 1 - (a + 1) = c - a by ring, show c + 1 - (b + 1) = c - b by ring] at h2
  rw [deriv_hygfCut a b hc hv1, h2] at h1
  have p1 : v ^ (c - a - b - 1) * v ^ (1 - (c - a - b)) = 1 := by
    rw [← Complex.cpow_add _ _ hv0, show c - a - b - 1 + (1 - (c - a - b)) = 0 by ring,
      Complex.cpow_zero]
  have p2 : v ^ (c - a - b) * v ^ (1 - (c - a - b)) = v := by
    rw [← Complex.cpow_add _ _ hv0, show c - a - b + (1 - (c - a - b)) = 1 by ring,
      Complex.cpow_one]
  set R := hygfCut (c - a) (c - b) (c + 1) (1 - v)
  set Q := hygfCut (c - a) (c - b) (c - a - b + 1) v
  set Q' := deriv (hygfCut (c - a) (c - b) (c - a - b + 1)) v
  linear_combination v ^ (1 - (c - a - b)) * h1 + (a * b / c * R + A₂ * (c - a - b) * Q) * p1 +
    A₂ * Q' * p2

omit h0 in
private theorem connection_second (h1 : (c - a - b).re < 1) :
    A₂ = Complex.Gamma c * Complex.Gamma (a + b - c) / (Complex.Gamma a * Complex.Gamma b) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hδ0 : c - a - b ≠ 0 := by simpa using hδ 0
  have hre : 0 < (1 - (c - a - b)).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hre' : 0 < (c + 1 - (c - a) - (c - b)).re := by
    rw [show c + 1 - (c - a) - (c - b) = 1 - (c - a - b) by ring]
    exact hre
  have l1 := (tendsto_hygfCut_one (c - a) (c - b) (add_one_ne_neg hc) hre').const_mul (-(a * b / c))
  have l2 := (((tendsto_deriv_hygfCut_zero a b (ne_neg_one hδ)).mul
    (tendsto_ofReal_cpow hre)).const_mul A₁).add
    ((((tendsto_hygfCut_zero (c - a) (c - b) (ne_neg_two hδ)).const_mul (c - a - b)).add
      (tendsto_ofReal_zero.mul
        (tendsto_deriv_hygfCut_zero (c - a) (c - b) (ne_neg_two hδ)))).const_mul A₂)
  have h2 := tendsto_nhds_unique (l1.congr' (eventually_mem_doubleCutPlane.mono fun t ht =>
    connection_deriv hc hδ h ht)) l2
  rw [mul_zero, mul_zero, zero_add, mul_one, zero_mul, add_zero,
    show c + 1 - (c - a) - (c - b) = -(c - a - b) + 1 by ring,
    show c + 1 - (c - a) = a + 1 by ring, show c + 1 - (c - b) = b + 1 by ring,
    Complex.Gamma_add_one c hc0, Complex.Gamma_add_one _ (neg_ne_zero.2 hδ0)] at h2
  have ga := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
  have gb := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b
  refine mul_right_cancel₀ hδ0 (h2.symm.trans ?_)
  rw [div_eq_mul_inv _ (Complex.Gamma a * Complex.Gamma b), mul_inv, ga, gb,
    div_eq_mul_inv _ (Complex.Gamma (a + 1) * Complex.Gamma (b + 1)), mul_inv,
    show a + b - c = -(c - a - b) by ring]
  field_simp

end strip

/-! ## The connection between 0 and 1 -/

/-- The parameters `c` of the connection formula. -/
private def connDomain (a b : ℂ) : Set ℂ :=
  {c | (∀ k : ℕ, c ≠ -k) ∧ ∀ k : ℤ, c - a - b ≠ k}

private theorem connDomain_eq (a b : ℂ) : connDomain a b =
    ((Set.range fun k : ℕ => -(k : ℂ)) ∪ Set.range fun k : ℤ => (k : ℂ) + a + b)ᶜ := by
  ext c
  simp only [connDomain, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_range, not_or,
    not_exists]
  refine and_congr (forall_congr' fun k => ne_comm) (forall_congr' fun k => not_congr ?_)
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

private theorem countable_connDomain_compl (a b : ℂ) :
    ((Set.range fun k : ℕ => -(k : ℂ)) ∪ Set.range fun k : ℤ => (k : ℂ) + a + b).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

private theorem isOpen_connDomain (a b : ℂ) : IsOpen (connDomain a b) := by
  have h : connDomain a b = digammaDomain ∩
      (fun c : ℂ => c - a - b) ⁻¹' (Set.range ((↑) : ℤ → ℂ))ᶜ := by
    ext c
    refine and_congr Iff.rfl ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, not_exists]
    exact forall_congr' fun k => ne_comm
  rw [h]
  exact isOpen_digammaDomain.inter
    (Complex.isClosed_range_intCast.isOpen_compl.preimage (by fun_prop))

private theorem isPreconnected_connDomain (a b : ℂ) : IsPreconnected (connDomain a b) := by
  rw [connDomain_eq]
  exact ((countable_connDomain_compl a b).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected

/-- The right side of the connection formula, as a function of `c`. -/
private noncomputable def connRight (a b z c : ℂ) : ℂ :=
  Complex.Gamma c * Complex.Gamma (c - a - b) *
      ((Complex.Gamma (c - a))⁻¹ * (Complex.Gamma (c - b))⁻¹) *
        hygfCut a b (a + b - c + 1) (1 - z) +
    Complex.Gamma c * Complex.Gamma (a + b - c) * ((Complex.Gamma a)⁻¹ * (Complex.Gamma b)⁻¹) *
      ((1 - z) ^ (c - a - b) * hygfCut (c - a) (c - b) (c - a - b + 1) (1 - z))

private theorem differentiableOn_connRight (a b : ℂ) {z : ℂ} (hz : z ∈ doubleCutPlane) :
    DifferentiableOn ℂ (connRight a b z) (connDomain a b) := by
  have hO := isOpen_connDomain a b
  have hz1 : 1 - z ∈ cutPlane := one_sub_mem_cutPlane hz.1
  have hz0 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (mem_cutPlane_iff.1 hz.2)
  have g1 : DifferentiableOn ℂ Complex.Gamma (connDomain a b) := fun c hc =>
    (Complex.differentiableAt_Gamma c hc.1).differentiableWithinAt
  have g2 : DifferentiableOn ℂ (fun c => Complex.Gamma (c - a - b)) (connDomain a b) := by
    intro c hc
    have h1 : DifferentiableAt ℂ Complex.Gamma (c - a - b) :=
      Complex.differentiableAt_Gamma _ fun m hm => hc.2 (-m) (by rw [hm]; push_cast; rfl)
    exact (h1.comp c (by fun_prop : DifferentiableAt ℂ (fun c => c - a - b)
      c)).differentiableWithinAt
  have g3 : DifferentiableOn ℂ (fun c => Complex.Gamma (a + b - c)) (connDomain a b) := by
    intro c hc
    have h1 : DifferentiableAt ℂ Complex.Gamma (a + b - c) :=
      Complex.differentiableAt_Gamma _ fun m hm => hc.2 m (by
        push_cast
        linear_combination -hm)
    exact (h1.comp c (by fun_prop : DifferentiableAt ℂ (fun c => a + b - c)
      c)).differentiableWithinAt
  have g5 : DifferentiableOn ℂ (fun c => (1 - z) ^ (c - a - b)) (connDomain a b) := fun c _ =>
    (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hz0)).differentiableWithinAt
  have f1 : DifferentiableOn ℂ (fun c => hygfCut a b (a + b - c + 1) (1 - z)) (connDomain a b) :=
    differentiableOn_hygfCut_comp hO (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun c hc => ne_neg_one hc.2) fun _ _ => hz1
  have f2 : DifferentiableOn ℂ (fun c => hygfCut (c - a) (c - b) (c - a - b + 1) (1 - z))
      (connDomain a b) :=
    differentiableOn_hygfCut_comp hO (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun c hc => ne_neg_two hc.2) fun _ _ => hz1
  have g4a : DifferentiableOn ℂ (fun c => (Complex.Gamma (c - a))⁻¹) (connDomain a b) :=
    (Complex.differentiable_one_div_Gamma.comp
      (by fun_prop : Differentiable ℂ fun c : ℂ => c - a)).differentiableOn
  have g4b : DifferentiableOn ℂ (fun c => (Complex.Gamma (c - b))⁻¹) (connDomain a b) :=
    (Complex.differentiable_one_div_Gamma.comp
      (by fun_prop : Differentiable ℂ fun c : ℂ => c - b)).differentiableOn
  exact (((g1.mul g2).mul (g4a.mul g4b)).mul f1).add
    (((g1.mul g3).mul_const _).mul (g5.mul f2))

/-- **Connection between 0 and 1.** Let `c ∉ {0, -1, -2, …}` and `c - a - b ∉ ℤ`. For
`z ∈ D = ℂ ∖ ((-∞, 0] ∪ [1, ∞))`,
`F(a, b; c; z) = C₁ F(a, b; a + b - c + 1; 1 - z)`
`+ C₂ (1 - z)^{c - a - b} F(c - a, c - b; c - a - b + 1; 1 - z)` with
`C₁ = Γ(c)Γ(c - a - b) / (Γ(c - a)Γ(c - b))` and `C₂ = Γ(c)Γ(a + b - c) / (Γ(a)Γ(b))`. A quotient
with a pole of `Γ` in the denominator is 0. -/
@[book "thm:hygf-connection-one"]
theorem hygf_connection_one (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hδ : ∀ k : ℤ, c - a - b ≠ k) (hz : z ∈ doubleCutPlane) :
    hygfCut a b c z =
      Complex.Gamma c * Complex.Gamma (c - a - b) /
          (Complex.Gamma (c - a) * Complex.Gamma (c - b)) *
        hygfCut a b (a + b - c + 1) (1 - z) +
      Complex.Gamma c * Complex.Gamma (a + b - c) / (Complex.Gamma a * Complex.Gamma b) *
        ((1 - z) ^ (c - a - b) * hygfCut (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  have hO := isOpen_connDomain a b
  have hz' : 1 - z ∈ doubleCutPlane := ⟨mem_cutPlane_iff.1 hz.2, one_sub_mem_cutPlane hz.1⟩
  have hF : DifferentiableOn ℂ (fun c => hygfCut a b c z) (connDomain a b) :=
    differentiableOn_hygfCut_comp hO (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun c hc => hc.1) fun _ _ => hz.2
  have hre : Continuous fun c : ℂ => (c - a - b).re :=
    Complex.continuous_re.comp ((continuous_id.sub continuous_const).sub continuous_const)
  have hU : IsOpen {c : ℂ | 0 < (c - a - b).re ∧ (c - a - b).re < 1} := by
    have hU₁ : IsOpen {c : ℂ | 0 < (c - a - b).re} := isOpen_lt continuous_const hre
    have hU₂ : IsOpen {c : ℂ | (c - a - b).re < 1} := isOpen_lt hre continuous_const
    exact hU₁.inter hU₂
  have key : ∀ c ∈ connDomain a b, 0 < (c - a - b).re → (c - a - b).re < 1 →
      hygfCut a b c z = connRight a b z c := by
    intro c hc h0 h1
    obtain ⟨A₁, A₂, h⟩ := connection_exists a b hc.1 hc.2
    have h2 := h (1 - z) hz'
    rw [sub_sub_cancel, connection_first hc.1 hc.2 h0 h, connection_second hc.1 hc.2 h h1,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv] at h2
    exact h2
  obtain ⟨c₀, h1, h2⟩ := ((countable_connDomain_compl a b).dense_compl ℂ).inter_open_nonempty _ hU
    ⟨a + b + 1 / 2, by
      change 0 < (a + b + 1 / 2 - a - b).re ∧ (a + b + 1 / 2 - a - b).re < 1
      rw [show a + b + 1 / 2 - a - b = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      norm_num⟩
  rw [← connDomain_eq] at h2
  have h3 := (hF.analyticOnNhd hO).eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_connRight a b hz).analyticOnNhd hO) (isPreconnected_connDomain a b) h2 (by
      filter_upwards [hO.mem_nhds h2, hU.mem_nhds h1] with c hc h4 using key c hc h4.1 h4.2)
  have h4 : hygfCut a b c z = connRight a b z c := h3 ⟨hc, hδ⟩
  rw [h4, connRight, ← mul_inv, ← mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-! ## The connection between 0 and infinity -/

private theorem mul_cpow_of_im {x y : ℂ} (hx : x ∈ Complex.slitPlane) (hy : y ∈ Complex.slitPlane)
    (h : 0 ≤ x.im ∧ 0 ≤ y.im ∧ 0 ≤ (x * y).im ∨ x.im < 0 ∧ y.im < 0 ∧ (x * y).im < 0) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s := by
  have hx0 := Complex.slitPlane_ne_zero hx
  have hy0 := Complex.slitPlane_ne_zero hy
  have hxy := mul_ne_zero hx0 hy0
  have hlog : Complex.log (x * y) = Complex.log x + Complex.log y := by
    have h1 : Complex.exp (Complex.log (x * y)) = Complex.exp (Complex.log x + Complex.log y) := by
      rw [Complex.exp_add, Complex.exp_log hxy, Complex.exp_log hx0, Complex.exp_log hy0]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 := congrArg Complex.im hn
    rw [Complex.add_im, Complex.add_im, Complex.log_im, Complex.log_im, Complex.log_im,
      show (n : ℂ) * (2 * Real.pi * Complex.I) = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    have hpi := Real.pi_pos
    have b1 := Complex.neg_pi_lt_arg x
    have b2 := Complex.neg_pi_lt_arg y
    have b3 := Complex.neg_pi_lt_arg (x * y)
    have b4 := (Complex.arg_le_pi x).lt_of_ne (Complex.slitPlane_arg_ne_pi hx)
    have b5 := (Complex.arg_le_pi y).lt_of_ne (Complex.slitPlane_arg_ne_pi hy)
    have b6 := Complex.arg_le_pi (x * y)
    have hlt : -(2 * Real.pi) < n * (2 * Real.pi) ∧ (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      rcases h with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
      · rw [← Complex.arg_nonneg_iff] at i1 i2 i3
        constructor <;> linarith
      · rw [← Complex.arg_neg_iff] at i1 i2 i3
        constructor <;> linarith
    have h3 : (-1 : ℝ) < n := by nlinarith [hlt.1]
    have h4 : (n : ℝ) < 1 := by nlinarith [hlt.2]
    have h5 : -1 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    have h7 : n = 0 := by lia
    rw [hn, h7, Int.cast_zero, zero_mul, add_zero]
  rw [Complex.cpow_def_of_ne_zero hxy, Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hy0, hlog, add_mul, Complex.exp_add]

section infinity

variable {z : ℂ} (hz : ∀ x : ℝ, 0 ≤ x → z ≠ x)

include hz

private theorem inv_one_sub_mem_cutPlane : (1 - z)⁻¹ ∈ cutPlane := by
  intro x hx h
  have hx0 : 0 < x := by linarith
  refine hz (1 - x⁻¹) (by linarith [inv_le_one_of_one_le₀ hx]) ?_
  push_cast
  rw [← h, inv_inv]
  ring

private theorem neg_mem_slitPlane : -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero, Complex.le_def]
  intro h
  exact hz z.re (by simpa using h.1) (Complex.ext (by simp) (by simpa using h.2))

/-- Pfaff's transformation for the variable `1 / (1 - z)`. -/
private theorem pfaff_inv (a β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ ≠ -k) :
    (1 - z) ^ (-a) * hygfCut a β γ (1 - z)⁻¹ = (-z) ^ (-a) * hygfCut a (γ - β) γ (1 / z) := by
  have hz0 : z ≠ 0 := by simpa using hz 0 le_rfl
  have hs : 1 - z ∈ Complex.slitPlane := mem_cutPlane_iff.1 fun x hx => hz x (by linarith)
  have hs0 := Complex.slitPlane_ne_zero hs
  have hu := inv_one_sub_mem_cutPlane hz
  have hu' := mem_cutPlane_iff.1 hu
  have e1 : (1 - z) * (1 - (1 - z)⁻¹) = -z := by
    rw [mul_sub, mul_inv_cancel₀ hs0]
    ring
  have e2 : (1 - z)⁻¹ / ((1 - z)⁻¹ - 1) = 1 / z := by
    have h1 : (1 - z)⁻¹ - 1 = z * (1 - z)⁻¹ := by
      linear_combination mul_inv_cancel₀ hs0
    rw [h1, div_eq_div_iff (mul_ne_zero hz0 (inv_ne_zero hs0)) hz0]
    ring
  have i1 : (1 - z).im = -z.im := by simp
  have i2 : (1 - (1 - z)⁻¹).im = -z.im / Complex.normSq (1 - z) := by
    rw [Complex.sub_im, Complex.one_im, Complex.inv_im, i1]
    ring
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 hs0
  have hpow := mul_cpow_of_im hs hu' (by
    rw [e1, i1, i2, Complex.neg_im]
    rcases le_or_gt 0 (-z.im) with h | h
    · exact Or.inl ⟨h, div_nonneg h hn.le, h⟩
    · exact Or.inr ⟨h, div_neg_of_neg_of_pos h hn, h⟩) (-a)
  rw [e1] at hpow
  rw [pfaff_cutPlane a β hγ hu, e2, hpow, mul_assoc]

/-- **Connection between 0 and infinity.** Let `c ∉ {0, -1, -2, …}` and `a - b ∉ ℤ`. For
`z ∈ ℂ ∖ [0, ∞)`,
`F(a, b; c; z) = (Γ(c)Γ(b - a) / (Γ(b)Γ(c - a))) (-z)^{-a} F(a, a - c + 1; a - b + 1; 1/z)`
`+ (Γ(c)Γ(a - b) / (Γ(a)Γ(c - b))) (-z)^{-b} F(b, b - c + 1; b - a + 1; 1/z)`. A quotient with a
pole of `Γ` in the denominator is 0. -/
@[book "thm:hygf-connection-infinity"]
theorem hygf_connection_infinity (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hab : ∀ k : ℤ, a - b ≠ k) :
    hygfCut a b c z =
      Complex.Gamma c * Complex.Gamma (b - a) / (Complex.Gamma b * Complex.Gamma (c - a)) *
        ((-z) ^ (-a) * hygfCut a (a - c + 1) (a - b + 1) (1 / z)) +
      Complex.Gamma c * Complex.Gamma (a - b) / (Complex.Gamma a * Complex.Gamma (c - b)) *
        ((-z) ^ (-b) * hygfCut b (b - c + 1) (b - a + 1) (1 / z)) := by
  have hzc : z ∈ cutPlane := fun x hx => hz x (by linarith)
  have hs : 1 - z ∈ Complex.slitPlane := mem_cutPlane_iff.1 hzc
  have hs0 := Complex.slitPlane_ne_zero hs
  have hu := inv_one_sub_mem_cutPlane hz
  have h1w := one_sub_div_sub_one hzc
  have hw : z / (z - 1) ∈ doubleCutPlane := by
    refine ⟨?_, div_sub_one_mem_cutPlane hzc⟩
    have h1 := mem_cutPlane_iff.1 hu
    rwa [← h1w, sub_sub_cancel] at h1
  have hδ : ∀ k : ℤ, c - a - (c - b) ≠ k := fun k hk => hab (-k) (by
    push_cast
    linear_combination -hk)
  have hg1 : ∀ k : ℕ, a - b + 1 ≠ -k := fun k hk => hab (-k - 1) (by
    push_cast
    linear_combination hk)
  have hg2 : ∀ k : ℕ, b - a + 1 ≠ -k := fun k hk => hab (k + 1) (by
    push_cast
    linear_combination -hk)
  have h := hygf_connection_one a (c - b) hc hδ hw
  rw [h1w, show c - a - (c - b) = b - a by ring, show a + (c - b) - c + 1 = a - b + 1 by ring,
    show c - (c - b) = b by ring, show a + (c - b) - c = a - b by ring,
    hygfCut_symm (c - a) b hg2 hu, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hs)] at h
  have p1 := pfaff_inv hz a (c - b) hg1
  have p2 := pfaff_inv hz b (c - a) hg2
  rw [show a - b + 1 - (c - b) = a - c + 1 by ring] at p1
  rw [show b - a + 1 - (c - a) = b - c + 1 by ring] at p2
  have p3 : (1 - z) ^ (-a) * ((1 - z) ^ (b - a))⁻¹ = (1 - z) ^ (-b) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hs0]
    congr 1
    ring
  rw [pfaff_cutPlane a b hc hzc, h, ← p1, ← p2, ← p3, mul_comm (Complex.Gamma b)]
  ring

end infinity

end Math3.N23
