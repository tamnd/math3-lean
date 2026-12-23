/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.MetricSpace.IsometricSMul
import Math3.Core

/-!
# N3 Chapter 12: Bounded Variation and the Stieltjes Integral

The statements of Chapter 12 of N3 Real Analysis. Mathlib writes `eVariationOn f s` for the total
variation of `f` on a set `s`, with values in `[0, ∞]`, and `BoundedVariationOn f s` for a function
of bounded variation on `s`. A function on `[a, b]` is here a function on `ℝ`: the statements only
use its values on `[a, b]`.

These statements are not stated here: the second part of `prop:bv-lipschitz` on the variation as an
integral, `prop:bv-mesh-limit`, `prop:bv-variation-continuous`, the jump function and its
properties (`lem:bv-jump-sum`, `def:bv-jump-function`, `thm:bv-jumps`), the Cantor function
`prop:bv-cantor-function`, the properties of the Riemann-Stieltjes integral
(`prop:bv-step-integrator`, `prop:bv-smooth-integrator`, `lem:bv-darboux`,
`prop:bv-darboux-criterion`, `thm:bv-rs-exists`, `prop:bv-rs-bound`, `prop:bv-rs-additive`,
`thm:bv-parts`, `prop:bv-change-variables`), `prop:bv-second-mean-value`, and the theorem of Riesz
(`prop:bv-riesz-positive`, `thm:bv-riesz`).
-/

namespace Math3.N3

open Set
open scoped ENNReal

/-! ### The total variation -/

/-- The total variation of `f : [a, b] → ℝ` is `V_a^b(f) = sup_P V(f, P)`, the supremum over all
partitions `P` of `[a, b]`. It is a number in `[0, ∞]`.

In Lean: this is `eVariationOn f (Icc a b)`. Mathlib takes the supremum of the sums
`∑ i < n, edist (f (u (i + 1))) (f (u i))` over the increasing sequences `u` in `[a, b]`. -/
@[book "def:bv-variation"]
noncomputable def variationBook (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn f (Icc a b)

/-- The sum `V(f, P)` of a partition `P` of `[a, b]` is at most the total variation. -/
theorem sum_le_variationBook (f : ℝ → ℝ) {a b : ℝ} {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u)
    (us : ∀ i, u i ∈ Icc a b) :
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤ variationBook f a b :=
  eVariationOn.sum_le hu us

/-- A function `f : [a, b] → ℝ` has bounded variation when `V_a^b(f) < ∞`. -/
@[book "def:bv-bounded-variation"]
def HasBoundedVariationBook (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  variationBook f a b < ∞

/-- Bounded variation in the sense of the book is `BoundedVariationOn` of Mathlib. -/
theorem hasBoundedVariationBook_iff (f : ℝ → ℝ) (a b : ℝ) :
    HasBoundedVariationBook f a b ↔ BoundedVariationOn f (Icc a b) :=
  lt_top_iff_ne_top

/-- If `|f(x) - f(y)| ≤ L |x - y|` for all `x, y ∈ [a, b]`, then `V_a^b(f) ≤ L (b - a)`.

Partial: Part 2, the integral formula for the variation of a function with a continuous derivative,
is left out. -/
theorem variation_le_of_lipschitz {f : ℝ → ℝ} {a b : ℝ} {L : NNReal}
    (hf : LipschitzOnWith L f (Icc a b)) : variationBook f a b ≤ L * ENNReal.ofReal (b - a) := by
  have h := hf.comp_eVariationOn_le (g := id) (s := Icc a b) (mapsTo_id _)
  rwa [Function.comp_id, eVariationOn_id_Icc] at h

/-- Let `a ≤ c ≤ b`. Then `V_a^b(f) = V_a^c(f) + V_c^b(f)`. So `f` has bounded variation on
`[a, b]` exactly when it has bounded variation on `[a, c]` and on `[c, b]`. -/
@[book "prop:bv-additive"]
theorem variation_additive (f : ℝ → ℝ) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    variationBook f a b = variationBook f a c + variationBook f c b ∧
      (HasBoundedVariationBook f a b ↔
        HasBoundedVariationBook f a c ∧ HasBoundedVariationBook f c b) := by
  have h : variationBook f a b = variationBook f a c + variationBook f c b := by
    have := eVariationOn.Icc_add_Icc f (s := univ) hac hcb (mem_univ c)
    simp only [univ_inter] at this
    exact this.symm
  refine ⟨h, ?_⟩
  rw [HasBoundedVariationBook, h, ENNReal.add_lt_top]
  rfl

/-- Let `f ∈ BV[a, b]`. Its variation function is `v(x) = V_a^x(f)`, with `v(a) = 0`. -/
@[book "def:bv-variation-function"]
noncomputable def variationFunBook (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  (variationBook f a x).toReal

/-- The variation function vanishes at `a`. -/
theorem variationFunBook_self (f : ℝ → ℝ) (a : ℝ) : variationFunBook f a a = 0 := by
  simp [variationFunBook, variationBook, Icc_self]

/-! ### The theorem of Jordan -/

/-- The variation of a difference is at most the sum of the variations. -/
theorem eVariationOn_sub_le (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (g - h) s ≤ eVariationOn g s + eVariationOn h s := by
  refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist ((g - h) (u (i + 1))) ((g - h) (u i))
      ≤ ∑ i ∈ Finset.range n,
          (edist (g (u (i + 1))) (g (u i)) + edist (h (u (i + 1))) (h (u i))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.sub_apply]
        calc edist (g (u (i + 1)) - h (u (i + 1))) (g (u i) - h (u i))
            ≤ edist (g (u (i + 1)) - h (u (i + 1))) (g (u i) - h (u (i + 1))) +
                edist (g (u i) - h (u (i + 1))) (g (u i) - h (u i)) := edist_triangle _ _ _
          _ = _ := by rw [edist_sub_right, edist_sub_left]
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le hu us) (eVariationOn.sum_le hu us)

/-- A function `f : [a, b] → ℝ` has bounded variation exactly when it is the difference of two
increasing functions.

In Lean: "increasing" is `MonotoneOn`.

Partial: The formulas for `p` and `n` by the variation function `v`, with their properties, are left
out. -/
@[book "thm:bv-jordan"]
theorem jordan {f : ℝ → ℝ} {a b : ℝ} :
    BoundedVariationOn f (Icc a b) ↔
      ∃ p n : ℝ → ℝ, MonotoneOn p (Icc a b) ∧ MonotoneOn n (Icc a b) ∧
        EqOn f (p - n) (Icc a b) := by
  constructor
  · intro h
    obtain ⟨p, n, hp, hn, hf⟩ := h.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    exact ⟨p, n, hp, hn, fun x _ => by rw [hf]⟩
  · rintro ⟨p, n, hp, hn, hf⟩
    rcases le_or_gt a b with hab | hab
    · have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
      have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
      have bp := hp.locallyBoundedVariationOn a b ha hb
      have bn := hn.locallyBoundedVariationOn a b ha hb
      rw [inter_self] at bp bn
      rw [BoundedVariationOn, eVariationOn.eq_of_eqOn hf]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨bp, bn⟩) (eVariationOn_sub_le p n _)
    · rw [Icc_eq_empty hab.not_ge]
      exact BoundedVariationOn.of_subsingleton subsingleton_empty

/-! ### The Riemann-Stieltjes integral -/

/-- Let `f, α : [a, b] → ℝ`, and let `P = {x_0, ..., x_m}` be a partition of `[a, b]` with tags
`t_i ∈ [x_{i-1}, x_i]`. The Riemann-Stieltjes sum is
`S(f, α, P, t) = ∑ f(t_i) (α(x_i) - α(x_{i-1}))`.

In Lean: the indices of the tags start at `0`, so the tag `t i` lies in `[x i, x (i + 1)]`. -/
@[book "def:bv-rs-sum"]
noncomputable def rsSumBook (f α : ℝ → ℝ) (m : ℕ) (x t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, f (t i) * (α (x (i + 1)) - α (x i))

/-- The points `a = x 0 < x 1 < ... < x m = b` with the tags `t i ∈ [x i, x (i + 1)]` form a tagged
partition of `[a, b]`. -/
def IsTaggedPartitionBook (a b : ℝ) (m : ℕ) (x t : ℕ → ℝ) : Prop :=
  x 0 = a ∧ x m = b ∧ ∀ i < m, x i < x (i + 1) ∧ t i ∈ Icc (x i) (x (i + 1))

/-- The function `f` is Riemann-Stieltjes integrable with respect to `α` on `[a, b]`, with the
integral `I`, when for each `ε > 0` there is `δ > 0` such that `|S(f, α, P, t) - I| < ε` for each
tagged partition `P` with mesh less than `δ`. -/
@[book "def:bv-rs-integral"]
def HasRSIntegralBook (f α : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (m : ℕ) (x t : ℕ → ℝ), IsTaggedPartitionBook a b m x t →
    (∀ i < m, x (i + 1) - x i < δ) → |rsSumBook f α m x t - I| < ε

/-- Let `a_1, a_2, ...` be real numbers, let `A(x) = ∑_{n ≤ x} a_n`, and let `f` have a continuous
derivative on `[1, N]`. Then `∑_{n = 1}^N a_n f(n) = A(N) f(N) - ∫_1^N A(x) f'(x) dx`.

In Lean: the sums start at `n = 0` with `a 0 = 0`, `A(x)` is the sum over `n ≤ ⌊x⌋`, the map `f`
is differentiable at each point of `[1, N]` with an integrable derivative, and the integral is
over `(1, N]`. -/
@[book "prop:bv-abel-summation"]
theorem abel_summation {a : ℕ → ℝ} (ha : a 0 = 0) {f : ℝ → ℝ} (N : ℕ)
    (hf : ∀ t ∈ Icc (1 : ℝ) N, DifferentiableAt ℝ f t)
    (hf' : MeasureTheory.IntegrableOn (deriv f) (Icc (1 : ℝ) N)) :
    ∑ n ∈ Finset.Icc 0 N, f n * a n =
      f N * (∑ n ∈ Finset.Icc 0 N, a n) -
        ∫ x in Ioc (1 : ℝ) N, deriv f x * ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, a n :=
  sum_mul_eq_sub_integral_mul₀' a ha N hf hf'

end Math3.N3
