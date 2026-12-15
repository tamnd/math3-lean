/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Math3.N1.Ch05Continuity
import Math3.N1.Ch06Intervals

/-!
# N1 Chapter 7: The derivative

This module states and proves the results of Chapter 7 of the volume N1.

* `derQuotient f a h` is the difference quotient `(f(a + h) - f(a)) / h`.
  `DerHasDerivative f a L` says that its limit as `h → 0` is `L`, with the limit `ContLimit` of
  Chapter 5. It agrees with Mathlib's `HasDerivAt f L a`. The number `derDerivative f a` is
  Mathlib's `deriv f a`, and `DerDifferentiableAt f a` is Mathlib's `DifferentiableAt ℝ f a`.
* The tangent line, differentiability on an open interval and on a closed interval, with the
  one-sided derivatives `DerRightDerivative` and `DerLeftDerivative`.
* The linear approximation, the continuity of differentiable functions, the sum, product and
  quotient rules, the power rule, the chain rule, the derivative of an inverse function and the
  power rule for rational exponents.
* `derHigher n f` is the derivative of order `n`, equal to Mathlib's `iteratedDeriv n f`. On an
  open interval, the class `C^k` of the book is Mathlib's `ContDiffOn ℝ k`, and the smooth
  functions are those with `ContDiffOn ℝ ∞`.

A function of the book is defined on an open interval around the point. In Lean it is a function
`f : ℝ → ℝ`; the derivative at a point depends only on the values of `f` near the point.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Topology Set
open scoped ContDiff

/-! ### The derivative at a point -/

/-- The difference quotient of `f` at `a` with the step `h`: the slope `(f(a + h) - f(a)) / h` of
the line through `(a, f(a))` and `(a + h, f(a + h))`. -/
noncomputable def derQuotient (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (f (a + h) - f a) / h

/-- Derivative: let `f` be defined on an open interval that contains `a`. The derivative of `f`
at `a` is the limit `f'(a) = lim_{h → 0} (f(a + h) - f(a)) / h`, when this limit exists.

In Lean: `DerHasDerivative f a L` says that the limit exists and equals `L`, so that
`f'(a) = L`. The limit is `ContLimit` of Chapter 5 on the domain `ℝ`, which leaves out `h = 0`. -/
@[book "def:derivative"]
def DerHasDerivative (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ContLimit univ (derQuotient f a) 0 L

/-- The derivative of the book is Mathlib's `HasDerivAt`. -/
theorem derHasDerivative_iff (f : ℝ → ℝ) (a L : ℝ) :
    DerHasDerivative f a L ↔ HasDerivAt f L a := by
  have hq : (fun t : ℝ => t⁻¹ • (f (a + t) - f a)) = derQuotient f a := by
    funext t
    rw [smul_eq_mul, derQuotient, div_eq_inv_mul]
  rw [DerHasDerivative, contLimit_iff, hasDerivAt_iff_tendsto_slope_zero, hq,
    ← compl_eq_univ_sdiff]

open Classical in
/-- Derivative, the number: the derivative `f'(a)` of `f` at `a` is the limit of the difference
quotient, when this limit exists.

In Lean: when the limit does not exist, the value is `0`, as for Mathlib's `deriv`. -/
@[book "def:derivative"]
noncomputable def derDerivative (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  if h : ∃ L, DerHasDerivative f a L then h.choose else 0

/-- The number `f'(a)` is Mathlib's `deriv f a`. -/
theorem derDerivative_eq_deriv (f : ℝ → ℝ) (a : ℝ) : derDerivative f a = deriv f a := by
  unfold derDerivative
  split_ifs with h
  · exact ((derHasDerivative_iff f a _).1 h.choose_spec).deriv.symm
  · rw [deriv_zero_of_not_differentiableAt]
    intro hd
    exact h ⟨deriv f a, (derHasDerivative_iff f a _).2 hd.hasDerivAt⟩

theorem DerHasDerivative.derDerivative_eq {f : ℝ → ℝ} {a L : ℝ} (h : DerHasDerivative f a L) :
    derDerivative f a = L := by
  rw [derDerivative_eq_deriv]
  exact ((derHasDerivative_iff f a L).1 h).deriv

/-- Differentiable at a point: the function `f` is differentiable at `a` when the limit of the
difference quotient exists, that is, when `f` has a derivative at `a`. -/
@[book "def:differentiable-at"]
def DerDifferentiableAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ L, DerHasDerivative f a L

/-- Differentiability at a point of the book is Mathlib's `DifferentiableAt`. -/
theorem derDifferentiableAt_iff (f : ℝ → ℝ) (a : ℝ) :
    DerDifferentiableAt f a ↔ DifferentiableAt ℝ f a :=
  ⟨fun ⟨_, h⟩ => ((derHasDerivative_iff f a _).1 h).differentiableAt,
    fun h => ⟨_, (derHasDerivative_iff f a _).2 h.hasDerivAt⟩⟩

theorem DerDifferentiableAt.hasDerivative {f : ℝ → ℝ} {a : ℝ} (h : DerDifferentiableAt f a) :
    DerHasDerivative f a (derDerivative f a) := by
  obtain ⟨L, hL⟩ := h
  rw [hL.derDerivative_eq]
  exact hL

/-- Tangent line: let `f` be differentiable at `a`. The tangent line to the graph of `f` at
`(a, f(a))` is the line through this point with the slope `f'(a)`:
`y = f(a) + f'(a)(x - a)`.

In Lean: the line is the function `x ↦ f(a) + f'(a)(x - a)`. -/
@[book "def:tangent-line"]
noncomputable def derTangentLine (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  f a + derDerivative f a * (x - a)

/-- The tangent line, written with Mathlib's `deriv`. -/
theorem derTangentLine_eq (f : ℝ → ℝ) (a x : ℝ) :
    derTangentLine f a x = f a + deriv f a * (x - a) := by
  rw [derTangentLine, derDerivative_eq_deriv]

/-- Differentiable on an open interval: let `f` be defined on an open interval `I`. The function
`f` is differentiable on `I` when it is differentiable at each point of `I`. Then the function
`f' : I → ℝ` with the value `f'(x)` at `x` is the derivative of `f` on `I`.

In Lean: the derivative of `f` on `I` is the function `derDerivative f`, restricted to `I`. -/
@[book "def:differentiable-on"]
def DerDifferentiableOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, DerDifferentiableAt f x

/-- On an open set, differentiability of the book is Mathlib's `DifferentiableOn`. -/
theorem derDifferentiableOn_iff (f : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I) :
    DerDifferentiableOn f I ↔ DifferentiableOn ℝ f I :=
  ⟨fun h x hx => ((derDifferentiableAt_iff f x).1 (h x hx)).differentiableWithinAt,
    fun h x hx => (derDifferentiableAt_iff f x).2 (h.differentiableAt (hI.mem_nhds hx))⟩

/-- The right derivative at `a`: `f'₊(a) = lim_{h → 0⁺} (f(a + h) - f(a)) / h`.

In Lean: `DerRightDerivative f a L` says that this limit exists and equals `L`. -/
@[book "def:differentiable-on"]
def DerRightDerivative (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ContRightLimit univ (derQuotient f a) 0 L

/-- The left derivative at `b`: `f'₋(b) = lim_{h → 0⁻} (f(b + h) - f(b)) / h`.

In Lean: `DerLeftDerivative f b L` says that this limit exists and equals `L`. -/
@[book "def:differentiable-on"]
def DerLeftDerivative (f : ℝ → ℝ) (b L : ℝ) : Prop :=
  ContLeftLimit univ (derQuotient f b) 0 L

/-- The right derivative is Mathlib's derivative within `[a, ∞)`. -/
theorem derRightDerivative_iff (f : ℝ → ℝ) (a L : ℝ) :
    DerRightDerivative f a L ↔ HasDerivWithinAt f L (Ici a) a := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a),
    Metric.tendsto_nhdsWithin_nhds]
  unfold DerRightDerivative ContRightLimit
  simp only [mem_univ, true_implies, zero_add, mem_Ioi, Real.dist_eq, slope_def_field,
    derQuotient]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ =>
    ⟨fun h x hax hxd => ?_, fun h t ht htd => ?_⟩
  · rw [abs_of_pos (sub_pos.2 hax)] at hxd
    have := h (x - a) (by linarith) (by linarith)
    rwa [add_sub_cancel] at this
  · have := h (x := a + t) (by linarith) (by rw [add_sub_cancel_left, abs_of_pos ht]; linarith)
    rwa [add_sub_cancel_left] at this

/-- The left derivative is Mathlib's derivative within `(-∞, b]`. -/
theorem derLeftDerivative_iff (f : ℝ → ℝ) (b L : ℝ) :
    DerLeftDerivative f b L ↔ HasDerivWithinAt f L (Iic b) b := by
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl b),
    Metric.tendsto_nhdsWithin_nhds]
  unfold DerLeftDerivative ContLeftLimit
  simp only [mem_univ, true_implies, zero_sub, mem_Iio, Real.dist_eq, slope_def_field,
    derQuotient]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ =>
    ⟨fun h x hxb hxd => ?_, fun h t ht htn => ?_⟩
  · rw [abs_of_neg (sub_neg.2 hxb)] at hxd
    have := h (x - b) (by linarith) (by linarith)
    rwa [add_sub_cancel] at this
  · have := h (x := b + t) (by linarith) (by rw [add_sub_cancel_left, abs_of_neg htn]; linarith)
    rwa [add_sub_cancel_left] at this

/-- Differentiable on a closed interval: the function `f` is differentiable on `[a, b]` when it
is differentiable on `(a, b)` and the right derivative at `a` and the left derivative at `b`
exist. -/
@[book "def:differentiable-on"]
def DerDifferentiableOnIcc (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  DerDifferentiableOn f (Ioo a b) ∧ (∃ L, DerRightDerivative f a L) ∧
    ∃ L, DerLeftDerivative f b L

/-- For `a < b`, differentiability on `[a, b]` of the book is Mathlib's `DifferentiableOn`. -/
theorem derDifferentiableOnIcc_iff (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    DerDifferentiableOnIcc f a b ↔ DifferentiableOn ℝ f (Icc a b) := by
  rw [DerDifferentiableOnIcc, derDifferentiableOn_iff f isOpen_Ioo]
  constructor
  · rintro ⟨hI, ⟨L, hL⟩, ⟨M, hM⟩⟩ x hx
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · rw [← hax]
      exact ((derRightDerivative_iff f a L).1 hL).differentiableWithinAt.mono
        Icc_subset_Ici_self
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · rw [hxb]
      exact ((derLeftDerivative_iff f b M).1 hM).differentiableWithinAt.mono
        Icc_subset_Iic_self
    exact (hI.differentiableAt (isOpen_Ioo.mem_nhds ⟨hax, hxb⟩)).differentiableWithinAt
  · intro h
    refine ⟨h.mono Ioo_subset_Icc_self, ⟨derivWithin f (Icc a b) a, ?_⟩,
      ⟨derivWithin f (Icc a b) b, ?_⟩⟩
    · rw [derRightDerivative_iff]
      exact (h a (left_mem_Icc.2 hab.le)).hasDerivWithinAt.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hab)
    · rw [derLeftDerivative_iff]
      exact (h b (right_mem_Icc.2 hab.le)).hasDerivWithinAt.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hab)

/-! ### The best linear approximation -/

/-- Linear approximation: let `f` be defined on an open interval that contains `a`, and let `L`
be a number. Then `f` is differentiable at `a` with `f'(a) = L` if and only if there is a function
`ε` such that `f(a + h) = f(a) + L h + h ε(h)`, `ε(0) = 0` and `lim_{h → 0} ε(h) = 0`.

In Lean: `ε` is a function on `ℝ`, and the equation holds for all `h`. -/
@[book "prop:linear-approximation"]
theorem der_linear_approximation (f : ℝ → ℝ) (a L : ℝ) :
    DerHasDerivative f a L ↔ ∃ ε : ℝ → ℝ, (∀ h, f (a + h) = f a + L * h + h * ε h) ∧
      ε 0 = 0 ∧ ContLimit univ ε 0 0 := by
  constructor
  · intro hL
    refine ⟨fun h => if h = 0 then 0 else derQuotient f a h - L, fun h => ?_, by simp,
      fun e he => ?_⟩
    · by_cases h0 : h = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, derQuotient]
        field_simp
        ring
    · obtain ⟨δ, hδ, hq⟩ := hL e he
      refine ⟨δ, hδ, fun x hx hx0 hxd => ?_⟩
      have hx' : x ≠ 0 := by
        rintro rfl
        simp at hx0
      simpa [hx'] using hq x hx hx0 hxd
  · rintro ⟨ε, heq, -, hε⟩ e he
    obtain ⟨δ, hδ, hq⟩ := hε e he
    refine ⟨δ, hδ, fun x hx hx0 hxd => ?_⟩
    have hx' : x ≠ 0 := by
      rintro rfl
      simp at hx0
    have hqx : derQuotient f a x - L = ε x := by
      rw [derQuotient, heq x]
      field_simp
      ring
    rw [hqx]
    simpa using hq x hx hx0 hxd

/-! ### Differentiable functions are continuous -/

/-- Differentiable functions are continuous: if `f` is differentiable at `a`, then `f` is
continuous at `a`.

In Lean: continuity is `ContIsContinuousAt` of Chapter 5 on the domain `ℝ`. -/
@[book "thm:differentiable-continuous"]
theorem der_differentiable_continuous {f : ℝ → ℝ} {a : ℝ} (h : DerDifferentiableAt f a) :
    ContIsContinuousAt univ f a := by
  rw [contIsContinuousAt_univ_iff]
  exact ((derDifferentiableAt_iff f a).1 h).continuousAt

/-! ### The rules of differentiation -/

/-- Sum, product and quotient rules: let `f` and `g` be differentiable at `a`, and let `c` be a
number. Then `f + g`, `cf` and `fg` are differentiable at `a`, with `(f + g)'(a) = f'(a) + g'(a)`,
`(cf)'(a) = c f'(a)` and `(fg)'(a) = f'(a) g(a) + f(a) g'(a)`. If moreover `g(a) ≠ 0`, then `f/g`
is defined near `a` and differentiable at `a`, with
`(f/g)'(a) = (f'(a) g(a) - f(a) g'(a)) / g(a)²`.

In Lean: `L = f'(a)` and `M = g'(a)`. "Defined near `a`" says that `g(x) ≠ 0` for
`|x - a| < δ`, for some `δ > 0`. -/
@[book "thm:derivative-rules"]
theorem der_rules {f g : ℝ → ℝ} {a L M : ℝ} (c : ℝ) (hf : DerHasDerivative f a L)
    (hg : DerHasDerivative g a M) :
    DerHasDerivative (f + g) a (L + M) ∧ DerHasDerivative (fun x => c * f x) a (c * L) ∧
      DerHasDerivative (f * g) a (L * g a + f a * M) ∧
      (g a ≠ 0 → (∃ δ > 0, ∀ x, |x - a| < δ → g x ≠ 0) ∧
        DerHasDerivative (f / g) a ((L * g a - f a * M) / g a ^ 2)) := by
  rw [derHasDerivative_iff] at hf hg
  simp only [derHasDerivative_iff]
  refine ⟨hf.add hg, hf.const_mul c, hf.mul hg, fun h0 => ⟨?_, hf.div hg h0⟩⟩
  have hev : ∀ᶠ x in 𝓝 a, g x ≠ 0 := hg.continuousAt.eventually_ne h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ, hδ, fun x hx => hball (by rwa [Real.dist_eq])⟩

/-- Power rule: for each integer `n ≥ 1` the function `xⁿ` is differentiable on `ℝ`, with
`(xⁿ)' = n xⁿ⁻¹`. -/
@[book "prop:power-rule"]
theorem der_power_rule :
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, DerHasDerivative (fun x => x ^ n) x (n * x ^ (n - 1)) := by
  intro n _ x
  rw [derHasDerivative_iff]
  exact hasDerivAt_pow n x

/-- Chain rule: let `g` be defined on an open interval that contains `a` and differentiable at
`a`. Let `f` be defined on an open interval `J` that contains `b = g(a)` and differentiable at
`b`. Then `f ∘ g` is defined on an open interval that contains `a`, it is differentiable at `a`,
and `(f ∘ g)'(a) = f'(g(a)) g'(a)`.

In Lean: `f` and `g` are functions on `ℝ`, so `f ∘ g` is defined on `ℝ`. `L = f'(g(a))` and
`M = g'(a)`. -/
@[book "thm:chain-rule"]
theorem der_chain_rule {f g : ℝ → ℝ} {a L M : ℝ} (hg : DerHasDerivative g a M)
    (hf : DerHasDerivative f (g a) L) : DerHasDerivative (f ∘ g) a (L * M) := by
  rw [derHasDerivative_iff] at hf hg ⊢
  exact hf.comp a hg

/-! ### The derivative of an inverse function -/

/-- Derivative of an inverse function: let `f` be continuous and strictly monotone on an open
interval `I`, and let `g : f(I) → I` be its inverse. Let `f` be differentiable at `a ∈ I` with
`f'(a) ≠ 0`. Then `g` is differentiable at `b = f(a)`, and `g'(b) = 1 / f'(a) = 1 / f'(g(b))`.

In Lean: an open interval is an open set with `Set.OrdConnected`. The inverse is a function `g`
on `ℝ` with `g(f(x)) = x` for `x ∈ I`. `L = f'(a)`, and `g(b) = a` holds by the hypothesis on
`g`. -/
@[book "thm:inverse-derivative"]
theorem der_inverse_derivative {f g : ℝ → ℝ} {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hmono : IvlStrictlyMonotone f I) (hg : ∀ x ∈ I, g (f x) = x)
    {a L : ℝ} (ha : a ∈ I) (hL : DerHasDerivative f a L) (hL0 : L ≠ 0) :
    DerHasDerivative g (f a) (1 / L) := by
  have hJ : (f '' I).OrdConnected := ivl_image_interval hI hf
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hIo a ha
  have h1 : a - r / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show a - r / 2 - a = -(r / 2) by ring, abs_neg,
      abs_of_pos (half_pos hr)]
    linarith)
  have h2 : a + r / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show a + r / 2 - a = r / 2 by ring,
      abs_of_pos (half_pos hr)]
    linarith)
  have m1 := mem_image_of_mem f h1
  have m2 := mem_image_of_mem f h2
  -- The image `f(I)` is a neighbourhood of `b = f(a)`.
  have hnhds : f '' I ∈ 𝓝 (f a) := by
    rcases hmono with hinc | hdec
    · exact mem_of_superset
        (Ioo_mem_nhds (hinc _ h1 _ ha (by linarith)) (hinc _ ha _ h2 (by linarith)))
        (Ioo_subset_Icc_self.trans (hJ.out m1 m2))
    · exact mem_of_superset
        (Ioo_mem_nhds (hdec _ ha _ h2 (by linarith)) (hdec _ h1 _ ha (by linarith)))
        (Ioo_subset_Icc_self.trans (hJ.out m2 m1))
  -- The inverse is continuous on `f(I)`, by Chapter 6.
  have hcont : ContinuousOn g (f '' I) := by
    have key : ∀ g₀ : ℝ → ℝ, (∀ x ∈ I, g₀ (f x) = x) → ContinuousOn g₀ (f '' I) →
        ContinuousOn g (f '' I) := by
      intro g₀ hg₀ hc
      refine hc.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hg x hx, hg₀ x hx]
    rcases hmono with hinc | hdec
    · obtain ⟨-, g₀, -, hg₀, -, hc, -⟩ := ivl_continuous_inverse hI hf hinc
      exact key g₀ hg₀ hc
    · obtain ⟨-, g₀, -, hg₀, -, hc, -⟩ := ivl_continuous_inverse_of_decreasing hI hf hdec
      exact key g₀ hg₀ hc
  have hfg : ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
    filter_upwards [hnhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [hg x hx]
  rw [derHasDerivative_iff] at hL ⊢
  rw [← hg a ha] at hL
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (hcont.continuousAt hnhds) hL hL0 hfg

/-- For `x > 0`, an integer `p` and an integer `q ≥ 1`, the power `x^(p/q)` of Mathlib's
`Real.rpow` is the power `(x^(1/q))^p` of the book, the `p`-th power of the `q`-th root. -/
theorem der_rpow_rat_eq {x : ℝ} (hx : 0 < x) (p : ℤ) (q : ℕ) :
    x ^ (((p / q : ℚ)) : ℝ) = (x ^ ((1 : ℝ) / q)) ^ p := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hx.le]
  push_cast
  field_simp

/-- Rational powers: for each rational number `r`, the function `x^r` is differentiable on
`(0, ∞)`, with `(x^r)' = r x^(r - 1)`.

In Lean: `x^r` is Mathlib's `Real.rpow`, which agrees with the book by `der_rpow_rat_eq`. -/
@[book "cor:der-rational-power"]
theorem der_rational_power (r : ℚ) {x : ℝ} (hx : 0 < x) :
    DerHasDerivative (fun x => x ^ (r : ℝ)) x (r * x ^ ((r : ℝ) - 1)) :=
  (derHasDerivative_iff _ _ _).2 (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))

/-! ### Higher derivatives -/

/-- Higher derivatives: the derivative of order `n` is `f⁽ⁿ⁾ = (f⁽ⁿ⁻¹⁾)'`, with `f⁽⁰⁾ = f`. So
`f⁽¹⁾ = f'` and `f⁽²⁾ = f''`, the second derivative.

In Lean: at a point where `f⁽ⁿ⁻¹⁾` has no derivative, the value is `0`, as for `derDerivative`. -/
@[book "def:higher-derivative"]
noncomputable def derHigher : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n + 1, f => derDerivative (derHigher n f)

/-- The derivative of order `n` of the book is Mathlib's `iteratedDeriv n f`. -/
theorem derHigher_eq_iteratedDeriv (n : ℕ) (f : ℝ → ℝ) : derHigher n f = iteratedDeriv n f := by
  induction n with
  | zero => rw [derHigher, iteratedDeriv_zero]
  | succ n ih =>
    rw [derHigher, iteratedDeriv_succ, ← ih]
    funext x
    exact derDerivative_eq_deriv _ x

/-- `n` times differentiable: let `f` be defined on an open interval `I`. The function `f` is `n`
times differentiable on `I` when `f⁽ⁿ⁾` exists at each point of `I`.

In Lean: each derivative `f⁽ᵏ⁾` with `k < n` is differentiable at each point of `I`. -/
@[book "def:higher-derivative"]
def DerTimesDifferentiableOn (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k < n, DerDifferentiableOn (derHigher k f) I

/-- On an open set, `f` is `n` times differentiable when Mathlib's `iteratedDeriv k f` is
differentiable for each `k < n`. -/
theorem derTimesDifferentiableOn_iff (n : ℕ) (f : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I) :
    DerTimesDifferentiableOn n f I ↔ ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) I := by
  simp only [DerTimesDifferentiableOn, derDifferentiableOn_iff _ hI, derHigher_eq_iteratedDeriv]

/-- The classes `C^k`: let `I` be an open interval and `k ≥ 0` an integer. A function `f` on `I`
is of class `C^k` on `I` when `f` is `k` times differentiable on `I` and `f⁽ᵏ⁾` is continuous on
`I`. The class `C⁰` consists of the continuous functions. A function of class `C¹` is
continuously differentiable. -/
@[book "def:class-ck"]
def DerClassC (k : ℕ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  DerTimesDifferentiableOn k f I ∧ ContinuousOn (derHigher k f) I

/-- A function that is of class `C^k` for each `k` is of class `C^∞`, or smooth. -/
@[book "def:class-ck"]
def DerSmooth (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k : ℕ, DerClassC k f I

/-- The class `C⁰` consists of the continuous functions. -/
theorem derClassC_zero (f : ℝ → ℝ) (I : Set ℝ) : DerClassC 0 f I ↔ ContinuousOn f I := by
  simp [DerClassC, DerTimesDifferentiableOn, derHigher]

/-- On an open set, the class `C^k` of the book is Mathlib's `ContDiffOn ℝ k`. -/
theorem derClassC_iff (k : ℕ) (f : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I) :
    DerClassC k f I ↔ ContDiffOn ℝ k f I := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI.uniqueDiffOn, DerClassC,
    derTimesDifferentiableOn_iff k f hI, derHigher_eq_iteratedDeriv]
  have e : ∀ m : ℕ, EqOn (iteratedDerivWithin m f I) (iteratedDeriv m f) I :=
    fun m => iteratedDerivWithin_of_isOpen hI
  constructor
  · rintro ⟨hd, hc⟩
    refine ⟨fun m hm => ?_, fun m hm => (hd m hm).congr (e m)⟩
    rcases eq_or_lt_of_le hm with rfl | hm
    · exact hc.congr (e m)
    · exact (hd m hm).continuousOn.congr (e m)
  · rintro ⟨hc, hd⟩
    exact ⟨fun m hm => (hd m hm).congr (e m).symm, (hc k le_rfl).congr (e k).symm⟩

/-- On an open set, the smooth functions of the book are those with Mathlib's
`ContDiffOn ℝ ∞`. -/
theorem derSmooth_iff (f : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I) :
    DerSmooth f I ↔ ContDiffOn ℝ ∞ f I := by
  rw [contDiffOn_infty]
  exact forall_congr' fun k => derClassC_iff k f hI

end Math3.N1
