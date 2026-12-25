/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Monotone
import Math3.N1.Ch01RealNumbers

/-!
# N1 Chapter 5: Limits of functions and continuity

This module states and proves the results of Chapter 5 of the volume N1.

* A function of the book is a function `f : ℝ → ℝ` together with a domain `D : Set ℝ`; only
  the values of `f` on `D` count. `ContLimit D f a L` is the limit with `ε` and `δ`. It
  agrees with Mathlib's `Filter.Tendsto f (𝓝[D \ {a}] a) (𝓝 L)`. The condition on the point `a`
  is the predicate `ContLimitPoint D a`.
* One-sided limits and limits at infinity, with their Mathlib forms. A limit is two equal
  one-sided limits.
* The sequential criterion, where a sequence is a function `ℕ → ℝ` and its limit is Mathlib's
  `Filter.Tendsto x atTop (𝓝 a)`. The algebra of limits and the squeeze theorem.
* `ContIsContinuousAt D f a` is continuity at a point with `ε` and `δ`. It agrees with Mathlib's
  `ContinuousWithinAt f D a`. Sums, products, quotients and compositions of continuous functions
  are continuous, and so are polynomials and rational functions.
* Jumps and removable discontinuities. A monotone function on an open interval has one-sided
  limits at each point and at most countably many discontinuities.
* The Dirichlet function is nowhere continuous, and Thomae's function is continuous exactly at
  the irrational numbers.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Filter Topology Set

/-! ### The limit of a function -/

/-- The condition on the point `a` in the limit of a function: each interval `(a - r, a + r)`
with `r > 0` contains a point of `D` other than `a`. -/
def ContLimitPoint (D : Set ℝ) (a : ℝ) : Prop :=
  ∀ r > 0, ∃ x ∈ D, x ≠ a ∧ |x - a| < r

theorem contLimitPoint_iff (D : Set ℝ) (a : ℝ) :
    ContLimitPoint D a ↔ (𝓝[D \ {a}] a).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  refine forall₂_congr fun r _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxa, hr⟩
    exact ⟨x, ⟨hx, hxa⟩, by rwa [Real.dist_eq, abs_sub_comm]⟩
  · rintro ⟨x, ⟨hx, hxa⟩, hr⟩
    exact ⟨x, hx, hxa, by rwa [Real.dist_eq, abs_sub_comm] at hr⟩

/-- Each real number satisfies the condition for the domain `ℝ`. -/
theorem contLimitPoint_univ (a : ℝ) : ContLimitPoint univ a := by
  intro r hr
  refine ⟨a + r / 2, mem_univ _, fun h => by linarith, ?_⟩
  rw [add_sub_cancel_left, abs_of_pos (by linarith)]
  linarith

/-- Limit of a function: let `D` be a set of real numbers, let `f : D → ℝ` be a function, and let
`a` be a real number such that each interval `(a - r, a + r)` with `r > 0` contains a point of `D`
other than `a`. A number `L` is the limit of the function `f` at `a`, written
`lim_{x → a} f(x) = L`, when for each `ε > 0` there is a `δ > 0` such that `|f(x) - L| < ε` for
all `x ∈ D` with `0 < |x - a| < δ`.

In Lean: `f` is a function on `ℝ`, and only its values on `D` count. The condition on `a` is the
separate predicate `ContLimitPoint D a`, a hypothesis of the theorems that need it. -/
@[book "def:function-limit"]
def ContLimit (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, 0 < |x - a| → |x - a| < δ → |f x - L| < ε

/-- The limit of the book is Mathlib's limit along the punctured neighbourhoods of `a` in `D`. -/
theorem contLimit_iff (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) :
    ContLimit D f a L ↔ Tendsto f (𝓝[D \ {a}] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ?_
  simp only [Set.mem_sdiff, mem_singleton_iff, Real.dist_eq, and_imp]
  exact ⟨fun h x hx hxa => h x hx (abs_pos.2 (sub_ne_zero.2 hxa)),
    fun h x hx hxa => h hx (sub_ne_zero.1 (abs_pos.1 hxa))⟩

/-- Limits are unique: if `lim_{x → a} f(x) = L` and `lim_{x → a} f(x) = M`, then `L = M`. -/
@[book "prop:cont-limit-unique"]
theorem cont_limit_unique {D : Set ℝ} {f : ℝ → ℝ} {a L M : ℝ} (ha : ContLimitPoint D a)
    (hL : ContLimit D f a L) (hM : ContLimit D f a M) : L = M := by
  have := (contLimitPoint_iff D a).1 ha
  exact tendsto_nhds_unique ((contLimit_iff D f a L).1 hL) ((contLimit_iff D f a M).1 hM)

/-- One-sided limits: the number `L` is the limit of `f` at `a` from the right, written
`lim_{x → a⁺} f(x) = L`, when for each `ε > 0` there is a `δ > 0` such that `|f(x) - L| < ε` for
all `x ∈ D` with `a < x < a + δ`.

In Lean: the definition has a meaning for each `a`. The book uses it when each interval `(a, a + r)`
contains a point of `D`. -/
@[book "def:one-sided-limit"]
def ContRightLimit (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, a < x → x < a + δ → |f x - L| < ε

/-- The limit from the left, `lim_{x → a⁻} f(x) = L`, is the same with `a - δ < x < a`. -/
@[book "def:one-sided-limit"]
def ContLeftLimit (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, a - δ < x → x < a → |f x - L| < ε

theorem contRightLimit_iff (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) :
    ContRightLimit D f a L ↔ Tendsto f (𝓝[D ∩ Ioi a] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ?_
  simp only [mem_inter_iff, mem_Ioi, Real.dist_eq, and_imp]
  refine ⟨fun h x hx hax hd => h x hx hax ?_, fun h x hx hax hxd => h hx hax ?_⟩
  · rw [abs_of_pos (sub_pos.2 hax)] at hd
    linarith
  · rw [abs_of_pos (sub_pos.2 hax)]
    linarith

theorem contLeftLimit_iff (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) :
    ContLeftLimit D f a L ↔ Tendsto f (𝓝[D ∩ Iio a] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ?_
  simp only [mem_inter_iff, mem_Iio, Real.dist_eq, and_imp]
  refine ⟨fun h x hx hxa hd => h x hx ?_ hxa, fun h x hx hxd hxa => h hx hxa ?_⟩
  · rw [abs_of_neg (sub_neg.2 hxa)] at hd
    linarith
  · rw [abs_of_neg (sub_neg.2 hxa)]
    linarith

/-- A limit is two equal one-sided limits: let `a` have points of `D` on both sides in each
interval `(a - r, a + r)`. Then `lim_{x → a} f(x) = L` if and only if both one-sided limits at
`a` exist and equal `L`.

In Lean: the equivalence holds for each `a`, with no condition on `D` near `a`. -/
@[book "prop:cont-two-sides"]
theorem cont_two_sides (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) :
    ContLimit D f a L ↔ ContLeftLimit D f a L ∧ ContRightLimit D f a L := by
  constructor
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨δ, hδ, hf⟩ := h ε hε
      refine ⟨δ, hδ, fun x hx h1 h2 => hf x hx (abs_pos.2 (sub_ne_zero.2 h2.ne)) ?_⟩
      exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    · obtain ⟨δ, hδ, hf⟩ := h ε hε
      refine ⟨δ, hδ, fun x hx h1 h2 => hf x hx (abs_pos.2 (sub_ne_zero.2 h1.ne')) ?_⟩
      exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩ ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hl ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := hr ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hx0 hxd => ?_⟩
    have hxa : x ≠ a := sub_ne_zero.1 (abs_pos.1 hx0)
    obtain ⟨e1, e2⟩ := abs_sub_lt_iff.1 hxd
    have m1 := min_le_left δ₁ δ₂
    have m2 := min_le_right δ₁ δ₂
    rcases hxa.lt_or_gt with h | h
    · exact h1 x hx (by linarith) h
    · exact h2 x hx h (by linarith)

/-- Limit at infinity: let `D` be not bounded above. The number `L` is the limit at infinity of
`f`, written `lim_{x → ∞} f(x) = L`, when for each `ε > 0` there is a number `M` such that
`|f(x) - L| < ε` for all `x ∈ D` with `x > M`.

In Lean: the definition has a meaning for each `D`. The book uses it for a set `D` that is not
bounded above. -/
@[book "def:limit-at-infinity"]
def ContLimitAtInfinity (D : Set ℝ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M, ∀ x ∈ D, M < x → |f x - L| < ε

/-- The limit `lim_{x → -∞} f(x) = L` is the same with `x < M`, for a set `D` that is not bounded
below. -/
@[book "def:limit-at-infinity"]
def ContLimitAtNegInfinity (D : Set ℝ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ M, ∀ x ∈ D, x < M → |f x - L| < ε

theorem contLimitAtInfinity_iff (D : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :
    ContLimitAtInfinity D f L ↔ Tendsto f (atTop ⊓ 𝓟 D) (𝓝 L) := by
  rw [(atTop_basis_Ioi.inf_principal D).tendsto_iff Metric.nhds_basis_ball]
  simp only [true_and, mem_inter_iff, mem_Ioi, Metric.mem_ball, Real.dist_eq, and_imp]
  exact forall₂_congr fun ε _ => exists_congr fun M =>
    ⟨fun h x hx hD => h x hD hx, fun h x hD hx => h x hx hD⟩

theorem contLimitAtNegInfinity_iff (D : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :
    ContLimitAtNegInfinity D f L ↔ Tendsto f (atBot ⊓ 𝓟 D) (𝓝 L) := by
  rw [(atBot_basis_Iio.inf_principal D).tendsto_iff Metric.nhds_basis_ball]
  simp only [true_and, mem_inter_iff, mem_Iio, Metric.mem_ball, Real.dist_eq, and_imp]
  exact forall₂_congr fun ε _ => exists_congr fun M =>
    ⟨fun h x hx hD => h x hD hx, fun h x hD hx => h x hx hD⟩

/-! ### The sequential criterion -/

/-- A limit along the neighbourhoods of `a` in a set `s` is a limit along each sequence of `s`
that tends to `a`. -/
theorem cont_tendsto_iff_seq (s : Set ℝ) (f : ℝ → ℝ) (a : ℝ) (l : Filter ℝ) :
    Tendsto f (𝓝[s] a) l ↔
      ∀ x : ℕ → ℝ, (∀ n, x n ∈ s) → Tendsto x atTop (𝓝 a) → Tendsto (fun n => f (x n)) atTop l := by
  rw [tendsto_iff_seq_tendsto]
  constructor
  · intro h x hs hx
    exact h x (tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hs⟩)
  · intro h x hx
    obtain ⟨hx, hev⟩ := tendsto_nhdsWithin_iff.1 hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have := h (fun n => x (n + N)) (fun n => hN _ (Nat.le_add_left N n))
      ((tendsto_add_atTop_iff_nat N).2 hx)
    exact (tendsto_add_atTop_iff_nat (f := f ∘ x) N).1 this

/-- Sequential criterion: `lim_{x → a} f(x) = L` if and only if `f(xₙ) → L` for every sequence
`(xₙ)` of points of `D` with `xₙ ≠ a` for all `n` and `xₙ → a`.

In Lean: the equivalence holds for each `a`, with no condition on `D` near `a`. -/
@[book "thm:sequential-criterion"]
theorem cont_sequential_criterion (D : Set ℝ) (f : ℝ → ℝ) (a L : ℝ) :
    ContLimit D f a L ↔ ∀ x : ℕ → ℝ, (∀ n, x n ∈ D) → (∀ n, x n ≠ a) →
      Tendsto x atTop (𝓝 a) → Tendsto (fun n => f (x n)) atTop (𝓝 L) := by
  rw [contLimit_iff, cont_tendsto_iff_seq]
  exact ⟨fun h x hD ha hx => h x (fun n => ⟨hD n, ha n⟩) hx,
    fun h x hs hx => h x (fun n => (hs n).1) (fun n => (hs n).2) hx⟩

/-- A test for no limit: if there are two sequences `(xₙ)` and `(yₙ)` in `D`, with all terms
different from `a` and both tending to `a`, such that `f(xₙ)` and `f(yₙ)` converge to different
limits, then `lim_{x → a} f(x)` does not exist. The same holds if there is one such sequence for
which `f(xₙ)` does not converge. -/
@[book "cor:cont-no-limit-test"]
theorem cont_no_limit_test (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) :
    (∀ (x y : ℕ → ℝ) (L M : ℝ), (∀ n, x n ∈ D) → (∀ n, x n ≠ a) → Tendsto x atTop (𝓝 a) →
      (∀ n, y n ∈ D) → (∀ n, y n ≠ a) → Tendsto y atTop (𝓝 a) →
      Tendsto (fun n => f (x n)) atTop (𝓝 L) → Tendsto (fun n => f (y n)) atTop (𝓝 M) →
      L ≠ M → ¬∃ K, ContLimit D f a K) ∧
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ D) → (∀ n, x n ≠ a) → Tendsto x atTop (𝓝 a) →
      (¬∃ K, Tendsto (fun n => f (x n)) atTop (𝓝 K)) → ¬∃ K, ContLimit D f a K) := by
  constructor
  · rintro x y L M hxD hxa hx hyD hya hy hfx hfy hLM ⟨K, hK⟩
    have h1 := (cont_sequential_criterion D f a K).1 hK x hxD hxa hx
    have h2 := (cont_sequential_criterion D f a K).1 hK y hyD hya hy
    exact hLM ((tendsto_nhds_unique hfx h1).trans (tendsto_nhds_unique hfy h2).symm)
  · rintro x hxD hxa hx hno ⟨K, hK⟩
    exact hno ⟨K, (cont_sequential_criterion D f a K).1 hK x hxD hxa hx⟩

/-! ### The algebra of limits -/

/-- Limits of sums, products and quotients: let `lim_{x → a} f(x) = L` and
`lim_{x → a} g(x) = M`. Then:

1. `lim_{x → a} (f(x) + g(x)) = L + M` and `lim_{x → a} c f(x) = c L` for each number `c`;
2. `lim_{x → a} f(x) g(x) = L M`;
3. if `M ≠ 0`, then `lim_{x → a} f(x)/g(x) = L/M`, where `f/g` is defined on the set of the
   `x ∈ D` with `g(x) ≠ 0`.

In Lean: part 3 also says that `a` satisfies the condition of the limit for the domain of
`f/g`. -/
@[book "prop:cont-limit-algebra"]
theorem cont_limit_algebra {D : Set ℝ} {f g : ℝ → ℝ} {a L M : ℝ} (ha : ContLimitPoint D a)
    (hf : ContLimit D f a L) (hg : ContLimit D g a M) :
    (ContLimit D (fun x => f x + g x) a (L + M) ∧
      ∀ c : ℝ, ContLimit D (fun x => c * f x) a (c * L)) ∧
    ContLimit D (fun x => f x * g x) a (L * M) ∧
    (M ≠ 0 → ContLimitPoint {x | x ∈ D ∧ g x ≠ 0} a ∧
      ContLimit {x | x ∈ D ∧ g x ≠ 0} (fun x => f x / g x) a (L / M)) := by
  have hf' := (contLimit_iff D f a L).1 hf
  have hg' := (contLimit_iff D g a M).1 hg
  refine ⟨⟨(contLimit_iff _ _ _ _).2 (hf'.add hg'),
    fun c => (contLimit_iff _ _ _ _).2 (hf'.const_mul c)⟩,
    (contLimit_iff _ _ _ _).2 (hf'.mul hg'), fun hM => ⟨?_, ?_⟩⟩
  · intro r hr
    obtain ⟨δ, hδ, hgδ⟩ := hg |M| (abs_pos.2 hM)
    obtain ⟨x, hx, hxa, hxr⟩ := ha (min r δ) (lt_min hr hδ)
    refine ⟨x, ⟨hx, fun h0 => ?_⟩, hxa, hxr.trans_le (min_le_left _ _)⟩
    have := hgδ x hx (abs_pos.2 (sub_ne_zero.2 hxa)) (hxr.trans_le (min_le_right _ _))
    rw [h0, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  · rw [contLimit_iff]
    exact (hf'.div hg' hM).mono_left (nhdsWithin_mono _ fun x hx => ⟨hx.1.1, hx.2⟩)

/-- Squeeze theorem for functions: let `f(x) ≤ g(x) ≤ h(x)` for all `x ∈ D` near `a`, `x ≠ a`. If
`lim_{x → a} f(x) = lim_{x → a} h(x) = L`, then `lim_{x → a} g(x) = L`.

In Lean: "near `a`" means `|x - a| < r` for some `r > 0`. -/
@[book "prop:cont-squeeze"]
theorem cont_squeeze {D : Set ℝ} {f g h : ℝ → ℝ} {a L : ℝ}
    (hle : ∃ r > 0, ∀ x ∈ D, 0 < |x - a| → |x - a| < r → f x ≤ g x ∧ g x ≤ h x)
    (hf : ContLimit D f a L) (hh : ContLimit D h a L) : ContLimit D g a L := by
  obtain ⟨r, hr, hfgh⟩ := hle
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := hh ε hε
  refine ⟨min r (min δ₁ δ₂), lt_min hr (lt_min hδ₁ hδ₂), fun x hx hx0 hxd => ?_⟩
  simp only [lt_min_iff] at hxd
  obtain ⟨hfg, hgh⟩ := hfgh x hx hx0 hxd.1
  have e1 := abs_sub_lt_iff.1 (h1 x hx hx0 hxd.2.1)
  have e2 := abs_sub_lt_iff.1 (h2 x hx hx0 hxd.2.2)
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

/-! ### Continuity -/

/-- Continuity at a point: let `f : D → ℝ` and `a ∈ D`. The function `f` is continuous at `a`
when for each `ε > 0` there is a `δ > 0` such that `|f(x) - f(a)| < ε` for all `x ∈ D` with
`|x - a| < δ`. If `f` is not continuous at `a`, it is discontinuous at `a`.

In Lean: the definition has a meaning for each `a`, and the book uses it for `a ∈ D`. Discontinuity
is the negation. -/
@[book "def:continuous-at"]
def ContIsContinuousAt (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, |x - a| < δ → |f x - f a| < ε

/-- Continuity at a point of the book is Mathlib's `ContinuousWithinAt`. -/
theorem contIsContinuousAt_iff (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) :
    ContIsContinuousAt D f a ↔ ContinuousWithinAt f D a := by
  rw [Metric.continuousWithinAt_iff]
  simp only [Real.dist_eq]
  exact Iff.rfl

theorem contIsContinuousAt_univ_iff (f : ℝ → ℝ) (a : ℝ) :
    ContIsContinuousAt univ f a ↔ ContinuousAt f a := by
  rw [contIsContinuousAt_iff, continuousWithinAt_univ]

/-- The function `f` is continuous at `a` exactly when `lim_{x → a} f(x) = f(a)`. -/
theorem contIsContinuousAt_iff_contLimit (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) :
    ContIsContinuousAt D f a ↔ ContLimit D f a (f a) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx _ hxd => hf x hx hxd⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    by_cases hxa : x = a
    · rw [hxa, sub_self, abs_zero]
      exact hε
    · exact hf x hx (abs_pos.2 (sub_ne_zero.2 hxa)) hxd

/-- Continuity on a set: let `f : D → ℝ` and `S ⊆ D`. The function `f` is continuous on `S` when it
is continuous at each point of `S`. -/
@[book "def:continuous-on"]
def ContIsContinuousOn (D : Set ℝ) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ a ∈ S, ContIsContinuousAt D f a

/-- A continuous function is a function that is continuous at each point of its domain. -/
@[book "def:continuous-on"]
def ContIsContinuousFun (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContIsContinuousOn D f D

theorem contIsContinuousFun_iff (D : Set ℝ) (f : ℝ → ℝ) :
    ContIsContinuousFun D f ↔ ContinuousOn f D :=
  forall₂_congr fun a _ => contIsContinuousAt_iff D f a

/-- Sequential continuity: a function `f : D → ℝ` is continuous at `a ∈ D` if and only if
`f(xₙ) → f(a)` for every sequence `(xₙ)` in `D` with `xₙ → a`.

In Lean: the equivalence holds for each `a`, also outside `D`. -/
@[book "cor:cont-sequential"]
theorem cont_sequential (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) :
    ContIsContinuousAt D f a ↔ ∀ x : ℕ → ℝ, (∀ n, x n ∈ D) → Tendsto x atTop (𝓝 a) →
      Tendsto (fun n => f (x n)) atTop (𝓝 (f a)) := by
  rw [contIsContinuousAt_iff, ContinuousWithinAt, cont_tendsto_iff_seq]

/-- Sums, products and quotients of continuous functions: let `f` and `g` be continuous at
`a ∈ D`. Then `f + g`, `c f` for each number `c`, and `f g` are continuous at `a`. If
`g(a) ≠ 0`, then `f/g` is continuous at `a`.

In Lean: the domain of `f/g` is the set of the `x ∈ D` with `g(x) ≠ 0`, as in the proof of the
book. -/
@[book "thm:continuity-algebra"]
theorem cont_continuity_algebra {D : Set ℝ} {f g : ℝ → ℝ} {a : ℝ} (hf : ContIsContinuousAt D f a)
    (hg : ContIsContinuousAt D g a) :
    ContIsContinuousAt D (fun x => f x + g x) a ∧
    (∀ c : ℝ, ContIsContinuousAt D (fun x => c * f x) a) ∧
    ContIsContinuousAt D (fun x => f x * g x) a ∧
    (g a ≠ 0 → ContIsContinuousAt {x | x ∈ D ∧ g x ≠ 0} (fun x => f x / g x) a) := by
  simp only [contIsContinuousAt_iff] at *
  exact ⟨hf.add hg, fun c => continuousWithinAt_const.mul hf, hf.mul hg,
    fun h0 => (hf.div hg h0).mono fun x hx => hx.1⟩

/-- Polynomials are continuous: each polynomial `p(x) = c₀ + c₁ x + ⋯ + c_k x^k` is continuous on
`ℝ`. Each rational function `p/q`, with polynomials `p` and `q`, is continuous at each `a` with
`q(a) ≠ 0`.

In Lean: the rational function uses Mathlib's `Polynomial ℝ`, and its domain is the set where
`q(x) ≠ 0`. -/
@[book "prop:polynomials-continuous"]
theorem cont_polynomials_continuous :
    (∀ (k : ℕ) (c : ℕ → ℝ),
      ContIsContinuousOn univ (fun x => ∑ j ∈ Finset.range (k + 1), c j * x ^ j) univ) ∧
    ∀ (p q : Polynomial ℝ) (a : ℝ), q.eval a ≠ 0 →
      ContIsContinuousAt {x | q.eval x ≠ 0} (fun x => p.eval x / q.eval x) a := by
  refine ⟨fun k c a _ => ?_, fun p q a ha => ?_⟩
  · rw [contIsContinuousAt_univ_iff]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow j)).continuousAt
  · rw [contIsContinuousAt_iff]
    exact p.continuous.continuousWithinAt.div q.continuous.continuousWithinAt ha

/-- Compositions of continuous functions: let `g : D → ℝ` and `f : E → ℝ` with `g(x) ∈ E` for
all `x ∈ D`. If `g` is continuous at `a` and `f` is continuous at `b = g(a)`, then `f ∘ g` is
continuous at `a`. -/
@[book "thm:composition-continuous"]
theorem cont_composition_continuous {D E : Set ℝ} {g f : ℝ → ℝ} {a : ℝ} (hDE : MapsTo g D E)
    (hg : ContIsContinuousAt D g a) (hf : ContIsContinuousAt E f (g a)) :
    ContIsContinuousAt D (fun x => f (g x)) a := by
  intro ε hε
  obtain ⟨η, hη, hfη⟩ := hf ε hε
  obtain ⟨δ, hδ, hgδ⟩ := hg η hη
  exact ⟨δ, hδ, fun x hx hxa => hfη (g x) (hDE hx) (hgδ x hx hxa)⟩

/-- Continuous functions keep their sign near a point: let `f` be continuous at `a` with
`f(a) > 0`. Then there is a `δ > 0` such that `f(x) > f(a)/2 > 0` for all `x ∈ D` with
`|x - a| < δ`. The same holds with all signs reversed. -/
@[book "prop:cont-sign"]
theorem cont_sign {D : Set ℝ} {f : ℝ → ℝ} {a : ℝ} (hf : ContIsContinuousAt D f a) :
    (0 < f a → ∃ δ > 0, ∀ x ∈ D, |x - a| < δ → f a / 2 < f x ∧ 0 < f a / 2) ∧
    (f a < 0 → ∃ δ > 0, ∀ x ∈ D, |x - a| < δ → f x < f a / 2 ∧ f a / 2 < 0) := by
  constructor
  · intro hpos
    obtain ⟨δ, hδ, h⟩ := hf (f a / 2) (by linarith)
    exact ⟨δ, hδ, fun x hx hxa => ⟨by linarith [(abs_sub_lt_iff.1 (h x hx hxa)).2], by linarith⟩⟩
  · intro hneg
    obtain ⟨δ, hδ, h⟩ := hf (-(f a) / 2) (by linarith)
    exact ⟨δ, hδ, fun x hx hxa => ⟨by linarith [(abs_sub_lt_iff.1 (h x hx hxa)).1], by linarith⟩⟩

/-! ### Kinds of discontinuity -/

/-- Jump discontinuity: let `f` be defined on an interval around `a`. If both one-sided limits
`f(a⁻) = lim_{x → a⁻} f(x)` and `f(a⁺) = lim_{x → a⁺} f(x)` exist and differ, then `f` has a
jump discontinuity at `a`, and the number `f(a⁺) - f(a⁻)` is the jump of `f` at `a`.

In Lean: `ContIsJump D f a L M` says that `f(a⁻) = L`, `f(a⁺) = M` and `L ≠ M`; the jump is
`M - L`. -/
@[book "def:jump-discontinuity"]
def ContIsJump (D : Set ℝ) (f : ℝ → ℝ) (a L M : ℝ) : Prop :=
  ContLeftLimit D f a L ∧ ContRightLimit D f a M ∧ L ≠ M

/-- Removable discontinuity: if `lim_{x → a} f(x) = L` exists but `f(a) ≠ L`, then `f` has a
removable discontinuity at `a`. -/
@[book "def:cont-removable"]
def ContIsRemovable (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ L, ContLimit D f a L ∧ f a ≠ L

/-- One-sided limits of monotone functions: let `f` be increasing on an open interval `I`, and let
`a ∈ I`. Then both one-sided limits exist, and
`f(a⁻) = sup {f(x) : x ∈ I, x < a} ≤ f(a) ≤ inf {f(x) : x ∈ I, x > a} = f(a⁺)`.
So `f` is either continuous at `a`, or has a jump discontinuity at `a` with the jump
`f(a⁺) - f(a⁻) > 0`.

In Lean: `I` is any open set of real numbers, so each open interval, bounded or not, is a case,
and `f` is a function on `I`. -/
@[book "prop:cont-monotone-one-sided"]
theorem cont_monotone_one_sided {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ} (hf : MonotoneOn f I)
    {a : ℝ} (ha : a ∈ I) :
    ∃ L M, IsSupremum (f '' {x | x ∈ I ∧ x < a}) L ∧
      IsInfimum (f '' {x | x ∈ I ∧ a < x}) M ∧
      ContLeftLimit I f a L ∧ ContRightLimit I f a M ∧ L ≤ f a ∧ f a ≤ M ∧
      (ContIsContinuousAt I f a ∨ ContIsJump I f a L M ∧ 0 < M - L) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hI a ha
  have hlo : a - r / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hhi : a + r / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hAne : (f '' {x | x ∈ I ∧ x < a}).Nonempty :=
    ⟨_, a - r / 2, ⟨hlo, by linarith⟩, rfl⟩
  have hBne : (f '' {x | x ∈ I ∧ a < x}).Nonempty :=
    ⟨_, a + r / 2, ⟨hhi, by linarith⟩, rfl⟩
  have hAub : f a ∈ upperBounds (f '' {x | x ∈ I ∧ x < a}) := by
    rintro _ ⟨x, ⟨hx, hxa⟩, rfl⟩
    exact hf hx ha hxa.le
  have hBlb : f a ∈ lowerBounds (f '' {x | x ∈ I ∧ a < x}) := by
    rintro _ ⟨x, ⟨hx, hax⟩, rfl⟩
    exact hf ha hx hax.le
  obtain ⟨L, hL⟩ : ∃ L, IsLUB (f '' {x | x ∈ I ∧ x < a}) L :=
    ⟨_, isLUB_csSup hAne ⟨_, hAub⟩⟩
  obtain ⟨M, hM⟩ : ∃ M, IsGLB (f '' {x | x ∈ I ∧ a < x}) M :=
    ⟨_, isGLB_csInf hBne ⟨_, hBlb⟩⟩
  have hLa : L ≤ f a := hL.2 hAub
  have haM : f a ≤ M := hM.2 hBlb
  have hleft : ContLeftLimit I f a L := by
    intro ε hε
    obtain ⟨_, ⟨d, ⟨hd, hda⟩, rfl⟩, hlt, -⟩ := hL.exists_between (show L - ε < L by linarith)
    refine ⟨a - d, by linarith, fun x hx h1 h2 => ?_⟩
    have e1 : f d ≤ f x := hf hd hx (by linarith)
    have e2 : f x ≤ L := hL.1 ⟨x, ⟨hx, h2⟩, rfl⟩
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have hright : ContRightLimit I f a M := by
    intro ε hε
    obtain ⟨_, ⟨d, ⟨hd, had⟩, rfl⟩, -, hlt⟩ := hM.exists_between (show M < M + ε by linarith)
    refine ⟨d - a, by linarith, fun x hx h1 h2 => ?_⟩
    have e1 : f x ≤ f d := hf hx hd (by linarith)
    have e2 : M ≤ f x := hM.1 ⟨x, ⟨hx, h1⟩, rfl⟩
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨L, M, (isSupremum_iff _ _).2 hL, (isInfimum_iff _ _).2 hM, hleft, hright, hLa, haM, ?_⟩
  rcases (hLa.trans haM).eq_or_lt with h | h
  · left
    have hL' : L = f a := le_antisymm hLa (h ▸ haM)
    have hM' : M = f a := h ▸ hL'
    rw [hL'] at hleft
    rw [hM'] at hright
    rw [contIsContinuousAt_iff_contLimit, cont_two_sides]
    exact ⟨hleft, hright⟩
  · exact Or.inr ⟨⟨hleft, hright, h.ne⟩, sub_pos.2 h⟩

/-- Monotone functions have countably many discontinuities: a monotone function on an open
interval `I` has at most countably many points of discontinuity.

In Lean: `I` is any set of real numbers, so each open interval, bounded or not, is a case, and
"monotone" means increasing or decreasing on `I`. The proof uses Mathlib's
`MonotoneOn.countable_not_continuousWithinAt`. -/
@[book "prop:monotone-discontinuities-countable"]
theorem cont_monotone_discontinuities_countable {I : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f I ∨ AntitoneOn f I) :
    {a | a ∈ I ∧ ¬ContIsContinuousAt I f a}.Countable := by
  simp only [contIsContinuousAt_iff]
  rcases hf with hf | hf
  · exact hf.countable_not_continuousWithinAt
  · exact hf.countable_not_continuousWithinAt

/-! ### A gallery of functions -/

/-- The Dirichlet function: `D(x) = 1` for rational `x` and `D(x) = 0` for irrational `x`. -/
noncomputable def contDirichlet : ℝ → ℝ :=
  Set.indicator (Set.range ((↑) : ℚ → ℝ)) fun _ => 1

theorem contDirichlet_rat (q : ℚ) : contDirichlet q = 1 :=
  Set.indicator_of_mem (s := Set.range ((↑) : ℚ → ℝ)) ⟨q, rfl⟩ _

theorem contDirichlet_of_irrational {x : ℝ} (hx : Irrational x) : contDirichlet x = 0 :=
  Set.indicator_of_notMem hx _

/-- The Dirichlet function is nowhere continuous: it is discontinuous at each real number. -/
@[book "prop:cont-dirichlet"]
theorem cont_dirichlet (a : ℝ) : ¬ContIsContinuousAt univ contDirichlet a := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := h (1 / 2) (by norm_num)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
  obtain ⟨y, hy, hy1, hy2⟩ := exists_irrational_btwn (show a < a + δ by linarith)
  have e1 := hd q (mem_univ _) (by rw [abs_of_pos (by linarith)]; linarith)
  have e2 := hd y (mem_univ _) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [contDirichlet_rat] at e1
  rw [contDirichlet_of_irrational hy] at e2
  have f1 := abs_sub_lt_iff.1 e1
  have f2 := abs_sub_lt_iff.1 e2
  linarith [f1.1, f2.2]

open Classical in
/-- Thomae's function: `T(x) = 1/q` if `x = p/q` in lowest terms with `q ≥ 1`, and `T(x) = 0` if
`x` is irrational. -/
noncomputable def contThomae (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

theorem contThomae_rat (q : ℚ) : contThomae q = 1 / q.den := by
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q, rfl⟩
  rw [contThomae, dite_eq_left h, Rat.cast_injective h.choose_spec]

theorem contThomae_of_irrational {x : ℝ} (hx : Irrational x) : contThomae x = 0 := by
  rw [contThomae, dite_eq_right]
  rintro ⟨q, rfl⟩
  exact hx ⟨q, rfl⟩

/-- The limit of Thomae's function at each point is 0. -/
theorem contThomae_limit (a : ℝ) : ContLimit univ contThomae a 0 := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  -- The rationals near `a` with a small denominator are finitely many.
  have hfin : {q : ℚ | q.den ≤ m + 1 ∧ |(q : ℝ) - a| < 1}.Finite := by
    let K : ℤ := ⌈(|a| + 1) * ((m : ℝ) + 1)⌉
    refine (((Set.finite_Icc (-K) K).prod (Set.finite_Icc 0 (m + 1))).preimage
      (f := fun q : ℚ => (q.num, q.den)) ?_).subset ?_
    · intro q _ r _ h
      exact Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro q ⟨hden, hq⟩
      refine ⟨?_, Nat.zero_le _, hden⟩
      have e : (q.num : ℝ) = (q : ℝ) * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
      have hq' : |(q : ℝ)| < |a| + 1 := by
        obtain ⟨h1, h2⟩ := abs_sub_lt_iff.1 hq
        exact abs_lt.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩
      have hden' : (q.den : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hden
      have hnum : (|q.num| : ℝ) ≤ (|a| + 1) * ((m : ℝ) + 1) := by
        rw [e, abs_mul, Nat.abs_cast]
        exact mul_le_mul hq'.le hden' (Nat.cast_nonneg _) (by positivity)
      have hK : ((|q.num| : ℤ) : ℝ) ≤ (K : ℝ) := by
        rw [Int.cast_abs]
        exact hnum.trans (Int.le_ceil _)
      have : |q.num| ≤ K := Int.cast_le.1 hK
      exact abs_le.1 this
  -- Near `a` there is no other point of this finite set.
  have hS := ((hfin.image ((↑) : ℚ → ℝ)).subset (sdiff_subset (t := {a}))).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl a (by simp)
  refine ⟨min δ 1, lt_min hδ one_pos, fun x _ hx0 hxd => ?_⟩
  obtain ⟨hxδ, hx1⟩ := lt_min_iff.1 hxd
  by_cases hx : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hx
    have hden : m + 1 < q.den := by
      by_contra hle
      have hmem : (q : ℝ) ∈ ((↑) : ℚ → ℝ) '' {q : ℚ | q.den ≤ m + 1 ∧ |(q : ℝ) - a| < 1} \ {a} :=
        ⟨⟨q, ⟨not_lt.1 hle, hx1⟩, rfl⟩, sub_ne_zero.1 (abs_pos.1 hx0)⟩
      exact hball (by rwa [Metric.mem_ball, Real.dist_eq]) hmem
    have hden' : (m : ℝ) + 1 ≤ q.den := by exact_mod_cast hden.le
    rw [contThomae_rat, sub_zero, abs_of_pos (by positivity)]
    calc 1 / (q.den : ℝ) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hden'
      _ < ε := hm
  · rw [contThomae_of_irrational fun ⟨q, hq⟩ => hx ⟨q, hq⟩, sub_zero, abs_zero]
    exact hε

/-- Thomae's function: for each real number `a`, `lim_{x → a} T(x) = 0`. So `T` is continuous at
each irrational number and discontinuous at each rational number.

In Lean: the last part also says that the discontinuity at a rational number is removable, as
the proof of the book shows. -/
@[book "prop:cont-thomae"]
theorem cont_thomae :
    (∀ a : ℝ, ContLimit univ contThomae a 0) ∧
    (∀ a : ℝ, Irrational a → ContIsContinuousAt univ contThomae a) ∧
    ∀ q : ℚ, ¬ContIsContinuousAt univ contThomae q ∧ ContIsRemovable univ contThomae q := by
  have hpos : ∀ q : ℚ, 0 < contThomae q := fun q => by
    rw [contThomae_rat]
    exact one_div_pos.2 (Nat.cast_pos.2 q.den_pos)
  refine ⟨contThomae_limit, fun a ha => ?_, fun q => ⟨fun h => ?_, 0, contThomae_limit q,
    (hpos q).ne'⟩⟩
  · rw [contIsContinuousAt_iff_contLimit, contThomae_of_irrational ha]
    exact contThomae_limit a
  · rw [contIsContinuousAt_iff_contLimit] at h
    have := cont_limit_unique (contLimitPoint_univ _) h (contThomae_limit q)
    exact (hpos q).ne' this

end Math3.N1
