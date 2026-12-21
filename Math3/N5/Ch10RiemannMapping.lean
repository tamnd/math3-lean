/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Math3.N5.Ch09Conformal

/-!
# N5 Chapter 10: The Riemann Mapping Theorem

The statements of Chapter 10 of N5 Complex Analysis. A family of functions on an open set `U` is a
set `F : Set (ℂ → ℂ)`, and locally uniform convergence on `U` is Mathlib's
`TendstoLocallyUniformlyOn`.

Mathlib does not have the Riemann mapping theorem or Montel's theorem yet. These statements are
not stated here: the metric of locally uniform convergence `prop:rmt-metric` and its completeness
`thm:rmt-complete`, `prop:rmt-equicontinuous`, the normality part of Montel's theorem
`thm:rmt-montel`, `prop:rmt-square-root`, `thm:rmt-injective-limit`, the Riemann mapping theorem
`thm:rmt-riemann-mapping` with `thm:rmt-uniqueness` and `cor:rmt-two-classes`, the steps of its
proof `prop:rmt-nonempty`, `prop:rmt-extremal` and `prop:rmt-onto`, `thm:rmt-simply-connected`,
Carathéodory's theorem `thm:rmt-caratheodory`, the image of the Koebe function apart from its
value and derivative at `0`, the Koebe quarter theorem `thm:rmt-koebe-quarter` with
`cor:rmt-conformal-radius`, and Koebe's iteration `lem:rmt-koebe-step`,
`prop:rmt-koebe-bracket` and `thm:rmt-koebe-converges`.
-/

namespace Math3.N5

open Set Filter Topology

/-! ### Locally uniform convergence and normal families -/

/-- An exhaustion of the open set `U` is a sequence of compact sets `K n` with union `U`, with
each `K n` in the interior of `K (n + 1)`. Mathlib's `CompactExhaustion` is the same notion for
a whole space. -/
@[book "def:rmt-exhaustion"]
def IsExhaustionBook (K : ℕ → Set ℂ) (U : Set ℂ) : Prop :=
  (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) = U ∧ ∀ n, K n ⊆ interior (K (n + 1))

/-- A family `F` of functions on `U` is locally bounded when for each compact `K ⊆ U` there is
a bound `M` with `|f(z)| ≤ M` for all `f ∈ F` and all `z ∈ K`. -/
@[book "def:rmt-locally-bounded"]
def IsLocallyBoundedBook (F : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ f ∈ F, ∀ z ∈ K, ‖f z‖ ≤ M

/-- A family `F` of holomorphic functions on `U` is normal when each sequence in `F` has a
subsequence that converges locally uniformly on `U`. -/
@[book "def:rmt-normal-family"]
def IsNormalFamilyBook (F : Set (ℂ → ℂ)) (U : Set ℂ) : Prop :=
  (∀ f ∈ F, DifferentiableOn ℂ f U) ∧
    ∀ u : ℕ → ℂ → ℂ, (∀ n, u n ∈ F) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → ℂ, TendstoLocallyUniformlyOn (u ∘ φ) g atTop U

/-- **Theorem (Montel's theorem), second part.** A locally uniform limit on an open set `U` of
holomorphic functions on `U` is holomorphic on `U`. So the limits of the convergent sequences of
a family of holomorphic functions are holomorphic.

In Lean: Mathlib's `TendstoLocallyUniformlyOn.differentiableOn`. That a locally bounded family is
normal is not stated here. -/
@[book "thm:rmt-montel"]
theorem montel_limit {F : Set (ℂ → ℂ)} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ f ∈ F, DifferentiableOn ℂ f U) {u : ℕ → ℂ → ℂ} (hu : ∀ n, u n ∈ F) {g : ℂ → ℂ}
    (hg : TendstoLocallyUniformlyOn u g atTop U) : DifferentiableOn ℂ g U :=
  hg.differentiableOn (Eventually.of_forall fun n => hF _ (hu n)) hU

/-! ### The Koebe function -/

/-- The Koebe function `k(z) = z/(1 - z)²` on the unit disc. -/
@[book "def:rmt-koebe-function"]
noncomputable def koebeBook (z : ℂ) : ℂ :=
  z / (1 - z) ^ 2

/-- **Proposition (the image of the Koebe function), in part.** `k(0) = 0` and `k'(0) = 1`.

That `k` is univalent on the disc with the image `ℂ \ (-∞, -1/4]` is not stated here. -/
@[book "prop:rmt-koebe-image"]
theorem koebe_zero : koebeBook 0 = 0 ∧ HasDerivAt koebeBook 1 0 := by
  refine ⟨by rw [koebeBook, zero_div], ?_⟩
  have h1 : HasDerivAt (fun z : ℂ => (1 - z) ^ 2) (-2) 0 := by
    have h2 := ((hasDerivAt_id' (0 : ℂ)).const_sub 1).pow 2
    convert h2 using 1
    norm_num
  have h := (hasDerivAt_id' (0 : ℂ)).div h1 (by norm_num)
  rw [show koebeBook = fun z => z / (1 - z) ^ 2 from rfl]
  convert h using 1
  norm_num

end Math3.N5
