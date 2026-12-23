/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Math3.Core

/-!
# C6 Chapter 1: Linear time-invariant systems

The statements of Chapter 1 of C6 Signal Processing. A signal is a function `ℤ → ℂ`, and the
shift `S` is the linear map `ltisShift`. The sums over `ℤ` are written `∑'`: when the sum does not
converge, `∑'` has the value `0`, so the statements that need the sum carry their own hypotheses
of summability.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.C6

open Complex ComplexConjugate MeasureTheory

/-- A signal in discrete time, a function `x : ℤ → ℂ` with the samples `x n`. The signal is finite
when its support is finite, and its energy is `∑' n, ‖x n‖ ^ 2`. The spaces `ℓ^p` are the
subspaces `lp (fun _ : ℤ => ℂ) p` of Mathlib. The shift `S` is `ltisShift`. -/
@[book "def:ltis-signal"]
abbrev LtisSignal : Type := ℤ → ℂ

/-- The shift `S`, with `(S x) n = x (n - 1)`. It delays a signal by one step. -/
def ltisShift : LtisSignal →ₗ[ℂ] LtisSignal :=
  LinearMap.funLeft ℂ ℂ fun n : ℤ => n - 1

theorem ltisShift_apply (x : LtisSignal) (n : ℤ) : ltisShift x n = x (n - 1) := rfl

/-- A linear time-invariant system on a space `V` of signals with `S(V) = V`: a linear map
`T : V → signals` with `T (S x) = S (T x)` for all `x ∈ V`. -/
@[book "def:ltis-lti"]
structure LtisLTI (V : Submodule ℂ LtisSignal) where
  /-- The space of the inputs is mapped onto itself by the shift. -/
  map_shift_eq : V.map ltisShift = V
  /-- The linear map of the system. -/
  toLinearMap : V →ₗ[ℂ] LtisSignal
  /-- The system commutes with the shift. -/
  map_shift : ∀ (x : V) (h : ltisShift x.1 ∈ V),
    toLinearMap ⟨ltisShift x.1, h⟩ = ltisShift (toLinearMap x)

/-- The unit impulse `δ`, with `δ 0 = 1` and `δ n = 0` for `n ≠ 0`. -/
def ltisDelta : LtisSignal := Pi.single 0 1

/-- The impulse response `h = T δ` of an LTI system `T` on a space that contains the unit impulse
`δ = ltisDelta`. -/
@[book "def:ltis-impulse-response"]
def LtisLTI.impulseResponse {V : Submodule ℂ LtisSignal} (T : LtisLTI V) (hδ : ltisDelta ∈ V) :
    LtisSignal :=
  T.toLinearMap ⟨ltisDelta, hδ⟩

/-- The convolution `x * h` exists when `∑ k, |x k h (n - k)|` is finite for every `n`. -/
def LtisConvExists (x h : LtisSignal) : Prop :=
  ∀ n : ℤ, Summable fun k : ℤ => ‖x k * h (n - k)‖

/-- The convolution of sequences, `(x * h) n = ∑ k, x k h (n - k)`. Its existence is
`LtisConvExists x h`; when it fails at `n`, the sum `∑'` has the value `0` there. -/
@[book "def:ltis-convolution"]
noncomputable def ltisConv (x h : LtisSignal) : LtisSignal :=
  fun n => ∑' k : ℤ, x k * h (n - k)

/-- The rules `δ * x = x` and `h * x = x * h` of the convolution.

In Lean: part (b) without the linearity, for all signals, with the sums `∑'` on both sides.

Partial: Part (a), Young's inequality, parts (c) and (d), and the linearity are left out. -/
theorem ltis_convolution_rules (h x : LtisSignal) :
    ltisConv ltisDelta x = x ∧ ltisConv h x = ltisConv x h := by
  refine ⟨funext fun n => ?_, funext fun n => ?_⟩
  · rw [ltisConv, tsum_eq_single 0 fun k hk => by simp [ltisDelta, hk]]
    simp [ltisDelta]
  · rw [ltisConv, ltisConv, ← (Equiv.subLeft n).tsum_eq]
    refine tsum_congr fun k => ?_
    simp [mul_comm]

/-- A causal system: `(T x) n = (T z) n` whenever `x k = z k` for all `k ≤ n`. A filter has a
finite impulse response when its impulse response is finite, see `LtisFIR`. -/
@[book "def:ltis-causal"]
def LtisCausal (T : LtisSignal → LtisSignal) : Prop :=
  ∀ (n : ℤ) (x z : LtisSignal), (∀ k ≤ n, x k = z k) → T x n = T z n

/-- A filter with a finite impulse response: only finitely many taps `h k` are not `0`. -/
def LtisFIR (h : LtisSignal) : Prop :=
  (Function.support h).Finite

/-- The filter `h` is stable: for every bounded signal `x` the convolution `x * h` exists and is
bounded. -/
@[book "def:ltis-stable"]
def LtisStable (h : LtisSignal) : Prop :=
  ∀ x : LtisSignal, BddAbove (Set.range fun n => ‖x n‖) →
    LtisConvExists x h ∧ BddAbove (Set.range fun n => ‖ltisConv x h n‖)

/-- A filter is stable if and only if its impulse response is in `ℓ¹`.

In Lean: the first sentence.

Partial: The norm of the map `x ↦ x * h` on `ℓ^∞` is left out. -/
@[book "thm:ltis-stability"]
theorem ltis_stability (h : LtisSignal) : LtisStable h ↔ Summable fun n => ‖h n‖ := by
  constructor
  · intro H
    have h1 := (H (fun _ => 1) ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩).1 0
    have h2 : Summable ((fun n => ‖h n‖) ∘ Equiv.neg ℤ) := by
      simpa [Function.comp_def] using h1
    exact (Equiv.neg ℤ).summable_iff.1 h2
  · rintro hh x ⟨M, hM⟩
    have hM' : ∀ k, ‖x k‖ ≤ M := fun k => hM ⟨k, rfl⟩
    have hn : ∀ n : ℤ, Summable fun k : ℤ => ‖h (n - k)‖ := fun n =>
      (Equiv.subLeft n).summable_iff.2 hh
    have hs : ∀ n : ℤ, Summable fun k : ℤ => ‖x k * h (n - k)‖ := fun n =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM' k) (norm_nonneg _))
        ((hn n).mul_left M)
    refine ⟨hs, M * ∑' k, ‖h k‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc ‖ltisConv x h n‖ ≤ ∑' k, ‖x k * h (n - k)‖ := norm_tsum_le_tsum_norm (hs n)
      _ ≤ ∑' k, M * ‖h (n - k)‖ := (hs n).tsum_le_tsum
          (fun k => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM' k) (norm_nonneg _))
          ((hn n).mul_left M)
      _ = M * ∑' k, ‖h k‖ := by
          rw [tsum_mul_left, ← (Equiv.subLeft n).tsum_eq fun k => ‖h k‖]
          rfl

/-- The transform `x̂ ω = ∑ n, x n e^{-inω}` of a signal, and the frequency response `ĥ` of a
filter with the impulse response `h`.

In Lean: the sum `∑'` for `x ∈ ℓ¹`.

Partial: The limit in `L²` for `x ∈ ℓ²` is left out. -/
@[book "def:ltis-frequency-response"]
noncomputable def ltisTransform (x : LtisSignal) (ω : ℝ) : ℂ :=
  ∑' n : ℤ, x n * exp (-(I * n * ω))

/-- Tones are eigenvectors: `h * e_ω = ĥ ω e_ω`, and `ĥ (-ω) = conj (ĥ ω)` for a real `h`.

In Lean: part (a), and the first sentence of part (c), with the sums `∑'`.

Partial: Part (b) and the output of `cos ω n` are left out. -/
@[book "prop:ltis-eigenvectors"]
theorem ltis_eigenvectors (h : LtisSignal) (ω : ℝ) :
    ltisConv h (fun n : ℤ => exp (I * ω * n)) =
        (fun n : ℤ => ltisTransform h ω * exp (I * ω * n)) ∧
      ((∀ n, conj (h n) = h n) → ltisTransform h (-ω) = conj (ltisTransform h ω)) := by
  refine ⟨funext fun n => ?_, fun hr => ?_⟩
  · rw [ltisConv, ltisTransform, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [mul_assoc (h k), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [ltisTransform, ltisTransform, Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    rw [map_mul, hr, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, conj_I, map_intCast, conj_ofReal]
    push_cast
    ring

/-- The group delay `τ ω = Re ((∑ n, n h n e^{-inω}) / ĥ ω)` of the filter `h` at `ω`, for
`∑ n, |n h n| < ∞` and `ĥ ω ≠ 0`. -/
@[book "def:ltis-group-delay"]
noncomputable def ltisGroupDelay (h : LtisSignal) (ω : ℝ) : ℝ :=
  ((∑' n : ℤ, (n : ℂ) * h n * exp (-(I * n * ω))) / ltisTransform h ω).re

/-- The cross-correlation `r_{xy} k = ∑ n, x (n + k) conj (y n)` of `x` and `y`. The
autocorrelation of `x` is `ltisCorr x x`. -/
@[book "def:ltis-correlation"]
noncomputable def ltisCorr (x y : LtisSignal) (k : ℤ) : ℂ :=
  ∑' n : ℤ, x (n + k) * conj (y n)

/-- The autocorrelation has `r_x 0 = ‖x‖²` and `r_x (-k) = conj (r_x k)`.

In Lean: part (a), with the sums `∑'`.

Partial: Part (b), the transform of `r_x`, and part (c), the bound `|r_x[k]| ≤ r_x[0]`, are left
out. -/
theorem ltis_autocorrelation (x : LtisSignal) (k : ℤ) :
    ltisCorr x x 0 = ∑' n, ((‖x n‖ ^ 2 : ℝ) : ℂ) ∧ ltisCorr x x (-k) = conj (ltisCorr x x k) := by
  refine ⟨?_, ?_⟩
  · refine tsum_congr fun n => ?_
    rw [add_zero, RCLike.mul_conj]
    push_cast
    rfl
  · rw [ltisCorr, ltisCorr, Complex.conj_tsum, ← (Equiv.addRight k).tsum_eq]
    refine tsum_congr fun n => ?_
    simp [mul_comm]

/-- White noise with the variance `σ²` for the measure `P`: square integrable random variables
`w n` with `E |w n|² = σ²`, `E w n = 0`, and `E (w n conj (w k)) = 0` for `n ≠ k`. -/
@[book "def:ltis-white-noise"]
def LtisWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (w : ℤ → Ω → ℂ)
    (σ2 : ℝ) : Prop :=
  0 < σ2 ∧ (∀ n, MemLp (w n) 2 P) ∧ (∀ n, ∫ ω, ‖w n ω‖ ^ 2 ∂P = σ2) ∧
    (∀ n, ∫ ω, w n ω ∂P = 0) ∧ ∀ n k, n ≠ k → ∫ ω, w n ω * conj (w k ω) ∂P = 0

end Math3.C6
