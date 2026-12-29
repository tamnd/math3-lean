/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Math3.P3.Ch10Martingales

/-!
# P3 Chapter 12: Markov kernels and Markov chains on a general space

This module states and proves results of Chapter 12 of the volume P3 on Markov chains with
values in a measurable space `E`.

* Markov kernels, Markov chains with a given kernel, and the three ways a kernel acts: on
  bounded functions, on laws and on other kernels.
* The rules of composition, and `E[f(X_{n+m}) | F_n] = P^m f(X_n)` for a chain.
* The canonical chain on `E^ℕ`, and the theorem of Ionescu-Tulcea in its two forms.
* The martingale of a function along the chain, and harmonic functions stopped at the hitting
  time of a set.

Not stated here: `thm:mkv-strong-markov`, because the shift `θ` on `E^ℕ` and the simple Markov
property in the form `E_μ[F ∘ θ_n | F_n] = E_{X_n}[F]` that the proof rests on are not written
in Lean yet.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.P3

open MeasureTheory ProbabilityTheory Filter Topology Set Function Preorder
open scoped ENNReal

section Kernels

variable {E : Type*} [MeasurableSpace E]

/-- **Definition (Markov kernel, Markov chain).** The kernel `P` acts on a bounded measurable
function `f` by `Pf(x) = ∫ f(y) P(x, dy)`. -/
@[book "def:mkv-kernel"]
noncomputable def mkvApply (κ : Kernel E E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f y ∂κ x

/-- **Definition (Markov kernel, Markov chain).** The kernel `P` acts on a law `μ` by
`μP(B) = ∫ P(x, B) μ(dx)`. -/
@[book "def:mkv-kernel"]
noncomputable def mkvLaw (μ : Measure E) (κ : Kernel E E) : Measure E := κ ∘ₘ μ

/-- **Definition (Markov kernel, Markov chain).** The product of two kernels,
`PQ(x, B) = ∫ Q(y, B) P(x, dy)`: first a step of `P`, then a step of `Q`. -/
@[book "def:mkv-kernel"]
noncomputable def mkvComp (κ η : Kernel E E) : Kernel E E := η ∘ₖ κ

/-- The powers `P^0 = I` and `P^{m+1} = P^m P` of a kernel. -/
noncomputable def mkvPow (κ : Kernel E E) : ℕ → Kernel E E
  | 0 => Kernel.id
  | m + 1 => mkvComp (mkvPow κ m) κ

instance mkvComp.isMarkovKernel (κ η : Kernel E E) [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (mkvComp κ η) :=
  inferInstanceAs (IsMarkovKernel (η ∘ₖ κ))

instance mkvPow.isMarkovKernel (κ : Kernel E E) [IsMarkovKernel κ] (m : ℕ) :
    IsMarkovKernel (mkvPow κ m) := by
  induction m with
  | zero => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ m ih =>
    have := ih
    exact inferInstanceAs (IsMarkovKernel (mkvComp (mkvPow κ m) κ))

instance mkvLaw.isProbabilityMeasure (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] : IsProbabilityMeasure (mkvLaw μ κ) :=
  inferInstanceAs (IsProbabilityMeasure (κ ∘ₘ μ))

/-- **Definition (Markov kernel, Markov chain).** Let `(E, ℰ)` be a measurable space. A Markov
kernel on `E` is a probability kernel `P` from `E` to `E`. A process `(X_n)_{n ≥ 0}` with values
in `E`, adapted to a filtration `(F_n)`, is a Markov chain with kernel `P` if
`P(X_{n+1} ∈ B | F_n) = P(X_n, B)` almost surely, for each `n ≥ 0` and each `B ∈ ℰ`. The law of
`X_0` is the initial law of the chain. -/
@[book "def:mkv-kernel"]
def IsMkvChain {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (κ : Kernel E E) (X : ℕ → Ω → E) : Prop :=
  IsMarkovKernel κ ∧ (∀ n, Measurable[ℱ n] (X n)) ∧
    ∀ n B, MeasurableSet B →
      P[(X (n + 1) ⁻¹' B).indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[P]
        fun ω => (κ (X n ω)).real B

/-- The initial law of a chain, the law of `X_0`. -/
@[book "def:mkv-kernel"]
noncomputable def mkvInitLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → E) :
    Measure E :=
  P.map (X 0)

theorem mkv_integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hC x))

theorem mkvApply_measurable {κ : Kernel E E} {f : E → ℝ} (hf : Measurable f) :
    Measurable (mkvApply κ f) :=
  (StronglyMeasurable.integral_kernel (κ := κ) hf.stronglyMeasurable).measurable

theorem mkvApply_abs_le {κ : Kernel E E} [IsMarkovKernel κ] {f : E → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : E) : |mkvApply κ f x| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := κ x) (f := f) (C := C)
    (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (hC y))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

theorem mkvApply_comp {κ η : Kernel E E} [IsMarkovKernel κ] [IsMarkovKernel η] {f : E → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    mkvApply (mkvComp κ η) f = mkvApply κ (mkvApply η f) := by
  funext x
  change ∫ z, f z ∂(η ∘ₖ κ) x = ∫ y, mkvApply η f y ∂κ x
  exact Kernel.integral_comp (mkv_integrable_of_bound hf hC)

theorem mkv_integral_law {μ : Measure E} [IsFiniteMeasure μ] {κ : Kernel E E}
    [IsMarkovKernel κ] {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, mkvApply κ f x ∂μ = ∫ y, f y ∂(mkvLaw μ κ) := by
  have hi : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := mkv_integrable_of_bound hf hC
  change ∫ x, mkvApply κ f x ∂μ = ∫ y, f y ∂(κ ∘ₘ μ)
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hi, Kernel.const_apply]
  rfl

/-- **Proposition (composition of kernels).** Let `P` and `Q` be Markov kernels on `E`, let `f`
be bounded and measurable, and let `μ` be a law on `E`.

1. `Pf` is bounded and measurable, and `PQ` is a Markov kernel.
2. `(PQ)f = P(Qf)`, `μ(PQ) = (μP)Q`, and `∫ Pf dμ = ∫ f d(μP)`.

Part 3 is `mkv_kernel_compose_chain`. -/
@[book "prop:mkv-kernel-compose"]
theorem mkv_kernel_compose (κ η : Kernel E E) [IsMarkovKernel κ] [IsMarkovKernel η]
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (μ : Measure E)
    [IsProbabilityMeasure μ] :
    (Measurable (mkvApply κ f) ∧ (∀ x, |mkvApply κ f x| ≤ C) ∧ IsMarkovKernel (mkvComp κ η)) ∧
    (mkvApply (mkvComp κ η) f = mkvApply κ (mkvApply η f) ∧
      mkvLaw μ (mkvComp κ η) = mkvLaw (mkvLaw μ κ) η ∧
      ∫ x, mkvApply κ f x ∂μ = ∫ y, f y ∂(mkvLaw μ κ)) := by
  refine ⟨⟨mkvApply_measurable hf, mkvApply_abs_le hC, inferInstance⟩,
    mkvApply_comp hf hC, ?_, mkv_integral_law hf hC⟩
  change (η ∘ₖ κ) ∘ₘ μ = η ∘ₘ (κ ∘ₘ μ)
  exact Measure.comp_assoc.symm

section Chain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {κ : Kernel E E} {X : ℕ → Ω → E}

theorem IsMkvChain.measurable (hX : IsMkvChain ℱ P κ X) (n : ℕ) : Measurable (X n) :=
  (hX.2.1 n).mono (ℱ.le n) le_rfl

/-- On an event of `F_n`, the law of `X_{n+1}` is the law of `X_n` moved by one step of the
kernel. -/
theorem mkv_chain_law [IsFiniteMeasure P] (hX : IsMkvChain ℱ P κ X) (n : ℕ) {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) :
    (P.restrict s).map (X (n + 1)) = κ ∘ₘ ((P.restrict s).map (X n)) := by
  have := hX.1
  have hXn := hX.measurable n
  have hX1 := hX.measurable (n + 1)
  have hsm : MeasurableSet s := ℱ.le n s hs
  ext B hB
  rw [Measure.map_apply hX1 hB, Measure.bind_apply hB κ.measurable.aemeasurable,
    lintegral_map (κ.measurable_coe hB) hXn]
  have hint : Integrable ((X (n + 1) ⁻¹' B).indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hX1 hB)
  have hreal : (P.restrict s).real (X (n + 1) ⁻¹' B) = ∫ ω in s, (κ (X n ω)).real B ∂P := by
    calc (P.restrict s).real (X (n + 1) ⁻¹' B)
        = ∫ ω in s, (X (n + 1) ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂P := by
          rw [integral_indicator_const _ (hX1 hB), smul_eq_mul, mul_one]
      _ = ∫ ω in s, P[(X (n + 1) ⁻¹' B).indicator (fun _ => (1 : ℝ)) | ℱ n] ω ∂P :=
          (setIntegral_condExp (ℱ.le n) hint hs).symm
      _ = ∫ ω in s, (κ (X n ω)).real B ∂P :=
          setIntegral_congr_ae hsm ((hX.2.2 n B hB).mono fun ω h _ => h)
  have hlin : ∫ ω in s, (κ (X n ω)).real B ∂P = (∫⁻ ω in s, κ (X n ω) B ∂P).toReal :=
    integral_toReal ((κ.measurable_coe hB).comp hXn).aemeasurable
      (ae_of_all _ fun ω => measure_lt_top _ _)
  rw [hlin] at hreal
  have hfin : ∫⁻ ω in s, κ (X n ω) B ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top (P.restrict s) univ) ?_
    calc ∫⁻ ω in s, κ (X n ω) B ∂P ≤ ∫⁻ _ in s, 1 ∂P := lintegral_mono fun ω => prob_le_one
      _ = P.restrict s univ := lintegral_one
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin).1 hreal

/-- One step of the chain: `E[f(X_{n+1}) | F_n] = Pf(X_n)`. -/
theorem mkv_chain_step [IsFiniteMeasure P] (hX : IsMkvChain ℱ P κ X) (n : ℕ) {f : E → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    P[fun ω => f (X (n + 1) ω) | ℱ n] =ᵐ[P] fun ω => mkvApply κ f (X n ω) := by
  have := hX.1
  have hXn := hX.measurable n
  have hX1 := hX.measurable (n + 1)
  have hfi : Integrable (fun ω => f (X (n + 1) ω)) P :=
    mkv_integrable_of_bound (hf.comp hX1) fun ω => hC _
  have hPf : Measurable (mkvApply κ f) := mkvApply_measurable hf
  have hPfC := mkvApply_abs_le (κ := κ) hC
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hfi
    (fun s _ _ => (mkv_integrable_of_bound (hPf.comp hXn) fun ω => hPfC _).integrableOn)
    (fun s hs _ => ?_) (hPf.comp (hX.2.1 n)).stronglyMeasurable.aestronglyMeasurable).symm
  have hlaw := mkv_chain_law hX n hs
  calc ∫ ω in s, mkvApply κ f (X n ω) ∂P
      = ∫ x, mkvApply κ f x ∂((P.restrict s).map (X n)) :=
        (integral_map hXn.aemeasurable hPf.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂(mkvLaw ((P.restrict s).map (X n)) κ) := mkv_integral_law hf hC
    _ = ∫ x, f x ∂((P.restrict s).map (X (n + 1))) := by rw [mkvLaw, hlaw]
    _ = ∫ ω in s, f (X (n + 1) ω) ∂P := integral_map hX1.aemeasurable hf.aestronglyMeasurable

/-- **Proposition (composition of kernels).** Part 3: if `(X_n)` is a Markov chain with kernel
`P`, then `E[f(X_{n+m}) | F_n] = P^m f(X_n)` for every `m ≥ 0` and every bounded measurable
`f`. -/
@[book "prop:mkv-kernel-compose"]
theorem mkv_kernel_compose_chain [IsFiniteMeasure P] (hX : IsMkvChain ℱ P κ X) (n m : ℕ)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    P[fun ω => f (X (n + m) ω) | ℱ n] =ᵐ[P] fun ω => mkvApply (mkvPow κ m) f (X n ω) := by
  have := hX.1
  induction m generalizing f C with
  | zero =>
    have h0 : ∀ x, mkvApply (mkvPow κ 0) f x = f x := fun x => by
      change ∫ y, f y ∂(Kernel.id x) = f x
      rw [Kernel.id_apply, integral_dirac' f x hf.stronglyMeasurable]
    have hm : StronglyMeasurable[ℱ n] (fun ω => f (X (n + 0) ω)) :=
      (hf.comp (hX.2.1 n)).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (ℱ.le n) hm
      (mkv_integrable_of_bound (hf.comp (hX.measurable n)) fun ω => hC _)]
    refine ae_of_all _ fun ω => ?_
    exact (h0 (X n ω)).symm
  | succ m ih =>
    have hPf := mkvApply_measurable (κ := κ) hf
    have hPC := mkvApply_abs_le (κ := κ) hC
    have e1 : P[fun ω => f (X (n + (m + 1)) ω) | ℱ n] =ᵐ[P]
        P[P[fun ω => f (X (n + m + 1) ω) | ℱ (n + m)] | ℱ n] :=
      (condExp_condExp_of_le (ℱ.mono (Nat.le_add_right n m)) (ℱ.le _)).symm
    have e2 : P[P[fun ω => f (X (n + m + 1) ω) | ℱ (n + m)] | ℱ n] =ᵐ[P]
        P[fun ω => mkvApply κ f (X (n + m) ω) | ℱ n] :=
      condExp_congr_ae (mkv_chain_step hX (n + m) hf hC)
    have e3 := ih (f := mkvApply κ f) (C := C) hPf hPC
    have e4 : (fun ω => mkvApply (mkvPow κ m) (mkvApply κ f) (X n ω)) =
        fun ω => mkvApply (mkvPow κ (m + 1)) f (X n ω) := by
      rw [show mkvPow κ (m + 1) = mkvComp (mkvPow κ m) κ from rfl, mkvApply_comp hf hC]
    exact e1.trans (e2.trans (e3.trans (EventuallyEq.of_eq e4)))

/-- The process `M_n = f(X_n) - f(X_0) - ∑_{k<n} (Pf - f)(X_k)`. -/
noncomputable def mkvChainMart (κ : Kernel E E) (f : E → ℝ) (X : ℕ → Ω → E) (n : ℕ) :
    Ω → ℝ :=
  fun ω => f (X n ω) - f (X 0 ω) - ∑ k ∈ Finset.range n, (mkvApply κ f (X k ω) - f (X k ω))

theorem mkvChainMart_succ (f : E → ℝ) (n : ℕ) :
    mkvChainMart κ f X (n + 1) =
      mkvChainMart κ f X n + ((fun ω => f (X (n + 1) ω)) - fun ω => mkvApply κ f (X n ω)) := by
  funext ω
  simp only [mkvChainMart, Finset.sum_range_succ, Pi.add_apply, Pi.sub_apply]
  ring

/-- **Proposition (martingales of a chain).** Let `(X_n)` be a Markov chain with kernel `P` and
let `f` be bounded and measurable. Then
`M_n = f(X_n) - f(X_0) - ∑_{k=0}^{n-1} (Pf - f)(X_k)` is a martingale for `(F_n)`. -/
@[book "prop:mkv-chain-martingale"]
theorem mkv_chain_martingale [IsFiniteMeasure P] (hX : IsMkvChain ℱ P κ X) {f : E → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : IsMart ℱ P (mkvChainMart κ f X) := by
  have := hX.1
  have hPf := mkvApply_measurable (κ := κ) hf
  have hPC := mkvApply_abs_le (κ := κ) hC
  have hfi : ∀ k, Integrable (fun ω => f (X k ω)) P := fun k =>
    mkv_integrable_of_bound (hf.comp (hX.measurable k)) fun ω => hC _
  have hPfi : ∀ k, Integrable (fun ω => mkvApply κ f (X k ω)) P := fun k =>
    mkv_integrable_of_bound (hPf.comp (hX.measurable k)) fun ω => hPC _
  have hMi : ∀ n, Integrable (mkvChainMart κ f X n) P := fun n =>
    ((hfi n).sub (hfi 0)).sub (integrable_finsetSum _ fun k _ => (hPfi k).sub (hfi k))
  have hMm : ∀ n, Measurable[ℱ n] (mkvChainMart κ f X n) := fun n => by
    have hk : ∀ k ≤ n, Measurable[ℱ n] (X k) := fun k hk => (hX.2.1 k).mono (ℱ.mono hk) le_rfl
    refine ((hf.comp (hX.2.1 n)).sub (hf.comp (hk 0 (Nat.zero_le n)))).sub ?_
    exact Finset.measurable_sum _ fun k hk' =>
      (hPf.comp (hk k (Finset.mem_range.1 hk').le)).sub (hf.comp (hk k (Finset.mem_range.1 hk').le))
  refine ⟨hMm, hMi, fun n => ?_⟩
  rw [mkvChainMart_succ]
  have e1 := condExp_add (hMi n) ((hfi (n + 1)).sub (hPfi n)) (ℱ n)
  have e2 := condExp_sub (hfi (n + 1)) (hPfi n) (ℱ n)
  have e3 : P[mkvChainMart κ f X n | ℱ n] = mkvChainMart κ f X n :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hMm n).stronglyMeasurable (hMi n)
  have e4 : P[fun ω => mkvApply κ f (X n ω) | ℱ n] = fun ω => mkvApply κ f (X n ω) :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hPf.comp (hX.2.1 n)).stronglyMeasurable (hPfi n)
  have e5 := mkv_chain_step hX n hf hC
  rw [e3] at e1
  rw [e4] at e2
  filter_upwards [e1, e2, e5] with ω h1 h2 h5
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h5, sub_self, add_zero]

end Chain

end Kernels

section Canonical

variable {E : Type*} [MeasurableSpace E]

/-- The nested integral `∫_{B_1} P(x_0, dx_1) ⋯ ∫_{B_n} P(x_{n-1}, dx_n) g(x_n)`, seen as a
function of `x_0`. -/
noncomputable def mkvNest (κ : Kernel E E) (B : ℕ → Set E) : ℕ → (E → ℝ≥0∞) → E → ℝ≥0∞
  | 0, g => g
  | n + 1, g => mkvNest κ B n (fun x => ∫⁻ y in B (n + 1), g y ∂κ x)

/-- The right side of `eq:mkv-fdd`:
`∫_{B_0} μ(dx_0) ∫_{B_1} P(x_0, dx_1) ⋯ ∫_{B_n} P(x_{n-1}, dx_n)`. -/
noncomputable def mkvFdd (κ : Kernel E E) (μ : Measure E) (B : ℕ → Set E) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in B 0, mkvNest κ B n 1 x ∂μ

/-- **Definition (canonical chain).** Let `P` be a Markov kernel on `E` and `μ` a law on `E`.
On `Ω = E^ℕ` let `X_n(ω) = ω_n` be the coordinates and `F_n = σ(X_0, …, X_n)`. A probability
`P_μ` on `E^ℕ` is the law of the canonical chain with kernel `P` and initial law `μ` if
`P_μ(X_0 ∈ B_0, …, X_n ∈ B_n) = ∫_{B_0} μ(dx_0) ∫_{B_1} P(x_0, dx_1) ⋯ ∫_{B_n} P(x_{n-1}, dx_n)`
for all `n` and all `B_0, …, B_n ∈ ℰ`. One writes `P_x = P_{δ_x}`.

In Lean the filtration `F_n` is `Filtration.piLE`; `mkv_canonical_chain` shows that the
coordinates are a Markov chain with kernel `P` and initial law `μ` under `P_μ`. -/
@[book "def:mkv-canonical"]
def IsMkvCanonical (κ : Kernel E E) (μ : Measure E) (Q : Measure (ℕ → E)) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ n (B : ℕ → Set E), (∀ i, MeasurableSet (B i)) →
    Q {ω | ∀ i ≤ n, ω i ∈ B i} = mkvFdd κ μ B n

/-- The kernel of step `n` of a chain with kernel `P`, seen as a kernel from the past
`(x_0, …, x_n)`: it only looks at `x_n`. -/
noncomputable def mkvPathKernel (κ : Kernel E E) (n : ℕ) : Kernel (Π _ : Finset.Iic n, E) E :=
  κ.comap (fun x => x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance mkvPathKernel.isMarkovKernel (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (mkvPathKernel κ n) := by
  unfold mkvPathKernel
  infer_instance

/-- The box `B_0 × ⋯ × B_n` in `E^{\{0, …, n\}}`. -/
def mkvBoxFin (B : ℕ → Set E) (n : ℕ) : Set (Π _ : Finset.Iic n, E) :=
  Set.univ.pi fun i => B i.1

theorem mkv_box_step_gen {Q : Measure (ℕ → E)} [IsFiniteMeasure Q]
    {κs : ∀ n, Kernel (Π _ : Finset.Iic n, E) E} [∀ n, IsMarkovKernel (κs n)] (n : ℕ)
    (hstep : Q.map (fun ω => (frestrictLe n ω, ω (n + 1))) = Q.map (frestrictLe n) ⊗ₘ κs n)
    {B : ℕ → Set E} (hB : ∀ i, MeasurableSet (B i)) {h : (Π _ : Finset.Iic n, E) × E → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ ω in {ω | ∀ i ≤ n + 1, ω i ∈ B i}, h (frestrictLe n ω, ω (n + 1)) ∂Q =
      ∫⁻ ω in {ω | ∀ i ≤ n, ω i ∈ B i}, ∫⁻ y in B (n + 1), h (frestrictLe n ω, y)
        ∂κs n (frestrictLe n ω) ∂Q := by
  have hSm : MeasurableSet (mkvBoxFin B n) := MeasurableSet.univ_pi fun i => hB i.1
  have hφ : Measurable fun ω : ℕ → E => (frestrictLe n ω, ω (n + 1)) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have e1 : {ω : ℕ → E | ∀ i ≤ n + 1, ω i ∈ B i} =
      (fun ω : ℕ → E => (frestrictLe n ω, ω (n + 1))) ⁻¹' (mkvBoxFin B n ×ˢ B (n + 1)) := by
    ext ω
    constructor
    · intro h
      exact ⟨fun i _ => h i.1 ((Finset.mem_Iic.1 i.2).trans (Nat.le_succ n)), h (n + 1) le_rfl⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact h1 ⟨i, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 hi)⟩ (Set.mem_univ _)
      · exact h2
  have e2 : {ω : ℕ → E | ∀ i ≤ n, ω i ∈ B i} = frestrictLe n ⁻¹' mkvBoxFin B n := by
    ext ω
    constructor
    · intro h i _
      exact h i.1 (Finset.mem_Iic.1 i.2)
    · intro h i hi
      exact h ⟨i, Finset.mem_Iic.2 hi⟩ (Set.mem_univ _)
  rw [e1, e2]
  calc ∫⁻ ω in (fun ω : ℕ → E => (frestrictLe n ω, ω (n + 1))) ⁻¹' (mkvBoxFin B n ×ˢ B (n + 1)),
        h (frestrictLe n ω, ω (n + 1)) ∂Q
      = ∫⁻ p in mkvBoxFin B n ×ˢ B (n + 1), h p
          ∂(Q.map fun ω => (frestrictLe n ω, ω (n + 1))) :=
        (setLIntegral_map (f := h) (hSm.prod (hB _)) hh hφ).symm
    _ = ∫⁻ p in mkvBoxFin B n ×ˢ B (n + 1), h p ∂(Q.map (frestrictLe n) ⊗ₘ κs n) := by
        rw [hstep]
    _ = ∫⁻ x in mkvBoxFin B n, ∫⁻ y in B (n + 1), h (x, y) ∂κs n x ∂(Q.map (frestrictLe n)) :=
        Measure.setLIntegral_compProd (f := h) hh hSm (hB _)
    _ = ∫⁻ ω in frestrictLe n ⁻¹' mkvBoxFin B n, ∫⁻ y in B (n + 1), h (frestrictLe n ω, y)
          ∂κs n (frestrictLe n ω) ∂Q :=
        setLIntegral_map (f := fun x => ∫⁻ y in B (n + 1), h (x, y) ∂κs n x) hSm
          (Measurable.setLIntegral_kernel_prod_right (f := fun x y => h (x, y)) hh (hB _))
          (measurable_frestrictLe n)

theorem mkv_box_step {Q : Measure (ℕ → E)} [IsFiniteMeasure Q]
    {κs : ∀ n, Kernel (Π _ : Finset.Iic n, E) E} [∀ n, IsMarkovKernel (κs n)] (n : ℕ)
    (hstep : Q.map (fun ω => (frestrictLe n ω, ω (n + 1))) = Q.map (frestrictLe n) ⊗ₘ κs n)
    {B : ℕ → Set E} (hB : ∀ i, MeasurableSet (B i)) {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω in {ω | ∀ i ≤ n + 1, ω i ∈ B i}, h (ω (n + 1)) ∂Q =
      ∫⁻ ω in {ω | ∀ i ≤ n, ω i ∈ B i}, ∫⁻ y in B (n + 1), h y ∂κs n (frestrictLe n ω) ∂Q :=
  mkv_box_step_gen (h := fun p => h p.2) n hstep hB (hh.comp measurable_snd)

/-- A measure on `E^ℕ` whose law of `X_0` is `μ` and whose steps follow the kernel `P`
satisfies `eq:mkv-fdd`, with a function of the last point. -/
theorem mkv_fdd_of_steps {Q : Measure (ℕ → E)} [IsFiniteMeasure Q] (κ : Kernel E E)
    [IsMarkovKernel κ] {μ : Measure E} (h0 : Q.map (fun ω => ω 0) = μ)
    (hstep : ∀ n, Q.map (fun ω => (frestrictLe n ω, ω (n + 1))) =
      Q.map (frestrictLe n) ⊗ₘ mkvPathKernel κ n)
    {B : ℕ → Set E} (hB : ∀ i, MeasurableSet (B i)) (n : ℕ) :
    ∀ h : E → ℝ≥0∞, Measurable h →
      ∫⁻ ω in {ω | ∀ i ≤ n, ω i ∈ B i}, h (ω n) ∂Q = ∫⁻ x in B 0, mkvNest κ B n h x ∂μ := by
  induction n with
  | zero =>
    intro h hh
    have e : {ω : ℕ → E | ∀ i ≤ 0, ω i ∈ B i} = (fun ω => ω 0) ⁻¹' B 0 := by
      ext ω
      constructor
      · intro hω
        exact hω 0 le_rfl
      · intro hω i hi
        obtain rfl := Nat.le_zero.1 hi
        exact hω
    rw [e, ← h0]
    exact (setLIntegral_map (μ := Q) (f := h) (g := fun ω : ℕ → E => ω 0) (hB 0) hh
      (measurable_pi_apply 0)).symm
  | succ n ih =>
    intro h hh
    rw [mkv_box_step n (hstep n) hB hh]
    exact ih (fun x => ∫⁻ y in B (n + 1), h y ∂κ x) (hh.setLIntegral_kernel (hB (n + 1)))

/-- Two probabilities on `E^ℕ` that agree on the boxes `{X_0 ∈ B_0, …, X_n ∈ B_n}` are equal. -/
theorem mkv_eq_of_boxes {Q Q' : Measure (ℕ → E)} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q']
    (h : ∀ n (B : ℕ → Set E), (∀ i, MeasurableSet (B i)) →
      Q {ω | ∀ i ≤ n, ω i ∈ B i} = Q' {ω | ∀ i ≤ n, ω i ∈ B i}) : Q = Q' := by
  classical
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ)) ?_ (by rw [measure_univ, measure_univ])
  rintro S ⟨s, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Set E, ∀ i, B i = if i ∈ s then t i else univ :=
    ⟨_, fun _ => rfl⟩
  have hB : ∀ i, MeasurableSet (B i) := fun i => by
    rw [hBdef]
    split_ifs
    · exact ht' i
    · exact MeasurableSet.univ
  have hS : (s : Set ℕ).pi t = {ω : ℕ → E | ∀ i ≤ s.sup id, ω i ∈ B i} := by
    ext ω
    constructor
    · intro h i _
      rw [hBdef]
      split_ifs with hi
      · exact h i (Finset.mem_coe.2 hi)
      · exact Set.mem_univ _
    · intro h i hi
      have hi' : i ∈ s := Finset.mem_coe.1 hi
      have := h i (Finset.le_sup (f := id) hi')
      rw [hBdef] at this
      simpa only [hi', ↓reduceIte] using this
  rw [hS, h _ B hB]

theorem mkv_canonical_unique {κ : Kernel E E} {μ : Measure E} {Q Q' : Measure (ℕ → E)}
    (hQ : IsMkvCanonical κ μ Q) (hQ' : IsMkvCanonical κ μ Q') : Q = Q' := by
  have := hQ.1
  have := hQ'.1
  exact mkv_eq_of_boxes fun n B hB => by rw [hQ.2 n B hB, hQ'.2 n B hB]

theorem mkv_trajMeasure_zero (κs : ∀ n, Kernel (Π _ : Finset.Iic n, E) E)
    [∀ n, IsMarkovKernel (κs n)] (μ : Measure E) [IsProbabilityMeasure μ] :
    (Kernel.trajMeasure (X := fun _ => E) μ κs).map (fun ω => ω 0) = μ := by
  have hfr : (fun ω : ℕ → E => ω 0) =
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)) ∘ frestrictLe 0 := by
    funext ω
    rfl
  have h1 : (Kernel.trajMeasure (X := fun _ => E) μ κs).map (frestrictLe 0) =
      μ.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  calc (Kernel.trajMeasure (X := fun _ => E) μ κs).map (fun ω => ω 0)
      = (Kernel.trajMeasure (X := fun _ => E) μ κs).map
          ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)) ∘ frestrictLe 0) := by
        rw [hfr]
    _ = ((Kernel.trajMeasure (X := fun _ => E) μ κs).map (frestrictLe 0)).map
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)) :=
        (Measure.map_map (MeasurableEquiv.measurable _) (measurable_frestrictLe 0)).symm
    _ = μ := by rw [h1, MeasurableEquiv.map_map_symm]

/-- Append a point to a path `(x_0, …, x_n)`. -/
def mkvSnoc (n : ℕ) (p : (Π _ : Finset.Iic n, E) × E) : Π _ : Finset.Iic (n + 1), E :=
  fun i => if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.2 h⟩ else p.2

theorem measurable_mkvSnoc (n : ℕ) : Measurable (mkvSnoc (E := E) n) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i.1 ≤ n
  · simp only [mkvSnoc, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [mkvSnoc, h, ↓reduceDIte]
    exact measurable_snd

omit [MeasurableSpace E] in
theorem mkv_frestrictLe_succ (n : ℕ) :
    (frestrictLe (n + 1) : (ℕ → E) → Π _ : Finset.Iic (n + 1), E) =
      mkvSnoc n ∘ fun ω => (frestrictLe n ω, ω (n + 1)) := by
  funext ω i
  obtain ⟨i, hi⟩ := i
  by_cases h : i ≤ n
  · simp only [Function.comp_apply, mkvSnoc, h, ↓reduceDIte, frestrictLe_apply]
  · have hi' : i = n + 1 := by
      have := Finset.mem_Iic.1 hi
      omega
    subst hi'
    simp only [Function.comp_apply, mkvSnoc, h, ↓reduceDIte, frestrictLe_apply]

/-- The nested integral `∫_{B_1} P_0(x_0, dx_1) ⋯ ∫_{B_n} P_{n-1}(x_0, …, x_{n-1}, dx_n)
g(x_0, …, x_n)` for kernels that depend on the past, seen as a function of the path `(x_0)`. -/
noncomputable def mkvNestPast (κs : ∀ n : ℕ, Kernel (Π _ : Finset.Iic n, E) E) (B : ℕ → Set E) :
    (n : ℕ) → ((Π _ : Finset.Iic n, E) → ℝ≥0∞) → (Π _ : Finset.Iic 0, E) → ℝ≥0∞
  | 0, g => g
  | n + 1, g => mkvNestPast κs B n (fun x => ∫⁻ y in B (n + 1), g (mkvSnoc n (x, y)) ∂κs n x)

/-- The right side of `eq:mkv-fdd` for kernels that depend on the past:
`∫_{B_0} μ(dx_0) ∫_{B_1} P_0(x_0, dx_1) ⋯ ∫_{B_n} P_{n-1}(x_0, …, x_{n-1}, dx_n)`. -/
noncomputable def mkvFddPast (κs : ∀ n : ℕ, Kernel (Π _ : Finset.Iic n, E) E) (μ : Measure E)
    (B : ℕ → Set E) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in B 0, mkvNestPast κs B n 1 (fun _ => x) ∂μ

/-- A measure on `E^ℕ` whose law of `X_0` is `μ` and whose steps follow the kernels `P_n`
satisfies `eq:mkv-fdd` with these kernels, with a function of the path. -/
theorem mkv_fdd_of_steps_past {Q : Measure (ℕ → E)} [IsFiniteMeasure Q]
    {κs : ∀ n : ℕ, Kernel (Π _ : Finset.Iic n, E) E} [∀ n, IsMarkovKernel (κs n)] {μ : Measure E}
    (h0 : Q.map (fun ω => ω 0) = μ)
    (hstep : ∀ n, Q.map (fun ω => (frestrictLe n ω, ω (n + 1))) = Q.map (frestrictLe n) ⊗ₘ κs n)
    {B : ℕ → Set E} (hB : ∀ i, MeasurableSet (B i)) (n : ℕ) :
    ∀ h : (Π _ : Finset.Iic n, E) → ℝ≥0∞, Measurable h →
      ∫⁻ ω in {ω | ∀ i ≤ n, ω i ∈ B i}, h (frestrictLe n ω) ∂Q =
        ∫⁻ x in B 0, mkvNestPast κs B n h (fun _ => x) ∂μ := by
  induction n with
  | zero =>
    intro h hh
    have e : {ω : ℕ → E | ∀ i ≤ 0, ω i ∈ B i} = (fun ω => ω 0) ⁻¹' B 0 := by
      ext ω
      constructor
      · intro hω
        exact hω 0 le_rfl
      · intro hω i hi
        obtain rfl := Nat.le_zero.1 hi
        exact hω
    have hfr : ∀ ω : ℕ → E, h (frestrictLe 0 ω) = h (fun _ => ω 0) := fun ω => by
      congr 1
      funext i
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := Nat.le_zero.1 (Finset.mem_Iic.1 hi)
      rfl
    have hc : Measurable fun x : E => h (fun _ => x) :=
      hh.comp (measurable_pi_iff.2 fun _ => measurable_id)
    rw [lintegral_congr fun ω => hfr ω, e, ← h0]
    exact (setLIntegral_map (μ := Q) (f := fun x => h (fun _ => x))
      (g := fun ω : ℕ → E => ω 0) (hB 0) hc (measurable_pi_apply 0)).symm
  | succ n ih =>
    intro h hh
    have e : ∀ ω : ℕ → E,
        h (frestrictLe (n + 1) ω) = (h ∘ mkvSnoc n) (frestrictLe n ω, ω (n + 1)) := fun ω =>
      congrArg h (congrFun (mkv_frestrictLe_succ n) ω)
    have hm : Measurable (h ∘ mkvSnoc n) := hh.comp (measurable_mkvSnoc n)
    calc ∫⁻ ω in {ω | ∀ i ≤ n + 1, ω i ∈ B i}, h (frestrictLe (n + 1) ω) ∂Q
        = ∫⁻ ω in {ω | ∀ i ≤ n + 1, ω i ∈ B i}, (h ∘ mkvSnoc n) (frestrictLe n ω, ω (n + 1))
            ∂Q :=
          lintegral_congr fun ω => e ω
      _ = ∫⁻ ω in {ω | ∀ i ≤ n, ω i ∈ B i}, ∫⁻ y in B (n + 1),
            (h ∘ mkvSnoc n) (frestrictLe n ω, y) ∂κs n (frestrictLe n ω) ∂Q :=
          mkv_box_step_gen n (hstep n) hB hm
      _ = ∫⁻ x in B 0, mkvNestPast κs B (n + 1) h (fun _ => x) ∂μ :=
          ih (fun x => ∫⁻ y in B (n + 1), (h ∘ mkvSnoc n) (x, y) ∂κs n x)
            (Measurable.setLIntegral_kernel_prod_right (f := fun x y => (h ∘ mkvSnoc n) (x, y)) hm
              (hB (n + 1)))

/-- A finite measure on `E^ℕ` is fixed by its laws of `(X_0, …, X_n)`. -/
theorem mkv_eq_of_frestrictLe {Q Q' : Measure (ℕ → E)} [IsFiniteMeasure Q]
    (h : ∀ n, Q.map (frestrictLe n) = Q'.map (frestrictLe n)) : Q = Q' := by
  have hP : IsProjectiveMeasureFamily (fun I : Finset ℕ => Q.map I.restrict) := by
    intro I J hJI
    dsimp only
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I)]
    rfl
  have hQ : IsProjectiveLimit Q (fun I : Finset ℕ => Q.map I.restrict) := fun I => rfl
  have hQ' : IsProjectiveLimit Q' (fun I : Finset ℕ => Q.map I.restrict) :=
    (isProjectiveLimit_nat_iff hP Q').2 fun n => (h n).symm
  exact hQ.unique hQ'

theorem mkv_eq_of_steps {κs : ∀ n, Kernel (Π _ : Finset.Iic n, E) E}
    [∀ n, IsMarkovKernel (κs n)] {Q Q' : Measure (ℕ → E)} [IsFiniteMeasure Q]
    (h0 : Q.map (fun ω => ω 0) = Q'.map (fun ω => ω 0))
    (hs : ∀ n, Q.map (fun ω => (frestrictLe n ω, ω (n + 1))) = Q.map (frestrictLe n) ⊗ₘ κs n)
    (hs' : ∀ n, Q'.map (fun ω => (frestrictLe n ω, ω (n + 1))) =
      Q'.map (frestrictLe n) ⊗ₘ κs n) : Q = Q' := by
  refine mkv_eq_of_frestrictLe fun n => ?_
  induction n with
  | zero =>
    have hfr : (frestrictLe 0 : (ℕ → E) → Π _ : Finset.Iic 0, E) =
        (fun x _ => x) ∘ fun ω : ℕ → E => ω 0 := by
      funext ω i
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := Nat.le_zero.1 (Finset.mem_Iic.1 hi)
      rfl
    have hc : Measurable (fun (x : E) (_ : Finset.Iic 0) => x) :=
      measurable_pi_iff.2 fun _ => measurable_id
    rw [hfr, ← Measure.map_map hc (measurable_pi_apply 0),
      ← Measure.map_map hc (measurable_pi_apply 0), h0]
  | succ n ih =>
    have hφ : Measurable fun ω : ℕ → E => (frestrictLe n ω, ω (n + 1)) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    rw [mkv_frestrictLe_succ n, ← Measure.map_map (measurable_mkvSnoc n) hφ,
      ← Measure.map_map (measurable_mkvSnoc n) hφ, hs n, hs' n, ih]

theorem mkv_trajMeasure_canonical (κ : Kernel E E) [IsMarkovKernel κ] (μ : Measure E)
    [IsProbabilityMeasure μ] :
    IsMkvCanonical κ μ (Kernel.trajMeasure (X := fun _ => E) μ (mkvPathKernel κ)) := by
  refine ⟨inferInstance, fun n B hB => ?_⟩
  have h : ∫⁻ _ in {ω : ℕ → E | ∀ i ≤ n, ω i ∈ B i}, 1
      ∂(Kernel.trajMeasure (X := fun _ => E) μ (mkvPathKernel κ)) = mkvFdd κ μ B n :=
    mkv_fdd_of_steps κ (mkv_trajMeasure_zero _ μ)
      (fun n => Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm) hB n 1
      measurable_const
  rw [setLIntegral_one] at h
  exact h

/-- **Theorem (Ionescu-Tulcea).** Let `P` be a Markov kernel on `E` and `μ` a law on `E`. There
is exactly one probability `P_μ` on `E^ℕ` that satisfies `eq:mkv-fdd`. The form with kernels
that depend on the whole past is `mkv_ionescu_tulcea_past`. -/
@[book "thm:mkv-ionescu-tulcea"]
theorem mkv_ionescu_tulcea (κ : Kernel E E) [IsMarkovKernel κ] (μ : Measure E)
    [IsProbabilityMeasure μ] : ∃! Q : Measure (ℕ → E), IsMkvCanonical κ μ Q :=
  ⟨_, mkv_trajMeasure_canonical κ μ,
    fun _ hQ' => mkv_canonical_unique hQ' (mkv_trajMeasure_canonical κ μ)⟩

/-- **Theorem (Ionescu-Tulcea).** The form with kernels that depend on the past: let `μ` be a
law on `E` and, for each `n`, let `P_n` be a probability kernel from `E^{n+1}` to `E`. There is
exactly one probability on `E^ℕ` under which
`P(X_0 ∈ B_0, …, X_n ∈ B_n) = ∫_{B_0} μ(dx_0) ∫_{B_1} P_0(x_0, dx_1) ⋯
∫_{B_n} P_{n-1}(x_0, …, x_{n-1}, dx_n)`
for all `n` and all `B_0, …, B_n ∈ ℰ`.

In Lean: `E^{n+1}` is `Π _ : Finset.Iic n, E`, the path `(x_0, …, x_n)`, and the right side is
`mkvFddPast`. The same law is fixed by its steps in `mkv_ionescu_tulcea_steps`. -/
@[book "thm:mkv-ionescu-tulcea"]
theorem mkv_ionescu_tulcea_past (κs : ∀ n : ℕ, Kernel (Π _ : Finset.Iic n, E) E)
    [∀ n, IsMarkovKernel (κs n)] (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃! Q : Measure (ℕ → E), IsProbabilityMeasure Q ∧ ∀ n (B : ℕ → Set E),
      (∀ i, MeasurableSet (B i)) → Q {ω | ∀ i ≤ n, ω i ∈ B i} = mkvFddPast κs μ B n := by
  have hT : ∀ n (B : ℕ → Set E), (∀ i, MeasurableSet (B i)) →
      Kernel.trajMeasure (X := fun _ => E) μ κs {ω | ∀ i ≤ n, ω i ∈ B i} =
        mkvFddPast κs μ B n := fun n B hB => by
    have h := mkv_fdd_of_steps_past (mkv_trajMeasure_zero κs μ)
      (fun n => Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm) hB n 1
      measurable_const
    simp only [Pi.one_apply, setLIntegral_one] at h
    exact h
  refine ⟨Kernel.trajMeasure (X := fun _ => E) μ κs, ⟨inferInstance, hT⟩, ?_⟩
  rintro Q' ⟨hQ'1, hQ'⟩
  have := hQ'1
  exact mkv_eq_of_boxes fun n B hB => by rw [hQ' n B hB, hT n B hB]

/-- The law of `thm:mkv-ionescu-tulcea` with kernels that depend on the past is also the only
probability on `E^ℕ` under which `X_0` has law `μ` and the law of `(X_0, …, X_n, X_{n+1})` is the
law of `(X_0, …, X_n)` followed by the kernel `P_n`. -/
theorem mkv_ionescu_tulcea_steps (κs : ∀ n, Kernel (Π _ : Finset.Iic n, E) E)
    [∀ n, IsMarkovKernel (κs n)] (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃! Q : Measure (ℕ → E), IsProbabilityMeasure Q ∧ Q.map (fun ω => ω 0) = μ ∧
      ∀ n, Q.map (fun ω => (frestrictLe n ω, ω (n + 1))) = Q.map (frestrictLe n) ⊗ₘ κs n := by
  refine ⟨Kernel.trajMeasure (X := fun _ => E) μ κs, ⟨inferInstance, mkv_trajMeasure_zero κs μ,
    fun n => Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm⟩, ?_⟩
  rintro Q' ⟨hQ'1, hQ'0, hQ's⟩
  refine mkv_eq_of_steps (κs := κs) ?_ hQ's
    (fun n => Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm)
  rw [hQ'0, mkv_trajMeasure_zero κs μ]

/-- Under a measure whose steps follow the kernel `P`, the coordinates are a Markov chain with
kernel `P` for the filtration `F_n = σ(X_0, …, X_n)`. -/
theorem mkv_steps_chain (κ : Kernel E E) [IsMarkovKernel κ] {Q : Measure (ℕ → E)}
    [IsFiniteMeasure Q]
    (hstep : ∀ n, Q.map (fun ω => (frestrictLe n ω, ω (n + 1))) =
      Q.map (frestrictLe n) ⊗ₘ mkvPathKernel κ n) :
    IsMkvChain (Filtration.piLE (X := fun _ : ℕ => E)) Q κ (fun n ω => ω n) := by
  have hXn : ∀ n, Measurable[Filtration.piLE (X := fun _ : ℕ => E) n] (fun ω : ℕ → E => ω n) :=
    fun n => by
      rw [Filtration.piLE_eq_comap_frestrictLe]
      exact (measurable_pi_apply (⟨n, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic n)).comp
        (comap_measurable (frestrictLe n))
  refine ⟨inferInstance, hXn, fun n B hB => ?_⟩
  have hX1 : Measurable fun ω : ℕ → E => ω (n + 1) := measurable_pi_apply _
  have hpre : MeasurableSet ((fun ω : ℕ → E => ω (n + 1)) ⁻¹' B) := hX1 hB
  have hint : Integrable (((fun ω : ℕ → E => ω (n + 1)) ⁻¹' B).indicator fun _ => (1 : ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator hpre
  have hgm : Measurable[Filtration.piLE (X := fun _ : ℕ => E) n]
      (fun ω : ℕ → E => (κ (ω n)).real B) :=
    (κ.measurable_coe hB).ennreal_toReal.comp (hXn n)
  have hgb : ∀ ω : ℕ → E, |(κ (ω n)).real B| ≤ 1 := fun ω =>
    (abs_of_nonneg measureReal_nonneg).le.trans measureReal_le_one
  have hgi : Integrable (fun ω : ℕ → E => (κ (ω n)).real B) Q :=
    mkv_integrable_of_bound (hgm.mono (Filtration.le _ n) le_rfl) hgb
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ n) hint
    (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_)
    hgm.stronglyMeasurable.aestronglyMeasurable).symm
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  have hφ : Measurable fun ω : ℕ → E => (frestrictLe n ω, ω (n + 1)) :=
    (measurable_frestrictLe n).prodMk hX1
  calc ∫ ω in frestrictLe n ⁻¹' A, (κ (ω n)).real B ∂Q
      = (∫⁻ ω in frestrictLe n ⁻¹' A, κ (ω n) B ∂Q).toReal :=
        integral_toReal ((κ.measurable_coe hB).comp (measurable_pi_apply n)).aemeasurable
          (ae_of_all _ fun ω => measure_lt_top _ _)
    _ = (∫⁻ x in A, mkvPathKernel κ n x B ∂(Q.map (frestrictLe n))).toReal := by
        rw [setLIntegral_map (f := fun x => mkvPathKernel κ n x B) hA
          ((mkvPathKernel κ n).measurable_coe hB) (measurable_frestrictLe n)]
        rfl
    _ = ((Q.map (frestrictLe n) ⊗ₘ mkvPathKernel κ n) (A ×ˢ B)).toReal := by
        rw [Measure.compProd_apply_prod hA hB]
    _ = (Q ((fun ω : ℕ → E => (frestrictLe n ω, ω (n + 1))) ⁻¹' (A ×ˢ B))).toReal := by
        rw [← hstep n, Measure.map_apply hφ (hA.prod hB)]
    _ = Q.real ((fun ω : ℕ → E => ω (n + 1)) ⁻¹' B ∩ frestrictLe n ⁻¹' A) := by
        change (Q (frestrictLe n ⁻¹' A ∩ (fun ω : ℕ → E => ω (n + 1)) ⁻¹' B)).toReal = _
        rw [measureReal_def, Set.inter_comm]
    _ = ∫ ω in frestrictLe n ⁻¹' A,
          ((fun ω : ℕ → E => ω (n + 1)) ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂Q := by
        rw [integral_indicator_const _ hpre, smul_eq_mul, mul_one,
          measureReal_restrict_apply hpre]

/-- Under `P_μ` the coordinates of `E^ℕ` are a Markov chain with kernel `P` for the filtration
`F_n = σ(X_0, …, X_n)`, with initial law `μ`. -/
theorem mkv_canonical_chain {κ : Kernel E E} [IsMarkovKernel κ] {μ : Measure E}
    [IsProbabilityMeasure μ] {Q : Measure (ℕ → E)} (hQ : IsMkvCanonical κ μ Q) :
    IsMkvChain (Filtration.piLE (X := fun _ : ℕ => E)) Q κ (fun n ω => ω n) ∧
      mkvInitLaw Q (fun n ω => ω n) = μ := by
  obtain rfl := mkv_canonical_unique hQ (mkv_trajMeasure_canonical κ μ)
  exact ⟨mkv_steps_chain κ
    (fun n => Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm),
    mkv_trajMeasure_zero _ μ⟩

end Canonical

section Hitting

variable {E : Type*} [MeasurableSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {κ : Kernel E E} {X : ℕ → Ω → E}

open Classical in
/-- The hitting time `H_A = min {n ≥ 0 : X_n ∈ A}` of a set `A`, with `H_A = ∞` when the chain
never enters `A`. -/
noncomputable def mkvHit (X : ℕ → Ω → E) (A : Set E) (ω : Ω) : WithTop ℕ :=
  if h : ∃ n, X n ω ∈ A then WithTop.some (Nat.find h) else ⊤

omit [MeasurableSpace E] in
theorem mkvHit_eq_iff (A : Set E) (ω : Ω) (k : ℕ) :
    mkvHit X A ω = WithTop.some k ↔ X k ω ∈ A ∧ ∀ j < k, X j ω ∉ A := by
  classical
  unfold mkvHit
  split_ifs with h
  · rw [WithTop.coe_eq_coe, Nat.find_eq_iff]
  · exact ⟨fun h' => absurd h' WithTop.top_ne_coe, fun hk => absurd ⟨k, hk.1⟩ h⟩

omit [MeasurableSpace E] in
theorem mkvHit_not_mem {A : Set E} {ω : Ω} {k : ℕ} (hk : WithTop.some k < mkvHit X A ω) :
    X k ω ∉ A := by
  classical
  intro hA
  have h : ∃ n, X n ω ∈ A := ⟨k, hA⟩
  have hle : mkvHit X A ω ≤ WithTop.some k := by
    unfold mkvHit
    simp only [h, ↓reduceDIte]
    exact WithTop.coe_le_coe.2 (Nat.find_min' _ hA)
  exact absurd hk (not_lt.2 hle)

theorem mkvHit_isStoppingTime (hX : ∀ n, Measurable[ℱ n] (X n)) {A : Set E}
    (hA : MeasurableSet A) : IsMartStoppingTime ℱ (mkvHit X A) := by
  intro k
  have e : {ω | mkvHit X A ω = WithTop.some k} =
      X k ⁻¹' A ∩ ⋂ j ∈ Finset.range k, (X j ⁻¹' A)ᶜ := by
    ext ω
    rw [Set.mem_inter_iff, Set.mem_iInter₂]
    exact (mkvHit_eq_iff A ω k).trans (and_congr Iff.rfl
      ⟨fun h j hj => h j (Finset.mem_range.1 hj), fun h j hj => h j (Finset.mem_range.2 hj)⟩)
  rw [e]
  refine (hX k hA).inter (Finset.measurableSet_biInter _ fun j hj => ?_)
  exact ((hX j).mono (ℱ.mono (Finset.mem_range.1 hj).le) le_rfl hA).compl

theorem mkv_stopped_eq {A : Set E} {f : E → ℝ} (hPf : ∀ y ∉ A, mkvApply κ f y = f y) (n : ℕ) :
    stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A) n =
      (fun ω => f (X 0 ω)) + stoppedProcess (mkvChainMart κ f X) (mkvHit X A) n := by
  funext ω
  obtain ⟨m, hm⟩ : ∃ m : ℕ, WithTop.some m = min (WithTop.some n) (mkvHit X A ω) :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  have hlt : ∀ k < m, X k ω ∉ A := fun k hk =>
    mkvHit_not_mem (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hk) (hm.trans_le (min_le_right _ _)))
  rw [martStoppedProcess_apply, martStoppedProcess_apply, Pi.add_apply,
    martStoppedValue_of_eq (τ := fun ω => min (WithTop.some n) (mkvHit X A ω)) _ hm.symm,
    martStoppedValue_of_eq (τ := fun ω => min (WithTop.some n) (mkvHit X A ω)) _ hm.symm]
  simp only [mkvChainMart]
  rw [Finset.sum_eq_zero fun k hk => by rw [hPf _ (hlt k (Finset.mem_range.1 hk)), sub_self]]
  ring

/-- **Proposition (harmonic functions and hitting).** Let `A ∈ ℰ`, let
`H_A = min {n ≥ 0 : X_n ∈ A}`, and let `f` be bounded and measurable with `Pf = f` on `E ∖ A`.
Then `f(X_{n ∧ H_A})` is a martingale under each `P_x`, and if `P_x(H_A < ∞) = 1` then
`f(x) = E_x[f(X_{H_A})]`.

In Lean the statement is proved for any Markov chain: the stopped process is a martingale for
every initial law, and the formula holds when the initial law is `δ_x`. The form for the
canonical chain under `P_x` is `mkv_harmonic_hitting_canonical`. -/
@[book "prop:mkv-harmonic-hitting"]
theorem mkv_harmonic_hitting [IsProbabilityMeasure P] (hX : IsMkvChain ℱ P κ X) {A : Set E}
    (hA : MeasurableSet A) {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hPf : ∀ y ∉ A, mkvApply κ f y = f y) :
    IsMart ℱ P (stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A)) ∧
    ∀ x : E, mkvInitLaw P X = Measure.dirac x → (∀ᵐ ω ∂P, mkvHit X A ω < ⊤) →
      f x = ∫ ω, stoppedValue (fun k ω => f (X k ω)) (mkvHit X A) ω ∂P := by
  have := hX.1
  have hτ := mkvHit_isStoppingTime hX.2.1 hA
  have hS : IsMart ℱ P (stoppedProcess (mkvChainMart κ f X) (mkvHit X A)) :=
    ((mart_stopped hτ).2.2.1 (mkv_chain_martingale hX hf hC)).1
  have hY : Measurable[ℱ 0] (fun ω => f (X 0 ω)) := hf.comp (hX.2.1 0)
  have hYi : Integrable (fun ω => f (X 0 ω)) P :=
    mkv_integrable_of_bound (hf.comp (hX.measurable 0)) fun ω => hC _
  have hmart : IsMart ℱ P (stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A)) := by
    have e : stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A) =
        fun n => (fun ω => f (X 0 ω)) + stoppedProcess (mkvChainMart κ f X) (mkvHit X A) n :=
      funext fun n => mkv_stopped_eq hPf n
    rw [e]
    exact hS.const_add hY hYi
  refine ⟨hmart, fun x hx hfin => ?_⟩
  have h0 : ∀ ω, stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A) 0 ω = f (X 0 ω) :=
    fun ω => by
      have hle : WithTop.some 0 ≤ mkvHit X A ω := by
        unfold mkvHit
        split_ifs
        · exact WithTop.coe_le_coe.2 (Nat.zero_le _)
        · exact le_top
      rw [martStoppedProcess_apply,
        martStoppedValue_of_eq (τ := fun ω => min (WithTop.some 0) (mkvHit X A ω)) _
          (min_eq_left hle)]
  have hE0 : ∫ ω, f (X 0 ω) ∂P = f x := by
    rw [← integral_map (hX.measurable 0).aemeasurable hf.aestronglyMeasurable]
    unfold mkvInitLaw at hx
    rw [hx, integral_dirac' f x hf.stronglyMeasurable]
  have hint : ∀ n, ∫ ω, stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A) n ω ∂P = f x := by
    intro n
    rw [hmart.integral_eq n, ← hE0]
    exact integral_congr_ae (ae_of_all _ h0)
  have hlim : ∀ᵐ ω ∂P, Tendsto
      (fun n => stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A) n ω) atTop
      (𝓝 (stoppedValue (fun k ω => f (X k ω)) (mkvHit X A) ω)) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.1 hω.ne
    refine tendsto_atTop_of_eventually_const (i₀ := h) fun n hn => ?_
    have hmin : min (WithTop.some n) (mkvHit X A ω) = WithTop.some h := by
      rw [← hh]
      exact min_eq_right (WithTop.coe_le_coe.2 hn)
    rw [martStoppedProcess_apply,
      martStoppedValue_of_eq (τ := fun ω => min (WithTop.some n) (mkvHit X A ω)) _ hmin,
      martStoppedValue_of_eq (τ := mkvHit X A) _ hh.symm]
  have hFm : ∀ n, AEStronglyMeasurable
      (stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A) n) P := fun n =>
    ((hmart.1 n).mono (ℱ.le n) le_rfl).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ ω ∂P,
      ‖stoppedProcess (fun k ω => f (X k ω)) (mkvHit X A) n ω‖ ≤ C := fun n =>
    ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hC _)
  have hT := tendsto_integral_of_dominated_convergence (fun _ => C) hFm (integrable_const C)
    hbound hlim
  exact tendsto_nhds_unique tendsto_const_nhds ((tendsto_congr hint).1 hT)

/-- **Proposition (harmonic functions and hitting).** The form for the canonical chain: under
`P_x`, `f(X_{n ∧ H_A})` is a martingale, and if `P_x(H_A < ∞) = 1` then
`f(x) = E_x[f(X_{H_A})]`. -/
@[book "prop:mkv-harmonic-hitting"]
theorem mkv_harmonic_hitting_canonical {κ : Kernel E E} [IsMarkovKernel κ] {x : E}
    {Q : Measure (ℕ → E)} (hQ : IsMkvCanonical κ (Measure.dirac x) Q) {A : Set E}
    (hA : MeasurableSet A) {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (hPf : ∀ y ∉ A, mkvApply κ f y = f y) :
    IsMart (Filtration.piLE (X := fun _ : ℕ => E)) Q
        (stoppedProcess (fun k ω => f (ω k)) (mkvHit (fun n ω => ω n) A)) ∧
      ((∀ᵐ ω ∂Q, mkvHit (fun n ω => ω n) A ω < ⊤) →
        f x = ∫ ω, stoppedValue (fun k ω => f (ω k)) (mkvHit (fun n ω => ω n) A) ω ∂Q) := by
  obtain ⟨hch, hinit⟩ := mkv_canonical_chain hQ
  have := hQ.1
  have h := mkv_harmonic_hitting hch hA hf hC hPf
  exact ⟨h.1, h.2 x hinit⟩

end Hitting

end Math3.P3
