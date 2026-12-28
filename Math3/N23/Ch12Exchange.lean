/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Tuple
import Math3.N23.Ch12BestApproximation

/-!
# N23 Chapter 12: The exchange method

The exchange method with one point, and the theorem on its convergence. The space `K` with its order
is given by a map `γ` from a real interval `I`, as in the file on best approximations. For
`K = [a, b]` use `isOrdered_Icc`.

The proof has the steps of the book. Steps 2 and 3 are one compactness argument here. It runs over
the points together with their weights and needs no determinants
(`IsHaarSpace.exists_le_abs_weights`).
-/

namespace Math3.N23

open Set

/-! ## One step -/

/-- The error of the old approximation at the point `x_i` has the sign of its value `y` at the new
point. For a level `h ≥ 0` the sign at `x_i` is `(-1)^i`, and for `h < 0` it is the opposite. -/
def SameSign (h y : ℝ) (i : ℕ) : Prop := 0 < (if 0 ≤ h then (1 : ℝ) else -1) * (-1) ^ i * y

/-- Step 3 of the exchange method. The points `s` have the level `h`, the error at the new point `t`
is `y`, and `s'` are the new points. If `x_j < t < x_{j+1}`, one of these two points goes, namely
the one where the error has the sign of `y`. If `t < x_0`, then `x_0` goes if the error has the sign
of `y` there, and `x_n` if not. If `t > x_n`, then `x_n` goes if the error has the sign of `y`
there, and `x_0` if not. -/
inductive ExchangeStep {n : ℕ} (h y t : ℝ) (s : Fin (n + 1) → ℝ) : (Fin (n + 1) → ℝ) → Prop
  | inner_left (j : Fin n) (h1 : s j.castSucc < t) (h2 : t < s j.succ) (h3 : SameSign h y j) :
      ExchangeStep h y t s (Function.update s j.castSucc t)
  | inner_right (j : Fin n) (h1 : s j.castSucc < t) (h2 : t < s j.succ)
      (h3 : SameSign h y (j + 1)) : ExchangeStep h y t s (Function.update s j.succ t)
  | left_same (h1 : t < s 0) (h2 : SameSign h y 0) :
      ExchangeStep h y t s (Function.update s 0 t)
  | left_other (h1 : t < s 0) (h2 : ¬ SameSign h y 0) :
      ExchangeStep h y t s (Fin.cons t (Fin.init s) : Fin (n + 1) → ℝ)
  | right_same (h1 : s (Fin.last n) < t) (h2 : SameSign h y n) :
      ExchangeStep h y t s (Function.update s (Fin.last n) t)
  | right_other (h1 : s (Fin.last n) < t) (h2 : ¬ SameSign h y n) :
      ExchangeStep h y t s (Fin.snoc (Fin.tail s) t : Fin (n + 1) → ℝ)

private theorem strictMono_update {n : ℕ} {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    {j : Fin (n + 1)} {t : ℝ} (hl : ∀ i < j, s i < t) (hr : ∀ i, j < i → t < s i) :
    StrictMono (Function.update s j t) := by
  intro a b hab
  rcases eq_or_ne a j with rfl | ha
  · rw [Function.update_self, Function.update_of_ne hab.ne']
    exact hr b hab
  · rw [Function.update_of_ne ha]
    rcases eq_or_ne b j with rfl | hb
    · rw [Function.update_self]
      exact hl a hab
    · rw [Function.update_of_ne hb]
      exact hs hab

/-- The new points are in order. -/
theorem ExchangeStep.strictMono {n : ℕ} {h y t : ℝ} {s s' : Fin (n + 1) → ℝ}
    (hst : ExchangeStep h y t s s') (hs : StrictMono s) : StrictMono s' := by
  cases hst with
  | inner_left j h1 h2 h3 =>
    exact strictMono_update hs (fun i hi => (hs hi).trans h1)
      fun i hi => h2.trans_le (hs.monotone (Fin.castSucc_lt_iff_succ_le.1 hi))
  | inner_right j h1 h2 h3 =>
    exact strictMono_update hs
      (fun i hi => (hs.monotone (Fin.le_castSucc_iff.2 hi)).trans_lt h1)
      fun i hi => h2.trans (hs hi)
  | left_same h1 h2 =>
    exact strictMono_update hs (fun i hi => absurd hi (Fin.not_lt_zero i))
      fun i hi => h1.trans (hs hi)
  | left_other h1 h2 =>
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b =>
        rw [Fin.cons_zero, Fin.cons_succ]
        exact h1.trans_le (hs.monotone (Fin.zero_le _))
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hs (Fin.castSucc_lt_castSucc_iff.2 (Fin.succ_lt_succ_iff.1 hab))
  | right_same h1 h2 =>
    exact strictMono_update hs (fun i hi => (hs hi).trans h1)
      fun i hi => absurd hi (Fin.le_last i).not_gt
  | right_other h1 h2 =>
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hs.monotone (Fin.le_last _)).trans_lt h1
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (Fin.le_last _).not_gt
      | cast a =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hs (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.1 hab))

/-- The new points stay in the interval. -/
theorem ExchangeStep.mem {n : ℕ} {h y t : ℝ} {s s' : Fin (n + 1) → ℝ} {I : Set ℝ}
    (hst : ExchangeStep h y t s s') (hs : ∀ i, s i ∈ I) (ht : t ∈ I) : ∀ i, s' i ∈ I := by
  have hu (j : Fin (n + 1)) : ∀ i, Function.update s j t i ∈ I := fun i => by
    rcases eq_or_ne i j with rfl | hi
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hi]
      exact hs i
  cases hst with
  | inner_left j h1 h2 h3 => exact hu _
  | inner_right j h1 h2 h3 => exact hu _
  | left_same h1 h2 => exact hu _
  | left_other h1 h2 =>
    intro i
    induction i using Fin.cases with
    | zero => rwa [Fin.cons_zero]
    | succ i =>
      rw [Fin.cons_succ]
      exact hs _
  | right_same h1 h2 => exact hu _
  | right_other h1 h2 =>
    intro i
    induction i using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact hs _

/-- If the error is larger at `t` than the level, one of the cases of step 3 occurs. -/
theorem exists_exchangeStep {n : ℕ} {h t : ℝ} {s : Fin (n + 1) → ℝ} {e : ℝ → ℝ}
    (he : ∀ i, e (s i) = (-1) ^ (i : ℕ) * h) (ht : |h| < |e t|) :
    ∃ s', ExchangeStep h (e t) t s s' := by
  have hne (i : Fin (n + 1)) : s i ≠ t := fun hi => by
    have h1 := he i
    rw [hi] at h1
    rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at ht
    exact lt_irrefl _ ht
  have h0 : e t ≠ 0 := abs_pos.1 ((abs_nonneg h).trans_lt ht)
  by_cases h1 : t < s 0
  · by_cases h2 : SameSign h (e t) 0
    · exact ⟨_, .left_same h1 h2⟩
    · exact ⟨_, .left_other h1 h2⟩
  by_cases h3 : s (Fin.last n) < t
  · by_cases h2 : SameSign h (e t) n
    · exact ⟨_, .right_same h3 h2⟩
    · exact ⟨_, .right_other h3 h2⟩
  have h4 : ∃ j : Fin n, s j.castSucc < t ∧ t < s j.succ := by
    by_contra hcon
    push Not at hcon
    have h5 (i : Fin (n + 1)) : s i < t := by
      induction i using Fin.induction with
      | zero => exact lt_of_le_of_ne (not_lt.1 h1) (hne 0)
      | succ i ih => exact lt_of_le_of_ne (hcon i ih) (hne _)
    exact h3 (h5 _)
  obtain ⟨j, h5, h6⟩ := h4
  by_cases h7 : SameSign h (e t) j
  · exact ⟨_, .inner_left j h5 h6 h7⟩
  · refine ⟨_, .inner_right j h5 h6 ?_⟩
    have h8 : (if 0 ≤ h then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have h9 : (if 0 ≤ h then (1 : ℝ) else -1) * (-1) ^ (j : ℕ) * e t ≠ 0 :=
      mul_ne_zero (mul_ne_zero h8 (pow_ne_zero _ (by norm_num))) h0
    have h10 := lt_of_le_of_ne (not_lt.1 h7) h9
    rw [SameSign, pow_succ]
    linarith

private theorem level_sign (h : ℝ) :
    ∃ σ : ℝ, (if 0 ≤ h then (1 : ℝ) else -1) = σ ∧ (σ = 1 ∨ σ = -1) ∧ σ * h = |h| := by
  by_cases h0 : 0 ≤ h
  · exact ⟨1, by simp [h0], Or.inl rfl, by rw [one_mul, abs_of_nonneg h0]⟩
  · exact ⟨-1, by simp [h0], Or.inr rfl, by rw [neg_one_mul, abs_of_neg (not_le.1 h0)]⟩

/-- At the new points the error of the old approximation has alternate signs. Its absolute value is
the old level at all points except the new one. -/
theorem ExchangeStep.alternate {n : ℕ} {h t : ℝ} {s s' : Fin (n + 1) → ℝ} {e : ℝ → ℝ}
    (hst : ExchangeStep h (e t) t s s') (he : ∀ i, e (s i) = (-1) ^ (i : ℕ) * h) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ j : Fin (n + 1),
      (∀ i : Fin (n + 1), i ≠ j → τ * (-1) ^ (i : ℕ) * e (s' i) = |h|) ∧
        τ * (-1) ^ (j : ℕ) * e (s' j) = |e t| := by
  obtain ⟨σ, hσ, hσ1, hσh⟩ := level_sign h
  have hsq (i : ℕ) : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by
    rw [← mul_pow]
    simp
  have habs {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (i : ℕ) : |τ * (-1) ^ i * e t| = |e t| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    rcases hτ with rfl | rfl <;> simp
  have hold (i : Fin (n + 1)) : σ * (-1) ^ (i : ℕ) * e (s i) = |h| := by
    rw [he]
    linear_combination σ * h * hsq i + hσh
  have hsame {i : ℕ} (hi : SameSign h (e t) i) : σ * (-1) ^ i * e t = |e t| := by
    rw [SameSign, hσ] at hi
    rw [← habs hσ1 i, abs_of_pos hi]
  have hother {i : ℕ} (hi : ¬ SameSign h (e t) i) : -σ * (-1) ^ i * e t = |e t| := by
    rw [SameSign, hσ, not_lt] at hi
    rw [← habs hσ1 i, abs_of_nonpos hi]
    ring
  have hneg : -σ = 1 ∨ -σ = -1 := by
    rcases hσ1 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hu {j : Fin (n + 1)} (hj : SameSign h (e t) j) :
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ j' : Fin (n + 1),
        (∀ i : Fin (n + 1), i ≠ j' → τ * (-1) ^ (i : ℕ) * e (Function.update s j t i) = |h|) ∧
          τ * (-1) ^ (j' : ℕ) * e (Function.update s j t j') = |e t| := by
    refine ⟨σ, hσ1, j, fun i hi => ?_, ?_⟩
    · rw [Function.update_of_ne hi]
      exact hold i
    · rw [Function.update_self]
      exact hsame hj
  cases hst with
  | inner_left j h1 h2 h3 => exact hu (j := j.castSucc) h3
  | inner_right j h1 h2 h3 => exact hu (j := j.succ) (by rwa [Fin.val_succ])
  | left_same h1 h2 => exact hu (j := 0) h2
  | left_other h1 h2 =>
    refine ⟨-σ, hneg, 0, fun i hi => ?_, ?_⟩
    · induction i using Fin.cases with
      | zero => exact absurd rfl hi
      | succ i =>
        rw [Fin.cons_succ, Fin.val_succ, pow_succ, ← hold i.castSucc, Fin.val_castSucc, Fin.init]
        ring
    · rw [Fin.cons_zero]
      exact hother h2
  | right_same h1 h2 => exact hu (j := Fin.last n) (by rwa [Fin.val_last])
  | right_other h1 h2 =>
    refine ⟨-σ, hneg, Fin.last n, fun i hi => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.val_castSucc, ← hold i.succ, Fin.val_succ, pow_succ, Fin.tail]
        ring
    · rw [Fin.snoc_last, Fin.val_last]
      exact hother h2

/-! ## The weights -/

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
/-- There are weights with a positive first weight and with the sum of the absolute values `1`. -/
theorem IsHaarSpace.exists_normalized_weights {V : Submodule ℝ C(K, ℝ)} {n : ℕ}
    (hV : IsHaarSpace V n) {x : Fin (n + 1) → K} (hx : Function.Injective x) :
    ∃ c ∈ weights V x, 0 < c 0 ∧ ∑ i, |c i| = 1 := by
  obtain ⟨c, hc, hc0⟩ := hV.exists_weights hx
  have h0 : c 0 ≠ 0 := (hV.finrank_weights hx).2 c hc hc0 0
  have hS : 0 < ∑ i, |c i| :=
    Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨0, Finset.mem_univ _, abs_pos.2 h0⟩
  refine ⟨(c 0 / |c 0| / ∑ i, |c i|) • c, Submodule.smul_mem _ _ hc, ?_, ?_⟩
  · have h1 : ((c 0 / |c 0| / ∑ i, |c i|) • c) 0 = |c 0| / ∑ i, |c i| := by
      have h2 : |c 0| ≠ 0 := abs_ne_zero.2 h0
      rw [Pi.smul_apply, smul_eq_mul]
      field_simp
      rw [sq_abs]
    rw [h1]
    exact div_pos (abs_pos.2 h0) hS
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    rw [abs_div, abs_div, abs_abs, div_self (abs_ne_zero.2 h0), abs_of_pos hS, one_div,
      inv_mul_cancel₀ hS.ne']

omit [CompactSpace K] in
/-- The weights with a positive first weight have the signs `(-1)^i`. -/
theorem IsHaarSpace.abs_weights {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {I : Set ℝ} {γ : ℝ → K} (hγ : IsOrdered I γ) {s : Fin (n + 1) → ℝ} (hs : StrictMono s)
    (hsI : ∀ i, s i ∈ I) {c : Fin (n + 1) → ℝ} (hc : c ∈ weights V (γ ∘ s)) (hc0 : 0 < c 0)
    (i : Fin (n + 1)) : |c i| = (-1) ^ (i : ℕ) * c i := by
  have h1 : c ≠ 0 := fun h => by simp [h] at hc0
  have h2 := exists_sign_of_mul_pos (a := fun i : Fin (n + 1) => (-1) ^ (i : ℕ) * c i)
    (fun i => by
      have h3 := hV.weights_mul_neg hγ hs hsI hc h1 i
      have h4 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
        rw [← mul_pow]
        simp
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ]
      have h5 : (-1) ^ (i : ℕ) * c i.castSucc * ((-1) ^ (i : ℕ) * -1 * c i.succ) =
          -(c i.castSucc * c i.succ) := by
        linear_combination (-(c i.castSucc * c i.succ)) * h4
      rw [h5]
      linarith) (by simpa using hc0.ne')
  have h3 : 0 < (-1) ^ (i : ℕ) * c i := by
    rcases h2 with h2 | h2
    · exact h2 i
    · have h4 := h2 0
      simp only [Fin.val_zero, pow_zero, one_mul] at h4
      exact absurd h4 hc0.not_gt
  rw [← abs_of_pos h3, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Steps 2 and 3 of the proof.** For points with a level of at least `η > 0` the weights stay
away from `0`. -/
theorem IsHaarSpace.exists_le_abs_weights {V : Submodule ℝ C(K, ℝ)} {n : ℕ}
    (hV : IsHaarSpace V n) (f : C(K, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ θ > 0, ∀ (x : Fin (n + 1) → K), ∀ c ∈ weights V x, ∑ i, |c i| = 1 →
      η ≤ |∑ i, c i * f (x i)| → ∀ j, θ ≤ |c j| := by
  classical
  set A : Set ((Fin (n + 1) → K) × (Fin (n + 1) → ℝ)) :=
    {z | ∀ v ∈ V, ∑ i, z.2 i * v (z.1 i) = 0} ∩ {z | ∑ i, |z.2 i| = 1} ∩
      {z | η ≤ |∑ i, z.2 i * f (z.1 i)|} with hA
  have hcont (v : C(K, ℝ)) : Continuous fun z : (Fin (n + 1) → K) × (Fin (n + 1) → ℝ) =>
      ∑ i, z.2 i * v (z.1 i) := by
    fun_prop
  have hclosed : IsClosed A := by
    refine (IsClosed.inter ?_ ?_).inter ?_
    · have h1 : {z : (Fin (n + 1) → K) × (Fin (n + 1) → ℝ) |
          ∀ v ∈ V, ∑ i, z.2 i * v (z.1 i) = 0} =
            ⋂ v ∈ V, {z | ∑ i, z.2 i * v (z.1 i) = 0} := by
        ext z
        simp
      rw [h1]
      exact isClosed_biInter fun v _ => isClosed_eq (hcont v) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (hcont f).abs
  have hcomp : IsCompact A := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1)).of_isClosed_subset
      hclosed fun z hz => ⟨mem_univ _, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← hz.1.2]
    exact Finset.single_le_sum (f := fun i => |z.2 i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hpos (z : (Fin (n + 1) → K) × (Fin (n + 1) → ℝ)) (hz : z ∈ A) (j : Fin (n + 1)) :
      z.2 j ≠ 0 := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have h4 : z.2 ≠ 0 := fun h => by simp [h] at h2
    by_cases hinj : Function.Injective z.1
    · exact (hV.finrank_weights hinj).2 z.2 (mem_weights.2 h1) h4 j
    · exfalso
      have h5 : (Finset.univ.image z.1).card ≤ n := by
        have h6 : (Finset.univ.image z.1).card ≠ (Finset.univ : Finset (Fin (n + 1))).card :=
          fun h => hinj (injOn_univ.1 (by simpa using Finset.card_image_iff.1 h))
        have h7 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (n + 1)))) (f := z.1)
        rw [Finset.card_univ, Fintype.card_fin] at h6 h7
        omega
      obtain ⟨v, hv, hv'⟩ := hV.exists_interp_finset _ h5 f
      have h8 : ∑ i, z.2 i * f (z.1 i) = 0 := by
        rw [← h1 v hv]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      rw [mem_ofPred_eq, h8, abs_zero] at h3
      exact h3.not_gt hη
  have hj (j : Fin (n + 1)) : ∃ θ > 0, ∀ z ∈ A, θ ≤ |z.2 j| := by
    rcases A.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun z hz => by simp [h0] at hz⟩
    · obtain ⟨z, hz, hmin⟩ := hcomp.exists_isMinOn hne
        (f := fun z : (Fin (n + 1) → K) × (Fin (n + 1) → ℝ) => |z.2 j|) (by fun_prop)
      exact ⟨|z.2 j|, abs_pos.2 (hpos z hz j), fun w hw => hmin hw⟩
  choose θ hθ hθ' using hj
  refine ⟨Finset.univ.inf' Finset.univ_nonempty θ,
    (Finset.lt_inf'_iff _).2 fun j _ => hθ j, fun x c hc h1 h2 j => ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ j)).trans
    (hθ' j (x, c) ⟨⟨mem_weights.1 hc, h1⟩, h2⟩)

/-! ## The run of the method -/

/-- A run of the exchange method for `f` with the tolerance `0`. In step `k` the points are `s k`,
the approximation is `p k`, its error at the points is `(-1)^i h_k`, and `t k` is a point with the
largest error `‖f - p k‖`. If this number is larger than the level `|h_k|`, the next points come
from `ExchangeStep`. If not, the method stops, and the points stay as they are. -/
structure IsExchangeRun (V : Submodule ℝ C(K, ℝ)) (I : Set ℝ) (γ : ℝ → K) (f : C(K, ℝ)) {n : ℕ}
    (s : ℕ → Fin (n + 1) → ℝ) (p : ℕ → C(K, ℝ)) (h t : ℕ → ℝ) : Prop where
  /-- The first points are in order. -/
  strictMono_zero : StrictMono (s 0)
  /-- The first points are in the interval. -/
  mem_zero : ∀ i, s 0 i ∈ I
  /-- The approximations are in `V`. -/
  mem : ∀ k, p k ∈ V
  /-- The error is leveled. -/
  leveled : ∀ k i, f (γ (s k i)) - p k (γ (s k i)) = (-1) ^ (i : ℕ) * h k
  /-- The new point is in the interval. -/
  t_mem : ∀ k, t k ∈ I
  /-- The error is largest at the new point. -/
  abs_eq : ∀ k, |f (γ (t k)) - p k (γ (t k))| = ‖f - p k‖
  /-- The next points. -/
  step : ∀ k, |h k| < ‖f - p k‖ →
    ExchangeStep (h k) (f (γ (t k)) - p k (γ (t k))) (t k) (s k) (s (k + 1))
  /-- The method stops. -/
  stop : ∀ k, ‖f - p k‖ ≤ |h k| → s (k + 1) = s k

namespace IsExchangeRun

variable {V : Submodule ℝ C(K, ℝ)} {I : Set ℝ} {γ : ℝ → K} {f : C(K, ℝ)} {n : ℕ}
  {s : ℕ → Fin (n + 1) → ℝ} {p : ℕ → C(K, ℝ)} {h t : ℕ → ℝ}

theorem points (hr : IsExchangeRun V I γ f s p h t) (k : ℕ) :
    StrictMono (s k) ∧ ∀ i, s k i ∈ I := by
  induction k with
  | zero => exact ⟨hr.strictMono_zero, hr.mem_zero⟩
  | succ k ih =>
    rcases lt_or_ge |h k| ‖f - p k‖ with h1 | h1
    · exact ⟨(hr.step k h1).strictMono ih.1, (hr.step k h1).mem ih.2 (hr.t_mem k)⟩
    · rwa [hr.stop k h1]

/-- **Step 1 of the proof.** The new level is a mean of the old level and of the largest error. The
weight `w` of the largest error is one of the weights of the new points. -/
theorem level_succ (hr : IsExchangeRun V I γ f s p h t) (hV : IsHaarSpace V n)
    (hγ : IsOrdered I γ) (k : ℕ) (hk : |h k| < ‖f - p k‖) :
    ∃ c ∈ weights V (γ ∘ s (k + 1)), ∑ i, |c i| = 1 ∧
      |∑ i, c i * f (γ (s (k + 1) i))| = |h (k + 1)| ∧
        ∃ j, 0 < |c j| ∧ |h (k + 1)| = |h k| + |c j| * (‖f - p k‖ - |h k|) := by
  obtain ⟨hs, hsI⟩ := hr.points (k + 1)
  have hinj : Function.Injective (γ ∘ s (k + 1)) := fun i j hij =>
    hs.injective (hγ.injOn (hsI i) (hsI j) hij)
  obtain ⟨c, hc, hc0, hc1⟩ := hV.exists_normalized_weights hinj
  have h1 : h (k + 1) = ∑ i, c i * f (γ (s (k + 1) i)) := by
    have := ((hV.leveled hγ hs hsI hc hc0 f).2 (p (k + 1)) (hr.mem _) (h (k + 1))
      (hr.leveled (k + 1))).1
    rwa [hc1, div_one] at this
  obtain ⟨τ, hτ, j, hj, hj'⟩ := (hr.step k hk).alternate
    (e := fun u => f (γ u) - p k (γ u)) (hr.leveled k)
  rw [hr.abs_eq k] at hj'
  have hcj : 0 < |c j| :=
    abs_pos.2 ((hV.finrank_weights hinj).2 c hc (fun h => by simp [h] at hc0) j)
  have h2 : τ * h (k + 1) = |h k| + |c j| * (‖f - p k‖ - |h k|) := by
    have h3 : ∑ i, c i * p k (γ (s (k + 1) i)) = 0 := mem_weights.1 hc _ (hr.mem k)
    have h4 : τ * h (k + 1) = ∑ i, |c i| *
        (τ * (-1) ^ (i : ℕ) * (f (γ (s (k + 1) i)) - p k (γ (s (k + 1) i)))) := by
      rw [h1, ← sub_zero (∑ i, c i * f (γ (s (k + 1) i))), ← h3, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h5 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
        rw [← mul_pow]
        simp
      rw [hV.abs_weights hγ hs hsI hc hc0 i]
      linear_combination (-(τ * c i * (f (γ (s (k + 1) i)) - p k (γ (s (k + 1) i))))) * h5
    have h6 (i : Fin (n + 1)) : |c i| *
        (τ * (-1) ^ (i : ℕ) * (f (γ (s (k + 1) i)) - p k (γ (s (k + 1) i)))) =
          |c i| * |h k| + if i = j then |c j| * (‖f - p k‖ - |h k|) else 0 := by
      split_ifs with hi
      · rw [hi, hj']
        ring
      · rw [hj i hi, add_zero]
    simp_rw [h4, h6]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc1, one_mul, Finset.sum_ite_eq']
    simp
  have h3 : |h (k + 1)| = |h k| + |c j| * (‖f - p k‖ - |h k|) := by
    have h4 : 0 ≤ |h k| + |c j| * (‖f - p k‖ - |h k|) :=
      add_nonneg (abs_nonneg _) (mul_nonneg hcj.le (sub_nonneg.2 hk.le))
    rw [← h2] at h4 ⊢
    rw [← abs_of_nonneg h4, abs_mul]
    rcases hτ with rfl | rfl <;> simp
  exact ⟨c, hc, hc1, by rw [← h1], j, hcj, h3⟩

end IsExchangeRun

/-- **Convergence of the exchange method.** Let `V` be a Haar space of dimension `n`, let `f` be
continuous with `f ∉ V`, and let `d = dist(f, V)` and `p*` be the best approximation of `f`. For a
run of the exchange method with the tolerance `0` from any points, let `p_k` and `|h_k|` be the
approximation and the level in step `k`, and let `M_k = ‖f - p_k‖`. Then `|h_k| ≤ d ≤ M_k`. Either
the method stops with `p_k = p*`, or the levels increase strictly, and there are numbers `C` and
`q < 1` with `d - |h_k| ≤ C q^k`, `M_k - d ≤ C q^k` and `‖p_k - p*‖ ≤ C q^k` for all `k ≥ 0`. -/
@[book "thm:chba-exchange"]
theorem exchange {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n) {I : Set ℝ} {γ : ℝ → K}
    (hγ : IsOrdered I γ) {f q₀ : C(K, ℝ)} (_hf : f ∉ V) (hq₀ : IsBestApprox V f q₀)
    {s : ℕ → Fin (n + 1) → ℝ} {p : ℕ → C(K, ℝ)} {h t : ℕ → ℝ}
    (hr : IsExchangeRun V I γ f s p h t) :
    (∀ k, |h k| ≤ Metric.infDist f V ∧ Metric.infDist f V ≤ ‖f - p k‖) ∧
      ((∃ k, |h k| = ‖f - p k‖ ∧ p k = q₀) ∨
        (StrictMono fun k => |h k|) ∧ ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k,
          Metric.infDist f V - |h k| ≤ C * q ^ k ∧ ‖f - p k‖ - Metric.infDist f V ≤ C * q ^ k ∧
            ‖p k - q₀‖ ≤ C * q ^ k) := by
  set d := Metric.infDist f V with hd
  have hbd (k : ℕ) : |h k| ≤ d ∧ d ≤ ‖f - p k‖ := by
    obtain ⟨hs, hsI⟩ := hr.points k
    have hinj : Function.Injective (γ ∘ s k) := fun i j hij =>
      hs.injective (hγ.injOn (hsI i) (hsI j) hij)
    obtain ⟨c, hc, hc0, -⟩ := hV.exists_normalized_weights hinj
    exact ⟨((hV.leveled hγ hs hsI hc hc0 f).2 (p k) (hr.mem k) (h k) (hr.leveled k)).2,
      infDist_le_norm_sub f (hr.mem k)⟩
  refine ⟨hbd, ?_⟩
  by_cases hstop : ∃ k, ‖f - p k‖ ≤ |h k|
  · obtain ⟨k, hk⟩ := hstop
    refine Or.inl ⟨k, le_antisymm ((hbd k).1.trans (hbd k).2) hk, ?_⟩
    exact hV.isBestApprox_unique
      ⟨hr.mem k, le_antisymm (hk.trans (hbd k).1) (hbd k).2⟩ hq₀
  push Not at hstop
  refine Or.inr ?_
  have hmono : StrictMono fun k => |h k| := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨c, -, -, -, j, hj, h1⟩ := hr.level_succ hV hγ k (hstop k)
    rw [h1]
    have := mul_pos hj (sub_pos.2 (hstop k))
    linarith
  refine ⟨hmono, ?_⟩
  have hη : 0 < |h 1| := (abs_nonneg (h 0)).trans_lt (hmono zero_lt_one)
  obtain ⟨θ₀, hθ₀, hθ⟩ := hV.exists_le_abs_weights f hη
  obtain ⟨g, hg, hstrong⟩ := hV.strong_uniqueness hq₀
  set θ := min θ₀ (1 / 2) with hθd
  have hθ0 : 0 < θ := lt_min hθ₀ (by norm_num)
  have hθ1 : θ ≤ 1 / 2 := min_le_right _ _
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  -- Step 4: the rate.
  have hstep (k : ℕ) : θ * (‖f - p k‖ - |h k|) ≤ |h (k + 1)| - |h k| := by
    obtain ⟨c, hc, hc1, h2, j, -, h1⟩ := hr.level_succ hV hγ k (hstop k)
    have h3 : θ ≤ |c j| := (min_le_left _ _).trans (hθ _ c hc hc1
      (le_of_le_of_eq (hmono.monotone (Nat.le_add_left 1 k)) h2.symm) j)
    rw [h1, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 (hstop k).le)
  have hrate (k : ℕ) : d - |h k| ≤ d * (1 - θ) ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, mul_one]
      linarith [abs_nonneg (h 0)]
    | succ k ih =>
      have h1 : θ * (d - |h k|) ≤ θ * (‖f - p k‖ - |h k|) :=
        mul_le_mul_of_nonneg_left (by linarith [(hbd k).2]) hθ0.le
      have h2 := hstep k
      calc d - |h (k + 1)| ≤ (1 - θ) * (d - |h k|) := by linarith
        _ ≤ (1 - θ) * (d * (1 - θ) ^ k) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = d * (1 - θ) ^ (k + 1) := by ring
  have hM (k : ℕ) : ‖f - p k‖ - d ≤ d / θ * (1 - θ) ^ k := by
    have h1 : θ * (‖f - p k‖ - d) ≤ d * (1 - θ) ^ k := by
      have h2 := hstep k
      have h3 := (hbd (k + 1)).1
      have h4 : θ * (‖f - p k‖ - d) ≤ θ * (‖f - p k‖ - |h k|) :=
        mul_le_mul_of_nonneg_left (by linarith [(hbd k).1]) hθ0.le
      linarith [hrate k]
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ0, mul_comm]
    exact h1
  have hp (k : ℕ) : ‖p k - q₀‖ ≤ d / θ / g * (1 - θ) ^ k := by
    have h1 := hstrong (p k) (hr.mem k)
    rw [hq₀.2, ← hd, norm_sub_rev q₀] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hg, mul_comm]
    linarith [hM k]
  have hq0 : 0 < 1 - θ := by linarith
  refine ⟨d + d / θ + d / θ / g, 1 - θ, hq0, by linarith, fun k => ?_⟩
  have hqk : 0 ≤ (1 - θ) ^ k := (pow_pos hq0 k).le
  have h1 : 0 ≤ d * (1 - θ) ^ k := mul_nonneg hd0 hqk
  have h2 : 0 ≤ d / θ * (1 - θ) ^ k := mul_nonneg (div_nonneg hd0 hθ0.le) hqk
  have h3 : 0 ≤ d / θ / g * (1 - θ) ^ k :=
    mul_nonneg (div_nonneg (div_nonneg hd0 hθ0.le) hg.le) hqk
  rw [add_mul, add_mul]
  exact ⟨by linarith [hrate k], by linarith [hM k], by linarith [hp k]⟩

/-- The exchange method has a run from any points `x_0 < … < x_n` of the interval. -/
theorem IsHaarSpace.exists_isExchangeRun {V : Submodule ℝ C(K, ℝ)} {n : ℕ} (hV : IsHaarSpace V n)
    {I : Set ℝ} {γ : ℝ → K} (hγ : IsOrdered I γ) (f : C(K, ℝ)) {s₀ : Fin (n + 1) → ℝ}
    (hs : StrictMono s₀) (hsI : ∀ i, s₀ i ∈ I) :
    ∃ s p h t, IsExchangeRun V I γ f (n := n) s p h t ∧ s 0 = s₀ := by
  let S := {s : Fin (n + 1) → ℝ // StrictMono s ∧ ∀ i, s i ∈ I}
  have h1 (s : S) : ∃ ph : C(K, ℝ) × ℝ, ph.1 ∈ V ∧
      ∀ i, f (γ (s.1 i)) - ph.1 (γ (s.1 i)) = (-1) ^ (i : ℕ) * ph.2 := by
    have hinj : Function.Injective (γ ∘ s.1) := fun i j hij =>
      s.2.1.injective (hγ.injOn (s.2.2 i) (s.2.2 j) hij)
    obtain ⟨c, hc, hc0, -⟩ := hV.exists_normalized_weights hinj
    exact (hV.leveled hγ s.2.1 s.2.2 hc hc0 f).1.exists
  choose P hP hP' using h1
  have h2 (s : S) : ∃ t ∈ I, |f (γ t) - (P s).1 (γ t)| = ‖f - (P s).1‖ := by
    have : Nonempty K := ⟨γ (s.1 0)⟩
    obtain ⟨x, hx⟩ := exists_abs_eq_norm (f - (P s).1)
    obtain ⟨t, ht, rfl⟩ := hγ.surjOn (mem_univ x)
    exact ⟨t, ht, hx⟩
  choose T hT hT' using h2
  have h3 (s : S) : ∃ s' : S, (|(P s).2| < ‖f - (P s).1‖ →
      ExchangeStep (P s).2 (f (γ (T s)) - (P s).1 (γ (T s))) (T s) s.1 s'.1) ∧
        (‖f - (P s).1‖ ≤ |(P s).2| → s'.1 = s.1) := by
    rcases lt_or_ge |(P s).2| ‖f - (P s).1‖ with h4 | h4
    · obtain ⟨s', hs'⟩ := exists_exchangeStep (t := T s) (e := fun u => f (γ u) - (P s).1 (γ u))
        (hP' s) (by rwa [hT' s])
      exact ⟨⟨s', hs'.strictMono s.2.1, hs'.mem s.2.2 (hT s)⟩, fun _ => hs',
        fun h => absurd h h4.not_ge⟩
    · exact ⟨s, fun h => absurd h h4.not_gt, fun _ => rfl⟩
  choose next hnext hnext' using h3
  let σ : ℕ → S := fun k => next^[k] ⟨s₀, hs, hsI⟩
  have hσ (k : ℕ) : σ (k + 1) = next (σ k) := Function.iterate_succ_apply' next k _
  refine ⟨fun k => (σ k).1, fun k => (P (σ k)).1, fun k => (P (σ k)).2, fun k => T (σ k),
    ⟨hs, hsI, fun k => hP _, fun k => hP' _, fun k => hT _, fun k => hT' _, fun k hk => ?_,
      fun k hk => ?_⟩, rfl⟩
  · rw [hσ]
    exact hnext _ hk
  · rw [hσ]
    exact hnext' _ hk

end Math3.N23
