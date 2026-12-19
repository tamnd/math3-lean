/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Math3.Exercises.F4.Ch07Automation

/-!
# F4 Formal Mathematics, Chapter 7: solutions

The solutions of the Lean exercises of Chapter 7 of F4 Formal Mathematics, stated in
`Math3.Exercises.F4.Ch07Automation`. Each proof here is complete.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:auto-one-tactic`: `ring`, `norm_num`, `omega`, `linarith`,
`positivity`, `tauto`, `fun_prop`, `norm_num`, `field_simp` and `gcongr`. -/
@[book "exr:auto-one-tactic"]
theorem autoOneTactic : AutoOneTactic :=
  ⟨fun _ => by ring, by norm_num, fun _ _ => by omega, fun _ _ _ _ _ => by linarith,
    fun _ => by positivity, fun _ _ => by tauto, by fun_prop, by norm_num,
    fun _ _ => by field_simp, fun _ _ _ _ => by gcongr⟩

/-- Solution of the exercise `exr:auto-simp-question`, with `simp` on each goal. -/
@[book "exr:auto-simp-question"]
theorem autoSimpQuestion : AutoSimpQuestion :=
  ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩

/-- Solution of the exercise `exr:auto-which-tactic`. The goal `0 ≤ x ^ 2 - 2 * x + 1` needs
`nlinarith` with the square `(x - 1) ^ 2`. -/
@[book "exr:auto-which-tactic"]
theorem autoWhichTactic : AutoWhichTactic :=
  ⟨fun _ _ => by ring, fun _ _ _ => by linarith, fun _ => by omega, fun _ _ => by positivity,
    fun _ => by omega, fun _ _ => by omega, fun _ => by positivity, fun _ => by linarith,
    fun x => by nlinarith [sq_nonneg (x - 1)], fun _ => by omega⟩

/-- Solution of the exercise `exr:auto-simp-lemma`. The lemma pushes `triple` inward, onto the
variables, and `simp only` with it proves the second equation. -/
@[book "exr:auto-simp-lemma"]
theorem autoSimpLemma : AutoSimpLemma := by
  intro triple ht
  have hadd : ∀ a b, triple (a + b) = triple a + triple b := by
    intro a b
    rw [ht, ht, ht]
    ring
  exact ⟨hadd, fun a b c => by simp only [hadd]⟩

/-- Solution of the exercise `exr:auto-linear-combination`. In (a) the combination is
`(h1 + 2 * h2) / 7`, and in (b) it is `(a - 1 + b) * h1 + h2`. -/
@[book "exr:auto-linear-combination"]
theorem autoLinearCombination : AutoLinearCombination :=
  ⟨fun _ _ h1 h2 => by linear_combination (h1 + 2 * h2) / 7,
    fun a b h1 h2 => by linear_combination (a - 1 + b) * h1 + h2⟩

/-- Solution of the exercise `exr:auto-casts`. For (c), `n = 0` gives `0` on the left and `-1`
on the right. -/
@[book "exr:auto-casts"]
theorem autoCasts : AutoCasts := by
  refine ⟨fun n => by push_cast; ring, fun n h => by omega, fun h => ?_, fun n h => ?_⟩
  · have h0 := h 0
    norm_num at h0
  · have : (n : ℝ) = 1 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    exact_mod_cast this

/-- Solution of the exercise `exr:auto-gcongr`. Without `0 < b` the statement is false: for
`b = -1` and `c = 1` it says `1 ≤ -1`. -/
@[book "exr:auto-gcongr"]
theorem autoGcongr : AutoGcongr := by
  refine ⟨fun _ _ _ _ => by gcongr, fun _ _ _ _ => by gcongr, fun _ _ _ => by gcongr,
    fun h => ?_⟩
  have h1 := h (-1) 1 (by norm_num)
  norm_num at h1

/-- Solution of the exercise `exr:auto-congruence-by-hand`, with two rewrites. -/
@[book "exr:auto-congruence-by-hand"]
theorem autoCongruenceByHand : AutoCongruenceByHand := by
  intro f a h1 h2
  have h3 : f (f a) = a := by rw [h1] at h2; exact h2
  rw [h3] at h1
  exact h1

/-- Solution of the exercise `exr:auto-farkas-two`, with `ring` for the certificates and
`linarith` for the systems. -/
@[book "exr:auto-farkas-two"]
theorem autoFarkasTwo : AutoFarkasTwo :=
  ⟨fun _ => by ring, fun _ _ => by ring, fun _ _ _ => by linarith, fun _ _ _ _ _ => by linarith⟩

/-- Solution of the exercise `exr:auto-simp-loop`. The set keeps one direction and the equation
of the other function, so it does not loop. -/
@[book "exr:auto-simp-loop"]
theorem autoSimpLoop : AutoSimpLoop :=
  ⟨fun a b => by simp [add_comm], fun _ _ hf hg n => by simp [hf, hg]⟩

/-- Solution of the exercise `exr:auto-omega-linarith`, with `omega` for the three goals. -/
@[book "exr:auto-omega-linarith"]
theorem autoOmegaLinarith : AutoOmegaLinarith :=
  ⟨fun _ _ => by omega, fun _ _ h => Nat.sub_add_cancel h, fun _ _ => by omega⟩

/-- Solution of the exercise `exr:auto-nlinarith-hints`. The hints are the squares
`(a - b) ^ 2`, `(b - c) ^ 2`, `(c - a) ^ 2`, and the product `(a + b) * (a - b) ^ 2`. -/
@[book "exr:auto-nlinarith-hints"]
theorem autoNlinarithHints : AutoNlinarithHints :=
  ⟨fun a b => by nlinarith [sq_nonneg (a - b)],
    fun a b c => by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)],
    fun a b ha hb => by nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]⟩

/-- Solution of the exercise `exr:auto-aesop-rule`, with the constructors of `Od` as safe
rules. -/
@[book "exr:auto-aesop-rule"]
theorem autoAesopRule : AutoAesopRule := by
  unfold AutoAesopRule
  aesop (add safe constructors Od)

end Math3.Solutions.F4
