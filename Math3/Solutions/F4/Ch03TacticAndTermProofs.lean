/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Math3.Exercises.F4.Ch03TacticAndTermProofs

/-!
# F4 Formal Mathematics, Chapter 3: solutions

The solutions of the Lean exercises of Chapter 3 of F4 Formal Mathematics, stated in
`Math3.Exercises.F4.Ch03TacticAndTermProofs`. Each proof here is complete.
-/

namespace Math3.Solutions.F4

open Math3.Exercises.F4

/-- Solution of the exercise `exr:tac-ten-facts`. Each fact is a term with no `by`. -/
@[book "exr:tac-ten-facts"]
theorem tacTenFacts : TacTenFacts :=
  ⟨fun _ _ hp hq => ⟨hq, hp⟩, fun _ _ h => h.1, fun _ _ hp => Or.inl hp,
    fun _ _ h => h.elim Or.inr Or.inl, fun _ _ _ h h' hp => h' (h hp),
    fun _ _ h hnq hp => hnq (h hp), fun _ hp hnp => hnp hp,
    fun _ _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩, fun _ h => h 5,
    fun _ _ ⟨n, _, hq⟩ => ⟨n, hq⟩⟩

/-- Solution of the exercise `exr:tac-intro-apply`, with `intro`, `apply` and `exact` only. -/
@[book "exr:tac-intro-apply"]
theorem tacIntroApply : TacIntroApply := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q r f g hp
    apply f
    · exact hp
    · apply g
      exact hp
  · intro P Q h hP n
    apply h
    apply hP
  · intro p q h hq hp
    apply h hp
    exact hq

/-- Solution of the exercise `exr:tac-rcases`, with one `obtain` for each statement. -/
@[book "exr:tac-rcases"]
theorem tacRcases : TacRcases := by
  refine ⟨fun _ _ h => ?_, fun _ _ _ h => ?_, fun h => ?_⟩
  · obtain ⟨x, hp, hq⟩ := h
    exact ⟨x, hq, hp⟩
  · obtain ⟨hp, _⟩ | ⟨hp, _⟩ := h <;> exact hp
  · obtain ⟨n, h0, h1⟩ := h
    omega

/-- Solution of the exercise `exr:tac-show-term`. Each proof is the term that `show_term` prints
for the block of the book. -/
@[book "exr:tac-show-term"]
theorem tacShowTerm : TacShowTerm :=
  ⟨fun _ _ h => And.casesOn h fun hp hq => ⟨hq, hp⟩, fun _ _ hq _ => hq,
    fun _ _ h hp => Or.casesOn h (fun h1 => absurd h1 hp) fun h2 => h2,
    fun n => Eq.refl (n + 0),
    fun _ b h => Eq.mpr (id (congrArg (fun x => b = x) h)) (Eq.refl b)⟩

/-- Solution of the exercise `exr:tac-calc`. The first chain uses `(a - b) ^ 2 ≥ 0`, and the
second multiplies three inequalities between numbers that are not negative. -/
@[book "exr:tac-calc"]
theorem tacCalc : TacCalc := by
  refine ⟨fun a b => ?_, fun a b ha h => ?_⟩
  · calc (a + b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a - b) ^ 2 := by ring
      _ ≤ 2 * (a ^ 2 + b ^ 2) := by
        have h := sq_nonneg (a - b)
        linarith
  · have hb : 0 ≤ b := ha.trans h
    calc a ^ 3 = a * a * a := by ring
      _ ≤ b * b * b := by gcongr
      _ = b ^ 3 := by ring

/-- Solution of the exercise `exr:tac-ext`, with `ext x`, `constructor` and `rintro`. -/
@[book "exr:tac-ext"]
theorem tacExt : TacExt := by
  intro f A B
  ext x
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha, hb⟩

/-- Solution of the exercise `exr:tac-rw-term`. The term turns the goal `a * 2 = b * 2` into
`b * 2 = b * 2` with `Eq.mpr`, as `rw [h]` does. -/
@[book "exr:tac-rw-term"]
theorem tacRwTerm : TacRwTerm :=
  fun _ b h => Eq.mpr (congrArg (fun x => x * 2 = b * 2) h) (Eq.refl (b * 2))

/-- Solution of the exercise `exr:tac-structure`, as a term with `match`. Its two patterns are the
two goals that `obtain` makes. -/
@[book "exr:tac-structure"]
theorem tacStructure : TacStructure :=
  fun _ _ _ h =>
    match h with
    | ⟨hp, .inl hq⟩ => .inl ⟨hp, hq⟩
    | ⟨hp, .inr hr⟩ => .inr ⟨hp, hr⟩

/-- Solution of the exercise `exr:tac-term-or-tactic`: the first proof in tactic mode, and the
second as the term `h 1 (h 0 h0)`. -/
@[book "exr:tac-term-or-tactic"]
theorem tacTermOrTactic : TacTermOrTactic := by
  refine ⟨?_, fun _ h h0 => h 1 (h 0 h0)⟩
  intro _ _ _ h hp hq
  exact h ⟨hp, hq⟩

/-- Solution of the exercise `exr:tac-push-neg`. If `y < x`, then `ε = (x - y) / 2` breaks the
hypothesis. -/
@[book "exr:tac-push-neg"]
theorem tacPushNeg : TacPushNeg := by
  intro x y h
  by_contra hxy
  push Not at hxy
  have := h ((x - y) / 2) (by linarith)
  linarith

/-- Solution of the exercise `exr:tac-odd-sum`, by induction on `n`. -/
@[book "exr:tac-odd-sum"]
theorem tacOddSum : TacOddSum := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Solution of the exercise `exr:tac-bernoulli`, by induction on `n`. The step multiplies the
hypothesis of induction by `1 + x ≥ 0`, and the extra term `k x ^ 2` is not negative. -/
@[book "exr:tac-bernoulli"]
theorem tacBernoulli : TacBernoulli := by
  intro x hx n
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 + x := by linarith
    have h2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    calc 1 + ((k + 1 : ℕ) : ℝ) * x ≤ (1 + k * x) * (1 + x) := by
          push_cast
          nlinarith
      _ ≤ (1 + x) ^ k * (1 + x) := by gcongr
      _ = (1 + x) ^ (k + 1) := by ring

/-- Solution of the exercise `exr:tac-diaconescu`, by Diaconescu's argument. The proof uses
`Classical.choose`, `propext` and `funext`, and not `Classical.em`. -/
@[book "exr:tac-diaconescu"]
theorem tacDiaconescu : TacDiaconescu := by
  intro p
  let U (x : Prop) : Prop := x = True ∨ p
  let V (x : Prop) : Prop := x = False ∨ p
  have exU : ∃ x, U x := ⟨True, Or.inl rfl⟩
  have exV : ∃ x, V x := ⟨False, Or.inl rfl⟩
  have u_def : U (Classical.choose exU) := Classical.choose_spec exU
  have v_def : V (Classical.choose exV) := Classical.choose_spec exV
  have not_uv_or_p : Classical.choose exU ≠ Classical.choose exV ∨ p := by
    rcases u_def with hut | hp
    · rcases v_def with hvf | hp
      · left
        rw [hut, hvf]
        exact true_ne_false
      · exact Or.inr hp
    · exact Or.inr hp
  have p_implies_uv : p → Classical.choose exU = Classical.choose exV := by
    intro hp
    have hpred : U = V := by
      funext x
      exact propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    have h₀ : ∀ eU eV, @Classical.choose _ U eU = @Classical.choose _ V eV := by
      rw [hpred]
      intros
      rfl
    exact h₀ _ _
  rcases not_uv_or_p with hne | hp
  · exact Or.inr (fun hp => hne (p_implies_uv hp))
  · exact Or.inl hp

/-- Solution of the exercise `exr:tac-native-decide`, with `norm_num`. Its extension for primes
checks the divisors up to the square root and gives a proof that the kernel checks. -/
@[book "exr:tac-native-decide"]
theorem tacNativeDecide : TacNativeDecide := by
  unfold TacNativeDecide
  norm_num

end Math3.Solutions.F4
