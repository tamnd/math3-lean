/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Set.Countable
import Mathlib.Data.PFun
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.IntervalCases
import Math3.Core

/-!
# F5 Chapter 1: Register machines

The statements of Chapter 1 of F5 Computability. The registers of a machine are a finitely
supported function `ℕ →₀ ℕ`, an instruction is `RgmInstr`, and a program is a list of
instructions, numbered from `1`. One step is `rgmStep`; it leaves a halting configuration as it
is, so the run `rgmRun P c t` is defined for every `t`, and the run halts after `t` steps when the
configuration at time `t` is halting and no earlier one is. The partial function computed by a
program is `rgmPhi`, and the program with the number `e` is `rgmIndex e`, from the encoding of
lists of instructions in Mathlib.

These statements are not stated here: `prop:rgm-mult`, `prop:rgm-div`, `prop:rgm-macro`,
`thm:rgm-pairing-computable`, `thm:rgm-sequence-coding`, `thm:rgm-decidable-closure` and
`prop:rgm-numbering`. They have a reason in the handbook. Of `prop:rgm-strings`, part 3 is not
stated.
-/

namespace Math3.F5

open Finsupp

/-- The registers `R_0, R_1, R_2, …` of a register machine, each with a natural number, all but
finitely many of them `0`: a finitely supported function `ℕ →₀ ℕ`. A machine also keeps the
number `ℓ` of the next instruction; the pair is a configuration, `RgmConfig`. -/
@[book "def:rgm-machine"]
abbrev RgmRegisters : Type := ℕ →₀ ℕ

/-- The instructions of a register machine: `inc r` adds `1` to `R_r`; `dec r k` subtracts `1`
from `R_r` when `R_r > 0`, and goes to instruction `k` when `R_r = 0`; `halt` stops. -/
inductive RgmInstr
  | inc (r : ℕ)
  | dec (r k : ℕ)
  | halt
  deriving DecidableEq

/-- A program, the finite list `I_1, …, I_n` of instructions. The instruction `I_j` is the entry
of the list at the place `j - 1`. -/
@[book "def:rgm-program"]
abbrev RgmProgram : Type := List RgmInstr

/-- The instruction `I_ℓ` of the program, if `1 ≤ ℓ ≤ n`. -/
def rgmFetch (P : RgmProgram) (ℓ : ℕ) : Option RgmInstr :=
  if ℓ = 0 then none else P[ℓ - 1]?

/-- A configuration `(ℓ; r_0, r_1, …)`: the number `ℓ` of the next instruction and the registers.
It is halting (`RgmConfig.IsHalting`) when `ℓ` is not one of `1, …, n` or `I_ℓ` is `halt`. One
step `rgmStep` carries out `I_ℓ`, the run `rgmRun` iterates the steps from a configuration, and
the run halts after `t` steps (`RgmHaltsAfter`) when the configuration at time `t` is the first
halting one. The trace is the sequence `rgmRun P c`. -/
@[book "def:rgm-configuration"]
structure RgmConfig where
  /-- The number `ℓ` of the next instruction. -/
  pc : ℕ
  /-- The contents of the registers. -/
  regs : RgmRegisters

/-- A configuration is halting when there is no instruction `I_ℓ` or it is `halt`. -/
def RgmConfig.IsHalting (P : RgmProgram) (c : RgmConfig) : Prop :=
  rgmFetch P c.pc = none ∨ rgmFetch P c.pc = some .halt

/-- One step: carry out the instruction `I_ℓ`. A halting configuration is left as it is. -/
noncomputable def rgmStep (P : RgmProgram) (c : RgmConfig) : RgmConfig :=
  match rgmFetch P c.pc with
  | some (.inc r) => ⟨c.pc + 1, c.regs + single r 1⟩
  | some (.dec r k) => if c.regs r = 0 then ⟨k, c.regs⟩ else ⟨c.pc + 1, c.regs - single r 1⟩
  | _ => c

/-- The configuration after `t` steps of the run from `c`. -/
noncomputable def rgmRun (P : RgmProgram) (c : RgmConfig) (t : ℕ) : RgmConfig := (rgmStep P)^[t] c

/-- The run from `c` halts after `t` steps: the configuration at time `t` is halting, and no
configuration before it is. -/
def RgmHaltsAfter (P : RgmProgram) (c : RgmConfig) (t : ℕ) : Prop :=
  (rgmRun P c t).IsHalting P ∧ ∀ s < t, ¬ (rgmRun P c s).IsHalting P

/-- The first configuration of the run on the input `x_1, …, x_k`: `ℓ = 1`, the input in
`R_1, …, R_k` and `0` in every other register. -/
noncomputable def rgmInit {k : ℕ} (x : Fin k → ℕ) : RgmConfig :=
  ⟨1, ∑ i, single (i.1 + 1) (x i)⟩

theorem rgmStep_of_isHalting {P : RgmProgram} {c : RgmConfig} (h : c.IsHalting P) :
    rgmStep P c = c := by
  rcases h with h | h <;> simp [rgmStep, h]

theorem rgmRun_succ (P : RgmProgram) (c : RgmConfig) (t : ℕ) :
    rgmRun P c (t + 1) = rgmStep P (rgmRun P c t) :=
  Function.iterate_succ_apply' _ _ _

theorem rgmRun_add_of_isHalting {P : RgmProgram} {c : RgmConfig} {t : ℕ}
    (h : (rgmRun P c t).IsHalting P) (s : ℕ) : rgmRun P c (t + s) = rgmRun P c t := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← add_assoc, rgmRun_succ, ih, rgmStep_of_isHalting h]

theorem rgmRun_eq_of_isHalting {P : RgmProgram} {c : RgmConfig} {t t' : ℕ}
    (h : (rgmRun P c t).IsHalting P) (h' : (rgmRun P c t').IsHalting P) :
    rgmRun P c t = rgmRun P c t' := by
  rcases le_total t t' with hle | hle
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (rgmRun_add_of_isHalting h s).symm
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact rgmRun_add_of_isHalting h' s

/-- A partial function `f : A ⇀ B`, a function from a subset `dom f` of `A` to `B`: in Mathlib,
`A →. B`, with the domain `PFun.Dom f`. It is total when its domain is all of `A`. -/
@[book "def:rgm-partial-function"]
abbrev RgmPartialFun (A B : Type*) : Type _ := A →. B

/-- The partial function `φ_P^(k)` computed by the program `P` on `k` inputs: defined at `x` when
the run on `x` halts, with the value in `R_0` at the end of the run. -/
noncomputable def rgmPhi (P : RgmProgram) (k : ℕ) : RgmPartialFun (Fin k → ℕ) ℕ := fun x =>
  ⟨∃ t, (rgmRun P (rgmInit x) t).IsHalting P,
    fun h => (rgmRun P (rgmInit x) (Classical.choose h)).regs 0⟩

/-- A partial function `f : ℕ^k ⇀ ℕ` is computable when some program computes it. -/
@[book "def:rgm-computable"]
def RgmComputable (k : ℕ) (f : (Fin k → ℕ) →. ℕ) : Prop :=
  ∃ P : RgmProgram, rgmPhi P k = f

/-- A set `A ⊆ ℕ^k` is decidable when its indicator function `χ_A` is computable. -/
@[book "def:rgm-decidable"]
def RgmDecidable {k : ℕ} (A : Set (Fin k → ℕ)) : Prop :=
  open scoped Classical in RgmComputable k fun x => Part.some (if x ∈ A then 1 else 0)

/-! ### The program Add -/

/-- The program Add: `dec(1, 4), inc(0), dec(3, 1), dec(2, 7), inc(0), dec(3, 4), halt`. -/
def rgmAdd : RgmProgram :=
  [.dec 1 4, .inc 0, .dec 3 1, .dec 2 7, .inc 0, .dec 3 4, .halt]

theorem rgmStep_inc {P : RgmProgram} {c : RgmConfig} {r : ℕ}
    (h : rgmFetch P c.pc = some (.inc r)) : rgmStep P c = ⟨c.pc + 1, c.regs + single r 1⟩ := by
  simp [rgmStep, h]

theorem rgmStep_dec_zero {P : RgmProgram} {c : RgmConfig} {r k : ℕ}
    (h : rgmFetch P c.pc = some (.dec r k)) (h0 : c.regs r = 0) : rgmStep P c = ⟨k, c.regs⟩ := by
  simp [rgmStep, h, h0]

theorem rgmStep_dec_pos {P : RgmProgram} {c : RgmConfig} {r k : ℕ}
    (h : rgmFetch P c.pc = some (.dec r k)) (h0 : c.regs r ≠ 0) :
    rgmStep P c = ⟨c.pc + 1, c.regs - single r 1⟩ := by
  simp [rgmStep, h, h0]

theorem rgmAdd_loop₁ (y : ℕ) : ∀ i a : ℕ,
    (rgmStep rgmAdd)^[3 * i] ⟨1, single 0 a + single 1 i + single 2 y⟩ =
      ⟨1, single 0 (a + i) + single 2 y⟩ := by
  intro i
  induction i with
  | zero => intro a; simp
  | succ i ih =>
    intro a
    rw [show 3 * (i + 1) = 3 * i + 3 by omega, Function.iterate_add_apply]
    have h3 : (rgmStep rgmAdd)^[3] ⟨1, single 0 a + single 1 (i + 1) + single 2 y⟩ =
        ⟨1, single 0 (a + 1) + single 1 i + single 2 y⟩ := by
      set R := single 0 a + single 1 (i + 1) + single 2 y with hR
      have e1 : rgmStep rgmAdd ⟨1, R⟩ = ⟨2, R - single 1 1⟩ :=
        rgmStep_dec_pos (k := 4) (by rfl) (by simp [hR])
      have e2 : rgmStep rgmAdd ⟨2, R - single 1 1⟩ = ⟨3, R - single 1 1 + single 0 1⟩ :=
        rgmStep_inc (by rfl)
      have e3 : rgmStep rgmAdd ⟨3, R - single 1 1 + single 0 1⟩ =
          ⟨1, R - single 1 1 + single 0 1⟩ :=
        rgmStep_dec_zero (r := 3) (by rfl) (by simp [hR])
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [e1, e2, e3, RgmConfig.mk.injEq]
      refine ⟨rfl, ?_⟩
      ext r
      simp only [hR, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [h3, ih, show a + 1 + i = a + (i + 1) by omega]

theorem rgmAdd_loop₂ : ∀ j a : ℕ,
    (rgmStep rgmAdd)^[3 * j] ⟨4, single 0 a + single 2 j⟩ = ⟨4, single 0 (a + j)⟩ := by
  intro j
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    rw [show 3 * (j + 1) = 3 * j + 3 by omega, Function.iterate_add_apply]
    have h3 : (rgmStep rgmAdd)^[3] ⟨4, single 0 a + single 2 (j + 1)⟩ =
        ⟨4, single 0 (a + 1) + single 2 j⟩ := by
      set R := single 0 a + single 2 (j + 1) with hR
      have e1 : rgmStep rgmAdd ⟨4, R⟩ = ⟨5, R - single 2 1⟩ :=
        rgmStep_dec_pos (k := 7) (by rfl) (by simp [hR])
      have e2 : rgmStep rgmAdd ⟨5, R - single 2 1⟩ = ⟨6, R - single 2 1 + single 0 1⟩ :=
        rgmStep_inc (by rfl)
      have e3 : rgmStep rgmAdd ⟨6, R - single 2 1 + single 0 1⟩ =
          ⟨4, R - single 2 1 + single 0 1⟩ :=
        rgmStep_dec_zero (r := 3) (by rfl) (by simp [hR])
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [e1, e2, e3, RgmConfig.mk.injEq]
      refine ⟨rfl, ?_⟩
      ext r
      simp only [hR, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [h3, ih]
    congr 2
    omega

theorem rgmAdd_run (x y : ℕ) :
    rgmRun rgmAdd (rgmInit ![x, y]) (3 * x + 3 * y + 1) = ⟨4, single 0 (x + y)⟩ := by
  have hinit : rgmInit ![x, y] = ⟨1, single 0 0 + single 1 x + single 2 y⟩ := by
    simp [rgmInit, Fin.sum_univ_two]
  rw [rgmRun, hinit, show 3 * x + 3 * y + 1 = 3 * y + (1 + 3 * x) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, rgmAdd_loop₁]
  have h1 : rgmStep rgmAdd ⟨1, single 0 (0 + x) + single 2 y⟩ =
      ⟨4, single 0 (0 + x) + single 2 y⟩ :=
    rgmStep_dec_zero (r := 1) (by rfl) (by simp)
  rw [Function.iterate_one, h1, rgmAdd_loop₂, zero_add]

theorem rgmAdd_isHalting_iff (c : RgmConfig) : c.IsHalting rgmAdd ↔ c.pc = 0 ∨ 7 ≤ c.pc := by
  rcases c with ⟨ℓ, R⟩
  simp only [RgmConfig.IsHalting, rgmFetch, rgmAdd]
  rcases Nat.lt_or_ge ℓ 8 with h | h
  · interval_cases ℓ <;> simp
  · have h1 : ℓ ≠ 0 := by omega
    have h2 : ¬ ℓ - 1 < 7 := by omega
    simp [h1, h2]
    omega

/-- On every input `x, y`, the program Add halts after `3x + 3y + 2` steps, with `x + y` in
`R_0`. -/
@[book "prop:rgm-add"]
theorem rgm_add (x y : ℕ) :
    RgmHaltsAfter rgmAdd (rgmInit ![x, y]) (3 * x + 3 * y + 2) ∧
      (rgmRun rgmAdd (rgmInit ![x, y]) (3 * x + 3 * y + 2)).regs 0 = x + y := by
  have hlast : rgmRun rgmAdd (rgmInit ![x, y]) (3 * x + 3 * y + 2) = ⟨7, single 0 (x + y)⟩ := by
    rw [rgmRun_succ, rgmAdd_run]
    exact rgmStep_dec_zero (r := 2) (by rfl) (by simp)
  refine ⟨⟨?_, fun s hs h => ?_⟩, by simp [hlast]⟩
  · rw [hlast, rgmAdd_isHalting_iff]
    simp
  · have h' := rgmRun_add_of_isHalting h (3 * x + 3 * y + 1 - s)
    rw [show s + (3 * x + 3 * y + 1 - s) = 3 * x + 3 * y + 1 by omega] at h'
    have h'' : (rgmRun rgmAdd (rgmInit ![x, y]) (3 * x + 3 * y + 1)).IsHalting rgmAdd :=
      h' ▸ h
    rw [rgmAdd_run, rgmAdd_isHalting_iff] at h''
    simp at h''

/-! ### Strings as numbers -/

/-- The code `str_b(c_1 ⋯ c_k) = c_1 b^(k-1) + ⋯ + c_k` of a string, written as a list of its
letters, with `str_b` of the empty string `0`. -/
def rgmStr (b : ℕ) (w : List ℕ) : ℕ := w.foldl (fun z c => b * z + c) 0

theorem rgmStr_concat (b : ℕ) (w : List ℕ) (c : ℕ) :
    rgmStr b (w ++ [c]) = b * rgmStr b w + c := by
  simp [rgmStr, List.foldl_append]

theorem rgm_list_cases (w : List ℕ) : w = [] ∨ ∃ u c, w = u ++ [c] := by
  rcases List.eq_nil_or_concat w with h | ⟨u, c, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, c, by rw [h, List.concat_eq_append]⟩

theorem rgm_str_last {b s c : ℕ} (hc : 1 ≤ c ∧ c ≤ b) :
    (b * s + c - 1) % b + 1 = c ∧ (b * s + c - c) / b = s := by
  have hb : 0 < b := by omega
  refine ⟨?_, ?_⟩
  · rw [show b * s + c - 1 = (c - 1) + b * s by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hb]

/-- Strings over the letters `1, …, b` as numbers, for `b ≥ 1`.
1. `str_b` is a bijection from the strings over `{1, …, b}` onto `ℕ`: each `z` is the code of
exactly one such string.
2. The code of a string with the last letter `c` is `z > 0` with `c = ((z - 1) mod b) + 1`, and
the rest of the string has the code `(z - c) / b`. Adding the letter `c` at the end maps the code
`z` to `b z + c`.

Partial: Part 3, that these functions, the length and the code of a concatenation are computable, is
left out. -/
@[book "prop:rgm-strings"]
theorem rgm_strings {b : ℕ} (hb : 1 ≤ b) :
    (∀ z : ℕ, ∃! w : List ℕ, (∀ c ∈ w, 1 ≤ c ∧ c ≤ b) ∧ rgmStr b w = z) ∧
      ∀ (w : List ℕ) (c : ℕ), 1 ≤ c ∧ c ≤ b →
        0 < rgmStr b (w ++ [c]) ∧ (rgmStr b (w ++ [c]) - 1) % b + 1 = c ∧
          (rgmStr b (w ++ [c]) - c) / b = rgmStr b w ∧
          rgmStr b (w ++ [c]) = b * rgmStr b w + c := by
  refine ⟨fun z => ?_, fun w c hc => ?_⟩
  · -- uniqueness, by strong induction on the code
    have huniq : ∀ z (w₁ w₂ : List ℕ), (∀ c ∈ w₁, 1 ≤ c ∧ c ≤ b) →
        (∀ c ∈ w₂, 1 ≤ c ∧ c ≤ b) → rgmStr b w₁ = z → rgmStr b w₂ = z → w₁ = w₂ := by
      intro z
      induction z using Nat.strong_induction_on with
      | _ z ih =>
        intro w₁ w₂ h₁ h₂ e₁ e₂
        rcases rgm_list_cases w₁ with rfl | ⟨u₁, c₁, rfl⟩ <;>
          rcases rgm_list_cases w₂ with rfl | ⟨u₂, c₂, rfl⟩
        · rfl
        · have := (h₂ c₂ (by simp)).1
          rw [rgmStr_concat] at e₂
          simp [rgmStr] at e₁
          omega
        · have := (h₁ c₁ (by simp)).1
          rw [rgmStr_concat] at e₁
          simp [rgmStr] at e₂
          omega
        · rw [rgmStr_concat] at e₁ e₂
          have hc₁ := h₁ c₁ (by simp)
          have hc₂ := h₂ c₂ (by simp)
          have k₁ := rgm_str_last (s := rgmStr b u₁) hc₁
          have k₂ := rgm_str_last (s := rgmStr b u₂) hc₂
          rw [e₁] at k₁
          rw [e₂] at k₂
          have hcc : c₁ = c₂ := k₁.1.symm.trans k₂.1
          subst hcc
          have hs : rgmStr b u₁ = rgmStr b u₂ := k₁.2.symm.trans k₂.2
          have hlt : rgmStr b u₁ < z := by
            have : rgmStr b u₁ ≤ b * rgmStr b u₁ := Nat.le_mul_of_pos_left _ (by omega)
            omega
          rw [ih _ hlt u₁ u₂ (fun c hc => h₁ c (by simp [hc]))
            (fun c hc => h₂ c (by simp [hc])) rfl hs.symm]
    -- existence, by strong induction on the code
    have hex : ∀ z, ∃ w : List ℕ, (∀ c ∈ w, 1 ≤ c ∧ c ≤ b) ∧ rgmStr b w = z := by
      intro z
      induction z using Nat.strong_induction_on with
      | _ z ih =>
        rcases Nat.eq_zero_or_pos z with rfl | hz
        · exact ⟨[], by simp, rfl⟩
        · have hdiv := Nat.div_add_mod (z - 1) b
          have hmod : (z - 1) % b < b := Nat.mod_lt _ (by omega)
          have hlt : (z - 1) / b < z := by
            have : (z - 1) / b ≤ z - 1 := Nat.div_le_self _ _
            omega
          obtain ⟨w, hw, hwz⟩ := ih _ hlt
          refine ⟨w ++ [(z - 1) % b + 1], fun c hc => ?_, ?_⟩
          · rcases List.mem_append.1 hc with hc | hc
            · exact hw c hc
            · simp only [List.mem_singleton] at hc
              omega
          · rw [rgmStr_concat, hwz]
            omega
    obtain ⟨w, hw⟩ := hex z
    exact ⟨w, hw, fun w' hw' => huniq z w' w hw'.1 hw.1 hw'.2 hw.2⟩
  · have k := rgm_str_last (s := rgmStr b w) hc
    rw [rgmStr_concat]
    exact ⟨by omega, k.1, k.2, rfl⟩

/-! ### Uncomputable functions -/

/-- The equivalence of the instructions with `ℕ ⊕ (ℕ × ℕ) ⊕ Unit`, for their encoding. -/
def rgmInstrEquiv : RgmInstr ≃ ℕ ⊕ (ℕ × ℕ) ⊕ Unit where
  toFun
    | .inc r => .inl r
    | .dec r k => .inr (.inl (r, k))
    | .halt => .inr (.inr ())
  invFun
    | .inl r => .inc r
    | .inr (.inl (r, k)) => .dec r k
    | .inr (.inr ()) => .halt
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with r | ⟨r, k⟩ | ⟨⟩ <;> rfl

instance : Encodable RgmInstr := Encodable.ofEquiv _ rgmInstrEquiv

/-- The program `P_e` with the number `e`: the decoded list of instructions, and the empty
program when `e` codes no list. -/
def rgmIndex (e : ℕ) : RgmProgram := (Encodable.decode e).getD []

theorem rgmIndex_encode (P : RgmProgram) : rgmIndex (Encodable.encode P) = P := by
  simp [rgmIndex]

/-- The diagonal function: `d(e) = 1` when `φ_e(e)` is defined and equal to `0`, and `d(e) = 0`
otherwise. -/
noncomputable def rgmDiag (e : ℕ) : ℕ :=
  open scoped Classical in if 0 ∈ rgmPhi (rgmIndex e) 1 (fun _ => e) then 1 else 0

theorem rgmDiag_not_computable :
    ¬ RgmComputable 1 (fun x => Part.some (rgmDiag (x 0))) := by
  rintro ⟨P, hP⟩
  have h : rgmPhi (rgmIndex (Encodable.encode P)) 1 (fun _ => Encodable.encode P) =
      Part.some (rgmDiag (Encodable.encode P)) := by
    rw [rgmIndex_encode, hP]
  by_cases h0 : 0 ∈ rgmPhi (rgmIndex (Encodable.encode P)) 1 (fun _ => Encodable.encode P)
  · have hd : rgmDiag (Encodable.encode P) = 1 := by simp [rgmDiag, h0]
    rw [h, hd, Part.mem_some_iff] at h0
    exact absurd h0 (by decide)
  · have hd : rgmDiag (Encodable.encode P) = 0 := by simp [rgmDiag, h0]
    rw [h, hd] at h0
    exact h0 (Part.mem_some 0)

/-- Uncomputable functions exist.
1. There are countably many computable functions `ℕ ⇀ ℕ` and uncountably many functions
`ℕ → {0, 1}`, here `ℕ → Bool`; so some function into `{0, 1}` is not computable, and some subset
of `ℕ` is not decidable.
2. The diagonal function `d`, with `d(e) = 1` when `φ_e(e)` is defined and equal to `0` and
`d(e) = 0` otherwise, is total and not computable, so the set `D` of the `e` with `φ_e(e) = 0` is
not decidable. -/
@[book "thm:rgm-uncomputable-exists"]
theorem rgm_uncomputable_exists :
    {f : (Fin 1 → ℕ) →. ℕ | RgmComputable 1 f}.Countable ∧ ¬ Countable (ℕ → Bool) ∧
      (∃ g : ℕ → ℕ, (∀ e, g e = 0 ∨ g e = 1) ∧ ¬ RgmComputable 1 (fun x => Part.some (g (x 0)))) ∧
      (∃ A : Set (Fin 1 → ℕ), ¬ RgmDecidable A) ∧
      (∀ e, rgmDiag e = 0 ∨ rgmDiag e = 1) ∧
      ¬ RgmComputable 1 (fun x => Part.some (rgmDiag (x 0))) ∧
      ¬ RgmDecidable {x : Fin 1 → ℕ | 0 ∈ rgmPhi (rgmIndex (x 0)) 1 (fun _ => x 0)} := by
  have hd01 : ∀ e, rgmDiag e = 0 ∨ rgmDiag e = 1 := by
    intro e
    unfold rgmDiag
    split_ifs <;> simp
  have hD : ¬ RgmDecidable {x : Fin 1 → ℕ | 0 ∈ rgmPhi (rgmIndex (x 0)) 1 (fun _ => x 0)} := by
    intro h
    have hf : (fun x : Fin 1 → ℕ => Part.some (rgmDiag (x 0))) = open scoped Classical in
        fun x => Part.some (if x ∈ {x : Fin 1 → ℕ |
          0 ∈ rgmPhi (rgmIndex (x 0)) 1 (fun _ => x 0)} then 1 else 0) := by
      funext x
      rfl
    exact rgmDiag_not_computable (hf ▸ h)
  refine ⟨?_, ?_, ⟨rgmDiag, hd01, rgmDiag_not_computable⟩, ⟨_, hD⟩, hd01,
    rgmDiag_not_computable, hD⟩
  · refine (Set.countable_range fun P : RgmProgram => rgmPhi P 1).mono ?_
    rintro f ⟨P, rfl⟩
    exact ⟨P, rfl⟩
  · intro hc
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg fun m => !g m m
    have := congrFun hn n
    cases h : g n n <;> simp [h] at this

end Math3.F5
