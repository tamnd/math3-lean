/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Math3.F5.Ch06HaltingProblem

/-!
# F5 Chapter 12: Kolmogorov complexity

The statements of Chapter 12 of F5 Computability. A string is a `List Bool`, with `false` for the
digit `0` and `true` for the digit `1`. The string `str(n)` is the binary expansion of `n + 1`
without its leading `1`, and `num` is its inverse. A machine is a partial function from strings to
strings that comes from a partial computable function on `ℕ`, and the complexity `C_M(x)` is an
infimum in `ℕ∞`, so that it is `⊤` when `x` has no `M`-description. The halting probability is a
sum in `ℝ≥0∞`.

These statements are not stated here: `thm:kolm-incompressible`, `thm:kolm-uncomputable`,
`prop:kolm-from-above`, `thm:kolm-chaitin`, `prop:kolm-kraft`, `thm:kolm-omega-halting` and
`thm:kolm-palindromes`. They have a reason in the handbook. Part 2 of `prop:kolm-upper` and the
universal prefix-free machine `V` of `def:kolm-omega` are not stated either.
-/

namespace Math3.F5

open Encodable Denumerable
open scoped ENNReal

/-! ### Strings and numbers -/

/-- `str(n)`, the binary expansion of `n + 1` without its leading `1`, computed one digit at a
time from the right: `str(2m + 1) = str(m) 0` and `str(2m + 2) = str(m) 1`. -/
@[book "def:kolm-complexity"]
def kolmStr : ℕ → List Bool
  | 0 => []
  | n + 1 => kolmStr (n / 2) ++ [decide (n % 2 = 1)]
decreasing_by omega

/-- `num(x)`, the number whose string is `x`: the value of the binary numeral `1x`, minus `1`. -/
@[book "def:kolm-complexity"]
def kolmNum (x : List Bool) : ℕ := x.foldl (fun a b => 2 * a + 1 + b.toNat) 0

theorem kolmNum_concat (x : List Bool) (b : Bool) :
    kolmNum (x ++ [b]) = 2 * kolmNum x + 1 + b.toNat := by
  simp [kolmNum]

theorem kolmNum_str (n : ℕ) : kolmNum (kolmStr n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [kolmStr, kolmNum, List.foldl_nil]
    | succ n =>
      rw [kolmStr, kolmNum_concat, ih (n / 2) (by omega)]
      by_cases h : n % 2 = 1
      · rw [decide_eq_true h, Bool.toNat_true]; omega
      · rw [decide_eq_false h, Bool.toNat_false]; omega

theorem kolmStr_num (x : List Bool) : kolmStr (kolmNum x) = x := by
  induction x using List.reverseRec with
  | nil => change kolmStr 0 = []; rw [kolmStr]
  | append_singleton l b ih =>
    have h0 : 2 * kolmNum l + 1 + b.toNat = (2 * kolmNum l + b.toNat) + 1 := by omega
    have h1 : (2 * kolmNum l + b.toNat) / 2 = kolmNum l := by
      cases b
      · rw [Bool.toNat_false]; omega
      · rw [Bool.toNat_true]; omega
    have h2 : decide ((2 * kolmNum l + b.toNat) % 2 = 1) = b := by
      cases b
      · exact decide_eq_false (by rw [Bool.toNat_false]; omega)
      · exact decide_eq_true (by rw [Bool.toNat_true]; omega)
    rw [kolmNum_concat, h0, kolmStr, h1, h2, ih]

/-- `|str(n)| = ⌊log₂(n + 1)⌋`. -/
theorem kolmStr_length (n : ℕ) : (kolmStr n).length = Nat.log 2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [kolmStr, List.length_nil, zero_add, Nat.log_one_right]
    | succ n =>
      rw [kolmStr, List.length_append, ih (n / 2) (by omega), List.length_singleton,
        Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega : 2 ≤ n + 1 + 1),
        show (n + 1 + 1) / 2 = n / 2 + 1 by omega]

/-- The self-delimiting code `ŝ = 1^{|s|} 0 s` of a string `s`. -/
@[book "def:kolm-complexity"]
def kolmHat (s : List Bool) : List Bool := List.replicate s.length true ++ false :: s

theorem kolmHat_length (s : List Bool) : (kolmHat s).length = 2 * s.length + 1 := by
  simp only [kolmHat, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- The number of leading `1`s of a string, and the rest of the string. -/
def kolmCount : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: q => (0, false :: q)
  | true :: q => ((kolmCount q).1 + 1, (kolmCount q).2)

/-- Split a string of the form `ŝ p` into `s` and `p`, and fail on other strings. -/
def kolmSplit (q : List Bool) : Option (List Bool × List Bool) :=
  match kolmCount q with
  | (n, false :: r) => if n ≤ r.length then some (r.take n, r.drop n) else none
  | _ => none

theorem kolmCount_hat (n : ℕ) (r : List Bool) :
    kolmCount (List.replicate n true ++ false :: r) = (n, false :: r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, kolmCount, ih]

theorem kolmSplit_hat (s p : List Bool) : kolmSplit (kolmHat s ++ p) = some (s, p) := by
  have h : kolmHat s ++ p = List.replicate s.length true ++ false :: (s ++ p) := by
    simp only [kolmHat, List.append_assoc, List.cons_append]
  rw [kolmSplit, h, kolmCount_hat]
  simp

/-! ### Machines and complexity -/

/-- A machine: a partial function `M` on strings with `M(p) = str(f(num(p)))` for a partial
computable `f : ℕ →. ℕ`. -/
@[book "def:kolm-complexity"]
def KolmMachine (M : List Bool →. List Bool) : Prop :=
  ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ p, M p = (f (kolmNum p)).map kolmStr

/-- The complexity `C_M(x)`: the least length of an `M`-description of `x`, or `⊤` when there is
none. -/
@[book "def:kolm-complexity"]
noncomputable def kolmC (M : List Bool →. List Bool) (x : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : x ∈ M p), (p.length : ℕ∞)

/-- The machine `M_e(p) = str(φ_e(num(p)))`. -/
@[book "def:kolm-complexity"]
def kolmM (e : ℕ) (p : List Bool) : Part (List Bool) := (haltPhi e (kolmNum p)).map kolmStr

/-- The universal machine: `U(ê p) = M_e(p)`, where `ê` is the code of `str(e)`, and `U` is
undefined on strings not of this form. -/
@[book "def:kolm-complexity"]
def kolmU (q : List Bool) : Part (List Bool) :=
  match kolmSplit q with
  | some (s, p) => kolmM (kolmNum s) p
  | none => Part.none

/-- The Kolmogorov complexity `C(x) = C_U(x)`. -/
@[book "def:kolm-complexity"]
noncomputable def kolmComplexity (x : List Bool) : ℕ∞ := kolmC kolmU x

theorem kolmU_hat (e : ℕ) (p : List Bool) : kolmU (kolmHat (kolmStr e) ++ p) = kolmM e p := by
  unfold kolmU
  rw [kolmSplit_hat]
  exact congrArg (kolmM · p) (kolmNum_str e)

/-- The invariance theorem with the constant `|ê| = 2⌊log₂(e + 1)⌋ + 1` for an index `e` of the
machine. -/
@[book "thm:kolm-invariance"]
theorem kolm_invariance_index (M : List Bool →. List Bool) (e : ℕ) (hM : ∀ p, M p = kolmM e p)
    (x : List Bool) :
    kolmComplexity x ≤ kolmC M x + ((2 * Nat.log 2 (e + 1) + 1 : ℕ) : ℕ∞) := by
  unfold kolmComplexity kolmC
  rw [ENat.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENat.iInf_add]
  refine le_iInf fun hp => ?_
  refine (iInf₂_le (kolmHat (kolmStr e) ++ p) ?_).trans ?_
  · rw [kolmU_hat, ← hM]
    exact hp
  · rw [List.length_append, kolmHat_length, kolmStr_length]
    exact_mod_cast (Nat.add_comm _ _).le

/-- The invariance theorem: every machine `M` has a constant `c_M` with `C(x) ≤ C_M(x) + c_M`. -/
@[book "thm:kolm-invariance"]
theorem kolm_invariance {M : List Bool →. List Bool} (hM : KolmMachine M) :
    ∃ c : ℕ, ∀ x, kolmComplexity x ≤ kolmC M x + c := by
  obtain ⟨f, hf, hMf⟩ := hM
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨_, kolm_invariance_index M (encode c) fun p => ?_⟩
  rw [hMf, kolmM, haltPhi, Denumerable.ofNat_encode, hc]

/-- Part 1 of the upper bounds: `C(x) ≤ |x| + c`.

Partial: Part 2, the bound `C(f(x)) ≤ C(x) + c_f` for a computable `f`, is left out. -/
@[book "prop:kolm-upper"]
theorem kolm_upper : ∃ c : ℕ, ∀ x, kolmComplexity x ≤ x.length + c := by
  obtain ⟨c, hc⟩ := kolm_invariance (M := fun p => Part.some p)
    ⟨fun n => Part.some n, Partrec.some, fun p => by
      change Part.some p = (Part.some (kolmNum p)).map kolmStr
      rw [Part.map_some, kolmStr_num]⟩
  refine ⟨c, fun x => (hc x).trans (add_le_add ?_ le_rfl)⟩
  unfold kolmC
  exact iInf₂_le (f := fun (p : List Bool) (_ : x ∈ Part.some p) => (p.length : ℕ∞)) x
    (Part.mem_some x)

/-! ### Incompressible strings -/

/-- `x` is `c`-incompressible: `C(x) ≥ |x| - c`. -/
@[book "def:kolm-incompressible"]
def KolmIncompressibleC (c : ℕ) (x : List Bool) : Prop :=
  ((x.length - c : ℕ) : ℕ∞) ≤ kolmComplexity x

/-- `x` is incompressible: `C(x) ≥ |x|`. -/
@[book "def:kolm-incompressible"]
def KolmIncompressible (x : List Bool) : Prop := (x.length : ℕ∞) ≤ kolmComplexity x

/-! ### Prefix-free machines and the halting probability -/

/-- A prefix-free machine: a machine whose domain has no string that is a proper prefix of
another. -/
@[book "def:kolm-prefix-free"]
def KolmPrefixFree (M : List Bool →. List Bool) : Prop :=
  KolmMachine M ∧ ∀ p q, (M p).Dom → (M q).Dom → p <+: q → p = q

/-- `K_M(x)`, the least length of a description of `x` by a prefix-free machine `M`, or `⊤`. -/
@[book "def:kolm-prefix-free"]
noncomputable def kolmK (M : List Bool →. List Bool) (x : List Bool) : ℕ∞ := kolmC M x

/-- The halting probability `Ω_M = ∑_{p ∈ dom M} 2^{-|p|}`, as a sum in `ℝ≥0∞`. -/
@[book "def:kolm-omega"]
noncomputable def kolmOmega (M : List Bool →. List Bool) : ℝ≥0∞ :=
  ∑' p : {p : List Bool // (M p).Dom}, (2 : ℝ≥0∞)⁻¹ ^ p.1.length

/-! ### Uses -/

/-- There are infinitely many prime numbers. -/
@[book "prop:kolm-primes"]
theorem kolm_primes : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime

end Math3.F5
