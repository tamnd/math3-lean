/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Probability.Independence.Basic
import Math3.Core

/-!
# D4 Chapter 11: k-wise independence

This module states the definition of `k`-wise independence of Chapter 11 of the volume D4, with
the independence of a family of random variables from Mathlib, and proves that a `k`-wise
independent family is `j`-wise independent for `j ≤ k` and that an independent family is `k`-wise
independent for every `k`.

Not stated here: the method of conditional expectations and its algorithms, Maker-Breaker games,
pessimistic estimators, the sample spaces of pairwise and `k`-wise independent variables and the
lower bound on their size.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D4

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]

/-- Book: let `k ≥ 1` be an integer. Random variables `X_1, …, X_n` on one probability space are
`k`-wise independent if each subfamily of at most `k` of them is a family of independent random
variables.

The family is indexed by any type `ι` in place of `[n]`, and the measure `P` is any measure. The
case `k = 0` is allowed; every family is `0`-wise independent. -/
@[book "def:drnd-k-wise"]
def IsKWiseIndepBook (k : ℕ) (Y : ∀ i, Ω → β i) (P : Measure Ω) : Prop :=
  ∀ s : Finset ι, s.card ≤ k → iIndepFun (fun i : s => Y i) P

/-- A `k`-wise independent family is `j`-wise independent for `j ≤ k`. -/
theorem IsKWiseIndepBook.mono {j k : ℕ} {Y : ∀ i, Ω → β i} {P : Measure Ω}
    (h : IsKWiseIndepBook k Y P) (hjk : j ≤ k) : IsKWiseIndepBook j Y P :=
  fun s hs => h s (hs.trans hjk)

/-- An independent family is `k`-wise independent for every `k`. -/
theorem isKWiseIndepBook_of_iIndepFun {Y : ∀ i, Ω → β i} {P : Measure Ω} (h : iIndepFun Y P)
    (k : ℕ) : IsKWiseIndepBook k Y P :=
  fun _ _ => h.precomp Subtype.val_injective

end Math3.D4
