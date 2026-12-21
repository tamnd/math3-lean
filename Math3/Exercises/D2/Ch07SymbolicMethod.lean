/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Nat.Fib.Basic
import Math3.D2.Ch07SymbolicMethod
import Math3.Core

/-!
# D2 Combinatorics, Chapter 7: exercises

The Lean form of the Lean exercise of Chapter 7 of D2 Combinatorics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solution is in `Math3.Solutions.D2.Ch07SymbolicMethod`.
-/

namespace Math3.Exercises.D2

open Finset

/-- **Exercise (compositions with parts 1 and 2).** Let `a_{n,k}` be the number of compositions of
`n` with parts in `{1, 2}` and exactly `k` parts equal to 2. Show that `∑_{n,k} a_{n,k} x^n u^k =
1/(1 - x - u x^2)`, that `a_{n,k} = C(n-k, k)`, and deduce `F_{n+1} = ∑_k C(n-k, k)`.

In Lean: the identity `F_{n+1} = ∑_k C(n-k, k)` of part 2. The series of part 1 and the count
`a_{n,k}` are not stated. -/
@[book "exr:smb-parts-one-two"]
def SmbPartsOneTwo : Prop :=
  ∀ n : ℕ, Nat.fib (n + 1) = ∑ k ∈ range (n + 1), (n - k).choose k

/-- Replace `sorry` by your proof. -/
theorem smbPartsOneTwo : SmbPartsOneTwo := by
  sorry

end Math3.Exercises.D2
