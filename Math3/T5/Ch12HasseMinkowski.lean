/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Math3.Core

/-!
# T5 Local Fields, Chapter 12: The Hasse-Minkowski theorem

This file states the chapter on the Hasse-Minkowski theorem. It covers:

* the numbers $8b + 7$ that are not sums of three squares.

Not stated here: the product formula, the free place and the given symbols, the even sets, the
theorem of Hasse and Minkowski, Meyer's theorem, the values and the equivalence at all places,
the forms with given invariants, the other direction of the theorem on three squares, the lemma
of Davenport and Cassels, the triangular numbers, the theorem of Lind and Reichardt, the forms
that are equivalent at each place but not over the integers, the descent for a conic, Hasse's
theorem for global fields, and the map to an elliptic curve. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.T5

/-- **Three squares.** Let $n \geq 1$ be a whole number. Then $n = x^2 + y^2 + z^2$ has a
solution with $x, y, z \in \mathbb{Z}$ if and only if $n$ does not have the form
$4^a(8b + 7)$ with $a, b \geq 0$.

In Lean: the squares modulo $8$ are $0$, $1$ and $4$, and no sum of three of them is $7$.

Partial: only that $8b + 7$ is not a sum of three squares, the case $a = 0$ of one direction. -/
@[book "thm:lhmk-three-squares"]
theorem lhmk_three_squares (b : ℕ) : ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 8 * b + 7 := by
  rintro ⟨x, y, z, h⟩
  have key : ∀ u v w : ZMod 8, u ^ 2 + v ^ 2 + w ^ 2 ≠ 7 := by decide
  apply key x y z
  have := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast [show (8 : ZMod 8) = 0 from rfl] at this
  simpa using this

end Math3.T5
