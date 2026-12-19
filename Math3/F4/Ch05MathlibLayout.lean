/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Order.Basic
import Math3.Core

/-!
# F4 Chapter 5: the layout of Mathlib

This module states and proves the results of Chapter 5 of the volume F4.

The chapter is about the files, the imports, the namespaces and the names of Mathlib. Most of its
notions are about files and names, not declarations. The one result with a Lean form is that the
dot notation `h.le` for `h : a < b` is the term `le_of_lt h`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F4

/-- **Proposition (`h.le` is `le_of_lt h`).** Let `a b` be elements of a preorder and `h : a < b`.
Then `h.le` is the term `le_of_lt h`. The proof is `rfl`: `LT.lt.le` is an alias of `le_of_lt`.
-/
@[book "prop:mlib-dot-notation"]
theorem lt_le_eq_le_of_lt {α : Type*} [Preorder α] {a b : α} (h : a < b) :
    h.le = le_of_lt h :=
  rfl

end Math3.F4
