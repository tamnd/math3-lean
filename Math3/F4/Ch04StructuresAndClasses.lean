/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Tactic.TypeStar
import Math3.Core

/-!
# F4 Chapter 4: structures and classes

This module states and proves the results of Chapter 4 of the volume F4.

The chapter is about structures, subtypes, type classes, instances, coercions and the algebraic
hierarchy of Mathlib. Most of its notions are commands or procedures of Lean and not declarations.
The one notion with a Lean form of its own is the subtype. The group made from a monoid with left
inverses, the cast of a sum and the axioms of a vector space for a module over a field are a
definition of the text or lemmas of Mathlib, and the book gives them no tie.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F4

/-- **Definition (Subtype).** The subtype `{x : α // p x}` is the structure `Subtype p`, with two
fields: `val : α` and `property : p val`. -/
@[book "def:cls-subtype"]
abbrev SubtypeOf {α : Type*} (p : α → Prop) : Type _ :=
  {x : α // p x}

/-- A value of the subtype is a pair of a value and a proof, and the two fields give them back. -/
theorem SubtypeOf.val_mk {α : Type*} (p : α → Prop) (a : α) (h : p a) :
    (⟨a, h⟩ : SubtypeOf p).val = a ∧ (⟨a, h⟩ : SubtypeOf p).property = h :=
  ⟨rfl, rfl⟩

end Math3.F4
