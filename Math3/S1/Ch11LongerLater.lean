/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Math3.Core

/-!
# S1 Chapter 11: Longer, shorter, earlier, later

Each thing has a length, a real number. A first thing is longer than a second thing when its
length is greater.
-/

namespace Math3.S1

/-- **Proposition (Longer than a longer thing).** If a first thing is longer than a second thing,
and the second thing is longer than a third thing, then the first thing is longer than the third
thing. -/
@[book "prop:longer-chain"]
theorem longer_chain {Thing : Type*} (length : Thing → ℝ) {first second third : Thing}
    (h₁ : length second < length first) (h₂ : length third < length second) :
    length third < length first :=
  h₂.trans h₁

end Math3.S1
