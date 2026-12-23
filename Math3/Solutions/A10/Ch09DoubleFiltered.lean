/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A10.Ch09DoubleFiltered

/-!
# A10 Homological Algebra, Chapter 9: solutions

The solution of the Lean exercise of Chapter 9 of A10 Homological Algebra, stated in
`Math3.Exercises.A10.Ch09DoubleFiltered`. The proof here is complete.
-/

namespace Math3.Solutions.A10

open Math3.Exercises.A10

/-- Solution of the exercise `exr:dbcx-lean`.
Let $D(a, b) = 0$. Then $a = du$ for some $u$, and $d(b + fu) = db + fa = 0$. So
$b + fu = dv$, and $D(-u, v) = (a, b)$. The other inclusion is $DD = 0$. -/
@[book "exr:dbcx-lean"]
theorem dbcxLean : DbcxLean := by
  delta DbcxLean
  intro A B _ _ d e f hd he hf
  rintro ⟨a, b⟩
  constructor
  · intro h
    have h1 : d a = 0 := by simpa using congrArg Prod.fst h
    have h2 : f a + e b = 0 := congrArg Prod.snd h
    obtain ⟨u, rfl⟩ := (hd a).1 h1
    obtain ⟨v, hv⟩ := (he (b + f u)).1 (by
      rw [map_add, ← hf, add_comm]; exact h2)
    exact ⟨(-u, v), by simp [hv]⟩
  · rintro ⟨⟨u, v⟩, h⟩
    have ha : a = -d u := (congrArg Prod.fst h).symm
    have hb : b = f u + e v := (congrArg Prod.snd h).symm
    have h1 : d (d u) = 0 := (hd _).2 ⟨u, rfl⟩
    have h2 : e (e v) = 0 := (he _).2 ⟨v, rfl⟩
    simp [ha, hb, h1, h2, hf]

end Math3.Solutions.A10
