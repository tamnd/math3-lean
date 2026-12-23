/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G13.Ch06Proper

/-!
# G13 Schemes, Chapter 6: solutions

The solution of the Lean exercise of Chapter 6 of G13 Schemes, stated in
`Math3.Exercises.G13.Ch06Proper`. The proof here is complete.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Math3.Solutions.G13

open Math3.Exercises.G13

/-- Solution of the exercise `exr:vlc-lean`.
A closed immersion is a monomorphism, so its diagonal is an isomorphism and it is
separated. Each base change is a closed immersion, so it is a closed map. A closed immersion is
locally of finite type. Mathlib has these three facts as instances. -/
@[book "exr:vlc-lean"]
theorem vlcLean : VlcLean.{u} := by
  delta VlcLean
  intro X Y f _
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end Math3.Solutions.G13
