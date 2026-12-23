/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Math3.Core

/-!
# G12 Lie Groups, Chapter 4: The Lie correspondence

This file states the chapter on the Lie correspondence. It covers:

* the spin group, as Mathlib's spin group in a Clifford algebra.

Not stated here: maps into an integral manifold, subalgebras and connected Lie subgroups,
homomorphisms with a bijective differential, the universal covering group, the fundamental group of
a Lie group, the integration of homomorphisms, simply connected groups with the same algebra, when a
homomorphism descends, the integration of an action by derivations, Lie's third theorem, the groups
with a given algebra, the spin group as a covering group, the coverings in low dimension, the
universal covering group of `SL(2, ℝ)`, the representations of `SU(n)` and of `SL(n, ℂ)`, and the
algorithm for the lift. The handbook gives the reasons. The Lean exercise of the chapter, on the
kernel of the action of the unit quaternions, is in `Math3.Exercises.G12.Ch04LieCorrespondence`. -/

namespace Math3.G12

/-- **The spin group.** Let `n ≥ 3`. The spin group `Spin(n)` is the universal covering group of
`SO(n)`.

In Lean: Mathlib's `spinGroup` in the Clifford algebra of the quadratic form `x₁² + ... + xₙ²`
on `ℝⁿ`.

Partial: that this group is the universal covering group of `SO(n)` for `n ≥ 3` is not stated
here. -/
@[book "def:lcor-spin"]
abbrev Spin (n : ℕ) :
    Submonoid (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))) :=
  spinGroup (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))

end Math3.G12
