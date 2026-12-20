/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A3.Ch11FreeGroups

/-!
# A3 Groups, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of A3 Groups, stated in
`Math3.Exercises.A3.Ch11FreeGroups`. Each proof here is complete.
-/

namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

/-- Solution of the exercise `exr:pres-torsion-free`. A free group has unique roots: from
`w^n = 1^n` with `n ≠ 0` it follows that `w = 1`. -/
@[book "exr:pres-torsion-free"]
theorem presTorsionFree : PresTorsionFree := by
  intro S w hw n hn h
  exact hw (HasUniqueRoots.pow_left_injective hn.ne' (h.trans (one_pow n).symm))

/-- Solution of the exercise `exr:pres-universal-unique`. The universal property of `G` gives
`φ : G → F(S)` with `φ ∘ ι = of`, and that of `F(S)` gives `ψ : F(S) → G` with `ψ ∘ of = ι`. The
composites fix the generators, so by the uniqueness parts they are the identities. -/
@[book "exr:pres-universal-unique"]
theorem presUniversalUnique : PresUniversalUnique := by
  intro S G _ ι hu
  obtain ⟨φ, hφ, -⟩ := hu (FreeGroup S) FreeGroup.of
  obtain ⟨χ, -, hχ⟩ := hu G ι
  let ψ : FreeGroup S →* G := FreeGroup.lift ι
  have h1 : φ.comp ψ = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun s => by simp [ψ, hφ]
  have h2 : ψ.comp φ = MonoidHom.id G := by
    rw [hχ (ψ.comp φ) (fun s => by simp [ψ, hφ]), hχ (MonoidHom.id G) (fun s => rfl)]
  exact ⟨MonoidHom.toMulEquiv ψ φ h1 h2, fun s => FreeGroup.lift_apply_of⟩

/-- Solution of the exercise `exr:pres-abelianize-free`. The free abelian group on `Fin n` is the
abelianization of `F_n`, and it is isomorphic to the finitely supported functions
`Fin n →₀ ℤ`, which are all the functions `Fin n → ℤ`. -/
@[book "exr:pres-abelianize-free"]
theorem presAbelianizeFree : PresAbelianizeFree := fun n =>
  ⟨AddEquiv.toMultiplicative ((FreeAbelianGroup.equivFinsupp (Fin n)).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv)⟩

end Math3.Solutions.A3
