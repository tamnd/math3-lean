/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Math3.Core

/-!
# G7 Chapter 10: Grassmannians

The statements of Chapter 10 of G7 Algebraic Varieties. A subspace `W` of `kⁿ` of dimension `r`
is described by an `r × n` matrix `M` whose rows are a basis of `W`. Its Plücker coordinates are
the `r × r` minors `p_I(M)`, one for each set `I` of `r` columns, and `[p_I(M)]_I` is a point of
`ℙ k (I ↦ k)`. The Grassmannian `Gr(r, n)` of the subspaces is also used directly, as the
subspaces of `kⁿ` of dimension `r`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.G7

open scoped LinearAlgebra.Projectivization

variable {k : Type*} [Field k] {n : ℕ}

/-- The sets `I ⊆ {0, …, n - 1}` with `r` elements, the indices of the Plücker coordinates. -/
abbrev GrsmIndex (n r : ℕ) : Type := {I : Finset (Fin n) // I.card = r}

/-- The Plücker coordinates `p_I(M)` of an `r × n` matrix `M`: the minor with the columns in `I`,
in increasing order. -/
noncomputable def grsmPlucker {r : ℕ} (M : Matrix (Fin r) (Fin n) k) : GrsmIndex n r → k :=
  fun I => (M.submatrix id (I.1.orderEmbOfFin I.2)).det

/-- The Grassmannian variety `Gr(r, n) ⊆ ℙᴺ`, the image of the Plücker embedding
`W ↦ [p_I(W)]_I`. A point is `[p_I(M)]` for a matrix `M` with `p(M) ≠ 0`, that is with independent
rows, whose rows span `W`.

In Lean: the bounds `0 < r < n` are not part of the definition, and `ℙᴺ` is `ℙ` of the functions
on the index sets `I`. That the image is a projective variety is not stated. -/
@[book "def:grsm-variety"]
def grsmVariety (r n : ℕ) : Set (ℙ k (GrsmIndex n r → k)) :=
  {q | ∃ (M : Matrix (Fin r) (Fin n) k) (h : grsmPlucker M ≠ 0), q = Projectivization.mk k _ h}

/-- The Plücker relations for `r = 2`: for two rows `u` and `v` and `p_ij = u_i v_j - u_j v_i`,
`p_ab p_cd - p_ac p_bd + p_ad p_bc = 0`. So the image of `Gr(2, n)` lies in the zero set of these
forms.

In Lean: for `r = 2` the Plücker coordinates `p_ij` satisfy the relation, for all `i` and `j`.

Partial: The injectivity of the Plücker map, the closedness of its image and, for `r = 2`, the claim
that each common zero of the forms is in the image are left out. -/
theorem grsm_plucker_relation (u v : Fin n → k) (a b c d : Fin n) :
    (u a * v b - u b * v a) * (u c * v d - u d * v c) -
        (u a * v c - u c * v a) * (u b * v d - u d * v b) +
      (u a * v d - u d * v a) * (u b * v c - u c * v b) = 0 := by
  ring

/-- The Klein quadric: the Plücker coordinates of a line of `ℙ³`, spanned by `[u]` and `[v]`,
satisfy `Q = p₀₁p₂₃ - p₀₂p₁₃ + p₀₃p₁₂ = 0`.

In Lean: the inclusion `Gr(2, 4) ⊆ V(Q)` in coordinates.

Partial: The equality `Gr(2, 4) = V(Q)`, the smoothness of `V(Q)`, part 2 (lines that meet) and part
3 (the planes in `V(Q)`) are left out. -/
theorem grsm_klein (u v : Fin 4 → k) :
    (u 0 * v 1 - u 1 * v 0) * (u 2 * v 3 - u 3 * v 2) -
        (u 0 * v 2 - u 2 * v 0) * (u 1 * v 3 - u 3 * v 1) +
      (u 0 * v 3 - u 3 * v 0) * (u 1 * v 2 - u 2 * v 1) = 0 :=
  grsm_plucker_relation u v 0 1 2 3

/-- The flag variety `Fl(r₁, …, r_m; n)`: the chains `W₁ ⊆ ⋯ ⊆ W_m` of subspaces of `kⁿ` with
`dim Wᵢ = rᵢ`.

In Lean: a flag is a monotone family of subspaces, not a point of a product of Grassmannians, and
the bounds `0 < r₁ < ⋯ < r_m < n` are not part of the definition. -/
@[book "def:grsm-flag"]
def grsmFlag {m : ℕ} (r : Fin m → ℕ) : Set (Fin m → Submodule k (Fin n → k)) :=
  {W | Monotone W ∧ ∀ i, Module.finrank k (W i) = r i}

/-- The subspace `Eᵢ = ⟨eᵢ, …, e_{n-1}⟩` of the vectors whose first `i` entries are `0`. -/
def grsmE (n i : ℕ) : Submodule k (Fin n → k) where
  carrier := {v | ∀ j : Fin n, (j : ℕ) < i → v j = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw j hj := by rw [Pi.add_apply, hv j hj, hw j hj, add_zero]
  smul_mem' c v hv j hj := by rw [Pi.smul_apply, hv j hj, smul_zero]

/-- The Schubert cell `C_I`: the subspaces `W ∈ Gr(r, n)` for which the numbers `i` with
`W ∩ Eᵢ ≠ W ∩ Eᵢ₊₁` are the elements of `I`.

In Lean: `Gr(r, n)` is the set of the subspaces of dimension `r`, and `I` is any subset of
`{0, …, n - 1}`.

Partial: The Schubert variety `X_I`, the closure of `C_I`, is left out. -/
@[book "def:grsm-schubert"]
def grsmSchubertCell (r : ℕ) (I : Finset (Fin n)) : Set (Submodule k (Fin n → k)) :=
  {W | Module.finrank k W = r ∧
    ∀ i : Fin n, i ∈ I ↔ W ⊓ grsmE n i ≠ W ⊓ grsmE n ((i : ℕ) + 1)}

end Math3.G7
