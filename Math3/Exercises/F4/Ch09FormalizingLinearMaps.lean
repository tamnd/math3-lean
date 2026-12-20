/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.Core

/-!
# F4 Formal Mathematics, Chapter 9: exercises

The Lean form of the exercises of Chapter 9 of F4 Formal Mathematics. Each exercise is a `def` of
type `Prop` that carries the label of the book, and next to it a stub with `sorry` for you to fill
in. The solutions are in `Math3.Solutions.F4.Ch09FormalizingLinearMaps`.

The definitions of Section 9.2 come first: the structure `LinMap` of linear maps, its coercion to
functions, the identity, the composite, and the two translations `LinMap.toLinearMap` and
`LinMap.ofLinearMap` to and from the linear maps `V →ₗ[K] W` of Mathlib. The predicate
`IsIsomorphism` of the last exercise comes with them.
-/

open Module Matrix

namespace Math3.Exercises.F4

/-- A linear map from `V` to `W` over `K`, the structure `F4.LinMap` of Section 9.2. -/
structure LinMap (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  /-- The function of the map. -/
  toFun : V → W
  /-- The map respects sums. -/
  map_add : ∀ u v, toFun (u + v) = toFun u + toFun v
  /-- The map respects multiples. -/
  map_smul : ∀ (c : K) (v : V), toFun (c • v) = c • toFun v

namespace LinMap

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

instance : CoeFun (LinMap K V W) (fun _ => V → W) := ⟨LinMap.toFun⟩

/-- The identity map. -/
def id : LinMap K V V where
  toFun v := v
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- The composite `S ∘ T` of two maps. -/
def comp (S : LinMap K W U) (T : LinMap K V W) : LinMap K V U where
  toFun v := S (T v)
  map_add u v := by
    rw [T.map_add, S.map_add]
  map_smul c v := by
    rw [T.map_smul, S.map_smul]

/-- The same map as a linear map of Mathlib. -/
def toLinearMap (T : LinMap K V W) : V →ₗ[K] W where
  toFun := T
  map_add' := T.map_add
  map_smul' := T.map_smul

/-- A linear map of Mathlib as a `LinMap`. -/
def ofLinearMap (T : V →ₗ[K] W) : LinMap K V W where
  toFun := T
  map_add := T.map_add
  map_smul := T.map_smul

end LinMap

/-- An isomorphism in the sense of A1: a bijective linear map. -/
def IsIsomorphism {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (T : V →ₗ[K] W) : Prop :=
  Function.Bijective T

/-- **Exercise (five formal statements).** Write five formal statements as definitions of type
`Prop`, without proofs, and check each with `#check`. (a) If `T v₀ = w`, then `T v = w` exactly
when `v - v₀` is in the kernel. (b) The first half of the dimension bounds: an injective map from
`V` to `W` gives `dim V ≤ dim W`. (c) The map from a basis indexed by `Fin n`. (d) The inverse of
a bijective linear map is linear. (e) Similar matrices have the same trace.

In Lean: the statement holds the five statements, so a proof proves all five. -/
@[book "exr:fla-state-five"]
def FlaStateFive : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
    (∀ (T : V →ₗ[K] W) (v₀ v : V) (w : W), T v₀ = w → (T v = w ↔ v - v₀ ∈ LinearMap.ker T)) ∧
    (FiniteDimensional K V → FiniteDimensional K W →
      ∀ T : V →ₗ[K] W, Function.Injective T → finrank K V ≤ finrank K W) ∧
    (∀ (n : ℕ) (b : Module.Basis (Fin n) K V) (w : Fin n → W),
      ∃! T : V →ₗ[K] W, ∀ i, T (b i) = w i) ∧
    (∀ T : V →ₗ[K] W, Function.Bijective T →
      ∃ S : W →ₗ[K] V, (∀ w, T (S w) = w) ∧ ∀ v, S (T v) = v) ∧
    ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) K), IsUnit P → (P⁻¹ * A * P).trace = A.trace

/-- Replace `sorry` by your proof. -/
theorem flaStateFive : FlaStateFive := by
  sorry

/-- **Exercise (read a statement).** Which statement of A1 does the Lean text
`theorem claim (T : V →ₗ[K] V) (h : Function.Injective T) : Function.Surjective T` try to
formalize? It is false. Which hypothesis is missing? Give a map that shows that it is false without
that hypothesis.

In Lean: the statement asks for an injective linear map on the sequences `ℕ → ℚ` that is not
surjective. -/
@[book "exr:fla-read-statement"]
def FlaReadStatement : Prop :=
  ∃ T : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ), Function.Injective T ∧ ¬Function.Surjective T

/-- Replace `sorry` by your proof. -/
theorem flaReadStatement : FlaReadStatement := by
  sorry

/-- **Exercise (evaluate with matrices).** Guess what each line prints. Then run it with
`open Matrix` above it, and compare: `#eval !![1, 2; 3, 4] *ᵥ ![2, -1]`;
`#eval (!![1, 2; 3, 4] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)`;
`#eval (Matrix.mulVecLin !![1, 2; 3, 4] : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) ![2, 5]`.

In Lean: the statement holds the three values over `ℚ`. -/
@[book "exr:fla-eval-matrix"]
def FlaEvalMatrix : Prop :=
  (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![2, -1] = ![0, 2] ∧
    (!![1, 2; 3, 4] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 1; 4, 3] ∧
    (Matrix.mulVecLin !![1, 2; 3, 4] : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) ![2, 5] = ![12, 26]

/-- Replace `sorry` by your proof. -/
theorem flaEvalMatrix : FlaEvalMatrix := by
  sorry

/-- **Exercise (members of the kernel and the image).** Let
`M : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)` be `Matrix.mulVecLin !![1, -1, 1; 0, 1, 1]`. Prove
`![2, 1, -1] ∈ LinearMap.ker M` and `![1, 0] ∈ LinearMap.range M`, as in Section 9.3. -/
@[book "exr:fla-ker-member"]
def FlaKerMember : Prop :=
  ![2, 1, -1] ∈ LinearMap.ker (Matrix.mulVecLin !![(1 : ℚ), -1, 1; 0, 1, 1]) ∧
    ![1, 0] ∈ LinearMap.range (Matrix.mulVecLin !![(1 : ℚ), -1, 1; 0, 1, 1])

/-- Replace `sorry` by your proof. -/
theorem flaKerMember : FlaKerMember := by
  sorry

/-- **Exercise (the rule for linear combinations).** Prove the rule for linear combinations for
`LinMap`. First prove `T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i)` for a finset `s`, by induction on
`s` with `Finset.induction_on`, using only `map_add` and `map_zero`. Then prove
`T (∑ i, c i • v i) = ∑ i, c i • T (v i)` for `c : Fin n → K` and `v : Fin n → V`.

In Lean: the statement holds the two rules. -/
@[book "exr:fla-linear-map-rules"]
def FlaLinearMapRules : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : LinMap K V W),
    (∀ (ι : Type) (s : Finset ι) (f : ι → V), T (∑ i ∈ s, f i) = ∑ i ∈ s, T (f i)) ∧
    ∀ (n : ℕ) (c : Fin n → K) (v : Fin n → V), T (∑ i, c i • v i) = ∑ i, c i • T (v i)

/-- Replace `sorry` by your proof. -/
theorem flaLinearMapRules : FlaLinearMapRules := by
  sorry

/-- **Exercise (the kernel of a projection).** Define the projection
`proj : LinMap K (K × K) (K × K)` with `proj (x, y) = (x, 0)`. Prove that its kernel, in the sense
of `{v | proj v = 0}`, is `{p | p.1 = 0}`, and that its image is `{p | p.2 = 0}`.

In Lean: the statement asks for the projection, and holds the two facts for each map with these
values. -/
@[book "exr:fla-projection-kernel"]
def FlaProjectionKernel : Prop :=
  ∀ (K : Type) [Field K],
    (∃ proj : LinMap K (K × K) (K × K), ∀ p, proj p = (p.1, 0)) ∧
    ∀ proj : LinMap K (K × K) (K × K), (∀ p, proj p = (p.1, 0)) →
      {v | proj v = 0} = {p | p.1 = 0} ∧ {w | ∃ p, proj p = w} = {p | p.2 = 0}

/-- Replace `sorry` by your proof. -/
theorem flaProjectionKernel : FlaProjectionKernel := by
  sorry

/-- **Exercise (rotations).** Define `ofMatrix A : LinMap K (Fin n → K) (Fin m → K)` for a
matrix `A`, with the values `A *ᵥ x`. Then define the rotation `rot θ` of the plane by the matrix
with the rows `(cos θ, -sin θ)` and `(sin θ, cos θ)`. Prove that `rot θ` sends `![1, 0]` to
`![Real.cos θ, Real.sin θ]`, and that `rot θ (rot φ x) = rot (θ + φ) x`.

In Lean: the statement asks for `ofMatrix` over `ℝ`, and holds the two facts for each family of
maps `rot` with these values. -/
@[book "exr:fla-rotation"]
def FlaRotation : Prop :=
  (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      ∃ T : LinMap ℝ (Fin n → ℝ) (Fin m → ℝ), ∀ x, T x = A *ᵥ x) ∧
    ∀ rot : ℝ → LinMap ℝ (Fin 2 → ℝ) (Fin 2 → ℝ),
      (∀ θ x, rot θ x = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] *ᵥ x) →
      (∀ θ, rot θ ![1, 0] = ![Real.cos θ, Real.sin θ]) ∧
        ∀ θ φ x, rot θ (rot φ x) = rot (θ + φ) x

/-- Replace `sorry` by your proof. -/
theorem flaRotation : FlaRotation := by
  sorry

/-- **Exercise (the zero map).** Define the zero map as a `LinMap K V W`. Prove that its kernel is
`Set.univ` and its image is `{0}`. Which example of A1 states these two facts? What do they give
in the rank-nullity theorem?

In Lean: the statement asks for the zero map, and holds the two facts for each map with the value
`0`. -/
@[book "exr:fla-zero-map"]
def FlaZeroMap : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
    (∃ Z : LinMap K V W, ∀ v, Z v = 0) ∧
    ∀ Z : LinMap K V W, (∀ v, Z v = 0) →
      {v | Z v = 0} = Set.univ ∧ {w | ∃ v, Z v = w} = {0}

/-- Replace `sorry` by your proof. -/
theorem flaZeroMap : FlaZeroMap := by
  sorry

/-- **Exercise (the translations and the identity).** Prove that `toLinearMap` of Section 9.2
sends `LinMap.id` to `LinearMap.id`, and that `ofLinearMap` sends `S ∘ₗ T` to
`(ofLinearMap S).comp (ofLinearMap T)`. Explain why `rfl` proves both.

In Lean: the statement holds the two equations. -/
@[book "exr:fla-equiv-id"]
def FlaEquivId : Prop :=
  ∀ (K V W U : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U],
    (LinMap.id : LinMap K V V).toLinearMap = LinearMap.id ∧
    ∀ (S : W →ₗ[K] U) (T : V →ₗ[K] W),
      LinMap.ofLinearMap (S ∘ₗ T) = (LinMap.ofLinearMap S).comp (LinMap.ofLinearMap T)

/-- Replace `sorry` by your proof. -/
theorem flaEquivId : FlaEquivId := by
  sorry

/-- **Exercise (the dimension bounds).** Prove both halves of the dimension bounds from the
rank-nullity theorem of Section 9.6, without the lemmas of Mathlib on injective and surjective
maps: if `T` is injective, then `finrank K V ≤ finrank K W`; if `T` is surjective, then
`finrank K W ≤ finrank K V`. -/
@[book "exr:fla-dimension-bounds"]
def FlaDimensionBounds : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] W),
    (Function.Injective T → finrank K V ≤ finrank K W) ∧
      (Function.Surjective T → finrank K W ≤ finrank K V)

/-- Replace `sorry` by your proof. -/
theorem flaDimensionBounds : FlaDimensionBounds := by
  sorry

/-- **Exercise (the map from a basis).** Prove that for a basis `b : Module.Basis (Fin n) K V`
and vectors `w : Fin n → W`, there is exactly one `T : V →ₗ[K] W` with `T (b i) = w i` for each
`i`. Use `Module.Basis.constr`, `Module.Basis.constr_basis` and `Module.Basis.ext`. -/
@[book "exr:fla-map-from-basis"]
def FlaMapFromBasis : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (n : ℕ) (b : Module.Basis (Fin n) K V) (w : Fin n → W),
    ∃! T : V →ₗ[K] W, ∀ i, T (b i) = w i

/-- Replace `sorry` by your proof. -/
theorem flaMapFromBasis : FlaMapFromBasis := by
  sorry

/-- **Exercise (rank-nullity for matrices).** For a matrix `A : Matrix (Fin m) (Fin n) K`, prove
`A.rank + finrank K (LinearMap.ker A.mulVecLin) = n`. Look up the definition of `Matrix.rank`
with `#print` first. Which theorem of A1, Chapter 2 is this? -/
@[book "exr:fla-matrix-rank-nullity"]
def FlaMatrixRankNullity : Prop :=
  ∀ (K : Type) [Field K] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
    A.rank + finrank K (LinearMap.ker A.mulVecLin) = n

/-- Replace `sorry` by your proof. -/
theorem flaMatrixRankNullity : FlaMatrixRankNullity := by
  sorry

/-- **Exercise (a nonzero kernel).** Prove: if `finrank K W < finrank K V`, then each
`T : V →ₗ[K] W` sends some vector `v ≠ 0` to `0`. Use the rank-nullity theorem and
`Submodule.exists_mem_ne_zero_of_ne_bot`. What does this say about a homogeneous system with more
unknowns than equations? -/
@[book "exr:fla-nonzero-kernel"]
def FlaNonzeroKernel : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] W),
    finrank K W < finrank K V → ∃ v, v ≠ 0 ∧ T v = 0

/-- Replace `sorry` by your proof. -/
theorem flaNonzeroKernel : FlaNonzeroKernel := by
  sorry

/-- **Exercise (the inverse is linear).** Prove for `LinMap` that the inverse of a bijective
linear map is linear: for `T : LinMap K V W` and `h : Function.Bijective T`, build
`inverse T h : LinMap K W V` with `toFun := Function.surjInv h.2`. Prove both laws by applying the
injectivity `h.1`.

In Lean: the statement asks for a `LinMap` that is inverse to `T` on both sides. -/
@[book "exr:fla-inverse-linear"]
def FlaInverseLinear : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : LinMap K V W), Function.Bijective T →
    ∃ S : LinMap K W V, (∀ w, T (S w) = w) ∧ ∀ v, S (T v) = v

/-- Replace `sorry` by your proof. -/
theorem flaInverseLinear : FlaInverseLinear := by
  sorry

/-- **Exercise (change of basis).** Formalize the change of basis. For two bases `b` and `b'` of
`V`, indexed by `Fin n`, and an operator `T : V →ₗ[K] V`, let `A` be the matrix of `T` in `b` and
let `P = b.toMatrix b'`. Prove that the matrix of `T` in `b'` is `P⁻¹ A P`. Use
`LinearMap.toMatrix` for the matrices of `T`. Find the lemmas that you need with the searches of
Chapter 6. -/
@[book "exr:fla-change-of-basis"]
def FlaChangeOfBasis : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ)
    (b b' : Module.Basis (Fin n) K V) (T : V →ₗ[K] V),
    LinearMap.toMatrix b' b' T = (b.toMatrix b')⁻¹ * LinearMap.toMatrix b b T * b.toMatrix b'

/-- Replace `sorry` by your proof. -/
theorem flaChangeOfBasis : FlaChangeOfBasis := by
  sorry

/-- **Exercise (Section 6.6 of A1).** Formalize A1, Section 6.6 in full: the definition of an
isomorphism, the inverse of an isomorphism is linear, isomorphic spaces have the same dimension
and back, and the part of the theorem on invertible matrices that A1 proves from "injective is
surjective". Then find the form of each statement in Mathlib, and compare it with yours: its name,
its hypotheses, and its generality.

In Lean: the definition is `IsIsomorphism`, and the statement holds the three results. -/
@[book "exr:fla-section-six"]
def FlaSectionSix : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
    (∀ T : V →ₗ[K] W, IsIsomorphism T →
      ∃ S : W →ₗ[K] V, (∀ w, T (S w) = w) ∧ ∀ v, S (T v) = v) ∧
    (FiniteDimensional K V → FiniteDimensional K W →
      (Nonempty (V ≃ₗ[K] W) ↔ finrank K V = finrank K W)) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      Function.Injective A.mulVecLin ↔ Function.Surjective A.mulVecLin

/-- Replace `sorry` by your proof. -/
theorem flaSectionSix : FlaSectionSix := by
  sorry

end Math3.Exercises.F4
