/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Math3.G4.Ch04PartitionsWhitney

/-!
# G4 Manifolds, Chapter 5: Vector fields and flows

This file states the chapter on vector fields, integral curves and the Lie bracket. It covers:

* vector fields and the vector space of the smooth vector fields;
* integral curves, their local existence and their uniqueness;
* complete vector fields;
* related vector fields and the pushforward by a diffeomorphism;
* the Lie bracket as an operator on functions, and its bilinearity, antisymmetry and Jacobi
  identity.

A vector field is a dependent function `Π p, TangentSpace I p`, as in Mathlib. Its smoothness is
the smoothness of the map `p ↦ (p, X p)` into the tangent bundle.

Not stated here: the restriction of a vector field, the fields on odd spheres, vector fields as
derivations, the cutoff lemma, the Kronecker flow, flows and the group law, the smooth dependence
on the initial point, the fundamental theorem on flows, the uniform time lemma, the completeness
of fields on compact manifolds, the escape lemma, one-parameter groups, related functions and
flows, the bracket in coordinates, the brackets of the rotation fields, the bracket as the gap of
flows, the Lie derivative of a vector field, commuting flows and the flow box theorem. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G4.Ch05VectorFieldsFlows`.
-/

namespace Math3.G4

open Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Vector fields -/

/-- **Vector field.** Let $M$ be a smooth manifold with the tangent bundle $\pi \colon TM \to M$.
A vector field on $M$ is a map $X \colon M \to TM$ with $\pi \circ X = \mathrm{id}_M$. So $X$
assigns to each point $p$ a tangent vector $X_p \in T_pM$. It is a smooth vector field when $X$ is
smooth as a map between the manifolds $M$ and $TM$.

In Lean: `X` is a dependent function `Π p, TangentSpace I p`, so the condition
$\pi \circ X = \mathrm{id}_M$ holds by its type. The field is smooth when the map
`p ↦ (p, X p)` from `M` to the tangent bundle is `ContMDiff` of class `∞`. -/
@[book "def:vff-vector-field"]
abbrev IsSmoothVectorField (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (X : Π p : M, TangentSpace I p) : Prop :=
  ContMDiff I I.tangent ∞ (fun p ↦ (⟨p, X p⟩ : TangentBundle I M))

/-- **Vector field.** The smooth vector fields on $M$ form a vector space $\mathfrak{X}(M)$.

In Lean: Mathlib's type `Cₛ^∞⟮I; E, TangentSpace I⟯` of the smooth sections of the tangent bundle,
with its structure of a vector space over `ℝ`. -/
@[book "def:vff-vector-field"]
abbrev SmoothVectorField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  Cₛ^∞⟮I; E, fun p : M ↦ TangentSpace I p⟯

/-! ### Integral curves -/

/-- **Integral curve.** Let $X$ be a smooth vector field on $M$. An integral curve of $X$ is a
smooth curve $\gamma \colon J \to M$ on an open interval $J \subseteq \mathbb{R}$ with
$\gamma'(t) = X_{\gamma(t)}$ for all $t \in J$.

In Lean: `J` is an open set of `ℝ` that is order connected, so an open interval. The curve is a
map `γ : ℝ → M` whose values outside `J` play no role. It is smooth on `J`, and Mathlib's
`IsMIntegralCurveOn γ X J` says that the derivative of `γ` at each `t ∈ J` maps `1` to
`X (γ t)`. -/
@[book "def:vff-integral-curve"]
def IsIntegralCurve (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p) (γ : ℝ → M)
    (J : Set ℝ) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J ∧ IsMIntegralCurveOn γ X J

/-- **Integral curves.** Let $X$ be a smooth vector field on $M$ and $p \in M$.
1. There is an $\varepsilon > 0$ and an integral curve $\gamma \colon (-\varepsilon, \varepsilon)
   \to M$ of $X$ with $\gamma(0) = p$.
2. Two integral curves of $X$ that agree at one time agree on the intersection of their domains.

In Lean: the manifold has no boundary and its model space is complete, for example of finite
dimension. Part 1 comes from Mathlib's `exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless`,
and part 2 from `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless` on the intersection of
the two intervals. The curves are given by `IsMIntegralCurveOn`, the condition on the velocity.

Partial: Part 3, the maximal integral curve through `p`, is left out. The curve of part 1 is
given with the right velocity, but its smoothness is not proved here. -/
@[book "thm:vff-integral-curves"]
theorem integral_curves [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] {X : Π p : M, TangentSpace I p} (hX : IsSmoothVectorField I X) :
    (∀ p : M, ∃ ε > 0, ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurveOn γ X (Ioo (-ε) ε)) ∧
    (∀ (γ γ' : ℝ → M) (a b c d t₀ : ℝ), IsMIntegralCurveOn γ X (Ioo a b) →
      IsMIntegralCurveOn γ' X (Ioo c d) → t₀ ∈ Ioo a b ∩ Ioo c d → γ t₀ = γ' t₀ →
      EqOn γ γ' (Ioo a b ∩ Ioo c d)) := by
  have h1 : ContMDiff I I.tangent 1 (fun p ↦ (⟨p, X p⟩ : TangentBundle I M)) :=
    ContMDiff.of_le hX (by simp)
  refine ⟨fun p ↦ ?_, fun γ γ' a b c d t₀ hγ hγ' ht h ↦ ?_⟩
  · obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0)
      h1.contMDiffAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hγ
    refine ⟨ε, hε, γ, h0, fun t ht ↦ ?_⟩
    have ht' : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ht
    exact (hball t ht').hasMFDerivWithinAt
  · rw [Ioo_inter_Ioo] at ht ⊢
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht h1
      (hγ.mono (Ioo_subset_Ioo le_sup_left inf_le_left))
      (hγ'.mono (Ioo_subset_Ioo le_sup_right inf_le_right)) h

/-- **Complete field.** A smooth vector field $X$ on $M$ is a complete vector field when each of
its maximal integral curves is defined on all of $\mathbb{R}$, that is, when
$\mathcal{D} = \mathbb{R} \times M$.

In Lean: through each point `p` there is an integral curve of `X` that is defined on all of `ℝ`
and starts at `p`. By the uniqueness of integral curves, this curve is the maximal integral curve
through `p`. -/
@[book "def:vff-complete"]
def IsCompleteVectorField (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p) : Prop :=
  ∀ p : M, ∃ γ : ℝ → M, γ 0 = p ∧ IsIntegralCurve I X γ univ

/-! ### Related fields and the pushforward -/

/-- **Related fields.** Let $F \colon M \to N$ be smooth, and let $X$ and $Y$ be smooth vector
fields on $M$ and $N$. Then $X$ and $Y$ are related by $F$, or $F$-related, when
$dF_p(X_p) = Y_{F(p)}$ for all $p \in M$.

In Lean: the differential is Mathlib's `mfderiv I I' F p`. -/
@[book "def:vff-related"]
def AreRelated (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (F : M → M')
    (X : Π p : M, TangentSpace I p) (Y : Π q : M', TangentSpace I' q) : Prop :=
  ∀ p : M, mfderiv I I' F p (X p) = Y (F p)

/-- **Pushforward.** Let $F \colon M \to N$ be a diffeomorphism and $X$ a smooth vector field on
$M$. The pushforward of $X$ by $F$ is the field $F_*X$ on $N$ with
$(F_*X)_q = dF_{F^{-1}(q)}(X_{F^{-1}(q)})$.

In Lean: the formula itself, with Mathlib's diffeomorphism `F : M ≃ₘ^∞⟮I, I'⟯ M'` and its inverse
`F.symm`. Mathlib's `VectorField.mpullback` by `F.symm` gives the same field. -/
@[book "def:vff-pushforward"]
noncomputable def pushforward (F : M ≃ₘ^∞⟮I, I'⟯ M') (X : Π p : M, TangentSpace I p) :
    Π q : M', TangentSpace I' q :=
  fun q ↦ mfderiv I I' F (F.symm q) (X (F.symm q))

/-! ### The Lie bracket -/

/-- The derivative `X f` of a function `f` along a vector field `X`, given at `p` by
$df_p(X_p)$. -/
noncomputable def derivAlong (I : ModelWithCorners ℝ E H) (X : Π p : M, TangentSpace I p)
    (f : M → ℝ) : M → ℝ :=
  fun p ↦ mfderiv I 𝓘(ℝ, ℝ) f p (X p)

/-- **Lie bracket.** Let $X$ and $Y$ be smooth vector fields on $M$. Their Lie bracket $[X, Y]$ is
the operator on $C^\infty(M)$ given by $[X, Y] f = X(Yf) - Y(Xf)$.

In Lean: the operator itself, with the derivative `X f` along a field given by `derivAlong`. The
vector field that acts by this operator is Mathlib's `VectorField.mlieBracket I X Y`, which is
defined in charts. -/
@[book "def:vff-lie-bracket"]
noncomputable def lieBracketOp (I : ModelWithCorners ℝ E H) (X Y : Π p : M, TangentSpace I p)
    (f : M → ℝ) : M → ℝ :=
  derivAlong I X (derivAlong I Y f) - derivAlong I Y (derivAlong I X f)

/-- **Properties of the bracket.** For smooth vector fields $X$, $Y$, $Z$ on $M$:
1. The bracket is bilinear over $\mathbb{R}$, and $[Y, X] = -[X, Y]$.
2. The Jacobi identity holds: $[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0$.

In Lean: the bracket is Mathlib's `VectorField.mlieBracket I`. The bilinearity is in the form of
the rules for sums and for constant multiples in each slot. The Jacobi identity comes from
Mathlib's `leibniz_identity_mlieBracket` and the antisymmetry.

Partial: The formula for `[fX, gY]` of part 3 and the rule for `F`-related fields of part 4 are
left out. The link of `mlieBracket` with the operator `X(Yf) - Y(Xf)` of `lieBracketOp` is not
proved here. -/
@[book "thm:vff-bracket-jacobi"]
theorem bracket_jacobi [CompleteSpace E] [IsManifold I ∞ M]
    {X X' Y Y' Z : Π p : M, TangentSpace I p}
    (hX : IsSmoothVectorField I X) (hX' : IsSmoothVectorField I X')
    (hY : IsSmoothVectorField I Y) (hY' : IsSmoothVectorField I Y')
    (hZ : IsSmoothVectorField I Z) (c : ℝ) :
    VectorField.mlieBracket I (X + X') Y =
      VectorField.mlieBracket I X Y + VectorField.mlieBracket I X' Y ∧
    VectorField.mlieBracket I X (Y + Y') =
      VectorField.mlieBracket I X Y + VectorField.mlieBracket I X Y' ∧
    VectorField.mlieBracket I (c • X) Y = c • VectorField.mlieBracket I X Y ∧
    VectorField.mlieBracket I X (c • Y) = c • VectorField.mlieBracket I X Y ∧
    VectorField.mlieBracket I Y X = -VectorField.mlieBracket I X Y ∧
    VectorField.mlieBracket I X (VectorField.mlieBracket I Y Z) +
      VectorField.mlieBracket I Y (VectorField.mlieBracket I Z X) +
      VectorField.mlieBracket I Z (VectorField.mlieBracket I X Y) = 0 := by
  have d : ∀ {V : Π p : M, TangentSpace I p}, IsSmoothVectorField I V → ∀ p : M,
      MDifferentiableAt I I.tangent (fun q ↦ (⟨q, V q⟩ : TangentBundle I M)) p :=
    fun hV _ ↦ (ContMDiff.contMDiffAt hV).mdifferentiableAt (by simp)
  refine ⟨funext fun p ↦ VectorField.mlieBracket_add_left (d hX p) (d hX' p),
    funext fun p ↦ VectorField.mlieBracket_add_right (d hY p) (d hY' p),
    funext fun p ↦ VectorField.mlieBracket_const_smul_left (d hX p),
    funext fun p ↦ VectorField.mlieBracket_const_smul_right (d hY p),
    VectorField.mlieBracket_swap, ?_⟩
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by simp
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) ENat.coe_top_add_one.le
  have hXZ : ContMDiff I I.tangent ∞
      (fun q ↦ (⟨q, VectorField.mlieBracket I X Z q⟩ : TangentBundle I M)) := fun p ↦
    ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) (ContMDiff.contMDiffAt hX)
      (ContMDiff.contMDiffAt hZ) (by simp)
  have hL := VectorField.leibniz_identity_mlieBracket (ContMDiff.of_le hX h2)
    (ContMDiff.of_le hY h2) (ContMDiff.of_le hZ h2)
  funext p
  have hYZX : VectorField.mlieBracket I Y (VectorField.mlieBracket I Z X) p =
      -VectorField.mlieBracket I Y (VectorField.mlieBracket I X Z) p := by
    rw [VectorField.mlieBracket_swap (V := Z), ← neg_one_smul ℝ (VectorField.mlieBracket I X Z),
      VectorField.mlieBracket_const_smul_right (d hXZ p), neg_one_smul]
  have hZXY : VectorField.mlieBracket I Z (VectorField.mlieBracket I X Y) p =
      -VectorField.mlieBracket I (VectorField.mlieBracket I X Y) Z p :=
    VectorField.mlieBracket_swap_apply
  have hLp := congrFun hL p
  simp only [Pi.add_apply] at hLp ⊢
  rw [hYZX, hZXY, hLp, Pi.zero_apply]
  abel

end Math3.G4
