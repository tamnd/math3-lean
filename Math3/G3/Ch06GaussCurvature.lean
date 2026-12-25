/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.G3.Ch04FirstFundamentalForm
import Math3.G3.Ch05GaussMap

/-!
# G3 Chapter 6: the Gauss curvature

This module states and proves the results of Chapter 6 of the volume G3.

* The Gauss curvature `K = det W` and the mean curvature `H = tr W / 2` of the matrix of the
  shape operator, their formulas in a chart, and the principal curvatures `H ± √(H^2 - K)`.
* The curvatures of a graph, written with the derivatives of the height function.
* The total curvature of a region in a chart, and `N_u × N_v = K x_u × x_v`.
* Parallel surfaces and the factor `1 - 2Ht + Kt^2` of their area element.
* The angle defect of a mesh, and the algorithms of the curvatures in a chart and on a mesh.

The matrix `W = !![w₁₁, w₁₂; w₂₁, w₂₂]` of the shape operator in the basis `x_u`, `x_v` has
`-N_u = w₁₁ x_u + w₂₁ x_v` and `-N_v = w₁₂ x_u + w₂₂ x_v`.

Not stated here: the sign of `K` and the tangent plane (`thm:gcv-local-shape`), the curvatures
of a surface of revolution (`prop:gcv-revolution`), the total curvature of the torus
(`prop:gcv-torus-total`), the Gauss curvature as a ratio of areas (`thm:gcv-area-ratio`),
compact surfaces (`thm:gcv-compact-elliptic`, `cor:gcv-no-compact-nonpositive`,
`cor:gcv-no-compact-minimal`), small parallel surfaces (`lem:gcv-tube`), the formula of Steiner
(`thm:gcv-steiner`), the gradient of the area (`prop:gcv-cotangent`), the smoothness of `K`, `H`,
`k₁` and `k₂`, and the curvatures `K^t`, `H^t` of a parallel surface.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.G3

open Set Real MeasureTheory Matrix

/-! ### The Gauss and the mean curvature -/

/-- Gauss curvature: the Gauss curvature of `S` at `p` is `K(p) = det W_p = k₁ k₂`.

In Lean: for the matrix `W` of `W_p` in a basis of `T_pS`. -/
@[book "def:gcv-gauss-curvature"]
def gcvGauss (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := W.det

/-- Mean curvature: the mean curvature of `S` at `p` is `H(p) = tr W_p / 2 = (k₁ + k₂)/2`.

In Lean: for the matrix `W` of `W_p` in a basis of `T_pS`. -/
@[book "def:gcv-mean-curvature"]
noncomputable def gcvMean (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := W.trace / 2

/-- Gauss and mean curvature in a chart: let `x` be a chart with the chart normal, and let `E`,
`F`, `G` and `e`, `f`, `g` be the coefficients of the two fundamental forms. Then
`K = (eg - f^2)/(EG - F^2)` and `H = (eG - 2fF + gE)/(2(EG - F^2))`.

In Lean: for the matrix `W = M⁻¹ B`, the negative of the matrix of `thm:gmap-weingarten`.

Partial: The smoothness of `K` and `H` is left out. -/
@[book "thm:gcv-formulas"]
theorem gcv_formulas {E F G e f g : ℝ} (hD : E * G - F ^ 2 ≠ 0) :
    gcvGauss !![(e * G - f * F) / (E * G - F ^ 2), (f * G - g * F) / (E * G - F ^ 2);
        (f * E - e * F) / (E * G - F ^ 2), (g * E - f * F) / (E * G - F ^ 2)] =
        (e * g - f ^ 2) / (E * G - F ^ 2) ∧
      gcvMean !![(e * G - f * F) / (E * G - F ^ 2), (f * G - g * F) / (E * G - F ^ 2);
        (f * E - e * F) / (E * G - F ^ 2), (g * E - f * F) / (E * G - F ^ 2)] =
        (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) := by
  refine ⟨?_, ?_⟩
  · have key : (e * G - f * F) * (g * E - f * F) - (f * G - g * F) * (f * E - e * F) =
        (e * g - f ^ 2) * (E * G - F ^ 2) := by ring
    rw [gcvGauss, det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, key,
      mul_div_mul_right _ _ hD]
  · rw [gcvMean, trace_fin_two_of]
    field_simp
    ring

/-- Principal curvatures from `K` and `H`: at each point `H^2 ≥ K`, with equality exactly at the
umbilical points, and `k_{1,2} = H ± √(H^2 - K)`.

In Lean: for `k₂ ≤ k₁`, `K = k₁ k₂` and `H = (k₁ + k₂)/2`.

Partial: The continuity and smoothness of `k₁` and `k₂` are left out. -/
@[book "prop:gcv-principal-from-kh"]
theorem gcv_principal_from_kh {k₁ k₂ : ℝ} (h : k₂ ≤ k₁) :
    k₁ * k₂ ≤ ((k₁ + k₂) / 2) ^ 2 ∧ (((k₁ + k₂) / 2) ^ 2 = k₁ * k₂ ↔ k₁ = k₂) ∧
      (k₁ + k₂) / 2 + √(((k₁ + k₂) / 2) ^ 2 - k₁ * k₂) = k₁ ∧
      (k₁ + k₂) / 2 - √(((k₁ + k₂) / 2) ^ 2 - k₁ * k₂) = k₂ := by
  have hsq : ((k₁ + k₂) / 2) ^ 2 - k₁ * k₂ = ((k₁ - k₂) / 2) ^ 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (k₁ - k₂)], ⟨fun he => ?_, fun he => by rw [he]; ring⟩, ?_, ?_⟩
  · have h0 : (k₁ - k₂) ^ 2 = 0 := by nlinarith
    have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  · rw [hsq, Real.sqrt_sq (by linarith)]
    ring
  · rw [hsq, Real.sqrt_sq (by linarith)]
    ring

/-- Gauss and mean curvature in a chart: the input is a chart `x`, a point `(u, v)` and a step
`h`. Compute `E`, `F`, `G` as in `alg:ffm-coefficients` and `e`, `f`, `g` as in
`alg:gmap-principal`. Return `K = (eg - f^2)/(EG - F^2)` and
`H = (eG - 2fF + gE)/(2(EG - F^2))`. -/
@[book "alg:gcv-curvatures"]
noncomputable def gcvCurvaturesAlg (x : ℝ × ℝ → Fin 3 → ℝ) (u v h : ℝ) : ℝ × ℝ :=
  let c := gmapFormsAlg x u v h
  let E := c.1.1
  let F := c.1.2.1
  let G := c.1.2.2
  let e := c.2.1
  let f := c.2.2.1
  let g := c.2.2.2
  ((e * g - f ^ 2) / (E * G - F ^ 2), (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)))

/-- Curvatures of a graph: let `h` be a smooth function on an open set of `ℝ^2`, and let
`x(u, v) = (u, v, h(u, v))` with the chart normal `N = (-h_u, -h_v, 1)/w`, where
`w = √(1 + h_u^2 + h_v^2)`. Then `K = (h_uu h_vv - h_uv^2)/w^4` and
`H = ((1 + h_v^2) h_uu - 2 h_u h_v h_uv + (1 + h_u^2) h_vv)/(2w^3)`. At a critical point of `h`,
`K` is the determinant of the Hessian matrix of `h`, and `H` is half its trace.

In Lean: at one point, with `h_u = p`, `h_v = q`, `h_uu = r`, `h_uv = s`, `h_vv = t`, so that
`x_u = (1, 0, p)`, `x_v = (0, 1, q)`, `x_uu = (0, 0, r)`, `x_uv = (0, 0, s)` and
`x_vv = (0, 0, t)`. A critical point has `p = q = 0`, and the Hessian matrix is
`!![r, s; s, t]`. -/
@[book "prop:gcv-graph"]
theorem gcv_graph (p q r s t : ℝ) :
    let w := √(1 + p ^ 2 + q ^ 2)
    let N : Fin 3 → ℝ := w⁻¹ • ![-p, -q, 1]
    let xu : Fin 3 → ℝ := ![1, 0, p]
    let xv : Fin 3 → ℝ := ![0, 1, q]
    let E := xu ⬝ᵥ xu
    let F := xu ⬝ᵥ xv
    let G := xv ⬝ᵥ xv
    let e := N ⬝ᵥ ![0, 0, r]
    let f := N ⬝ᵥ ![0, 0, s]
    let g := N ⬝ᵥ ![0, 0, t]
    (e * g - f ^ 2) / (E * G - F ^ 2) = (r * t - s ^ 2) / w ^ 4 ∧
      (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) =
        ((1 + q ^ 2) * r - 2 * p * q * s + (1 + p ^ 2) * t) / (2 * w ^ 3) ∧
      (p = 0 → q = 0 →
        (e * g - f ^ 2) / (E * G - F ^ 2) = (!![r, s; s, t]).det ∧
          (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) = (!![r, s; s, t]).trace / 2) := by
  intro w N xu xv E F G e f g
  have hpos : 0 < 1 + p ^ 2 + q ^ 2 := by positivity
  have hw : 0 < w := Real.sqrt_pos.2 hpos
  have hw2 : w ^ 2 = 1 + p ^ 2 + q ^ 2 := Real.sq_sqrt hpos.le
  have hD : E * G - F ^ 2 = w ^ 2 := by
    rw [hw2]
    simp only [E, F, G, xu, xv, dotProduct, Fin.sum_univ_three]
    simp
    ring
  have he : e = r / w := by
    simp only [e, N, dotProduct, Fin.sum_univ_three]
    simp
    field_simp
  have hf : f = s / w := by
    simp only [f, N, dotProduct, Fin.sum_univ_three]
    simp
    field_simp
  have hg : g = t / w := by
    simp only [g, N, dotProduct, Fin.sum_univ_three]
    simp
    field_simp
  have hE : E = 1 + p ^ 2 := by
    simp only [E, xu, dotProduct, Fin.sum_univ_three]
    simp
    ring
  have hF : F = p * q := by
    simp only [F, xu, xv, dotProduct, Fin.sum_univ_three]
    simp
  have hG : G = 1 + q ^ 2 := by
    simp only [G, xv, dotProduct, Fin.sum_univ_three]
    simp
    ring
  have h1 : (e * g - f ^ 2) / (E * G - F ^ 2) = (r * t - s ^ 2) / w ^ 4 := by
    rw [hD, he, hf, hg]
    field_simp
  have h2 : (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) =
      ((1 + q ^ 2) * r - 2 * p * q * s + (1 + p ^ 2) * t) / (2 * w ^ 3) := by
    rw [hD, he, hf, hg, hE, hF, hG]
    field_simp
  refine ⟨h1, h2, fun hp hq => ?_⟩
  have hw1 : w = 1 := by simp [w, hp, hq]
  rw [h1, h2, hw1, hp, hq, det_fin_two_of, trace_fin_two_of]
  constructor <;> ring

/-! ### Total curvature and the normal derivatives -/

/-- Total curvature: let `R = x(Q)` be a region in a chart. Its total curvature is
`∬_R K dA = ∬_Q K √(EG - F^2) du dv`. For a region that is not inside one chart, and for a
compact surface, we cut it into pieces that are, along curves, and add the integrals of the
pieces.

In Lean: a region in one chart, with the Gauss curvature `K` as a function of `(u, v)`. -/
@[book "def:gcv-total-curvature"]
noncomputable def gcvTotalCurvature (x : ℝ × ℝ → Fin 3 → ℝ) (K : ℝ × ℝ → ℝ) (Q : Set (ℝ × ℝ)) :
    ℝ :=
  ∫ q in Q, K q * √(ffmE x q.1 q.2 * ffmG x q.1 q.2 - ffmF x q.1 q.2 ^ 2)

/-- The cross product of the normal derivatives: in a chart with the chart normal,
`N_u × N_v = K x_u × x_v`.

In Lean: at one point, with the matrix `W` of the shape operator. -/
@[book "lem:gcv-normal-cross"]
theorem gcv_normal_cross {xu xv Nu Nv : Fin 3 → ℝ} {w₁₁ w₁₂ w₂₁ w₂₂ : ℝ}
    (hu : Nu = -(w₁₁ • xu + w₂₁ • xv)) (hv : Nv = -(w₁₂ • xu + w₂₂ • xv)) :
    Nu ⨯₃ Nv = gcvGauss !![w₁₁, w₁₂; w₂₁, w₂₂] • (xu ⨯₃ xv) := by
  subst hu hv
  ext i
  fin_cases i <;> simp [cross_apply, gcvGauss, det_fin_two_of] <;> ring

/-! ### Parallel surfaces -/

/-- Parallel surface: let `S` be an oriented surface with the unit normal `N`, and let `t` be a
number. The parallel surface of `S` at the distance `t` is the set `S^t` of the points
`p + t N(p)`, `p ∈ S`. A chart `x` of `S` gives the map `x^t = x + t N`. -/
@[book "def:gcv-parallel-surface"]
def gcvParallel (S : Set (Fin 3 → ℝ)) (N : (Fin 3 → ℝ) → Fin 3 → ℝ) (t : ℝ) :
    Set (Fin 3 → ℝ) :=
  (fun p => p + t • N p) '' S

/-- Curvatures of a parallel surface: in a chart with the chart normal,
`x^t_u × x^t_v = (1 - 2Ht + Kt^2) x_u × x_v`.

In Lean: at one point, with `x^t_u = x_u + t N_u`, `x^t_v = x_v + t N_v` and the matrix `W` of the
shape operator.

Partial: The regularity of the parallel surface, its principal curvatures `k_i/(1 - tk_i)`, and the
formulas for `K^t` and `H^t` are left out. -/
theorem gcv_parallel {xu xv Nu Nv : Fin 3 → ℝ} {w₁₁ w₁₂ w₂₁ w₂₂ : ℝ} (t : ℝ)
    (hu : Nu = -(w₁₁ • xu + w₂₁ • xv)) (hv : Nv = -(w₁₂ • xu + w₂₂ • xv)) :
    (xu + t • Nu) ⨯₃ (xv + t • Nv) =
      (1 - 2 * gcvMean !![w₁₁, w₁₂; w₂₁, w₂₂] * t + gcvGauss !![w₁₁, w₁₂; w₂₁, w₂₂] * t ^ 2) •
        (xu ⨯₃ xv) := by
  subst hu hv
  ext i
  fin_cases i <;> simp [cross_apply, gcvGauss, gcvMean, det_fin_two_of, trace_fin_two_of] <;> ring

/-! ### Meshes -/

/-- Angle defect: the angle defect of a mesh at the vertex `x_i` is
`D_i = 2π - (θ₁ + ⋯ + θ_m)`. Let `A_i` be a third of the total area of the triangles at `x_i`.
The quotient `D_i/A_i` is the discrete Gauss curvature at `x_i`.

In Lean: the angle defect for the angles `θ₁, …, θ_m` at the vertex. -/
@[book "def:gcv-angle-defect"]
noncomputable def gcvAngleDefect {m : ℕ} (θ : Fin m → ℝ) : ℝ := 2 * π - ∑ j, θ j

/-- The angle between two vectors of `ℝ^3`. -/
noncomputable def gcvAngle (a b : Fin 3 → ℝ) : ℝ := arccos (a ⬝ᵥ b / (scvLen a * scvLen b))

/-- Discrete curvatures of a mesh: the input is a closed mesh, with the vertices `x_i` and the
triangles. Set `D_i = 2π`, `A_i = 0` for each vertex. For each triangle and each of its three
corners `x_l`, find the angle `θ` at `x_l`, subtract `θ` from `D_l`, and add a third of the area
of the triangle to `A_l`. Return `A_i` and `D_i`. Then `D_i/A_i` approximates `K`.

In Lean: the pair `(D_l, A_l)` at the vertex `l`, for the vertices `X` and a list of triangles.

Partial: The vector `L_i` and the estimate of `H` are left out. -/
@[book "alg:gcv-discrete"]
noncomputable def gcvDiscreteAlg {n : ℕ} (X : Fin n → Fin 3 → ℝ)
    (T : List (Fin n × Fin n × Fin n)) (l : Fin n) : ℝ × ℝ :=
  let corners := T.flatMap fun c => [c, (c.2.1, c.2.2, c.1), (c.2.2, c.1, c.2.1)]
  let here := corners.filter fun c => c.1 = l
  (2 * π - (here.map fun c => gcvAngle (X c.2.1 - X c.1) (X c.2.2 - X c.1)).sum,
    (here.map fun c => scvLen ((X c.2.1 - X c.1) ⨯₃ (X c.2.2 - X c.1)) / 6).sum)

end Math3.G3
