/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Lifting
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 2: The fundamental group

This file states the chapter on the fundamental group. It covers:

* loops, path homotopies, products of path classes and the change of speed;
* the laws for paths, the fundamental group and its group laws;
* the change of basepoint, simply connected spaces and induced homomorphisms;
* the homotopy invariance for homotopy equivalences, and contractible spaces;
* the lifts of maps to the circle: uniqueness, path lifting and homotopy lifting;
* the degree of a loop and the fundamental group of the circle;
* the disc has no retraction onto its boundary circle, and the fundamental theorem of algebra.

The product of Mathlib's `FundamentalGroup X x` is the composite of arrows in the fundamental
groupoid, so the class of `f` times the class of `g` is the class of the path `g` then `f`. This
group is the opposite of the group of the book; the two groups are isomorphic by the inverse.

The circle of the book is $S^1 \subseteq \mathbb{R}^2$ with the map
$p(x) = (\cos 2 \pi x, \sin 2 \pi x)$ from $\mathbb{R}$. Here the circle is `AddCircle 1`, the
quotient $\mathbb{R} / \mathbb{Z}$, with the quotient map from `ℝ`; the two are homeomorphic, and
$p$ becomes the quotient map. For the disc, the circle is Mathlib's `Circle` in `ℂ`.

Not stated here: the fundamental group of a product, the degree under a homotopy through loops,
the maps of the circle up to homotopy, the torus, the Brouwer fixed point theorem, the spheres,
the plane and space, odd maps of the circle, the Borsuk-Ulam theorem, and the winding number.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch02FundamentalGroup`.
-/

namespace Math3.G5

open Set Topology unitInterval ContinuousMap

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Loops and path homotopies -/

/-- **Loop at a point.** Let $x_0 \in X$. A loop at a point $x_0$ is a path $f \colon I \to X$
with $f(0) = f(1) = x_0$. The point $x_0$ is the basepoint of the loop. The constant loop
$c_{x_0}$ has the value $x_0$ at each $s \in I$.

In Lean: Mathlib's type `Path x₀ x₀`; the constant loop is `Path.refl x₀`. -/
@[book "def:fgrp-loop"]
abbrev Loop (x₀ : X) : Type u :=
  Path x₀ x₀

/-- **Path homotopy.** Let $f$ and $g$ be paths in $X$ from $x_0$ to $x_1$. A path homotopy from
$f$ to $g$ is a map $H \colon I \times I \to X$ with $H(s, 0) = f(s)$, $H(s, 1) = g(s)$,
$H(0, t) = x_0$ and $H(1, t) = x_1$ for all $s, t \in I$. When there is one, $f$ and $g$ are
path homotopic, and we write $f \simeq_p g$.

In Lean: Mathlib's `Path.Homotopy f g`, a homotopy relative to `{0, 1}` with the time first. The
relation $f \simeq_p g$ is `Path.Homotopic f g`. -/
@[book "def:fgrp-path-homotopy"]
abbrev PathHomotopy {x₀ x₁ : X} (f g : Path x₀ x₁) : Type u :=
  Path.Homotopy f g

/-- **Classes multiply.** If $f \simeq_p f'$ and $g \simeq_p g'$, and $f(1) = g(0)$, then
$f \cdot g \simeq_p f' \cdot g'$ and $\bar{f} \simeq_p \bar{f'}$.

In Lean: the product $f \cdot g$ is `f.trans g`, and $\bar{f}$ is `f.symm`. -/
@[book "lem:fgrp-product-classes"]
theorem homotopic_trans_symm {x₀ x₁ x₂ : X} {f f' : Path x₀ x₁} {g g' : Path x₁ x₂}
    (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (f.trans g).Homotopic (f'.trans g') ∧ f.symm.Homotopic f'.symm :=
  ⟨hf.hcomp hg, hf.symm₂⟩

/-- **Change of speed.** Let $f$ be a path and let $\varphi \colon I \to I$ be a map with
$\varphi(0) = 0$ and $\varphi(1) = 1$. Then $f \circ \varphi \simeq_p f$.

In Lean: the path $f \circ \varphi$ is `f.reparam φ`. -/
@[book "lem:fgrp-reparametrize"]
theorem homotopic_reparam {x₀ x₁ : X} (f : Path x₀ x₁) (φ : I → I) (hφ : Continuous φ)
    (h₀ : φ 0 = 0) (h₁ : φ 1 = 1) : (f.reparam φ hφ h₀ h₁).Homotopic f :=
  ⟨(Path.Homotopy.reparam f φ hφ h₀ h₁).symm⟩

/-- **The laws for paths.** Let $f$ be a path from $x$ to $y$, $g$ a path from $y$ to $z$, and
$h$ a path from $z$ to $u$. Then
1. $(f \cdot g) \cdot h \simeq_p f \cdot (g \cdot h)$;
2. $c_x \cdot f \simeq_p f \simeq_p f \cdot c_y$;
3. $f \cdot \bar{f} \simeq_p c_x$ and $\bar{f} \cdot f \simeq_p c_y$. -/
@[book "prop:fgrp-path-laws"]
theorem path_laws {x y z w : X} (f : Path x y) (g : Path y z) (h : Path z w) :
    ((f.trans g).trans h).Homotopic (f.trans (g.trans h)) ∧
      ((Path.refl x).trans f).Homotopic f ∧ f.Homotopic (f.trans (Path.refl y)) ∧
      (f.trans f.symm).Homotopic (Path.refl x) ∧ (f.symm.trans f).Homotopic (Path.refl y) :=
  ⟨Path.Homotopic.trans_assoc f g h, Path.Homotopic.refl_trans f,
    (Path.Homotopic.trans_refl f).symm, Path.Homotopic.trans_symm f,
    Path.Homotopic.symm_trans f⟩

/-! ### The fundamental group -/

/-- **Fundamental group.** Let $x_0 \in X$. The fundamental group $\pi_1(X, x_0)$ is the set of
the path classes $[f]$ of the loops $f$ at $x_0$, with the product $[f] [g] = [f \cdot g]$.

In Lean: Mathlib's `FundamentalGroup X x₀`, the arrows from `x₀` to `x₀` in the fundamental
groupoid. Its product is the composite of arrows, so it is the opposite of the group of the book;
the inverse is an isomorphism of the two groups. -/
@[book "def:fgrp-fundamental-group"]
abbrev FundGroup (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  FundamentalGroup X x₀

/-- **The fundamental group is a group.** $\pi_1(X, x_0)$ is a group. Its identity is the class
of the constant loop $c_{x_0}$, and the inverse of $[f]$ is $[\bar{f}]$.

In Lean: the group structure is Mathlib's; the statement gives the identity and the inverse. -/
@[book "thm:fgrp-group"]
theorem fundamentalGroup_one_inv (x₀ : X) :
    (1 : FundamentalGroup X x₀) = FundamentalGroup.fromPath ⟦Path.refl x₀⟧ ∧
      ∀ f : Path x₀ x₀, (FundamentalGroup.fromPath ⟦f⟧)⁻¹ = FundamentalGroup.fromPath ⟦f.symm⟧ :=
  ⟨rfl, fun _ => rfl⟩

/-- **Change of basepoint.** Let $h$ be a path from $x_0$ to $x_1$. The rule
$\beta_h [f] = [\bar{h} \cdot f \cdot h]$ is a well defined isomorphism
$\beta_h \colon \pi_1(X, x_0) \to \pi_1(X, x_1)$. It depends only on the path class of $h$.

In Lean: $\beta_h$ is Mathlib's `FundamentalGroup.fundamentalGroupMulEquivOfPath h`, the
conjugation by the class of `h`; it depends only on the class of `h`.

Partial: The formula for $\beta_h$ on a loop is not stated. -/
@[book "thm:fgrp-basepoint"]
theorem fundamentalGroupMulEquivOfPath_eq {x₀ x₁ : X} {h h' : Path x₀ x₁} (hh : h.Homotopic h') :
    FundamentalGroup.fundamentalGroupMulEquivOfPath h =
      FundamentalGroup.fundamentalGroupMulEquivOfPath h' := by
  unfold FundamentalGroup.fundamentalGroupMulEquivOfPath
  rw [show (⟦h⟧ : Path.Homotopic.Quotient x₀ x₁) = ⟦h'⟧ from Quotient.sound hh]

/-- **Simply connected space.** A simply connected space is a path-connected space $X$ with
$\pi_1(X, x_0)$ trivial for one point $x_0$, and so, by the change of basepoint, for every point.

In Lean: a group is trivial when it has at most one element, `Subsingleton`. The theorem
`simplyConnectedSpace_iff_isSimplyConnected` shows that this is Mathlib's class
`SimplyConnectedSpace X`, and `subsingleton_fundamentalGroup` shows that the group is then trivial
for every point. -/
@[book "def:fgrp-simply-connected"]
def IsSimplyConnectedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ ∃ x₀ : X, Subsingleton (FundamentalGroup X x₀)

/-- **Simply connected space.** In a simply connected space $\pi_1(X, x)$ is trivial for every
point $x$. -/
theorem subsingleton_fundamentalGroup (h : IsSimplyConnectedSpace X) (x : X) :
    Subsingleton (FundamentalGroup X x) := by
  obtain ⟨_, x₀, h₀⟩ := h
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath x x₀)).toEquiv.subsingleton

/-- **Simply connected space.** Mathlib's class `SimplyConnectedSpace X` says that $X$ is a simply
connected space. The later results use the class. -/
theorem simplyConnectedSpace_iff_isSimplyConnected :
    SimplyConnectedSpace X ↔ IsSimplyConnectedSpace X := by
  constructor
  · intro _
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    exact ⟨inferInstance, x₀, ⟨fun a b => congrArg FundamentalGroup.fromPath
      (Subsingleton.elim a.toPath b.toPath)⟩⟩
  · intro h
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨h.1, fun x γ => ?_⟩
    have hs := subsingleton_fundamentalGroup h x
    exact Quotient.exact (congrArg FundamentalGroup.toPath
      (hs.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl x⟧)))

/-- **Induced homomorphism.** Let $f \colon X \to Y$ be a map and $x_0 \in X$. The induced
homomorphism $f_* \colon \pi_1(X, x_0) \to \pi_1(Y, f(x_0))$ is $f_*[\gamma] = [f \circ \gamma]$.

In Lean: Mathlib's `FundamentalGroup.map f x₀`. -/
@[book "def:fgrp-induced"]
noncomputable abbrev inducedHom (f : C(X, Y)) (x₀ : X) :
    FundamentalGroup X x₀ →* FundamentalGroup Y (f x₀) :=
  FundamentalGroup.map f x₀

/-- **Contractible spaces.** A contractible space is simply connected.

In Lean: Mathlib's instance `SimplyConnectedSpace.ofContractible`. -/
@[book "cor:fgrp-contractible"]
theorem simplyConnectedSpace_of_contractible [ContractibleSpace X] : SimplyConnectedSpace X :=
  inferInstance

/-! ### Lifts to the circle -/

/-- **Uniqueness of lifts.** Let $Z$ be a connected space and let $u, v \colon Z \to \mathbb{R}$
be two lifts of the same map $f \colon Z \to S^1$. Then $u - v$ is a constant integer. If $u$ and
$v$ agree at one point, then $u = v$.

In Lean: the circle is `AddCircle 1` and the lifts are lifts through the quotient map. -/
@[book "lem:fgrp-unique-lift"]
theorem lift_sub_const {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z] {u v : Z → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (h : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ u = (↑) ∘ v) :
    (∃ n : ℤ, ∀ z, u z - v z = n) ∧ (∀ z₀, u z₀ = v z₀ → u = v) := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  refine ⟨?_, fun z₀ h₀ => cov.eq_of_comp_eq hu hv h z₀ h₀⟩
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  have hz : ((u z₀ : ℝ) : AddCircle (1 : ℝ)) = v z₀ := congrFun h z₀
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hz)
  have hw : ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (fun z => v z + n • (1 : ℝ)) = (↑) ∘ v := by
    funext z
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by simp)
  have huw := cov.eq_of_comp_eq hu
    (hv.add continuous_const : Continuous fun z => v z + n • (1 : ℝ)) (h.trans hw.symm) z₀
    (by change u z₀ = v z₀ + n • (1 : ℝ); rw [hn]; ring)
  exact ⟨n, fun z => by rw [huw]; simp⟩

/-- **Path lifting.** Let $f \colon I \to S^1$ be a path and let $\tilde{x}_0 \in \mathbb{R}$
with $p(\tilde{x}_0) = f(0)$. There is exactly one lift $\tilde{f} \colon I \to \mathbb{R}$ of
$f$ with $\tilde{f}(0) = \tilde{x}_0$.

In Lean: the circle is `AddCircle 1`. -/
@[book "prop:fgrp-path-lifting"]
theorem existsUnique_path_lift_addCircle (f : C(I, AddCircle (1 : ℝ))) (x₀ : ℝ)
    (h : f 0 = x₀) : ∃! F : C(I, ℝ), (↑) ∘ F = f ∧ F 0 = x₀ := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  refine ⟨cov.liftPath f x₀ h, ⟨cov.liftPath_lifts f x₀ h, cov.liftPath_zero f x₀ h⟩,
    fun _ hF => (cov.eq_liftPath_iff' h).mpr hF⟩

/-- **Homotopy lifting.** Let $F \colon I \times I \to S^1$ be a map and let
$\tilde{x}_0 \in \mathbb{R}$ with $p(\tilde{x}_0) = F(0, 0)$. There is exactly one lift
$\tilde{F} \colon I \times I \to \mathbb{R}$ of $F$ with $\tilde{F}(0, 0) = \tilde{x}_0$.

In Lean: the circle is `AddCircle 1`. The lift is Mathlib's `IsCoveringMap.liftHomotopy`, built
from the lift of the edge $t \mapsto F(0, t)$. The square is connected, so the lift is unique. -/
@[book "prop:fgrp-homotopy-lifting"]
theorem existsUnique_homotopy_lift_addCircle (F : C(I × I, AddCircle (1 : ℝ))) (x₀ : ℝ)
    (h : F (0, 0) = x₀) : ∃! G : C(I × I, ℝ), G (0, 0) = x₀ ∧ (↑) ∘ G = F := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let γ : C(I, AddCircle (1 : ℝ)) :=
    F.comp ((ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I))
  have hγ : γ 0 = x₀ := h
  let f := cov.liftPath γ x₀ hγ
  have H_0 : ∀ a, F (0, a) = f a := fun a => (congrFun (cov.liftPath_lifts γ x₀ hγ) a).symm
  have h0 : cov.liftHomotopy F f H_0 (0, 0) = x₀ :=
    (cov.liftHomotopy_zero F f H_0 0).trans (cov.liftPath_zero γ x₀ hγ)
  refine ⟨cov.liftHomotopy F f H_0, ⟨h0, cov.liftHomotopy_lifts F f H_0⟩, fun G hG => ?_⟩
  exact ContinuousMap.ext (congrFun (cov.eq_of_comp_eq G.continuous
    (cov.liftHomotopy F f H_0).continuous (hG.2.trans (cov.liftHomotopy_lifts F f H_0).symm)
    (0, 0) (hG.1.trans h0.symm)))

/-- **Degree of a loop in the circle.** Let $f$ be a loop in $S^1$ and $\tilde{f}$ a lift of
$f$. The degree of a loop $f$ in the circle is $\deg f = \tilde{f}(1) - \tilde{f}(0)$.

In Lean: the circle is `AddCircle 1`, and the degree is Mathlib's winding number of the class of
the loop. The theorem `loopDegree_eq` shows that it is $\tilde{f}(1) - \tilde{f}(0)$ for each
lift $\tilde{f}$. -/
@[book "def:fgrp-loop-degree"]
noncomputable def loopDegree {x : AddCircle (1 : ℝ)} (f : Path x x) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.fromPath ⟦f⟧)

/-- **Degree of a loop in the circle.** The degree is $\tilde{f}(1) - \tilde{f}(0)$ for each lift
$\tilde{f}$ of $f$. -/
theorem loopDegree_eq {x : AddCircle (1 : ℝ)} (f : Path x x) (F : C(I, ℝ))
    (hF : (↑) ∘ F = f) : (loopDegree f : ℝ) = F 1 - F 0 := by
  have := AddCircle.windingNumber_eq_div f F hF
  rw [div_one] at this
  exact this

/-- **The fundamental group of the circle.** The rule $[f] \mapsto \deg f$ is an isomorphism
$\deg \colon \pi_1(S^1, (1, 0)) \to \mathbb{Z}$. It sends $[\omega_n]$ to $n$.

In Lean: the circle is `AddCircle 1` with the basepoint `0`. The isomorphism is Mathlib's
`AddCircle.windingNumberIso`, and the loop $\omega_n$ is `AddCircle.zsmulLoop 1 0 n`, the loop
$t \mapsto n t$. -/
@[book "thm:fgrp-circle"]
theorem fundamentalGroup_addCircle :
    Nonempty (FundamentalGroup (AddCircle (1 : ℝ)) 0 ≃* Multiplicative ℤ) ∧
      ∀ n : ℤ, loopDegree (AddCircle.zsmulLoop 1 0 n) = n :=
  ⟨⟨AddCircle.windingNumberIso _⟩, fun n => AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 n⟩

/-- **No retraction of the disc.** There is no retraction of $D^2$ onto its boundary circle
$S^1$.

In Lean: the disc is the closed unit ball of `ℂ`, and the circle is Mathlib's `Circle`. The proof
is the one of the book: a retraction makes the identity of the circle nullhomotopic, so the
circle is contractible, but its fundamental group is $\mathbb{Z}$. -/
@[book "cor:fgrp-no-retraction"]
theorem no_retraction_disc :
    ¬ ∃ r : C(Metric.closedBall (0 : ℂ) 1, Circle),
      ∀ z : Circle, r ⟨z, by simp⟩ = z := by
  rintro ⟨r, hr⟩
  let i : C(Circle, Metric.closedBall (0 : ℂ) 1) := ⟨fun z => ⟨z, by simp⟩, by fun_prop⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hri : r.comp i = ContinuousMap.id Circle := ContinuousMap.ext hr
  have hnull : (ContinuousMap.id Circle).Nullhomotopic := by
    rw [← hri]
    exact ((id_nullhomotopic _).comp_left i).comp_right r
  have : ContractibleSpace Circle := (contractible_iff_id_nullhomotopic Circle).mpr hnull
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have : ContractibleSpace (AddCircle (2 * Real.pi)) :=
    (Homeomorph.contractibleSpace_iff AddCircle.homeomorphCircle').mpr inferInstance
  have e := AddCircle.windingNumberIso (p := 2 * Real.pi) 0
  have : (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd 0 :=
    e.symm.injective (Subsingleton.elim _ _)
  exact one_ne_zero (Multiplicative.ofAdd.injective this)

/-- **Fundamental theorem of algebra.** Each polynomial
$g(z) = z^n + c_{n-1} z^{n-1} + \dots + c_1 z + c_0$ with complex coefficients and $n \ge 1$ has
a root in $\mathbb{C}$.

In Lean: Mathlib's `Complex.exists_root`, for each complex polynomial of positive degree. Its
proof uses complex analysis, not the fundamental group. -/
@[book "cor:fgrp-algebra"]
theorem exists_root_complex {g : Polynomial ℂ} (hg : 0 < g.degree) : ∃ z : ℂ, g.IsRoot z :=
  Complex.exists_root hg

end Math3.G5
