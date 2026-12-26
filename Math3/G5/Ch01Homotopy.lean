/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UnitInterval
import Math3.Core

/-!
# G5 Algebraic Topology, Chapter 1: Homotopy and homotopy equivalence

This file states the chapter on homotopy. It covers:

* quotient maps times the interval, and homotopies on a quotient;
* homotopy as an equivalence relation, and composites of homotopic maps;
* homotopies relative to a subspace, and the straight line homotopy in a convex set;
* nullhomotopic maps, homotopy equivalences and contractible spaces;
* the punctured space and the sphere;
* retractions and deformation retractions, and two deformation retracts of one space;
* the homotopy extension property;
* finite spaces, their order, continuous maps of finite spaces, beat points and minimal finite
  spaces.

A homotopy in Mathlib is a map on `I × X`, with the time first, while the book writes
$X \times I$. The statements here use the order of Mathlib.

Not stated here: nullhomotopic maps of spheres, the comb space, the theta graph, the mapping
cylinder, cones and suspensions, the homotopy extension property by a retraction, the disc and
its boundary, the collapse of a contractible subspace, graphs and trees, the converse statements
on deformation retracts, the homotopies of finite spaces, the removal of beat points, and the
theorem of Stong. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book. The Lean exercise of the chapter is in
`Math3.Exercises.G5.Ch01Homotopy`.
-/

namespace Math3.G5

open Set Topology unitInterval ContinuousMap

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-! ### Homotopies on a quotient -/

/-- **A quotient map times the interval.** Let $q \colon X \to Y$ be a quotient map. Then
$q \times \mathrm{id} \colon X \times I \to Y \times I$, $(x, t) \mapsto (q(x), t)$, is a
quotient map.

In Lean: the interval is the first factor, as in Mathlib's homotopies. The proof reads an open
set as a continuous map to `Prop` and uses that `I` is locally compact. -/
@[book "lem:htpy-quotient-product"]
theorem isQuotientMap_prodMap_id {q : X → Y} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map id q : I × X → I × Y) := by
  refine { surjective := ?_, isCoinducing := ⟨?_⟩ }
  · ext s
    rw [isOpen_coinduced]
    refine ⟨fun hs => hs.preimage (continuous_id.prodMap hq.continuous), fun hs => ?_⟩
    rw [isOpen_iff_continuous_mem] at hs ⊢
    exact hq.continuous_lift_prod_right (g := (· ∈ s)) hs
  · intro p
    obtain ⟨x, hx⟩ := hq.surjective p.2
    exact ⟨(p.1, x), by simp [hx]⟩

/-- **Homotopies on a quotient.** Let $q \colon X \to Y$ be a quotient map and let
$J \colon X \times I \to Z$ be a map with $J(x, t) = J(x', t)$ whenever $q(x) = q(x')$. Then
$H(q(x), t) = J(x, t)$ defines a map $H \colon Y \times I \to Z$.

In Lean: the map `H` on `I × Y` is continuous when `(t, x) ↦ H (t, q x)` is continuous. -/
@[book "cor:htpy-quotient-homotopy"]
theorem continuous_homotopy_of_quotient {q : X → Y} (hq : IsQuotientMap q) {H : I × Y → Z}
    (hJ : Continuous fun p : I × X => H (p.1, q p.2)) : Continuous H :=
  hq.continuous_lift_prod_right hJ

/-! ### Homotopy -/

/-- **Homotopy is an equivalence relation.** Let $X$ and $Y$ be spaces. On the set of maps from
$X$ to $Y$, the relation $f \simeq g$ is an equivalence relation.

In Lean: Mathlib's `ContinuousMap.Homotopic.equivalence`. -/
@[book "thm:htpy-equivalence-relation"]
theorem homotopic_equivalence : Equivalence (@ContinuousMap.Homotopic X Y _ _) :=
  ContinuousMap.Homotopic.equivalence

/-- **Composition respects homotopy.** Let $f_0 \simeq f_1 \colon X \to Y$ and
$g_0 \simeq g_1 \colon Y \to Z$. Then $g_0 f_0 \simeq g_1 f_1$.

In Lean: Mathlib's `ContinuousMap.Homotopic.comp`. -/
@[book "prop:htpy-composition"]
theorem homotopic_comp {f₀ f₁ : C(X, Y)} {g₀ g₁ : C(Y, Z)} (hf : f₀.Homotopic f₁)
    (hg : g₀.Homotopic g₁) : (g₀.comp f₀).Homotopic (g₁.comp f₁) :=
  hg.comp hf

/-- **Homotopy relative to a subspace.** Let $A \subseteq X$ and let $f, g \colon X \to Y$
agree on $A$. A homotopy relative to a subspace $A$ from $f$ to $g$ is a homotopy $H$ with
$H(a, t) = f(a)$ for all $a \in A$ and $t \in I$. We then write $f \simeq g \ \mathrm{rel}\ A$.

In Lean: Mathlib's `ContinuousMap.HomotopyRel f g A`. The relation $f \simeq g$ rel $A$ is
`ContinuousMap.HomotopicRel f g A`. -/
@[book "def:htpy-rel"]
abbrev HomotopyRelSubspace (f g : C(X, Y)) (A : Set X) : Type _ :=
  ContinuousMap.HomotopyRel f g A

/-- **Maps into a convex set.** Let $C \subseteq \mathbb{R}^n$ be convex, and let
$f, g \colon X \to C$ be maps. Let $A$ be the set of the points $x$ with $f(x) = g(x)$. Then
$f \simeq g \ \mathrm{rel}\ A$, by the straight line homotopy
$H(x, t) = (1 - t) f(x) + t g(x)$.

In Lean: `C` is a convex set in a real normed space `E`; the space $\mathbb{R}^n$ is one case. -/
@[book "prop:htpy-convex"]
theorem homotopicRel_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (f g : C(X, C)) :
    f.HomotopicRel g {x | f x = g x} := by
  refine ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E),
      hC (f p.2).2 (g p.2).2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun x => by simp
            map_one_left := fun x => by simp
            prop' := fun t x hx => ?_ }⟩
  apply Subtype.ext
  simp only [ContinuousMap.coe_mk]
  rw [show (g x : E) = f x from congrArg Subtype.val hx.symm, ← add_smul]
  simp

/-- **Nullhomotopic map.** A map $f \colon X \to Y$ is a nullhomotopic map when it is homotopic
to a constant map.

In Lean: Mathlib's `ContinuousMap.Nullhomotopic`. -/
@[book "def:htpy-nullhomotopic"]
abbrev IsNullhomotopic (f : C(X, Y)) : Prop :=
  f.Nullhomotopic

/-- **Homotopy equivalence.** A map $f \colon X \to Y$ is a homotopy equivalence when there is a
map $g \colon Y \to X$ with $g f \simeq \mathrm{id}_X$ and $f g \simeq \mathrm{id}_Y$. Then $g$
is a homotopy inverse of $f$.

In Lean: Mathlib's structure `ContinuousMap.HomotopyEquiv X Y`, written `X ≃ₕ Y`, which holds
`f`, `g` and the two homotopies. -/
@[book "def:htpy-equivalence"]
abbrev HomotopyEquivalence (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    Type _ :=
  X ≃ₕ Y

/-- **Homotopy equivalence.** Two spaces have the same homotopy type, or are homotopy
equivalent, when there is a homotopy equivalence from one to the other. We write $X \simeq Y$. -/
@[book "def:htpy-equivalence"]
def SameHomotopyType (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    Prop :=
  Nonempty (X ≃ₕ Y)

/-- **Contractible space.** A space $X$ is a contractible space when it has the homotopy type of
a point.

In Lean: the point is the space `Unit`. The theorem `contractibleSpace_iff_isContractible` shows
that this is Mathlib's class `ContractibleSpace X`. -/
@[book "def:htpy-contractible"]
def IsContractible (X : Type u) [TopologicalSpace X] : Prop :=
  SameHomotopyType X Unit

/-- **Contractible space.** Mathlib's class `ContractibleSpace X` says that $X$ is a contractible
space. The later results use the class. -/
theorem contractibleSpace_iff_isContractible : ContractibleSpace X ↔ IsContractible X :=
  ⟨fun _ => ContractibleSpace.hequiv_unit X, fun h => ⟨h⟩⟩

/-- **The punctured space.** For $n \ge 1$ the space $\mathbb{R}^n \setminus \{ 0 \}$ has the
homotopy type of the sphere $S^{n-1}$.

In Lean: for each real normed space `E`, the space of the points `x ≠ 0` has the homotopy type of
the unit sphere. The maps are $x \mapsto x / |x|$ and the inclusion. -/
@[book "prop:htpy-punctured-space"]
theorem sameHomotopyType_punctured_sphere (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    SameHomotopyType {x : E // x ≠ 0} (Metric.sphere (0 : E) 1) := by
  have hn : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ ≠ 0 := fun x => norm_ne_zero_iff.mpr x.2
  let r : C({x : E // x ≠ 0}, Metric.sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖(x : E)‖⁻¹ • (x : E), by simp [norm_smul, hn x]⟩, by
      apply Continuous.subtype_mk
      have : Continuous fun x : {x : E // x ≠ 0} => ‖(x : E)‖⁻¹ :=
        (continuous_subtype_val.norm).inv₀ hn
      exact this.smul continuous_subtype_val⟩
  let i : C(Metric.sphere (0 : E) 1, {x : E // x ≠ 0}) :=
    ⟨fun y => ⟨y, ne_zero_of_mem_unit_sphere y⟩, by fun_prop⟩
  refine ⟨{ toFun := r, invFun := i, left_inv := ?_, right_inv := ?_ }⟩
  · refine ⟨{ toFun := fun p => ⟨((1 - (p.1 : ℝ)) * ‖(p.2 : E)‖⁻¹ + p.1) • (p.2 : E), ?_⟩,
              continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
    · have h1 : 0 < ‖(p.2 : E)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr p.2.2)
      have h2 : 0 < (1 - (p.1 : ℝ)) * ‖(p.2 : E)‖⁻¹ + p.1 := by
        rcases eq_or_lt_of_le p.1.2.1 with h | h
        · rw [← h]; simpa using h1
        · nlinarith [p.1.2.2]
      exact smul_ne_zero h2.ne' p.2.2
    · apply Continuous.subtype_mk
      have hc : Continuous fun x : {x : E // x ≠ 0} => ‖(x : E)‖⁻¹ :=
        (continuous_subtype_val.norm).inv₀ hn
      have ht : Continuous fun p : I × {x : E // x ≠ 0} => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact (((continuous_const.sub ht).mul (hc.comp continuous_snd)).add ht).smul
        (continuous_subtype_val.comp continuous_snd)
    · intro x; apply Subtype.ext; simp [r, i]
    · intro x; apply Subtype.ext; simp
  · have : r.comp i = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => Subtype.ext (by simp [r, i, norm_eq_of_mem_sphere y])
    rw [this]

/-! ### Retractions and deformation retractions -/

/-- **Retraction onto a subspace.** Let $A \subseteq X$. A retraction onto a subspace $A$ is a
map $r \colon X \to A$ with $r(a) = a$ for all $a \in A$. When there is one, $A$ is a retract of
$X$. -/
@[book "def:htpy-retraction"]
def IsRetraction (A : Set X) (r : C(X, A)) : Prop :=
  ∀ a : A, r a = a

/-- **Retracts are closed.** A retract of a Hausdorff space is closed. -/
@[book "prop:htpy-retract-closed"]
theorem isClosed_of_isRetraction [T2Space X] {A : Set X} {r : C(X, A)} (hr : IsRetraction A r) :
    IsClosed A := by
  have : A = {x | ((r x : A) : X) = x} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx ▸ (r x).2⟩
    simp only [mem_ofPred_eq]
    rw [show x = ((⟨x, hx⟩ : A) : X) from rfl, hr ⟨x, hx⟩]
  rw [this]
  exact isClosed_eq (continuous_subtype_val.comp r.continuous) continuous_id

/-- **Deformation retraction.** Let $A \subseteq X$. A deformation retraction of $X$ onto $A$ is
a homotopy $H \colon X \times I \to X$ with $H_0 = \mathrm{id}_X$, $H_1(X) \subseteq A$, and
$H(a, t) = a$ for all $a \in A$ and all $t$. When there is one, $A$ is a deformation retract of
$X$.

In Lean: the homotopy is a map on `I × X`, as in Mathlib. -/
@[book "def:htpy-deformation-retraction"]
structure DeformationRetraction (A : Set X) where
  /-- The homotopy, with the time first. -/
  toFun : C(I × X, X)
  /-- At time `0` the homotopy is the identity. -/
  map_zero : ∀ x, toFun (0, x) = x
  /-- At time `1` the homotopy maps into `A`. -/
  map_one_mem : ∀ x, toFun (1, x) ∈ A
  /-- The homotopy fixes each point of `A`. -/
  map_fixed : ∀ t, ∀ a ∈ A, toFun (t, a) = a

namespace DeformationRetraction

variable {A : Set X}

/-- The retraction $r = H_1$ of a deformation retraction. -/
def retraction (H : DeformationRetraction A) : C(X, A) :=
  ⟨fun x => ⟨H.toFun (1, x), H.map_one_mem x⟩, by fun_prop⟩

/-- The homotopy equivalence of a deformation retraction: the inclusion of `A` and the retraction
`H.retraction`. -/
def homotopyEquiv (H : DeformationRetraction A) : A ≃ₕ X where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := H.retraction
  left_inv := by
    have : H.retraction.comp ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id A :=
      ContinuousMap.ext fun a => Subtype.ext (by simp [retraction, H.map_fixed 1 a a.2])
    rw [this]
  right_inv := ⟨(ContinuousMap.Homotopy.mk H.toFun (fun x => H.map_zero x)
    (fun x => rfl)).symm⟩

end DeformationRetraction

/-- **Deformation retracts have the same homotopy type.** If $H$ is a deformation retraction of
$X$ onto $A$, then $r = H_1$ is a retraction onto $A$, and the inclusion $i \colon A \to X$ is a
homotopy equivalence with homotopy inverse $r$. -/
@[book "lem:htpy-deformation-equivalence"]
theorem DeformationRetraction.isRetraction_homotopyEquiv {A : Set X}
    (H : DeformationRetraction A) :
    IsRetraction A H.retraction ∧ (H.homotopyEquiv.toFun : A → X) = Subtype.val ∧
      H.homotopyEquiv.invFun = H.retraction :=
  ⟨fun a => Subtype.ext (H.map_fixed 1 a a.2), rfl, rfl⟩

/-- **Two deformation retracts of one space.** If $A$ and $B$ are both deformation retracts of a
space $Z$, then $A$ and $B$ have the same homotopy type. -/
@[book "prop:htpy-common-retract"]
theorem sameHomotopyType_of_deformationRetraction {A B : Set Z} (HA : DeformationRetraction A)
    (HB : DeformationRetraction B) : SameHomotopyType A B :=
  ⟨HA.homotopyEquiv.trans HB.homotopyEquiv.symm⟩

/-! ### The homotopy extension property -/

/-- **Homotopy extension property.** Let $A \subseteq X$. The pair $(X, A)$ has the homotopy
extension property when for each map $f \colon X \to Y$ and each homotopy
$H \colon A \times I \to Y$ with $H_0 = f$ on $A$, there is a homotopy
$F \colon X \times I \to Y$ with $F_0 = f$ and $F = H$ on $A \times I$.

In Lean: the homotopies are maps on `I × A` and `I × X`, and the target `Y` runs over the
spaces in one universe `v`. -/
@[book "def:htpy-hep"]
def HasHomotopyExtension (X : Type u) [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y)),
    (∀ a : A, H (0, a) = f a) →
      ∃ F : C(I × X, Y), (∀ x, F (0, x) = f x) ∧ ∀ t (a : A), F (t, a) = H (t, a)

/-! ### Finite spaces -/

/-- **Finite space.** A finite topological space is a topological space with a finite set of
points. For a point $x$ of a finite space $X$, let $U_x$ be the intersection of all open sets
that contain $x$.

In Lean: `minimalOpen x` is the set $U_x$; it is defined for each space. -/
@[book "def:htpy-finite-space"]
def minimalOpen (x : X) : Set X :=
  ⋂₀ {U | IsOpen U ∧ x ∈ U}

/-- **Finite space.** Write $x \le y$ when $x \in U_y$.

In Lean: `x ≤ y` in this sense is Mathlib's specialization `x ⤳ y`, by
`specializes_iff_forall_open`; see `finiteLE_iff_specializes`. -/
@[book "def:htpy-finite-space"]
def FiniteLE (x y : X) : Prop :=
  x ∈ minimalOpen y

theorem finiteLE_iff_specializes {x y : X} : FiniteLE x y ↔ x ⤳ y := by
  rw [specializes_iff_forall_open]
  simp only [FiniteLE, minimalOpen, mem_sInter, mem_ofPred_eq, and_imp]

/-- **Continuous maps keep the order.** A map $f \colon X \to Y$ of finite spaces is continuous
exactly when $x \le y$ gives $f(x) \le f(y)$. -/
@[book "prop:htpy-finite-continuous"]
theorem continuous_iff_finiteLE [Finite X] [Finite Y] {f : X → Y} :
    Continuous f ↔ ∀ x y, FiniteLE x y → FiniteLE (f x) (f y) := by
  simp only [finiteLE_iff_specializes]
  refine ⟨fun hf x y h => h.map hf, fun h => continuous_def.mpr fun s hs => ?_⟩
  rw [isOpen_iff_forall_specializes] at hs ⊢
  exact fun x y hxy hy => hs _ _ (h x y hxy) hy

/-- **Beat point.** A point $x$ of a finite $T_0$ space is a down beat point when
$\hat{U}_x = U_x \setminus \{ x \}$ has a greatest element.

In Lean: the order is `FiniteLE`. -/
@[book "def:htpy-beat-point"]
def IsDownBeatPoint (x : X) : Prop :=
  ∃ y ∈ minimalOpen x \ {x}, ∀ z ∈ minimalOpen x \ {x}, FiniteLE z y

/-- **Beat point.** A point $x$ is an up beat point when $\hat{F}_x$ has a least element, where
$F_x$ is the set of the points $y$ with $x \le y$, and $\hat{F}_x = F_x \setminus \{ x \}$. A
beat point is a down beat point or an up beat point. -/
@[book "def:htpy-beat-point"]
def IsBeatPoint (x : X) : Prop :=
  IsDownBeatPoint x ∨
    ∃ y ∈ {z | FiniteLE x z} \ {x}, ∀ z ∈ {z | FiniteLE x z} \ {x}, FiniteLE y z

/-- **Minimal finite space.** A minimal finite space is a finite $T_0$ space with no beat points.

Partial: The core of a finite $T_0$ space is not defined here. -/
@[book "def:htpy-minimal-space"]
def IsMinimalFiniteSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Finite X ∧ T0Space X ∧ ∀ x : X, ¬ IsBeatPoint x

end Math3.G5
