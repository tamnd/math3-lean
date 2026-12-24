/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.Tactic.Group
import Math3.A8.Ch03CharactersOrthogonality
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 5: Induction and reciprocity

This file states the chapter on restriction and induction. It covers:

* the restriction of a representation and the induced class function;
* Frobenius reciprocity and the induction of a product;
* permutation characters, the rank of an action and doubly transitive actions;
* the norm of a permutation character;
* induced representations as spaces of functions.

Not stated here: the character of an induced representation, induction in steps, the induction
of the trivial character, the constituents of induced characters, doubly transitive actions and
irreducibility, degrees and abelian subgroups, and the theorems of Artin and Brauer. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Representation Module
open scoped ComplexConjugate

namespace Math3.A8

/-- **Restriction.** Let $\rho: G \to \mathrm{GL}(V)$ be a representation. The restriction of a
representation $\rho$ to $H$ is the representation $\operatorname{Res}^G_H \rho = \rho|_H$ of $H$
on the same space $V$. If $\rho$ has the character $\chi$, then the restricted representation has
the restricted character $\operatorname{Res}^G_H \chi = \chi|_H$. For a class function
$\varphi$ on $G$, $\operatorname{Res}^G_H \varphi = \varphi|_H$ in the same way.

In Lean: `ρ` composed with the inclusion of `H`. `restrictBook_character` gives the character. -/
@[book "def:indr-restriction"]
abbrev restrictBook {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Representation k H V :=
  ρ.comp H.subtype

/-- The character of the restriction is the restriction of the character. -/
theorem restrictBook_character {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) (h : H) :
    (restrictBook ρ H).character h = ρ.character h :=
  rfl

open scoped Classical in
/-- **Induced class function.** Let $\psi$ be a class function on $H$, and let $\psi^{\circ}$ be
the function on $G$ equal to $\psi$ on $H$ and to $0$ outside $H$. The induced class function is
$\operatorname{Ind}_H^G \psi(g) = \frac{1}{|H|}\sum_{x \in G}\psi^{\circ}(x^{-1}gx)$. If $\psi$
is a character of $H$, then $\operatorname{Ind}_H^G\psi$ is called the induced character.

In Lean: the formula, for every function `ψ : H → ℂ` on a subgroup of a finite group. -/
@[book "def:indr-induced-character"]
noncomputable def inducedClassBook {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    (ψ : H → ℂ) : G → ℂ :=
  fun g => (Nat.card H : ℂ)⁻¹ * ∑ x : G, if hx : x⁻¹ * g * x ∈ H then ψ ⟨_, hx⟩ else 0

open scoped Classical in
/-- A sum over `G` of a function that vanishes outside `H` is a sum over `H`. -/
theorem indr_sum_dite {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (F : G → ℂ) :
    ∑ y : G, (if hy : y ∈ H then ψ ⟨y, hy⟩ else 0) * F y = ∑ h : H, ψ h * F h := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H)]
  have h0 : ∑ y : {x // ¬ x ∈ H}, (if hy : (y : G) ∈ H then ψ ⟨y, hy⟩ else 0) * F y = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [dite_eq_right_of_eq_false (eq_false y.2), zero_mul]
  rw [h0, add_zero]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun y => by
    rw [dite_eq_left_of_eq_true (eq_true y.2), Equiv.refl_apply]

open scoped Classical in
/-- **Frobenius reciprocity.** Let $\psi$ be a class function on $H$ and $\varphi$ a class
function on $G$. Then $\langle \operatorname{Ind}_H^G\psi, \varphi \rangle_G = \langle \psi,
\operatorname{Res}^G_H\varphi \rangle_H$.

In Lean: for every `ψ : H → ℂ` and every `φ` in `classFunctionBook G`, with the inner product
`classInnerBook`. -/
@[book "thm:indr-frobenius-reciprocity"]
theorem indr_frobenius {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (φ : G → ℂ) (hφ : φ ∈ classFunctionBook G) :
    classInnerBook (inducedClassBook H ψ) φ = classInnerBook ψ (fun h => φ h) := by
  have hφ' : ∀ g h : G, φ (h * g * h⁻¹) = φ g := hφ
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let D : G → G → ℂ := fun x g => if hx : x⁻¹ * g * x ∈ H then ψ ⟨_, hx⟩ else 0
  have step : ∀ x : G, ∑ g : G, D x g * conj (φ g) = ∑ h : H, ψ h * conj (φ h) := by
    intro x
    let e : G ≃ G := ⟨fun g => x⁻¹ * g * x, fun y => x * y * x⁻¹, fun g => by group,
      fun y => by group⟩
    refine (Fintype.sum_equiv e _ _ fun g => ?_).trans (indr_sum_dite H ψ fun y => conj (φ y))
    congr 1
    change conj (φ g) = conj (φ (x⁻¹ * g * x))
    rw [← hφ' g x⁻¹, inv_inv]
  unfold classInnerBook inducedClassBook
  change (Nat.card G : ℂ)⁻¹ * ∑ g, ((Nat.card H : ℂ)⁻¹ * ∑ x, D x g) * conj (φ g) = _
  have e1 : ∑ g, ((Nat.card H : ℂ)⁻¹ * ∑ x, D x g) * conj (φ g) =
      (Nat.card H : ℂ)⁻¹ * ∑ x, ∑ g, D x g * conj (φ g) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [e1, Finset.sum_congr rfl fun x _ => step x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_eq_nat_card, mul_left_comm, inv_mul_cancel_left₀ hG]

open scoped Classical in
/-- **Inducing a product.** Let $\psi$ be a class function on $H$ and $\varphi$ a class function
on $G$. Then $\operatorname{Ind}_H^G(\psi \cdot \operatorname{Res}^G_H\varphi) =
(\operatorname{Ind}_H^G\psi) \cdot \varphi$. In particular, $\operatorname{Ind}\operatorname{Res}
\varphi = \varphi \cdot \operatorname{Ind}_H^G 1$.

In Lean: for every `ψ : H → ℂ` and every `φ` in `classFunctionBook G`. -/
@[book "prop:indr-push-pull"]
theorem indr_push_pull {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (φ : G → ℂ) (hφ : φ ∈ classFunctionBook G) :
    inducedClassBook H (fun h => ψ h * φ h) = (fun g => inducedClassBook H ψ g * φ g) ∧
      inducedClassBook H (fun h => φ h) =
        (fun g => φ g * inducedClassBook H (fun _ => 1) g) := by
  have hφ' : ∀ g h : G, φ (h * g * h⁻¹) = φ g := hφ
  have key : ∀ ψ : H → ℂ,
      inducedClassBook H (fun h => ψ h * φ h) = fun g => inducedClassBook H ψ g * φ g := by
    intro ψ
    funext g
    unfold inducedClassBook
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · have h1 : φ (x⁻¹ * g * x) = φ g := by
        have h2 := hφ' g x⁻¹
        rwa [inv_inv] at h2
      change ψ ⟨_, hx⟩ * φ (x⁻¹ * g * x) = ψ ⟨_, hx⟩ * φ g
      rw [h1]
    · rw [zero_mul]
  refine ⟨key ψ, ?_⟩
  funext g
  have h := congrFun (key fun _ => 1) g
  simp only [one_mul] at h
  rw [h, mul_comm]

/-- **Permutation character.** Let $G$ act on a finite set $X$. The permutation character of the
action is the character $\pi$ of $\mathbb{C}X$, with $\pi(g) = |\{x \in X : gx = x\}|$.

In Lean: the number of the fixed points of `g`, as a complex number. -/
@[book "def:indr-permutation-character"]
noncomputable def permCharacterBook (G X : Type*) [Group G] [MulAction G X] (g : G) : ℂ :=
  Nat.card (MulAction.fixedBy X g)

/-- **Rank.** Let $G$ act transitively on a finite set $X$. The rank of a transitive action is the
number of orbits of $G$ on $X \times X$.

In Lean: the number of orbits of `G` on `X × X`, for every action. -/
@[book "def:indr-rank"]
noncomputable def rankBook (G X : Type*) [Group G] [MulAction G X] : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel G (X × X)))

/-- **Doubly transitive action.** Let $G$ act on a finite set $X$ with $|X| \ge 2$. The action is
a doubly transitive action, or $2$-transitive, if for any two pairs $(x, y)$ and $(x', y')$ of
distinct points there is a $g \in G$ with $gx = x'$ and $gy = y'$.

In Lean: the condition on pairs of distinct points, for every action. -/
@[book "def:indr-doubly-transitive"]
def IsDoublyTransitiveBook (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ x y x' y' : X, x ≠ y → x' ≠ y' → ∃ g : G, g • x = x' ∧ g • y = y'

/-- **The norm of a permutation character.** Let $G$ act transitively on a finite set $X$, with
the permutation character $\pi$, and let $H$ be the stabilizer of a point. Then
$\langle \pi, \pi \rangle$ is the rank of the action, and it is also the number of orbits of $H$
on $X$.

In Lean: $\langle \pi, \pi \rangle$ is the number of orbits of `G` on `X × X`, for every action of
a finite group on a finite set, from Burnside's lemma
`MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`.

Partial: The second equality, with the number of orbits of the stabilizer $H$ on $X$, is not
proved here. -/
@[book "prop:indr-rank"]
theorem indr_rank {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Finite X] :
    classInnerBook (permCharacterBook G X) (permCharacterBook G X) = rankBook G X := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hfix : ∀ g : G, Nat.card (MulAction.fixedBy (X × X) g) =
      Nat.card (MulAction.fixedBy X g) * Nat.card (MulAction.fixedBy X g) := fun g => by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun p => (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun q => rfl }
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × X)
  simp only [Fintype.card_eq_nat_card, hfix] at hb
  unfold classInnerBook permCharacterBook rankBook
  simp only [map_natCast]
  rw [inv_mul_eq_iff_eq_mul₀ hG, mul_comm]
  exact_mod_cast hb

/-- **Induced representations as functions.** Let $\sigma: H \to \mathrm{GL}(W)$ be a
representation. Let $F$ be the space of functions $f: G \to W$ with $f(hx) = \sigma(h)f(x)$ for
all $h \in H$ and $x \in G$, with $(g \cdot f)(x) = f(xg)$. Then $F$ is a representation of $G$,
and $\Psi(f) = \frac{1}{|H|}\sum_{x \in G} x \otimes f(x^{-1})$ is an isomorphism
$\Psi: F \to \operatorname{Ind}_H^G W$.

In Lean: Mathlib's coinduced representation `Rep.coind H.subtype A` is the space `F` with this
action, and `Rep.indCoindIso` is an isomorphism between it and `Rep.ind H.subtype A`.

Partial: The explicit formula for $\Psi$ is not proved here; Mathlib's isomorphism is built from
coset representatives. -/
@[book "prop:indr-function-model"]
theorem indr_function_model {G : Type} [Group G] [Finite G] (H : Subgroup G) (A : Rep ℂ H) :
    (∀ f : G → A, f ∈ coindV H.subtype A.ρ ↔ ∀ (h : H) (x : G), f (h * x) = A.ρ h (f x)) ∧
      (∀ (g : G) (f : coindV H.subtype A.ρ) (x : G),
        (coind H.subtype A.ρ g f : G → A) x = (f : G → A) (x * g)) ∧
      Nonempty (Rep.ind H.subtype A ≅ Rep.coind H.subtype A) := by
  classical
  exact ⟨fun f => Iff.rfl, fun g f x => rfl, ⟨Rep.indCoindIso A⟩⟩

end Math3.A8
