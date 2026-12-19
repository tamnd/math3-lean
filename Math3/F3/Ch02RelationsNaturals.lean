/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F1.Ch11NToQ
import Math3.F3.Ch01Axioms

/-!
# F3 Chapter 2: relations, functions and the natural numbers

This module states and proves the results of Chapter 2 of the volume F3.

* The Kuratowski pair and its property, and the product of two sets.
* Functions as sets of pairs, and the set `B^A` of the functions from `A` to `B`.
* The successor, transitive sets, and the set `ω` of the von Neumann naturals.
* Induction on `ω`, the Peano system `(ω, 0, s)`, and the recursion theorem.
* The order of `ω` is membership, and `ω` is well ordered.

The sets are the type `ZFSet` of Mathlib. The von Neumann natural with index `k` is `vN k` of
Chapter 1. Each declaration that carries a statement of the book quotes it in its docstring and
has the attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F3

universe u

open ZFSet

/-! ### Pairs and products -/

/-- **Definition (Kuratowski pair).** For sets `a` and `b`, the Kuratowski pair of `a` and `b` is
the set `(a, b) = {{a}, {a, b}}`. -/
@[book "def:zrel-kuratowski-pair"]
def kpair (a b : ZFSet.{u}) : ZFSet.{u} :=
  {{a}, {a, b}}

/-- The Kuratowski pair is the pair `ZFSet.pair` of Mathlib. -/
theorem kpair_eq_pair (a b : ZFSet.{u}) : kpair a b = ZFSet.pair a b :=
  rfl

/-- **Theorem (The property of the pair).** For all sets `a, b, c, d`: `(a, b) = (c, d)` if and only
if `a = c` and `b = d`. -/
@[book "thm:zrel-pair"]
theorem kpair_inj {a b c d : ZFSet.{u}} : kpair a b = kpair c d ↔ a = c ∧ b = d :=
  pair_inj

/-- **Proposition (The product is a set).** For all sets `A` and `B` there is exactly one set whose
elements are the pairs `(a, b)` with `a ∈ A` and `b ∈ B`. -/
@[book "prop:zrel-product-set"]
theorem existsUnique_product (A B : ZFSet.{u}) :
    ∃! P : ZFSet.{u}, ∀ z, z ∈ P ↔ ∃ a ∈ A, ∃ b ∈ B, z = kpair a b := by
  refine ⟨ZFSet.prod A B, fun z => mem_prod, fun P hP => ZFSet.ext fun z => ?_⟩
  rw [hP z, mem_prod]
  rfl

/-- **Definition (Product).** The product of the sets `A` and `B` is the set
`A × B = {z ∈ 𝒫(𝒫(A ∪ B)) : ∃ a ∈ A ∃ b ∈ B, z = (a, b)}`. -/
@[book "def:zrel-product"]
noncomputable def product (A B : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a ∈ A, ∃ b ∈ B, z = kpair a b) (powerset (powerset (A ∪ B)))

theorem mem_product {A B z : ZFSet.{u}} :
    z ∈ product A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = kpair a b := by
  rw [product, mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  refine mem_powerset.2 fun w hw => mem_powerset.2 fun v hv => ?_
  rcases mem_pair.1 hw with rfl | rfl
  · rw [mem_singleton.1 hv]
    exact mem_union.2 (Or.inl ha)
  · rcases mem_pair.1 hv with rfl | rfl
    · exact mem_union.2 (Or.inl ha)
    · exact mem_union.2 (Or.inr hb)

/-- The product of the book is the product `ZFSet.prod` of Mathlib. -/
theorem product_eq_prod (A B : ZFSet.{u}) : product A B = ZFSet.prod A B :=
  ZFSet.ext fun _ => by rw [mem_product, mem_prod]; rfl

/-! ### Functions -/

/-- **Definition (Function).** A function is a relation `f` such that for each `x ∈ dom f` there is
exactly one `y` with `(x, y) ∈ f`.

In Lean: each element of `f` is a pair, and two pairs of `f` with the same first coordinate have
the same second coordinate. -/
@[book "def:zrel-function"]
def IsFunctionSet (f : ZFSet.{u}) : Prop :=
  (∀ z ∈ f, ∃ x y, z = kpair x y) ∧ ∀ x y y', kpair x y ∈ f → kpair x y' ∈ f → y = y'

/-- **Definition (Function).** A function from `A` to `B`, written `f : A → B`, is a function `f`
with `dom f = A` and `ran f ⊆ B`. -/
@[book "def:zrel-function"]
def IsFunctionFromTo (f A B : ZFSet.{u}) : Prop :=
  IsFunctionSet f ∧ (∀ x, x ∈ A ↔ ∃ y, kpair x y ∈ f) ∧ ∀ x y, kpair x y ∈ f → y ∈ B

theorem IsFunctionFromTo.subset_prod {f A B : ZFSet.{u}} (h : IsFunctionFromTo f A B) :
    f ⊆ ZFSet.prod A B := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := h.1.1 z hz
  exact pair_mem_prod.2 ⟨(h.2.1 x).2 ⟨y, hz⟩, h.2.2 x y hz⟩

/-- **Proposition (The functions from A to B form a set).** For all sets `A` and `B` there is
exactly one set `B^A` whose elements are the functions from `A` to `B`. -/
@[book "prop:zrel-functions-set"]
theorem existsUnique_functions (A B : ZFSet.{u}) :
    ∃! F : ZFSet.{u}, ∀ f, f ∈ F ↔ IsFunctionFromTo f A B := by
  refine ⟨ZFSet.sep (fun f => IsFunctionFromTo f A B) (powerset (ZFSet.prod A B)), fun f => ?_,
    fun F hF => ZFSet.ext fun f => ?_⟩
  · rw [mem_sep, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.subset_prod, h⟩⟩
  · rw [hF f, mem_sep, mem_powerset]
    exact ⟨fun h => ⟨h.subset_prod, h⟩, fun h => h.2⟩

/-! ### The successor and transitive sets -/

/-- **Definition (Successor).** The successor of a set `x` is the set `S(x) = x ∪ {x}`.

In Lean: `insert x x`, the set `{x} ∪ x`. -/
@[book "def:zrel-successor"]
def succ (x : ZFSet.{u}) : ZFSet.{u} :=
  insert x x

theorem mem_succ {x z : ZFSet.{u}} : z ∈ succ x ↔ z ∈ x ∨ z = x := by
  rw [succ, mem_insert_iff, or_comm]

theorem succ_injective : Function.Injective succ.{u} := by
  intro x y h
  have hx : x ∈ succ y := h ▸ mem_succ.2 (Or.inr rfl)
  have hy : y ∈ succ x := h ▸ mem_succ.2 (Or.inr rfl)
  rcases mem_succ.1 hx with hx | hx
  · rcases mem_succ.1 hy with hy | hy
    · exact absurd hx (mem_asymm hy)
    · exact hy.symm
  · exact hx

theorem succ_ne_empty (x : ZFSet.{u}) : succ x ≠ ∅ := by
  intro h
  have : x ∈ succ x := mem_succ.2 (Or.inr rfl)
  rw [h] at this
  exact notMem_empty x this

/-- **Definition (Transitive set).** A set `x` is a transitive set if each element of an element of
`x` is an element of `x`: if `z ∈ y` and `y ∈ x`, then `z ∈ x`. -/
@[book "def:zrel-transitive"]
def IsTransitiveSet (x : ZFSet.{u}) : Prop :=
  ∀ y ∈ x, ∀ z ∈ y, z ∈ x

/-- A transitive set of the book is a transitive set `ZFSet.IsTransitive` of Mathlib. -/
theorem isTransitiveSet_iff (x : ZFSet.{u}) : IsTransitiveSet x ↔ x.IsTransitive :=
  ⟨fun h y hy _ hz => h y hy _ hz, fun h y hy _ hz => h y hy hz⟩

/-! ### The set ω -/

theorem vN_succ (k : ℕ) : vN.{u} (k + 1) = succ (vN k) :=
  rfl

theorem mem_vN {k : ℕ} {y : ZFSet.{u}} : y ∈ vN k ↔ ∃ i < k, y = vN i := by
  induction k with
  | zero => simp [vN, notMem_empty]
  | succ k ih =>
    rw [vN_succ, mem_succ, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      exacts [⟨i, by omega, rfl⟩, ⟨k, by omega, rfl⟩]
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr rfl]

theorem vN_mem_of_isInductive {J : ZFSet.{u}} (hJ : IsInductive J) (k : ℕ) : vN k ∈ J := by
  induction k with
  | zero => exact hJ.1
  | succ k ih => exact hJ.2 _ ih

/-- **Definition (The set omega).** The set `ω` is the intersection of all inductive sets:
`ω = {x ∈ I : x ∈ J for each inductive set J}`, where `I` is any inductive set. Its elements are
the von Neumann naturals, or natural numbers.

In Lean: `I` is the inductive set `ZFSet.omega` of Mathlib. The theorem `sep_isInductive_eq_omega`
shows that any inductive set `I` gives the same set. -/
@[book "def:zrel-omega"]
noncomputable def omega : ZFSet.{u} :=
  ZFSet.sep (fun x => ∀ J, IsInductive J → x ∈ J) ZFSet.omega

theorem isInductive_range_vN : IsInductive (ZFSet.range fun k : ULift.{u} ℕ => vN.{u} k.down) := by
  refine ⟨mem_range.2 ⟨⟨0⟩, rfl⟩, fun x hx => ?_⟩
  obtain ⟨⟨k⟩, rfl⟩ := mem_range.1 hx
  exact mem_range.2 ⟨⟨k + 1⟩, rfl⟩

/-- The elements of `ω` are the von Neumann naturals `vN k`. -/
theorem mem_omega {x : ZFSet.{u}} : x ∈ omega ↔ ∃ k, x = vN k := by
  rw [omega, mem_sep]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨⟨k⟩, rfl⟩ := mem_range.1 (h _ isInductive_range_vN)
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨vN_mem_of_isInductive isInductive_omega k, fun J hJ => vN_mem_of_isInductive hJ k⟩

theorem vN_mem_omega (k : ℕ) : vN.{u} k ∈ omega :=
  mem_omega.2 ⟨k, rfl⟩

/-- Any inductive set `I` gives the same set `ω`. -/
theorem sep_isInductive_eq_omega {I : ZFSet.{u}} (hI : IsInductive I) :
    ZFSet.sep (fun x => ∀ J, IsInductive J → x ∈ J) I = omega := by
  refine ZFSet.ext fun x => ?_
  rw [mem_sep, omega, mem_sep]
  exact ⟨fun h => ⟨h.2 _ isInductive_omega, h.2⟩, fun h => ⟨h.2 I hI, h.2⟩⟩

theorem isInductive_omega' : IsInductive omega.{u} :=
  ⟨vN_mem_omega 0, fun x hx => by
    obtain ⟨k, rfl⟩ := mem_omega.1 hx
    exact vN_mem_omega (k + 1)⟩

/-- **Proposition (The naturals are transitive).** Each natural number is a transitive set, and `ω`
is a transitive set. -/
@[book "prop:zrel-nat-transitive"]
theorem nat_transitive :
    (∀ n ∈ omega.{u}, IsTransitiveSet n) ∧ IsTransitiveSet omega.{u} := by
  refine ⟨fun n hn => ?_, fun y hy z hz => ?_⟩
  · obtain ⟨k, rfl⟩ := mem_omega.1 hn
    intro y hy z hz
    obtain ⟨i, hi, rfl⟩ := mem_vN.1 hy
    obtain ⟨j, hj, rfl⟩ := mem_vN.1 hz
    exact mem_vN.2 ⟨j, hj.trans hi, rfl⟩
  · obtain ⟨k, rfl⟩ := mem_omega.1 hy
    obtain ⟨i, -, rfl⟩ := mem_vN.1 hz
    exact vN_mem_omega i

/-- **Theorem (Induction on omega).** Let `A ⊆ ω`. If `0 ∈ A`, and `S(n) ∈ A` for each `n ∈ A`, then
`A = ω`. -/
@[book "thm:zrel-omega-induction"]
theorem omega_induction {A : ZFSet.{u}} (hA : A ⊆ omega) (h0 : ∅ ∈ A)
    (hS : ∀ n ∈ A, succ n ∈ A) : A = omega := by
  refine ZFSet.ext fun x => ⟨fun hx => hA hx, fun hx => ?_⟩
  exact (mem_sep.1 hx).2 A ⟨h0, hS⟩

/-- The successor of an element of `ω` is in `ω`. -/
theorem succ_mem_omega {n : ZFSet.{u}} (hn : n ∈ omega) : succ n ∈ omega :=
  isInductive_omega'.2 n hn

/-- **Theorem (omega is a Peano system).** Let `s = {(n, S(n)) : n ∈ ω}`. Then `s` is a function from
`ω` to `ω`, and `(ω, 0, s)` is a Peano system.

In Lean: the set `s` is cut out of `ω × ω` by separation. The Peano system is the one of F1 on the
type of the elements of `ω`, with the start `0 = ∅` and the step `n ↦ S(n)`. -/
@[book "thm:zrel-omega-peano"]
theorem omega_peano :
    IsFunctionFromTo (ZFSet.sep (fun z => ∃ n ∈ omega, z = kpair n (succ n))
        (ZFSet.prod omega omega)) omega omega ∧
      Math3.F1.IsPeanoSystem omega.{u} ⟨∅, vN_mem_omega 0⟩
        (fun n => ⟨succ n.1, succ_mem_omega n.2⟩) := by
  refine ⟨⟨⟨fun z hz => ?_, fun x y y' hy hy' => ?_⟩, fun x => ?_, fun x y hxy => ?_⟩,
    ⟨fun m n h => ?_, fun n h => ?_, fun S h0 hS => ?_⟩⟩
  · obtain ⟨n, -, rfl⟩ := (mem_sep.1 hz).2
    exact ⟨n, succ n, rfl⟩
  · obtain ⟨n, -, e⟩ := (mem_sep.1 hy).2
    obtain ⟨n', -, e'⟩ := (mem_sep.1 hy').2
    obtain ⟨rfl, rfl⟩ := kpair_inj.1 e
    obtain ⟨rfl, rfl⟩ := kpair_inj.1 e'
    rfl
  · constructor
    · intro hx
      exact ⟨succ x, mem_sep.2 ⟨pair_mem_prod.2 ⟨hx, succ_mem_omega hx⟩, x, hx, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨n, hn, e⟩ := (mem_sep.1 hy).2
      obtain ⟨rfl, rfl⟩ := kpair_inj.1 e
      exact hn
  · obtain ⟨n, hn, e⟩ := (mem_sep.1 hxy).2
    obtain ⟨rfl, rfl⟩ := kpair_inj.1 e
    exact succ_mem_omega hn
  · exact Subtype.ext (succ_injective (congrArg Subtype.val h))
  · exact succ_ne_empty n.1 (congrArg Subtype.val h)
  · let A : ZFSet.{u} := ZFSet.sep (fun x => ∃ hx : x ∈ omega, ⟨x, hx⟩ ∈ S) omega
    have hA : A = omega := by
      refine omega_induction (fun x hx => (mem_sep.1 hx).1) (mem_sep.2 ⟨vN_mem_omega 0, _, h0⟩) ?_
      intro n hn
      obtain ⟨hn, hn', hS'⟩ := mem_sep.1 hn
      exact mem_sep.2 ⟨succ_mem_omega hn, _, hS _ hS'⟩
    refine Set.eq_univ_of_forall fun ⟨x, hx⟩ => ?_
    rw [← hA] at hx
    obtain ⟨-, _, hx'⟩ := mem_sep.1 hx
    exact hx'

/-! ### Recursion -/

/-- The value of a function `g` at `y`, chosen among the `y'` with `(y, y') ∈ g`. -/
noncomputable def apply (g y : ZFSet.{u}) : ZFSet.{u} :=
  Classical.epsilon fun y' => kpair y y' ∈ g

theorem kpair_apply_mem {g A B y : ZFSet.{u}} (hg : IsFunctionFromTo g A B) (hy : y ∈ A) :
    kpair y (apply g y) ∈ g :=
  Classical.epsilon_spec ((hg.2.1 y).1 hy)

/-- The values `a, g(a), g(g(a)), …` of the function of the recursion theorem. -/
noncomputable def recVal (a g : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => a
  | k + 1 => apply g (recVal a g k)

/-- **Theorem (The recursion theorem in ZF).** Let `X` be a set, `a ∈ X` and `g : X → X`. Then there
is exactly one function `f : ω → X` with `f(0) = a` and `f(S(n)) = g(f(n))` for each `n ∈ ω`.

In Lean: the two rules read `(0, a) ∈ f`, and `(S(n), y') ∈ f` whenever `(n, y) ∈ f` and
`(y, y') ∈ g`. -/
@[book "thm:zrel-recursion"]
theorem recursion {X a g : ZFSet.{u}} (ha : a ∈ X) (hg : IsFunctionFromTo g X X) :
    ∃! f : ZFSet.{u}, IsFunctionFromTo f omega X ∧ kpair ∅ a ∈ f ∧
      ∀ n y y', kpair n y ∈ f → kpair y y' ∈ g → kpair (succ n) y' ∈ f := by
  have hX : ∀ k, recVal a g k ∈ X := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih => exact hg.2.2 _ _ (kpair_apply_mem hg ih)
  let f₀ : ZFSet.{u} := ZFSet.range fun k : ULift.{u} ℕ => kpair (vN k.down) (recVal a g k.down)
  have hf₀ : ∀ z, z ∈ f₀ ↔ ∃ k, z = kpair (vN k) (recVal a g k) := by
    intro z
    rw [mem_range]
    exact ⟨fun ⟨⟨k⟩, e⟩ => ⟨k, e.symm⟩, fun ⟨k, e⟩ => ⟨⟨k⟩, e.symm⟩⟩
  have hpair : ∀ x y, kpair x y ∈ f₀ ↔ ∃ k, x = vN k ∧ y = recVal a g k := by
    intro x y
    rw [hf₀]
    exact exists_congr fun k => kpair_inj
  refine ⟨f₀, ⟨⟨⟨fun z hz => ?_, fun x y y' hy hy' => ?_⟩, fun x => ?_, fun x y hxy => ?_⟩, ?_,
    fun n y y' hy hy' => ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ := (hf₀ z).1 hz
    exact ⟨_, _, rfl⟩
  · obtain ⟨k, rfl, rfl⟩ := (hpair _ _).1 hy
    obtain ⟨k', e, rfl⟩ := (hpair _ _).1 hy'
    rw [vN_injective e]
  · rw [mem_omega]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨recVal a g k, (hpair _ _).2 ⟨k, rfl, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨k, rfl, -⟩ := (hpair _ _).1 hy
      exact ⟨k, rfl⟩
  · obtain ⟨k, -, rfl⟩ := (hpair _ _).1 hxy
    exact hX k
  · exact (hpair _ _).2 ⟨0, rfl, rfl⟩
  · obtain ⟨k, rfl, rfl⟩ := (hpair _ _).1 hy
    refine (hpair _ _).2 ⟨k + 1, rfl, ?_⟩
    exact hg.1.2 _ _ _ hy' (kpair_apply_mem hg (hX k))
  · rintro f ⟨hf, hf0, hfS⟩
    have hk : ∀ k, kpair (vN k) (recVal a g k) ∈ f := by
      intro k
      induction k with
      | zero => exact hf0
      | succ k ih => exact hfS _ _ _ ih (kpair_apply_mem hg (hX k))
    refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨x, y, rfl⟩ := hf.1.1 z hz
      obtain ⟨k, rfl⟩ := mem_omega.1 ((hf.2.1 x).2 ⟨y, hz⟩)
      rw [hf.1.2 _ _ _ hz (hk k)]
      exact (hpair _ _).2 ⟨k, rfl, rfl⟩
    · obtain ⟨k, rfl⟩ := (hf₀ z).1 hz
      exact hk k

/-! ### Order and membership -/

theorem vN_mem_vN_iff {i j : ℕ} : vN.{u} i ∈ vN j ↔ i < j := by
  rw [mem_vN]
  exact ⟨fun ⟨k, hk, e⟩ => vN_injective e ▸ hk, fun h => ⟨i, h, rfl⟩⟩

/-- **Proposition (Order and membership).** For all `m, n ∈ ω`: `m < n` if and only if `m ∈ n`; and
if `m ∈ n`, then `m ⊊ n`. So each natural is the set of the naturals below it:
`n = {m ∈ ω : m < n}`.

In Lean: the naturals of `ω` are `vN i`, and the order of `ω` is the order of the indices. -/
@[book "prop:zrel-order-membership"]
theorem order_membership (i j : ℕ) :
    (i < j ↔ vN.{u} i ∈ vN j) ∧ (vN.{u} i ∈ vN j → vN.{u} i ⊆ vN j ∧ vN.{u} i ≠ vN j) ∧
      vN.{u} j = ZFSet.sep (fun m => ∃ k < j, m = vN k) omega := by
  refine ⟨vN_mem_vN_iff.symm, fun h => ⟨fun z hz => ?_, fun e => ?_⟩, ZFSet.ext fun z => ?_⟩
  · exact nat_transitive.1 _ (vN_mem_omega j) _ h z hz
  · rw [e] at h
    exact mem_irrefl _ h
  · rw [mem_sep, mem_vN]
    exact ⟨fun ⟨k, hk, e⟩ => ⟨e ▸ vN_mem_omega k, k, hk, e⟩, fun h => h.2⟩

/-- **Proposition (omega is well ordered by membership).** Each nonempty subset `X` of `ω` has a
least element: an `m ∈ X` with `m ≤ k` for each `k ∈ X`.

In Lean: the naturals of `ω` are `vN i`, and the order of `ω` is the order of the indices. -/
@[book "prop:zrel-omega-well-ordered"]
theorem omega_wellOrdered {X : ZFSet.{u}} (hX : X ⊆ omega) (hne : X.Nonempty) :
    ∃ i, vN.{u} i ∈ X ∧ ∀ j, vN.{u} j ∈ X → i ≤ j := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨k, rfl⟩ := mem_omega.1 (hX hx)
  have hex : ∃ i, vN.{u} i ∈ X := ⟨k, hx⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩

end Math3.F3
