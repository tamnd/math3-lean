/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch02Ramsey
import Math3.F8.Ch02Universal

/-!
# F8 Chapter 2: indiscernible sequences

This module defines indiscernible sequences and proves that they exist, from Chapter 2 of the
volume F8. The proof uses the compactness theorem and the theorem of Ramsey.

An `L(A)`-formula in the variables `x` is written as an `L`-formula whose variables are the
elements of `A` and the variables `x`; each element of `A` has itself as its value. This is the
bijection `BoundedFormula.constantsVarsEquiv` of Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language

universe u v w w' w''

section Definition

variable (L : Language.{u, v}) {M : Type w} [L.Structure M] {I : Type w'} [LinearOrder I]
  {l : ℕ}

/-- **Definition (Indiscernible sequence).** Let `M` be an `L`-structure, `A ⊆ M` and `I` a linear
order. Let `(a_i)_{i ∈ I}` be a family of elements of `M`, or of tuples in `M` of one fixed length.
It is an indiscernible sequence over `A` if
`M ⊨ φ(a_{i_1}, …, a_{i_n}) ↔ M ⊨ φ(a_{j_1}, …, a_{j_n})` for all `n`, all `L(A)`-formulas
`φ(x_1, …, x_n)`, and all `i_1 < ⋯ < i_n` and `j_1 < ⋯ < j_n` in `I`. Without "over `A`" we mean
`A = ∅`.

In Lean: the family consists of tuples `a i` of one length `l`; a family of elements is the case
`l = 1`. The variable `(m, t)` of `φ` is the place `t` of the tuple `x_m`. -/
@[book "def:cpct-indiscernible"]
def CpctIsIndiscernible (A : Set M) (a : I → Fin l → M) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (A ⊕ (Fin n × Fin l))) (i j : Fin n → I), StrictMono i →
    StrictMono j →
      (φ.Realize (Sum.elim (fun p : A => (p : M)) fun x => a (i x.1) x.2) ↔
        φ.Realize (Sum.elim (fun p : A => (p : M)) fun x => a (j x.1) x.2))

end Definition

section Existence

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {I : Type w'} [LinearOrder I]
  {l : ℕ}

/-- The variables of an `L(A)`-formula `φ(x_1, …, x_n)`, with the index `i_m` for `x_m`. -/
def cpctPlace (A : Set M) {n : ℕ} (i : Fin n → I) :
    A ⊕ (Fin n × Fin l) → M ⊕ (I × Fin l) :=
  Sum.map (fun p : A => (p : M)) fun x => (i x.1, x.2)

omit [LinearOrder I] in
theorem cpct_place_comp (A : Set M) {n : ℕ} (i : Fin n → I) {K : Type w''}
    (x : M ⊕ (I × Fin l) → K) :
    x ∘ cpctPlace A i =
      Sum.elim (fun p : A => x (Sum.inl p)) fun y => x (Sum.inr (i y.1, y.2)) := by
  funext y
  rcases y with y | y <;> rfl

/-- **Theorem (Indiscernible sequences exist).** Let `M` be an `L`-structure, `A ⊆ M`,
`(b_n)_{n ∈ ℕ}` a sequence in `M`, and `I` a linear order. Then there are an elementary extension
`N` of `M` and a sequence `(a_i)_{i ∈ I}` in `N` that is indiscernible over `A`, with the following
property. If an `L(A)`-formula `φ` is true in `M` of `(b_{m_1}, …, b_{m_n})` for all
`m_1 < ⋯ < m_n`, then it is true in `N` of `(a_{i_1}, …, a_{i_n})` for all `i_1 < ⋯ < i_n` in `I`.

In Lean: `N` is an elementary extension of `M` by the map `e`, so the set `A` in `N` is `e '' A`.
The theorem is proved for sequences of tuples of one length `l`; the statement of the book is the
case `l = 1`. -/
@[book "thm:cpct-indiscernibles"]
theorem cpct_indiscernibles [Nonempty M] (A : Set M) (b : ℕ → Fin l → M) (I : Type w')
    [LinearOrder I] :
    ∃ (N : Type (max u v w w')) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a : I → Fin l → N),
      CpctIsIndiscernible L (e '' A) a ∧
      ∀ (n : ℕ) (φ : L.Formula (A ⊕ (Fin n × Fin l))),
        (∀ m : Fin n → ℕ, StrictMono m →
          φ.Realize (Sum.elim (fun p : A => (p : M)) fun x => b (m x.1) x.2)) →
        ∀ i : Fin n → I, StrictMono i →
          φ.Realize (Sum.elim (fun p : A => e p) fun x => a (i x.1) x.2) := by
  classical
  let at' : ∀ {n : ℕ}, L.Formula (A ⊕ (Fin n × Fin l)) → (Fin n → ℕ) → Prop := fun φ m =>
    φ.Realize (Sum.elim (fun p : A => (p : M)) fun x => b (m x.1) x.2)
  let Γ₁ : Set (L.Formula (M ⊕ (I × Fin l))) :=
    {θ | ∃ ψ : L.Formula M, ψ.Realize (id : M → M) ∧ θ = ψ.relabel Sum.inl}
  let Γ₂ : Set (L.Formula (M ⊕ (I × Fin l))) :=
    {θ | ∃ (n : ℕ) (φ : L.Formula (A ⊕ (Fin n × Fin l))) (i : Fin n → I), StrictMono i ∧
      (∀ m : Fin n → ℕ, StrictMono m → at' φ m) ∧ θ = φ.relabel (cpctPlace A i)}
  let Γ₃ : Set (L.Formula (M ⊕ (I × Fin l))) :=
    {θ | ∃ (n : ℕ) (φ : L.Formula (A ⊕ (Fin n × Fin l))) (i j : Fin n → I), StrictMono i ∧
      StrictMono j ∧ θ = (φ.relabel (cpctPlace A i)).iff (φ.relabel (cpctPlace A j))}
  have hfin : ∀ Γ₀ : Set (L.Formula (M ⊕ (I × Fin l))), Γ₀ ⊆ Γ₁ ∪ (Γ₂ ∪ Γ₃) → Γ₀.Finite →
      ∃ (P : Type w) (_ : L.Structure P) (_ : Nonempty P) (x : M ⊕ (I × Fin l) → P),
        P ⊨ (∅ : L.Theory) ∧ ∀ θ ∈ Γ₀, θ.Realize x := by
    intro Γ₀ hΓ₀ hf
    have hΓf : Finite Γ₀ := hf.to_subtype
    let ι₂ := {θ : L.Formula (M ⊕ (I × Fin l)) // θ ∈ Γ₀ ∧ θ ∈ Γ₂}
    let ι₃ := {θ : L.Formula (M ⊕ (I × Fin l)) // θ ∈ Γ₀ ∧ θ ∈ Γ₃}
    have hι₂ : Finite ι₂ := Finite.of_injective (fun c : ι₂ => (⟨c.1, c.2.1⟩ : Γ₀))
      fun c d hcd => Subtype.ext (Subtype.mk.inj hcd)
    have hι₃ : Finite ι₃ := Finite.of_injective (fun c : ι₃ => (⟨c.1, c.2.1⟩ : Γ₀))
      fun c d hcd => Subtype.ext (Subtype.mk.inj hcd)
    have h₂ : ∀ c : ι₂, ∃ (n : ℕ) (φ : L.Formula (A ⊕ (Fin n × Fin l))) (i : Fin n → I),
        StrictMono i ∧ (∀ m : Fin n → ℕ, StrictMono m → at' φ m) ∧
          c.1 = φ.relabel (cpctPlace A i) := fun c => c.2.2
    have h₃ : ∀ c : ι₃, ∃ (n : ℕ) (φ : L.Formula (A ⊕ (Fin n × Fin l))) (i j : Fin n → I),
        StrictMono i ∧ StrictMono j ∧
          c.1 = (φ.relabel (cpctPlace A i)).iff (φ.relabel (cpctPlace A j)) := fun c => c.2.2
    choose n₂ φ₂ i₂ hi₂ hE₂ e₂ using h₂
    choose n₃ φ₃ i₃ j₃ hi₃ hj₃ e₃ using h₃
    obtain ⟨Z, hZ, hhom⟩ := cpct_homogeneous_tuples
      (Set.range fun c : ι₃ => (⟨n₃ c, fun m => at' (φ₃ c) m⟩ : Σ n : ℕ, (Fin n → ℕ) → Prop))
      (Set.finite_range _)
    let J : Set I := (⋃ c, Set.range (i₂ c)) ∪
      ((⋃ c, Set.range (i₃ c)) ∪ ⋃ c, Set.range (j₃ c))
    have hJ : J.Finite := (Set.finite_iUnion fun c => Set.finite_range (i₂ c)).union
      ((Set.finite_iUnion fun c => Set.finite_range (i₃ c)).union
        (Set.finite_iUnion fun c => Set.finite_range (j₃ c)))
    obtain ⟨q, hq, hqZ⟩ := cpct_order_map hJ hZ
    have hmono : ∀ {n : ℕ} (i : Fin n → I), StrictMono i → (∀ t, i t ∈ J) →
        StrictMono (q ∘ i) := fun i hi hiJ s t hst => hq _ (hiJ s) _ (hiJ t) (hi hst)
    let x : M ⊕ (I × Fin l) → M := Sum.elim id fun y => b (q y.1) y.2
    have hval : ∀ {n : ℕ} (φ : L.Formula (A ⊕ (Fin n × Fin l))) (i : Fin n → I),
        (φ.relabel (cpctPlace A i)).Realize x ↔ at' φ (q ∘ i) := fun φ i =>
      Formula.realize_relabel.trans
        (iff_of_eq (congrArg (fun y => φ.Realize y) (cpct_place_comp A i x)))
    refine ⟨M, inferInstance, inferInstance, x, inferInstance, fun θ hθ => ?_⟩
    rcases hΓ₀ hθ with ⟨ψ, hψ, rfl⟩ | h1 | h1
    · exact Formula.realize_relabel.2 hψ
    · let c : ι₂ := ⟨θ, hθ, h1⟩
      refine (iff_of_eq (congrArg (fun χ : L.Formula (M ⊕ (I × Fin l)) => χ.Realize x)
        (e₂ c))).2 ((hval _ _).2 (hE₂ c _ (hmono _ (hi₂ c) fun t => ?_)))
      exact Or.inl (Set.mem_iUnion.2 ⟨c, t, rfl⟩)
    · let c : ι₃ := ⟨θ, hθ, h1⟩
      refine (iff_of_eq (congrArg (fun χ : L.Formula (M ⊕ (I × Fin l)) => χ.Realize x)
        (e₃ c))).2 (Formula.realize_iff.2 ((hval _ _).trans (Iff.trans ?_ (hval _ _).symm)))
      refine hhom _ ⟨c, rfl⟩ (q ∘ i₃ c) (q ∘ j₃ c) (hmono _ (hi₃ c) fun t => ?_)
        (hmono _ (hj₃ c) fun t => ?_) (fun t => hqZ _) fun t => hqZ _
      · exact Or.inr (Or.inl (Set.mem_iUnion.2 ⟨c, t, rfl⟩))
      · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨c, t, rfl⟩))
  obtain ⟨N, iN, _, x, -, hx⟩ := cpct_compactness (∅ : L.Theory) _ hfin
  have hel : ∀ ψ : L.Formula M, ψ.Realize (id : M → M) →
      ψ.Realize (fun m : M => x (Sum.inl m)) := fun ψ hψ =>
    Formula.realize_relabel.1 (hx _ (Or.inl ⟨ψ, hψ, rfl⟩))
  let e : M ↪ₑ[L] N := ⟨fun m => x (Sum.inl m), mstr_elementary_of_true hel⟩
  have hval : ∀ {n : ℕ} (φ : L.Formula (A ⊕ (Fin n × Fin l))) (i : Fin n → I),
      (φ.relabel (cpctPlace A i)).Realize x ↔
        φ.Realize (Sum.elim (fun p : A => e p) fun y => x (Sum.inr (i y.1, y.2))) := fun φ i =>
    Formula.realize_relabel.trans
      (iff_of_eq (congrArg (fun y => φ.Realize y) (cpct_place_comp A i x)))
  refine ⟨N, iN, e, fun i t => x (Sum.inr (i, t)), fun n φ i j hi hj => ?_,
    fun n φ hφ i hi => (hval φ i).1 (hx _ (Or.inr (Or.inl ⟨n, φ, i, hi, hφ, rfl⟩)))⟩
  choose r hrA hr using fun y : e '' A => y.2
  let ρ : e '' A ⊕ (Fin n × Fin l) → A ⊕ (Fin n × Fin l) :=
    Sum.map (fun y => ⟨r y, hrA y⟩) id
  have hρ : ∀ y : Fin n × Fin l → N, Sum.elim (fun p : A => e p) y ∘ ρ =
      Sum.elim (fun p : e '' A => (p : N)) y := by
    intro y
    funext z
    rcases z with z | z
    · exact hr z
    · rfl
  have h1 := Formula.realize_iff.1
    (hx _ (Or.inr (Or.inr ⟨n, φ.relabel ρ, i, j, hi, hj, rfl⟩)))
  have h2 := ((hval _ i).symm.trans h1).trans (hval _ j)
  rw [Formula.realize_relabel, Formula.realize_relabel, hρ, hρ] at h2
  exact h2

end Existence

end Math3.F8
