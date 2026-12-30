/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Math3.F8.Ch04Companion

/-!
# F8 Chapter 4: groups have no model companion

This module proves that the theory of groups has no model companion, from Chapter 4 of the volume
F8.

The proof follows the formula `χ(x, y)` of the book: `y` commutes with everything that commutes with
`x`. In a group it is true at `(a, aᵐ)`. By compactness a model of a companion has an elementary
extension with a pair `(a, c)` that satisfies `χ`, where `c` is no power of `a`. But such a pair
does not satisfy `χ` in a larger group.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe w

/-! ### The language and the theory of groups -/

/-- The function symbols `·`, `⁻¹` and `1` of the language of groups. -/
inductive QelmGroupFunc : ℕ → Type
  | one : QelmGroupFunc 0
  | inv : QelmGroupFunc 1
  | mul : QelmGroupFunc 2

/-- The language of groups `{·, ⁻¹, 1}`. -/
def qelmGroupLang : Language.{0, 0} :=
  ⟨QelmGroupFunc, fun _ => Empty⟩

/-- The product of two terms. -/
def qelmMul {α : Type w} (s t : qelmGroupLang.Term α) : qelmGroupLang.Term α :=
  Functions.apply₂ (L := qelmGroupLang) QelmGroupFunc.mul s t

/-- The inverse of a term. -/
def qelmInv {α : Type w} (t : qelmGroupLang.Term α) : qelmGroupLang.Term α :=
  Functions.apply₁ (L := qelmGroupLang) QelmGroupFunc.inv t

/-- The term `1`. -/
def qelmOne {α : Type w} : qelmGroupLang.Term α :=
  Constants.term (L := qelmGroupLang) QelmGroupFunc.one

/-- The axiom `∀ x y z, (x y) z = x (y z)`. -/
def qelmAssoc : qelmGroupLang.Sentence :=
  ∀' ∀' ∀' (qelmMul (qelmMul (&0) (&1)) (&2) =' qelmMul (&0) (qelmMul (&1) (&2)))

/-- The axiom `∀ x, 1 x = x`. -/
def qelmOneMul : qelmGroupLang.Sentence :=
  ∀' (qelmMul qelmOne (&0) =' &0)

/-- The axiom `∀ x, x⁻¹ x = 1`. -/
def qelmInvMul : qelmGroupLang.Sentence :=
  ∀' (qelmMul (qelmInv (&0)) (&0) =' qelmOne)

/-- The theory of groups. -/
def qelmGroupTheory : qelmGroupLang.Theory :=
  {qelmAssoc, qelmOneMul, qelmInvMul}

/-- A group as a structure for the language of groups. -/
@[instance_reducible]
def qelmGroupStructure (G : Type w) [Group G] : qelmGroupLang.Structure G where
  funMap {n} f := match n, f with
    | _, QelmGroupFunc.one => fun _ => 1
    | _, QelmGroupFunc.inv => fun x => (x 0)⁻¹
    | _, QelmGroupFunc.mul => fun x => x 0 * x 1
  RelMap r := Empty.elim r

/-- The product of a structure for the language of groups. -/
def qelmOp {M : Type w} [qelmGroupLang.Structure M] (a b : M) : M :=
  funMap (L := qelmGroupLang) QelmGroupFunc.mul ![a, b]

theorem qelm_realize_mul {M : Type w} [qelmGroupLang.Structure M] {α : Type*}
    (s t : qelmGroupLang.Term α) (v : α → M) :
    (qelmMul s t).realize v = qelmOp (s.realize v) (t.realize v) :=
  Term.realize_functions_apply₂

theorem qelm_realize_one {M : Type w} [qelmGroupLang.Structure M] {α : Type*} (v : α → M) :
    (qelmOne : qelmGroupLang.Term α).realize v =
      funMap (L := qelmGroupLang) QelmGroupFunc.one ![] :=
  congrArg (funMap (L := qelmGroupLang) QelmGroupFunc.one) (Subsingleton.elim _ _)

theorem qelm_realize_inv {M : Type w} [qelmGroupLang.Structure M] {α : Type*}
    (t : qelmGroupLang.Term α) (v : α → M) :
    (qelmInv t).realize v = funMap (L := qelmGroupLang) QelmGroupFunc.inv ![t.realize v] :=
  Term.realize_functions_apply₁

/-- A structure is a model of the theory of groups if and only if it is a group with its product,
its inverse and its unit. -/
theorem qelm_group_model {M : Type w} [S : qelmGroupLang.Structure M] :
    M ⊨ qelmGroupTheory ↔ ∃ g : Group M, @qelmGroupStructure M g = S := by
  constructor
  · intro h
    have h1 : M ⊨ qelmAssoc := Theory.realize_sentence_of_mem qelmGroupTheory (Or.inl rfl)
    have h2 : M ⊨ qelmOneMul :=
      Theory.realize_sentence_of_mem qelmGroupTheory (Or.inr (Or.inl rfl))
    have h3 : M ⊨ qelmInvMul :=
      Theory.realize_sentence_of_mem qelmGroupTheory (Or.inr (Or.inr rfl))
    let _ : Mul M := ⟨qelmOp⟩
    let _ : Inv M := ⟨fun a => funMap (L := qelmGroupLang) QelmGroupFunc.inv ![a]⟩
    let _ : One M := ⟨funMap (L := qelmGroupLang) QelmGroupFunc.one ![]⟩
    refine ⟨Group.ofLeftAxioms ?_ ?_ ?_, ?_⟩
    · intro a b c
      have h4 : qelmOp (qelmOp a b) c = qelmOp a (qelmOp b c) := by
        simpa [qelm_realize_mul, Fin.snoc] using h1 a b c
      exact h4
    · intro a
      have h4 : qelmOp (funMap (L := qelmGroupLang) QelmGroupFunc.one ![]) a = a := by
        simpa [qelm_realize_mul, qelm_realize_one, Fin.snoc] using h2 a
      exact h4
    · intro a
      have h4 : qelmOp (funMap (L := qelmGroupLang) QelmGroupFunc.inv ![a]) a =
          funMap (L := qelmGroupLang) QelmGroupFunc.one ![] := by
        simpa [qelm_realize_mul, qelm_realize_one, qelm_realize_inv, Fin.snoc] using h3 a
      exact h4
    · refine Structure.ext ?_ ?_
      · funext n f x
        cases f with
        | one =>
          have h4 : ![] = x := Subsingleton.elim _ _
          exact congrArg (@funMap qelmGroupLang M S 0 QelmGroupFunc.one) h4
        | inv =>
          have h4 : ![x 0] = x := funext fun i => by fin_cases i; rfl
          exact congrArg (@funMap qelmGroupLang M S 1 QelmGroupFunc.inv) h4
        | mul =>
          have h4 : ![x 0, x 1] = x := funext fun i => by fin_cases i <;> rfl
          exact congrArg (@funMap qelmGroupLang M S 2 QelmGroupFunc.mul) h4
      · funext n r
        exact Empty.elim r
  · rintro ⟨g, rfl⟩
    let _ := qelmGroupStructure M
    refine (Theory.model_iff _).2 ?_
    rintro σ (rfl | rfl | rfl)
    · intro a b c
      exact mul_assoc a b c
    · intro a
      exact one_mul a
    · intro a
      exact inv_mul_cancel a

/-- An injective homomorphism of groups is an embedding of structures. -/
def qelmGroupEmbedding {G H : Type w} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) :
    @Embedding qelmGroupLang G H (qelmGroupStructure G) (qelmGroupStructure H) :=
  letI := qelmGroupStructure G
  letI := qelmGroupStructure H
  { toFun := f
    inj' := hf
    map_fun' := fun {n} f' x => match n, f' with
      | _, QelmGroupFunc.one => map_one f
      | _, QelmGroupFunc.inv => map_inv f (x 0)
      | _, QelmGroupFunc.mul => map_mul f (x 0) (x 1)
    map_rel' := fun r => Empty.elim r }

theorem qelm_map_op {M N : Type w} [qelmGroupLang.Structure M] [qelmGroupLang.Structure N]
    (e : M ↪[qelmGroupLang] N) (a b : M) : e (qelmOp a b) = qelmOp (e a) (e b) :=
  (e.map_fun (L := qelmGroupLang) QelmGroupFunc.mul ![a, b]).trans
    (congrArg _ (funext fun i => by fin_cases i <;> rfl))

/-! ### The formula of the proof -/

/-- The formula `χ(x, y) = ∀ z (z x = x z → z y = y z)`: `y` commutes with everything that commutes
with `x`. -/
def qelmChi {α : Type w} (x y : α) : qelmGroupLang.Formula α :=
  ∀' ((qelmMul (&0) (Term.var (Sum.inl x)) =' qelmMul (Term.var (Sum.inl x)) (&0)).imp
    (qelmMul (&0) (Term.var (Sum.inl y)) =' qelmMul (Term.var (Sum.inl y)) (&0)))

theorem qelm_realize_chi {M : Type w} [qelmGroupLang.Structure M] {α : Type*} (x y : α)
    (v : α → M) : (qelmChi x y).Realize v ↔
      ∀ z : M, qelmOp z (v x) = qelmOp (v x) z → qelmOp z (v y) = qelmOp (v y) z :=
  forall_congr' fun z => by
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_bdEqual]
    simp only [qelm_realize_mul]
    rfl

open Classical in
/-- If `c` is not a power of `a`, then the group lies in a larger group with an element `t` that
commutes with `a` and not with `c`. The larger group is the group of the permutations of two copies
of `G`. The element `t` exchanges the two copies of the powers of `a`. -/
theorem qelm_group_extension {G : Type w} [Group G] {a c : G} (hc : c ∉ Subgroup.zpowers a) :
    ∃ (H : Type w) (_ : Group H) (f : G →* H) (t : H), Function.Injective f ∧
      t * f a = f a * t ∧ t * f c ≠ f c * t := by
  let F : G → Equiv.Perm (G × Bool) := fun g => (Equiv.mulLeft g).prodCongr (Equiv.refl Bool)
  let s : G × Bool → G × Bool := fun p =>
    if p.1 ∈ Subgroup.zpowers a then (p.1, !p.2) else p
  have hs : Function.Involutive s := by
    rintro ⟨x, b⟩
    by_cases hx : x ∈ Subgroup.zpowers a <;> simp [s, hx]
  refine ⟨Equiv.Perm (G × Bool), inferInstance, MonoidHom.mk' F fun g h => ?_, hs.toPerm,
    fun g h hgh => ?_, ?_, fun h => ?_⟩
  · ext p <;> simp [F, mul_assoc]
  · have h1 := congrArg (fun e : Equiv.Perm (G × Bool) => (e (1, true)).1) hgh
    simpa [F] using h1
  · refine Equiv.ext fun p => ?_
    obtain ⟨x, b⟩ := p
    have h1 : a * x ∈ Subgroup.zpowers a ↔ x ∈ Subgroup.zpowers a :=
      Subgroup.mul_mem_cancel_left _ (Subgroup.mem_zpowers a)
    by_cases hx : x ∈ Subgroup.zpowers a <;> simp [F, s, hx, h1]
  · have h1 := congrArg (fun e : Equiv.Perm (G × Bool) => (e (1, true)).2) h
    simp [F, s, hc, one_mem] at h1

/-! ### No model companion -/

/-- **Theorem (No companion for groups).** The theory of groups in the language `{·, ⁻¹, 1}` has no
model companion. -/
@[book "thm:qelm-groups"]
theorem qelm_groups : ¬ ∃ T : qelmGroupLang.Theory, QelmIsModelCompanion qelmGroupTheory T := by
  rintro ⟨T, hT, hup, hdown⟩
  -- a model `G` of `T` over the infinite cyclic group
  let _ := qelmGroupStructure (Multiplicative ℤ)
  obtain ⟨G, _, hG, ⟨f⟩⟩ := hup (Multiplicative ℤ) (qelm_group_model.2 ⟨_, rfl⟩)
  have hneG : Nonempty G := ⟨f 1⟩
  let p : ℤ → G := fun m => f (Multiplicative.ofAdd m)
  have hp : Function.Injective p := f.injective.comp Multiplicative.ofAdd.injective
  -- in a group over `G` the elements `p m` are the powers of `p 1`
  have pow : ∀ (H : Type) (g : Group H) (e : @Embedding qelmGroupLang G H _ (qelmGroupStructure H))
      (m : ℤ), e (p m) = e (p 1) ^ m := by
    intro H g e m
    let _ := qelmGroupStructure H
    let h : Multiplicative ℤ →* H := MonoidHom.mk' (e ∘ f) fun a b =>
      (congrArg e (qelm_map_op f a b)).trans (qelm_map_op e (f a) (f b))
    have h1 : h (Multiplicative.ofAdd m) = h (Multiplicative.ofAdd 1) ^ m := by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    exact h1
  have hchi : ∀ m : ℤ, ∀ z : G, qelmOp z (p 1) = qelmOp (p 1) z →
      qelmOp z (p m) = qelmOp (p m) z := by
    intro m z hz
    obtain ⟨H, S, hH, ⟨e⟩⟩ := hdown G hG
    obtain ⟨g, rfl⟩ := qelm_group_model.1 hH
    let _ := qelmGroupStructure H
    refine e.injective ((qelm_map_op e _ _).trans (Eq.trans ?_ (qelm_map_op e _ _).symm))
    have h1 : e z * e (p 1) = e (p 1) * e z :=
      (qelm_map_op e _ _).symm.trans ((congrArg e hz).trans (qelm_map_op e _ _))
    have h2 : e z * e (p m) = e (p m) * e z := by
      rw [pow H g e m]
      exact (Commute.zpow_right h1 m).eq
    exact h2
  -- an elementary extension `K` with `c` that is no power
  let ν : ℤ → qelmGroupLang.Formula (G ⊕ Unit) := fun m =>
    ((Term.var (Sum.inr ()) : qelmGroupLang.Term (G ⊕ Unit)).equal (Term.var (Sum.inl (p m)))).not
  have hν : ∀ (m : ℤ) (N : Type) [qelmGroupLang.Structure N] (x : G ⊕ Unit → N),
      (ν m).Realize x ↔ x (Sum.inr ()) ≠ x (Sum.inl (p m)) := fun m N _ x => by
    rw [Formula.realize_not, Formula.realize_equal]
    rfl
  have hνi : Function.Injective ν := by
    intro m n hmn
    by_contra hne
    have h1 := (hν m G (Sum.elim id fun _ => p n)).2 fun h => hne (hp h.symm)
    rw [hmn] at h1
    exact (hν n G _).1 h1 rfl
  obtain ⟨K, _, _, x, hK, hx⟩ := cpct_compactness.{0, 0, 0, 0} T
    ({ψ | ∃ θ : qelmGroupLang.Formula G, θ.Realize (id : G → G) ∧ ψ = θ.relabel Sum.inl} ∪
      ({qelmChi (Sum.inl (p 1)) (Sum.inr ())} ∪ Set.range ν)) fun Γ₀ hΓ hfin => by
    obtain ⟨m, hm⟩ := (hfin.preimage hνi.injOn).exists_notMem
    refine ⟨G, _, hneG, Sum.elim id fun _ => p m, hG, fun φ hφ => ?_⟩
    obtain ⟨θ, hθ, rfl⟩ | rfl | ⟨n, rfl⟩ := hΓ hφ
    · exact Formula.realize_relabel.2 hθ
    · exact (qelm_realize_chi _ _ _).2 (hchi m)
    · refine (hν n G _).2 fun h => hm ?_
      have h1 : m = n := hp h
      rw [h1]
      exact hφ
  let j : G ↪ₑ[qelmGroupLang] K := ⟨x ∘ Sum.inl, mstr_elementary_of_true fun ψ hψ =>
    Formula.realize_relabel.1 (hx _ (Or.inl ⟨ψ, hψ, rfl⟩))⟩
  have hc : ∀ m, x (Sum.inr ()) ≠ j (p m) := fun m =>
    (hν m K x).1 (hx _ (Or.inr (Or.inr ⟨m, rfl⟩)))
  have hxc := hx _ (Or.inr (Or.inl rfl))
  -- a group `H` over `K`, and a larger group with an element `t`
  obtain ⟨H, S, hH, ⟨e⟩⟩ := hdown K hK
  obtain ⟨g, rfl⟩ := qelm_group_model.1 hH
  let _ := qelmGroupStructure H
  have hcH : e (x (Sum.inr ())) ∉ Subgroup.zpowers (e (j (p 1))) := by
    rintro ⟨m, hm⟩
    refine hc m (e.injective (hm.symm.trans ?_))
    exact (pow H g (e.comp j.toEmbedding) m).symm
  obtain ⟨H', g', f', t, hf', ht, hn⟩ := qelm_group_extension hcH
  let _ := qelmGroupStructure H'
  obtain ⟨K', _, hK', ⟨e'⟩⟩ := hup H' (qelm_group_model.2 ⟨_, rfl⟩)
  let i : K ↪[qelmGroupLang] K' := e'.comp ((qelmGroupEmbedding f' hf').comp e)
  obtain ⟨E, hE⟩ := hT.elementary hK hK' i
  have h1 := (qelm_realize_chi _ _ _).1 ((E.map_formula _ x).2 hxc) (e' t)
  rw [hE] at h1
  have h2 : qelmOp (e' t) ((i ∘ x) (Sum.inl (p 1))) = qelmOp ((i ∘ x) (Sum.inl (p 1))) (e' t) :=
    (qelm_map_op e' _ _).symm.trans ((congrArg e' ht).trans (qelm_map_op e' _ _))
  exact hn (e'.injective ((qelm_map_op e' _ _).trans ((h1 h2).trans (qelm_map_op e' _ _).symm)))

end Math3.F8
