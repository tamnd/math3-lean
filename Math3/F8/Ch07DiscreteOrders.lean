/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch07BigModel
import Math3.F8.Ch07DisModels
import Mathlib.Order.CountableDenseLinearOrder

/-!
# F8 Chapter 7: discrete orders without ends

The theory `T_dis` of the discrete orders eliminates quantifiers and is complete, its models are the
orders `I × ℤ`, and `I × ℤ` is `ℵ₀`-saturated if and only if `I` is dense without endpoints.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

universe w w₁

/-! ### Saturation of `I × ℤ` -/

section Saturation

variable {I : Type w} [LinearOrder I]

/-- In an `ℵ₀`-saturated `I × ℤ`, a set of conditions `cᵢ < j` and `j < cᵢ` on a class `j` has a
solution when each finite part of it has one in `I × ℤ`. -/
theorem mtyp_dis_gap [Nonempty I] (h : MtypIsKSaturated mtypDisLang (I ×ₗ ℤ) ℵ₀) {P : Type}
    [Finite P] (c : P → I) (lo hi : Set P)
    (ex : ∀ n : ℕ, ∃ y : I ×ₗ ℤ, (∀ i ∈ lo, toLex (c i, (n : ℤ)) < y) ∧
      ∀ i ∈ hi, y < toLex (c i, -(n : ℤ))) :
    ∃ j : I, (∀ i ∈ lo, c i < j) ∧ ∀ i ∈ hi, j < c i := by
  have : Nonempty (I ×ₗ ℤ) := ‹Nonempty I›.map fun i => toLex (i, 0)
  have hI := mtyp_dis_prod_compat I
  choose t ht using fun (k : ℤ) (i : P) =>
    mtyp_dis_pow hI hI k (Sum.inl i : P ⊕ Fin 1)
  let q : P → I ×ₗ ℤ := fun i => toLex (c i, 0)
  let y₀ : mtypDisLang.Term (P ⊕ Fin 1) := Term.var (Sum.inr 0)
  have hk : ∀ (k : ℤ) (i : P) (y : Fin 1 → I ×ₗ ℤ),
      (t k i).realize (Sum.elim q y) = toLex (c i, k) := fun k i y =>
    ((ht k i (Sum.elim q y) (Sum.elim q y)).1).trans ((mtyp_dis_shift_pow k _).trans
      (congrArg (fun m : ℤ => toLex (c i, m)) (zero_add k)))
  have hlo : ∀ (k : ℤ) (i : P) (y : Fin 1 → I ×ₗ ℤ),
      (qelmLtT mtypDisLt (t k i) y₀).Realize (Sum.elim q y) ↔ toLex (c i, k) < y 0 :=
    fun k i y => (mtyp_dis_ltT _ _ _).trans ((hI.lt _ _).trans
      (iff_of_eq (congrArg (· < y 0) (hk k i y))))
  have hhi : ∀ (k : ℤ) (i : P) (y : Fin 1 → I ×ₗ ℤ),
      (qelmLtT mtypDisLt y₀ (t k i)).Realize (Sum.elim q y) ↔ y 0 < toLex (c i, k) :=
    fun k i y => (mtyp_dis_ltT _ _ _).trans ((hI.lt _ _).trans
      (iff_of_eq (congrArg (y 0 < ·) (hk k i y))))
  let p : Set (mtypDisLang.Formula (P ⊕ Fin 1)) :=
    {φ | ∃ (k : ℤ) (i : P), (i ∈ lo ∧ φ = qelmLtT mtypDisLt (t k i) y₀) ∨
      (i ∈ hi ∧ φ = qelmLtT mtypDisLt y₀ (t k i))}
  have hp : MtypIsPartial q p := by
    intro Γ hΓ hf
    have key : ∀ᶠ n : ℕ in Filter.atTop, ∀ φ ∈ Γ, ∀ y : I ×ₗ ℤ,
        ((∀ i ∈ lo, toLex (c i, (n : ℤ)) < y) ∧ ∀ i ∈ hi, y < toLex (c i, -(n : ℤ))) →
          φ.Realize (Sum.elim q fun _ => y) := by
      refine (Filter.eventually_all_finite hf).2 fun φ hφ => ?_
      obtain ⟨k, i, ⟨hi, rfl⟩ | ⟨hi, rfl⟩⟩ := hΓ hφ
      · filter_upwards [Filter.eventually_ge_atTop k.natAbs] with n hn y hy
        have h1 : k ≤ (n : ℤ) := by omega
        have h2 : (toLex (c i, k) : I ×ₗ ℤ) ≤ toLex (c i, (n : ℤ)) :=
          Prod.Lex.le_iff.2 (Or.inr ⟨rfl, h1⟩)
        exact (hlo k i _).2 (h2.trans_lt (hy.1 i hi))
      · filter_upwards [Filter.eventually_ge_atTop k.natAbs] with n hn y hy
        refine (hhi k i _).2 (lt_of_lt_of_le (hy.2 i hi) (Prod.Lex.le_iff.2 (Or.inr ⟨rfl, ?_⟩)))
        change -(n : ℤ) ≤ k
        omega
    obtain ⟨n, hn⟩ := key.exists
    obtain ⟨y, hy⟩ := ex n
    exact ⟨fun _ => y, fun φ hφ => hn φ hφ y hy⟩
  obtain ⟨y, hy⟩ := h.family q (Cardinal.lt_aleph0_iff_set_finite.2 (Set.finite_range q)) hp
  refine ⟨(ofLex (y 0)).1, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := (hlo (ofLex (y 0)).2 i y).1 (hy _ ⟨_, i, Or.inl ⟨hi, rfl⟩⟩)
    exact (Prod.Lex.lt_iff.1 h1).resolve_right fun h2 => lt_irrefl _ h2.2
  · have h1 := (hhi (ofLex (y 0)).2 i y).1 (hy _ ⟨_, i, Or.inr ⟨hi, rfl⟩⟩)
    exact (Prod.Lex.lt_iff.1 h1).resolve_right fun h2 => lt_irrefl _ h2.2

/-- When `I × ℤ` is `ℵ₀`-saturated, `I` is dense without endpoints. -/
theorem mtyp_dis_dense [Nonempty I] (h : MtypIsKSaturated mtypDisLang (I ×ₗ ℤ) ℵ₀) :
    DenselyOrdered I ∧ NoMinOrder I ∧ NoMaxOrder I := by
  refine ⟨⟨fun i j hij => ?_⟩, ⟨fun i => ?_⟩, ⟨fun i => ?_⟩⟩
  · obtain ⟨m, h1, h2⟩ := mtyp_dis_gap h ![i, j] {0} {1} fun n => ⟨toLex (i, (n : ℤ) + 1), by
      rintro _ rfl
      exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, lt_add_one _⟩), by
      rintro _ rfl
      exact Prod.Lex.lt_iff.2 (Or.inl hij)⟩
    exact ⟨m, h1 0 rfl, h2 1 rfl⟩
  · obtain ⟨m, -, h2⟩ := mtyp_dis_gap h (fun _ : Unit => i) ∅ Set.univ fun n =>
      ⟨toLex (i, -(n : ℤ) - 1), fun _ h1 => h1.elim, fun _ _ =>
        Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, sub_one_lt _⟩)⟩
    exact ⟨m, h2 () trivial⟩
  · obtain ⟨m, h1, -⟩ := mtyp_dis_gap h (fun _ : Unit => i) Set.univ ∅ fun n =>
      ⟨toLex (i, (n : ℤ) + 1), fun _ _ => Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, lt_add_one _⟩),
        fun _ h1 => h1.elim⟩
    exact ⟨m, h1 () trivial⟩

end Saturation

/-! ### Elimination of quantifiers -/

/-- The theory `T_dis` eliminates quantifiers. -/
theorem mtyp_dis_elimination : QelmEliminates mtypDisTheory := by
  refine mtyp_back_and_forth _ fun M N _ _ _ _ _ _ _ hN n a b hab c => ?_
  obtain ⟨J, _, ⟨e⟩⟩ := mtyp_dis_models M
  obtain ⟨I, _, ⟨g⟩⟩ := mtyp_dis_models N
  have : Nonempty I := ⟨(ofLex (g (Classical.arbitrary N))).1⟩
  obtain ⟨_, _, _⟩ := mtyp_dis_dense (hN.equiv g le_rfl)
  have h1 : MtypSameQF mtypDisLang (e ∘ a) (g ∘ b) :=
    ((mtyp_same_embedding e.toElementaryEmbedding a).sameQF).trans
      (hab.trans ((mtyp_same_embedding g.toElementaryEmbedding b).symm.sameQF))
  obtain ⟨d, hd⟩ := mtyp_dis_partner (mtyp_dis_same_qf.1 h1) (e c)
  refine ⟨g.symm d, ?_⟩
  have h2 : MtypSameQF mtypDisLang (e ∘ (Fin.snoc a c : Fin (n + 1) → M))
      (g ∘ (Fin.snoc b (g.symm d) : Fin (n + 1) → N)) := by
    refine mtyp_dis_same_qf.2 (hd _ _ fun k => ?_)
    refine Fin.lastCases (Or.inr ⟨?_, ?_⟩) (fun i => Or.inl ⟨i, ?_, ?_⟩) k <;> simp
  exact ((mtyp_same_embedding e.toElementaryEmbedding (Fin.snoc a c)).symm.sameQF).trans
    (h2.trans (mtyp_same_embedding g.toElementaryEmbedding (Fin.snoc b (g.symm d))).sameQF)

/-- The theory `T_dis` is complete. -/
theorem mtyp_dis_complete : mtypDisTheory.IsComplete :=
  (qelm_complete.{0, 0, 0} mtyp_dis_elimination (Theory.Model.isSatisfiable ℤ)).2
    ⟨fun f => by cases f⟩ ⟨fun r => by cases r⟩

/-- When `I` is dense without endpoints, `I × ℤ` is `ℵ₀`-saturated. -/
theorem mtyp_dis_saturated (I : Type w) [LinearOrder I] [DenselyOrdered I] [NoMinOrder I]
    [NoMaxOrder I] [Nonempty I] : MtypIsKSaturated mtypDisLang (I ×ₗ ℤ) ℵ₀ := by
  have : Nonempty (I ×ₗ ℤ) := ‹Nonempty I›.map fun i => toLex (i, 0)
  intro A hA p hp
  have : Finite A := Cardinal.lt_aleph0_iff_finite.1 hA
  obtain ⟨N, _, f, hN⟩ := mtyp_realize_family (ι := Unit) (P := fun _ => A)
    (β := fun _ => Fin 1) (fun _ => (Subtype.val : A → I ×ₗ ℤ)) (fun _ => p) fun _ => hp.1
  obtain ⟨x, hx⟩ := hN ()
  have : N ⊨ mtypDisTheory := (f.theory_model_iff _).1 inferInstance
  have : Nonempty N := ‹Nonempty (I ×ₗ ℤ)›.map f
  obtain ⟨J, _, ⟨e⟩⟩ := mtyp_dis_models N
  have : Nonempty (J ×ₗ ℤ) := ‹Nonempty N›.map e
  have h1 : MtypSameQF mtypDisLang (e ∘ f ∘ (Subtype.val : A → I ×ₗ ℤ)) Subtype.val :=
    ((mtyp_same_embedding e.toElementaryEmbedding _).trans (mtyp_same_embedding f _)).sameQF
  obtain ⟨d, hd⟩ := mtyp_dis_partner (mtyp_dis_same_qf.1 h1) (e (x 0))
  have h2 : MtypSame mtypDisLang (e ∘ Sum.elim (f ∘ (Subtype.val : A → I ×ₗ ℤ)) x)
      (Sum.elim (Subtype.val : A → I ×ₗ ℤ) fun _ => d) := by
    refine mtyp_same_of_qf mtyp_dis_elimination (mtyp_dis_same_qf.2 (hd _ _ fun k => ?_))
    rcases k with a | i
    · exact Or.inl ⟨a, rfl, rfl⟩
    · exact Or.inr ⟨congrArg (fun j => e (x j)) (Subsingleton.elim i 0), rfl⟩
  exact ⟨fun _ => d, fun φ hφ => (h2 φ).1
    ((mtyp_same_embedding e.toElementaryEmbedding _ φ).2 (hx φ hφ))⟩

/-- A countable model of `T_dis` is saturated if and only if it is isomorphic to `ℚ × ℤ`. -/
theorem mtyp_dis_countable (M : Type w) [mtypDisLang.Structure M] [M ⊨ mtypDisTheory] [Nonempty M]
    [Countable M] : MtypIsSaturated mtypDisLang M ↔ Nonempty (M ≃[mtypDisLang] (ℚ ×ₗ ℤ)) := by
  obtain ⟨I, _, ⟨e⟩⟩ := mtyp_dis_models M
  have : Nonempty I := ⟨(ofLex (e (Classical.arbitrary M))).1⟩
  have hinf : Infinite M := by
    refine Infinite.of_injective (fun k : ℤ => e.symm (toLex (Classical.arbitrary I, k)))
      fun k l h => ?_
    exact congrArg (fun p : I ×ₗ ℤ => (ofLex p).2) (e.symm.injective h)
  have hI : Countable I := by
    refine Function.Injective.countable (f := fun i : I => e.symm (toLex (i, 0))) fun i j h => ?_
    exact congrArg (fun p : I ×ₗ ℤ => (ofLex p).1) (e.symm.injective h)
  have hc : #M = ℵ₀ := Cardinal.mk_eq_aleph0 M
  unfold MtypIsSaturated
  rw [hc]
  constructor
  · intro h
    obtain ⟨_, _, _⟩ := mtyp_dis_dense (h.equiv e le_rfl)
    obtain ⟨f⟩ := Order.iso_of_countable_dense I ℚ
    obtain ⟨g, -⟩ := mtyp_dis_iso (mtyp_dis_prod_compat I) (mtyp_dis_prod_compat ℚ)
      (Prod.Lex.prodLexCongr f (OrderIso.refl ℤ)) fun _ => rfl
    exact ⟨g.comp e⟩
  · rintro ⟨g⟩
    have : Nonempty (ℚ ×ₗ ℤ) := ⟨toLex (0, 0)⟩
    exact (mtyp_dis_saturated ℚ).equiv g.symm (by rw [Cardinal.lift_aleph0, Cardinal.lift_aleph0])

/-! ### The classes and the first copy -/

theorem mtyp_dis_iterate {I : Type w} [LinearOrder I] (p : I ×ₗ ℤ) (k : ℕ) :
    mtypDisS^[k] p = toLex ((ofLex p).1, (ofLex p).2 + k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc]
    rfl

/-- An isomorphism of a model with `I × ℤ` maps elements at finite distance, and only those, into
the same copy of `ℤ`. -/
theorem mtyp_dis_same_class {M : Type w} [mtypDisLang.Structure M] {I : Type w₁} [LinearOrder I]
    (e : M ≃[mtypDisLang] (I ×ₗ ℤ)) (x y : M) :
    (ofLex (e x)).1 = (ofLex (e y)).1 ↔ ∃ k : ℕ, mtypDisS^[k] x = y ∨ mtypDisS^[k] y = x := by
  have hs : Function.Semiconj e (mtypDisS : M → M) mtypDisS := fun z =>
    (HomClass.map_fun e mtypDisSucc ![z]).trans (mtyp_dis_fun_succ _)
  have hk : ∀ (k : ℕ) (z : M),
      e (mtypDisS^[k] z) = toLex ((ofLex (e z)).1, (ofLex (e z)).2 + k) := fun k z =>
    (hs.iterate_right k z).trans (mtyp_dis_iterate _ k)
  have hz : ∀ (k : ℕ) (z z' : M), (ofLex (e z)).1 = (ofLex (e z')).1 →
      (ofLex (e z)).2 + k = (ofLex (e z')).2 → mtypDisS^[k] z = z' := fun k z z' h1 h2 =>
    e.injective ((hk k z).trans (congrArg toLex (Prod.ext h1 h2)))
  constructor
  · intro h
    rcases le_total (ofLex (e x)).2 (ofLex (e y)).2 with h1 | h1
    · exact ⟨((ofLex (e y)).2 - (ofLex (e x)).2).toNat, Or.inl (hz _ _ _ h (by omega))⟩
    · exact ⟨((ofLex (e x)).2 - (ofLex (e y)).2).toNat, Or.inr (hz _ _ _ h.symm (by omega))⟩
  · rintro ⟨k, rfl | rfl⟩
    · rw [hk]
      rfl
    · rw [hk]
      rfl

/-- The order of the copies of `ℤ` is the order of the classes: `[x] < [y]` if `x < y` and the
distance is not finite. -/
theorem mtyp_dis_class_lt {M : Type w} [mtypDisLang.Structure M] {I : Type w₁} [LinearOrder I]
    (e : M ≃[mtypDisLang] (I ×ₗ ℤ)) (x y : M) :
    (ofLex (e x)).1 < (ofLex (e y)).1 ↔
      mtypDisL x y ∧ ¬∃ k : ℕ, mtypDisS^[k] x = y ∨ mtypDisS^[k] y = x := by
  have h : mtypDisL x y ↔ e x < e y :=
    (StrongHomClass.map_rel e mtypDisLt ![x, y]).symm.trans
      ((mtyp_dis_rel _).trans ((mtyp_dis_prod_compat I).lt _ _))
  rw [h, ← mtyp_dis_same_class e, Prod.Lex.lt_iff]
  exact ⟨fun h1 => ⟨Or.inl h1, h1.ne⟩, fun h1 => h1.1.resolve_right fun h2 => h1.2 h2.1⟩

/-- The first copy of `ℤ` in `ℤ + ℤ` is an elementary substructure. -/
theorem mtyp_dis_first_copy :
    ∃ e : ℤ ↪ₑ[mtypDisLang] (Fin 2 ×ₗ ℤ), ∀ k : ℤ, e k = toLex (0, k) := by
  have : Nonempty (Fin 2 ×ₗ ℤ) := ⟨toLex (0, 0)⟩
  let i : ℤ ↪[mtypDisLang] (Fin 2 ×ₗ ℤ) :=
    { toFun := fun k => toLex (0, k)
      inj' := fun k l h => congrArg (fun p : Fin 2 ×ₗ ℤ => (ofLex p).2) h
      map_fun' := fun {n} f x => by
        cases f with
        | succ => rfl
        | pred => rfl
      map_rel' := fun {n} r x => by
        cases r with
        | lt =>
          exact Prod.Lex.lt_iff.trans
            ⟨fun h => h.elim (fun h1 => absurd h1 (lt_irrefl _)) And.right,
              fun h => Or.inr ⟨rfl, h⟩⟩ }
  obtain ⟨e, he⟩ := (qelm_elementary.{0, 0, 0, 0, 0} mtyp_dis_elimination).2 i
  exact ⟨e, fun k => congrFun he k⟩

/-! ### The main theorem -/

/-- **Theorem (Discrete orders without ends).** Let `𝓛 = {<, S, S⁻¹}`, and let `T_dis` say that `<`
is a linear order, that `S(S⁻¹(x)) = x = S⁻¹(S(x))`, that `x < S(x)`, and that no `y` lies strictly
between `x` and `S(x)`.

"1. `T_dis` eliminates quantifiers and is complete. So it axiomatizes `Th(ℤ, <, S, S⁻¹)`.
2. Each model of `T_dis` is isomorphic to `I × ℤ` for some nonempty linear order `I`, the order of
its classes.
3. `I × ℤ` is `ℵ₀`-saturated if and only if `I` is dense without endpoints. The countable saturated
model is `ℚ × ℤ`.
4. `ℤ`, as the first copy in `ℤ + ℤ = {0, 1} × ℤ`, is an elementary substructure."

In Lean: `I ×ₗ ℤ` is the product with the lexicographic order and `S(i, k) = (i, k + 1)`, and
`mtypDisS` and `mtypDisL` are the values of `S` and `<` in a structure. Part 1 also says that a
sentence follows from `T_dis` if and only if it is true in `ℤ`. Part 2 also says that each `I × ℤ`
is a model, that two elements are in the same copy of `ℤ` if and only if their distance is finite,
and that the order of the copies is the order of the classes. In part 3 a countable model of `T_dis`
is saturated if and only if it is isomorphic to `ℚ × ℤ`. Part 4 has an elementary embedding of `ℤ`
with the values `(0, k)`. -/
@[book "thm:mtyp-discrete-orders"]
theorem mtyp_discrete_orders :
    (QelmEliminates mtypDisTheory ∧ mtypDisTheory.IsComplete ∧
      ∀ φ : mtypDisLang.Sentence, mtypDisTheory ⊨ᵇ φ ↔ ℤ ⊨ φ) ∧
    ((∀ (I : Type w) [LinearOrder I], (I ×ₗ ℤ) ⊨ mtypDisTheory) ∧
      ∀ (M : Type w) [mtypDisLang.Structure M] [Nonempty M], M ⊨ mtypDisTheory →
        ∃ (I : Type w) (_ : LinearOrder I) (_ : Nonempty I) (e : M ≃[mtypDisLang] (I ×ₗ ℤ)),
          ∀ x y : M,
            ((ofLex (e x)).1 = (ofLex (e y)).1 ↔
              ∃ k : ℕ, mtypDisS^[k] x = y ∨ mtypDisS^[k] y = x) ∧
            ((ofLex (e x)).1 < (ofLex (e y)).1 ↔
              mtypDisL x y ∧ ¬∃ k : ℕ, mtypDisS^[k] x = y ∨ mtypDisS^[k] y = x)) ∧
    ((∀ (I : Type w) [LinearOrder I] [Nonempty I],
        MtypIsKSaturated mtypDisLang (I ×ₗ ℤ) ℵ₀ ↔
          DenselyOrdered I ∧ NoMinOrder I ∧ NoMaxOrder I) ∧
      ∀ (M : Type w) [mtypDisLang.Structure M] [Nonempty M] [Countable M], M ⊨ mtypDisTheory →
        (MtypIsSaturated mtypDisLang M ↔ Nonempty (M ≃[mtypDisLang] (ℚ ×ₗ ℤ)))) ∧
    ∃ e : ℤ ↪ₑ[mtypDisLang] (Fin 2 ×ₗ ℤ), ∀ k : ℤ, e k = toLex (0, k) := by
  refine ⟨⟨mtyp_dis_elimination, mtyp_dis_complete, fun φ =>
    (mtyp_dis_complete.realize_sentence_iff φ ℤ).symm⟩, ⟨fun I _ => mtyp_dis_prod_model I,
    fun M _ _ hM => ?_⟩, ⟨fun I _ _ => ⟨mtyp_dis_dense, fun ⟨_, _, _⟩ => mtyp_dis_saturated I⟩,
    fun M _ _ _ hM => mtyp_dis_countable M⟩, mtyp_dis_first_copy⟩
  obtain ⟨I, _, ⟨e⟩⟩ := mtyp_dis_models M
  exact ⟨I, inferInstance, ⟨(ofLex (e (Classical.arbitrary M))).1⟩, e, fun x y =>
    ⟨mtyp_dis_same_class e x y, mtyp_dis_class_lt e x y⟩⟩

end Math3.F8
