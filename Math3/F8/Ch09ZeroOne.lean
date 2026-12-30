/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.SetTheory.Cardinal.Finite
import Math3.F8.Ch03Pseudofinite
import Math3.F8.Ch09RandomGraph

/-!
# F8 Chapter 9: the zero-one law

This module ties Section 9.7 of the volume F8. Almost all finite graphs satisfy a given extension
axiom, so each sentence is true in almost all finite graphs or in almost none, and the random graph
is pseudofinite.

The count of the graphs in which a pair `(U, T \ U)` has no witness exchanges the edges between `T`
and its complement with a second choice of such edges. This gives a bijection, so the edges to `T`
can be counted alone.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter Topology

universe w

/-! ### The edges between a set and its complement -/

section Cross

variable {V : Type w} (T : Finset V)

/-- The edges of a graph between the complement of `T` and `T`. -/
def fraiCross (G : SimpleGraph V) (z : {z // ¬ z ∈ T}) (x : {x // x ∈ T}) : Prop := G.Adj z x

/-- The graph `G` with other edges between the complement of `T` and `T`. -/
def fraiReplace (G : SimpleGraph V) (g : {z // ¬ z ∈ T} → {x // x ∈ T} → Prop) :
    SimpleGraph V where
  Adj x y := (∃ (hx : ¬ x ∈ T) (hy : y ∈ T), g ⟨x, hx⟩ ⟨y, hy⟩) ∨
    (∃ (hy : ¬ y ∈ T) (hx : x ∈ T), g ⟨y, hy⟩ ⟨x, hx⟩) ∨ ((x ∈ T ↔ y ∈ T) ∧ G.Adj x y)
  symm := ⟨by
    rintro x y (h | h | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨by
    rintro x (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h⟩)
    · exact h1 h2
    · exact h1 h2
    · exact G.loopless.irrefl x h⟩

/-- The new edges are the given ones. -/
theorem frai_cross_replace (G : SimpleGraph V) (g : {z // ¬ z ∈ T} → {x // x ∈ T} → Prop) :
    fraiCross T (fraiReplace T G g) = g := by
  funext z x
  refine propext ⟨?_, fun h => Or.inl ⟨z.2, x.2, h⟩⟩
  rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact h
  · exact absurd x.2 h
  · exact absurd (h.2 x.2) z.2

/-- The old edges give the old graph again. -/
theorem frai_replace_cross (G : SimpleGraph V) (g : {z // ¬ z ∈ T} → {x // x ∈ T} → Prop) :
    fraiReplace T (fraiReplace T G g) (fraiCross T G) = G := by
  ext x y
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h3⟩⟩)
    · exact h
    · exact h.symm
    · exact absurd (h.2 h2) h1
    · exact absurd (h.1 h2) h1
    · exact h3
  · intro h
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · exact Or.inr (Or.inr ⟨iff_of_true hx hy, Or.inr (Or.inr ⟨iff_of_true hx hy, h⟩)⟩)
    · exact Or.inr (Or.inl ⟨hy, hx, h.symm⟩)
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr (Or.inr ⟨iff_of_false hx hy, Or.inr (Or.inr ⟨iff_of_false hx hy, h⟩)⟩)

/-- The exchange of the edges between `T` and its complement with a second choice. -/
def fraiExchange : Equiv.Perm (SimpleGraph V × ({z // ¬ z ∈ T} → {x // x ∈ T} → Prop)) where
  toFun p := (fraiReplace T p.1 p.2, fraiCross T p.1)
  invFun p := (fraiReplace T p.1 p.2, fraiCross T p.1)
  left_inv p := Prod.ext (frai_replace_cross T p.1 p.2) (frai_cross_replace T p.1 p.2)
  right_inv p := Prod.ext (frai_replace_cross T p.1 p.2) (frai_cross_replace T p.1 p.2)

/-- The part of `T` that lies in `U`. -/
def fraiPart (U : Finset V) (x : {x // x ∈ T}) : Prop := (x : V) ∈ U

/-- The vertices of `U` have no witness: no vertex outside `T` is joined to exactly the vertices of
`U` in `T`. -/
def FraiNoWitness (U : Finset V) (G : SimpleGraph V) : Prop :=
  ∀ z : {z // ¬ z ∈ T}, fraiCross T G z ≠ fraiPart T U

/-- The number of the elements that are different from one element. -/
theorem frai_card_ne {X : Type*} [Finite X] (x : X) :
    Nat.card {y : X // ¬ y = x} + 1 = Nat.card X := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl fun y : X => y = x)
  rw [Nat.card_sum, Nat.card_unique] at h
  omega

/-- The number of the graphs in which `U` has no witness. -/
theorem frai_card_noWitness [Finite V] (U : Finset V) :
    Nat.card {G // FraiNoWitness T U G} * (2 ^ T.card) ^ (Nat.card V - T.card) =
      Nat.card (SimpleGraph V) * (2 ^ T.card - 1) ^ (Nat.card V - T.card) := by
  classical
  have hT : Nat.card {x // x ∈ T} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hV : Nat.card {z // ¬ z ∈ T} = Nat.card V - T.card := by
    have h := Nat.card_congr (Equiv.sumCompl fun x : V => x ∈ T)
    rw [Nat.card_sum, hT] at h
    omega
  have hP : Nat.card ({x // x ∈ T} → Prop) = 2 ^ T.card := by
    rw [Nat.card_fun, hT, Nat.card_eq_fintype_card, Fintype.card_prop]
  have h1 : Nat.card {f : {x // x ∈ T} → Prop // ¬ f = fraiPart T U} = 2 ^ T.card - 1 := by
    have h := frai_card_ne (fraiPart T U)
    rw [hP] at h
    omega
  have h2 : Nat.card {g : {z // ¬ z ∈ T} → {x // x ∈ T} → Prop //
      ∀ z, ¬ g z = fraiPart T U} = (2 ^ T.card - 1) ^ (Nat.card V - T.card) := by
    rw [Nat.card_congr (Equiv.subtypePiEquivPi
      (p := fun _ (f : {x // x ∈ T} → Prop) => ¬ f = fraiPart T U)), Nat.card_fun, h1, hV]
  have h3 : {p : SimpleGraph V × ({z // ¬ z ∈ T} → {x // x ∈ T} → Prop) //
      FraiNoWitness T U p.1} ≃ {p : SimpleGraph V × ({z // ¬ z ∈ T} → {x // x ∈ T} → Prop) //
        ∀ z, ¬ p.2 z = fraiPart T U} :=
    (fraiExchange T).subtypeEquiv fun p => Iff.rfl
  have h5 : {p : SimpleGraph V × ({z // ¬ z ∈ T} → {x // x ∈ T} → Prop) //
      ∀ z, ¬ p.2 z = fraiPart T U} ≃ SimpleGraph V ×
        {g : {z // ¬ z ∈ T} → {x // x ∈ T} → Prop // ∀ z, ¬ g z = fraiPart T U} :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h4 := Nat.card_congr ((Equiv.prodSubtypeFstEquivSubtypeProd
    (p := FraiNoWitness T U)).symm.trans (h3.trans h5))
  rwa [Nat.card_prod, Nat.card_prod, h2, Nat.card_fun, hP, hV] at h4

end Cross

/-! ### Fractions of graphs -/

/-- The fraction of the graphs on `n` vertices that have the property `P`. -/
noncomputable def fraiFraction (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (Nat.card {G // P G} : ℝ) / Nat.card (SimpleGraph (Fin n))

section Fraction

variable {n : ℕ} {P Q : SimpleGraph (Fin n) → Prop}

/-- There is a graph on `n` vertices. -/
theorem frai_card_graphs_pos (n : ℕ) : (0 : ℝ) < Nat.card (SimpleGraph (Fin n)) :=
  Nat.cast_pos.2 Nat.card_pos

/-- A fraction is not negative. -/
theorem frai_fraction_nonneg (P : SimpleGraph (Fin n) → Prop) : 0 ≤ fraiFraction n P := by
  unfold fraiFraction
  positivity

/-- A weaker property has a larger fraction. -/
theorem frai_fraction_mono (h : ∀ G, P G → Q G) : fraiFraction n P ≤ fraiFraction n Q := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (frai_card_graphs_pos n).le
  exact Nat.card_le_card_of_injective (Subtype.map id h) (Subtype.map_injective h fun _ _ h => h)

/-- The fractions of a property and of its negation. -/
theorem frai_fraction_not (P : SimpleGraph (Fin n) → Prop) :
    fraiFraction n P + fraiFraction n (fun G => ¬ P G) = 1 := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum] at h
  rw [fraiFraction, fraiFraction, ← add_div, ← Nat.cast_add, h]
  exact div_self (frai_card_graphs_pos n).ne'

/-- The fraction of a union is at most the sum of the fractions. -/
theorem frai_fraction_exists {ι : Type*} (s : Finset ι) (P : ι → SimpleGraph (Fin n) → Prop) :
    fraiFraction n (fun G => ∃ i ∈ s, P i G) ≤ ∑ i ∈ s, fraiFraction n (P i) := by
  classical
  have key : ∀ Q : SimpleGraph (Fin n) → Prop,
      Nat.card {G // Q G} = (Finset.univ.filter Q).card := fun Q => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : Nat.card {G // ∃ i ∈ s, P i G} ≤ ∑ i ∈ s, Nat.card {G // P i G} := by
    simp_rw [key]
    refine (Finset.card_le_card fun G hG => ?_).trans Finset.card_biUnion_le
    have h1 : ∃ i ∈ s, P i G := by simpa using hG
    simpa using h1
  unfold fraiFraction
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 h) (frai_card_graphs_pos n).le

/-- The fraction of the graphs in which `U ⊆ T` has no witness. -/
theorem frai_fraction_noWitness (T U : Finset (Fin n)) :
    fraiFraction n (FraiNoWitness T U) = (1 - ((2 : ℝ) ^ T.card)⁻¹) ^ (n - T.card) := by
  have h := frai_card_noWitness T U
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
  have h2 : (0 : ℝ) < 2 ^ T.card := by positivity
  have h1 := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := T.card))] at h1
  have h3 : (1 - ((2 : ℝ) ^ T.card)⁻¹) = (2 ^ T.card - 1) / 2 ^ T.card := by
    rw [sub_div, div_self h2.ne', one_div]
  rw [h3, div_pow, fraiFraction, div_eq_div_iff (frai_card_graphs_pos n).ne' (by positivity), h1,
    mul_comm]

end Fraction

/-! ### The count -/

/-- A graph that fails an extension axiom has a set `T` with `k + l` vertices and a part `U` of `T`
without a witness. -/
theorem frai_noWitness_of_fails {V : Type w} {G : SimpleGraph V} {k l : ℕ}
    (h : ¬ (letI := G.structure; V ⊨ fraiExtensionAxiom k l)) :
    ∃ T U : Finset V, T.card = k + l ∧ U ⊆ T ∧ FraiNoWitness T U G := by
  classical
  rw [frai_extensionAxiom_realize] at h
  push Not at h
  obtain ⟨a, ha, h⟩ := h
  refine ⟨Finset.univ.image a, Finset.univ.image (a ∘ Sum.inl), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem a (Finset.mem_univ _)
  · rintro ⟨z, hz⟩ hzU
    have h0 : ∀ i, a i ∈ Finset.univ.image a := fun i =>
      Finset.mem_image_of_mem a (Finset.mem_univ i)
    have h1 : ∀ i, G.Adj z (a i) ↔ a i ∈ Finset.univ.image (a ∘ Sum.inl) := fun i =>
      iff_of_eq (congrFun hzU ⟨a i, h0 i⟩)
    have h2 : ∀ i, z ≠ a i := fun i hi => hz (hi ▸ h0 i)
    obtain ⟨j, h3⟩ := h z fun i => ⟨h2 _, (h1 _).2 (Finset.mem_image_of_mem (a ∘ Sum.inl)
      (Finset.mem_univ i))⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((h1 _).1 (h3 (h2 _)))
    exact Sum.inl_ne_inr (ha hi)

/-- **Lemma (Almost all graphs satisfy an extension axiom).** Let `m ≥ 1` and `n ≥ m`. The fraction
of graphs on `{1, ..., n}` that fail some extension axiom for `k` and `l` with `k + l = m` is at
most `f(n, m) = C(n, m) 2 ^ m (1 - 2 ^ (-m)) ^ (n - m)`, and `f(n, m) → 0` as `n → ∞`.

In Lean: the graphs have the vertices `Fin n`, and `fraiFraction n P` is the number of the graphs
with the property `P` divided by the number of all graphs. -/
@[book "lem:frai-count"]
theorem frai_count {m : ℕ} (hm : 1 ≤ m) :
    (∀ n, m ≤ n → fraiFraction n (fun G => ∃ k l, k + l = m ∧
        ¬ (letI := G.structure; Fin n ⊨ fraiExtensionAxiom k l)) ≤
      n.choose m * 2 ^ m * (1 - ((2 : ℝ) ^ m)⁻¹) ^ (n - m)) ∧
    Tendsto (fun n : ℕ => (n.choose m : ℝ) * 2 ^ m * (1 - ((2 : ℝ) ^ m)⁻¹) ^ (n - m)) atTop
      (𝓝 0) := by
  classical
  constructor
  · intro n _
    let s : Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
      (Finset.powersetCard m Finset.univ).sigma fun T => T.powerset
    have hs : s.card = n.choose m * 2 ^ m := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun T hT => by
        rw [Finset.card_powerset, (Finset.mem_powersetCard.1 hT).2], Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine (frai_fraction_mono fun G hG => ?_).trans
      ((frai_fraction_exists s fun p => FraiNoWitness p.1 p.2).trans (le_of_eq ?_))
    · obtain ⟨k, l, hkl, h⟩ := hG
      obtain ⟨T, U, hT, hU, h1⟩ := frai_noWitness_of_fails h
      exact ⟨⟨T, U⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.subset_univ T, hT.trans hkl⟩, Finset.mem_powerset.2 hU⟩, h1⟩
    · rw [Finset.sum_congr rfl fun p hp => by
        rw [frai_fraction_noWitness, (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hp).1).2],
        Finset.sum_const, hs, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · have h2 : (2 : ℝ) ≤ 2 ^ m := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hm
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - ((2 : ℝ) ^ m)⁻¹ := ⟨_, rfl⟩
    have h3 : ((2 : ℝ) ^ m)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h2
    have h4 : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
    have hc0 : 0 < c := by
      rw [hc]
      linarith [show (2 : ℝ)⁻¹ < 1 by norm_num]
    have hc1 : c < 1 := by
      rw [hc]
      linarith
    rw [← hc]
    have h5 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one m
      ((abs_of_pos hc0).trans_lt hc1)).const_mul (2 ^ m * (c ^ m)⁻¹)
    rw [mul_zero] at h5
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
      ((eventually_ge_atTop m).mono fun n hn => ?_) h5
    have h6 : (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
      exact_mod_cast Nat.choose_le_pow n m
    rw [pow_sub₀ c hc0.ne' hn]
    calc (n.choose m : ℝ) * 2 ^ m * (c ^ n * (c ^ m)⁻¹)
        ≤ (n : ℝ) ^ m * 2 ^ m * (c ^ n * (c ^ m)⁻¹) := by gcongr
      _ = 2 ^ m * (c ^ m)⁻¹ * ((n : ℝ) ^ m * c ^ n) := by ring

/-! ### The law -/

/-- The fraction `μ_n(σ)` of the graphs on `n` vertices in which the sentence `σ` is true. -/
noncomputable def fraiMu (σ : Language.graph.Sentence) (n : ℕ) : ℝ :=
  fraiFraction n fun G => letI := G.structure; Fin n ⊨ σ

/-- The fraction of the graphs that fail an axiom of the theory of the random graph tends to `0`. -/
theorem frai_axiom_fails {τ : Language.graph.Sentence} (hτ : τ ∈ fraiRandomTheory) :
    Tendsto (fun n => fraiFraction n fun G => ¬ (letI := G.structure; Fin n ⊨ τ)) atTop (𝓝 0) := by
  have h0 : ∀ {n : ℕ} {P : SimpleGraph (Fin n) → Prop}, (∀ G, ¬ P G) → fraiFraction n P = 0 := by
    intro n P h
    have : IsEmpty {G // P G} := ⟨fun G => h G.1 G.2⟩
    rw [fraiFraction, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
  rcases hτ with hτ | ⟨⟨k, l⟩, rfl⟩
  · refine tendsto_const_nhds.congr fun n => (h0 fun G h => h ?_).symm
    let := G.structure
    exact Theory.realize_sentence_of_mem Theory.simpleGraph hτ
  · rcases Nat.eq_zero_or_pos (k + l) with h | hm
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (h0 fun G h1 =>
        h1 ?_).symm)
      exact (frai_extensionAxiom_realize G 0 0).2 fun a _ => ⟨⟨0, hn⟩, fun i => i.elim0,
        fun j => j.elim0⟩
    · obtain ⟨h1, h2⟩ := frai_count hm
      refine squeeze_zero' (Eventually.of_forall fun n => frai_fraction_nonneg _)
        ((eventually_ge_atTop (k + l)).mono fun n hn => ?_) h2
      exact (frai_fraction_mono fun G hG => ⟨k, l, rfl, hG⟩).trans (h1 n hn)

/-- A sentence that follows from the theory of the random graph is true in almost all finite
graphs. -/
theorem frai_mu_one {σ : Language.graph.Sentence} (h : fraiRandomTheory ⊨ᵇ σ) :
    Tendsto (fraiMu σ) atTop (𝓝 1) := by
  obtain ⟨T, hT, hσ⟩ := Theory.models_iff_finset_models.1 h
  have h1 : Tendsto (fun n => ∑ τ ∈ T, fraiFraction n fun G =>
      ¬ (letI := G.structure; Fin n ⊨ τ)) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum T fun τ hτ => frai_axiom_fails (hT hτ)
    rwa [Finset.sum_const_zero] at h2
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun n hn => ?_) (Eventually.of_forall fun n => ?_)
  · have h3 := frai_fraction_not (n := n) fun G => letI := G.structure; Fin n ⊨ σ
    have h4 := frai_fraction_exists (n := n) T fun τ G => ¬ (letI := G.structure; Fin n ⊨ τ)
    have h5 : fraiFraction n (fun G => ¬ (letI := G.structure; Fin n ⊨ σ)) ≤
        fraiFraction n fun G => ∃ τ ∈ T, ¬ (letI := G.structure; Fin n ⊨ τ) := by
      refine frai_fraction_mono fun G hG => ?_
      by_contra h6
      push Not at h6
      let := G.structure
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have : Fin n ⊨ (T : Language.graph.Theory) := Theory.model_iff _ |>.2 h6
      exact hG (hσ.realize_sentence (Fin n))
    unfold fraiMu
    linarith
  · have h3 := frai_fraction_not (n := n) fun G => letI := G.structure; Fin n ⊨ σ
    have h4 := frai_fraction_nonneg (n := n) fun G => ¬ (letI := G.structure; Fin n ⊨ σ)
    unfold fraiMu
    linarith

/-- **Theorem (Zero-one law for graphs).** Let `σ` be a sentence in the language of graphs. Then
`μ_n(σ)` tends to `1` or to `0` as `n → ∞`. It tends to `1` if and only if `σ` is true in the random
graph `R`.

In Lean: `R` is any graph with the extension property. -/
@[book "thm:frai-zero-one"]
theorem frai_zero_one {V : Type w} (R : SimpleGraph V) (hR : FraiExtensionProperty R)
    (σ : Language.graph.Sentence) :
    (Tendsto (fraiMu σ) atTop (𝓝 1) ∨ Tendsto (fraiMu σ) atTop (𝓝 0)) ∧
      (Tendsto (fraiMu σ) atTop (𝓝 1) ↔ (letI := R.structure; V ⊨ σ)) := by
  have hc : fraiRandomTheory.IsComplete := frai_random_graph.{0, 0}.2.2.2.1
  let := R.structure
  have hT : V ⊨ fraiRandomTheory := (frai_randomTheory_graph R).2 hR
  have hV : Nonempty V := (frai_randomTheory_model.{0}.1 hT).1
  by_cases hσ : V ⊨ σ
  · have h1 := frai_mu_one ((hc.realize_sentence_iff σ V).1 hσ)
    exact ⟨Or.inl h1, iff_of_true h1 hσ⟩
  · have h1 := frai_mu_one ((hc.realize_sentence_iff σ.not V).1 (Formula.realize_not.2 hσ))
    have h2 : Tendsto (fraiMu σ) atTop (𝓝 0) := by
      have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      rw [sub_self] at h3
      refine h3.congr fun n => ?_
      have h4 := frai_fraction_not (n := n) fun G => letI := G.structure; Fin n ⊨ σ
      have h5 : fraiMu σ.not n = fraiFraction n fun G => ¬ (letI := G.structure; Fin n ⊨ σ) :=
        congrArg (fraiFraction n) (funext fun G => propext
          (letI := G.structure; Formula.realize_not))
      rw [h5]
      unfold fraiMu
      linarith
    exact ⟨Or.inr h2, iff_of_false (fun h3 => one_ne_zero (tendsto_nhds_unique h3 h2)) hσ⟩

/-- A graph with the extension property is infinite. -/
theorem frai_extensionProperty_infinite {V : Type w} {R : SimpleGraph V}
    (hR : FraiExtensionProperty R) : Infinite V := by
  classical
  by_contra h
  have := not_infinite_iff_finite.1 h
  have := Fintype.ofFinite V
  obtain ⟨z, h1, -⟩ := (frai_extensionProperty_iff R).1 hR Finset.univ ∅
    (Finset.disjoint_empty_right _)
  exact h1 (Finset.mem_univ z)

/-- **Corollary (The random graph is pseudofinite).** The random graph `R` is pseudofinite.

In Lean: `R` is any graph with the extension property. -/
@[book "cor:frai-pseudofinite"]
theorem frai_pseudofinite {V : Type w} (R : SimpleGraph V) (hR : FraiExtensionProperty R) :
    letI := R.structure
    UlprIsPseudofinite Language.graph V := by
  let := R.structure
  refine ⟨frai_extensionProperty_infinite hR, fun σ hσ => ?_⟩
  have h1 := (frai_zero_one R hR σ).2.2 hσ
  obtain ⟨n, h2, hn⟩ := ((h1.eventually (lt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  have h3 : ∃ G : SimpleGraph (Fin n), (letI := G.structure; Fin n ⊨ σ) := by
    by_contra h4
    push Not at h4
    have : IsEmpty {G : SimpleGraph (Fin n) // (letI := G.structure; Fin n ⊨ σ)} :=
      ⟨fun G => h4 G.1 G.2⟩
    rw [fraiMu, fraiFraction, Nat.card_of_isEmpty, Nat.cast_zero, zero_div] at h2
    exact lt_irrefl _ h2
  obtain ⟨G, hG⟩ := h3
  let := G.structure
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ulpr_finite_small (Fin n) hG

end Math3.F8
