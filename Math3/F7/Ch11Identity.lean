/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Logic.Equiv.Defs
import Math3.Core

/-!
# F7 Chapter 11: Identity Types

The statements of Chapter 11 of F7 Type Theory.

The identity type `Id_A(a, b)` of the book is the type `a = b` of Lean, for `a b : α` with
`α : Sort u`, and `refl_a` is `rfl`. The eliminator J is `Eq.rec`, and transport is `cast`,
`Eq.mpr` and `▸`. Since `a = b` is a proposition of Lean, any two of its proofs are equal by
definition. So each law between paths in this chapter holds by `rfl` in Lean, and the
statements that ask for a path between paths, such as `thm:idty-groupoid`, are much weaker here
than in Martin-Löf type theory. The families of `def:idty-j` and `def:idty-transport` take
values in `Sort v` rather than in `Type`. The equivalences of Lean are the structure `Equiv` of
Mathlib, `α ≃ β`, with one inverse and two equations; the bi-invertible maps of the book are
`BiinvIdty`, and the univalence axiom is `UnivalenceIdty`, with `Equiv.cast` as `idtoeqv`.

The identity type `def:idty-identity` lives in `Prop`, not in a universe `Type`. Univalence
contradicts proof irrelevance (`thm:idty-not-lean`), so `UnivalenceIdty` is only a definition
and is refuted, for the universe `Type`, by `notUnivalenceIdty`.

The search `equivsIdty` of `alg:idty-equivs` is run on the maps
`Fin n → Fin m`, with a left and a right inverse looked for in the same list of maps.

These statements are not stated here: `thm:idty-hofmann-streicher` and `thm:idty-ua-funext`.
-/

namespace Math3.F7

universe u v

/-! ### The identity type and path induction -/

/-- **Definition (Identity type).** For a type `A` and `a b : A` there is a type `Id_A(a, b)`,
the identity type, with one constructor `refl_a : Id_A(a, a)`.

In Lean: the identity type is `Eq`, and `IdIdty a b` is `a = b`, for `α : Sort u`. It is a
proposition of Lean, not a type of a universe `Type`. -/
@[book "def:idty-identity"]
abbrev IdIdty {α : Sort u} (a b : α) : Prop := a = b

/-- **Definition (Path induction, J).** For a type `A` and a family
`C : Π x y : A, Id_A(x, y) → Type`, the eliminator
`J_C : (Π x, C x x refl_x) → Π x y p, C x y p` has the computation rule
`J_C(c, a, a, refl_a) ≡ c a`.

In Lean: `jIdty` is `Eq.rec`, the based eliminator of `Eq`, with the motive `C x` at the fixed
base point `x`. The family takes values in `Sort v`. The computation rule is `jIdty_refl`. -/
@[book "def:idty-j"]
def jIdty {α : Sort u} (C : ∀ x y : α, x = y → Sort v) (c : ∀ x, C x x rfl) (x y : α)
    (p : x = y) : C x y p :=
  Eq.rec (motive := fun y p => C x y p) (c x) p

/-- The computation rule of `jIdty` holds by definition. -/
theorem jIdty_refl {α : Sort u} (C : ∀ x y : α, x = y → Sort v) (c : ∀ x, C x x rfl) (a : α) :
    jIdty C c a a rfl = c a :=
  rfl

/-! ### The groupoid structure -/

/-- **Proposition (Symmetry).** There is a term `sym : Π x y : A, Id_A(x, y) → Id_A(y, x)` with
`sym(refl_x) ≡ refl_x`.

In Lean: the term is built by `jIdty`, as in the book. Its value is a proof, so the
computation rule `sym(refl_x) ≡ refl_x` holds by proof irrelevance and is not stated. -/
@[book "prop:idty-symm"]
theorem symIdty {α : Sort u} : ∀ x y : α, x = y → y = x :=
  jIdty (fun x y _ => y = x) (fun _ => rfl)

/-- **Proposition (Transitivity).** There is a term
`trans : Π x y z : A, Id_A(x, y) → Id_A(y, z) → Id_A(x, z)` with `trans(p, refl_y) ≡ p`.

In Lean: the term is built by based induction on the second path, as in the book. The
computation rule holds by proof irrelevance and is not stated. -/
@[book "prop:idty-trans"]
theorem transIdty {α : Sort u} : ∀ x y z : α, x = y → y = z → x = z :=
  fun _ _ _ p q => Eq.rec (motive := fun w _ => _ = w) p q

/-- **Proposition (Functions act on paths).** For `f : A → B` there is a term
`ap_f : Π x y : A, Id_A(x, y) → Id_B(f x, f y)` with `ap_f(refl_x) ≡ refl_{f x}`, and there are
paths `ap_f(trans(p, q)) = trans(ap_f(p), ap_f(q))` and `ap_f(sym(p)) = sym(ap_f(p))`.

In Lean: `ap_f` is `congrArg f`, `trans` is `Eq.trans` and `sym` is `Eq.symm`. The two paths hold
by `rfl`, since they are equations between proofs. -/
@[book "prop:idty-ap"]
theorem apIdty {α : Sort u} {β : Sort v} (f : α → β) :
    (∀ x y : α, x = y → f x = f y) ∧
      ∀ {x y z : α} (p : x = y) (q : y = z),
        congrArg f (p.trans q) = (congrArg f p).trans (congrArg f q) ∧
          congrArg f p.symm = (congrArg f p).symm :=
  ⟨jIdty (fun x y _ => f x = f y) (fun _ => rfl), fun _ _ => ⟨rfl, rfl⟩⟩

/-- **Theorem (The groupoid laws).** For all `p : Id_A(w, x)`, `q : Id_A(x, y)` and
`r : Id_A(y, z)` there are paths
1. `trans(p, refl_x) = p` and `trans(refl_w, p) = p`;
2. `trans(p, sym(p)) = refl_w` and `trans(sym(p), p) = refl_x`;
3. `sym(sym(p)) = p`;
4. `trans(p, trans(q, r)) = trans(trans(p, q), r)`.

In Lean: `trans` is `Eq.trans` and `sym` is `Eq.symm`. Each law is an equation between two
proofs of one proposition, so it holds by `rfl`. -/
@[book "thm:idty-groupoid"]
theorem groupoidIdty {α : Sort u} {w x y z : α} (p : w = x) (q : x = y) (r : y = z) :
    (p.trans rfl = p ∧ (rfl : w = w).trans p = p) ∧
      (p.trans p.symm = rfl ∧ p.symm.trans p = rfl) ∧ p.symm.symm = p ∧
        p.trans (q.trans r) = (p.trans q).trans r :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- **Definition (Transport).** For a family `P : A → Type`, transport along a path is the term
`transport^P : Π x y : A, Id_A(x, y) → P x → P y`, defined for a fixed `u : P x` by based path
induction with the motive `λ y p. P y` and the base case `u`.

In Lean: the family takes values in `Sort v`. The term is `Eq.rec`, and `h ▸ u` is the same
term; for the family `id` it is `cast` (`cast_eq_transportIdty`), and `Eq.mpr h` is transport
along `h.symm` (`mpr_eq_transportIdty`). -/
@[book "def:idty-transport"]
def transportIdty {α : Sort u} (P : α → Sort v) {x y : α} (p : x = y) (u : P x) : P y :=
  Eq.rec (motive := fun y _ => P y) u p

/-- `cast` is transport in the family `id`. -/
theorem cast_eq_transportIdty {β γ : Sort v} (h : β = γ) (b : β) :
    cast h b = transportIdty id h b := by
  cases h
  rfl

/-- `Eq.mpr h` is transport in the family `id` along `h.symm`. -/
theorem mpr_eq_transportIdty {β γ : Sort v} (h : β = γ) (c : γ) :
    Eq.mpr h c = transportIdty id h.symm c := by
  cases h
  rfl

/-- `h ▸ u` is transport. -/
theorem subst_eq_transportIdty {α : Sort u} (P : α → Sort v) {x y : α} (h : x = y) (u : P x) :
    h ▸ u = transportIdty P h u :=
  rfl

/-- **Proposition (Laws of transport).** For `u : P x`, `p : Id_A(x, y)` and `q : Id_A(y, z)`:
1. `transport^P(refl_x, u) ≡ u`;
2. there is a path `transport^P(trans(p, q), u) = transport^P(q, transport^P(p, u))`;
3. there are paths `transport^P(sym(p), transport^P(p, u)) = u` and
   `transport^P(p, transport^P(sym(p), v)) = v` for `v : P y`.

In Lean: part 1 holds by `rfl`. The paths of parts 2 and 3 are equations in `P z`, `P x` and
`P y`, proved by induction on the paths. -/
@[book "prop:idty-transport"]
theorem transportIdty_laws {α : Sort u} (P : α → Sort v) {x y z : α} (u : P x) (v : P y)
    (p : x = y) (q : y = z) :
    transportIdty P rfl u = u ∧
      transportIdty P (p.trans q) u = transportIdty P q (transportIdty P p u) ∧
        transportIdty P p.symm (transportIdty P p u) = u ∧
          transportIdty P p (transportIdty P p.symm v) = v := by
  cases p
  cases q
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### UIP and axiom K -/

/-- **Definition (UIP and axiom K).** Uniqueness of identity proofs for a type `A` is the
statement `Π x y : A, Π p q : Id_A(x, y), Id_{Id_A(x, y)}(p, q)`.

In Lean: the statement is a proposition. -/
@[book "def:idty-uip"]
def UipIdty (α : Sort u) : Prop :=
  ∀ (x y : α) (p q : x = y), p = q

/-- **Definition (UIP and axiom K).** Axiom K for a type `A` is the statement that for each
`x : A` and each family `C : Id_A(x, x) → Type`, `C refl_x → Π p : Id_A(x, x), C p`.

In Lean: the family takes values in `Type v`, so `AxiomKIdty α` is a type, and K holds when it
has a term. -/
@[book "def:idty-uip"]
def AxiomKIdty (α : Sort u) :=
  ∀ (x : α) (C : x = x → Type v), C rfl → ∀ p : x = x, C p

/-- **Theorem (K and UIP are equivalent).** For each type `A`, axiom K for `A` holds if and only
if UIP for `A` holds.

In Lean: K holds when the type `AxiomKIdty α` is nonempty. The proof follows the book; both sides
also hold outright (`leanUipIdty`). -/
@[book "thm:idty-k-uip"]
theorem axiomK_iff_uipIdty (α : Sort u) : Nonempty (AxiomKIdty.{u, v} α) ↔ UipIdty α := by
  constructor
  · rintro ⟨k⟩ x y p q
    cases q
    exact (k x (fun p => ULift (PLift (p = rfl))) ⟨⟨rfl⟩⟩ p).down.down
  · intro uip
    exact ⟨fun x C c p => transportIdty C (uip x x rfl p) c⟩

/-- **Proposition (UIP in Lean).** In Lean, any two proofs `p q : a = b` are equal, by
`proof_irrel p q` and even by `rfl`. Axiom K holds by definition: for `C : a = a → Sort v`,
`c : C rfl` and `p : a = a`, the term `c` itself has the type `C p`.

In Lean: stated with `UipIdty` and `AxiomKIdty`, whose families take values in `Type v`. -/
@[book "prop:idty-lean-uip"]
theorem leanUipIdty (α : Sort u) : UipIdty α ∧ Nonempty (AxiomKIdty.{u, v} α) :=
  ⟨fun _ _ p q => proof_irrel p q, ⟨fun _ _ c _ => c⟩⟩

/-! ### Types as spaces -/

/-- **Definition (Contractible types, propositions and sets).** A type `A` is contractible if it
has a term of `isContr(A) = Σ c : A, Π x : A, Id_A(c, x)`.

In Lean: the Σ-type is `PSigma`, since `α` may be a proposition. -/
@[book "def:idty-contractible"]
def IsContrIdty (α : Sort u) :=
  Σ' c : α, ∀ x : α, c = x

/-- **Definition (Contractible types, propositions and sets).** A type `A` is a proposition if it
has a term of `isProp(A) = Π x y : A, Id_A(x, y)`.

In Lean: the statement is a proposition of Lean. -/
@[book "def:idty-contractible"]
def IsPropIdty (α : Sort u) : Prop :=
  ∀ x y : α, x = y

/-- **Definition (Contractible types, propositions and sets).** A type `A` is a set if it has a
term of `isSet(A) = Π x y : A, isProp(Id_A(x, y))`.

In Lean: every type is a set (`leanUipIdty`), since `x = y` is a proposition of Lean. -/
@[book "def:idty-contractible"]
def IsSetIdty (α : Sort u) : Prop :=
  ∀ x y : α, IsPropIdty (x = y)

/-- **Definition (Bi-invertible maps and equivalences).** A function `f : A → B` is a
bi-invertible map if it has a term of
`biinv(f) = (Σ g : B → A, Π x, Id(g (f x), x)) × (Σ h : B → A, Π y, Id(f (h y), y))`.

In Lean: the Σ-types are `PSigma` and the product is `PProd`. -/
@[book "def:idty-equivalence"]
def BiinvIdty {α : Sort u} {β : Sort v} (f : α → β) :=
  (Σ' g : β → α, ∀ x, g (f x) = x) ×' (Σ' h : β → α, ∀ y, f (h y) = y)

/-- **Definition (Bi-invertible maps and equivalences).** The type of equivalences is
`A ≃ B = Σ f : A → B, biinv(f)`.

In Lean: the Σ-type is `PSigma`. Mathlib has the equivalences as the structure `Equiv`,
`α ≃ β`, with one inverse and two equations (`EquivIdty`). -/
@[book "def:idty-equivalence"]
def EquivBiinvIdty (α : Sort u) (β : Sort v) :=
  Σ' f : α → β, BiinvIdty f

/-- **Definition (Bi-invertible maps and equivalences).** The equivalences of Mathlib.

In Lean: `Equiv` has one two-sided inverse in place of a left and a right inverse; since the
equations are proofs, the two forms give the same equivalences. -/
@[book "def:idty-equivalence"]
abbrev EquivIdty (α : Sort u) (β : Sort v) :=
  α ≃ β

/-- An equivalence of Mathlib is bi-invertible. -/
def equivToBiinvIdty {α : Sort u} {β : Sort v} (e : α ≃ β) : EquivBiinvIdty α β :=
  ⟨e, ⟨e.symm, e.left_inv⟩, ⟨e.symm, e.right_inv⟩⟩

/-- **Definition (The univalence axiom).** The univalence axiom for a universe `Type` states
that `idtoeqv : Id_Type(A, B) → A ≃ B` is an equivalence for all `A B : Type`. Its inverse is
written `ua : A ≃ B → Id_Type(A, B)`.

In Lean: `idtoeqv` is `Equiv.cast`, and an equivalence is a bi-invertible map (`BiinvIdty`).
This is a definition, not an axiom: Lean refutes it (`notUnivalenceIdty`). -/
@[book "def:idty-univalence"]
def UnivalenceIdty :=
  ∀ A B : Type u, BiinvIdty (@Equiv.cast A B)

/-! ### Univalence and Lean -/

/-- The equivalence `not` of `Bool`. -/
def notEquivIdty : Bool ≃ Bool :=
  ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- **Proposition (Two equivalences of Bool).** The type `Bool ≃ Bool` has exactly two elements,
`Equiv.refl Bool` and `notEquiv`, and they are different.

In Lean: `notEquiv` is `notEquivIdty`. -/
@[book "prop:idty-bool-equivs"]
theorem boolEquivsIdty :
    (∀ e : Bool ≃ Bool, e = Equiv.refl Bool ∨ e = notEquivIdty) ∧
      Equiv.refl Bool ≠ notEquivIdty := by
  refine ⟨fun e => ?_, fun h =>
    Bool.noConfusion (congrArg (fun e : Bool ≃ Bool => e true) h : true = false)⟩
  cases ht : e true <;> cases hf : e false
  · exact Bool.noConfusion (e.injective (ht.trans hf.symm))
  · exact Or.inr (Equiv.ext fun b => by
      cases b
      · exact hf.trans rfl
      · exact ht.trans rfl)
  · exact Or.inl (Equiv.ext fun b => by
      cases b
      · exact hf.trans rfl
      · exact ht.trans rfl)
  · exact Bool.noConfusion (e.injective (ht.trans hf.symm))

/-- **Theorem (Univalence is false in Lean).** Let `ua : (Bool ≃ Bool) → Bool = Bool` satisfy
`Equiv.cast (ua e) = e` for every `e`. Then `False`.

In Lean: the map `ua` is a hypothesis, and no axiom is added. -/
@[book "thm:idty-not-lean"]
theorem notUnivalenceBoolIdty (ua : (Bool ≃ Bool) → Bool = Bool)
    (h : ∀ e, Equiv.cast (ua e) = e) : False := by
  refine boolEquivsIdty.2 ?_
  calc Equiv.refl Bool = Equiv.cast (ua notEquivIdty) :=
        Equiv.ext fun b => (cast_eq (ua notEquivIdty) b).symm
    _ = notEquivIdty := h notEquivIdty

/-- The univalence axiom for the universe `Type` is false in Lean. -/
theorem notUnivalenceIdty : UnivalenceIdty.{0} → False :=
  fun hu => notUnivalenceBoolIdty (hu Bool Bool).2.1 (hu Bool Bool).2.2


/-! ### The equivalences of small finite types -/

/-- The map `Fin (n + 1) → Fin m` with the value `a` at `0` and `f i` at `i + 1`. -/
def consIdty {n m : Nat} (a : Fin m) (f : Fin n → Fin m) : Fin (n + 1) → Fin m :=
  fun i => if h : (i : Nat) = 0 then a else f ⟨i - 1, by have := i.isLt; omega⟩

/-- The `m ^ n` maps `Fin n → Fin m`. -/
def allMapsIdty (m : Nat) : (n : Nat) → List (Fin n → Fin m)
  | 0 => [Fin.elim0]
  | n + 1 => (allMapsIdty m n).flatMap fun f => (List.finRange m).map fun a => consIdty a f

/-- Whether `f` has a left inverse `g`, with `g (f i) = i` for each `i`, among the `n ^ m` maps
`Fin m → Fin n`. -/
def hasLeftIdty {n m : Nat} (f : Fin n → Fin m) : Bool :=
  (allMapsIdty n m).any fun g => (List.finRange n).all fun i => g (f i) == i

/-- Whether `f` has a right inverse `g`, with `f (g j) = j` for each `j`, among the `n ^ m` maps
`Fin m → Fin n`. -/
def hasRightIdty {n m : Nat} (f : Fin n → Fin m) : Bool :=
  (allMapsIdty n m).any fun g => (List.finRange m).all fun j => f (g j) == j

/-- Step 3 of `alg:idty-equivs`: keep `f` when it has a left and a right inverse. -/
def keepIdty {n m : Nat} (f : Fin n → Fin m) : Bool :=
  hasLeftIdty f && hasRightIdty f

/-- **Algorithm (The equivalences of small finite types).** Input: sizes `n` and `m`. Output:
the bi-invertible maps `Fin n → Fin m`, with their number and the number of all maps. 1. List the
`m ^ n` maps `Fin n → Fin m` as lists of values. 2. For each map `f`, search the `n ^ m` maps
`g : Fin m → Fin n` for a left inverse, with `g (f i) = i` for each `i`, and for a right inverse,
with `f (g j) = j` for each `j`. 3. Keep `f` when it has both.

In Lean: `equivsIdty n m` is the list of the kept maps as lists of values, their number and the
number of all maps; `equivsIdty_spec` states that the answer is right. -/
@[book "alg:idty-equivs"]
def equivsIdty (n m : Nat) : List (List (Fin m)) × Nat × Nat :=
  (((allMapsIdty m n).filter keepIdty).map List.ofFn,
    (((allMapsIdty m n).filter keepIdty).map List.ofFn).length, (allMapsIdty m n).length)

theorem consIdty_eta {n m : Nat} (g : Fin (n + 1) → Fin m) :
    consIdty (g 0) (fun i => g ⟨i + 1, by have := i.isLt; omega⟩) = g := by
  funext i
  unfold consIdty
  by_cases h : (i : Nat) = 0
  · rw [dite_eq_left h]
    exact congrArg g (Fin.ext (by simp [h]))
  · rw [dite_eq_right h]
    exact congrArg g (Fin.ext (by change (i : Nat) - 1 + 1 = i; omega))

theorem mem_allMapsIdty {m : Nat} : ∀ (n : Nat) (f : Fin n → Fin m), f ∈ allMapsIdty m n
  | 0, f => by
    have : f = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [this]
    exact List.mem_singleton.2 rfl
  | n + 1, f => by
    rw [← consIdty_eta f, allMapsIdty]
    exact List.mem_flatMap.2
      ⟨_, mem_allMapsIdty n _, List.mem_map.2 ⟨f 0, List.mem_finRange _, rfl⟩⟩

theorem length_flatMapIdty {α β : Type} (g : α → List β) (k : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (g a).length = k) → (l.flatMap g).length = l.length * k
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (List.mem_cons_self ..),
      length_flatMapIdty g k l fun b hb => h b (List.mem_cons_of_mem a hb), List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

theorem length_allMapsIdty (m : Nat) : ∀ n : Nat, (allMapsIdty m n).length = m ^ n
  | 0 => rfl
  | n + 1 => by
    rw [allMapsIdty, length_flatMapIdty (fun f => (List.finRange m).map fun a => consIdty a f) m
      (allMapsIdty m n) (fun f _ => by simp), length_allMapsIdty m n, Nat.pow_succ]

theorem hasLeftIdty_iff {n m : Nat} (f : Fin n → Fin m) :
    hasLeftIdty f = true ↔ ∃ g : Fin m → Fin n, ∀ i, g (f i) = i := by
  unfold hasLeftIdty
  constructor
  · intro h
    obtain ⟨g, -, hg⟩ := List.any_eq_true.1 h
    exact ⟨g, fun i => by simpa using List.all_eq_true.1 hg i (List.mem_finRange i)⟩
  · rintro ⟨g, hg⟩
    exact List.any_eq_true.2 ⟨g, mem_allMapsIdty m g, List.all_eq_true.2 fun i _ => by simp [hg]⟩

theorem hasRightIdty_iff {n m : Nat} (f : Fin n → Fin m) :
    hasRightIdty f = true ↔ ∃ g : Fin m → Fin n, ∀ j, f (g j) = j := by
  unfold hasRightIdty
  constructor
  · intro h
    obtain ⟨g, -, hg⟩ := List.any_eq_true.1 h
    exact ⟨g, fun j => by simpa using List.all_eq_true.1 hg j (List.mem_finRange j)⟩
  · rintro ⟨g, hg⟩
    exact List.any_eq_true.2 ⟨g, mem_allMapsIdty m g, List.all_eq_true.2 fun j _ => by simp [hg]⟩

/-- A map is kept exactly when it is bi-invertible. -/
theorem keepIdty_iff {n m : Nat} (f : Fin n → Fin m) :
    keepIdty f = true ↔ Nonempty (BiinvIdty f) := by
  unfold keepIdty
  rw [Bool.and_eq_true, hasLeftIdty_iff, hasRightIdty_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    exact ⟨by unfold BiinvIdty; exact ⟨⟨g, hg⟩, ⟨h, hh⟩⟩⟩
  · rintro ⟨⟨⟨g, hg⟩, ⟨h, hh⟩⟩⟩
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩⟩

/-- **Algorithm (The equivalences of small finite types), the answer.** The lists of the output
are the lists of values of the bi-invertible maps `Fin n → Fin m`, the first number is their
number, and the second number is `m ^ n`, the number of all maps.

In Lean: `BiinvIdty f` is a type, and `Nonempty (BiinvIdty f)` says that `f` is bi-invertible. -/
@[book "alg:idty-equivs"]
theorem equivsIdty_spec (n m : Nat) :
    (∀ l, l ∈ (equivsIdty n m).1 ↔
      ∃ f : Fin n → Fin m, Nonempty (BiinvIdty f) ∧ List.ofFn f = l) ∧
    (equivsIdty n m).2.1 = (equivsIdty n m).1.length ∧ (equivsIdty n m).2.2 = m ^ n := by
  refine ⟨fun l => ?_, rfl, length_allMapsIdty m n⟩
  simp only [equivsIdty, List.mem_map, List.mem_filter, keepIdty_iff]
  constructor
  · rintro ⟨f, ⟨-, hf⟩, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, ⟨mem_allMapsIdty n f, hf⟩, rfl⟩

end Math3.F7
