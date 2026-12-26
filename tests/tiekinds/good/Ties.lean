/-- The kinds that fit: scripts/tiekinds.py finds no problem here. The file is not built. -/
@[book "def:a"]
def IsA (n : Nat) : Prop := n = 0

@[simp, book "def:a"]
noncomputable abbrev a : Nat := 0

@[book "def:b"]
structure B where
  x : Nat

/-- A statement without a proof under a theorem is a `def` with the type `Prop`. -/
@[book "thm:c"]
def C : Prop := ∀ n : Nat, n = n

/-- A docstring with `@[book "thm:x"]` in it. -/
@[book "thm:d"] theorem d (n : Nat) (h : n = 0) : n = 0 := h

@[book "alg:e"]
def e : Nat → Nat
  | 0 => 1
  | n + 1 => n

/-- The text does not show if this is a proof or data. -/
@[book "prop:f"]
instance : Inhabited Nat := ⟨0⟩
