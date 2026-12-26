/-- The kinds that do not fit: scripts/tiekinds.py finds 5 problems here. The file is not built. -/
@[book "def:a"]
theorem a (n : Nat) : n = n := rfl

@[book "prop:b"]
noncomputable abbrev b (n : Nat) (h : n = 0) : Nat :=
  n

@[book "thm:c"]
structure C where
  x : Nat

@[book "cor:d"]
def d : Nat → Nat
  | 0 => 1
  | n + 1 => n

@[book "ex:e"]
theorem e : True := trivial
