namespace Math3.X1

/-- The definition `cycBook`. In a comment, `theorem second : True` is not a declaration. -/
def cycBook : Nat := 1

private theorem helper : True := trivial

section Part
theorem Part.first' : cycBook = 1 := rfl
end Part

end Math3.X1
