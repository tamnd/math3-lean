namespace Math3.X1

/- def cycBook : Nat := 2 -/
private theorem helper : True := trivial

namespace Inner
def cycBook : Nat := 2
end Inner

theorem second : "def cycBook" = "def cycBook" := rfl

end Math3.X1
