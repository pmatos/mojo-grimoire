import MojoGrimoire.Check.MethodSignature

/-!
The in-place operators of `Int`, `__iadd__`, `__isub__` and `__imul__`,
as callees of their own (#1582). `p op= e` into an `Int` place is
`p = p op e`, but into the `Int` element of a subscript of a struct that is
not one that `MojoGrimoire.Parse.lateElement` stores through its setter,
the operator takes the getter's call `mut`: a getter that returns a
mutable reference gives the element, which the operator changes, with no
setter called, and one that returns a value a temporary that the setter
stores back. The operator's other operand converts to `Int`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee of the in-place operator of `Int` for `op`: `+=`, `-=` or
`*=`. -/
def intInPlace (op : BinOp) : Name :=
  "$Int$" ++ match op with
    | .sub => "__isub__"
    | .mul => "__imul__"
    | _ => "__iadd__"

/-- The operator of the in-place callee `f` of `Int` (`intInPlace`). -/
def intInPlaceOp (f : Name) : Option BinOp :=
  [BinOp.add, .sub, .mul].find? (intInPlace · == f)

/-- The signature of an in-place operator of `Int`: it takes the `Int` it
changes `mut` and the other operand, an `Int`, and gives nothing. -/
def intInPlaceSig : Signature :=
  ⟨none, [⟨.mutable, "self", .int⟩, ⟨.read, "rhs", .int⟩], .noneType, none, false⟩

end MojoGrimoire.Check
