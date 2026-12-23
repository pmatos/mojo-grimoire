import MojoGrimoire.Check.MethodSignature

/-!
The in-place operators of the number types, `__iadd__` and the others,
as callees of their own (#1582). `p op= e` into a number's place is
`p = p op e`, but into the number that a subscript of a struct gives, which is
not one that `MojoGrimoire.Parse.lateElement` stores through its setter,
the operator takes the getter's call `mut`: a getter that returns a
mutable reference gives the element, which the operator changes, with no
setter called, and one that returns a value a temporary that the setter
stores back. The operator's other operand has the number's type, but the
exponent of `**=`, which has an integer type of its own (#1331).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The in-place method that `p op= e` calls. -/
def inPlaceMethod : BinOp → Name
  | .sub => "__isub__"
  | .mul => "__imul__"
  | .matMul => "__imatmul__"
  | .floorDiv => "__ifloordiv__"
  | .mod => "__imod__"
  | .div => "__itruediv__"
  | .pow => "__ipow__"
  | .bitAnd => "__iand__"
  | .bitOr => "__ior__"
  | .bitXor => "__ixor__"
  | .shiftLeft => "__ilshift__"
  | .shiftRight => "__irshift__"
  | _ => "__iadd__"

/-- The operators that have an in-place form. -/
def inPlaceOps : List BinOp :=
  [.add, .sub, .mul, .floorDiv, .mod, .div, .pow, .bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight]

/-- The callee of the in-place operator of the number type `t` for `op`,
whose other operand has the type `u`. No name of a program has a `$`. -/
def numInPlace (t : NumTy) (op : BinOp) (u : NumTy) : Name :=
  "$".intercalate ["", t.key, inPlaceMethod op, u.key]

/-- The type, the operator and the type of the other operand of the
in-place callee `f` of a number type (`numInPlace`). -/
def numInPlaceOp (f : Name) : Option (NumTy × BinOp × NumTy) :=
  match f.splitOn "$" with
  | ["", t, m, u] => do pure (← NumTy.ofKey? t, ← inPlaceOps.find? (inPlaceMethod · == m), ← NumTy.ofKey? u)
  | _ => none

/-- The signature of the callee `f` when it is an in-place operator of a
number type: it takes the number it changes `mut` and the other operand,
and gives nothing. -/
def numInPlaceSig (f : Name) : Option Signature :=
  (numInPlaceOp f).map fun (t, _, u) =>
    ⟨none, [⟨.mutable, "self", .num t⟩, ⟨.read, "rhs", .num u⟩], .noneType, none, false⟩

end MojoGrimoire.Check
