import MojoGrimoire.Check.Errors
import MojoGrimoire.Core.FloatOps

/-!
The methods that the operators call, by name, and which of them the number
types have.

Every number type has the method of every operator, and one that the type
does not support breaks a constraint, which is found at instantiation (#1331,
#1028).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The method that the binary operator `op` calls: on its left operand,
or `__bool__` on each operand of `and` and `or`. -/
def binaryMethod : BinOp → Name
  | .add => "__add__"
  | .sub => "__sub__"
  | .mul => "__mul__"
  | .matMul => "__matmul__"
  | .floorDiv => "__floordiv__"
  | .mod => "__mod__"
  | .div => "__truediv__"
  | .pow => "__pow__"
  | .bitAnd => "__and__"
  | .bitOr => "__or__"
  | .bitXor => "__xor__"
  | .shiftLeft => "__lshift__"
  | .shiftRight => "__rshift__"
  | .lt => "__lt__"
  | .le => "__le__"
  | .gt => "__gt__"
  | .ge => "__ge__"
  | .eq => "__eq__"
  | .ne => "__ne__"
  | .and | .or => "__bool__"

/-- The method that the reflected binary operator `op` calls on its right
operand. -/
def reflectedMethod : BinOp → Name
  | .add => "__radd__"
  | .sub => "__rsub__"
  | .mul => "__rmul__"
  | .matMul => "__rmatmul__"
  | .floorDiv => "__rfloordiv__"
  | .mod => "__rmod__"
  | .div => "__rtruediv__"
  | .pow => "__rpow__"
  | .bitAnd => "__rand__"
  | .bitOr => "__ror__"
  | .bitXor => "__rxor__"
  | .shiftLeft => "__rlshift__"
  | .shiftRight => "__rrshift__"
  | .lt => "__gt__"
  | .le => "__ge__"
  | .gt => "__lt__"
  | .ge => "__le__"
  | .eq => "__eq__"
  | .ne => "__ne__"
  | .and | .or => "__bool__"

/-- The method that the unary operator `op` calls on its operand. -/
def unaryMethod : UnOp → Name
  | .neg => "__neg__"
  | .pos => "__pos__"
  | .not | .truth => "__bool__"
  | .cast _ => "__init__"
  | .invert => "__invert__"

/-- Whether the operator `op` compares: `<`, `<=`, `>`, `>=`, `==` or
`!=`. -/
def compares (op : BinOp) : Bool :=
  op matches .lt | .le | .gt | .ge | .eq | .ne

/-- Whether `op` computes: any operator but a comparison, `and` and `or`. -/
def computes (op : BinOp) : Bool := !compares op && op != .and && op != .or

/-- Whether the number type `t` has the operator `op`, no comparison, with a
right operand of the number type `u`. A boolean scalar has only the
bitwise operators, and a floating-point type has none on bits. Only a
floating-point type of at least 16 bits has a power whose exponent is of
its own type. A special format has only `*`. -/
def hasOperator (op : BinOp) (t u : NumTy) : Bool :=
  match t with
  | .int _ => op != .pow || u.isInt
  | .bool => op.isBitwise
  | .float f => op.floatOp?.isSome || op == .pow && (u.isInt || u == t && f.width ≥ 16)
  | .special _ => op == .mul

/-- Whether the number type `t` has a conversion from a value of the type
`u`: a `Bool` converts to an integer type, to the boolean scalar and to
`Float64`, and an 8-bit floating-point value to no integer type, nor to
the boolean scalar or the four-bit format. -/
def hasConversion (t : NumTy) : Ty → Bool
  | .bool => !t.isFloat || t == .float .float64
  | .num (.float f) => f.width != 8 || t.isFloat && t != .special .e2m1fn
  | .num _ => true
  | _ => false

/-- The error of the operator `op` on the operand `a` of the type `ta`, a
number or what is converted to one, that the type lacks. The boolean
scalar and the special formats have no sign, a floating-point number has
no `~`, and a float literal converts to a floating-point type alone. -/
def unaryConstraint (op : UnOp) (a : Expr) (ta : Ty) : Option CheckError :=
  let lacking := some (.violatedConstraint ta (unaryMethod op))
  match op, ta with
  | .neg, .num .bool | .neg, .num (.special _) | .pos, .num .bool | .pos, .num (.special _) => lacking
  | .invert, .num (.float _) | .invert, .num (.special _) => lacking
  | .cast t, _ =>
    if hasConversion t ta && (t.isFloat || !(a matches .num (.literal _))) then none else lacking
  | _, _ => none

end MojoGrimoire.Check
