import MojoGrimoire.Core.FloatSpecial
import MojoGrimoire.Core.IntegerOps

/-!
Operand types for floating-point arithmetic and comparisons (#1028).
Keep a computed literal exact until the operation itself selects a
scalar type. The type expected of the result plays no part here.

The choice supplies targets for the existing literal conversions. A
target does not settle whether a particular operation is available in
a given context, or which intermediate rounding rules apply there.
-/

namespace MojoGrimoire.Core

/-- Floating and integer operands before conversion. A floating
literal includes the exact result of an earlier literal operation. -/
inductive FloatOperand where
  | literal
  | scalar (format : FloatFormat)
  | special (format : SpecialFloatFormat)
  | integer (input : IntOperand)
  deriving DecidableEq, Repr

/-- A floating literal pair, a common scalar format, or the two
types of a power with an integer exponent. Integer-only operations
keep their own assignments. Incompatible operands retain their
original types in source order. -/
inductive FloatOperands where
  | literals
  | scalars (format : FloatFormat)
  | specials (format : SpecialFloatFormat)
  | integerPower (base : FloatFormat) (exponent : IntKind)
  | integers (types : IntOperands)
  | incompatible (left right : FloatOperand)
  deriving DecidableEq, Repr

/-- An operand fits a floating scalar target if it is a literal
or already has the target format. -/
def FloatOperand.fitsFloat (x target : FloatOperand) : Bool :=
  match target with
  | .scalar _ | .special _ => x == target || x == .literal || x == .integer .literal
  | _ => false

/-- All six comparisons use the same conversions. A floating literal
on the left admits an integer literal on the right. The reverse order
requires a floating scalar in place of the floating literal. -/
def FloatOperand.comparison (left right : FloatOperand) : FloatOperands :=
  match left, right with
  | .integer l, .integer r => .integers (l.common r)
  | .literal, .literal | .literal, .integer .literal => .literals
  | .scalar f, x | x, .scalar f =>
    if x.fitsFloat (.scalar f) then .scalars f else .incompatible left right
  | .special f, x | x, .special f =>
    if x.fitsFloat (.special f) then .specials f else .incompatible left right
  | _, _ => .incompatible left right

/-- Addition, subtraction, multiplication and true division also
admit the integer literal first. True division of two integer
literals is a floating literal operation. Of these six arithmetic
operations only multiplication has special-format products. -/
def FloatOp.operands (op : FloatOp) (left right : FloatOperand) : FloatOperands :=
  match op, left, right with
  | .div, .integer .literal, .integer .literal
  | .add, .integer .literal, .literal | .sub, .integer .literal, .literal
  | .mul, .integer .literal, .literal | .div, .integer .literal, .literal => .literals
  | _, _, _ =>
    match left.comparison right with
    | .specials f => if op == .mul then .specials f else .incompatible left right
    | types => types

/-- A floating literal base becomes Float64 before exponent selection.
An integer exponent keeps its kind or becomes Int. A floating exponent
requires the base format and at least 16 bits. -/
def FloatOperand.power (left right : FloatOperand) : FloatOperands :=
  match left, right with
  | .integer l, .integer r => .integers (IntOp.pow.operands l r)
  | .literal, _ => floating .float64
  | .scalar f, _ => floating f
  | _, _ => .incompatible left right
where
  floating (f : FloatFormat) : FloatOperands :=
    match right with
    | .integer .literal => .integerPower f .int
    | .integer (.scalar k) => .integerPower f k
    | _ =>
      if f.width >= 16 && right.fitsFloat (.scalar f) then .scalars f
      else .incompatible left right

end MojoGrimoire.Core
