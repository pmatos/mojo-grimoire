import MojoGrimoire.Core.FloatPower
import MojoGrimoire.Core.Number
import MojoGrimoire.Interp.Machine

/-!
The operators on floating-point values (#1028), whose arithmetic is
`MojoGrimoire.Core.FloatOp`'s in the format of the operands. An 8-bit
format has arithmetic of its own in constant expressions, and in the
running program an arithmetic whose overflow depends on how the program is
built, as do its comparisons, `//` and `%`. A result that is not the same
in every build is outside the subset where it is evaluated.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core

/-- The construct outside the subset that an operation on two 8-bit floats
of the running program is. -/
def outsideByteFloat : Signal :=
  .outside "an operation on 8-bit floats whose result depends on how the program is built"

/-- The result of the arithmetic operator `op` on two values of one
floating-point type. `constant` tells whether both are constant
expressions. An 8-bit result must be the same in the arithmetic of the
running program (`FloatOp.evalRuntimeByte?`) unless they are. -/
def floatArithmetic (op : FloatOp) (x y : ScalarFloat) (constant : Unit → Bool) :
    EvalM ScalarFloat := do
  let some r := op.evalStored? x y | stuck "operands of two floating-point types"
  if x.format.width == 8 && !constant () then
    unless (op.evalRuntimeByte? x y).any (·.value == r.value) do throw outsideByteFloat
  pure r

/-- The result of the operator `op`, no comparison, on the numbers `x` and
`y`, when `x` is a floating-point one: a power with an exponent of an
integer type or of its own type, arithmetic in its format, or the product
of two values of a special format. -/
def floatBinary (op : BinOp) (x y : Number) (constant : Unit → Bool) : EvalM Number := do
  match op, x, y with
  | .pow, .float x, .int y => do
    let r := x.powInt y
    if x.format.width == 8 && !constant () && (x.powInt y .widened).value != r.value then
      throw outsideByteFloat
    pure (.float r)
  | .pow, .float x, .float y =>
    let some r := x.powFloat? y | stuck "a power of these floating-point types"
    pure (.float r)
  | _, .float x, .float y =>
    let some o := op.floatOp? | stuck "an operator that floating-point values lack"
    .float <$> floatArithmetic o x y constant
  | .mul, .special x, .special y =>
    let some r := x.mul? y | stuck "operands of two special formats"
    pure (.special r)
  | _, _, _ => stuck "operands of the wrong type"

/-- The truth of the comparison `op` of two numbers of one type, one of
which is a floating-point value. Nothing but `!=` holds of a NaN. -/
def floatCompare (op : BinOp) (x y : Number) (constant : Unit → Bool) : EvalM Bool := do
  let some c := op.floatCmp? | stuck "an operator that does not compare"
  if let .float f := x.ty then
    if f.width == 8 && !constant () then throw outsideByteFloat
  pure (c.eval x.value y.value)

/-- The result of the unary operator `op`, a sign, on a floating-point
number. -/
def floatSign (x : Number) (minus : Bool) : EvalM Number :=
  match x with
  | .float x => pure (.float (x.unary minus))
  | _ => stuck "operand of the wrong type"

/-- The conversion of the number `x` to the type `t`. A floating-point value
that the integer type `t` does not hold, once truncated, has no result that
is the same in every build. -/
def castNumber (x : Number) (t : NumTy) : EvalM Number :=
  match x.cast? t with
  | some y => pure y
  | none => throw (.outside "a float converted to an integer type that does not hold it")

end MojoGrimoire.Interp
