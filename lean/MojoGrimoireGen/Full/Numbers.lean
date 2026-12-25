import MojoGrimoireGen.Full.State
import MojoGrimoireGen.Scalar

/-!
The number types of the generator over the whole subset (#1793): which of
them a program draws, their literals, and the operands that keep an
operation on them defined.

A program draws up to three types besides `Int`: the integers of every
width and the four floating-point types of 16 bits and more. The 8-bit
floats are left out, since builds of the compiler disagree on how they
compare and overflow (#1028). An expression of a number type `T` has that
type before anything is expected of it: a place, a conversion `T(e)`, or an
operation with such an operand. A bare literal stands only beside one,
whose type it then takes, or where a declaration writes the type.

The operands that builds disagree on, or on which the program stops, are
avoided by construction, beside those of `MojoGrimoireGen.Scalar`:

- `/`, `//` and `%` on integers take a literal divisor that is never `0`
  or `-1`; on floating-point types any divisor, `0.0` included;
- `/` divides a number that is no variable's by a positive literal: on
  constants the compiler gives the smallest number of a type over a
  negative one the wrong sign;
- a shift is by a literal count below the width of the type;
- the exponent of `**` is a literal from 0 to 5;
- a floating-point value is never converted to an integer type, which may
  not hold it.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The number types that a program may draw besides `Int`. -/
def numberPool : List NumTy :=
  (IntKind.all.filter (· != .int)).map .int ++
    [.float .float64, .float .float32, .float .float16, .float .bfloat16]

/-- From one to three number types besides `Int`, a floating-point one
half of the time among them. -/
def genNumbers : G (List NumTy) := do
  let n ← between 1 3
  let drawn ← (List.range n).mapM fun _ => pick numberPool (.int .int8)
  let float ← pick [.float .float64, .float .float32] (.float .float64)
  let drawn := if ← chance 1 2 then drawn.take 2 ++ [float] else drawn
  pure drawn.eraseDups

/-- A bare literal for a place where the integer type `k` is expected of
it: mostly small, sometimes at a bound of the type or one past it, which
wraps. -/
def integerLit (k : IntKind) : G Expr := do
  let half : Int := 2 ^ (k.width - 1)
  let n ← weighted [
    (6, do pure (((← below 21) : Int) - 5)),
    (2, do pure ((← below 1000) : Int)),
    (2, pick [half - 1, half, -half, 2 * half - 1, 2 * half] 0)] (pure 0)
  pure (.int n)

/-- A bare literal for a place where a floating-point type is expected: an
integer, or a decimal of up to four digits scaled by a power of ten. -/
def floatLit : G Expr := do
  if ← chance 1 5 then return .int (((← below 21) : Int) - 5)
  let digits : Int := (← weighted [(3, below 100), (1, below 10000)] (pure 0) : Nat)
  let places ← weighted [(6, between 1 3), (1, between 4 12)] (pure 1)
  let q : Rat := if ← chance 1 10 then digits * 10 ^ places else mkRat digits (10 ^ places)
  let e : Expr := .num (.literal (.finite q))
  pure (if ← chance 1 4 then .unary .neg e else e)

/-- A bare literal for a place where the number type `t` is expected. -/
def numberLit : NumTy → G Expr
  | .int k => integerLit k
  | _ => floatLit

/-- The conversion `T(e)` to the number type `t`. -/
def convert (t : NumTy) (e : Expr) : Expr := .call t.name [e]

/-- The operators that take two operands of the number type `t` and give a
`t`, whatever their values. -/
def closedOps : NumTy → List BinOp
  | .int _ => [.add, .sub, .mul, .add, .sub, .mul, .bitAnd, .bitOr, .bitXor]
  | _ => [.add, .sub, .mul, .div, .add, .sub, .mul, .div, .floorDiv, .mod]

/-- The unary operators of the number type `t`. -/
def unaryOps : NumTy → List UnOp
  | .int _ => [.neg, .invert, .pos]
  | _ => [.neg, .pos]

/-- An operator with a right operand that keeps it defined on every value
of the integer type `k` on its left: a division by a literal, a shift by a
count below the width, or a power with a small exponent. The left operand
is a place when `place` holds, and may be a constant otherwise. -/
def guardedOp (k : IntKind) (place : Bool) : G (BinOp × Expr) := weighted [
  (3, do
    let op ← pick [.floorDiv, .mod, .div] .mod
    let d ← if k.signed then Scalar.divisor else do pure (((← between 2 9) : Nat) : Int)
    pure (op, .int (if op == .div && !place then d.natAbs else d))),
  (2, do pure (← pick [.shiftLeft, .shiftRight] .shiftLeft, .int (← below k.width))),
  (1, do pure (.pow, .int (← below 6)))] (pure (.mod, .int 3))

end MojoGrimoireGen.Full
