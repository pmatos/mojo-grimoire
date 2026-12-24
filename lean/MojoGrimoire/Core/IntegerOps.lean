import MojoGrimoire.Core.Quick.Integer

/-!
Integer operations before and after literal conversion (#1331).
Integer-valued literal expressions stay exact until conversion. For
scalar operands binary arithmetic keeps the left operand's type. Only
powers allow a second integer type. In a power with one scalar and
one literal, the literal becomes an `Int` on either side.

These are value operations. They distinguish invalid operand types, a
negative exponent and a shift outside the width. The last is reported
only on evaluation, never merely from the presence of a shift in the
source (the human's ruling on #1331). At the signed minimum divided by
minus one these definitions give the wrapped constant result. They do
not settle what happens to a dynamic division at that boundary.
-/

namespace MojoGrimoire.Core

/-- Arithmetic negation, wrapping at the operand's width even for an
unsigned type. -/
def ScalarInt.neg (x : ScalarInt) : ScalarInt := ⟨x.kind, -x.bits⟩

/-- Bitwise complement in the same type. -/
def ScalarInt.invert (x : ScalarInt) : ScalarInt := ⟨x.kind, ~~~x.bits⟩

/-- An integer expression before it takes its operand type. A literal
is a known exact integer, including the result of literal arithmetic. -/
inductive IntOperand where
  | literal
  | scalar (kind : IntKind)
  deriving DecidableEq, Repr

/-- Two exact literals, the scalar types to use for each operand, or
two incompatible types in operand order. -/
inductive IntOperands where
  | literals
  | scalars (left right : IntKind)
  | mismatch (left right : IntKind)
  deriving DecidableEq, Repr

/-- Comparisons and ordinary operations require a common type. A
literal takes the other operand's type on either side. -/
def IntOperand.common : IntOperand → IntOperand → IntOperands
  | .literal, .literal => .literals
  | .scalar k, .literal | .literal, .scalar k => .scalars k k
  | .scalar l, .scalar r => if l == r then .scalars l r else .mismatch l r

/-- The order used by all six comparisons, when the types match. -/
def ScalarInt.order? (x y : ScalarInt) : Option Ordering := do
  let .scalars .. := IntOperand.common (.scalar x.kind) (.scalar y.kind) | none
  return compare x.toInt y.toInt

/-- The binary arithmetic and bitwise operations on integers. -/
inductive IntOp where
  | add
  | sub
  | mul
  | floorDiv
  | mod
  | pow
  | bitAnd
  | bitOr
  | bitXor
  | shiftLeft
  | shiftRight
  deriving DecidableEq, Repr

/-- Only powers give the two operands independent types. With at
least one scalar, a literal base or exponent takes the type `Int`.
Two literals stay exact, as for every other operation. -/
def IntOp.operands : IntOp → IntOperand → IntOperand → IntOperands
  | .pow, .literal, .scalar r => .scalars .int r
  | .pow, .scalar l, .literal => .scalars l .int
  | .pow, .scalar l, .scalar r => .scalars l r
  | _, l, r => l.common r

/-- Whether two scalar types fit the operation. Counts for shifts have
the type of the shifted value. Exponents have their own integer type. -/
def IntOp.accepts (op : IntOp) (left right : IntKind) : Bool :=
  op.operands (.scalar left) (.scalar right) matches .scalars ..

/-- Type mismatch, failure on a negative power, or a shift outside
the subset. These have different consequences for a program. -/
inductive IntOpError where
  | mixedKinds
  | negativeExponent
  | shiftOutsideWidth
  deriving DecidableEq, Repr

/-- Remainder pairs with floor division. Each gives zero for a zero
divisor. `Int.fdiv` does so already, but `Int.fmod` gives the dividend. -/
def intRemainder (x y : Int) : Int :=
  if y == 0 then 0 else x.fmod y

/-- Arithmetic wraps modulo two to the width of the left operand.
Division rounds down and remainder has the divisor's sign. Both give
zero when the divisor is zero. `Nat.powMod` reduces after each product
so even a full-width unsigned exponent needs only bounded products.
Check the signed count before converting it to a shift distance. -/
def IntOp.eval (op : IntOp) (x y : ScalarInt) : Except IntOpError ScalarInt := do
  unless op.accepts x.kind y.kind do throw .mixedKinds
  let width := x.kind.width
  let result : Int ← match op with
    | .add => pure (x.toInt + y.toInt)
    | .sub => pure (x.toInt - y.toInt)
    | .mul => pure (x.toInt * y.toInt)
    | .floorDiv => pure (x.toInt.fdiv y.toInt)
    | .mod => pure (intRemainder x.toInt y.toInt)
    | .pow =>
      let exponent := y.toInt
      if exponent < 0 then throw .negativeExponent
      pure (Nat.powMod x.bits.toNat exponent.toNat (2 ^ width))
    | .bitAnd => pure (x.bits.toNat &&& y.bits.toNat)
    | .bitOr => pure (x.bits.toNat ||| y.bits.toNat)
    | .bitXor => pure (x.bits.toNat ^^^ y.bits.toNat)
    | .shiftLeft | .shiftRight =>
      let count := y.toInt
      if count < 0 || count >= width then throw .shiftOutsideWidth
      pure (if op == .shiftLeft then x.toInt <<< count.toNat else x.toInt >>> count.toNat)
  return ScalarInt.ofInt x.kind result

/-- A negative exponent requires floating-point arithmetic. A negative
shift count is outside the subset when evaluated. Exhausting the
caller's fuel is independent of either case. -/
inductive IntLiteralResult where
  | value (n : Int)
  | needsFloat
  | negativeShift
  | outOfFuel
  deriving DecidableEq, Repr

/-- The most bits of magnitude that the model gives the exact value of a
literal expression. -/
def literalBits : Nat := 2 ^ 16

/-- Evaluate two integer literals before any conversion. As for a
range's length, fuel bounds the size of the result, here in bits of
magnitude. No particular number of bits is part of the type.

Check expanding operations before allocating. For a base of magnitude
at least two and exponent `n`, let `k` be the floor of its binary
logarithm. The power needs at least `k*n + 1` bits and at most
`(k+1)*n` for positive `n`. Checking the lower bound first limits the
power to at most twice the bit budget. Its exact size then decides. -/
def IntOp.evalLiteral (op : IntOp) (x y : Int) (maxBits : Nat) : IntLiteralResult :=
  let finish (n : Int) : IntLiteralResult :=
    if n == 0 || n.natAbs.log2 < maxBits then .value n else .outOfFuel
  match op with
  | .add => finish (x + y)
  | .sub => finish (x - y)
  | .mul =>
    if x == 0 || y == 0 then .value 0
    else if x.natAbs.log2 + y.natAbs.log2 >= maxBits then .outOfFuel
    else finish (x * y)
  | .floorDiv => finish (x.fdiv y)
  | .mod => finish (intRemainder x y)
  | .pow =>
    if y < 0 then .needsFloat
    else if y == 0 || x == 1 then finish 1
    else if x == 0 then .value 0
    else if x == -1 then finish (if y % 2 == 0 then 1 else -1)
    else if y >= maxBits || x.natAbs.log2 * y.toNat >= maxBits then .outOfFuel
    else finish (x ^ y.toNat)
  | .bitAnd | .bitOr | .bitXor =>
    -- One sign bit above both magnitudes suffices. All higher bits
    -- repeat it in each operand and hence in the result.
    let width := max x.natAbs.log2 y.natAbs.log2 + 2
    let a := BitVec.ofInt width x
    let b := BitVec.ofInt width y
    let bits := if op == .bitAnd then a &&& b else if op == .bitOr then a ||| b else a ^^^ b
    finish bits.toInt
  | .shiftLeft =>
    if y < 0 then .negativeShift
    else if x == 0 then .value 0
    else if y >= maxBits || x.natAbs.log2 + y.toNat >= maxBits then .outOfFuel
    else .value (x <<< y.toNat)
  | .shiftRight =>
    if y < 0 then .negativeShift
    -- Once only copies of the sign bit remain, any further shift is idle.
    else finish (x >>> min y.toNat (x.natAbs.log2 + 1))

end MojoGrimoire.Core
