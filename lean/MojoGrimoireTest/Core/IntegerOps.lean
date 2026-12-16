import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.Types

/-!
Direct arithmetic checks against the pinned Mojo (#1331). The same
operations apply to exact literals and to converted scalars.
-/

namespace MojoGrimoireTest.Core.IntegerOps

open MojoGrimoire.Core

private def scalar := ScalarInt.ofInt

private def gives (op : IntOp) (k : IntKind) (x y expected : Int) : Bool :=
  match op.eval (scalar k x) (scalar k y) with
  | .ok r => r.kind == k && r.toInt == expected
  | .error _ => false

private def fails (op : IntOp) (x y : ScalarInt) (expected : IntOpError) : Bool :=
  match op.eval x y with
  | .error e => e == expected
  | .ok _ => false

-- Comparisons convert either literal to the other operand's type.
-- At each width the low bits of the large literal give 5. The sign
-- bit orders below 5 only for signed types.
private def convertedOrder (left : IntOperand) (x : Int) (right : IntOperand) (y : Int) :
    Option Ordering := do
  let .scalars l r := left.common right | none
  (scalar l x).order? (scalar r y)

#guard IntOperand.common .literal .literal == .literals
#guard IntKind.all.all fun k =>
  let t := IntOperand.scalar k
  let modulus : Int := 2 ^ k.width
  let high := modulus / 2
  convertedOrder .literal (modulus + 5) t 5 == some .eq &&
  convertedOrder t 5 .literal (modulus + 5) == some .eq &&
  convertedOrder .literal high t 5 == some (if k.signed then .lt else .gt) &&
  convertedOrder t 5 .literal high == some (if k.signed then .gt else .lt)

-- Assignment happens before evaluation. A literal pair stays exact,
-- including the base and exponent of a power.
private def ordinary : List IntOp :=
  [.add, .sub, .mul, .floorDiv, .mod, .bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight]

#guard (IntOp.pow :: ordinary).all fun op => op.operands .literal .literal == .literals

#guard IntKind.all.all fun k =>
  let t := IntOperand.scalar k
  IntOp.pow.operands .literal t == .scalars .int k &&
  IntOp.pow.operands t .literal == .scalars k .int &&
  ordinary.all fun op =>
    op.operands .literal t == .scalars k k && op.operands t .literal == .scalars k k

#guard IntKind.all.all fun l => IntKind.all.all fun r =>
  let left := IntOperand.scalar l
  let right := IntOperand.scalar r
  let same := l == r
  let expected : IntOperands := if same then .scalars l r else .mismatch l r
  left.common right == expected &&
  (scalar l 5).order? (scalar r 5) == (if same then some .eq else none) &&
  IntOp.pow.operands left right == .scalars l r && IntOp.pow.accepts l r &&
  ordinary.all fun op =>
    op.operands left right == expected && op.accepts l r == same

-- The result has the assigned base's type. A shift first narrows
-- the count to the shifted type. A literal exponent instead takes Int.
private def converted (op : IntOp) (left : IntOperand) (x : Int) (right : IntOperand) (y : Int) :
    Option (IntKind × Int) := do
  let .scalars l r := op.operands left right | none
  let result ← (op.eval (scalar l x) (scalar r y)).toOption
  return (result.kind, result.toInt)

#guard converted .pow .literal 2 (.scalar .int8) 7 == some (.int, 128)
#guard converted .shiftLeft .literal 1 (.scalar .int8) 7 == some (.int8, -128)
#guard converted .shiftRight .literal 255 (.scalar .int8) 7 == some (.int8, -1)
#guard converted .shiftRight .literal 255 (.scalar .uint8) 7 == some (.uint8, 1)
#guard converted .shiftLeft (.scalar .int8) 5 .literal 257 == some (.int8, 10)
#guard converted .pow (.scalar .int8) 2 .literal 256 == some (.int8, 0)
#guard converted .pow (.scalar .int8) 2 .literal (2 ^ 64 + 1) == some (.int8, 2)

-- These operations expose conversion before the arithmetic, including
-- when the scalar uses the equivalent one-lane spelling.
#guard match IntKind.ofDType? "int8" 1 with
  | some k =>
    converted .floorDiv (.scalar k) 5 .literal 254 == some (.int8, -3) &&
    converted .mod .literal 128 (.scalar k) 5 == some (.int8, 2) &&
    converted .bitOr (.scalar k) 5 .literal 130 == some (.int8, -121)
  | none => false

-- Wrapping and reinterpreting the result at each width.
#guard IntKind.all.all fun k =>
  let modulus : Int := 2 ^ k.width
  let lo := if k.signed then -(modulus / 2) else 0
  let hi := lo + modulus - 1
  gives .add k hi 1 lo && gives .sub k lo 1 hi &&
  gives .mul k hi 2 (if k.signed then -2 else modulus - 2) &&
  (scalar k lo).neg == scalar k lo && (scalar k lo).invert == scalar k hi &&
  (scalar k hi).order? (scalar k lo) == some .gt &&
  (scalar k lo).order? (scalar k hi) == some .lt &&
  (scalar k hi).order? (scalar k hi) == some .eq

#guard (scalar .uint8 3).neg.toInt == 253
#guard (scalar .int8 (-2)).invert.toInt == 1
#guard (scalar .uint64 1).invert.toInt == 18446744073709551614

-- Keep the five shared operations in step with the existing Int rules.
private def shared : List (IntOp × BinOp) :=
  [(.add, .add), (.sub, .sub), (.mul, .mul), (.floorDiv, .floorDiv), (.mod, .mod)]

private def agreesWithArith (lo hi : Int) (check : IntOp → Int → Int → Int → Bool) : Bool :=
  let values := [lo, -7, -3, -1, 0, 1, 3, 7, hi]
  shared.all fun (op, existing) =>
    match existing.arith with
    | none => false
    | some f => values.all fun x => values.all fun y => check op x y (f x y)

#guard agreesWithArith (-(2 ^ 63)) (2 ^ 63 - 1) fun op x y n =>
  gives op .int x y (wrap n)

private def givesDivMod (k : IntKind) (x y quotient remainder : Int) : Bool :=
  gives .floorDiv k x y quotient && gives .mod k x y remainder

-- Floor division, remainder and both zero-divisor operations.
#guard IntKind.all.all fun k =>
  givesDivMod k 7 3 2 1 && givesDivMod k (-5) 0 0 0 &&
  (!k.signed ||
    (givesDivMod k (-7) 3 (-3) 2 && givesDivMod k 7 (-3) (-3) (-2) &&
     givesDivMod k (-7) (-3) 2 (-1)))

#guard gives .floorDiv .uint64 18446744073709551615 3 6148914691236517205
#guard gives .mod .uint64 18446744073709551615 2 1

-- Constant operands only. The dynamic case at this boundary is a
-- separate question for execution (#1331).
#guard IntKind.all.all fun k =>
  let minimum : Int := -(2 ^ (k.width - 1))
  !k.signed || givesDivMod k minimum (-1) minimum 0

-- The sign bit participates in the bitwise operations.
#guard IntKind.all.all fun k =>
  gives .bitAnd k (-2) 3 2 && gives .bitOr k 5 3 7 && gives .bitXor k 5 3 6 &&
  gives .bitXor k (-2) (-1) 1 && gives .bitAnd k (-2) 1 0

#guard gives .bitOr .int8 (-2) 1 (-1)
#guard gives .bitXor .int8 (-2) 1 (-1)
#guard gives .bitOr .uint64 9223372036854775808 1 9223372036854775809

-- Every valid count on a low bit and a word of ones, including
-- transitions into the sign bit and arithmetic right shifts.
#guard IntKind.all.all fun k => (List.range k.width).all fun i =>
  let bit : Int := 2 ^ i
  let left := if k.signed && i + 1 == k.width then -bit else bit
  let right : Int := if k.signed then -1 else 2 ^ (k.width - i) - 1
  gives .shiftLeft k 1 i left && gives .shiftRight k (-1) i right

-- Invalid counts are detected only when the operation runs.
#guard IntKind.all.all fun k =>
  let x := scalar k 3
  fails .shiftLeft x (scalar k k.width) .shiftOutsideWidth &&
  fails .shiftRight x (scalar k (k.width + 1)) .shiftOutsideWidth &&
  fails .shiftLeft x (scalar k (-1)) .shiftOutsideWidth &&
  fails .shiftRight x (scalar k (-1)) .shiftOutsideWidth

#guard gives .shiftLeft .uint8 255 1 254
#guard gives .shiftRight .int8 (-5) 1 (-3)
#guard gives .shiftRight .uint8 255 1 127

-- The base determines the result type. A typed exponent keeps its
-- own width and signedness, including the top bit of a UInt64.
#guard gives .pow .int8 (-2) 7 (-128)
#guard gives .pow .int8 (-2) 8 0
#guard gives .pow .uint64 3 18446744073709551615 12297829382473034411
#guard IntKind.all.all fun base => IntKind.all.all fun exponent =>
  (IntOp.pow.eval (scalar base 0) (scalar exponent 0)).toOption == some (scalar base 1) &&
  (IntOp.pow.eval (scalar base 3) (scalar exponent 5)).toOption == some (scalar base 243)
#guard (IntOp.pow.eval (scalar .int8 2) (scalar .int 256)).toOption == some (scalar .int8 0)
#guard (IntOp.pow.eval (scalar .int8 3) (scalar .uint64 (-1))).toOption == some (scalar .int8 (-85))
#guard fails .pow (scalar .uint8 3) (scalar .int (-2)) .negativeExponent
#guard fails .pow (scalar .int8 0) (scalar .int8 (-2)) .negativeExponent

-- Equal width alone never makes types interchangeable.
#guard (scalar .uint 1).order? (scalar .uint64 1) == none
#guard (scalar .int8 1).order? (scalar .int16 1) == none
#guard fails .add (scalar .int 3) (scalar .int64 3) .mixedKinds
#guard fails .bitOr (scalar .uint8 3) (scalar .int8 3) .mixedKinds
#guard fails .shiftLeft (scalar .int8 3) (scalar .int 1) .mixedKinds
#guard fails .shiftRight (scalar .int8 3) (scalar .int 8) .mixedKinds

-- Before conversion an exact result retains its high bits. Only the
-- final conversion to Int drops them.
#guard IntOp.shiftLeft.evalLiteral 1 64 65 == .value (2 ^ 64)
#guard IntOp.shiftLeft.evalLiteral 7 135 138 == .value (7 * 2 ^ 135)
#guard IntOp.shiftRight.evalLiteral (7 * 2 ^ 135) 133 5 == .value 28
#guard IntOp.shiftRight.evalLiteral (-37 * 2 ^ 80) 82 4 == .value (-10)
#guard match IntOp.pow.evalLiteral (-3) 57 128 with
  | .value n =>
      n == -1570042899082081611640534563 &&
      (scalar .int n).toInt == -1918675807427425827 &&
      IntOp.shiftRight.evalLiteral n 64 32 == .value (-85112197)
  | _ => false

-- The five shared operations agree before wrapping too, for operands
-- beyond either end of the signed 64-bit range and zero divisors.
#guard agreesWithArith (-(2 ^ 129)) (2 ^ 129 - 9) fun op x y n =>
  op.evalLiteral x y 259 == .value n

-- Mixed signs and the bit just beyond the largest magnitude bit.
#guard IntOp.bitAnd.evalLiteral (2 ^ 65 + 1) (2 ^ 65) 66 == .value (2 ^ 65)
#guard IntOp.bitOr.evalLiteral 0 (2 ^ 65) 66 == .value (2 ^ 65)
#guard IntOp.bitXor.evalLiteral (2 ^ 65) (2 ^ 65) 0 == .value 0
#guard IntOp.bitAnd.evalLiteral (-9) (2 ^ 132 + 12) 133 == .value (2 ^ 132 + 4)
#guard IntOp.bitOr.evalLiteral (2 ^ 120) (-9) 4 == .value (-9)
#guard IntOp.bitXor.evalLiteral (2 ^ 100) (-2) 101 == .value (-(2 ^ 100) - 2)
#guard IntOp.bitAnd.evalLiteral (-3) (-6) 4 == .value (-8)
#guard IntOp.bitOr.evalLiteral (-3) (-6) 1 == .value (-1)
#guard IntOp.bitXor.evalLiteral (-3) (-6) 3 == .value 7
#guard IntOp.bitXor.evalLiteral (2 ^ 64 - 1) (-1) 65 == .value (-(2 ^ 64))

-- A negative count is invalid only at evaluation. A negative exponent
-- instead requires a floating result, even for a base of one.
#guard IntOp.shiftLeft.evalLiteral 0 (-1) 0 == .negativeShift
#guard IntOp.shiftRight.evalLiteral 1 (-(2 ^ 70)) 0 == .negativeShift
#guard IntOp.pow.evalLiteral 1 (-1) 0 == .needsFloat
#guard IntOp.pow.evalLiteral (-3) (-2) 64 == .needsFloat

-- The result budget counts magnitude bits. Equality at the limit
-- succeeds and one fewer bit exhausts fuel, independently of type.
private def fitsExactly (op : IntOp) (x y : Int) (bits : Nat) (expected : Int) : Bool :=
  op.evalLiteral x y bits == .value expected &&
  op.evalLiteral x y (bits - 1) == .outOfFuel

#guard fitsExactly .shiftLeft (-1) 64 65 (-(2 ^ 64))
#guard fitsExactly .pow 2 64 65 (2 ^ 64)
#guard fitsExactly .pow 3 5 8 243
#guard fitsExactly .mul 15 15 8 225
#guard IntOp.add.evalLiteral 1 (-1) 0 == .value 0
#guard IntOp.add.evalLiteral 0 1 0 == .outOfFuel

-- Counts too large to expand can still produce tiny results.
#guard IntOp.shiftLeft.evalLiteral 1 (2 ^ 100) 1024 == .outOfFuel
#guard IntOp.shiftLeft.evalLiteral 0 (2 ^ 100) 0 == .value 0
#guard IntOp.shiftRight.evalLiteral 9 (2 ^ 100) 0 == .value 0
#guard IntOp.shiftRight.evalLiteral (-9) (2 ^ 100) 1 == .value (-1)
#guard IntOp.pow.evalLiteral 3 (2 ^ 100) 1024 == .outOfFuel
#guard IntOp.pow.evalLiteral 0 0 1 == .value 1
#guard IntOp.pow.evalLiteral 0 (2 ^ 100) 0 == .value 0
#guard IntOp.pow.evalLiteral 1 (2 ^ 100) 1 == .value 1
#guard IntOp.pow.evalLiteral (-1) (2 ^ 100) 1 == .value 1
#guard IntOp.pow.evalLiteral (-1) (2 ^ 100 + 1) 1 == .value (-1)

end MojoGrimoireTest.Core.IntegerOps
