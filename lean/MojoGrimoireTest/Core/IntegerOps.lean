import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.Types

/-!
Direct arithmetic checks against Mojo 1.3.0.dev2026111905 (#1331).
Operands are scalar values after any literal conversions.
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

#guard shared.all fun (op, existing) =>
  let values : List Int := [-(2 ^ 63), -7, -3, -1, 0, 1, 3, 7, 2 ^ 63 - 1]
  match existing.arith with
  | none => false
  | some f => values.all fun x => values.all fun y => gives op .int x y (wrap (f x y))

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

end MojoGrimoireTest.Core.IntegerOps
