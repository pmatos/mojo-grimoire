import MojoGrimoire.Core.FloatPower
import MojoGrimoire.Core.FloatPrint
import MojoGrimoire.Core.FloatOperands

/-!
Operand choices and their numerical consequences on the pinned Mojo (#1028).
-/

namespace MojoGrimoireTest.Core.FloatOperands

open MojoGrimoire.Core

private def decimal := FloatOperand.literal
private def integer := FloatOperand.integer .literal
private def arithmetic : List FloatOp := [.add, .sub, .mul, .div, .floorDiv, .mod]

-- A literal or integer scalar cannot supply a floating-point format.
#guard [decimal, integer, .integer (.scalar .int)].all fun target =>
  !(decimal.fitsFloat target) && !(integer.fitsFloat target)

-- Reversing the two literals can change whether there is an operation.
#guard decimal.comparison integer == .literals
#guard integer.comparison decimal == .incompatible integer decimal
#guard arithmetic.all fun op =>
  op.operands decimal decimal == .literals && op.operands decimal integer == .literals
#guard [FloatOp.add, .sub, .mul, .div].all fun op => op.operands integer decimal == .literals
#guard [FloatOp.floorDiv, .mod].all fun op =>
  op.operands integer decimal == .incompatible integer decimal

-- Only true division of two integer literals goes directly to floating literals.
#guard FloatOp.div.operands integer integer == .literals
#guard (arithmetic.erase .div).all fun op =>
  op.operands integer integer == .integers .literals
#guard integer.comparison integer == .integers .literals
#guard integer.power integer == .integers .literals

#guard decimal.power integer == .integerPower .float64 .int
#guard decimal.power decimal == .scalars .float64
#guard integer.power decimal == .incompatible integer decimal

-- Integer-only assignments are unchanged, including two distinct kinds
-- for powers. Once an integer is stored, / also takes the common kind.
#guard IntKind.all.all fun k =>
  let x := FloatOperand.integer (.scalar k)
  FloatOp.div.operands integer x == .integers (.scalars k k) &&
  FloatOp.div.operands x integer == .integers (.scalars k k) &&
  x.power integer == .integers (.scalars k .int) &&
  integer.power x == .integers (.scalars .int k) &&
  IntKind.all.all fun j =>
    let y := FloatOperand.integer (.scalar j)
    let pair := IntOperand.common (.scalar k) (.scalar j)
    x.comparison y == .integers pair &&
    x.power y == .integers (.scalars k j) &&
    arithmetic.all fun op => op.operands x y == .integers pair

-- The operand and numerical rules agree on format matching. Use zeros
-- for the ordinary stored values so no sensitive arithmetic is involved.
#guard FloatFormat.all.all fun f => FloatFormat.all.all fun g =>
  let l := FloatOperand.scalar f
  let r := FloatOperand.scalar g
  let x := ScalarFloat.ofBits f 0
  let y := ScalarFloat.ofBits g 0
  let expected := if f == g then FloatOperands.scalars f else .incompatible l r
  l.comparison r == expected &&
  (FloatCmp.eq.evalStored? x y).isSome == (f == g) &&
  (FloatOp.add.evalStored? x y).isSome == (f == g) &&
  l.power r == (if (x.powFloat? y).isSome then .scalars f else .incompatible l r) &&
  arithmetic.all fun op => op.operands l r == expected

#guard FloatFormat.all.all fun f =>
  let x := FloatOperand.scalar f
  x.power integer == .integerPower f .int && integer.power x == .incompatible integer x &&
  x.power decimal == (if f.width >= 16 then .scalars f else .incompatible x decimal) &&
  decimal.power x == (if f == .float64 then .scalars f else .incompatible decimal x) &&
  [integer, decimal].all fun y =>
    x.comparison y == .scalars f && y.comparison x == .scalars f &&
    arithmetic.all fun op => op.operands x y == .scalars f && op.operands y x == .scalars f

-- A stored integer and a floating operand are incompatible in either
-- order except for the integer exponent. Retain the original operands.
#guard IntKind.all.all fun k =>
  let n := FloatOperand.integer (.scalar k)
  decimal.power n == .integerPower .float64 k &&
  FloatFormat.all.all (fun f => FloatOperand.power (.scalar f) n == .integerPower f k) &&
  (decimal :: FloatFormat.all.map FloatOperand.scalar).all fun y =>
    n.comparison y == .incompatible n y && y.comparison n == .incompatible y n &&
    n.power y == .incompatible n y &&
    arithmetic.all fun op =>
      op.operands n y == .incompatible n y && op.operands y n == .incompatible y n

-- Matching four-bit or exponent-only scalar pairs have products and
-- comparisons. Neither format mixes with another stored format.
#guard SpecialFloatFormat.all.all fun f =>
  let x := FloatOperand.special f
  let a := SpecialFloat.ofIntLiteral f 1
  let b := SpecialFloat.ofIntLiteral f 2
  x.comparison x == .specials f && FloatCmp.lt.evalSpecial? a b == some true &&
  FloatOp.mul.operands x x == .specials f && a.mul? b == some b &&
  x.power integer == .incompatible x integer &&
  (arithmetic.erase .mul).all (fun op =>
    op.operands x x == .incompatible x x) &&
  (FloatFormat.all.map FloatOperand.scalar ++ SpecialFloatFormat.all.map FloatOperand.special).all
    fun y => x == y || (x.comparison y == .incompatible x y &&
      y.comparison x == .incompatible y x && FloatOp.mul.operands x y == .incompatible x y &&
      FloatOp.mul.operands y x == .incompatible y x)

-- These are conversion targets only. Whether an inline literal can be
-- used with a special format also depends on the operation's constraints.
#guard SpecialFloatFormat.all.all fun f =>
  let t := FloatOperand.special f
  [integer, decimal].all fun x =>
    t.comparison x == .specials f && x.comparison t == .specials f &&
    FloatOp.mul.operands t x == .specials f && FloatOp.mul.operands x t == .specials f

-- Division of literals can feed further exact arithmetic, even beyond
-- 53 bits of precision. The assignment to Float32 comes afterwards.
private def literalResult (op : FloatOp) (l r : FloatOperand) (x y : Int) : Option FloatNumber := do
  let .literals := op.operands l r | none
  return op.evalLiteral (.finite x) (.finite y)

#guard (literalResult .div integer integer 3 2).map (ScalarFloat.ofLiteral .float32 ·) ==
  some (ScalarFloat.ofDecimal .float32 false 15 (-1))
#guard
  let n := 9007199254740993
  literalResult .div integer integer n 1 == some (.finite n) &&
  literalResult .div integer decimal n 1 == some (.finite n) &&
  literalResult .sub decimal integer n (n - 1) == some (.finite 1) &&
  literalResult .sub integer decimal n (n - 1) == some (.finite 1) &&
  literalResult .floorDiv decimal integer n 1 == some (.finite n) &&
  literalResult .mod decimal integer n 2 == some (.finite 1)

-- Compare 0.1 + 0.2 with 0.3 before and after storing the two inputs.
#guard
  let x := FloatNumber.finite (mkRat 1 10)
  let y := FloatNumber.finite (mkRat 2 10)
  let z := FloatNumber.finite (mkRat 3 10)
  let stored := FloatOperand.scalar .float64
  decimal.comparison decimal == .literals &&
  FloatCmp.eq.eval (FloatOp.add.evalLiteral x y) z &&
  match FloatOp.add.operands stored stored, stored.comparison decimal with
  | .scalars f, .scalars g =>
    (FloatOp.add.evalStored? (ScalarFloat.ofLiteral f x) (ScalarFloat.ofLiteral f y)).any fun sum =>
      sum.render == "0.30000000000000004" &&
      FloatCmp.eq.evalStored? sum (ScalarFloat.ofLiteral g z) == some false
  | _, _ => false

-- Round a literal to the stored type before comparison in either order.
private def roundedTie (f : FloatFormat) (n : Int) : Bool :=
  let t := FloatOperand.scalar f
  let x := ScalarFloat.ofIntLiteral f (n - 1)
  match t.comparison integer, decimal.comparison t, FloatOp.sub.operands integer t with
  | .scalars i, .scalars d, .scalars s =>
    FloatCmp.eq.evalStored? x (ScalarFloat.ofIntLiteral i n) == some true &&
    FloatCmp.eq.evalStored? (ScalarFloat.ofLiteral d (.finite n)) x == some true &&
    FloatOp.sub.evalStored? (ScalarFloat.ofIntLiteral s n) x == some (ScalarFloat.ofBits f 0)
  | _, _, _ => false

-- The base and exponent are converted to the assigned types first.
private def power (base : FloatOperand) (x : FloatNumber) (exponent : FloatOperand)
    (n : Int) : Option ScalarFloat :=
  match base.power exponent with
  | .integerPower f k => some ((ScalarFloat.ofLiteral f x).powInt (ScalarInt.ofInt k n))
  | .scalars f => (ScalarFloat.ofLiteral f x).powFloat? (ScalarFloat.ofLiteral f (.finite n))
  | _ => none

#guard [integer, decimal].all fun exponent =>
  (power decimal (.finite (mkRat 1 10)) exponent 2).map ScalarFloat.render ==
    some "0.010000000000000002"

-- The first unrepresentable positive integer at each precision rounds
-- down to an even exponent. An integer exponent stays odd.
#guard [(FloatFormat.float16, 2049), (.bfloat16, 257), (.float32, 16777217),
        (.float64, 9007199254740993)].all fun (f, n) =>
  let base := FloatOperand.scalar f
  roundedTie f n &&
  power base (.finite (-1)) integer n == some (ScalarFloat.ofInt f (-1)) &&
  power base (.finite (-1)) decimal n == some (ScalarFloat.ofInt f 1)

-- Int wraps 2^64 + 1 to 1. Int8 reads 255 as -1, UInt8 keeps 255.
#guard
  let two := power (.scalar .float64) (.finite 2)
  two integer (2^64 + 1) == some (ScalarFloat.ofInt .float64 2) &&
  two (.integer (.scalar .int8)) 255 == some (ScalarFloat.ofDecimal .float64 false 5 (-1)) &&
  two (.integer (.scalar .uint8)) 255 == some (ScalarFloat.ofInt .float64 (2^255))

end MojoGrimoireTest.Core.FloatOperands
