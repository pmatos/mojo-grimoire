import MojoGrimoire.Core.FloatRound

/-!
Floating-point signs, predicates and comparisons (#1028). The exact
literal value can be much smaller than the first stored subnormal.
For example, `1e-500` is true in a condition, while `Bool(1e-500)`
is false. The explicit conversion uses the default precision.
-/

namespace MojoGrimoire.Core

/-- A literal NaN is unordered, even with itself. -/
def FloatNumber.isNaN (x : FloatNumber) : Bool := x == .nan

/-- The zero distinguished by the literal negative-zero predicate. -/
def FloatNumber.isNegativeZero (x : FloatNumber) : Bool := x == .negativeZero

/-- The normal literal category includes rational zero, but excludes
the separate negative-zero value, the infinities and NaN. -/
def FloatNumber.isNormalLiteral : FloatNumber → Bool
  | .finite _ => true
  | _ => false

/-- Sign used by multiplication and division, including at a signed zero.
A numerical NaN has no sign, unlike an encoding of a NaN. -/
def FloatNumber.negative : FloatNumber → Bool
  | .finite q => q < 0
  | .negativeZero => true
  | .infinity negative => negative
  | .nan => false

/-- Exact unary minus interchanges the zeros and the infinities. -/
def FloatNumber.neg : FloatNumber → FloatNumber
  | .finite q => if q == 0 then .negativeZero else .finite (-q)
  | .negativeZero => .finite 0
  | .infinity negative => .infinity (!negative)
  | .nan => .nan

/-- Unary plus on a floating literal gives it the default precision. -/
def FloatNumber.literalPlus (x : FloatNumber) : ScalarFloat :=
  ScalarFloat.ofLiteral .float64 x

/-- Explicit conversion to Bool first materializes the literal. A
condition uses the literal's exact truth value instead. In Float64
only the two zeros have zero magnitude. -/
def FloatNumber.literalBool (x : FloatNumber) : Bool :=
  x.literalPlus.magnitude != 0

/-- Direct unary signs on a stored number. Minus toggles the sign bit,
except that the two sign-only choices in an unsigned-zero format are
zero and NaN and each keeps its encoding. -/
def ScalarFloat.unary (x : ScalarFloat) (minus : Bool) : ScalarFloat :=
  if !minus || (x.format.unsignedZero && x.magnitude == 0) then x
  else x.format.pack (!x.negative) x.magnitude

/-- The numeric order. The two zeros compare equal. A comparison involving
NaN has no ordering, which is distinct from any ordering of the bits. -/
def FloatNumber.order? (x y : FloatNumber) : Option Ordering :=
  match x, y with
  | .nan, _ | _, .nan => none
  | .infinity a, .infinity b => some (compare b a)
  | .infinity a, _ => some (if a then .lt else .gt)
  | _, .infinity b => some (if b then .gt else .lt)
  | .negativeZero, .negativeZero => some .eq
  | .negativeZero, .finite b => some (compareOfLessAndEq 0 b)
  | .finite a, .negativeZero => some (compareOfLessAndEq a 0)
  | .finite a, .finite b => some (compareOfLessAndEq a b)

/-- The six numeric comparisons on floating-point numbers. -/
inductive FloatCmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- Only inequality holds for an unordered pair. -/
def FloatCmp.eval (op : FloatCmp) (x y : FloatNumber) : Bool :=
  let order := x.order? y
  match op with
  | .eq => order == some .eq
  | .ne => order != some .eq
  | .lt => order == some .lt
  | .le => order == some .lt || order == some .eq
  | .gt => order == some .gt
  | .ge => order == some .gt || order == some .eq

/-- Stored operands must have the same type. An unordered pair of that
type gives a Boolean, just like an ordered pair. -/
def FloatCmp.evalStored? (op : FloatCmp) (x y : ScalarFloat) : Option Bool :=
  if x.format == y.format then some (op.eval x.value y.value) else none

end MojoGrimoire.Core
