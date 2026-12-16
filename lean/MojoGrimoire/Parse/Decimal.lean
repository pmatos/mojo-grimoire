/-!
Exact decimal floating-point literals (#1028).

The integer scanner already knows the rules for leading zeros and
base prefixes. Pass its value and unconsumed characters to `scanDecimal`,
or pass `none` at a leading dot. The returned digits and power of ten
can be used directly with `ScalarFloat.ofDecimal` once the sign and
format are known. A leading sign is a separate operator.
-/

namespace MojoGrimoire.Parse

/-- An unsigned decimal magnitude, `coefficient * 10^exponent`. Keep
each written fractional place, including the zeros at the end. -/
structure Decimal where
  coefficient : Nat
  exponent : Int
  deriving DecidableEq, Repr

/-- Append decimal digits to `value` and count the new places. Separators
are allowed only once this part has at least one digit. -/
def decimalDigits (value count : Nat) : List Char → Nat × Nat × List Char
  | [] => (value, count, [])
  | c :: cs =>
    if c.isDigit then
      decimalDigits (10 * value + (c.toNat - '0'.toNat)) (count + 1) cs
    else if c == '_' && count != 0 then decimalDigits value count cs
    else (value, count, c :: cs)

/-- Complete a decimal magnitude or return `none` to leave the integer
or dot alone. After an attached exponent marker, missing digits are a
text error on this line. Success leaves every following character intact. -/
def scanDecimal (whole : Option Nat) (cs : List Char) :
    Except String (Option (Decimal × List Char)) := do
  let (point, coefficient, places, rest) :=
    match cs with
    | '.' :: tail => (true, decimalDigits (whole.getD 0) 0 tail)
    | _ => (false, whole.getD 0, 0, cs)
  if whole.isNone && places == 0 then return none
  let finish (exponent : Int) (after : List Char) :=
    some (Decimal.mk coefficient (exponent - places), after)
  match rest with
  | 'e' :: tail | 'E' :: tail =>
    let (negative, ds) := match tail with
      | '-' :: ds => (true, ds)
      | '+' :: ds => (false, ds)
      | ds => (false, ds)
    let (magnitude, count, after) := decimalDigits 0 0 ds
    if count == 0 then throw "expected a digit after the exponent"
    let exponent : Int := if negative then -(magnitude : Int) else magnitude
    return finish exponent after
  | _ => return if point then finish 0 rest else none

end MojoGrimoire.Parse
