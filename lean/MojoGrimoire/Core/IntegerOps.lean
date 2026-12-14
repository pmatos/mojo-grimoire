import MojoGrimoire.Core.Integer

/-!
Scalar integer operations after literal conversion (#1331). Binary
arithmetic keeps the left operand's type. Only powers allow a second
integer type. An ordinary integer literal in exponent position becomes
an `Int` even with a narrower base.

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

/-- The order used by all six comparisons, when the types match. -/
def ScalarInt.order? (x y : ScalarInt) : Option Ordering :=
  if x.kind == y.kind then some (compare x.toInt y.toInt) else none

/-- The binary scalar operations whose result is an integer. -/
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

/-- Whether two scalar types fit the operation. Counts for shifts have
the type of the shifted value. Exponents have their own integer type. -/
def IntOp.accepts (op : IntOp) (left right : IntKind) : Bool :=
  op == .pow || left == right

/-- Type mismatch, failure on a negative power, or a shift outside
the subset. These have different consequences for a program. -/
inductive IntOpError where
  | mixedKinds
  | negativeExponent
  | shiftOutsideWidth
  deriving DecidableEq, Repr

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
    | .floorDiv | .mod =>
      let divisor := y.toInt
      if divisor == 0 then pure 0
      else if op == .floorDiv then pure (x.toInt.fdiv divisor)
      else pure (x.toInt.fmod divisor)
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

end MojoGrimoire.Core
