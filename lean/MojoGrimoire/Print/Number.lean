import MojoGrimoire.Core.Number

/-! Printing operators and numbers. -/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

/-- The text of a binary operator. -/
def binOpText : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .matMul => "@"
  | .floorDiv => "//"
  | .mod => "%"
  | .div => "/"
  | .pow => "**"
  | .bitAnd => "&"
  | .bitOr => "|"
  | .bitXor => "^"
  | .shiftLeft => "<<"
  | .shiftRight => ">>"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "=="
  | .ne => "!="
  | .and => "and"
  | .or => "or"

/-- The precedence of a binary operator, from 1 for `or`, the loosest, to 12
for `**`. `not` is 3, unary `-`, `+` and `~` are 11, and the postfix forms
are 13. -/
def binOpPrec : BinOp → Nat
  | .or => 1
  | .and => 2
  | .lt | .le | .gt | .ge | .eq | .ne => 4
  | .bitOr => 5
  | .bitXor => 6
  | .bitAnd => 7
  | .shiftLeft | .shiftRight => 8
  | .add | .sub => 9
  | .mul | .matMul | .floorDiv | .mod | .div => 10
  | .pow => 12

/-- The precedences at which the left and the right operands of a binary
operator are read. Arithmetic, `and` and `or` associate to the left, so
their right operand binds tighter; a comparison beside another is a chain, so both of
its operands bind tighter; `**` takes a postfix form and a unary operand. -/
def operandPrecs (op : BinOp) : Nat × Nat :=
  if op == .pow then (13, 11)
  else if binOpPrec op == 4 then (5, 5) else (binOpPrec op, binOpPrec op + 1)

/-- `s` in parentheses when `cond` holds. -/
def parenIf (cond : Bool) (s : String) : String :=
  if cond then "(" ++ s ++ ")" else s

/-- The text of an integer literal: a negative one is unary `-` applied to
its magnitude. -/
def intText (k : Int) : String :=
  if k < 0 then "-" ++ toString k.natAbs else toString k.natAbs

/-- The magnitude of the rational `q` as an operand of any operator: the
shortest decimal when that is its exact value, and otherwise the digits
and the power of ten of a decimal, or a quotient of integers, which is a
literal too. -/
def rationalText (q : Rat) : String :=
  let q := if q < 0 then -q else q
  if q == 0 then "0.0" else
  let x := ScalarFloat.ofLiteral .float64 (.finite q)
  let (digits, e) := x.shortest
  let e := e - (toString digits).length + 1
  if mkRat (digits * 10 ^ e.toNat) (10 ^ (-e).toNat) == q then x.render else
  let places := q.den.log2
  let n := q * 10 ^ places
  if n.den == 1 then s!"{n.num}e-{places}" else s!"({q.num} / {q.den})"

/-- The text of a float literal's number where the grammar reads an
expression of precedence `ctx`: one that no decimal writes is a division
by zero. -/
def literalText (ctx : Nat) : FloatNumber → String
  | .finite q => parenIf (q < 0 && ctx > 11) ((if q < 0 then "-" else "") ++ rationalText q)
  | .negativeZero => parenIf (ctx > 11) "-0.0"
  | .infinity _ | .nan => "(0.0 / 0.0)"

/-- The text of a number: a float literal's (`literalText`), and any other
as the conversion of a literal to its type. The infinities are members of
their type. -/
def numberText (ctx : Nat) (x : Number) : String :=
  let call (s : String) := x.ty.name ++ "(" ++ s ++ ")"
  match x with
  | .literal y => literalText ctx y
  | .float y => match y.value with
    | .infinity negative => x.ty.name ++ (if negative then ".min" else ".max")
    | .nan => call "0.0 / 0.0"
    | _ => call y.render
  | .special y => call (literalText 0 y.value)
  | _ => call (intText (x.toInt?.getD 0))

end MojoGrimoire.Print
