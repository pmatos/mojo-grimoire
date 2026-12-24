import MojoGrimoire.Check.Operators

/-!
Which operands are constants: values that are known at compile time, and
live in no place that a transfer could move out of (#1600). A constant is a
literal, or an operator or a conversion of constants that Mojo computes while
it compiles the program. The rest are calls of functions, which give a value
of their own.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The constants, by what they are made of: `None`, a text, an integer
literal, a floating-point one, a truth value, and a number of a type that a
conversion names. -/
inductive ConstantKind where
  | none
  | text
  | int
  | float
  | bool
  | typed
  deriving DecidableEq, Repr

/-- The constant that `op` makes of two numbers of the kinds `a` and `b`,
if Mojo computes it at compile time. A quotient rounded down, a remainder and
a power of a number that a conversion made are calls, as is a power of a
floating-point literal. -/
def numbersConstant (op : BinOp) (a b : ConstantKind) : Option ConstantKind :=
  let typed := a == .typed || b == .typed
  let float := a == .float || b == .float
  if a == .none || b == .none || op == .and || op == .or then failure
  else if typed && (op == .floorDiv || op == .mod || op == .pow) || float && op == .pow then failure
  else if compares op then some .bool
  else if typed then some .typed
  else if float || op == .div then some .float
  else some .int

/-- The constant that the operand `e` is, if it is one. Texts are only
joined by `+`: any other operator on one is a call. A number type converts
an integer constant, and `Int` also a number that a conversion made. -/
def constantKind : Expr → Option ConstantKind
  | .place (.var "None") | .call "$none" [] => some .none
  | .str _ => some .text
  | .int _ => some .int
  | .bool _ => some .bool
  | .num x => if x matches .literal _ then some .float else some .typed
  | .unary op e => do
    let k ← constantKind e
    if k == .text || k == .none then failure
    else if op == .not then some .bool else some k
  | .binary op a b => do
    let a ← constantKind a
    let b ← constantKind b
    if a == .text || b == .text then
      if a == b && op == .add then some .text else failure
    else numbersConstant op a b
  | .call f [e] => do
    let _ ← NumTy.ofName? f
    let k ← constantKind e
    if k == .int || k == .typed && f == "Int" then some .typed else failure
  | .call f [a, b] => do
    let a ← constantKind a
    let b ← constantKind b
    if f == literalOperatorCallee "__add__" && a == .text && b == .text then some .text else failure
  | _ => failure

/-- Whether `e` is a constant (`constantKind`). -/
def constantOperand (e : Expr) : Bool := (constantKind e).isSome

/-- Whether `p` is where the value of a constant stands, or a member of one. -/
def constantPlace : Place → Bool
  | .deref _ e => constantOperand e
  | .field p _ | .index p _ | .transferred p => constantPlace p
  | _ => false

end MojoGrimoire.Check
