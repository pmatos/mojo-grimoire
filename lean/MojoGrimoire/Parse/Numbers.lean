import MojoGrimoire.Core.Range
import MojoGrimoire.Check.Folded
import MojoGrimoire.Check.Operators

/-!
The types that integer literals take, and the values of the expressions
made of them (#1331, #1598).

An operation on integer literals is exact, and gives a literal again: the
program holds its value (`foldBinary`). A literal takes the type of a
number expected of it, and its value is then wrapped to that type
(`given`): the type that an annotation, a parameter, a result or an
element has, or that the other operand of an operator has
(`balanced`). Only a power leaves a literal the type `Int` beside a typed
operand, on either side. The elements of a literal that no type is
expected of take the type of the first that is a number with one
(`mergedElems`). A `Bool` converts to the boolean scalar in the same
places, and no other value converts to a number type.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The inferred expression `r`, with its type, where the type `exp` is
expected: an integer literal becomes a number of that type, and a `Bool` a
boolean scalar. A literal stays one where an `Int` is expected. -/
def given (exp : Ty) (r : Expr × Option Ty) : Expr × Option Ty :=
  match exp, r with
  | .int, _ => r
  | .num t, (.int n, _) => (.num (.ofInt t n), some exp)
  | .num .bool, (.bool b, _) => (.num (.bool b), some exp)
  | .num .bool, (e, some .bool) => (.unary (.cast .bool) e, some exp)
  | _, _ => r

/-- The operands of the operator `op`, where a literal beside a number
takes the number's type (`given`), but for a power, and a `Bool` beside a
boolean scalar its type, but under `and` and `or`. -/
def balanced (op : BinOp) (a b : Expr × Option Ty) :
    (Expr × Option Ty) × (Expr × Option Ty) :=
  if op == .pow then (a, b) else
  match a, b with
  | (.int _, _), (.int _, _) => (a, b)
  | _, (.int _, _) => (a, given (a.2.getD .unknown) b)
  | (.int _, _), _ => (given (b.2.getD .unknown) a, b)
  | _, _ =>
    if op == .and || op == .or then (a, b)
    else (given (b.2.getD .unknown) a, given (a.2.getD .unknown) b)

/-- The elements of a literal that no type is expected of, where the
integer literals take the type of the first number among them that has
one. -/
def mergedElems (es : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  match es.findSome? fun (e, t) => t.filter fun t => t.isNum && !(e matches .int _) with
  | some t => es.map (given t)
  | none => es

/-- The value of the operator `op` on the integer literals `x` and `y`, if
it is one: an integer, or the truth of a comparison of two that an `Int`
does not both hold. Two that it holds stay an operation, which the checker
sees as the constant test it is. An operation that gives a float, or
that has no result here, is left as it is. -/
def foldBinary (op : BinOp) (x y : Int) : Option (Expr × Option Ty) :=
  if compares op then
    if wrap x == x && wrap y == y then none
    else some (.bool (comparison op x y), some .bool)
  else match op.intOp?.map (IntOp.evalLiteral · x y literalBits) with
    | some (.value n) => some (.int n, some .int)
    | _ => none

/-- The operation `op` on the inferred `a`, whose type is `t`: a literal's
is a literal. The two signs and `~` keep the type of a number, and only `~`
that of a `Bool`. -/
def foldUnary (op : UnOp) (a : Expr) (t : Option Ty) : Expr × Option Ty :=
  match op, a with
  | .neg, .int k => (.int (-k), some .int)
  | .pos, .int k => (.int k, some .int)
  | .invert, .int k => (.int (-(k + 1)), some .int)
  | .neg, _ | .pos, _ => (.unary op a, some ((t.filter (·.isNum)).getD .int))
  | .invert, _ => (.unary op a, t)
  | .cast u, _ => (.unary op a, some (.num u))
  | .not, _ | .truth, _ => (.unary op a, some .bool)

/-- The inferred index `r` where the type `exp` is expected of it: that of
a list, an array or a number, an `Int`, is converted from a number of
another integer type. -/
def intIndex (exp : Ty) (r : Expr × Option Ty) : Expr :=
  if exp == .int && r.2 != some .int && r.2 matches some (.num (.int _)) then
    .unary (.cast (.int .int)) r.1
  else r.1

/-- The number type that a call of `f` converts to, by a name of the
prelude or by the parameters of `SIMD`. -/
def numberCallee? (prog : Program) (f : Name) : Option NumTy :=
  if f.contains '[' then
    (NumTy.bool :: IntKind.all.map .int).find? (·.simdName == f)
  else (NumTy.ofPrelude? f).filter fun _ => builtinName prog f

/-- The bound that the member `m` of the number type `t` is: its least
value for `MIN` and `min`, and its greatest for `MAX` and `max`. -/
def numberBound (t : NumTy) (m : Name) : Option Number :=
  let greatest := m == "MAX" || m == "max"
  if !greatest && m != "MIN" && m != "min" then none else
  match t with
  | .bool => some (.bool greatest)
  | .int k => some (.ofInt t (if greatest then k.bounds.upper - 1 else k.bounds.lower))

end MojoGrimoire.Parse
