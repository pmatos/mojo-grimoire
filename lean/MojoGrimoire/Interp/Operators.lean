import MojoGrimoire.Interp.FloatOperators
import MojoGrimoire.Check.Operators

/-!
The operators on the values of the interpreter.

Arithmetic on a number wraps at the width of its type (#1331). `//`
rounds toward negative infinity and `%` takes the sign of the divisor,
and both give 0 for a zero divisor. `/` rounds toward zero. A negative
exponent stops the program. A shift by a count outside the width of its
type is outside the subset, and so is a division that the running program
settles in no one way (`IntDivision.settled`). An expression made only of
integer literals stays at full precision (`Value.intLit`) and narrows when
it becomes an `Int`. Two `Bool`s compare with `False` first, and have `&`,
`|`, `^` and `~`. Strings, arrays and lists compare lexicographically,
element by element (#166, #185).
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The lexicographic order of two lists, whose elements `order` orders. -/
def orderList {α β : Type} (order : α → β → Option Ordering) : List α → List β → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | x :: xs, y :: ys => match order x y with
    | some .eq => orderList order xs ys
    | o => o

/-- The order of two values that an array or a list may hold and compare,
where `unordered` stands for that of a NaN beside a number:
numbers of one type by value, `Bool`s with `False` first, and Strings, arrays and lists
lexicographically, as the comparisons of `Array` and `List` order them
(#166, #185); `none` for any other pair. -/
def Value.order (unordered : Ordering) : Value → Value → Option Ordering
  | .int x, .int y => some (compare x y)
  | .num x, .num y => if x.ty != y.ty then Option.none else
    match x, y with
    | .int x, .int y => some (compare x.toInt y.toInt)
    | x, y => (x.value.order? y.value).getD unordered
  | .bool x, .bool y => some (compare x.toNat y.toNat)
  | .string x, .string y => some (compare x y)
  | .list xs _, .list ys _ => orderList (fun ⟨x, _⟩ y => x.order unordered y) xs.toList.attach ys.toList
  | _, _ => Option.none
decreasing_by simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem ‹_›; omega

/-- Whether two values in the order `o` satisfy the comparison `op`;
`none` when `op` does not compare. -/
def ordered (op : BinOp) (o : Ordering) : Option Bool :=
  match op with
  | .lt => some (o == .lt)
  | .le => some (o != .gt)
  | .gt => some (o == .gt)
  | .ge => some (o != .lt)
  | .eq => some (o == .eq)
  | .ne => some (o != .eq)
  | _ => none

/-- The division that the operator `op` is, if it is one. -/
def divisionOf : BinOp → Option IntDivision
  | .floorDiv => some .floor
  | .mod => some .remainder
  | .div => some .truncated
  | _ => none

/-- The report of an integer divided by zero with `/`, which has no value at compile time either. -/
def zeroDivision : String := "a division by zero whose result depends on how the program is built"

/-- The result of the operator `op` on two integers. When both are
constant expressions, as `constant` tells, a division has its wrapped
result whatever it is, but by zero for `/`. -/
def scalarBinary (op : BinOp) (x y : ScalarInt) (constant : Unit → Bool) : EvalM ScalarInt := do
  if let some d := divisionOf op then
    if op == .div && y.toInt == 0 then throw (.outside zeroDivision)
    unless d.settled x y || (d != .truncated && constant ()) do
      throw (.outside "a division whose result depends on how the program is built")
  let some o := op.intOp? |
    if op == .div then return .ofInt x.kind (x.toInt.tdiv y.toInt)
    stuck "an operator that numbers lack"
  match o.eval x y with
  | .ok r => pure r
  | .error .negativeExponent => fail .negativePower
  | .error .shiftOutsideWidth => throw (.outside "a shift by a count outside the width of its type")
  | .error .mixedKinds => stuck "operands of two number types"

/-- The result of the operator `op` on two `Int`s. The common operators
need no value of a scalar type. -/
def intBinary (op : BinOp) (x y : Int) (constant : Unit → Bool) : EvalM Value :=
  match op, op.arith with
  | .add, some f | .sub, some f | .mul, some f => pure (.int (wrap (f x y)))
  | _, _ => do pure (.int (← scalarBinary op (.ofInt .int x) (.ofInt .int y) constant).toInt)

/-- The result of the operator `op`, but `/`, on two integer literals,
exact. Those that give a float literal are computed as the program is
read. -/
def literalBinary (op : BinOp) (x y : Int) : EvalM Value :=
  match op.intOp?.map (IntOp.evalLiteral · x y literalBits) with
  | some (.value n) => pure (.intLit n)
  | some .outOfFuel => fail .outOfFuel
  | some .negativeShift => throw (.outside "a literal shifted by a negative count")
  | some .needsFloat | none => throw (.outside "a float literal")

/-- The result of the operator `op` when it computes: on two numbers of one
type, or a number and its exponent, on two integer literals, and `&`, `|`
and `^` on two `Bool`s or two boolean scalars. -/
def computed (op : BinOp) (a b : Value) (constant : Unit → Bool) : EvalM Value :=
  let bits (x y : Bool) := match op with
    | .bitAnd => pure (x && y)
    | .bitOr => pure (x || y)
    | .bitXor => pure (x != y)
    | _ => stuck "an operator that boolean values lack"
  match a, b with
  | .intLit x, .intLit y => literalBinary op x y
  | .bool x, .bool y => do pure (.bool (← bits x y))
  | .num (.bool x), .num (.bool y) => do pure (.num (.bool (← bits x y)))
  | _, _ => match a.toInt, b.toInt with
    | some x, some y => intBinary op x y constant
    | _, _ => match a.number?, b.number? with
      | some (.int x), some (.int y) => do pure (.ofNumber (.int (← scalarBinary op x y constant)))
      | some x, some y => .ofNumber <$> floatBinary op x y constant
      | _, _ => stuck "operands of the wrong type"

/-- The result of the arithmetic or comparison operator `op` on numbers
(`computed`), of a comparison of two floating-point numbers
(`floatCompare`) or of two `Bool`s, `False` first (#185), or of
a comparison of two Strings, arrays or lists, in their order
(`Value.order`), where a NaN differs from every element, but comes neither
before nor after one. `and` and `or` are evaluated elsewhere, since they
short-circuit. -/
def binary (op : BinOp) (a b : Value) (constant : Unit → Bool := fun _ => false) : EvalM Value :=
  if computes op then computed op a b constant else
  let floats := match a, b with
    | .num x, .num y => if x.ty.isFloat && x.ty == y.ty then some (x, y) else none
    | _, _ => Option.none
  if let some (x, y) := floats then Value.bool <$> floatCompare op x y constant else
  let order := match a, b with
    | .intLit x, .intLit y => some (compare x y)
    | _, _ => match a.toInt, b.toInt with
      | some x, some y => some (compare x y)
      | _, _ => Value.order (if op matches .eq | .ne then .gt else .eq) a b
  match order.bind (ordered op) with
  | some r => pure (.bool r)
  | none => stuck "operands of the wrong type"

/-- The truth value of `v` that its `__bool__` gives, of the types whose
`__bool__` the model gives: a `Bool`, a number that is not zero, or a
nonempty String, list (#187) or view (#1225). -/
def truthOf : Value → Option Bool
  | .bool b => some b
  | .int x => some (x != 0)
  | .intLit x => some (x != 0)
  | .num x => some x.truth
  | .string text => some !text.isEmpty
  | .list es _ => some !es.isEmpty
  | .view _ _ length => some (length != 0)
  | _ => none

/-- The truth value of `v` (`truthOf`), which `and` and `or` test. -/
def asTruth (v : Value) : EvalM Bool :=
  match truthOf v with
  | some b => pure b
  | none => stuck "expected a Bool, a number, a String or a list"

/-- The result of the unary operator `op`: `not` and `truth` test their
operand (`truthOf`), and `cast` converts it to a number type. -/
def unary (op : UnOp) (a : Value) : EvalM Value :=
  match op, a with
  | .neg, .intLit x => pure (.intLit (-x))
  | .neg, .int x => pure (.int (wrap (-x)))
  | .neg, .num (.int x) => pure (.num (.int x.neg))
  | .pos, .intLit _ | .pos, .int _ | .pos, .num (.int _) => pure a
  | .neg, .num x => .num <$> floatSign x true
  | .pos, .num x => .num <$> floatSign x false
  | .not, a => do pure (.bool !(← asTruth a))
  | .truth, a => do pure (.bool (← asTruth a))
  | .invert, .int x => pure (.int (wrap (-(x + 1))))
  | .invert, .intLit x => pure (.intLit (-(x + 1)))
  | .invert, .num (.int x) => pure (.num (.int x.invert))
  | .invert, .num (.bool b) => pure (.num (.bool (!b)))
  | .invert, .bool b => pure (.bool (!b))
  | .cast t, .bool b => .ofNumber <$> castNumber (.bool b) t
  | .cast t, a => match a.number? with
    | some x => .ofNumber <$> castNumber x t
    | none => stuck "a conversion of a value that is no number"
  | _, _ => stuck "operand of the wrong type"

/-- What `not` gives of what a struct's `__bool__` returns, whose
`__invert__` the compiler applies to that result (#420): `~` of a number,
and the negation of a `Bool`. A struct's `__invert__` is a
call, which evaluation makes; any other result has no `__invert__`, and
the checker rejects it. -/
def invertedValue (v : Value) : EvalM Value := unary .invert v

/-- Whether the expression `e` is made of numbers written in the program
and operators alone, so that the compiler computes it. -/
def constantExpr : Expr → Bool
  | .int _ | .num _ => true
  | .unary _ a => constantExpr a
  | .binary _ a b => constantExpr a && constantExpr b
  | _ => false

end MojoGrimoire.Interp
