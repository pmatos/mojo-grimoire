import MojoGrimoire.Check.State

/-!
Literal conditions that remove an edge from the flow graph (#265), and with it the
instantiation of the code behind it (#346).
An integer literal expression keeps its exact value. Even two literal
operands of `and` or `or` do not make a flow constant.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A value available while deciding which edges a test can take. -/
inductive FlowLiteral where
  | integer (n : Int)
  | boolean (b : Bool)

/-- The truth value of a literal before conversion to machine width. -/
def FlowLiteral.truth : FlowLiteral → Bool
  | .integer n => n != 0
  | .boolean b => b

/-- Negation and truth tests on literals. -/
def FlowLiteral.unary : UnOp → FlowLiteral → Option FlowLiteral
  | .neg, .integer n => some (.integer (-n))
  | .pos, .integer n => some (.integer n)
  | .not, a => some (.boolean (!a.truth))
  | .truth, a => some (.boolean a.truth)
  | _, _ => none

/-- A comparison of two literals in their own order. -/
def FlowLiteral.ordered (op : BinOp) (o : Ordering) : Option FlowLiteral :=
  match op with
  | .lt => some (.boolean (o == .lt))
  | .le => some (.boolean (o != .gt))
  | .gt => some (.boolean (o == .gt))
  | .ge => some (.boolean (o != .lt))
  | .eq => some (.boolean (o == .eq))
  | .ne => some (.boolean (o != .eq))
  | _ => none

/-- Literal arithmetic and comparisons, with `False` before `True`. -/
def FlowLiteral.binary (op : BinOp) : FlowLiteral → FlowLiteral → Option FlowLiteral
  | .integer x, .integer y =>
    match op.arith with
    | some f => some (.integer (f x y))
    | none => ordered op (compare x y)
  | .boolean x, .boolean y => ordered op (compare x.toNat y.toNat)
  | _, _ => none

/-- A literal expression computed without a read or a call. -/
def flowLiteral : Expr → Option FlowLiteral
  | .int k => some (.integer k)
  | .bool b => some (.boolean b)
  | .unary op a => (flowLiteral a).bind (FlowLiteral.unary op)
  | .binary op a b => (flowLiteral a).bind fun x =>
    (flowLiteral b).bind (FlowLiteral.binary op x)
  | _ => none

/-- The integer `n` of the type of `x`, or none where that type is a parameter. -/
def scalarLike (x : ScalarInt) (n : Int) : Option Number :=
  if x.kind.isParam then none else some (.int (.ofInt x.kind n))

/-- The operation `op` on two numbers of one integer type. A division, a remainder and a power are calls,
whose result no edge of the flow graph waits for. -/
def scalarFlow (op : BinOp) (x y : ScalarInt) : Option Number := do
  guard (x.kind == y.kind)
  match op with
  | .floorDiv | .mod | .pow | .div => none
  | .shiftLeft => if 0 ≤ y.toInt && y.toInt < x.kind.width then scalarLike x (x.toInt * 2 ^ y.toInt.toNat) else none
  | .shiftRight => if 0 ≤ y.toInt && y.toInt < x.kind.width then scalarLike x (x.toInt.fdiv (2 ^ y.toInt.toNat)) else none
  | .bitAnd => scalarLike x (x.bits &&& y.bits.setWidth _).toInt
  | .bitOr => scalarLike x (x.bits ||| y.bits.setWidth _).toInt
  | .bitXor => scalarLike x (x.bits ^^^ y.bits.setWidth _).toInt
  | _ => match op.arith with
    | some f => scalarLike x (f x.toInt y.toInt)
    | none => match FlowLiteral.ordered op (compare x.toInt y.toInt) with
      | some (.boolean b) => some (.bool b)
      | _ => none

/-- The value of an expression of numbers of one integer type, or of Booleans, which the compiler computes
while it draws the flow graph: `UInt32(1) + 1`, `~UInt8(7)` or `True ^ False`. A conversion of a number,
a bound such as `Int.MAX`, and what works on floating-point numbers are calls. -/
def scalarLiteral : Expr → Option Number
  | .num (.int x) => scalarLike x x.toInt
  | .bool b => some (.bool b)
  | .unary op a => do
    match op, ← scalarLiteral a with
    | .neg, .int x => scalarLike x (-x.toInt)
    | .invert, .int x => scalarLike x (-x.toInt - 1)
    | .pos, x => some x
    | .not, x => some (.bool !x.truth)
    | .truth, x => some (.bool x.truth)
    | _, _ => none
  | .binary op a b => do
    match ← scalarLiteral a, b with
    | .int x, .int n => scalarFlow op x (.ofInt x.kind n)
    | .int x, b => match ← scalarLiteral b with
      | .int y => scalarFlow op x y
      | _ => none
    | .bool x, b => match op, ← scalarLiteral b with
      | .bitAnd, .bool y => some (.bool (x && y))
      | .bitOr, .bool y => some (.bool (x || y))
      | .bitXor, .bool y => some (.bool (x != y))
      | _, _ => none
    | _, _ => none
  | _ => none

/-- Whether a well-typed condition can give the Boolean value `b`.
An integer condition already includes its truth conversion. -/
def canTake (c : Expr) (b : Bool) : Bool :=
  match flowLiteral c with
  | some (.boolean t) => t == b
  | _ => match scalarLiteral c with
    | some x => x.truth == b
    | none => true

/-- Which logical operations skip the right operand as a result of a
literal left operand. Its names and types are still checked, but nothing in it
is instantiated (#346). -/
def shortCircuit (op : BinOp) (a : Expr) : Bool :=
  match flowLiteral a with
  | some x => if x.truth then op == .or else op == .and
  | none => false

/-- Checks that a call of the function `fd`, if there is one, may raise if it
does (`checkRaises`). In a handler that no error reaches its result has no
value (`State.phantom`). The call of a subscript read `late`, an operand, is made with the
operation that takes it, whose own errors come first (`owed`, #1595). -/
def checkCallee (prog : Program) (fd : Option FunDecl) (late := false) : CheckM Unit :=
  fd.forM fun fd => do
    let s ← get
    if late && s.slotted && fd.raises && !s.raises then
      set { s with owed := true }
      return
    checkRaises fd.raises (errorKind prog (raisedTy prog fd))
    if fd.raises && (← get).phantom && (← get).live && (fd.result != .noneType || fd.params.any (·.conv == .out)) then
      flowThrow (.uninitializedUse (.var "(expression temporary)"))

end MojoGrimoire.Check
