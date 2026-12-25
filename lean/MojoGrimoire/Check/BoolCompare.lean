import MojoGrimoire.Check.Compare

/-!
A literal that initializes a `Bool` in a comparison (#165). Before the
operands are read, the compiler converts the literal to the other
operand's type, or a reflected method's parameter type. This also reaches
the elements of an array or a list. A literal can reach the initializers
of `Bool` even though none accepts it, as in a call (#883).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the literal `e` has the shape that `Bool`'s initializers take
as an argument list: a literal of a number, or a literal whose elements do
(#300). -/
def initializerLit : Expr → Bool
  | .list _ es => es.all initializerLit
  | e => literalNumber e

/-- Whether the literal `e`, of type `t`, initializes a `Bool` from its
elements: its own literals, nested to the depth of `t`'s arrays, hold at
the bottom only values of type `Bool`, as `[b]`, `[a[0]]` and `[x == 1]`,
or only literals of numbers, as `[1, 2]` and `[[1.5], [2]]`. `Bool` has no
initializer that takes them, `noMatchingInit` (#883). An element of
another type is a type mismatch instead: an `Int` that is no literal, a
list, a struct, or an array, as `[a]` with `a = [True]`, whose own
elements are no literal's. -/
def initializesBool : Ty → Expr → Bool
  | .array u _, .list _ es => es.all (initializesBool u)
  | .bool, _ => true
  | .int, e | .num (.float .float64), e => literalNumber e
  | _, _ => false

/-- The open literals in `e` that must initialize a `Bool` for `e` to fit
`t`. A sequence passes its element type on to each element. A place or a
value of a written type requires no literal conversion. -/
def boolArguments : Ty → Expr → List Expr
  | .array u _, .list .unknown es | .list u, .list .unknown es => es.flatMap (boolArguments u)
  | .bool, e@(.list .unknown _) => [e]
  | _, _ => []

/-- What still needs a type to tell whether a literal initializes a
`Bool`. A leading literal of a number followed only by such literals and
literals suffices, even in `[1, []]`. Several nested arrays must have the
same type. Otherwise the elements need to be `Bool`s, each literal among
them itself initializing one, as in `[True, [1]]`. An empty literal
alone has no type and does not initialize a `Bool`. -/
def boolInputs : Expr → List Expr
  | lit@(.list .unknown (e :: es)) =>
    if literalNumber e && es.all initializerLit then []
    else if e matches .list .. && !es.isEmpty then [lit]
    else boolInputs e ++ es.attach.flatMap fun ⟨x, _⟩ => boolInputs x
  | e => [e]

/-- The error of converting `lit` to `t`, on the left when `left` holds.
Only a literal that would initialize a `Bool` remains to decide here:
`operandFit` rules out another length, a misfit elsewhere or a method
that takes no such argument. A left literal built on its own keeps its
own error, such as a copy of the array `a` in `[[a]] == a` (#338). -/
def boolConversion (prog : Program) (op : BinOp) (lit : Expr) (t : Ty) (left : Bool) :
    CheckM (Option CheckError) := do
  if elemBase t != .bool then return none
  let args := boolArguments t lit
  if args.isEmpty then return none
  if t != .bool && (← operandFit prog op lit (some t) left) != some none then return none
  for e in args.flatMap boolInputs do
    let u := (← operandTy prog e).getD .unknown
    unless (if e matches .list .unknown _ then initializesBool u e else u == .bool) do
      if left && (t == .bool || holdsEmpty lit || (← heldCopy prog lit)) then return none
      return some (.typeMismatch .bool .unknown)
  return some (.noMatchingInit .bool)

/-- A literal on the right is an argument of the left operand's
comparison method. Inference has already made a declared method a call
and typed a literal argument of a list's equality. -/
def boolRhsMisfit (prog : Program) (op : BinOp) (a b : Expr) : CheckM (Option CheckError) := do
  let .list .unknown (_ :: _) := b | return none
  unless compares op do return none
  let some t ← operandTy prog a | return none
  boolConversion prog op b t false

/-- A literal on the left takes its type from a right operand that is
not itself an open literal. For a struct the type comes from the
parameter of the reflected method, as in `[[1]] == s` with
`S.__eq__(self, other: Bool)`. A literal cannot be passed `mut`, nor
can a receiver that is not a mutable place. Once the literal can reach
a Boolean initializer, copying a receiver passed `var` comes first. -/
def boolLhsMisfit (prog : Program) (op : BinOp) (a b : Expr) : CheckM (Option CheckError) := do
  let .list .unknown (_ :: _) := a | return none
  unless compares op do return none
  if b matches .list .unknown _ then return none
  let some t ← operandTy prog b | return none
  if t matches .struct _ then
    let .ok sig := methodSig prog t (reflectedMethod op) 1 | return none
    let [prm] := sig.params | return none
    let some receiver := sig.self | return none
    if prm.ty != .bool || prm.conv == .mutable then return none
    let some err ← boolConversion prog op a .bool true | return none
    let place ← locOf prog b
    if receiver.conv == .mutable && !place.any (·.2) then return none
    if (receiver.conv == .owned || receiver.conv == .deinit) && place.isSome &&
        (← get).copyChecks && copyingOf prog t != .implicit then
      return some (.implicitCopy t)
    return some err
  boolConversion prog op a t true

end MojoGrimoire.Check
