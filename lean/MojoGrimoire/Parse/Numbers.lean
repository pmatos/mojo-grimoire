import MojoGrimoire.Core.Range
import MojoGrimoire.Core.Slice
import MojoGrimoire.Check.Folded
import MojoGrimoire.Check.Operators
import MojoGrimoire.Parse.TextValues
import MojoGrimoire.Parse.VectorValues

/-!
The types that the literals of numbers take, and the values of the
expressions made of them (#1331, #1028, #1598).

An operation on literals is exact, and gives a literal again: the program
holds its value (`foldBinary`). The quotient of two integer literals is a
float literal. A literal takes the type of a number expected of it, and
its value is then wrapped or rounded to that type (`given`): the type that
an annotation, a parameter, a result or an element has, or that the other
operand of an operator has (`balanced`). A power leaves an integer literal
the type `Int` beside a typed operand, on either side. A float literal
given a type that is no floating-point one, even with a whole value, is a
conversion that the checker rejects. The elements of a literal that no
type is expected of take the type of the first that is a number with one
(`mergedElems`). A `Bool` converts to the boolean scalar in the same
places, and no other value converts to a number type.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The exact number that the expression `e` is, when it is a literal of
one, an integer's or a float's. -/
def literalNumber? : Expr → Option FloatNumber
  | .int n => some (.finite n)
  | .num (.literal x) => some x
  | _ => none

/-- The truth value of the expression `e`, a literal of a number tested by a
condition or by `not`: its exact value is not zero. -/
def literalTruth? (e : Expr) : Option Bool := (literalNumber? e).map (·.toBool)

/-- Whether a value of type `t` converts to the view type `exp`: a list or
an array of the elements that the view shows (#1225). -/
def viewable (t exp : Ty) : Bool :=
  match t, exp with
  | .list u, .listIter v (.view _) | .array u _, .listIter v (.view _)
  | .list u, .listIter v (.held ..) | .array u _, .listIter v (.held ..) => u == v
  | _, _ => false

/-- Whether an argument passed to `prm`, a `mut` or a `ref` parameter, stays
the place that it names, also a view where the type names its origin (#1225). -/
def _root_.MojoGrimoire.Core.Param.keepsPlace (prm : Param) : Bool :=
  prm.conv == .mutable || prm.conv == .ref

/-- The method that the slice `r[:]` calls. -/
def wholeSlice : Name := Slice.name ⟨.absent, .absent, .absent⟩

/-- The view of the whole of the value `r`, the slice `r[:]`, when it is a
place, also a transferred one, which the view borrows, or a reference that a
call returns, and a view of its elements is expected. -/
def wholeView (r : Expr) : Expr :=
  match r with
  | .place p => .method p wholeSlice []
  | .transfer p => .method (.transferred p) wholeSlice []
  | .call .. | .method .. | .copy _ | .listInit .. | .list (.list _) _ => .method (.deref "$refWhole" r) wholeSlice []
  | e => e

/-- Whether the inferred `e` does not become a view that does as `access` says: a list
literal, of which `[]` has no type of its own unlike the empty list that `List[T]()`
makes, or a new value where the view changes its elements. -/
def notViewed (access : ViewAccess) (e : Expr) : Bool :=
  e matches .list .unknown _ | .list _ (_ :: _) ||
    access == .changing && e matches .list .. | .copy _ | .transfer _ | .listInit ..

/-- Whether a view compares with, or copies, the operand `e` of type `t` as
the list that it is, not as a view of it: a literal, or a list that no place
holds. -/
def takenAsList (e : Expr) (t : Option Ty) : Bool :=
  e matches .list .. | .listInit .. || t matches some (.list _) && !(e matches .place _)

/-- The view that the inferred `r` is, as one that only reads
its elements. -/
def readingView (r : Expr) : Expr :=
  match r with
  | .place p => .method p "$reading" []
  | e => .method (.deref "$refReading" e) "$reading" []

/-- The inferred expression `r`, with its type, where a number of the type `t`
is expected (`given`). -/
def laneGiven (t : NumTy) (r : Expr × Option Ty) : Expr × Option Ty :=
  match t, r with
  | t, (e@(.num (.literal x)), _) =>
    (((Number.ofLiteral? t x).map .num).getD (.unary (.cast t) e), some (.num t))
  | .int .int, _ => r
  | t, (.int n, _) => (.num (.ofInt t n), some (.num t))
  | .bool, (.bool b, _) => (.num (.bool b), some (.num .bool))
  | .bool, (e, some .bool) => (.unary (.cast .bool) e, some (.num .bool))
  | _, _ => r

/-- The view `r` as one whose type names its origin. -/
def heldView (r : Expr) : Expr :=
  match r with
  -- A view that was read from one whose type names its origin is that one.
  | .method (.deref _ e@(.method _ held [])) shown [] =>
    if shown == heldShown && held == viewHeld then e else .method (.deref "$refHeld" r) viewHeld []
  | .method p shown [] => if shown == heldShown then .place p else .method (.deref "$refHeld" r) viewHeld []
  | .place p => .method p viewHeld []
  | e => .method (.deref "$refHeld" e) viewHeld []

/-- The value whose view `e` is (`heldShown`), if it is one. -/
def seenBy? : Expr → Option Expr
  | .method (.deref "$refHeld" e) m [] => if m == heldShown then some e else none
  | .method p m [] => if m == heldShown then some (.place p) else none
  | _ => none

/-- The inferred `r` as a view, when its type names its origin. -/
def shownView (r : Expr × Option Ty) : Expr × Option Ty :=
  match r with
  | (e, some (.listIter u (.held ..))) =>
    (.method (match e with | .place p => p | e => .deref "$refHeld" e) heldShown [], some (heldViewTy u))
  | r => r

/-- The inferred `r` as a list of views that do not name their origins, when it is one of views that do. -/
def shownViews (r : Expr × Option Ty) : Expr × Option Ty :=
  match r with
  | (e, some (.list (.listIter (.struct "$text") (.held ..)))) =>
    (.method (match e with | .place p | .transfer p => p | e => .deref "$refHeld" e) heldShown [], some (.list textSpan))
  | r => r

/-- The inferred expression `r`, with its type, where the type `exp` is
expected: a text becomes one of another type (`givenText`), a list or an array a view of it (`wholeView`), a literal of a number becomes a number of that type, a
`Bool` a boolean scalar, and a number fills the lanes of a vector
(`filled?`, #1813). An integer literal stays one where an `Int` is
expected. A float literal has no value of an integer type or of the
boolean scalar, and stays under the conversion. -/
def given (exp : Ty) (r : Expr × Option Ty) : Expr × Option Ty :=
  if let some r := givenText exp r then r else
  match exp, r with
  | .listIter u (.view access), (e, some t) =>
    if viewable t exp && !notViewed access e then (wholeView e, some (.listIter u (.view .inferred))) else r
  | .listIter u (.held k o), (e, some t) =>
    let held (e : Expr) := (heldView e, some (Ty.listIter u (.held k o)))
    -- No view becomes one of any origin, so a value that is one stays as it is.
    if let some e := if o == .any then seenBy? e else none then (e, some (.listIter u (.held k o))) else
    if let some (e, _) := givenText (heldViewTy u) (e, some t) then held e
    else if viewable t exp && !notViewed .inferred e then
      -- The initializer that makes a view of a list has an error of its own (`misfitOf`).
      (.method (.deref "$refHeld" (wholeView e)) (if t matches .list _ then viewMade else viewHeld) [],
        some (.listIter u (.held k o)))
    else if isView t then held e else r
  | .list (.listIter _ (.view _)), _ => if (shownViews r).2 == some exp then shownViews r else r
  | .list (.listIter u (.held k o)), (e, some t) =>
    let views := Ty.list (heldViewTy u)
    if t == views then
      -- `List([a, b])` holds the views of its literal.
      let e := match e with
        | .listInit _ [.list _ es] => .listInit (.listIter u (.held k o)) [.list exp (es.map heldView)]
        | e => heldView e
      (e, some exp)
    else (givenText views r).elim r fun r => (heldView r.1, some (.list (.listIter u (.held k o))))
  | .int, (.num (.literal _), _) => laneGiven (.int .int) r
  | .int, _ => r
  | .struct _, (.list .unknown es, some (.array u _)) =>
    (exp.lanes?).elim r fun v => vectorOfLanes v (es.map fun e => laneGiven v.lane (e, some u))
  | .struct _, _ => ((exp.lanes?).bind (filled? · r)).getD r
  | .num t, _ => laneGiven t r
  | _, _ => r

/-- The type of a float literal that nothing gives another. -/
def float64 : Ty := .num (.float .float64)

/-- The operands of the power `a ** b`: a base that is a float literal is a
`Float64`, and an exponent that is one takes the type of a floating-point
base. -/
def powerOperands (a b : Expr × Option Ty) : (Expr × Option Ty) × (Expr × Option Ty) :=
  let a := if a.1 matches .num (.literal _) then given float64 a else a
  let toBase := (b.1 matches .num (.literal _)) && a.2.any (· matches .num (.float _))
  (a, if toBase then given (a.2.getD .unknown) b else b)

/-- The operands of the operator `op`, where a literal beside a number
takes the number's type (`given`), but for a power (`powerOperands`), and
a `Bool` beside a boolean scalar its type, but under `and` and `or`. Two
literals stay as they are, but an integer literal on the left of a
comparison, `//` or `%` with a float literal expects an `Int`, and the
operators on the bits of two literals, one of them a float's, take two
`Float64`s: both are errors. -/
def balanced (op : BinOp) (a b : Expr × Option Ty) :
    (Expr × Option Ty) × (Expr × Option Ty) :=
  if op == .pow then powerOperands a b else
  match literalNumber? a.1, literalNumber? b.1 with
  | some _, some _ =>
    if (a.1 matches .int _) && (b.1 matches .int _) then (a, b)
    else if (a.1 matches .int _) && (compares op || op == .floorDiv || op == .mod) then
      (a, given .int b)
    else if computes op && op.floatOp?.isNone then (given float64 a, given float64 b)
    else (a, b)
  | none, some _ => (a, given (a.2.getD .unknown) b)
  | some _, none => (given (b.2.getD .unknown) a, b)
  | none, none =>
    if op == .and || op == .or then (a, b)
    else
      -- A list beside a view stays a list: no operator but `==` takes the two (#1225).
      let beside (r other : Expr × Option Ty) := if other.2.any isView && r.2.any fun t => t matches .list _ | .array ..
        then r else given (other.2.getD .unknown) r
      (beside a b, beside b a)

/-- The elements of a literal that no type is expected of, where the
literals of numbers take the type of the first number among them that has
one, or every number that of the first vector. -/
def mergedElems (es : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  match es.findSome? fun (e, t) => t.filter fun t => t.isNum && (literalNumber? e).isNone with
  | some t => es.map (given ((es.findSome? fun (_, u) => u.filter (·.lanes?.isSome)).getD t))
  | none => match es.findSome? fun (_, u) => u.filter (·.lanes?.isSome) with
    | some v => es.map (given v)
    | none => es

/-- The value of the operator `op` on the integer literals `x` and `y`, if
it is one: an integer, or the truth of a comparison of two that an `Int`
does not both hold. Two that it holds stay an operation, which the checker
sees as the constant test it is. A quotient, and a power with a negative
exponent, are float literals. A shift by a negative count gives 0. An operation that has no result here is left
as it is. -/
def foldIntegers (op : BinOp) (x y : Int) : Option (Expr × Option Ty) :=
  let quotient (x y : Int) := some (.num (.literal (FloatOp.div.evalLiteral (.finite x) (.finite y))), some float64)
  if compares op then
    if wrap x == x && wrap y == y then none
    else some (.bool (comparison op x y), some .bool)
  else if op == .div then quotient x y
  else match op.intOp?.map (IntOp.evalLiteral · x y literalBits) with
    | some (.value n) => some (.int n, some .int)
    | some .negativeShift => some (.int 0, some .int)
    | some .needsFloat => match IntOp.pow.evalLiteral x (-y) literalBits with
      | .value n => quotient 1 n
      | _ => none
    | _ => none

/-- The value of the operator `op` on the expressions `a` and `b`, if both
are literals of numbers: that of two integers (`foldIntegers`), or a
float literal, or the truth of a comparison. The value of a power of float
literals is found when the program runs. -/
def foldBinary (op : BinOp) (a b : Expr) : Option (Expr × Option Ty) := do
  if let (.int x, .int y) := (a, b) then return ← foldIntegers op x y
  let x ← literalNumber? a
  let y ← literalNumber? b
  if let some c := op.floatCmp? then return (.bool (c.eval x y), some .bool)
  return (.num (.literal ((← op.floatOp?).evalLiteral x y)), some float64)

/-- The operation `op` on the inferred `a`, whose type is `t`: a literal's
is a literal, but `+` makes a float literal a `Float64`. The two signs and
`~` keep the type of a number, and only `~` that of a `Bool`. -/
def foldUnary (op : UnOp) (a : Expr) (t : Option Ty) : Expr × Option Ty :=
  match op, a with
  | .neg, .int k => (.int (-k), some .int)
  | .pos, .int k => (.int k, some .int)
  | .invert, .int k => (.int (-(k + 1)), some .int)
  | .neg, .num (.literal x) => (.num (.literal x.neg), t)
  | .pos, .num (.literal x) => (.num (.float x.literalPlus), t)
  | .neg, _ | .pos, _ => (.unary op a, some ((t.filter (·.isNum)).getD .int))
  | .invert, _ => (.unary op a, t)
  | .cast u, _ => (.unary op a, some (.num u))
  | .not, _ | .truth, _ => (.unary op a, some .bool)

/-- The inferred index `r` where the type `exp` is expected of it: that of
a list or an array, an `Int`, and that of a range, of which no
type is expected, are converted from a number of another integer type. The
index of a value of the type `t`, a number with one lane, is not. -/
def intIndex (exp : Ty) (r : Expr × Option Ty) (t : Option Ty := none) : Expr :=
  if !t.any (·.isNum) && (exp == .int || exp == .unknown) && r.2 != some .int && r.2 matches some (.num (.int _)) then
    .unary (.cast (.int .int)) r.1
  else r.1

/-- The number type that a call of `f` converts to, by a name of the
prelude, by the parameters of `SIMD`, or as the parameter or the type of C that it is. -/
def numberCallee? (prog : Program) (f : Name) : Option NumTy :=
  if let some k := (IntKind.ofName? f).filter (·.unwritten) then some (.int k) else if f.contains '[' then NumTy.all.find? fun t => t.simdName == f || t.name == f
  else (NumTy.ofPrelude? f).filter fun _ => builtinName prog f

/-- The constant `m` of `FloatLiteral`, for which no literal is written: an infinity, a NaN or
the zero with a sign. -/
def literalConstant (m : Name) : Option Expr :=
  ([("infinity", .infinity false), ("negative_infinity", .infinity true), ("nan", .nan),
    ("negative_zero", .negativeZero)].lookup m).map fun x => .num (.literal x)

/-- The bound that the member `m` of the number type `t` is: its least
value for `MIN` and `min`, and its greatest for `MAX` and `max`, which are
the infinities of a floating-point type. The bounds among the finite
numbers have names of their own. The bounds that a type constrains away,
the infinities of a format without them and every bound of a special
format, stand as an operation that the type lacks by the same kind of
constraint (`MojoGrimoire.Check.unaryConstraint`). -/
def numberBound (t : NumTy) (m : Name) : Option Expr := do
  let finite := ["MIN_FINITE", "min_finite", "MAX_FINITE", "max_finite"].contains m
  let greatest := ["MAX", "max", "MAX_FINITE", "max_finite"].contains m
  guard (finite || greatest || m == "MIN" || m == "min")
  match t with
  | .bool => return .num (.bool greatest)
  | .int k => return .unary (.cast t) (.num (.ofInt t (if greatest then k.bounds.upper - 1 else k.bounds.lower)))
  | .float f =>
    if finite || f.hasInfinity then
      return .num (.float (f.pack (!greatest) (if finite then f.maxFinite else f.topExponent)))
    return .unary .invert (.num (.ofInt t 0))
  | .special _ => return .unary .invert (.num (.ofInt t 0))

end MojoGrimoire.Parse
