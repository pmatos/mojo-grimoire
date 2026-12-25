import MojoGrimoire.Check.Binary
import MojoGrimoire.Core.Length
import MojoGrimoire.Parse.Numbers

/-!
Where a number of lanes becomes another number (#1813).

A `SIMDLength` converts implicitly to every type of numbers, `Int` first of
all, and to a vector, whose lanes it fills. An `Int` converts to a
`SIMDLength` too. So of two operands the first decides, by the operators that
its type has (`tests/sweep/vector-lengths/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a value of the type `t` is a number of lanes, of the struct of the
library that `prog` has. -/
def isLength (prog : Program) (t : Option Ty) : Bool :=
  t == some lengthTy && (findStruct prog "SIMDLength").any isLibraryLength

/-- Whether a number of lanes converts to the type `t`. -/
def lengthFits (t : Ty) : Bool := t == .int || t.vector?.isSome

/-- The inferred value `r`, a number of lanes, as the `Int` that it is. -/
def lengthInt (r : Expr × Option Ty) : Expr × Option Ty :=
  match r.1 with
  | .place p | .transfer p => (.place (.field p lengthField), some .int)
  | e => (.call (methodCallee "SIMDLength" lengthToInt) [e], some .int)

/-- The inferred value `r` as a value of the type `t`, when it is a number of
lanes and converts to that. -/
def lengthAs? (prog : Program) (t : Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (isLength prog r.2)
  let n := lengthInt r
  if t == .int then return n
  let v ← t.vector?
  let e : Expr := .unary (.cast v.lane) n.1
  if v.length == 1 then return (e, some t)
  filled? v (e, some (.num v.lane))

/-- The operands of the operator `op`, where one is a number of lanes. On the
left it stays one beside another and beside an `Int`, when it has the operator,
and else it takes the type of a number on the right. On the right it takes that of
the number on the left. A literal of an integer counts as an `Int`, and a
float's as a `Float64`. -/
def lengthOperands (prog : Program) (op : BinOp) (a b : Expr × Option Ty) :
    (Expr × Option Ty) × (Expr × Option Ty) :=
  if op == .and || op == .or then (a, b) else
  let target (r : Expr × Option Ty) : Ty :=
    if r.1 matches .num (.literal _) then float64 else if lengthFits (r.2.getD .unknown) then r.2.getD .unknown else .int
  match isLength prog a.2, isLength prog b.2 with
  | true, false =>
    let t := target b
    if t == .int && lengthOperators.contains op then (a, b) else ((lengthAs? prog t a).getD a, b)
  | false, true => (a, (lengthAs? prog (target a) b).getD b)
  | _, _ => (a, b)

/-- The arguments `args` of the conversion `f`. One to a type of numbers or to
`Bool` takes a number of lanes as the `Int` that it is, and one to a number of
lanes takes any integer as an `Int`. -/
def lengthArgs (prog : Program) (f : Name) (args : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  if f == "Bool" || (numberCallee? prog f).isSome then
    args.map fun r => if isLength prog r.2 then lengthInt r else r
  else if isLength prog (some (.struct f)) then
    args.map fun r => if r.2 matches some (.num (.int _)) then (.unary (.cast (.int .int)) r.1, some .int) else r
  else args

/-- The elements `es` of a literal that no type is expected of, where one is a
number of lanes: the first of them gives the others its type, and a literal of
an integer is an `Int`. Beside an `Int` that is no literal each could become
the other, so they stay as they are, which is an error. -/
def lengthElements? (prog : Program) (es : List (Expr × Option Ty)) : Option (List (Expr × Option Ty)) := do
  guard (es.any (isLength prog ·.2))
  let whole (r : Expr × Option Ty) := (literalNumber? r.1).isSome
  if es.any fun r => r.2 == some .int && !whole r then return es
  guard (es.head?.any whole)
  pure (es.map fun r => (lengthAs? prog .int r).getD r)

end MojoGrimoire.Parse
