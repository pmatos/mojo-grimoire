import MojoGrimoire.Check.Binary
import MojoGrimoire.Parse.Numbers

/-!
A number or a `Bool` made from a list literal (#1598).

A number is a vector of one lane, and a vector has an initializer that takes a
list literal of its lanes. So `Int8([3])` is `Int8(3)`, `Bool([1])` is `Bool(1)`, and
`Bool([[1]])` is that of the literal in the literal. Nothing converts to a `Bool` in this
way where one is only expected: `var b: Bool = [1]` fits no initializer.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The one value in the literal `e`, at any depth, if each literal in it has
one element. -/
def onlyValue : Expr → Option Expr
  | .list .unknown [e] => onlyValue e
  | .list .. => none
  | e => some e

/-- What the call `T(e)` of a list literal `e` converts, for the number type or
`Bool` `t` with the name `f`: the one value in `e`, with its type, or the error of
the call. The values in `e` are literals of numbers, `Bool`s, or, for a number type, numbers
of any type, which `tyOf` gives. A float literal among them is no
integer and no `Bool`, however many there are. A `Bool` converts as a boolean scalar, which
gives a number of any type. Any other expression is converted as it is. -/
def valueOfList (tyOf : Expr → Option Ty) (f : Name) (t : Ty) (r : Expr × Option Ty) :
    Except Expr (Expr × Option Ty) :=
  if !(r.1 matches .list .unknown _) then .ok r else
  let values := literalLeaves r.1
  let fits (e : Expr) := literalNumber e || (tyOf e).any fun u => u == .bool || (u.isNum && t.isNum)
  let misfit := Except.error (.call (noMatchName f) values)
  if !values.all fits then misfit else
  match if t matches .num (.float _) then none else values.find? (· matches .num (.literal _)) with
  | some e => .error (given .int (e, some float64)).1
  | none => (onlyValue r.1).elim misfit fun e =>
    .ok (if t.isNum && tyOf e == some .bool then laneGiven .bool (e, some .bool) else (e, tyOf e))

/-- Whether the literal of the elements `es` holds only literals of numbers, one of them
no integer, so that no initializer of a `Bool` takes it where a `Bool` is expected.
A literal of integers alone is left to `MojoGrimoire.Check.initializesBool`. -/
def floatsForBool (es : List Expr) : Bool :=
  let values := es.flatMap literalLeaves
  values.all literalNumber && values.any (· matches .num (.literal _))

end MojoGrimoire.Parse
