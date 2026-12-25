import MojoGrimoire.Check.String

/-!
The types of texts (#1820): `String`, the type of a literal, `StringSpan`,
which is a view of a text, and `StaticString`, which is a view of a literal.
A text of one of them becomes one of another where that is expected, with no
copy but into a `String`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `t` is a String or a literal. -/
def textTy (t : Option Ty) : Bool := t matches some .string | some (.str _)

/-- Whether `t` is the type of a view of a text or `StaticString`. -/
def viewsText (t : Option Ty) : Bool := t.any fun t =>
  isTextSpan t || t == staticText || t matches .listIter (.struct "$text") (.held ..)

/-- The inferred operand `r` as a `String`, when it is a `StaticString`: the
text that it holds. -/
def textOf (r : Expr × Option Ty) : Expr × Option Ty :=
  if r.2 != some staticText then r else
  match r.1 with
  | .call _ [.str s] => (.str s, some (.str s))
  | .place p => (.place (.field p staticField), some .string)
  | e => (.place (.field (.deref "$refText" e) staticField), some .string)

/-- The text that the expression `e` gives as a `StaticString`. -/
def staticOf (e : Expr) : Expr × Option Ty := (.call staticName [e], some staticText)

/-- The view of all of the text that `e` gives. -/
def wholeTextOf (e : Expr) : Expr × Option Ty :=
  let e := if let .transfer p := e then .place p else e
  (.call (stringCallee wholeText) [e], some textSpan)

/-- The parts of a literal, which `e` gives in a list, as a list of views. -/
def viewedPieces (e : Expr) : Option (Expr × Option Ty) := do
  let .call f args := e | none
  let (g, views) := viewedArgs f
  let some (.pieces _ true) := stringOp f | none
  return (.call (viewedCallee (g.dropEnd lastingMark.length).toString views) args, some (.list textSpan))

/-- The inferred text `r` where another type of texts is expected (#1820): a
`String` or a literal becomes a view, a literal a `StaticString`, and a
`StaticString` a `String` or a view of its text. A list of the parts of a
literal becomes a list of views. -/
def givenText (exp : Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) :=
  if (exp matches .list _) && isView exp && r.2 == some (.list staticText) then viewedPieces r.1
  else if isTextSpan exp then
    if textTy r.2 then some (wholeTextOf r.1)
    else if r.2 == some staticText then some (wholeTextOf (.call "String" [(textOf r).1])) else none
  else if exp == staticText then
    if r.2 matches some (.str _) then some (staticOf r.1) else none
  else if exp == .string && r.2 == some staticText then some (textOf r)
  else none

end MojoGrimoire.Parse
