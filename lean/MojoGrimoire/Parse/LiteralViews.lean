import MojoGrimoire.Parse.Numbers

/-!
Which list literals make a list where a view of its elements is expected
(#1225): `f([a, b])` for a parameter `Span[T, _]`.

The elements have the type that the view shows. A literal among them makes a
list that the view shows, as in `f([[1], [2]])` for `Span[List[Int], _]`, when
the literals have one length.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the elements `es` of a literal, of the type `w` with none expected of
them, make a list of elements of the type `v`: they have that type, are string
literals where a `String` is shown or literals of numbers where a number is, or
are such literals themselves. -/
def listsElems (v w : Ty) (es : List Expr) : Bool :=
  match v, w with
  | .list v', .array w' _ => es.all fun e => match e with
    | .list _ es => listsElems v' w' es
    | _ => false
  | v, w => v == w || (v == .string && w matches .str _) || v.isNum && es.all (literalNumber? · |>.isSome)

/-- Whether an element of a list literal is shown in a view of values of the
type `u`, where `own` is the element's type with none expected of it, and `t` with
`u` expected: it has that type, or is a string literal where a `String` is
shown, or a literal `e` that makes a list (`listsElems`). No element is converted to a
struct (#1225). -/
def showable (u : Ty) (own t : Option Ty) (e : Expr) : Bool :=
  match u with
  | .struct _ => own == some u
  | .list v => own == some u || match own, e with
    | some (.array w _), .list _ es => listsElems v w es
    | _, .list _ [] => true
    | _, _ => false
  | u => t == some u || u == .string && t matches some (.str _)

/-- Whether arrays of the types `t` and `u` have the same lengths, at any depth. -/
def sameLengths : Ty → Ty → Bool
  | .array t n, .array u m => n == m && sameLengths t u
  | .array .., .list _ | .list _, .array .. => false
  | _, _ => true

/-- Whether the elements of a literal, whose types with none expected of them are
`ts`, have a type together where a view of values of the type `u` is expected.
Literals of literals do after a list of the type `u`, or when they have the same
lengths (#1225). -/
def oneType (u : Ty) (ts : List (Option Ty)) : Bool :=
  match u, ts with
  | .list _, some t :: ts => t == u || ts.all (·.any (sameLengths t))
  | .list _, none :: _ => false
  | _, _ => true

/-- The hidden name of a list literal that a view is expected of. -/
def viewedLiteralName : Name := "$refLiteral"

/-- The view of the list literal `l`, given where one is expected. -/
def viewOfLiteral (l : Expr) : Expr := .method (.deref viewedLiteralName l) wholeSlice []

end MojoGrimoire.Parse
