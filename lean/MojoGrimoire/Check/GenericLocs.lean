import MojoGrimoire.Check.Loc

/-!
The locations that the arguments of a method call pass, with those that a
generic parameter of a list method passes. The standard library declares
`resize` and `_unchecked_grow` with the element `fill: T`, of the list's generic element type, and Mojo
passes a `read` argument of a generic type by reference whatever type it
stands for, where it copies an `Int`, a `Bool` or a register-passable
struct passed to a parameter of that very type (#910). So an element of
the list passed to it aliases the list that `resize` takes `mut`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Element constraints on search and growth after argument matching. -/
def elementMisfit (prog : Program) (t : Ty) (m : Name) : Bool :=
  (listEquality? m).isSome && holdsCompared t && !equatable prog t ||
  match t with
  | .list u =>
    if m == "_unchecked_grow" || m == "__reversed__" then copyingOf prog u == .none
    else (listMethodName m == "index" || m == "count" || m == "__contains__") && !heldEquatable prog u
  | .array u _ => m == "__contains__" && !heldEquatable prog u
  | .listIter u (.view _) =>
    (m == "fill" || viewMethodName m == "copy_from") && copyingOf prog u == .none
  | _ => false

/-- Whether the method `m` of a value of type `t` takes an element by
reference because its parameter is generic, where `locationArgs` takes it
as copied: `resize` of a list whose elements are used by value
(`byValueIn`), and `fill` of a view of them (#1225). -/
def resizesByValue (prog : Program) (t : Ty) (m : Name) : Bool :=
  match t with
  | .list u => (m == "resize" || m == "_unchecked_grow") && byValueIn prog u
  | .listIter u (.view _) => m == "fill" && byValueIn prog u
  | _ => false

/-- The location that the argument `a` passes to a generic `read`
parameter: a place passes itself, and so does a call that returns a
reference into it, as `locationArgs` finds them. A transfer is passed as
`locationArgs` passes it already. -/
def fillLoc (prog : Program) : Expr → CheckM (List PassedLoc)
  | .place p => do pure [← passedPlace prog .read p]
  | .transfer _ => pure []
  | a => do
    let some (o :: os, _) ← locOf prog a | pure []
    let shapes ← (o :: os).mapM (placeShape prog)
    pure [{ conv := .read, place := o, places := o :: os, shapes }]

/-- The location that the element passed to the method `m` of a value of
type `t` passes by reference because its parameter is generic
(`resizesByValue`, `fillLoc`): the second argument of `resize` or `_unchecked_grow`, and
that of `fill`. -/
def genericLocs (prog : Program) (t : Ty) (m : Name) (args : List Expr) :
    CheckM (List PassedLoc) :=
  if resizesByValue prog t m then
    match args with
    | [_, a] | [a] => fillLoc prog a
    | _ => pure []
  else pure []

/-- The locations that the arguments `args` of the method `m` of a value
of type `t`, of parameters `params`, pass: those of `locationArgs`, then
those of a generic parameter (`genericLocs`). -/
def methodLocs (prog : Program) (t : Ty) (m : Name) (params : List Param) (args : List Expr) :
    CheckM (List PassedLoc) := do
  pure ((← locationArgs prog params args) ++ (← genericLocs prog t m args))

end MojoGrimoire.Check
