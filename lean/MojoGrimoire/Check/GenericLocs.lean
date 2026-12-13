import MojoGrimoire.Check.Loc

/-!
The locations that the arguments of a method call pass, with those that a
generic parameter of a list method passes. The standard library declares
`resize`'s element `fill: T`, of the list's generic element type, and Mojo
passes a `read` argument of a generic type by reference whatever type it
stands for, where it copies an `Int`, a `Bool` or a register-passable
struct passed to a parameter of that very type (#910). So an element of
the list passed to it aliases the list that `resize` takes `mut`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the method `m` of a value of type `t` takes an element by
reference because its parameter is generic, where `locationArgs` takes it
as copied: `resize` of a list whose elements are used by value
(`byValueIn`). -/
def resizesByValue (prog : Program) (t : Ty) (m : Name) : Bool :=
  m == "resize" && match t with
    | .list u => byValueIn prog u
    | _ => false

/-- The location that the argument `a` passes to a generic `read`
parameter: a place passes itself, and so does a call that returns a
reference into it, as `locationArgs` finds them. A transfer is passed as
`locationArgs` passes it already. -/
def fillLoc (prog : Program) : Expr → CheckM (List PassedLoc)
  | .place p => do pure [← passedPlace prog .read p]
  | .transfer _ => pure []
  | a => do
    let some (o :: os, mutable) ← possibleLocation prog a | pure []
    let shapes ← (o :: os).mapM (placeShape prog)
    pure [{ conv := .read, place := o, places := o :: os, shapes, lent := lentMutably .read (o :: os) mutable }]

/-- The location that the element passed to the method `m` of a value of
type `t` passes by reference because its parameter is generic
(`resizesByValue`, `fillLoc`): the second argument of `resize`. -/
def genericLocs (prog : Program) (t : Ty) (m : Name) (args : List Expr) :
    CheckM (List PassedLoc) :=
  if resizesByValue prog t m then
    match args with
    | [_, a] => fillLoc prog a
    | _ => pure []
  else pure []

/-- The locations that the arguments `args` of the method `m` of a value
of type `t`, of parameters `params`, pass: those of `locationArgs`, then
those of a generic parameter (`genericLocs`). -/
def methodLocs (prog : Program) (t : Ty) (m : Name) (params : List Param) (args : List Expr) :
    CheckM (List PassedLoc) := do
  pure ((← locationArgs prog params args) ++ (← genericLocs prog t m args))

end MojoGrimoire.Check
