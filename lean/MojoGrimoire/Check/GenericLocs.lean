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

/-- The location that the element passed to the method `m` of a value of
type `t` passes by reference because its parameter is generic, where
`locationArgs` takes it as copied: the place passed as the element of
`resize` of a list whose elements are used by value (`byValueIn`). -/
def genericLocs (prog : Program) (t : Ty) (m : Name) (args : List Expr) :
    CheckM (List PassedLoc) :=
  match t, m, args with
  | .list u, "resize", [_, .place p] =>
    if byValueIn prog u then do pure [← passedPlace prog .read p] else pure []
  | _, _, _ => pure []

/-- The locations that the arguments `args` of the method `m` of a value
of type `t`, of parameters `params`, pass: those of `locationArgs`, then
those of a generic parameter (`genericLocs`). -/
def methodLocs (prog : Program) (t : Ty) (m : Name) (params : List Param) (args : List Expr) :
    CheckM (List PassedLoc) := do
  pure ((← locationArgs prog params args) ++ (← genericLocs prog t m args))

end MojoGrimoire.Check
