import MojoGrimoire.Parse.TupleTypes

/-!
The names of the calls that make an iterator of others (#1825), which
`MojoGrimoire.Parse.TyEnv.iteratorCall` gives for a loop, and of their types.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The functions that make an iterator of other iterables. -/
def iteratorFunctions : List Name := ["enumerate", "zip", "map", "filter"]

/-- The callee of a call of the iterator function `f`, once its arguments are
known to fit. No program can write it. -/
def iteratorCallee (f : Name) : Name := "$iterator " ++ f

/-- The iterator function whose call has the callee `f`, if it is one
(`iteratorCallee`). -/
def iteratorCallee? (f : Name) : Option Name :=
  ("reversed" :: iteratorFunctions ++ iterationFunctions).find? (iteratorCallee · == f)

/-- The type of an iterator that gives elements of the type `t`, and owns what
it walks when `owns` holds. No program can write it. -/
def iteratorTy (owns : Bool) (t : Ty) : Ty :=
  .struct (appliedName (if owns then "$owning" else "$reading") [Print.tyText t])

/-- Whether the iterator of the type `t` owns what it walks, and the type of
its elements, if `t` is the type of an iterator, which a loop walks (`iteratorTy`)
or a variable holds (`iteratorOf`). -/
def iteratorElement? (prog : Program) : Ty → Option (Bool × Ty)
  | .struct s => do
    if isIteratorTy (.struct s) then return (ownsElements (.struct s), ← iteratorElem? prog (.struct s))
    let g ← genericOf? s
    guard (g == "$owning" || g == "$reading")
    let inner := ((s.drop (g.length + 1)).dropEnd 1).toString
    pure (g == "$owning", ← (← appliedArguments prog (tupleName [inner])).head?)
  | _ => none

/-- What stands for an owned iterable that an iterator only reads: its
elements are copied, and it dies after the loop. -/
def keptArgument : Name := "$kept"

/-- What stands for a place that an iterator takes to own. -/
def givenArgument : Name := "$given"

/-- What stands for `reversed` of a list or an array that no place holds, which
lives until the loop ends and is walked by reference, or of a view. -/
def reversedArgument : Name := "$reversedValue"

/-- The method that walks a list or an array of the type `t` from the end. -/
def reversingMethod (t : Ty) : Name := if t matches .array .. then "$reverse" else "__reversed__"

/-- The argument `a` of an iterator function, with its type `t`. -/
def typedArgument (t : Ty) (a : Expr) : Expr := .callValue t a []

end MojoGrimoire.Parse
