import MojoGrimoire.Parse.AllocationSource
import MojoGrimoire.Parse.LayoutArguments
import MojoGrimoire.Parse.TupleTypes

/-!
How a program asks for memory and gives it back (#1822).

`Layout[T](length=n)`, or `count=n`, asks for `n` places, and
`Layout[T].single()` for one. Where the type is known, `{length = n}` does too.
`Allocation(unsafe_owned_ptr=p, layout=l)` takes back what `unsafe_leak` left
to the pointer `p`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What stands for `Allocation(unsafe_owned_ptr=p, layout=l)`, with `p` and
`l`. -/
def takenBack : Name := "$allocation"

/-- The call of `Allocation` with the arguments `args`, if a program imports
the name `f` and it is that. -/
def allocationCreation? (prog : Program) (f : Name) (args : List Expr) : Option Expr := do
  guard (f == allocationOwner && prog.imported.contains f)
  match args.map splitKeyword with
  | [(some "unsafe_owned_ptr", p), (some "layout", l)] | [(some "layout", l), (some "unsafe_owned_ptr", p)] =>
    pure (.call takenBack [p, l])
  | es => pure (.call (noMatchName f) (es.map (·.2)))

/-- The type of the values that memory or a request of the type `t` is for,
where `g` is `Allocation` or `Layout`. -/
def ownedBy? (prog : Program) (g : Name) (t : Ty) : Option Ty := do
  let .struct s := t | none
  guard (genericOf? s == some g)
  (← appliedArguments prog s).head?

/-- The value of a request of the type `t` for as many places as the inferred
arguments say. A number of another type fits no initializer. -/
def layoutValue (t : Ty) (rs : List (Expr × Option Ty)) : Expr × Option Ty :=
  match layoutLength? (rs.map (·.1)) with
  | some e =>
    let fits := e matches .int _ || (materialized e (rs.head?.bind (·.2))).all (· == .int)
    (.call (if fits then typeName t else noMatchName layoutOwner) [e], some t)
  | none => (.call (noMatchName layoutOwner) (rs.map fun r => (splitKeyword r.1).2), some t)

/-- The call of `Allocation`, `takenBack`, on the inferred arguments. -/
def allocationConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == takenBack)
  let [(p, _), (l, some u)] := args.get | none
  let t := allocationTy (← ownedBy? prog layoutOwner u)
  pure (.call (typeName t) [p, borrowedTransfer l], some t)

/-- The call of the function `f` of `allocationFunctions` on the inferred argument
`r` of the type `t`: `alloc` reads a request, and `dealloc` takes memory. -/
def memoryCall (prog : Program) (f : Name) (t : Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) :=
  let callee := functionName f [Print.tyText t]
  if f == "alloc" then
    (ownedBy? prog layoutOwner t).map fun u => (.call callee [borrowedTransfer r.1], some (allocationTy u))
  else (ownedBy? prog allocationOwner t).map fun _ => (.call callee [r.1], some .noneType)

/-- The declaration, named `f`, of the function `g` of `allocationFunctions`, for
an argument of the type `u`. -/
def memoryDecl (prog : Program) (f g : Name) (u : Ty) : Option FunDecl := do
  let (t, text) ← if g == "alloc" then (ownedBy? prog layoutOwner u).map (·, allocSource)
    else (ownedBy? prog allocationOwner u).map (·, deallocSource)
  (← libraryText (("F", .struct f) :: memoryNames t) text).funs.head?

end MojoGrimoire.Parse
