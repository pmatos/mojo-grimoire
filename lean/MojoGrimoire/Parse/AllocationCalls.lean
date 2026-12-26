import MojoGrimoire.Parse.AllocationSource
import MojoGrimoire.Parse.LayoutArguments
import MojoGrimoire.Parse.ManagedMemory
import MojoGrimoire.Parse.TupleTypes

/-!
How a program asks for memory and gives it back (#1822).

`Layout[T](length=n)`, or `count=n`, asks for `n` places, and
`Layout[T].single()` for one. Where the type is known, `{length = n}` does too.
`Allocation(unsafe_owned_ptr=p, layout=l)` takes back what `unsafe_leak` left
to the pointer `p`, and `ThinAllocation(unsafe_owned_ptr=p)` and
`OwnedPointer(unsafe_from_raw_pointer=p)` do as much.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the callee of a call of an owner's type whose arguments keep their names
starts with, before the name of the type. -/
def keyedMark : String := "$keyed "

/-- The call of the owner `f` that the program imports with the arguments `args`,
each given by its name. `ManagedAllocation` takes memory without one. Without names an `OwnedPointer` takes one value, and the
others take nothing. -/
def ownerCreation? (prog : Program) (f : Name) (args : List Expr) : Option Expr := do
  guard ([allocationOwner, thinOwner, managedOwner, singleOwner].contains f && prog.imported.contains f)
  if f == managedOwner && args.length == 1 then return .call (keyedMark ++ f) args
  let (names, values) := (args.map splitKeyword).unzip
  if !args.isEmpty && names.all (·.isSome) then return .call (keyedMark ++ f) args
  guard (f != singleOwner || names.any (·.isSome))
  return .call (noMatchName f) values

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

/-- The value of the owner's type `g` that the inferred arguments `rs`, given by
their names, make. -/
def keyedOwner (prog : Program) (g : Name) (rs : List (Expr × Option Ty)) : Option (Expr × Option Ty) :=
  let single (u : Ty) := appliedName singleOwner [Print.tyText u]
  match rs.map fun (e, t) => ((splitKeyword e).1, (splitKeyword e).2, t) with
  | [(none, a, some u)] => do
    guard (g == managedOwner)
    let t ← ownedBy? prog allocationOwner u
    guard (managed prog t)
    pure (.call (typeName (managedTy t)) [borrowedTransfer a], some (managedTy t))
  | [(some "unsafe_owned_ptr", p, _), (some "layout", l, some u)] => do
    guard (g == allocationOwner)
    let t := allocationTy (← ownedBy? prog layoutOwner u)
    pure (.call (typeName t) [borrowedTransfer p, borrowedTransfer l], some t)
  | [(some "unsafe_owned_ptr", p, some (.listIter u (.pointer ..)))] => do
    guard (g == thinOwner)
    pure (.call (typeName (thinTy u)) [borrowedTransfer p], some (thinTy u))
  | [(some "other", p, some (.struct s))] => do
    let u ← ownedBy? prog singleOwner (.struct s)
    guard (g == singleOwner && copyingOf prog u != .none)
    pure (.call (methodCallee s "$copied") [borrowedTransfer p], some (.struct s))
  | [(some "unsafe_from_raw_pointer", p, some (.listIter u (.pointer ..)))] => do
    guard (g == singleOwner)
    pure (.call (overloadName (single u) 1) [borrowedTransfer p], some (.struct (single u)))
  | [(some "init_with", f, some (.fn _ u _))] => do
    guard (g == singleOwner)
    pure (.call (overloadName (single u) 2) [borrowedTransfer f], some (.struct (single u)))
  | _ => none

/-- The call of an owner's type, `keyedMark`, on the inferred arguments. -/
def ownerConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f.startsWith keyedMark)
  let g := (f.drop keyedMark.length).toString
  pure ((keyedOwner prog g args.get).getD
    (.call (noMatchName g) (args.get.map fun r => (splitKeyword r.1).2), none))

/-- The value of the owner's type `t` in brackets, `ThinAllocation[T](…)`, that the
inferred arguments `args` make, when they have names. -/
def ownerOf? (prog : Program) (t : Ty) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  let .struct s := t | none
  let g ← genericOf? s
  guard ([allocationOwner, thinOwner, singleOwner, maybeOwner].contains g)
  let rs := args.get
  guard (rs.any fun r => (splitKeyword r.1).1.isSome)
  pure (((keyedOwner prog g rs).filter (·.2 == some t)).getD
    (.call (noMatchName g) (rs.map fun r => (splitKeyword r.1).2), some t))

/-- The value `MaybeUninit[T]()` of the type `t`, made by the first of its two initializers from no arguments: a
place with no value in it. -/
def emptyPlace? (t : Ty) (n : Nat) : Option (Expr × Option Ty) := do
  let .struct s := t | none
  guard (genericOf? s == some maybeOwner && n == 0)
  return (.call (overloadName s 1) [], some t)

/-- The view `p.unsafe_span()` of all the places of the memory `p` of the type `t`. -/
def memoryView (prog : Program) (p : Place) (t : Option Ty) (m : Name) : Option Expr := do
  guard (m == "unsafe_span" && (t.bind (ownedBy? prog allocationOwner)).isSome)
  pure (.method (.deref "$refPointer" (.method p "unsafe_ptr" [])) spanMethod [.method p "__len__" []])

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
