import MojoGrimoire.Elab.Slots
import MojoGrimoire.Check.PointerPlaces
import MojoGrimoire.Check.Places

/-!
The slots that a pointer keeps alive (#1822).

The type of what holds a pointer names every place that it may point to. A
use of the pointer is a use of all of them, so the variable that holds it is
in this no slot of its own but an alias, as a reference is
(`Slots.aliases`). No value of a pointer is ever destroyed. One that nothing
uses again dies where it was made or assigned, which is a use of its places
too (`Slots.pointed`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The origins of the variables of the types `env` in the slots `sl`: a
variable is its own place, and a reference the places that it is bound to.
Only the places matter here, so each may change. -/
def originEnv (sl : Slots) (env : List (Name × Ty)) : OriginEnv := fun x => do
  let t ← env.lookup x
  match sl.binds.lookup x with
  | some os => some ⟨t, .of (os.map fun o => ⟨(splitPlace o.place).1, o.steps.reverse.map fun
      | .field f => .field f
      | .element => .element⟩), .changing⟩
  | none => some ⟨t, .parts [⟨x, []⟩], .changing⟩

/-- The slots of the places that the pointers in a value of type `t` may
point to. The origins that a caller gives are none of the function's. -/
def Slots.pointed (sl : Slots) (t : Ty) : List Place :=
  ((originParts t).filter fun p => !isOpenRoot p.root && p.root != consumedRoot).flatMap fun p => sl.of p.place

/-- Whether `e` makes an empty list, or the empty value of a type of optional values:
the type names the places of a pointer that the value does not hold. -/
def makesEmpty : Expr → Bool
  | .list _ [] => true
  | .call f [.list _ []] | .list _ [.call f [.list _ []]] => isOptionalName f
  | .withDrops e .. => makesEmpty e
  | _ => false

/-- The slots that the pointers in what `e` gives point into. -/
def pointedBy (prog : Program) (sl : Slots) (env : List (Name × Ty)) (e : Expr) : List Place :=
  if makesEmpty e then [] else
  ((exprTyAt prog (originEnv sl env) e).map sl.pointed).getD []

/-- What the pointers in the value that the call `e`, of the signature `sig`,
gives may point to. -/
def givenPointed (prog : Program) (sl : Slots) (env : List (Name × Ty)) (sig : Signature) (e : Expr) :
    List Place :=
  if holdsPointer sig.result then pointedBy prog sl env e else []

/-- The places of the origins `os` that the pointers in the argument `a`, passed
to the parameter `prm`, give: those of an origin parameter and of `p.origin`. -/
def openedBy (prog : Program) (sl : Slots) (env : List (Name × Ty)) (os : List Name) (prm : Param) (a : Expr) :
    List OriginPart :=
  if !holdsPointer prm.ty || !os.any isOpenRoot then [] else
  let given := ((exprTyAt prog (originEnv sl env) a).map (bindOpen prm.ty)).getD []
  (given.filter (os.contains ·.1)).flatMap (·.2.1.places) |>.filter fun p =>
    !isOpenRoot p.root && p.root != consumedRoot

/-- The place `q` of an origin, as one that a reference may point into. -/
def partOrigin (q : OriginPart) : Origin :=
  { place := q.place, steps := (q.steps.filterMap fun
    | .field f => some (.field f)
    | .element => some .element
    | _ => none).reverse }

/-- The places that the method `m` of the pointer in `p` gives, as origins; none
for any other method. -/
def pointeeOrigins (prog : Program) (sl : Slots) (env : List (Name × Ty)) (p : Place) (m : Name) :
    Option (List Origin) := do
  guard (pointeeMethod m)
  let t := (← placeAt prog (originEnv sl env) p).ty
  let (_, _, o) ← pointerTy? t
  return (pointedPlaces t o).map partOrigin

/-- The slots of the places that the method `m` of the pointer in `p` gives; none
for any other method. The call is done with the pointer once it has read it, so
the value that holds it is not among them. -/
def pointeeSlots (prog : Program) (sl : Slots) (env : List (Name × Ty)) (p : Place) (m : Name) :
    Option (List Place) := do
  guard (pointeeMethod m)
  let t := (← placeAt prog (originEnv sl env) p).ty
  guard (isPointer t)
  return sl.pointed t

/-- The name under which `Slots.aliases` keeps what the variable `x` of type `t`
points to: its own, or `heldAlias` for a value that has an end. -/
def aliasName (x : Name) (t : Ty) : Name := if iteratorArray t || onlyPointers t then x else heldAlias x

/-- The aliases of the variables `vars`, those that hold a pointer. -/
def Slots.pointers (sl : Slots) (vars : List (Name × Ty)) : List (Name × List Place) :=
  (vars.filter fun (_, t) => holdsPointer t).map fun (x, t) => (aliasName x t, sl.pointed t)

end MojoGrimoire.Elab
